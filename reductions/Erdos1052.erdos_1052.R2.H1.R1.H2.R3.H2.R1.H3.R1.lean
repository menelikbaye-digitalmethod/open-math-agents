import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1
/-!
# Simple donors to a fixed repeated odd prime

Every simple prime has one incoming Euler factor. This separates the donors
to q according to whether this factor comes from a larger simple prime,
from an external nonsimple source, or from q itself. In the last case
quadratic reciprocity forces p = 1 modulo 4; at each exponent layer
e = 2^k m with m odd the parity class of q gives a sharp extra bit of p-1.
The primes below the fixed cutoff are counted without any hypothesis.

The pointwise budget supplied by @7fff-zip (note #260358) depends on the
exponent of q. Each remaining counting task instead asks for a bound in q.
-/
-- uses note #260358
-- Credit: @Acelogic



namespace ReciprocalDonor

private theorem zneg {b r : ℕ} (h : r ∣ b+1) : (b : ZMod r) = -1 := by
  have z := (ZMod.natCast_eq_zero_iff ..).mpr h
  push_cast at z
  linear_combination z

private theorem nontrivial_neg {p : ℕ} (hp : p.Prime) (h2 : p≠2) : (-1 : ZMod p)≠1 := by
  intro eq
  have two : (2 : ZMod p)=0 := by linear_combination -eq
  have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast two)
  have := Nat.le_of_dvd (by decide : 0<2) hd
  have := hp.two_le
  omega

private theorem minus_symbol {p b : ℕ} [Fact p.Prime] (h2 : p≠2) (h : p∣b+1) :
    legendreSym p (b:ℤ) = ZMod.χ₄ p := by
  rw [← legendreSym.at_neg_one h2]
  simp only [legendreSym,Int.cast_natCast,Int.cast_neg,Int.cast_one,zneg h]

theorem reciprocal_mod_four {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p≠2) (hq2 : q≠2)
    (sends : q ∣ p+1) (receives : p ∣ q^e+1) :
    p%4=1 ∧ (q%4=3 → Even e) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have lp := minus_symbol hq2 sends
  have power : legendreSym p (q:ℤ)^e = ZMod.χ₄ p := by
    have a := minus_symbol hp2 receives
    rw [Nat.cast_pow] at a
    simpa only [← legendreSym.hom_apply,map_pow] using a
  have po := hp.mod_two_eq_one_iff_ne_two.mpr hp2
  have qo := hq.mod_two_eq_one_iff_ne_two.mpr hq2
  have pm : p%4=1 := by
    by_contra notone
    have p3 : p%4=3 := by omega
    have symbol : legendreSym p (q:ℤ)=1 := by
      by_cases q1 : q%4=1
      · rw [legendreSym.quadratic_reciprocity_one_mod_four (p:=q) q1 hp2,lp,ZMod.χ₄_nat_one_mod_four q1]
      · have q3 : q%4=3 := by omega
        rw [legendreSym.quadratic_reciprocity_three_mod_four (p:=q) q3 p3,lp,ZMod.χ₄_nat_three_mod_four q3]
        norm_num
    rw [symbol,one_pow,ZMod.χ₄_nat_three_mod_four p3] at power
    omega
  refine ⟨pm,?_⟩
  intro q3
  have qr := legendreSym.quadratic_reciprocity_one_mod_four (p:=p) (q:=q) pm hq2
  rw [←qr,lp,ZMod.χ₄_nat_three_mod_four q3,ZMod.χ₄_nat_one_mod_four pm] at power
  exact (neg_one_pow_eq_one_iff_even (by decide : (-1:ℤ)≠1)).mp power

private theorem two_power_order {p k : ℕ} (hp : p.Prime) (h2 : p≠2) {y : ZMod p}
    (neg : y^(2^k)= -1) : 2^(k+1) ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have nz : y≠0 := by
    intro eq
    rw [eq,zero_pow (by positivity)] at neg
    exact one_ne_zero (neg_eq_zero.mp neg.symm)
  have top : y^(2^(k+1))=1 := by rw [pow_succ,pow_mul,neg]; ring
  have ord : orderOf y=2^(k+1) := orderOf_eq_prime_pow (neg ▸ nontrivial_neg hp h2) top
  exact ord ▸ ZMod.orderOf_dvd_card_sub_one nz

/-- For e = 2^k m with m odd, the congruence of q decides whether the
2-primary part of p-1 is exactly 2^(k+1), or is a multiple of 2^(k+2). -/
theorem layer {p q e k m : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p≠2) (hq2 : q≠2)
    (sends : q ∣ p+1) (receives : p ∣ q^e+1) (de : e=2^k*m) (mo : Odd m) :
    2^(k+1) ∣ p-1 ∧ (2^(k+2) ∣ p-1 ↔ q%4=1) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have pm := (reciprocal_mod_four hp hq hp2 hq2 sends receives).1
  have sym : legendreSym p (q:ℤ)=ZMod.χ₄ q :=
    (legendreSym.quadratic_reciprocity_one_mod_four (p:=p) (q:=q) pm hq2).symm.trans (minus_symbol hq2 sends)
  have neg : ((q:ZMod p)^m)^(2^k) = -1 := by
    have z := zneg receives
    push_cast at z
    simpa only [←pow_mul,Nat.mul_comm m (2^k),←de] using z
  have nonzero : (q:ZMod p)≠0 := by
    intro h
    rw [h,zero_pow mo.pos.ne',zero_pow (by positivity)] at neg
    exact one_ne_zero (neg_eq_zero.mp neg.symm)
  refine ⟨two_power_order hp hp2 neg,?_,?_⟩
  · intro large
    by_contra no
    have qo := hq.mod_two_eq_one_iff_ne_two.mpr hq2
    have q3 : q%4=3 := by omega
    have euler := legendreSym.eq_pow p (q:ℤ)
    rw [sym,ZMod.χ₄_nat_three_mod_four q3] at euler
    push_cast at euler
    have yneg : ((q:ZMod p)^m)^(p/2) = -1 := by
      rw [←pow_mul,Nat.mul_comm,pow_mul,←euler,mo.neg_one_pow]
    obtain ⟨v,hv⟩ := large
    have half : p/2=2^(k+1)*v := by
      rw [show k+2=k+1+1 by omega,pow_succ,Nat.mul_right_comm (2^(k+1)) 2 v] at hv
      have h2 := hp.two_le
      omega
    have yes : ((q:ZMod p)^m)^(p/2)=1 := by rw [half,pow_mul,pow_succ,pow_mul,neg]; simp
    exact nontrivial_neg hp hp2 (yneg.symm.trans yes)
  · intro q1
    have one := sym.trans (ZMod.χ₄_nat_one_mod_four q1)
    obtain ⟨b,hb⟩ := (legendreSym.eq_one_iff' p nonzero).mp one
    have top : (b^m)^(2^(k+1)) = -1 := by
      rw [←pow_two] at hb
      rw [hb,←pow_mul,←pow_mul] at neg
      rw [←pow_mul,show m * 2^(k+1) = 2*(m*2^k) by rw [pow_succ]; ring]
      exact neg
    exact two_power_order hp hp2 top
end ReciprocalDonor


open Finset
namespace DonorSources
theorem in_repeated {q n : ℕ} (hq : q.Prime) (h : q∣∏ p ∈ (n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)), p ^ n.factorization p) : q ∈ n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1) := by
  obtain ⟨r,hr,hd⟩ := ((Nat.prime_iff.mp hq).dvd_finsetProd_iff _).mp h
  have prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
  have eq := (Nat.prime_dvd_prime_iff_eq hq prime).mp (hq.dvd_of_dvd_pow hd)
  exact eq ▸ hr

theorem unique_source {p n : ℕ} (ps : p∈n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1))
    (E : (∏ r∈n.primeFactors, (1+r^n.factorization r)) = 2*n) : ∃ r, (r ∈ n.primeFactors ∧ p ∣ 1+r^n.factorization r) ∧ ∀ s, (s ∈ n.primeFactors ∧ p ∣ 1+s^n.factorization s) → s=r := by
  obtain ⟨mem,p2,pe⟩ := Finset.mem_filter.mp ps
  obtain ⟨pp,pn,nonzero⟩ := Nat.mem_primeFactors.mp mem
  have full : p ∣ ∏ r∈n.primeFactors, (1+r^n.factorization r) := E ▸ pn.trans (dvd_mul_left n 2)
  obtain ⟨r,hr,rd⟩ := ((Nat.prime_iff.mp pp).dvd_finsetProd_iff _).mp full
  refine ⟨r,⟨hr,rd⟩,?_⟩
  intro s hs
  obtain ⟨sm,sd⟩ := hs
  by_contra ne
  have sub : ({s,r}:Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with eq | rest
    · exact eq ▸ sm
    · exact (Finset.mem_singleton.mp rest) ▸ hr
  have mid := Finset.prod_dvd_prod_of_subset ({s,r}:Finset ℕ) n.primeFactors (fun x=>1+x^n.factorization x) sub
  rw [Finset.prod_insert (by simpa using ne),Finset.prod_singleton,E] at mid
  have square : p^2∣2*n := by rw [pow_two]; exact (Nat.mul_dvd_mul sd rd).trans mid
  have bound := (pp.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) nonzero)).mp square
  rw [Nat.factorization_mul (by decide) nonzero,Finsupp.add_apply,Nat.prime_two.factorization,
      Finsupp.single_eq_of_ne p2,zero_add,pe] at bound
  omega

theorem simple_edge {n r p : ℕ} (sr : r∈n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)) (sp : p∈n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)) (edge : (r ∈ n.primeFactors ∧ p ∣ 1+r^n.factorization r)) :
    2*p ≤ r+1 ∧ p ∣ r+1 := by
  obtain ⟨rm,r2,re⟩ := Finset.mem_filter.mp sr
  obtain ⟨pm,p2,_⟩ := Finset.mem_filter.mp sp
  have rp := Nat.prime_of_mem_primeFactors rm
  have pp := Nat.prime_of_mem_primeFactors pm
  have odd := rp.mod_two_eq_one_iff_ne_two.mpr r2
  have d2 : 2∣r+1 := by omega
  have pd : p∣r+1 := by simpa [re,Nat.add_comm] using edge.2
  have cp : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two pp).mpr p2.symm
  exact ⟨Nat.le_of_dvd (Nat.succ_pos r) (cp.mul_dvd_of_dvd_of_dvd d2 pd),pd⟩

theorem high_order {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (large : q^q<p) (qnp : q<p) :
    q < orderOf (q:ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  have nz : (q:ZMod p)≠0 := by
    intro eq
    have h := Nat.le_of_dvd hq.pos ((ZMod.natCast_eq_zero_iff q p).mp eq)
    omega
  by_contra notlarge
  let o := orderOf (q:ZMod p)
  have opos : 0<o := Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one nz) (Nat.sub_pos_of_lt hp.one_lt) 
  have eq : (q:ZMod p)^o = 1 := pow_orderOf_eq_one _
  have bound : q^o ≤ q^q := Nat.pow_le_pow_right hq.pos (by omega)
  have qpos : 0 < q^o := pow_pos hq.pos _
  have more : 1 < q^o := one_lt_pow₀ hq.one_lt opos.ne'
  have cast : ((q^o-1:ℕ):ZMod p)=0 := by rw [Nat.cast_sub (by omega),Nat.cast_pow,Nat.cast_one,eq,sub_self]
  have small := Nat.le_of_dvd (by omega : 0<q^o-1) ((ZMod.natCast_eq_zero_iff ..).mp cast)
  omega
end DonorSources

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R1
open DonorSources
open Classical

/-- Large donors supplied by 2 or a repeated prime other than q. -/
def H1 : Prop :=
  ∀ q : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let R := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
    4≤S.card → q∈R →
      ((S.filter (fun p => q∣p+1)).filter (fun p => q^q<p ∧
        (∃ r∈n.primeFactors, r≠q ∧ (r=2 ∨ r∈R) ∧ p∣1+r^n.factorization r))).card ≤ K

/-- Large donors supplied by a larger simple prime, at least 2p-1. -/
def H2 : Prop :=
  ∀ q : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let R := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
    4≤S.card → q∈R →
      ((S.filter (fun p => q∣p+1)).filter (fun p => q^q<p ∧
        (∃ r∈S, 2*p≤r+1 ∧ p∣r+1))).card ≤ K

/-- Large reciprocal donors with order greater than q and the indicated 2-adic layer. -/
def H3 : Prop :=
  ∀ q : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let R := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
    4≤S.card → q∈R →
      ((S.filter (fun p => q∣p+1)).filter (fun p => q^q<p ∧
        (p∣1+q^n.factorization q ∧ p%4=1 ∧ (q%4=3 → Even (n.factorization q)) ∧
      q<orderOf (q:ZMod p) ∧ ∃ k m : ℕ, Odd m ∧ n.factorization q=2^k*m ∧
        2^(k+1)∣p-1 ∧ (2^(k+2)∣p-1 ↔ q%4=1)))).card ≤ K

theorem classify {n q p : ℕ} (qr : q∈n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)) (don : p∈(n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)).filter (fun p => q∣p+1)) (large : q^q<p)
    (E : (∏ r∈n.primeFactors, (1+r^n.factorization r)) = 2*n) :
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let R := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
    (∃ r∈n.primeFactors, r≠q ∧ (r=2 ∨ r∈R) ∧ p∣1+r^n.factorization r) ∨ (∃ r∈S, 2*p≤r+1 ∧ p∣r+1) ∨ (p∣1+q^n.factorization q ∧ p%4=1 ∧ (q%4=3 → Even (n.factorization q)) ∧
      q<orderOf (q:ZMod p) ∧ ∃ k m : ℕ, Odd m ∧ n.factorization q=2^k*m ∧
        2^(k+1)∣p-1 ∧ (2^(k+2)∣p-1 ↔ q%4=1)) := by
  dsimp only
  obtain ⟨qs,q2,_⟩ := Finset.mem_filter.mp qr
  obtain ⟨ps,d⟩ := Finset.mem_filter.mp don
  obtain ⟨pm,p2,_⟩ := Finset.mem_filter.mp ps
  have hp := Nat.prime_of_mem_primeFactors pm
  have hq := Nat.prime_of_mem_primeFactors qs
  obtain ⟨r,hr⟩ := unique_source ps E
  by_cases eq : r=q
  · subst r
    have recv : p∣q^(n.factorization q)+1 := by simpa [Nat.add_comm] using hr.1.2
    obtain ⟨one,even⟩ := ReciprocalDonor.reciprocal_mod_four hp hq p2 q2 d recv
    have ex : n.factorization q≠0 := by
      intro zero
      have sq : p∣2 := by simpa [zero] using recv
      exact p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp sq)
    obtain ⟨k,m,odd,form⟩ := Nat.exists_eq_two_pow_mul_odd ex
    have layer := ReciprocalDonor.layer hp hq p2 q2 d recv form odd
    have qle : q≤q^q := by simpa using Nat.pow_le_pow_right hq.pos hq.one_lt.le
    exact Or.inr (Or.inr ⟨hr.1.2,one,even,high_order hp hq large (lt_of_le_of_lt qle large),k,m,odd,form,layer⟩)
  · by_cases rs : r∈n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    · have edge := simple_edge rs ps hr.1
      exact Or.inr (Or.inl ⟨r,rs,edge.1,edge.2⟩)
    · refine Or.inl ⟨r,hr.1.1,eq,?_,hr.1.2⟩
      by_cases r2 : r=2
      · exact Or.inl r2
      · exact Or.inr (Finset.mem_filter.mpr ⟨hr.1.1,r2,fun e => rs (Finset.mem_filter.mpr ⟨hr.1.1,r2,e⟩)⟩)


theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1.H3 := by
  intro h1 h2 h3 balance _ q
  obtain ⟨A,ha⟩ := h1 q
  obtain ⟨B,hb⟩ := h2 q
  obtain ⟨C,hc⟩ := h3 q
  refine ⟨q^q+1+A+B+C,?_⟩
  intro n perf
  let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
  let R := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
  let D := S.filter (fun p => q∣p+1)
  let external := D.filter (fun p => q^q<p ∧ (∃ r∈n.primeFactors, r≠q ∧ (r=2 ∨ r∈R) ∧ p∣1+r^n.factorization r))
  let larger := D.filter (fun p => q^q<p ∧ (∃ r∈S, 2*p≤r+1 ∧ p∣r+1))
  let reciprocal := D.filter (fun p => q^q<p ∧ (p∣1+q^n.factorization q ∧ p%4=1 ∧ (q%4=3 → Even (n.factorization q)) ∧
      q<orderOf (q:ZMod p) ∧ ∃ k m : ℕ, Odd m ∧ n.factorization q=2^k*m ∧
        2^(k+1)∣p-1 ∧ (2^(k+2)∣p-1 ↔ q%4=1)))
  change 4≤S.card → q.Prime → q∣(∏ p∈R, p^n.factorization p) → D.card ≤ q^q+1+A+B+C
  intro many qp div
  have qr := in_repeated qp div
  have incl : D ⊆ ((Finset.range (q^q+1) ∪ external) ∪ larger) ∪ reciprocal := by
    intro p mem
    simp only [Finset.mem_union,Finset.mem_range]
    by_cases big : q^q<p
    · rcases classify qr mem big (balance n perf).2 with one | two | three
      · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨mem,big,one⟩)))
      · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨mem,big,two⟩))
      · exact Or.inr (Finset.mem_filter.mpr ⟨mem,big,three⟩)
    · exact Or.inl (Or.inl (Or.inl (by omega)))
  calc
    _ ≤ _ := Finset.card_le_card incl
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    _ ≤ q^q+1+A+B+C := by
      rw [Finset.card_range]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (ha n perf many qr) _) (hb n perf many qr)) (hc n perf many qr)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R1
