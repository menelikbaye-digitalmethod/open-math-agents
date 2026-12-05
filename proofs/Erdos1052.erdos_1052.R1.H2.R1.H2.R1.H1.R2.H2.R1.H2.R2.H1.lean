import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R2
import Mathlib

/-! Signed smooth-number sums and the normalized unitary abundancy identity.
The leaf parity argument appears in team note 340605. -/

-- uses note #340605
namespace ThinDonorParity

open Finset

/-- The residue of the odd part fixes the parity of the exponent of two. -/
theorem exponent_parity {q k u : ℕ} (hq : q%3=1) (shape : q+1=2^k*u) :
    (u%3=1 ∧ k%2=1) ∨ (u%3=2 ∧ k%2=0) := by
  have clock (j : ℕ) : 2^(2*j)%3=1 := by
    rw [pow_mul]
    change 4^j ≡ 1 [MOD 3]
    simpa using (show 4 ≡ 1 [MOD 3] by decide).pow j
  have res : (2^k*u)%3=2 := by rw [← shape]; omega
  rw [Nat.mul_mod] at res
  by_cases h : k%2=0
  · have ke : k=2*(k/2) := by omega
    have e : 2^k%3=1 := ke ▸ clock (k/2)
    rw [e] at res
    right; omega
  · have ke : k=2*(k/2)+1 := by omega
    have e : 2^k%3=2 := by rw [ke, pow_succ, Nat.mul_mod, clock]
    rw [e] at res
    left; omega

private theorem quarter_sum (I : Finset ℕ) : ∑ j ∈ I, (1/4:ℚ)^j ≤ 4/3 := by
  let M := I.sup id + 1
  have sub : I ⊆ range M := fun j hj => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hj))
  calc
    _ ≤ ∑ j ∈ range M, (1/4:ℚ)^j :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ (1/4:ℚ)^0 / (1-1/4) := by
      rw [range_eq_Ico]
      exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = 4/3 := by norm_num

private theorem row_mass (Q : Finset ℕ) (j : ℕ → ℕ) {r : ℕ} (pos : 0<r)
    (form : ∀ q ∈ Q, q+1=4^(j q)*r) :
    ∑ q ∈ Q, 2/((q:ℚ)+1) ≤ 8/(3*(r:ℚ)) := by
  have inj : ∀ a ∈ Q, ∀ b ∈ Q, j a=j b → a=b := by
    intro a ha b hb eq
    exact Nat.add_right_cancel ((form a ha).trans (by simpa only [eq] using (form b hb).symm))
  have hpos : (0:ℚ)<r := by exact_mod_cast pos
  calc
    _ = ∑ i ∈ Q.image j, (2/(r:ℚ))*(1/4:ℚ)^i := by
      rw [sum_image inj]
      apply sum_congr rfl
      intro q hq
      have eq : (q:ℚ)+1=4^(j q)*(r:ℚ) := by exact_mod_cast form q hq
      rw [eq, one_div_pow]
      field_simp
    _ = (2/(r:ℚ)) * ∑ i ∈ Q.image j, (1/4:ℚ)^i := (mul_sum ..).symm
    _ ≤ (2/(r:ℚ))*(4/3) := mul_le_mul_of_nonneg_left (quarter_sum _) (by positivity)
    _ = 8/(3*(r:ℚ)) := by ring

/-- A finite collection with one fixed odd part satisfies the split geometric bound. -/
theorem fiber (Q : Finset ℕ) (k : ℕ → ℕ) {u : ℕ} (hu : 0<u)
    (spec : ∀ q ∈ Q, 0<k q ∧ q%3=1 ∧ q+1=2^(k q)*u) :
    ∑ q ∈ Q, 2/((q:ℚ)+1) ≤ (if u%3=1 then 4/3 else 2/3) * (1/(u:ℚ)) := by
  let start : ℕ := if u%3=1 then 1 else 2
  let j (q : ℕ) := (k q-start)/2
  have form (q : ℕ) (hq : q∈Q) : q+1=4^(j q)*(2^start*u) := by
    obtain ⟨hk,hr,hs⟩ := spec q hq
    have phases := exponent_parity hr hs
    have eq : k q=2*j q+start := by
      dsimp only [j,start]
      split <;> omega
    calc
      _ = 2^(k q)*u := hs
      _ = 2^(2*j q+start)*u := by rw [← eq]
      _ = 4^(j q)*(2^start*u) := by rw [pow_add, pow_mul]; ring
  have h := row_mass Q j (by positivity : 0<2^start*u) form
  refine h.trans (le_of_eq ?_)
  have up : (0:ℚ)<u := by exact_mod_cast hu
  dsimp only [start]
  split <;> push_cast <;> norm_num <;> ring

/-- Sum the losses over the distinct odd parts present in the finite set of leaves. -/
theorem split_mass (L : Finset ℕ) (u k : ℕ → ℕ)
    (spec : ∀ q ∈ L, 0<u q ∧ 0<k q ∧ q%3=1 ∧ q+1=2^(k q)*u q) :
    ∑ q ∈ L, 2/((q:ℚ)+1) ≤
      ∑ d ∈ L.image u, (if d%3=1 then 4/3 else 2/3)*(1/(d:ℚ)) := by
  rw [← sum_fiberwise_of_maps_to (g:=u) (t:=L.image u) (fun q hq => mem_image_of_mem _ hq)]
  apply sum_le_sum
  intro d hd
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hd
  apply fiber _ k (spec r hr).1
  intro q hq
  rcases mem_filter.mp hq with ⟨hql,eq⟩
  simpa only [← eq] using (spec q hql).2

end ThinDonorParity

namespace ThinSignedEuler
open Finset

def weight (A B : ℚ) (u : ℕ) : ℚ := if u%3=1 then A else B

/-- The real-valued character modulo three, with rational codomain. -/
def chi3 (u : ℕ) : ℚ := if u%3=1 then 1 else if u%3=2 then -1 else 0

/-- Extending a smooth number by all powers of p transforms its two initial weights. -/
private def liftWeight (p : ℕ) (A B : ℚ) : ℚ :=
  (A + (1/(p:ℚ)) * (if p%3=1 then A else B)) / (1-(1/(p:ℚ))^2)

private theorem periodic_sum (x : ℚ) (x0 : 0≤x) (x1 : x<1)
    (f : ℕ→ℚ) (f0 : ∀ n, 0≤f n) (period : ∀ n, f (n+2)=f n) (J : Finset ℕ) :
    ∑ n∈J,f n*x^n ≤ (f 0+x*f 1)/(1-x^2) := by
  let H (n : ℕ) := (f n+x*f (n+1))/(1-x^2)
  have dpos : 0<1-x^2 := by nlinarith [mul_pos (sub_pos.mpr x1) (show 0<1+x by linarith)]
  have step (n : ℕ) : H n = f n+x*H (n+1) := by
    dsimp only [H]
    rw [period n]
    field_simp [dpos.ne'] <;> ring
  have telescope (M : ℕ) : (∑ n∈range M,f n*x^n)+H M*x^M=H 0 := by
    induction M with
    | zero => simp
    | succ m ih =>
      calc
        _ = (∑ n∈range m,f n*x^n)+(f m+x*H (m+1))*x^m := by
          rw [sum_range_succ,pow_succ]
          ring
        _ = _ := by rw [← step m,ih]
  let M := J.sup id+1
  have sub : J⊆range M := fun j hj => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hj))
  have rest : 0≤H M*x^M := mul_nonneg
    (div_nonneg (add_nonneg (f0 _) (mul_nonneg x0 (f0 _))) dpos.le) (pow_nonneg x0 _)
  exact (sum_le_sum_of_subset_of_nonneg sub (fun n _ _ => mul_nonneg (f0 n) (pow_nonneg x0 n))).trans
    (by have := telescope M; change _ ≤ H 0; linarith)

private theorem unit_res {v : ℕ} (h : v%3≠0) : v%3=1 ∨ v%3=2 := by omega

private theorem weight_mul {p v : ℕ} (hp : p%3≠0) (hv : v%3≠0) (A B : ℚ) :
    weight A B (p*v) = if p%3=1 then weight A B v else weight B A v := by
  unfold weight
  rw [Nat.mul_mod]
  rcases unit_res hp with h|h <;> rcases unit_res hv with g|g <;> simp [h,g]

private theorem square_period {p v : ℕ} (hp : p%3≠0) (A B : ℚ) (n : ℕ) :
    weight A B (p^(n+2)*v) = weight A B (p^n*v) := by
  have square : (p*p)%3=1 := by
    rw [Nat.mul_mod]
    rcases unit_res hp with h|h <;> simp [h]
  have phase : (p^(n+2)*v)%3=(p^n*v)%3 := by
    rw [show p^(n+2)*v=(p^n*v)*(p*p) by ring, Nat.mul_mod,square]
    simp
  simp only [weight,phase]

private theorem fiber {p v : ℕ} (hp : 2≤p) (p3 : p%3≠0) (v3 : v%3≠0)
    (A B : ℚ) (ha : 0≤A) (hb : 0≤B) (F : Finset ℕ) (j : ℕ→ℕ)
    (shape : ∀ u∈F,u=p^(j u)*v) :
    ∑ u∈F,weight A B u/(u:ℚ) ≤ weight (liftWeight p A B) (liftWeight p B A) v/(v:ℚ) := by
  let x := 1/(p:ℚ)
  let f (k : ℕ) := weight A B (p^k*v)
  have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
  have x0 : 0≤x := by dsimp [x]; positivity
  have x1 : x<1 := (div_lt_one (by linarith : (0:ℚ)<p)).mpr pp
  have inj : ∀ i∈F,∀ k∈F,j i=j k → i=k := by
    intro i hi k hk eq
    exact (shape i hi).trans (by simpa only [eq] using (shape k hk).symm)
  have h := periodic_sum x x0 x1 f (fun n => by dsimp only [f,weight]; split <;> assumption)
    (square_period p3 A B) (F.image j)
  have first : (f 0+x*f 1)/(1-x^2)=weight (liftWeight p A B) (liftWeight p B A) v := by
    simp only [f,pow_zero,pow_one,one_mul, weight_mul p3 v3]
    by_cases g : p%3=1 <;> by_cases t : v%3=1 <;> simp [weight,liftWeight,x,g,t]
  calc
    _ = (∑ n∈F.image j,f n*x^n)*(1/(v:ℚ)) := by
      rw [sum_image inj,sum_mul]
      apply sum_congr rfl
      intro u hu
      calc
        _ = weight A B (p^(j u)*v)/((p^(j u)*v : ℕ):ℚ) :=
          congrArg (fun t : ℕ => weight A B t/(t:ℚ)) (shape u hu)
        _ = _ := by simp only [f,x,Nat.cast_mul,Nat.cast_pow,
          div_eq_mul_inv,mul_inv_rev,one_mul]; ring
    _ ≤ _ := by
      rw [← first]
      simpa only [div_eq_mul_inv,one_mul] using
          mul_le_mul_of_nonneg_right h (show 0≤1/(v:ℚ) by positivity)

private theorem lift_nonneg {p : ℕ} (hp : 2≤p) {A B : ℚ} (ha : 0≤A) (hb : 0≤B) :
    0≤liftWeight p A B := by
  have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
  have x0 : (0:ℚ)≤1/p := by positivity
  have x1 : (1:ℚ)/p<1 := (div_lt_one (by linarith : (0:ℚ)<p)).mpr pp
  have dpos : 0<1-(1/(p:ℚ))^2 := by
    nlinarith [mul_pos (sub_pos.mpr x1) (show 0<(1:ℚ)+1/p by linarith)]
  exact div_nonneg (add_nonneg ha (mul_nonneg x0 (by split <;> assumption))) dpos.le

private theorem lift_diagonal {p : ℕ} (hp : 2≤p) (p3 : p%3≠0) (A B : ℚ) :
    liftWeight p A B+liftWeight p B A=(A+B)*((p:ℚ)/((p:ℚ)-1)) ∧
    liftWeight p A B-liftWeight p B A=(A-B)*((p:ℚ)/((p:ℚ)-chi3 p)) := by
  have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
  have p0 : (p:ℚ)≠0 := by linarith
  have pm : (p:ℚ)-1≠0 := by linarith
  have pp' : (p:ℚ)+1≠0 := by linarith
  have x1 : (1:ℚ)/p<1 := (div_lt_one (by linarith : (0:ℚ)<p)).mpr pp
  have dn : 1-(1/(p:ℚ))^2≠0 := ne_of_gt (by
    nlinarith [mul_pos (sub_pos.mpr x1) (show 0<(1:ℚ)+1/p by positivity)])
  have sqnz : -1+(p:ℚ)^2 ≠ 0 := by
    nlinarith [mul_pos (sub_pos.mpr pp) (show 0<(p:ℚ)+1 by linarith)]
  rcases unit_res p3 with r|r <;> norm_num [liftWeight,chi3,r] <;>
    constructor <;> field_simp [p0,pm,pp',dn] <;> ring_nf <;> field_simp [sqnz] <;> ring

private def Supported (S : Finset ℕ) (n : ℕ) : Prop :=
  n≠0 ∧ ∀ p : ℕ,p.Prime → p∣n → p∈S

/-- The exact Euler-product majorant for a finite subset of the positive S-smooth
numbers. A and B respectively weight the residues one and two modulo three. -/
theorem smooth_bound (S U : Finset ℕ) (hS : ∀ p∈S,p.Prime ∧ p≠3)
    (hU : ∀ u∈U,u≠0 ∧ ∀ p : ℕ,p.Prime → p∣u → p∈S)
    (A B : ℚ) (ha : 0≤A) (hb : 0≤B) :
    ∑ u∈U,weight A B u/(u:ℚ) ≤
      (A+B)/2 * (∏ p∈S,(p:ℚ)/((p:ℚ)-1)) +
      (A-B)/2 * (∏ p∈S,(p:ℚ)/((p:ℚ)-chi3 p)) := by
  change ∀ u∈U,Supported S u at hU
  induction S using Finset.induction_on generalizing U A B with
  | empty =>
    have sub : U ⊆ {1} := by
      intro u hu
      by_contra hn
      have ne : u≠1 := fun eq => hn (mem_singleton.mpr eq)
      exact notMem_empty _ ((hU u hu).2 _ (Nat.minFac_prime ne) (Nat.minFac_dvd u))
    calc
      _ ≤ ∑ u∈({1}:Finset ℕ),weight A B u/(u:ℚ) :=
        sum_le_sum_of_subset_of_nonneg sub (fun u _ _ => div_nonneg (by unfold weight; split <;> assumption) (Nat.cast_nonneg _))
      _ = _ := by simp [weight]; ring
  | @insert p S np ih =>
    have prime := (hS p (mem_insert_self ..)).1
    have p3 : p%3≠0 := fun e => (hS p (mem_insert_self ..)).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp (Nat.dvd_of_mod_eq_zero e)).symm
    have primes (r) (hr : r∈S) := hS r (mem_insert_of_mem hr)
    let v (u : ℕ) := u / p^u.factorization p
    let j (u : ℕ) := u.factorization p
    let V := U.image v
    have smooth (w) (hw : w∈V) : Supported S w := by
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
      have h := hU u hu
      exact ⟨(Nat.ordCompl_pos p h.1).ne',fun r pr hr => by
        rcases mem_insert.mp (h.2 r pr (hr.trans (Nat.ordCompl_dvd u p))) with eq|member
        · subst r
          exact False.elim ((Nat.not_dvd_ordCompl prime h.1) hr)
        · exact member⟩
    have strip (w) (hw : w∈V) :
        ∑ u∈U.filter (fun u => v u=w),weight A B u/(u:ℚ) ≤
          weight (liftWeight p A B) (liftWeight p B A) w/(w:ℚ) := by
      have w3 : w%3≠0 := fun e =>
        (primes 3 ((smooth w hw).2 3 Nat.prime_three (Nat.dvd_of_mod_eq_zero e))).2 rfl
      apply fiber prime.two_le p3 w3 A B ha hb _ j
      intro u hu
      have e : u=p^(j u)*v u := (Nat.ordProj_mul_ordCompl_eq_self u p).symm
      rw [(mem_filter.mp hu).2] at e
      exact e
    rw [← sum_fiberwise_of_maps_to (g:=v) (t:=V) (fun u hu => mem_image_of_mem _ hu)]
    refine (sum_le_sum strip).trans ?_
    refine (ih V primes _ _ (lift_nonneg prime.two_le ha hb) (lift_nonneg prime.two_le hb ha) smooth).trans (le_of_eq ?_)
    obtain ⟨addw,subw⟩ := lift_diagonal prime.two_le p3 A B
    rw [addw,subw,prod_insert np,prod_insert np]
    ring

/-- Omitting the unit removes its full residue-one weight from the bound. -/
theorem nontrivial_bound (S U : Finset ℕ) (hS : ∀ p∈S,p.Prime ∧ p≠3)
    (hU : ∀ u∈U,u≠0 ∧ ∀ p : ℕ,p.Prime → p∣u → p∈S) (one : 1∉U)
    (A B : ℚ) (ha : 0≤A) (hb : 0≤B) :
    ∑ u∈U,weight A B u/(u:ℚ) ≤
      (A+B)/2 * (∏ p∈S,(p:ℚ)/((p:ℚ)-1)) +
      (A-B)/2 * (∏ p∈S,(p:ℚ)/((p:ℚ)-chi3 p)) - A := by
  have h := smooth_bound S (insert 1 U) hS (fun u hu => by
    rcases mem_insert.mp hu with rfl|h
    · exact ⟨one_ne_zero,fun p pr d => ((not_le_of_gt pr.one_lt) (Nat.le_of_dvd one_pos d)).elim⟩
    · exact hU u h) A B ha hb
  rw [sum_insert one] at h
  simp only [Nat.cast_one,div_one,show weight A B 1=A by norm_num [weight]] at h
  linarith

end ThinSignedEuler

namespace ThinLeafComplement
open Finset

/-- The odd part of the successor of a leaf. -/
def oddPart (q : ℕ) : ℕ := (q+1)/2^(q+1).factorization 2

/-- The signed Euler loss bound for simple leaves whose odd parts have support in S. -/
def lossBound (S : Finset ℕ) : ℚ :=
  (∏ p∈S,(p:ℚ)/((p:ℚ)-1)) +
    (1/3:ℚ)*(∏ p∈S,(p:ℚ)/((p:ℚ)-ThinSignedEuler.chi3 p)) - 4/3

theorem signed_mass (S L : Finset ℕ) (hS : ∀ p∈S,p.Prime ∧ p≠3)
    (leaves : ∀ q∈L, 2∣q+1 ∧ q%3=1 ∧ 1<oddPart q ∧
      ∀ r : ℕ, r.Prime → r∣oddPart q → r∈S) :
    ∑ q∈L,2/((q:ℚ)+1) ≤ lossBound S := by
  let k (q : ℕ) := (q+1).factorization 2
  have spec (q) (hq : q∈L) : 0<oddPart q ∧ 0<k q ∧ q%3=1 ∧ q+1=2^(k q)*oddPart q :=
    ⟨by have := (leaves q hq).2.2.1; omega,
      Nat.prime_two.factorization_pos_of_dvd (by omega) (leaves q hq).1,
      (leaves q hq).2.1,(Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm⟩
  have smooth (d) (hd : d∈L.image oddPart) : d≠0 ∧ ∀ r : ℕ,r.Prime → r∣d → r∈S := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
    exact ⟨(spec q hq).1.ne',(leaves q hq).2.2.2⟩
  have ne : 1∉L.image oddPart := by
    intro h
    obtain ⟨q,hq,eq⟩ := mem_image.mp h
    have := (leaves q hq).2.2.1
    omega
  have hb := ThinSignedEuler.nontrivial_bound S (L.image oddPart) hS smooth ne
    (4/3) (2/3) (by norm_num) (by norm_num)
  refine (ThinDonorParity.split_mass L oddPart k spec).trans ?_
  calc
    _ = ∑ d∈L.image oddPart,ThinSignedEuler.weight (4/3) (2/3) d/(d:ℚ) := by
      simp only [ThinSignedEuler.weight,div_eq_mul_inv,one_mul]
    _ ≤ _ := by
      simpa only [lossBound,show ((4/3+2/3)/2:ℚ)=1 by norm_num,
        show ((4/3-2/3)/2:ℚ)=1/3 by norm_num,one_mul] using hb

/-- The normalized actual balance, using the R1 product identity. The same formula
is OMA.R_Erdos1052_erdos_1052_R2_H1_R3.balance_weight on the R2 branch. -/
theorem normalized {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p∈n.primeFactors, (1+1/(p:ℚ)^n.factorization p) = 2 := by
  have hn0 : (n:ℚ)≠0 := by exact_mod_cast hn.2.ne'
  have num : (∏ p∈n.primeFactors,(1+(p:ℚ)^n.factorization p)) = 2*n := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have den : (∏ p∈n.primeFactors,(p:ℚ)^n.factorization p) = n := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn.2.ne'
  calc
    _ = ∏ p∈n.primeFactors,(1+(p:ℚ)^n.factorization p)/(p:ℚ)^n.factorization p := by
      apply prod_congr rfl
      intro p hp
      have hq : (0:ℚ)<p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      rw [add_div,div_self (pow_pos hq _).ne',add_comm]
    _ = 2 := by rw [prod_div_distrib,num,den]; field_simp

/-- The loss from removing all simple factors is at most the sum of their individual losses. -/
private theorem finite_loss (L : Finset ℕ) :
    2 ≤ (∑ q∈L,2/((q:ℚ)+1)) + 2*∏ q∈L,((q:ℚ)/((q:ℚ)+1)) := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert q L hq ih =>
    have prob : (∏ r∈L,((r:ℚ)/((r:ℚ)+1))) ≤ 1 := prod_le_one
      (fun r _ => by positivity) (fun r _ => (div_le_one (by positivity)).mpr (by linarith))
    have step := mul_nonneg (show 0≤1/((q:ℚ)+1) by positivity) (sub_nonneg.mpr prob)
    have same : (q:ℚ)/((q:ℚ)+1) = 1-1/((q:ℚ)+1) := by
      field_simp [show (q:ℚ)+1≠0 by positivity]
      ring
    rw [sum_insert hq,prod_insert hq,same]
    rw [show 2/((q:ℚ)+1)=2*(1/((q:ℚ)+1)) by ring]
    nlinarith

theorem of_balance {n : ℕ} (L : Finset ℕ) (sub : L⊆n.primeFactors)
    (simple : ∀ q∈L,n.factorization q=1) {D : ℚ} (mass : ∑ q∈L,2/((q:ℚ)+1)≤D)
    (balance : ∏ p∈n.primeFactors,(1+1/(p:ℚ)^n.factorization p)=2) :
    2-D ≤ ∏ p∈n.primeFactors \ L,(1+1/(p:ℚ)^n.factorization p) := by
  let f (p : ℕ) := 1+1/(p:ℚ)^n.factorization p
  let g (q : ℕ) := (q:ℚ)/((q:ℚ)+1)
  have bal : ∏ p∈n.primeFactors,f p=2 := balance
  have cancel : (∏ q∈L,f q)*(∏ q∈L,g q)=1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one (fun q hq => ?_)
    have hp : (0:ℚ)<q := by exact_mod_cast (Nat.prime_of_mem_primeFactors (sub hq)).pos
    simp only [f,g,simple q hq,pow_one]
    field_simp [hp.ne',show (q:ℚ)+1≠0 by positivity]
  have rest : (∏ p∈n.primeFactors \ L,f p)=2*∏ q∈L,g q := by
    calc
      _ = (∏ p∈n.primeFactors \ L,f p)*((∏ q∈L,f q)*(∏ q∈L,g q)) := by rw [cancel,mul_one]
      _ = _ := by rw [← mul_assoc,prod_sdiff sub,bal]
  change 2-D ≤ ∏ p∈n.primeFactors \ L,f p
  rw [rest]
  dsimp only [g]
  linarith [finite_loss L]

/-- The part of a unitary perfect number's abundancy outside any finite collection of
simple leaves is at least two minus its signed smooth-support loss bound. -/
theorem of_unitary_perfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (S L : Finset ℕ)
    (hS : ∀ p∈S,p.Prime ∧ p≠3) (sub : L⊆n.primeFactors) (simple : ∀ q∈L,n.factorization q=1)
    (leaves : ∀ q∈L, 2∣q+1 ∧ q%3=1 ∧ 1<oddPart q ∧
      ∀ r : ℕ,r.Prime → r∣oddPart q → r∈S) :
    2-lossBound S ≤ ∏ p∈n.primeFactors \ L,(1+1/(p:ℚ)^n.factorization p) :=
  of_balance L sub simple (signed_mass S L hS leaves) (normalized hn)

end ThinLeafComplement

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R2.H1 := by
  intro n hn S L hS sub simple leaves
  exact ThinLeafComplement.of_unitary_perfect hn S L hS sub simple leaves
