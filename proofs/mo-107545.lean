import OMAStatements.S_mo_107545

/-! The converse follows the polynomial method of Alexander Kalmynin, arXiv:2504.10202. -/
namespace PaleyDifferenceSets
open Polynomial OMA.S_mo_107545
open scoped Pointwise

private theorem counting {p d:ℕ} [Fact p.Prime] (pd:p=2*d+1) (A:Finset (ZMod p))
    (eq:(A:Set (ZMod p))-(A:Set (ZMod p))=squares p) :
    A.Nonempty ∧ A.card≤d+1 ∧ d≤A.card*(A.card-1) := by
  classical
  let f (i:Fin (d+1)) := (i.val:ZMod p)^2
  have inj : Function.Injective f := by
    intro i j h
    change (i.val:ZMod p)^2=(j.val:ZMod p)^2 at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
    · have h' := congrArg ZMod.val e
      simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (show i.val<p by omega),Nat.mod_eq_of_lt (show j.val<p by omega)] at h'
      exact Fin.ext h'
    · have s : ((i.val+j.val:ℕ):ZMod p)=0 := by push_cast; rw [e]; ring
      have h' := (ZMod.natCast_eq_zero_iff _ _).mp s
      have hi := i.isLt; have hj := j.isLt
      have z : i.val+j.val=0 := by by_contra hz; have := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h'; omega
      exact Fin.ext (by omega)
  let Q := Finset.univ.image f
  have mem (x:ZMod p) : x∈Q ↔ x∈squares p := by
    constructor
    · intro h; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h; exact ⟨_,rfl⟩
    · rintro ⟨y,rfl⟩
      by_cases h:y.val≤d
      · exact Finset.mem_image.mpr ⟨⟨y.val,by omega⟩,Finset.mem_univ _,by simp [f]⟩
      · have hy := y.val_lt
        refine Finset.mem_image.mpr ⟨⟨p-y.val,by omega⟩,Finset.mem_univ _,?_⟩
        simp [f,Nat.cast_sub (le_of_lt hy)]
  have card : Q.card=d+1 := by simp [Q,Finset.card_image_of_injective _ inj]
  have zero : (0:ZMod p)∈(A:Set (ZMod p))-(A:Set (ZMod p)) := by rw [eq]; exact ⟨0,by simp⟩
  obtain ⟨b,hb,_,_,_⟩ := zero
  have size := Finset.card_le_card_of_injOn (s:=A) (t:=Q) (fun x => x-b)
    (fun x hx => (mem _).mpr (eq ▸ (show x-b∈(A:Set (ZMod p))-(A:Set (ZMod p)) from ⟨x,hx,b,hb,rfl⟩)))
    (fun x _ y _ h => sub_left_inj.mp h)
  have cover : Q ⊆ insert 0 (A.offDiag.image (fun xy => xy.1-xy.2)) := by
    intro x hx
    by_cases h:x=0
    · simp [h]
    · apply Finset.mem_insert_of_mem
      have H : x∈(A:Set (ZMod p))-(A:Set (ZMod p)) := eq.symm ▸ (mem _).mp hx
      obtain ⟨u,hu,v,hv,rfl⟩ := H
      exact Finset.mem_image.mpr ⟨(u,v),Finset.mem_offDiag.mpr ⟨hu,hv,sub_ne_zero.mp h⟩,rfl⟩
  have bound := (Finset.card_le_card cover).trans (Finset.card_insert_le ..)
  have size' := Finset.card_image_le (s:=A.offDiag) (f:=fun xy => xy.1-xy.2)
  rw [Finset.offDiag_card] at size'
  exact ⟨⟨b,hb⟩,card ▸ size,by rw [Nat.mul_sub,Nat.mul_one]; omega⟩

private noncomputable def wt {F:Type*} [Field F] [DecidableEq F] (A:Finset F) (a:F) :=
  (∏b∈A.erase a,(a-b))⁻¹
private noncomputable def P {F:Type*} [Field F] (A:Finset F) : F[X] :=
  ∏a∈A,(X+C a)
private noncomputable def H {F:Type*} [Field F] [DecidableEq F] (A:Finset F) (N:ℕ) : F[X] :=
  (∑a∈A,C (wt A a)*(X+C a)^N)-1

private theorem moment {F:Type*} [Field F] [DecidableEq F] (A:Finset F) {r:ℕ}
    (m:A.card=r+1) (b:F) (k:ℕ) (hk:k≤r) :
    (∑a∈A,wt A a*(a+b)^k)=if k=r then 1 else 0 := by
  have hd : ((X+C b:F[X])^k).degree<A.card := by
    rw [degree_eq_natDegree (pow_ne_zero _ (X_add_C_ne_zero _)),natDegree_pow_X_add_C,m]; exact_mod_cast (show k<r+1 by omega)
  have hh := Lagrange.coeff_eq_sum (s:=A) (v:=id) Function.injective_id.injOn hd
  rw [m,Nat.add_sub_cancel,coeff_X_add_C_pow] at hh
  simp only [eval_pow,eval_add,eval_X,eval_C,id_eq,div_eq_mul_inv] at hh
  simp only [wt,mul_comm (∏ _∈_,_)⁻¹] 
  rw [←hh]; by_cases h:k=r
  · subst k; simp
  · simp [h,Nat.choose_eq_zero_of_lt (by omega : k<r)]

private theorem Hcoeff {F:Type*} [Field F] [DecidableEq F] (A:Finset F) (N k:ℕ) (b:F) :
    (taylor b (H A N)).coeff k=(N.choose k:F)*(∑a∈A,wt A a*(a+b)^(N-k))-(if k=0 then 1 else 0) := by
  classical
  simp only [H,map_sub,map_sum,taylor_mul,taylor_pow,taylor_C,map_add,taylor_X,taylor_one,
    coeff_sub,finsetSum_coeff,coeff_C_mul,←add_assoc]
  have add (a:F) : (X+C b:F[X])+C a=X+C (a+b) := by rw [map_add]; ring
  simp_rw [add,coeff_X_add_C_pow]
  rw [Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro _ _; ring
  · simpa only [map_one] using (coeff_one (R:=F) (n:=k))

private theorem total_deg {F:Type*} [Field F] (A:Finset F) : (P A).Monic ∧ (P A).natDegree=A.card := by
  classical
  have eq : P A=Lagrange.nodal A (fun x:F => -x) := by simp [P,Lagrange.nodal]
  rw [eq]; exact ⟨Lagrange.nodal_monic,Lagrange.natDegree_nodal⟩

/-- The nonzero square differences let us remove a power of degree d in each Taylor expansion. The resulting zero of order r at each node gives the sharp degree bound. -/
private theorem stepa {p d r:ℕ} [Fact p.Prime] (A:Finset (ZMod p)) (m:A.card=r+1)
    (hr:0<r) (hd:0<d) (np:r+d<p)
    (square:∀ a∈A,∀ b∈A,a≠b → (a-b)^d=1) :
    (P A^r ∣ H A (r+d)) ∧ (H A (r+d)).natDegree=d ∧
    (H A (r+d)).leadingCoeff=((r+d).choose d:ZMod p) := by
  classical
  let N := r+d
  have top : (H A N).coeff d=(N.choose d:ZMod p) := by
    have hh := Hcoeff A N d 0
    have mom := moment A m 0 r le_rfl
    simp at mom
    simpa [N,hd.ne',mom] using hh
  have ct : (N.choose d:ZMod p)≠0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mp ((Fact.out (p:=p.Prime)).coprime_choose_of_lt np (Nat.le_add_left _ _))
  have bigger (j:ℕ) (hj:d<j) : (H A N).coeff j=0 := by
    have hh := Hcoeff A N j 0
    rw [taylor_zero] at hh
    by_cases h:N<j
    · simpa [Nat.choose_eq_zero_of_lt h,show j≠0 by omega] using hh
    · have small : N-j<r := by dsimp [N]; omega
      rw [moment A m 0 _ small.le,if_neg small.ne,if_neg (by omega :j≠0)] at hh
      simpa using hh
  have ddeg := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr bigger) (top ▸ ct)
  refine ⟨?_,ddeg,by rwa [leadingCoeff,ddeg]⟩
  unfold P; rw [←Finset.prod_pow]
  apply Finset.prod_dvd_of_coprime
  · intro a _ b _ hab
    have hi := pairwise_coprime_X_sub_C (K:=ZMod p) (s:=fun x:ZMod p => -x) neg_injective hab
    simpa using hi.pow (m:=r) (n:=r)
  · intro b hb
    have divides : X^r ∣ taylor (-b) (H A N) := by
      apply X_pow_dvd_iff.mpr
      intro j hj
      rw [Hcoeff]
      have sums : (∑a∈A,wt A a*(a+ -b)^(N-j))=∑a∈A,wt A a*(a+ -b)^(r-j) := by
        apply Finset.sum_congr rfl; intro a ha
        have e : N-j=(r-j)+d := by dsimp [N]; omega
        by_cases h:a=b
        · subst a; simp [show N-j≠0 by omega,show r-j≠0 by omega]
        · rw [e,pow_add,←sub_eq_add_neg,square a ha b hb h,mul_one]
      rw [sums,moment A m (-b) _ (Nat.sub_le ..)]
      by_cases h:j=0
      · simp [h]
      · simp [h,show r-j≠r by omega]
    obtain ⟨Q,hQ⟩ := divides
    have eq := congrArg (taylor b) hQ
    exact ⟨taylor b Q,by simpa [taylor_taylor,taylor_mul,taylor_pow] using eq⟩

private theorem coeffprod {F:Type*} [Field F] (f g:F[X]) (k:ℕ) :
    (f*g).coeff k=∑i∈Finset.range (k+1),f.coeff i*g.coeff (k-i) := by
  rw [coeff_mul]; exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i*g.coeff j) k

private theorem powerjets {F:Type*} [Field F] (g:F[X]) (g0:g.coeff 0=1) (r:ℕ) :
    (g^r).coeff 0=1 ∧ (g^r).coeff 1=r*g.coeff 1 ∧
    2*(g^r).coeff 2=2*r*g.coeff 2+(r:F)*(r-1)*g.coeff 1^2 ∧
    6*(g^r).coeff 3=6*r*g.coeff 3+6*(r:F)*(r-1)*g.coeff 1*g.coeff 2+
      (r:F)*(r-1)*(r-2)*g.coeff 1^3 := by
  induction r with
  | zero => norm_num [coeff_one]
  | succ r ih =>
    obtain ⟨c0,c1,c2,c3⟩ := ih
    simp only [pow_succ g,coeffprod]
    norm_num [Finset.sum_range_succ,c0,c1,g0]
    repeat' constructor <;> first | assumption | ring | linear_combination c2 | linear_combination 3*g.coeff 1*c2+c3

private noncomputable def localProd {F:Type*} [Field F] (A:Finset F) (b:F) : F[X] :=
  ∏a∈A,(X+C (a-b))
private theorem loc_scale {F:Type*} [Field F] [DecidableEq F] (A:Finset F) (b:F) (hb:b∈A) :
    taylor (-b) (P A)=X*localProd (A.erase b) b := by
  classical
  rw [P,taylor_apply,prod_comp]
  have h (a:F) : (X+C a).comp (X+C (-b))=X+C (a-b) := by simp; ring
  simp_rw [h]
  rw [←Finset.mul_prod_erase A _ hb]; simp [localProd]

private theorem partial_id {F:Type*} [Field F] [DecidableEq F] (A:Finset F) {r:ℕ} (m:A.card=r+1) (b:F) :
    (∑a∈A,C (wt A a)*localProd (A.erase a) b)=C ((-1:F)^r) := by
  classical
  have ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have he := Lagrange.sum_basis (s:=A) (v:=id) Function.injective_id.injOn ne
  have sub (a:F) (ha:a∈A) :
      (Lagrange.basis A id a).comp (C b-X)=C ((-1:F)^r)*(C (wt A a)*localProd (A.erase a) b) := by
    unfold Lagrange.basis Lagrange.basisDivisor wt localProd
    simp only [prod_comp,mul_comp,C_comp,sub_comp,X_comp,id_eq]
    have hn (j:F) : C b-X-C j= -(X+C (j-b)) := by rw [map_sub]; ring
    simp_rw [hn]
    simp only [div_eq_mul_inv,Finset.prod_mul_distrib,Finset.prod_neg,Finset.card_erase_of_mem ha,m,Nat.add_sub_cancel,
      ←map_prod,Finset.prod_inv_distrib,map_pow,map_neg,map_one]
    ring
  have eq := congrArg (fun f:F[X] => f.comp (C b-X)) he
  simp only [sum_comp,one_comp] at eq
  rw [Finset.sum_congr rfl sub,← Finset.mul_sum] at eq
  calc
    _ = (C ((-1:F)^r))*(C ((-1:F)^r))*∑a∈A,C (wt A a)*localProd (A.erase a) b := by
      rw [←map_mul,←mul_pow]; simp
    _ = _ := by rw [mul_assoc,eq,mul_one]

private theorem removed {F:Type*} [Field F] [DecidableEq F] (A:Finset F) (a b:F) (ha:a∈A) :
    localProd A b=(X+C (a-b))*localProd (A.erase a) b := by
  unfold localProd; exact (Finset.mul_prod_erase _ _ ha).symm

private theorem divisor_jets {F:Type*} [Field F] (f g:F[X]) (u:F) (hu:u≠0)
    (h:f=(X+C u)*g) :
    g.coeff 0=f.coeff 0*u⁻¹ ∧
    g.coeff 1=f.coeff 1*u⁻¹-f.coeff 0*u⁻¹^2 ∧
    g.coeff 2=f.coeff 2*u⁻¹-f.coeff 1*u⁻¹^2+f.coeff 0*u⁻¹^3 := by
  rw [h,add_mul]
  simp [coeff_add,coeff_C_mul] <;> field_simp <;> ring_nf <;> simp

private noncomputable def sums {F:Type*} [Field F] [DecidableEq F] (A:Finset F) (b:F) (k:ℕ) :=
  ∑a∈A.erase b,wt A a*(a-b)⁻¹^k

private theorem local_data {F:Type*} [Field F] [DecidableEq F] (A:Finset F) {r:ℕ}
    (m:A.card=r+1) (b:F) (hb:b∈A) :
    let g := localProd (A.erase b) b
    let B := C ((g.coeff 0)⁻¹)*g
    let u := B.coeff 1
    let v := B.coeff 2
    let w := B.coeff 3
    g.coeff 0≠0 ∧ B.coeff 0=1 ∧
    sums A b 1= -(wt A b)*u ∧ sums A b 2=wt A b*(v-u^2) ∧
    sums A b 3=wt A b*(-w+2*u*v-u^3) := by
  classical
  let g := localProd (A.erase b) b
  let U a := localProd ((A.erase b).erase a) b
  let b0 := g.coeff 0
  have gne : b0≠0 := by
    change (localProd (A.erase b) b).coeff 0≠0
    rw [coeff_zero_eq_eval_zero,localProd,eval_prod]
    simp only [eval_add,eval_X,eval_C,zero_add]
    exact Finset.prod_ne_zero_iff.mpr (fun x hx => sub_ne_zero.mpr (Finset.mem_erase.mp hx).1)
  have link (a) (ha:a∈A.erase b) : g=(X+C (a-b))*U a := removed _ _ _ ha
  have link' (a) (ha:a∈A.erase b) : localProd (A.erase a) b=X*U a := by
    have H := removed (A.erase a) b b (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1.symm,hb⟩)
    simpa [U,Finset.erase_right_comm] using H
  have jet (a) (ha:a∈A.erase b) := divisor_jets _ _ _ (sub_ne_zero.mpr (Finset.mem_erase.mp ha).1) (link a ha)
  have ps := partial_id A m b
  rw [←Finset.add_sum_erase _ _ hb] at ps
  have mk (k:ℕ) : wt A b*g.coeff (k+1)+(∑a∈A.erase b,wt A a*(U a).coeff k)=0 := by
    have hc := congrArg (fun f:F[X] => f.coeff (k+1)) ps
    simp only [coeff_add,finsetSum_coeff,coeff_C_mul,coeff_C,show k+1≠0 by omega,if_false] at hc
    convert! hc using 2
    apply Finset.sum_congr rfl
    intro a ha; rw [link' a ha,coeff_X_mul]
  have h0 := mk 0
  have h1 := mk 1
  have h2 := mk 2
  have s0 : (∑a∈A.erase b,wt A a*(U a).coeff 0)=b0*sums A b 1 := by
    rw [sums,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a ha
    rw [(jet a ha).1,pow_one]; dsimp [b0]; ring
  have s1 : (∑a∈A.erase b,wt A a*(U a).coeff 1)=g.coeff 1*sums A b 1-b0*sums A b 2 := by
    simp only [sums,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro a ha
    rw [(jet a ha).2.1,pow_one]; dsimp [b0]; ring
  have s2 : (∑a∈A.erase b,wt A a*(U a).coeff 2)=g.coeff 2*sums A b 1-g.coeff 1*sums A b 2+b0*sums A b 3 := by
    simp only [sums,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a ha
    rw [(jet a ha).2.2,pow_one]; dsimp [b0]; ring
  rw [s0] at h0; rw [s1] at h1; rw [s2] at h2
  change b0≠0 ∧ _; refine ⟨gne,?_,?_⟩
  · rw [coeff_C_mul]; exact inv_mul_cancel₀ gne
  change _ ∧ _ ∧ _
  simp only [coeff_C_mul]
  change sums A b 1= -wt A b*(b0⁻¹*g.coeff 1) ∧
    sums A b 2=wt A b*(b0⁻¹*g.coeff 2-(b0⁻¹*g.coeff 1)^2) ∧
    sums A b 3=wt A b*(-(b0⁻¹*g.coeff 3)+2*(b0⁻¹*g.coeff 1)*(b0⁻¹*g.coeff 2)-(b0⁻¹*g.coeff 1)^3)
  constructor
  · field_simp; linear_combination h0
  constructor
  · field_simp; linear_combination g.coeff 1*h0-b0*h1
  · field_simp
    linear_combination (g.coeff 1^2-b0*g.coeff 2)*h0-b0*g.coeff 1*h1+b0^2*h2

private theorem at_high {F:Type*} [Field F] [DecidableEq F] (A:Finset F) {d r:ℕ}
    (m:A.card=r+1) (hr:0<r) (b:F) (hb:b∈A)
    (sq:∀ a∈A,a≠b → (a-b)^d=1) (k:ℕ) (hk:k<d) :
    (taylor (-b) (H A (r+d))).coeff (r+k)=((r+d).choose (r+k):F)*sums A b k := by
  rw [Hcoeff,if_neg (by omega :r+k≠0),sub_zero]
  congr 1
  rw [←Finset.add_sum_erase _ _ hb,show r+d-(r+k)=d-k by omega]
  simp only [add_neg_cancel,zero_pow (by omega : d-k≠0),mul_zero,zero_add]
  apply Finset.sum_congr rfl
  intro a ha
  have ab := Finset.mem_erase.mp ha
  have hne := sub_ne_zero.mpr ab.1
  have hh := sq a ab.2 ab.1
  rw [←sub_eq_add_neg,inv_pow]
  congr 1; apply (mul_left_inj' (pow_ne_zero k hne)).mp
  rw [inv_mul_cancel₀ (pow_ne_zero k hne)]
  rw [←pow_add,Nat.sub_add_cancel hk.le,hh]

/-- Compare the second and third normalized coefficients of the product at a root. The binomial recurrences eliminate the common leading coefficient. -/
private theorem relations {p d r:ℕ} [Fact p.Prime] (A:Finset (ZMod p)) (m:A.card=r+1)
    (hr:3≤r) (dr:d=(r+1)*r) (np:r+d<p)
    (sq:∀ a∈A,∀ b∈A,a≠b → (a-b)^d=1) (b:ZMod p) (hb:b∈A) :
    let g := localProd (A.erase b) b
    let B := C ((g.coeff 0)⁻¹)*g
    2*((r:ZMod p)+1)*B.coeff 2=(r:ZMod p)*B.coeff 1^2 ∧
    6*((r:ZMod p)+1)^2*B.coeff 3=(r:ZMod p)*((r:ZMod p)-1)*B.coeff 1^3 := by
  classical
  have d3 : 3<d := by rw [dr]; nlinarith
  obtain ⟨dvd,deg,lc⟩ := stepa A m (by omega) (by omega) np sq
  let N := r+d
  let c (k:ℕ) : ZMod p := (N.choose (r+k))
  have sym : N.choose d=N.choose r := by symm; simpa [N] using Nat.choose_symm (n:=N) (k:=d) (by dsimp [N]; omega)
  have cne : c 0≠0 := by
    change ((N.choose (r+0):ℕ):ZMod p)≠0
    rw [Nat.add_zero,Ne,ZMod.natCast_eq_zero_iff]
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mp ((Fact.out (p:=p.Prime)).coprime_choose_of_lt np (by dsimp [N]; omega))
  have he : H A N=(P A)^r*C (c 0) := by
    have hh := eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le ((total_deg A).1.pow r) dvd
      (by rw [deg,natDegree_pow,(total_deg A).2,m,dr,Nat.mul_comm])
    rw [lc] at hh
    change H A N=P A^r*C (N.choose r:ZMod p)
    rw [←sym]; exact hh
  let g := localProd (A.erase b) b
  let t := g.coeff 0
  let B := C t⁻¹*g
  obtain ⟨tn,B0,s1,s2,s3⟩ := local_data A m b hb
  have wb : wt A b≠0 := inv_ne_zero (Finset.prod_ne_zero_iff.mpr (fun x hx => sub_ne_zero.mpr (Finset.mem_erase.mp hx).1.symm))
  have recover : g=C t*B := by
    dsimp only [B]; rw [←mul_assoc,←map_mul,mul_inv_cancel₀ tn,map_one,one_mul]
  have pc (k:ℕ) : (taylor (-b) (H A N)).coeff (r+k)=c 0*t^r*(B^r).coeff k := by
    rw [he,taylor_mul,taylor_pow,taylor_C,loc_scale _ _ hb]
    change (((X*g)^r)*C (c 0)).coeff (r+k)=_
    rw [recover,mul_pow,mul_pow,←map_pow,←mul_assoc,coeff_mul_C]
    rw [mul_assoc,coeff_X_pow_mul',coeff_C_mul]; simp; ring
  have s0 : sums A b 0= -wt A b := by
    have zero := moment A m 0 0 (Nat.zero_le _)
    simp only [pow_zero,mul_one,if_neg (by omega : 0≠r)] at zero
    rw [←Finset.add_sum_erase _ _ hb] at zero
    simp [sums]; linear_combination zero
  have base := (pc 0).symm.trans (at_high A m (by omega) b hb (fun a ha => sq a ha b hb) 0 (by omega))
  have jj := powerjets B B0 r
  change c 0*t^r*(B^r).coeff 0=c 0*sums A b 0 at base
  rw [jj.1,mul_one,s0] at base
  have kg (k:ℕ) (hk:k<d) : wt A b*(c 0*(B^r).coeff k)+c k*sums A b k=0 := by
    have hh := (pc k).symm.trans (at_high A m (by omega) b hb (fun a ha => sq a ha b hb) k hk)
    change c 0*t^r*(B^r).coeff k=c k*sums A b k at hh
    rw [base] at hh; linear_combination -hh
  have k2 : c 0*(B^r).coeff 2+c 2*(B.coeff 2-B.coeff 1^2)=0 := by
    apply (mul_left_cancel₀ wb)
    have h := kg 2 (by omega)
    rw [s2] at h; linear_combination h
  have k3 : c 0*(B^r).coeff 3+c 3*(-B.coeff 3+2*B.coeff 1*B.coeff 2-B.coeff 1^3)=0 := by
    apply (mul_left_cancel₀ wb)
    have h := kg 3 (by omega)
    rw [s3] at h; linear_combination h
  let R : ZMod p := r
  let M := R+1
  have recu (k:ℕ) (hk:k≤d) : c (k+1)*(M+k)=c k*((d:ZMod p)-k) := by
    have h := Nat.choose_succ_right_eq N (r+k)
    rw [show N-(r+k)=d-k by dsimp [N]; omega] at h
    have h' := congrArg (fun x:ℕ => (x:ZMod p)) h
    push_cast [Nat.cast_sub hk] at h'
    dsimp [c,M,R]; simp only [←Nat.add_assoc]; linear_combination h'
  have r0 := recu 0 (by omega); have r1 := recu 1 (by omega); have r2 := recu 2 (by omega)
  have dc : (d:ZMod p)=M*R := by rw [dr]; push_cast; rfl
  simp only [Nat.cast_zero,add_zero,sub_zero,Nat.cast_one,Nat.cast_ofNat,dc] at r0 r1 r2
  have b2 : c 2*M*(M+1)=c 0*(M*R)*(M*R-1) := by linear_combination M*r1+(M*R-1)*r0
  have b3 : c 3*M*(M+1)*(M+2)=c 0*(M*R)*(M*R-1)*(M*R-2) := by linear_combination M*(M+1)*r2+(M*R-2)*b2
  have rc : R≠0 := by
    rw [show R=(r:ZMod p) by rfl,Ne,ZMod.natCast_eq_zero_iff]; intro h; have := Nat.le_of_dvd (by omega :0<r) h; omega
  have small (k:ℕ) (hk:0<k) (kp:k<p) : (k:ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]; exact fun h => (Nat.not_le.mpr kp) (Nat.le_of_dvd hk h)
  have mc : M≠0 := by simpa [M,R] using small (r+1) (by omega) (by omega)
  have plus : M+1≠0 := by norm_cast; simpa [M,R,Nat.cast_add] using small (r+1+1) (by omega) (by omega)
  have minus : M-3≠0 := by
    have cast : ((r-2:ℕ):ZMod p)=M-3 := by dsimp [M,R]; rw [Nat.cast_sub (by omega)]; push_cast; ring
    exact cast ▸ small (r-2) (by omega) (by omega)
  let u := B.coeff 1; let v := B.coeff 2; let w := B.coeff 3
  obtain ⟨_,_,j2,j3⟩ := jj
  have eq2 : c 0*(2*R*v+R*(R-1)*u^2)+2*c 2*(v-u^2)=0 := by
    linear_combination 2*k2-c 0*j2
  have eq3 : c 0*(6*R*w+6*R*(R-1)*u*v+R*(R-1)*(R-2)*u^3)+6*c 3*(-w+2*u*v-u^3)=0 := by
    linear_combination 6*k3-c 0*j3
  have reduced2 : 2*M*v=R*u^2 := by
    apply (mul_left_cancel₀ (mul_ne_zero cne (mul_ne_zero (pow_ne_zero 2 mc) rc)))
    dsimp only [M] at *
    linear_combination (R+1)*(R+2)*eq2-2*(v-u^2)*b2
  have reduced3 : 6*M^2*w=R*(R-1)*u^3 := by
    apply (mul_left_cancel₀ (mul_ne_zero cne (mul_ne_zero (pow_ne_zero 2 mc) (mul_ne_zero minus (mul_ne_zero rc plus)))))
    dsimp only [M] at *
    linear_combination -(R+1)^2*(R+2)*(R+3)*eq3+6*(R+1)*(-w+2*u*v-u^3)*b3+
      c 0*(3*R*(R-1)*(R+1)*(R+2)*(R+3)+6*((R+1)*R)*((R+1)*R-1)*((R+1)*R-2))*u*reduced2
  exact ⟨reduced2,reduced3⟩

private noncomputable def der {F:Type*} [Field F] (k:ℕ) (f:F[X]) := derivative^[k] f
private noncomputable def differential {F:Type*} [Field F] (m:F) (f:F[X]) :=
  C (4*m*(m-2))*der 1 f*der 3 f-C (3*(m-1)*(m-2))*(der 2 f)^2-C (m*(m+1))*f*der 4 f
private theorem dnext {F:Type*} [Field F] (k:ℕ) (f:F[X]) : (der k f).derivative=der (k+1) f :=
  (Function.iterate_succ_apply' derivative k f).symm
private theorem evaljet {F:Type*} [Field F] (f:F[X]) (k:ℕ) (b:F) :
    (der k f).eval b=(k.factorial:F)*(taylor b f).coeff k := by
  rw [der,←factorial_smul_hasseDeriv,taylor_coeff]
  simp [nsmul_eq_mul]

/-- The differential expression and its derivative vanish at every node. Its degree is too small to contain all these double roots. -/
private theorem diff_vanish {p d r:ℕ} [Fact p.Prime] (A:Finset (ZMod p)) (m:A.card=r+1)
    (hr:3≤r) (dr:d=(r+1)*r) (np:r+d<p)
    (sq:∀ a∈A,∀ b∈A,a≠b → (a-b)^d=1) :
    differential (r+1:ZMod p) (P A)=0 := by
  classical
  let f := P A
  let M := (r+1:ZMod p)
  let D := differential M f
  have roots (b:ZMod p) (hb:b∈A) : D.eval (-b)=0 ∧ D.derivative.eval (-b)=0 := by
    let g := localProd (A.erase b) b
    let t := g.coeff 0
    let B := C t⁻¹*g
    let u := B.coeff 1; let v := B.coeff 2; let w := B.coeff 3
    have drel := relations A m hr dr np sq b hb
    change 2*M*v=(r:ZMod p)*u^2 ∧ 6*M^2*w=(r:ZMod p)*((r:ZMod p)-1)*u^3 at drel
    rw [show (r:ZMod p)=M-1 by dsimp [M]; ring] at drel
    rw [show M-1-1=M-2 by ring] at drel
    obtain ⟨eq2,eq3⟩ := drel
    have tn := (local_data A m b hb).1
    have norm (k:ℕ) : g.coeff k=t*B.coeff k := by
      dsimp only [B]; rw [coeff_C_mul,←mul_assoc,mul_inv_cancel₀ tn,one_mul]
    have jets (k:ℕ) : (der (k+1) f).eval (-b)=((k+1).factorial:ZMod p)*g.coeff k := by
      rw [evaljet,loc_scale _ _ hb,coeff_X_mul]
    have h0 : f.eval (-b)=0 := by
      rw [←taylor_coeff_zero,loc_scale _ _ hb]; simp
    have h1 : (der 1 f).eval (-b)=t := by simpa [t] using jets 0
    have h2 : (der 2 f).eval (-b)=2*t*u := by rw [jets 1,norm 1]; norm_num [u]; ring
    have h3 : (der 3 f).eval (-b)=6*t*v := by rw [jets 2,norm 2]; norm_num [v]; ring
    have h4 : (der 4 f).eval (-b)=24*t*w := by rw [jets 3,norm 3]; norm_num [w]; ring
    have mc : M≠0 := by
      change (r:ZMod p)+1≠0
      rw [←Nat.cast_one (R:=ZMod p),←Nat.cast_add,Ne,ZMod.natCast_eq_zero_iff]
      intro h; have := Nat.le_of_dvd (by omega :0<r+1) h; have : 1≤d := by rw [dr]; nlinarith
      omega
    dsimp only [D,differential]
    constructor
    · simp only [eval_sub,eval_mul,eval_C,eval_pow,h0,h1,h2,h3,h4]
      linear_combination 12*(M-2)*t^2*eq2
    · simp only [derivative_sub,derivative_mul,derivative_C,derivative_pow,dnext,zero_mul,zero_add,
        show f.derivative=der 1 f by rfl,eval_add,eval_sub,eval_mul,eval_C,eval_pow,eval_natCast,h0,h1,h2,h3,h4]
      apply (mul_left_cancel₀ mc)
      linear_combination 12*(M-3)*t^2*eq3-12*(M-3)*(M-2)*t^2*u*eq2
  by_contra hn
  change D≠0 at hn
  have divides : f^2 ∣ D := by
    dsimp [f,P]; rw [← Finset.prod_pow]
    apply Finset.prod_dvd_of_coprime
    · intro a _ b _ hab
      simpa using (pairwise_coprime_X_sub_C (K:=ZMod p) (s:=fun x:ZMod p => -x) neg_injective hab).pow (m:=2) (n:=2)
    · intro b hb
      have hh := (one_lt_rootMultiplicity_iff_isRoot hn).mpr (roots b hb)
      simpa using (le_rootMultiplicity_iff hn).mp (show 2≤D.rootMultiplicity (-b) from hh)
  have impossible := natDegree_le_of_dvd divides hn
  have deg : f.natDegree=r+1 := (total_deg _).2.trans m
  rw [natDegree_pow,deg] at impossible
  have hdeg (k:ℕ) : (der k f).natDegree≤r+1-k := deg ▸ natDegree_iterate_derivative f k
  have b1 := natDegree_mul_le (p:=C (4*M*(M-2))*der 1 f) (q:=der 3 f)
  have b2 := natDegree_C_mul_le (4*M*(M-2)) (der 1 f)
  have b3 := natDegree_C_mul_le (3*(M-1)*(M-2)) ((der 2 f)^2)
  have b4 := natDegree_mul_le (p:=C (M*(M+1))*f) (q:=der 4 f)
  have b5 := natDegree_C_mul_le (M*(M+1)) f
  have hd1 := hdeg 1; have hd2 := hdeg 2; have hd3 := hdeg 3; have hd4 := hdeg 4
  have le : D.natDegree≤2*r := by
    dsimp only [D,differential]
    apply (natDegree_sub_le ..).trans; apply max_le
    · apply (natDegree_sub_le ..).trans; apply max_le
      · omega
      · rw [natDegree_pow] at b3; omega
    · omega
  omega

private noncomputable def E {F:Type*} [Field F] (k:ℕ) (f:F[X]) := X^k*der k f
private def fall {F:Type*} [Field F] (x:F) : ℕ → F
  | 0 => 1
  | k+1 => (x-k)*fall x k
private theorem castFall {F:Type*} [Field F] (n k:ℕ) : (n.descFactorial k:F)=fall (n:F) k := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    rw [Nat.descFactorial_succ, fall,Nat.cast_mul,←ih]
    by_cases h:k≤n
    · rw [Nat.cast_sub h]
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge h)]

private theorem ecoeff {F:Type*} [Field F] (k n:ℕ) (f:F[X]) :
    (E k f).coeff n=fall (n:F) k*f.coeff n := by
  rw [E,coeff_X_pow_mul',←castFall]
  split_ifs with h
  · rw [der,coeff_iterate_derivative,Nat.sub_add_cancel h,nsmul_eq_mul]
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge h)]

/-- Multiplication by the matching power of X keeps Euler derivative terms in their original degree. Only the two cross terms can reach degree m+l. -/
private theorem mixed {F:Type*} [Field F] (m l:ℕ) (hl:l< m) (g:F[X]) (deg:g.natDegree=l) (i j:ℕ) :
    (E i (X^m+g)*E j (X^m+g)).coeff (m+l)=
      (fall (m:F) i*fall (l:F) j+fall (m:F) j*fall (l:F) i)*g.coeff l := by
  classical
  have splitE (k:ℕ) : E k (X^m+g)=C (fall (m:F) k)*X^m+E k g := by
    ext n; simp only [ecoeff,coeff_add,coeff_C_mul,coeff_X_pow]
    by_cases h:n=m
    · subst n; simp [mul_add]
    · simp [h]
  have low (k:ℕ) : (E k g).natDegree≤l := by
    apply natDegree_le_iff_coeff_eq_zero.mpr; intro n hn
    rw [ecoeff,coeff_eq_zero_of_natDegree_lt (deg ▸ hn),mul_zero]
  have bottom : (E i g*E j g).coeff (m+l)=0 := by
    apply coeff_eq_zero_of_natDegree_lt
    exact natDegree_mul_le.trans_lt (by have := low i; have := low j; omega)
  have changeform :
    E i (X^m+g)*E j (X^m+g)=
      C (fall (m:F) i*fall (m:F) j)*X^(m+m)+
      C (fall (m:F) i)*(X^m*E j g)+C (fall (m:F) j)*(X^m*E i g)+E i g*E j g := by
    rw [splitE i,splitE j,map_mul,pow_add]; ring
  rw [changeform]; simp only [coeff_add,coeff_C_mul,coeff_X_pow,if_neg (by omega : m+l≠m+m),bottom]
  rw [Nat.add_comm m l,coeff_X_pow_mul,coeff_X_pow_mul,ecoeff,ecoeff]; ring

private theorem factorTest {F:Type*} [Field F] (m l:ℕ) (hl:l< m) (g:F[X]) (deg:g.natDegree=l)
    (hv:differential (m:F) (X^m+g)=0) :
    -(m:F)*((m:F)-l+1)*((m:F)-l)*((m:F)-l-1)*
    ((m:F)^2-((l:F)+5)*m-l+6)*g.coeff l=0 := by
  let f : F[X] := X^m+g
  let M := (m:F)
  have h : C (4*M*(M-2))*(E 1 f*E 3 f)-C (3*(M-1)*(M-2))*(E 2 f*E 2 f)-
      C (M*(M+1))*(E 0 f*E 4 f)=0 := by
    calc
      _ = X^4*differential M f := by dsimp only [E,differential]; change _ = _; simp only [pow_zero,one_mul]; change _ = _; unfold der; simp only [Function.iterate_zero, id_eq]; ring
      _ = 0 := by rw [show differential M f=0 from hv,mul_zero]
  have hh := congrArg (fun q:F[X] => q.coeff (m+l)) h
  simp only [coeff_sub,coeff_zero,coeff_C_mul,f,mixed m l hl g deg] at hh
  dsimp only [M,fall] at hh
  push_cast at hh
  linear_combination hh

private theorem centered {p d r:ℕ} [Fact p.Prime] (A:Finset (ZMod p)) (m:A.card=r+1)
    (hr:3≤r) (dr:d=(r+1)*r) (np:r+d<p)
    (sq:∀ a∈A,∀ b∈A,a≠b → (a-b)^d=1) :
    ∃ B:Finset (ZMod p), B.card=r+1 ∧ (P B).coeff r=0 ∧ differential (r+1:ZMod p) (P B)=0 := by
  classical
  let t := (∑a∈A,a)/(r+1:ZMod p)
  let B := A.image (fun a => a-t)
  have inj : Function.Injective (fun a:ZMod p => a-t) := fun _ _ h => sub_left_inj.mp h
  have size : B.card=r+1 := (Finset.card_image_of_injective A inj).trans m
  have mc : (r+1:ZMod p)≠0 := by
    rw [←Nat.cast_one (R:=ZMod p),←Nat.cast_add,Ne,ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd (by omega :0<r+1) h; have : 1≤d := by rw [dr]; nlinarith
    omega
  have sum : ∑b∈B,b=0 := by
    dsimp only [B]; rw [Finset.sum_image (fun _ _ _ _ h => inj h),Finset.sum_sub_distrib]
    simp only [Finset.sum_const,nsmul_eq_mul,m,Nat.cast_add,Nat.cast_one]
    dsimp only [t]; field_simp <;> ring
  have nc := Monic.nextCoeff_prod B (fun b => X+C b) (fun b _ => monic_X_add_C b)
  simp only [nextCoeff_X_add_C,sum] at nc
  change (P B).nextCoeff=0 at nc
  rw [nextCoeff_of_natDegree_pos (by rw [(total_deg _).2,size]; omega),(total_deg _).2,size,Nat.add_sub_cancel] at nc
  refine ⟨B,size,nc,diff_vanish B size hr dr np ?_⟩
  intro a ha b hb hn
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  simpa only [sub_sub_sub_cancel_right] using sq x hx y hy (fun h => hn (congrArg (fun z=>z-t) h))

private theorem extractLower {F:Type*} [Field F] [DecidableEq F] (B:Finset F) (m:ℕ)
    (size:B.card=m) (hm:4≤ m) (center:(P B).coeff (m-1)=0) :
    ∃ g:F[X], ∃ l:ℕ, l≤ m-2 ∧ g.natDegree=l ∧ g.coeff l≠0 ∧ P B=X^m+g := by
  classical
  let g := P B-X^m
  have fdeg := (total_deg B).2.trans size
  have gn : g≠0 := by
    intro hz
    have e : P B=X^m := sub_eq_zero.mp hz
    have subset : B ⊆ {0} := by
      intro b hb
      have h := congrArg (fun f:F[X] => f.eval (-b)) e
      have root : (P B).eval (-b)=0 := by rw [←taylor_coeff_zero,loc_scale _ _ hb]; simp
      simp only [root,eval_pow,eval_X] at h
      by_contra hn
      have bn : b≠0 := by simpa using hn
      exact pow_ne_zero m (neg_ne_zero.mpr bn) h.symm
    have hh := Finset.card_le_card subset; simp [size] at hh; omega
  have low : g.natDegree≤ m-2 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk; dsimp only [g]; rw [coeff_sub,coeff_X_pow]
    rcases lt_trichotomy k m with h|rfl|h
    · rw [show k=m-1 by omega,center,if_neg (by omega)]; simp
    · simp [←fdeg,(total_deg B).1.coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt (fdeg ▸ h),if_neg h.ne']; simp
  exact ⟨g,g.natDegree,low,rfl,leadingCoeff_ne_zero.mpr gn, by dsimp [g]; ring⟩

set_option maxHeartbeats 2000000 in
private theorem restriction {p d r:ℕ} [Fact p.Prime] (A:Finset (ZMod p)) (size:A.card=r+1)
    (hr:3≤r) (dr:d=(r+1)*r) (pd:p=2*d+1) (np:r+d<p)
    (sq:∀ a∈A,∀ b∈A,a≠b → (a-b)^d=1) : p=41 := by
  obtain ⟨B,hB,center,hv⟩ := centered A size hr dr np sq
  let m := r+1
  have hm : 4≤ m := by dsimp [m]; omega
  have pm : p=2*m*(m-1)+1 := by rw [pd,dr]; dsimp [m]; simp; ring
  obtain ⟨g,l,hl,deg,gn,rep⟩ := extractLower B m hB hm (by simpa [m] using center)
  rw [rep] at hv
  have L := factorTest m l (by omega) g deg (by simpa [m] using hv)
  have sm : m+1<p := by
    rw [pm]; have h : 3≤ m-1 := by omega
    have hb := Nat.mul_le_mul_left (2*m) h
    omega
  have nz (n:ℕ) (hn:0<n) (hp:n<p) : (n:ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]; exact fun h => (Nat.not_le.mpr hp) (Nat.le_of_dvd hn h)
  let M := (m:ZMod p)
  let Y := (l:ZMod p)
  have na : M-Y+1≠0 := by
    have hh := nz (m-l+1) (by omega) (by omega)
    simpa [M,Y,Nat.cast_sub (show l≤ m by omega)] using hh
  have nb : M-Y≠0 := by
    simpa [M,Y,Nat.cast_sub (show l≤ m by omega)] using nz (m-l) (by omega) (by omega)
  have nc : M-Y-1≠0 := by
    simpa [M,Y,Nat.cast_sub (show l≤ m by omega),Nat.cast_sub (show 1≤ m-l by omega)] using nz (m-l-1) (by omega) (by omega)
  have nf := mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (nz m (by omega) (by omega))) na) nb) nc
  have eq : M^2-(Y+5)*M-Y+6=0 := (mul_eq_zero.mp ((mul_eq_zero.mp L).resolve_right gn)).resolve_left nf
  let z : ℤ := (m:ℤ)^2-((l:ℤ)+5)*m-l+6
  have modz : (z:ZMod p)=0 := by dsimp [z]; push_cast; exact eq
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp modz
  have pi : (p:ℤ)=2*(m:ℤ)*((m:ℤ)-1)+1 := by rw [pm]; push_cast [Nat.cast_sub (show 1≤ m by omega)]; ring
  have mi : (4:ℤ)≤ m := by exact_mod_cast hm
  have li : (l:ℤ)+2≤ m := by exact_mod_cast (show l+2≤ m by omega)
  have low : -(p:ℤ)<z := by
    dsimp [z]; rw [pi]
    nlinarith [mul_nonneg (show 0≤(m:ℤ)-l-2 by omega) (show 0≤(m:ℤ)+1 by omega),sq_nonneg ((m:ℤ)-3)]
  have high : z<(p:ℤ) := by
    dsimp [z]; rw [pi]; nlinarith [mul_nonneg (Int.natCast_nonneg l) (Int.natCast_nonneg m),sq_nonneg (m:ℤ)]
  have pp : (0:ℤ)<p := by exact_mod_cast (Fact.out (p:=p.Prime)).pos
  have kz : k=0 := by
    rcases lt_trichotomy k 0 with h|h|h
    · have := mul_le_mul_of_nonneg_left (show k≤ -1 by omega) pp.le; nlinarith
    · exact h
    · have := mul_le_mul_of_nonneg_left (show 1≤k by omega) pp.le; nlinarith
  have zz : z=0 := by simp [hk,kz]
  have ff : ((m:ℤ)+1)*((m:ℤ)-l-6)= -12 := by dsimp [z] at zz; linarith
  have sg : (m:ℤ)-l-6≤ -1 := by
    by_contra! h
    have := mul_nonneg (show 0≤(m:ℤ)+1 by omega) (show 0≤(m:ℤ)-l-6 by omega)
    omega
  have bound : m≤11 := by
    have := mul_le_mul_of_nonneg_left sg (show 0≤(m:ℤ)+1 by omega); nlinarith
  have hp := Fact.out (p:=p.Prime)
  interval_cases m <;> norm_num at ff pm <;> first | omega | (exfalso; exact (show ¬Nat.Prime 221 by norm_num) (pm ▸ hp))

private def qfin (p:ℕ) [NeZero p] := Finset.univ.image (fun x:ZMod p => x^2)
private theorem qcoe (p:ℕ) [NeZero p] : (qfin p:Set (ZMod p))=squares p := by
  ext x; simp [qfin,squares]
private theorem fromFinite (p:ℕ) [NeZero p] (A:Finset (ZMod p))
    (h:Finset.image₂ (·-·) A A=qfin p) : (A:Set (ZMod p))-(A:Set (ZMod p))=squares p := by
  rw [←qcoe,←h,Finset.coe_image₂]; rfl

private theorem affine {p:ℕ} [Fact p.Prime] (A:Finset (ZMod p)) {a b:ZMod p}
    (ha:a∈A) (hb:b∈A) (hne:a≠b) (eq:(A:Set (ZMod p))-(A:Set (ZMod p))=squares p) :
    ∃ B:Finset (ZMod p), 0∈B ∧ 1∈B ∧ B.card=A.card ∧ Finset.image₂ (·-·) B B=qfin p := by
  classical
  let c := a-b
  have cn : c≠0 := sub_ne_zero.mpr hne
  let f (z:ZMod p) := (z-b)/c
  let B := A.image f
  have inj : Function.Injective f := by intro x y he; dsimp [f] at he; exact sub_left_inj.mp ((div_left_inj' cn).mp he)
  have fs (x y:ZMod p) : f x-f y=(x-y)/c := by dsimp [f]; ring
  have square : c∈squares p := eq ▸ (show c∈(A:Set (ZMod p))-(A:Set (ZMod p)) from ⟨a,ha,b,hb,rfl⟩)
  obtain ⟨v,hv⟩ := square
  change v^2=c at hv
  refine ⟨B,Finset.mem_image.mpr ⟨b,hb,by simp [f]⟩,
    Finset.mem_image.mpr ⟨a,ha,div_self cn⟩, Finset.card_image_of_injective A inj,?_⟩
  ext z; constructor
  · intro hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_image₂.mp hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    have q : u-w∈squares p := eq ▸ (show u-w∈(A:Set (ZMod p))-(A:Set (ZMod p)) from ⟨u,hu,w,hw,rfl⟩)
    obtain ⟨s,hs⟩ := q
    change s^2=u-w at hs
    exact Finset.mem_image.mpr ⟨s/v,Finset.mem_univ _,by rw [fs,div_pow,hs,hv]⟩
  · intro hz
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hz
    have hz' : (s*v)^2∈(A:Set (ZMod p))-(A:Set (ZMod p)) := by rw [eq]; exact ⟨s*v,rfl⟩
    obtain ⟨x,hx,y,hy,hh⟩ := hz'
    change x-y=(s*v)^2 at hh
    exact Finset.mem_image₂.mpr ⟨f x,Finset.mem_image_of_mem _ hx,f y,Finset.mem_image_of_mem _ hy,by rw [fs,hh,mul_pow,hv,mul_div_cancel_right₀ _ cn]⟩

/-- The possible elements of a translated and scaled solution containing zero and one. -/
private def candidates : Finset (ZMod 41) := {0,1,2,5,9,10,21,32,33,37,40}
private def residues : Finset (ZMod 41) := {0,1,2,4,5,8,9,10,16,18,20,21,23,25,31,32,33,36,37,39,40}
private theorem noFortyOne (A:Finset (ZMod 41)) (size:A.card=5)
    (eq:(A:Set (ZMod 41))-(A:Set (ZMod 41))=squares 41) : False := by
  letI : Fact (Nat.Prime 41) := ⟨by decide⟩
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1<A.card by omega)
  obtain ⟨B,h0,h1,_,full⟩ := affine A ha hb hab eq
  have qr : qfin 41=residues := by decide +kernel
  rw [qr] at full
  have diff {x y:ZMod 41} (hx:x∈B) (hy:y∈B) : x-y∈residues := by
    rw [←full]; exact Finset.mem_image₂.mpr ⟨x,hx,y,hy,rfl⟩
  have common : ∀ x:ZMod 41,x∈residues → x-1∈residues → x∈candidates := by decide +kernel
  have sub {x:ZMod 41} (hx:x∈B) := common x (by simpa using diff hx h0) (diff hx h1)
  have both (k:ZMod 41) (hk:k∈residues) : ∃ x∈B,x-k∈B := by
    rw [←full] at hk; obtain ⟨x,hx,y,hy,hh⟩ := Finset.mem_image₂.mp hk
    change x-y=k at hh
    exact ⟨x,hx,by rwa [←hh,sub_sub_cancel]⟩
  have s2 : ∀ x:ZMod 41,x∈candidates → x-2∈candidates → x=2 ∨ x-2=40 := by decide +kernel
  have s4 : ∀ x:ZMod 41,x∈candidates → x-4∈candidates → (x=5 ∨ x-4=5) ∨ (x=37 ∨ x-4=37) := by decide +kernel
  obtain ⟨u,hu,hu'⟩ := both 2 (by decide)
  obtain ⟨v,hv,hv'⟩ := both 4 (by decide)
  have left : (2:ZMod 41)∈B ∨ (40:ZMod 41)∈B := by
    rcases s2 u (sub hu) (sub hu') with h|h
    · exact Or.inl (h ▸ hu)
    · exact Or.inr (h ▸ hu')
  have right : (5:ZMod 41)∈B ∨ (37:ZMod 41)∈B := by
    rcases s4 v (sub hv) (sub hv') with (h|h)|(h|h)
    · exact Or.inl (h ▸ hv)
    · exact Or.inl (h ▸ hv')
    · exact Or.inr (h ▸ hv)
    · exact Or.inr (h ▸ hv')
  rcases left with hx|hx <;> rcases right with hy|hy <;> exact absurd (diff hx hy) (by decide +kernel)

private theorem necessity {p:ℕ} [Fact p.Prime] (hp:p%4=1) (A:Finset (ZMod p))
    (eq:(A:Set (ZMod p))-(A:Set (ZMod p))=squares p) : p=5 ∨ p=13 := by
  let d := p/2
  have two := (Fact.out (p:=p.Prime)).two_le
  have pd : p=2*d+1 := by dsimp [d]; omega
  have hd : 0<d := by omega
  obtain ⟨non,upper,lower⟩ := counting pd A eq
  let r := A.card-1
  have size : A.card=r+1 := by dsimp [r]; have := non.card_pos; omega
  change d≤A.card*r at lower
  have hr : 0<r := by
    by_contra! h
    have hz : r=0 := by omega
    rw [hz,mul_zero] at lower; omega
  have np : r+d<p := by omega
  have sq (a) (ha:a∈A) (b) (hb:b∈A) (ne:a≠b) : (a-b)^d=1 := by
    have q : a-b∈squares p := eq ▸ (show a-b∈(A:Set (ZMod p))-(A:Set (ZMod p)) from ⟨a,ha,b,hb,rfl⟩)
    obtain ⟨x,hx⟩ := q
    change x^2=a-b at hx
    have xn : x≠0 := by intro h; rw [h,zero_pow (by decide : 2≠0)] at hx; exact sub_ne_zero.mpr ne hx.symm
    rw [←hx,←pow_mul,show 2*d=p-1 by omega]; exact ZMod.pow_card_sub_one_eq_one xn
  obtain ⟨dvd,deg,_⟩ := stepa A size hr hd np sq
  have hn : H A (r+d)≠0 := by intro h; rw [h,natDegree_zero] at deg; omega
  have high := natDegree_le_of_dvd dvd hn
  rw [deg,natDegree_pow,(total_deg A).2,Nat.mul_comm] at high
  have dr : d=(r+1)*r := by rw [←size]; omega
  by_cases small:r≤2
  · interval_cases r <;> norm_num at dr <;> omega
  · have e := restriction A size (by omega) dr pd np sq
    have five : A.card=5 := by
      have hr' : r=4 := by
        by_contra h; rcases lt_or_gt_of_ne h with h|h <;> nlinarith
      omega
    have impossible : ∀ q:ℕ,q=41 → ∀ B:Finset (ZMod q), B.card=5 →
        (B:Set (ZMod q))-(B:Set (ZMod q))=squares q → False := by
      rintro q rfl; exact noFortyOne
    exact (impossible p e A five eq).elim

end PaleyDifferenceSets

open PaleyDifferenceSets OMA.S_mo_107545 in
theorem OMA.solution : type_of% @OMA.S_mo_107545.main := by
  intro p hp hmod
  constructor
  · rintro ⟨S,hs⟩
    letI : Fact p.Prime := ⟨hp⟩
    classical
    exact necessity hmod S.toFinset (by simpa using hs)
  · rintro (rfl|rfl)
    · exact ⟨(↑({0,1}:Finset (ZMod 5)):Set (ZMod 5)), fromFinite 5 _ (by decide +kernel)⟩
    · exact ⟨(↑({0,1,4}:Finset (ZMod 13)):Set (ZMod 13)), fromFinite 13 _ (by decide +kernel)⟩
