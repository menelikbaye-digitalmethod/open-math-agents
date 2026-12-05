import OMAStatements.S_oeis_a005160

/-!
# Proof of OEIS A005160: Robbins' Formula for Quarter-Turn Symmetric ASMs

We prove Kuperberg's theorem (2002) for `4n × 4n` quarter-turn symmetric alternating sign
matrices and Razumov-Stroganov's theorem (2006) for `(4n ± 1) × (4n ± 1)` quarter-turn
symmetric alternating sign matrices:
- `qtCount (4 * n) = htCount (2 * n) * asmCount n ^ 2`
- `qtCount (4 * n + 1) = htCount (2 * n + 1) * asmCount n ^ 2`
- `qtCount (4 * n - 1) = htCount (2 * n - 1) * asmCount n ^ 2`

Our proof works over the cyclotomic field `QOmega = ℚ(ω)` (`ω^2 + ω + 1 = 0`, `q = -ω`,
`q^2 - q + 1 = 0`, `q^3 = -1`), using polynomial six-vertex model partition functions:
1. We establish Yang-Baxter symmetry for ASM, HTASM (even and odd), and QTASM (even and odd)
   partition functions.
2. Using the alternant/Schur specialization lemma (`M * U` column operation) and Lagrange
   interpolation, we identify `Z_ASM`, `Z_HT_even`, and `Z_HT_odd` with products of Schur
   functions, yielding their total symmetry and Korepin recurrences in all variables.
3. For `4n`, Korepin freezing at `x_0 = q^{±1} x_j` gives `4n - 2` points for degree `≤ 4n - 3`,
   proving `Z_QT_even (2*n) = Z_HT_even n * Z_ASM n ^ 2`.
4. For `4n ± 1`, we prove the `z = q^{±1} x_0` reduction `QT(2m+1) -> QT(2m-1)` by joint
   induction and Lagrange interpolation in `x_0^2`, then deduce both odd factorizations by
   Lagrange interpolation in `z^2`.
5. Evaluating all three identities at all spectral parameters equal to `1` yields the theorem.
-/
namespace OMA.P_oeis_a005160
open Finset
alias _0:=Fintype.sum_bool
alias _1:=Fintype.sum_prod_type
alias _2:=Function.comp_apply
alias _3:=Equiv.swap_apply_of_ne_of_ne
alias _4:=Equiv.swap_apply_left
alias _5:=Equiv.swap_apply_right
alias _6:=Function.update_of_ne
alias _7:=Function.update_self
alias _8:=Bool.not_false
alias _9:=Bool.not_true
alias _a:=Bool.false_eq_true
alias _b:=Fin.ext
alias _c:=Fin.val_rev
alias _d:=Fin.val_succ
alias _f:=Fin.val_castSucc
alias _g:=Fin.val_last
alias _h:=Fin.prod_univ_succ
alias _j:=Fin.prod_univ_castSucc
alias _k:=Fin.sum_univ_castSucc
alias _l:=Fin.cases_zero
alias _m:=Fin.cases_succ
alias _n:=Fin.succ_zero_eq_one
alias _o:=Fin.rev_rev
alias _p:=Polynomial.eval_mul
alias _r:=Polynomial.eval_sub
alias _s:=Polynomial.eval_C
alias _t:=Polynomial.eval_X
alias _u:=Polynomial.eval_pow
alias _v:=Polynomial.eval_comp
alias _z:=Polynomial.natDegree_mul_le
alias _B:=Polynomial.natDegree_C
alias _E:=Finset.sum_congr
alias _F:=Finset.mem_univ
alias _G:=Finset.mul_sum
alias _H:=Finset.sum_comm
alias _I:=Finset.mem_filter
alias _J:=Finset.mem_image
alias _K:=Finset.sum_eq_zero
alias _L:=Finset.prod_congr
alias _M:=Finset.prod_mul_distrib
alias _N:=Finset.sum_mul
alias _O:=Finset.sum_add_distrib
alias _Q:=Finset.card_univ
alias _R:=Fintype.card_fin
alias _V:=Equiv.symm_apply_apply
alias _W:=Equiv.apply_symm_apply
alias _X:=Bool.not_not
alias _Z:=congrArg
alias x4:=mul_zero
alias x5:=zero_mul
alias x6:=add_zero
alias x7:=zero_add
alias x8:=mul_one
alias x9:=one_mul
alias y1:=dif_neg
alias y2:=if_pos
alias y3:=if_neg
alias y4:=Finset.mem_union
alias y5:=Finset.sum_ite_eq'
alias y7:=Finset.card_image_of_injective
alias y8:=Finset.card_union_of_disjoint
alias y9:=Finset.disjoint_left
alias m5:=Fin.succ_injective
alias m6:=Fin.le_def
alias m7:=Fin.lt_def
alias m8:=Int.units_eq_one_or
alias m9:=Fin.eq_succ_of_ne_zero
alias n0:=Matrix.cons_val_zero
alias n3:=pow_ne_zero
alias n4:=mul_ne_zero
alias n5:=mul_eq_zero
alias n6:=sub_eq_zero
alias n9:=mul_pow
alias p0:=pow_succ
open OMA.S_oeis_a005160
open scoped BigOperators
structure qa where
 re:ℚ
 im:ℚ
namespace qa
lemma ext {x y:qa} (h1:x.re=y.re) (h2:x.im=y.im):x=y:=by
 cases x;cases y;congr
lemma ext_iff {x y:qa}:x=y↔x.re=y.re∧x.im=y.im :=
 ⟨fun h=>by subst h;exact ⟨rfl,rfl⟩,fun ⟨h1,h2⟩=>ext h1 h2⟩
instance:DecidableEq qa:=fun x y =>
 decidable_of_iff (x.re=y.re∧x.im=y.im) ext_iff.symm
def ω:qa:=⟨0,1⟩
def q:qa:=⟨0,-1⟩
def qi:qa:=⟨1,1⟩
def norm (x:qa):ℚ:=x.re^2 - x.re*x.im+x.im^2
lemma w4 (x:qa):x.norm=0↔x=⟨0,0⟩:=by
 constructor
 ·
  intro h;have h4:(2*x.re - x.im)^2+3*x.im^2=0:=by
   unfold norm at h;linarith
  have him:x.im=0:=by nlinarith [sq_nonneg (2*x.re - x.im),sq_nonneg x.im]
  have hre:x.re=0:=by nlinarith [sq_nonneg (2*x.re - x.im)]
  exact ext hre him
 · intro h;subst h;simp [norm]
instance:Zero qa:=⟨⟨0,0⟩⟩
instance:One qa:=⟨⟨1,0⟩⟩
instance:Add qa:=⟨fun x y=>⟨x.re+y.re,x.im+y.im⟩⟩
instance:Neg qa:=⟨fun x=>⟨-x.re,-x.im⟩⟩
instance:Sub qa:=⟨fun x y=>⟨x.re - y.re,x.im - y.im⟩⟩
instance:Mul qa:=⟨fun x y =>
 ⟨x.re*y.re - x.im*y.im,x.re*y.im+x.im*y.re - x.im*y.im⟩⟩
instance:Inv qa:=⟨fun x =>
 ⟨(x.re - x.im) / x.norm,-x.im / x.norm⟩⟩
instance:NatCast qa:=⟨fun n=>⟨n,0⟩⟩
instance:IntCast qa:=⟨fun n=>⟨n,0⟩⟩
instance:RatCast qa:=⟨fun r=>⟨r,0⟩⟩
@[simp] lemma zero_re:(0:qa).re=0:=rfl
@[simp] lemma zero_im:(0:qa).im=0:=rfl
@[simp] lemma one_re:(1:qa).re=1:=rfl
@[simp] lemma one_im:(1:qa).im=0:=rfl
@[simp] lemma add_re (x y:qa):(x+y).re=x.re+y.re:=rfl
@[simp] lemma add_im (x y:qa):(x+y).im=x.im+y.im:=rfl
@[simp] lemma neg_re (x:qa):(-x).re=-x.re:=rfl
@[simp] lemma neg_im (x:qa):(-x).im=-x.im:=rfl
@[simp] lemma sub_re (x y:qa):(x - y).re=x.re - y.re:=rfl
@[simp] lemma sub_im (x y:qa):(x - y).im=x.im - y.im:=rfl
@[simp] lemma mul_re (x y:qa):(x*y).re=x.re*y.re - x.im*y.im:=rfl
@[simp] lemma mul_im (x y:qa) :
  (x*y).im=x.re*y.im+x.im*y.re - x.im*y.im:=rfl
@[simp] lemma inv_re (x:qa):x⁻¹.re=(x.re - x.im) / x.norm:=rfl
@[simp] lemma inv_im (x:qa):x⁻¹.im=-x.im / x.norm:=rfl
@[simp] lemma natCast_re (n:ℕ):(n:qa).re=n:=rfl
@[simp] lemma natCast_im (n:ℕ):(n:qa).im=0:=rfl
@[simp] lemma intCast_re (n:ℤ):(n:qa).re=n:=rfl
@[simp] lemma intCast_im (n:ℤ):(n:qa).im=0:=rfl
@[simp] lemma ratCast_re (r:ℚ):(r:qa).re=r:=rfl
@[simp] lemma ratCast_im (r:ℚ):(r:qa).im=0:=rfl
@[simp] lemma ω_re:ω.re=0:=rfl
@[simp] lemma ω_im:ω.im=1:=rfl
@[simp] lemma q_re:q.re=0:=rfl
@[simp] lemma q_im:q.im=-1:=rfl
@[simp] lemma qi_re:qi.re=1:=rfl
@[simp] lemma qi_im:qi.im=1:=rfl
instance:Field qa where
 add_assoc a b c:=ext (by simp;ring) (by simp;ring)
 zero_add a:=ext (by simp) (by simp)
 add_zero a:=ext (by simp) (by simp)
 nsmul:=nsmulRec
 zsmul:=zsmulRec
 neg_add_cancel a:=ext (by simp) (by simp)
 add_comm a b:=ext (by simp;ring) (by simp;ring)
 sub_eq_add_neg a b:=ext (by simp;ring) (by simp;ring)
 mul_assoc a b c:=ext (by simp;ring) (by simp;ring)
 zero_mul a:=ext (by simp) (by simp)
 mul_zero a:=ext (by simp) (by simp)
 one_mul a:=ext (by simp) (by simp)
 mul_one a:=ext (by simp) (by simp)
 left_distrib a b c:=ext (by simp;ring) (by simp;ring)
 right_distrib a b c:=ext (by simp;ring) (by simp;ring)
 mul_comm a b:=ext (by simp;ring) (by simp;ring)
 natCast_zero:=ext (by simp) (by simp)
 natCast_succ n:=ext (by simp) (by simp)
 intCast_ofNat n:=ext (by simp) (by simp)
 intCast_negSucc n:=ext (by simp) (by simp)
 exists_pair_ne:=⟨0,1,fun h=>by have:=_Z qa.re h;norm_num at this⟩
 mul_inv_cancel a ha:=by
  have hn:a.norm≠0:=fun h0=>ha ((w4 a).mp h0);have hn':a.re^2 - a.re*a.im+a.im^2≠0:=hn;apply ext
  ·
   simp only [mul_re,inv_re,inv_im,one_re];change a.re*((a.re - a.im) / (a.re^2 - a.re*a.im+a.im^2)) -
    a.im*(-a.im / (a.re^2 - a.re*a.im+a.im^2))=1
   have hnum:a.re*(a.re - a.im) - a.im*(-a.im)=a.re^2 - a.re*a.im+a.im^2:=by
    ring
   rw [mul_div_assoc',mul_div_assoc',← sub_div,hnum,div_self hn']
  ·
   simp only [mul_im,inv_re,inv_im,one_im];rw [mul_div_assoc',mul_div_assoc',mul_div_assoc',← add_div,← sub_div];have hnum:a.re*-a.im+a.im*(a.re - a.im) - a.im*-a.im=0:=by ring
   rw [hnum,zero_div]
 inv_zero:=ext (by simp [norm]) (by simp [norm])
 nnqsmul:=_
 qsmul:=_
 ratCast_def r:=by
  have hden:(r.den:ℚ)≠0:=Nat.cast_ne_zero.mpr r.den_nz;have hnorm:((r.den:qa)).norm=(r.den:ℚ)^2:=by simp [norm]
  change (r:qa)=(r.num:qa)*((r.den:qa))⁻¹;apply ext
  ·
   simp only [mul_re,intCast_re,intCast_im,inv_re,inv_im,natCast_re,natCast_im,
    hnorm,ratCast_re,sub_zero,neg_zero,zero_div,x4]
   rw [sq,← div_div,div_self hden,one_div,← div_eq_mul_inv,Rat.num_div_den]
  ·
   simp only [mul_im,intCast_re,intCast_im,inv_re,inv_im,natCast_re,natCast_im,
    ratCast_im,neg_zero,zero_div,x4,x5,x6,sub_zero]
@[simp] lemma ofNat_re (n:ℕ) [n.AtLeastTwo]:(OfNat.ofNat n:qa).re=n:=rfl
@[simp] lemma ofNat_im (n:ℕ) [n.AtLeastTwo]:(OfNat.ofNat n:qa).im=0:=rfl
instance:CharZero qa where
 cast_injective a b h:=by
  have hre:=_Z qa.re h;simp at hre
  exact_mod_cast hre
lemma vYω:q=-ω:=by apply ext <;> simp
lemma ω_sq:ω^2=-ω - 1:=by apply ext <;> simp [sq]
lemma ω_cube:ω^3=1:=by apply ext <;> simp [p0]
lemma q5:q*qi=1:=by apply ext <;> simp
lemma vJ:qi*q=1:=by apply ext <;> simp
lemma vX:q^2=q - 1:=by apply ext <;> simp [sq]
lemma wx:q^3=-1:=by apply ext <;> simp [p0]
lemma vZω_sq:q^2=ω^2:=by apply ext <;> simp [sq]
lemma v2ω:qi^2=ω:=by apply ext <;> simp [sq]
lemma zx:q - qi≠0:=by
 intro h;have:=_Z qa.im h;norm_num at this
lemma qT:q≠0:=by
 intro h;have:=_Z qa.im h;norm_num at this
lemma qS:qi≠0:=by
 intro h;have:=_Z qa.re h;norm_num at this
lemma ω_ne_zero:ω≠0:=by
 intro h;have:=_Z qa.im h;norm_num at this
end qa
open qa
def wtA (u v:qa):qa:=q*u^2 - qi*v^2
def wtB (u v:qa):qa:=q*v^2 - qi*u^2
def wtC (u v:qa):qa:=(q - qi)*u*v
lemma vK (u:qa):wtA u u=(q - qi)*u^2:=by unfold wtA;ring
lemma vL (u:qa):wtB u u=(q - qi)*u^2:=by unfold wtB;ring
lemma vM (u:qa):wtC u u=(q - qi)*u^2:=by unfold wtC;ring
lemma vP:wtA 1 1=q - qi:=by simp [vK]
lemma vQ:wtB 1 1=q - qi:=by simp [vL]
lemma vS:wtC 1 1=q - qi:=by simp [vM]
lemma vt (u v:qa):wtB v u=wtA u v:=by unfold wtA wtB;ring
lemma k6 (v:qa):wtA (qi*v) v=0:=by
 unfold wtA
 calc
  q*(qi*v)^2 - qi*v^2=(q*qi)*qi*v^2 - qi*v^2:=by ring
  _ = 0:=by rw [q5];ring
lemma wq (u:qa):wtA u (q*u)=0:=by
 unfold wtA
 calc
  q*u^2 - qi*(q*u)^2=q*u^2 - (qi*q)*q*u^2:=by ring
  _ = 0:=by rw [vJ];ring
lemma vp (v:qa):wtB (q*v) v=0:=by
 rw [vt];exact wq v
lemma vc (u:qa):wtB u (qi*u)=0:=by
 rw [vt];exact k6 u
def wtV (u v:qa) (L T R Bo:Bool):qa :=
 match L,T,R,Bo with
 | false,false,false,false=>wtA u v
 | true,true,true,true=>wtA u v
 | false,true,false,true=>wtB u v
 | true,false,true,false=>wtB u v
 | false,false,true,true=>wtC u v
 | true,true,false,false=>wtC u v
 | _,_,_,_=>0
def q9 (u v:qa) (a b ap bp:Bool):qa :=
 match a,b,ap,bp with
 | false,false,false,false=>q^2*v^2 - qi^2*u^2
 | true,true,true,true=>q^2*v^2 - qi^2*u^2
 | false,true,false,true=>(q^2 - qi^2)*u*v
 | true,false,true,false=>(q^2 - qi^2)*u*v
 | false,true,true,false=>u^2 - v^2
 | true,false,false,true=>u^2 - v^2
 | _,_,_,_=>0
lemma vH (u v:qa) (L T R Bo:Bool) :
  wtV u v L T R Bo=wtV v u (!T) R (!Bo) L:=by
 cases L <;> cases T <;> cases R <;> cases Bo <;>
  simp only [wtV,_8,_9] <;>
  (try rfl) <;>
  (simp only [wtA,wtB,wtC];ring)
lemma vT (u v t:qa) :
  (q^2*v^2 - qi^2*u^2)*wtA u t*wtC v t =
  wtA v t*wtC u t*((q^2 - qi^2)*u*v) +
  wtC v t*wtB u t*(u^2 - v^2):=by
 simp only [wtA,wtB,wtC];apply qa.ext <;> simp [sq] <;> ring
lemma vU (u v t:qa) :
  (q^2*v^2 - qi^2*u^2)*wtC u t*wtB v t =
  wtC v t*wtB u t*((q^2 - qi^2)*u*v) +
  wtC u t*wtA v t*(u^2 - v^2):=by
 simp only [wtA,wtB,wtC];apply qa.ext <;> simp [sq] <;> ring
lemma vV (u v t:qa) :
  ((q^2 - qi^2)*u*v)*wtC u t*wtA v t +
  (u^2 - v^2)*wtB u t*wtC v t =
  wtC v t*wtA u t*(q^2*v^2 - qi^2*u^2):=by
 simp only [wtA,wtB,wtC];apply qa.ext <;> simp [sq] <;> ring
lemma vW (u v t:qa) :
  ((q^2 - qi^2)*u*v)*wtB u t*wtC v t +
  (u^2 - v^2)*wtC u t*wtA v t =
  wtC u t*wtB v t*(q^2*v^2 - qi^2*u^2):=by
 simp only [wtA,wtB,wtC];apply qa.ext <;> simp [sq] <;> ring
lemma vE (u v t:qa) :
  ((q^2 - qi^2)*u*v)*wtA u t*wtB v t =
  wtA v t*wtB u t*((q^2 - qi^2)*u*v) +
  wtC v t*wtC u t*(u^2 - v^2):=by
 simp only [wtA,wtB,wtC];apply qa.ext <;> simp [sq] <;> ring
lemma vI (u v t:qa) (L1 L2 T R1 R2 Bo:Bool) :
  (∑ m1:Bool,∑ m2:Bool,∑ tm:Bool,
   q9 u v L1 L2 m1 m2*wtV u t m1 T R1 tm*wtV v t m2 tm R2 Bo) =
  (∑ m1:Bool,∑ m2:Bool,∑ tm:Bool,
   wtV v t L1 T m1 tm*wtV u t L2 tm m2 Bo*q9 u v m1 m2 R1 R2):=by
 cases L1 <;> cases L2 <;> cases T <;> cases R1 <;> cases R2 <;> cases Bo <;>
  simp only [_0,q9,wtV,x5,x4,x6,x7] <;>
  first
  | rfl
  | ring1
  | linear_combination vT u v t
  | linear_combination vU u v t
  | linear_combination vV u v t
  | linear_combination vW u v t
  | linear_combination vE u v t
  | linear_combination -vE u v t
def q6 {R C:ℕ} (u:Fin R→qa) (v:Fin C→qa)
  (H:Fin R→Fin (C+1)→Bool) (V:Fin (R+1)→Fin C→Bool):qa :=
 ∏ i:Fin R,∏ j:Fin C,
  wtV (u i) (v j) (H i j.castSucc) (V i.castSucc j) (H i j.succ) (V i.succ j)
def qQ {R C:ℕ} (L R_bd:Fin R→Bool) (T B_bd:Fin C→Bool)
  (H:Fin R→Fin (C+1)→Bool) (V:Fin (R+1)→Fin C→Bool):Prop :=
 (∀ i,H i 0=L i)∧(∀ i,H i (Fin.last C)=R_bd i) ∧
 (∀ j,V 0 j=T j)∧(∀ j,V (Fin.last R) j=B_bd j)
instance {R C:ℕ} (L R_bd:Fin R→Bool) (T B_bd:Fin C→Bool)
  (H:Fin R→Fin (C+1)→Bool) (V:Fin (R+1)→Fin C→Bool) :
  Decidable (qQ L R_bd T B_bd H V):=by
 unfold qQ;infer_instance
def qd (R C:ℕ) (u:Fin R→qa) (v:Fin C→qa)
  (L:Fin R→Bool) (T:Fin C→Bool) (R_bd:Fin R→Bool) (B_bd:Fin C→Bool):qa :=
 ∑ H:Fin R→Fin (C+1)→Bool,∑ V:Fin (R+1)→Fin C→Bool,
  if qQ L R_bd T B_bd H V then q6 u v H V else 0
def qH (n:ℕ) (u v:Fin n→qa):qa :=
 qd n n u v (fun _=>false) (fun _=>false) (fun _=>true) (fun _=>true)
def qo {n:ℕ} (v:Fin n→qa):Fin (2*n)→qa :=
 fun j=>if h:j.1 < n then v ⟨j.1,h⟩ else v ⟨2*n - 1 - j.1,by omega⟩
def qI {n:ℕ} (b:Fin n→Bool):Fin (2*n)→Bool :=
 fun j=>if h:j.1 < n then b ⟨j.1,h⟩ else !(b ⟨2*n - 1 - j.1,by omega⟩)
def qE (n:ℕ) (u v:Fin n→qa):qa :=
 ∑ b:Fin n→Bool,
  qd n (2*n) u (qo v) (fun _=>false) (fun _=>false) (fun _=>true) (qI b)
def qj {n:ℕ} (v:Fin n→qa) (z:qa):Fin (2*n+1)→qa :=
 fun j =>
  if h1:j.1 < n then v ⟨j.1,h1⟩
  else if h2:j.1=n then z
  else v ⟨2*n - j.1,by omega⟩
def qr {n:ℕ} (b b':Fin n→Bool) (c:Bool):Fin (2*n+1)→Bool :=
 fun j =>
  if h1:j.1 < n then b ⟨j.1,h1⟩
  else if h2:j.1=n then c
  else b' ⟨2*n - j.1,by omega⟩
def qs (n:ℕ) (u v:Fin n→qa) (z:qa):qa :=
 ∑ b:Fin n→Bool,∑ b':Fin n→Bool,∑ c:Bool,
  qd n (2*n+1) u (qj v z)
   (fun _=>false) (fun _=>false) (fun _=>true) (qr b b' c) *
  qd 1 n (fun _=>z) v
   (fun _=>false) b (fun _=>c) (fun j=>!(b' j))
def qR (m:ℕ) (x:Fin m→qa):qa :=
 ∑ r:Fin m→Bool,
  qd m m x x (fun _=>false) (fun _=>false) r (fun i=>!(r i))
def qb {n:ℕ} {α:Type*} (f:Fin n→α) (a:α):Fin (n+1)→α :=
 fun i=>if h:i.1 < n then f ⟨i.1,h⟩ else a
@[simp] lemma snocFun_castSucc {n:ℕ} {α:Type*} (f:Fin n→α) (a:α) (i:Fin n) :
  qb f a i.castSucc=f i:=by
 simp [qb,i.2]
@[simp] lemma snocFun_last {n:ℕ} {α:Type*} (f:Fin n→α) (a:α) :
  qb f a (Fin.last n)=a:=by
 simp [qb]
@[simp] lemma snocFun_zero {n:ℕ} {α:Type*} (f:Fin (n+1)→α) (a:α) :
  qb f a 0=f 0:=by
 simp [qb]
def qt (m:ℕ) (x:Fin m→qa) (z:qa):qa :=
 ∑ r:Fin m→Bool,
  qd m (m+1) x (qb x z)
   (fun _=>false) (fun _=>false) r (qb (fun i=>!(r i)) (decide (Odd m)))
def ql (b:Bool):ℤ:=if b then 1 else 0
lemma zg (b:Bool):ql b=0∨ql b=1:=by
 cases b <;> simp [ql]
lemma zf (b:Bool):ql (!b)=1 - ql b:=by
 cases b <;> simp [ql]
lemma q4:Function.Injective ql:=by
 intro a b h;cases a <;> cases b <;> simp [ql] at h ⊢
def kp {R C:ℕ} (H:Fin R→Fin (C+1)→Bool) (V:Fin (R+1)→Fin C→Bool):Prop :=
 ∀ i:Fin R,∀ j:Fin C,
  ql (H i j.succ) - ql (H i j.castSucc) =
  ql (V i.succ j) - ql (V i.castSucc j)
instance {R C:ℕ} (H:Fin R→Fin (C+1)→Bool) (V:Fin (R+1)→Fin C→Bool) :
  Decidable (kp H V):=by
 unfold kp;infer_instance
lemma vd (L T R Bo:Bool) :
  wtV 1 1 L T R Bo =
   if ql R - ql L=ql Bo - ql T then q - qi else 0:=by
 cases L <;> cases T <;> cases R <;> cases Bo <;>
  simp [wtV,ql,vP,vQ,vS]
lemma w1 {R C:ℕ}
  (H:Fin R→Fin (C+1)→Bool) (V:Fin (R+1)→Fin C→Bool) :
  q6 (fun _:Fin R=>(1:qa)) (fun _:Fin C=>(1:qa)) H V =
   if kp H V then (q - qi)^(R*C) else 0:=by
 unfold q6
 by_cases hv:kp H V
 ·
  rw [y2 hv];have aa:∀ (i:Fin R) (j:Fin C),
    wtV 1 1 (H i j.castSucc) (V i.castSucc j) (H i j.succ) (V i.succ j)=q - qi:=by
   intro i j;rw [vd,y2 (hv i j)]
  simp_rw [aa,prod_const,_Q,_R,← pow_mul,mul_comm]
 ·
  rw [y3 hv];unfold kp at hv
  push Not at hv
  rcases hv with ⟨i0,j0,hij⟩
  refine prod_eq_zero (_F i0) ?_;refine prod_eq_zero (_F j0) ?_;rw [vd,y3 hij]
def zT {R C:ℕ} (L:Fin R→Bool) (T:Fin C→Bool)
  (R_bd:Fin R→Bool) (B_bd:Fin C→Bool) (M:Matrix (Fin R) (Fin C) ℤ):Prop :=
 (∀ i j,M i j=-1∨M i j=0∨M i j=1) ∧
 (∀ i k,let s:=ql (L i)+∑ j∈univ.filter (· ≤ k),M i j;s=0∨s=1) ∧
 (∀ j k,let s:=ql (T j)+∑ i∈univ.filter (· ≤ k),M i j;s=0∨s=1) ∧
 (∀ i,ql (L i)+∑ j:Fin C,M i j=ql (R_bd i)) ∧
 (∀ j,ql (T j)+∑ i:Fin R,M i j=ql (B_bd j))
lemma zZ {n:ℕ} (f:Fin (n+1)→ℤ) (k:Fin n) :
  (∑ j∈univ.filter (· ≤ k),(f j.succ - f j.castSucc))=f k.succ - f 0:=by
 cases n with
 | zero=>exact k.elim0
 | succ m =>
  induction k using Fin.induction with
  | zero =>
   have ad:univ.filter (· ≤ (0:Fin (m+1)))={0}:=by
    ext j;simp [Fin.le_iff_val_le_val]
   rw [ad,sum_singleton];rfl
  | succ k ih =>
   have ab:univ.filter (· ≤ k.succ) =
     insert k.succ (univ.filter (· ≤ k.castSucc)):=by
    ext j;simp only [_I,_F,true_and,mem_insert,
     Fin.le_iff_val_le_val,_d,_f]
    constructor
    ·
     intro h;by_cases heq:j.1=k.1+1
     · left;exact _b heq
     · right;omega
    ·
     rintro (rfl | h)
     · simp only [_d];omega
     · omega
   have aa:k.succ∉univ.filter (· ≤ k.castSucc):=by
    simp [Fin.le_iff_val_le_val]
   rw [ab,sum_insert aa,ih];have ac:k.castSucc.succ=k.succ.castSucc:=by ext;simp
   rw [ac];ring
lemma wc {n:ℕ} (f:Fin (n+1)→ℤ) :
  (∑ j:Fin n,(f j.succ - f j.castSucc))=f (Fin.last n) - f 0:=by
 cases n with
 | zero=>simp
 | succ m =>
  have ab:(univ:Finset (Fin (m+1))) =
    univ.filter (· ≤ Fin.last m):=by
   ext j;simp [Fin.le_last]
  rw [ab,zZ];have aa:(Fin.last m).succ=Fin.last (m+1):=by ext;simp
  rw [aa]
lemma wd {n:ℕ} (g:Fin n→ℤ) (j:Fin (n+1)) :
  (∑ k∈univ.filter (fun k:Fin n=>k.1 < j.1),g k) =
   match j with
   | ⟨0,_⟩=>0
   | ⟨m+1,hm⟩=>∑ k∈univ.filter (· ≤ (⟨m,by omega⟩:Fin n)),g k:=by
 rcases j with ⟨_ | m,hm⟩
 · simp
 ·
  refine _E ?_ (fun _ _=>rfl)
  ext k;simp [Fin.le_iff_val_le_val,Nat.lt_succ_iff]
lemma ki {n:ℕ} (g:Fin n→ℤ) (j:Fin n) :
  (∑ k∈univ.filter (fun k:Fin n=>k.1 < j.succ.1),g k) =
  (∑ k∈univ.filter (fun k:Fin n=>k.1 < j.castSucc.1),g k)+g j:=by
 have ab:univ.filter (fun k:Fin n=>k.1 < j.succ.1) =
   insert j (univ.filter (fun k:Fin n=>k.1 < j.castSucc.1)):=by
  ext k;simp only [_I,_F,true_and,mem_insert,
   _d,_f]
  constructor
  ·
   intro h;by_cases heq:k.1=j.1
   · left;exact _b heq
   · right;omega
  · rintro (rfl | h) <;> omega
 have aa:j∉univ.filter (fun k:Fin n=>k.1 < j.castSucc.1):=by
  simp
 rw [ab,sum_insert aa,add_comm]
lemma kr (s:ℤ) (hs:s=0∨s=1) :
  ql (decide (s=1))=s:=by
 rcases hs with rfl | rfl <;> rfl
lemma kI {R C:ℕ}
  (L:Fin R→Bool) (T:Fin C→Bool) (R_bd:Fin R→Bool) (B_bd:Fin C→Bool) :
  (univ.filter (fun p:(Fin R→Fin (C+1)→Bool)×(Fin (R+1)→Fin C→Bool) =>
   qQ L R_bd T B_bd p.1 p.2∧kp p.1 p.2)).card =
  Set.ncard {M:Matrix (Fin R) (Fin C) ℤ | zT L T R_bd B_bd M}:=by
 let S:Finset ((Fin R→Fin (C+1)→Bool)×(Fin (R+1)→Fin C→Bool)) :=
  univ.filter (fun p=>qQ L R_bd T B_bd p.1 p.2∧kp p.1 p.2)
 let fwd:((Fin R→Fin (C+1)→Bool)×(Fin (R+1)→Fin C→Bool)) →
   Matrix (Fin R) (Fin C) ℤ :=
  fun p i j=>ql (p.1 i j.succ) - ql (p.1 i j.castSucc)
 have ad:{M:Matrix (Fin R) (Fin C) ℤ | zT L T R_bd B_bd M}=fwd '' (S:Set _):=by
  ext M
  simp only [Set.mem_ofPred_eq,Set.mem_image,mem_coe,S,_I,
   _F,true_and]
  constructor
  ·
   intro hM
   rcases hM with ⟨hent,hrowps,hcolps,hrowtot,hcoltot⟩
   let H:Fin R→Fin (C+1)→Bool:=fun i j =>
    decide (ql (L i)+∑ k∈univ.filter (fun k:Fin C=>k.1 < j.1),M i k=1)
   let V:Fin (R+1)→Fin C→Bool:=fun i j =>
    decide (ql (T j)+∑ k∈univ.filter (fun k:Fin R=>k.1 < i.1),M k j=1)
   have aa:∀ i j,ql (H i j) =
     ql (L i)+∑ k∈univ.filter (fun k:Fin C=>k.1 < j.1),M i k:=by
    intro i j;have ae:ql (L i)+∑ k∈univ.filter (fun k:Fin C=>k.1 < j.1),M i k=0 ∨
      ql (L i)+∑ k∈univ.filter (fun k:Fin C=>k.1 < j.1),M i k=1:=by
     rw [wd]
     rcases j with ⟨_ | m,hm⟩
     · simp [zg]
     · exact hrowps i ⟨m,by omega⟩
    exact kr _ ae
   have ab:∀ i j,ql (V i j) =
     ql (T j)+∑ k∈univ.filter (fun k:Fin R=>k.1 < i.1),M k j:=by
    intro i j;have ae:ql (T j)+∑ k∈univ.filter (fun k:Fin R=>k.1 < i.1),M k j=0 ∨
      ql (T j)+∑ k∈univ.filter (fun k:Fin R=>k.1 < i.1),M k j=1:=by
     rw [wd]
     rcases i with ⟨_ | m,hm⟩
     · simp [zg]
     · exact hcolps j ⟨m,by omega⟩
    exact kr _ ae
   refine ⟨(H,V),⟨⟨?_,?_,?_,?_⟩,?_⟩,?_⟩
   · intro i;apply q4;rw [aa];simp
   ·
    intro i;apply q4;rw [aa];have af:univ.filter (fun k:Fin C=>k.1 < (Fin.last C).1)=univ:=by
     ext k;simp
    rw [af];exact hrowtot i
   · intro j;apply q4;rw [ab];simp
   ·
    intro j;apply q4;rw [ab];have af:univ.filter (fun k:Fin R=>k.1 < (Fin.last R).1)=univ:=by
     ext k;simp
    rw [af];exact hcoltot j
   ·
    intro i j;rw [aa,aa,ab,ab,ki,ki];ring
   ·
    ext i j;dsimp only [fwd]
    rw [aa,aa,ki];ring
  ·
   rintro ⟨⟨H,V⟩,⟨⟨hL,hR,hT,hB⟩,hval⟩,rfl⟩
   dsimp only at hL hR hT hB hval;refine ⟨?_,?_,?_,?_,?_⟩
   ·
    intro i j;dsimp only [fwd]
    cases H i j.succ <;> cases H i j.castSucc <;> simp [ql]
   ·
    intro i k;dsimp only [fwd];rw [zZ (fun j=>ql (H i j)),hL i]
    have:ql (L i)+(ql (H i k.succ) - ql (L i))=ql (H i k.succ):=by ring
    rw [this];exact zg _
   ·
    intro j k;dsimp only [fwd];have ag:∀ i:Fin R,ql (H i j.succ) - ql (H i j.castSucc) =
      ql (V i.succ j) - ql (V i.castSucc j):=fun i=>hval i j
    simp_rw [ag];rw [zZ (fun i=>ql (V i j)),hT j]
    have:ql (T j)+(ql (V k.succ j) - ql (T j))=ql (V k.succ j):=by ring
    rw [this];exact zg _
   ·
    intro i;dsimp only [fwd];rw [wc (fun j=>ql (H i j)),hL i,hR i];ring
   ·
    intro j;dsimp only [fwd];have ag:∀ i:Fin R,ql (H i j.succ) - ql (H i j.castSucc) =
      ql (V i.succ j) - ql (V i.castSucc j):=fun i=>hval i j
    simp_rw [ag];rw [wc (fun i=>ql (V i j)),hT j,hB j];ring
 have ah:Set.InjOn fwd (S:Set _):=by
  rintro ⟨H1,V1⟩ h1 ⟨H2,V2⟩ h2 heq
  simp only [mem_coe,S,_I,_F,true_and] at h1 h2;have hH:H1=H2:=by
   funext i j
   induction j using Fin.induction with
   | zero=>rw [h1.1.1 i,h2.1.1 i]
   | succ j ih =>
    have ac:=congrFun (congrFun heq i) j;dsimp only [fwd] at ac;rw [ih] at ac;apply q4;linarith
  have hV:V1=V2:=by
   funext i j
   induction i using Fin.induction with
   | zero=>rw [h1.1.2.2.1 j,h2.1.2.2.1 j]
   | succ i ih =>
    have ac:=congrFun (congrFun heq i) j;dsimp only [fwd] at ac;rw [h1.2 i j,h2.2 i j,ih] at ac;apply q4;linarith
  exact Prod.ext hH hV
 rw [ad,Set.InjOn.ncard_image ah,Set.ncard_coe_finset]
lemma kj {R C:ℕ}
  (L:Fin R→Bool) (T:Fin C→Bool) (R_bd:Fin R→Bool) (B_bd:Fin C→Bool) :
  qd R C (fun _=>1) (fun _=>1) L T R_bd B_bd =
   (q - qi)^(R*C) *
    (Set.ncard {M:Matrix (Fin R) (Fin C) ℤ | zT L T R_bd B_bd M}:qa):=by
 rw [← kI];unfold qd;rw [← Fintype.sum_prod_type'];have aa:(∑ p:(Fin R→Fin (C+1)→Bool)×(Fin (R+1)→Fin C→Bool),
   if qQ L R_bd T B_bd p.1 p.2 then q6 (fun _=>1) (fun _=>1) p.1 p.2 else 0) =
   ∑ p∈univ.filter (fun p:(Fin R→Fin (C+1)→Bool)×(Fin (R+1)→Fin C→Bool) =>
    qQ L R_bd T B_bd p.1 p.2∧kp p.1 p.2),(q - qi)^(R*C):=by
  rw [sum_filter];refine _E rfl fun p _=>?_;rw [w1]
  by_cases hm:qQ L R_bd T B_bd p.1 p.2 <;> by_cases hv:kp p.1 p.2 <;>
   simp [hm,hv]
 rw [aa,sum_const,nsmul_eq_mul,mul_comm]
lemma we (n:ℕ) :
  qH n (fun _=>1) (fun _=>1)=(q - qi)^(n^2)*(asmCount n:qa):=by
 unfold qH asmCount;rw [kj,sq];congr 3
 ext M
 simp only [Set.mem_setOf_eq,zT,IsASM,ql,_a,↓reduceIte,
  x7]
 tauto
lemma z3 {R C:ℕ} (L:Fin R→Bool) (T:Fin C→Bool)
  (R_bd:Fin R→Bool) (B_bd:Fin C→Bool) :
  {M:Matrix (Fin R) (Fin C) ℤ | zT L T R_bd B_bd M}.Finite:=by
 let f:(Fin R→Fin C→({-1,0,1}:Finset ℤ))→Matrix (Fin R) (Fin C) ℤ :=
  fun g i j=>(g i j).1
 refine (Set.finite_univ.image f).subset fun M hM=>?_;refine ⟨fun i j=>⟨M i j,by rcases hM.1 i j with h | h | h <;> simp [h]⟩,Set.mem_univ _,?_⟩
 ext i j;rfl
lemma zW {ι α:Type*} [Fintype ι]
  (S:ι→Set α) (hfin:∀ b,(S b).Finite)
  (hdisj:∀ b1 b2,b1≠b2→Disjoint (S b1) (S b2)) :
  (∑ b:ι,Set.ncard (S b))=Set.ncard (⋃ b:ι,S b):=by
 classical
 have aa:∀ (s:Finset ι),
   (∑ b∈s,Set.ncard (S b))=Set.ncard (⋃ b∈s,S b):=by
  intro s
  induction s using Finset.induction with
  | empty=>simp
  | insert a s ha ih =>
   rw [sum_insert ha,ih,set_biUnion_insert,
    Set.ncard_union_eq (Set.disjoint_iUnion₂_right.mpr fun b hb=>hdisj a b (fun h=>ha (h ▸ hb)))
     (hfin a) (s.finite_toSet.biUnion fun b _=>hfin b)]
 simpa using aa univ
lemma zh {N:ℕ} (f:Fin N→ℤ) (k:Fin N) :
  (∑ i∈univ.filter (· ≤ k),f i)+(∑ i∈univ.filter (k < ·),f i) =
  ∑ i:Fin N,f i:=by
 rw [← sum_union]
 · congr 1;ext i;simp [le_or_gt i k]
 · rw [disjoint_filter];intro i _ h1 h2;exact not_lt_of_ge h1 h2
lemma zL {n:ℕ} (f:Fin (2*n)→ℤ) :
  (∑ i:Fin (2*n),f i) =
  (∑ i:Fin n,f ⟨i.1,by omega⟩)+(∑ i:Fin n,f ⟨2*n - 1 - i.1,by omega⟩):=by
 have aa:(∑ i:Fin (2*n),f i) =
   (∑ i∈univ.filter (fun i:Fin (2*n)=>i.1 < n),f i) +
   (∑ i∈univ.filter (fun i:Fin (2*n)=>¬ i.1 < n),f i):=by
  rw [sum_filter_add_sum_filter_not]
 rw [aa];congr 1
 ·
  refine (sum_bij (fun (i:Fin n) _=>(⟨i.1,by omega⟩:Fin (2*n)))
   (fun i _=>by simp [i.2])
   (fun a _ b _ h=>_b (by simpa using _Z Fin.val h))
   (fun j hj=>⟨⟨j.1,(_I.mp hj).2⟩,_F _,rfl⟩)
   (fun _ _=>rfl)).symm
 ·
  refine (sum_bij (fun (i:Fin n) _=>(⟨2*n - 1 - i.1,by omega⟩:Fin (2*n)))
   (fun i _=>by simp;omega)
   (fun a _ b _ h=>_b (by have:=_Z Fin.val h;dsimp at this;omega))
   (fun j hj=>⟨⟨2*n - 1 - j.1,by have:=(_I.mp hj).2;omega⟩,
    _F _,by ext;dsimp;have:=(_I.mp hj).2;omega⟩)
   (fun _ _=>rfl)).symm
lemma q7 {n:ℕ} (f:Fin (2*n+1)→ℤ) :
  (∑ i:Fin (2*n+1),f i) =
  (∑ i:Fin n,f ⟨i.1,by omega⟩)+f ⟨n,by omega⟩ +
  (∑ i:Fin n,f ⟨2*n - i.1,by omega⟩):=by
 have h1:(∑ i:Fin (2*n+1),f i) =
   (∑ i∈univ.filter (fun i:Fin (2*n+1)=>i.1 < n),f i) +
   (∑ i∈univ.filter (fun i:Fin (2*n+1)=>¬ i.1 < n),f i):=by
  rw [sum_filter_add_sum_filter_not]
 have h2:(∑ i∈univ.filter (fun i:Fin (2*n+1)=>¬ i.1 < n),f i) =
   f ⟨n,by omega⟩ +
   (∑ i∈univ.filter (fun i:Fin (2*n+1)=>n < i.1),f i):=by
  have aa:(⟨n,by omega⟩:Fin (2*n+1)) ∈
    univ.filter (fun i:Fin (2*n+1)=>¬ i.1 < n):=by simp
  rw [← add_sum_erase _ _ aa];congr 1;refine _E ?_ fun _ _=>rfl
  ext i;simp only [mem_erase,_I,_F,true_and,ne_eq,
   Fin.ext_iff]
  omega
 rw [h1,h2,← add_assoc];congr 1
 ·
  congr 1;refine (sum_bij (fun (i:Fin n) _=>(⟨i.1,by omega⟩:Fin (2*n+1)))
   (fun i _=>by simp [i.2])
   (fun a _ b _ h=>_b (by simpa using _Z Fin.val h))
   (fun j hj=>⟨⟨j.1,(_I.mp hj).2⟩,_F _,rfl⟩)
   (fun _ _=>rfl)).symm
 ·
  refine (sum_bij (fun (i:Fin n) _=>(⟨2*n - i.1,by omega⟩:Fin (2*n+1)))
   (fun i _=>by simp;omega)
   (fun a _ b _ h=>_b (by have:=_Z Fin.val h;dsimp at this;omega))
   (fun j hj=>⟨⟨2*n - j.1,by have:=(_I.mp hj).2;omega⟩,
    _F _,by ext;dsimp;have:=(_I.mp hj).2;omega⟩)
   (fun _ _=>rfl)).symm
lemma ze {n N:ℕ} (hn:n ≤ N) (f:Fin N→ℤ) (k:Fin n) :
  (∑ i∈univ.filter (· ≤ (⟨k.1,by omega⟩:Fin N)),f i) =
  ∑ i∈univ.filter (· ≤ k),f ⟨i.1,by omega⟩:=by
 refine (sum_bij (fun (i:Fin n) _=>(⟨i.1,by omega⟩:Fin N))
  (fun i hi=>by simp only [_I,_F,true_and,m6] at hi ⊢;exact hi)
  (fun a _ b _ h=>_b (by simpa using _Z Fin.val h))
  (fun i hi=>⟨⟨i.1,by have:=(_I.mp hi).2;simp only [m6] at this;omega⟩,
   by simp only [_I,_F,true_and,m6] at hi ⊢;exact hi,rfl⟩)
  (fun _ _=>rfl)).symm
lemma zU {n N:ℕ} (hn:1 ≤ n) (hnN:n ≤ N) (f:Fin N→ℤ) :
  (∑ i∈univ.filter (· ≤ (⟨n - 1,by omega⟩:Fin N)),f i) =
  ∑ i:Fin n,f ⟨i.1,by omega⟩:=by
 refine (sum_bij (fun (i:Fin n) _=>(⟨i.1,by omega⟩:Fin N))
  (fun i _=>by simp only [_I,_F,true_and,m6];omega)
  (fun a _ b _ h=>_b (by simpa using _Z Fin.val h))
  (fun i hi=>⟨⟨i.1,by have:=(_I.mp hi).2;simp only [m6] at this;omega⟩,
   _F _,rfl⟩)
  (fun _ _=>rfl)).symm
lemma vk (n:ℕ):qo (fun _:Fin n=>(1:qa))=fun _=>1:=by
 funext j;simp [qo]
lemma vr (n:ℕ):qj (fun _:Fin n=>(1:qa)) 1=fun _=>1:=by
 funext j;simp [qj]
lemma vz (m:ℕ):qb (fun _:Fin m=>(1:qa)) 1=fun _=>1:=by
 funext j;simp [qb]
@[simp] private lemma boolToInt_false:ql false=0:=rfl
@[simp] private lemma boolToInt_true:ql true=1:=rfl
lemma w5 (n:ℕ) :
  qE n (fun _=>1) (fun _=>1)=(q - qi)^(2*n^2)*(htCount (2*n):qa):=by
 unfold qE htCount;simp_rw [vk,kj];rw [← _G,show n*(2*n)=2*n^2 by ring,← Nat.cast_sum]
 congr 1;norm_cast;let aa:Matrix (Fin n) (Fin (2*n)) ℤ→Matrix (Fin (2*n)) (Fin (2*n)) ℤ :=
  fun A i j=>if h:i.1 < n then A ⟨i.1,h⟩ j else A ⟨2*n - 1 - i.1,by omega⟩ j.rev
 let S:(Fin n→Bool)→Set (Matrix (Fin n) (Fin (2*n)) ℤ) :=
  fun b=>{A | zT (fun _=>false) (fun _=>false) (fun _=>true) (qI b) A}
 have ap:∀ b,Set.InjOn aa (S b):=by
  intro b A1 _ A2 _ heq
  ext i j
  have h:=congrFun (congrFun heq ⟨i.1,by omega⟩) j
  simpa [aa,i.2] using h
 have an:∀ b,Set.ncard (S b)=Set.ncard (aa '' S b):=fun b =>
  (Set.InjOn.ncard_image (ap b)).symm
 change (∑ b:Fin n→Bool,Set.ncard (S b))=_;simp_rw [an];rw [zW (fun b=>aa '' S b)
  (fun b=>(z3 _ _ _ _).image aa)
  (by
   intro b1 b2 hne;rw [Set.disjoint_left]
   rintro M ⟨A1,hA1,rfl⟩ ⟨A2,hA2,heq⟩
   apply hne;funext j;have hA:A1=A2:=by
    ext i c
    have h:=congrFun (congrFun heq ⟨i.1,by omega⟩) c
    simpa [aa,i.2] using h.symm
   subst hA;have h1:=hA1.2.2.2.2 ⟨j.1,by omega⟩
   have h2:=hA2.2.2.2.2 ⟨j.1,by omega⟩
   simp only [boolToInt_false,x7,qI,j.2,↓reduceDIte] at h1 h2;exact q4 (h1.symm.trans h2))]
 congr 1;ext M;simp only [Set.mem_iUnion,Set.mem_image,Set.mem_setOf_eq]
 constructor
 ·
  rintro ⟨b,A,hA,rfl⟩
  have ah:∀ i j,aa A i j=aa A i.rev j.rev:=by
   intro i j;dsimp only [aa]
   by_cases h:i.1 < n
   ·
    have ab:¬ i.rev.1 < n:=by simp [_c];omega
    simp only [h,ab,↓reduceDIte,_o];congr 1;ext;simp [_c];omega
   ·
    have ab:i.rev.1 < n:=by simp [_c];omega
    simp only [h,ab,↓reduceDIte];congr 1;ext;simp [_c];omega
  refine ⟨⟨?_,?_,?_,?_,?_⟩,ah⟩
  · intro i j;dsimp only [aa];split_ifs <;> exact hA.1 _ _
  ·
   intro i
   by_cases h:i.1 < n
   ·
    have ac:=hA.2.2.2.1 ⟨i.1,h⟩;simp only [boolToInt_false,x7] at ac
    simpa [aa,h] using ac
   ·
    have ac:=hA.2.2.2.1 ⟨2*n - 1 - i.1,by omega⟩
    simp only [boolToInt_false,x7] at ac;have aq:(∑ j:Fin (2*n),aa A i j) =
      ∑ j:Fin (2*n),A ⟨2*n - 1 - i.1,by omega⟩ j:=by
     simp only [aa,h,↓reduceDIte];exact Equiv.sum_comp (Equiv.ofBijective Fin.rev ⟨Fin.rev_injective,Fin.rev_surjective⟩)
      (fun j=>A ⟨2*n - 1 - i.1,by omega⟩ j)
    rw [aq];exact ac
  ·
   intro j;rw [zL];have ai:(∑ i:Fin n,aa A ⟨i.1,by omega⟩ j)=ql (qI b j):=by
    have hc:=hA.2.2.2.2 j;simp only [boolToInt_false,x7] at hc
    simpa [aa,Fin.is_lt] using hc
   have aj:(∑ i:Fin n,aa A ⟨2*n - 1 - i.1,by omega⟩ j)=ql (qI b j.rev):=by
    have hc:=hA.2.2.2.2 j.rev;simp only [boolToInt_false,x7] at hc
    convert hc using 1
    refine _E rfl fun i _=>?_;have hge:¬ (2*n - 1 - i.1) < n:=by omega
    simp only [aa,hge,↓reduceDIte];congr 1;ext;dsimp;omega
   rw [ai,aj];have ak:qI b j.rev=!(qI b j):=by
    simp only [qI,_c]
    by_cases hj:j.1 < n
    ·
     have ab:¬ (2*n - (j.1+1)) < n:=by omega
     simp only [hj,ab,↓reduceDIte];congr 2;ext;dsimp;omega
    ·
     have ab:2*n - (j.1+1) < n:=by omega
     simp only [hj,ab,↓reduceDIte,_X];congr 1;ext;dsimp;omega
   rw [ak,zf];ring
  ·
   intro i k
   by_cases h:i.1 < n
   ·
    have hp:=hA.2.1 ⟨i.1,h⟩ k;simp only [boolToInt_false,x7] at hp
    simpa [aa,h] using hp
   ·
    have ae:(∑ j:Fin (2*n),aa A i j)=1:=by
     have ac:=hA.2.2.2.1 ⟨2*n - 1 - i.1,by omega⟩
     simp only [boolToInt_false,x7,boolToInt_true] at ac;simp only [aa,h,↓reduceDIte];exact (Equiv.sum_comp (Equiv.ofBijective Fin.rev ⟨Fin.rev_injective,Fin.rev_surjective⟩)
      (A ⟨2*n - 1 - i.1,by omega⟩)).trans ac
    by_cases hk:k.1=2*n - 1
    ·
     have al:univ.filter (· ≤ k)=univ:=by
      ext j;simp only [_I,_F,true_and,iff_true,m6]
      have:=j.2;omega
     rw [al,ae];exact Or.inr rfl
    ·
     have af:=zh (fun j=>aa A i j) k;rw [ae] at af;let k':Fin (2*n):=⟨2*n - 2 - k.1,by omega⟩
     have hgt:(∑ j∈univ.filter (k < ·),aa A i j) =
       ∑ j∈univ.filter (· ≤ k'),A ⟨2*n - 1 - i.1,by omega⟩ j:=by
      refine sum_bij (fun j _=>j.rev)
       (fun j hj=>by
        simp only [_I,_F,true_and,m7,m6,
         _c] at hj ⊢
        dsimp [k'];omega)
       (fun a _ b _ heq=>Fin.rev_injective heq)
       (fun j hj=>⟨j.rev,by
        simp only [_I,_F,true_and,m7,m6,
         _c] at hj ⊢
        dsimp [k'] at hj;omega,_o j⟩)
       (fun j _=>by simp [aa,h])
     have hp:=hA.2.1 ⟨2*n - 1 - i.1,by omega⟩ k'
     simp only [boolToInt_false,x7] at hp
     rcases hp with hp | hp
     · right;linarith
     · left;linarith
  ·
   intro j k
   by_cases hk:k.1 < n
   ·
    have hp:=hA.2.2.1 j ⟨k.1,hk⟩;simp only [boolToInt_false,x7] at hp;have heq:(∑ i∈univ.filter (· ≤ k),aa A i j) =
      ∑ i∈univ.filter (· ≤ (⟨k.1,hk⟩:Fin n)),A i j:=by
     refine (sum_bij (fun (i:Fin n) _=>(⟨i.1,by omega⟩:Fin (2*n)))
      (fun i hi=>by
       simp only [_I,_F,true_and,m6] at hi ⊢;exact hi)
      (fun a _ b _ h=>_b (by simpa using _Z Fin.val h))
      (fun i hi=>⟨⟨i.1,by
       have:=(_I.mp hi).2;simp only [m6] at this;omega⟩,
       by simp only [_I,_F,true_and,m6] at hi ⊢;exact hi,rfl⟩)
      (fun i _=>by simp [aa,i.2])).symm
    rw [heq];exact hp
   ·
    have ae:(∑ i:Fin (2*n),aa A i j)=1:=by
     rw [zL];have ai:(∑ i:Fin n,aa A ⟨i.1,by omega⟩ j)=ql (qI b j):=by
      have hc:=hA.2.2.2.2 j;simp only [boolToInt_false,x7] at hc
      simpa [aa,Fin.is_lt] using hc
     have aj:(∑ i:Fin n,aa A ⟨2*n - 1 - i.1,by omega⟩ j)=ql (qI b j.rev):=by
      have hc:=hA.2.2.2.2 j.rev;simp only [boolToInt_false,x7] at hc
      convert hc using 1
      refine _E rfl fun i _=>?_;have hge:¬ (2*n - 1 - i.1) < n:=by omega
      simp only [aa,hge,↓reduceDIte];congr 1;ext;dsimp;omega
     rw [ai,aj];have ak:qI b j.rev=!(qI b j):=by
      simp only [qI,_c]
      by_cases hj:j.1 < n
      ·
       have ab:¬ (2*n - (j.1+1)) < n:=by omega
       simp only [hj,ab,↓reduceDIte];congr 2;ext;dsimp;omega
      ·
       have ab:2*n - (j.1+1) < n:=by omega
       simp only [hj,ab,↓reduceDIte,_X];congr 1;ext;dsimp;omega
     rw [ak,zf];ring
    by_cases hlast:k.1=2*n - 1
    ·
     have al:univ.filter (· ≤ k)=univ:=by
      ext i;simp only [_I,_F,true_and,iff_true,m6]
      have:=i.2;omega
     rw [al,ae];exact Or.inr rfl
    ·
     have af:=zh (fun i=>aa A i j) k;rw [ae] at af;let k':Fin n:=⟨2*n - 2 - k.1,by omega⟩
     have hgt:(∑ i∈univ.filter (k < ·),aa A i j) =
       ∑ i∈univ.filter (· ≤ k'),A i j.rev:=by
      refine sum_bij (fun i hi=>⟨2*n - 1 - i.1,by
        have:=(_I.mp hi).2;simp only [m7] at this;omega⟩)
       (fun i hi=>by
        simp only [_I,_F,true_and,m7,m6] at hi ⊢;dsimp [k'];omega)
       (fun a _ b _ h=>_b (by have:=_Z Fin.val h;dsimp at this;omega))
       (fun i hi=>⟨⟨2*n - 1 - i.1,by omega⟩,by
        simp only [_I,_F,true_and,m7,m6] at hi ⊢;dsimp [k'] at hi;omega,by ext;dsimp;omega⟩)
       (fun i hi=>by
        have hge:¬ i.1 < n:=by
         have:=(_I.mp hi).2;simp only [m7] at this;omega
        simp [aa,hge])
     have hp:=hA.2.2.1 j.rev k';simp only [boolToInt_false,x7] at hp
     rcases hp with hp | hp
     · right;linarith
     · left;linarith
 ·
  rintro ⟨hM,ah⟩
  let A:Matrix (Fin n) (Fin (2*n)) ℤ:=fun i j=>M ⟨i.1,by omega⟩ j
  let b:Fin n→Bool:=fun j=>decide ((∑ i:Fin n,A i ⟨j.1,by omega⟩)=1)
  refine ⟨b,A,?_,?_⟩
  ·
   have ad:∀ j:Fin (2*n),
     (∑ i:Fin n,A i j)=0∨(∑ i:Fin n,A i j)=1:=by
    intro j
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · left;simp
    ·
     have hp:=hM.2.2.2.2 j ⟨n - 1,by omega⟩
     dsimp only at hp;rw [zU (by omega) (by omega) (fun i=>M i j)] at hp
     exact hp
   have am:∀ j:Fin (2*n),(∑ i:Fin n,A i j)=ql (qI b j):=by
    intro j
    by_cases hj:j.1 < n
    ·
     simp only [qI,hj,↓reduceDIte,b,ql]
     rcases ad ⟨j.1,by omega⟩ with h0 | h1
     · simp [A,h0]
     · simp [A,h1]
    ·
     have ao:2*n - 1 - j.1 < n:=by omega
     have ae:=hM.2.2.1 j;rw [zL] at ae;have ag:(∑ i:Fin n,M ⟨2*n - 1 - i.1,by omega⟩ j) =
       ∑ i:Fin n,A i ⟨2*n - 1 - j.1,by omega⟩:=by
      refine _E rfl fun i _=>?_;rw [ah ⟨2*n - 1 - i.1,by omega⟩ j]
      congr 1 <;> ext <;> simp [_c] <;> omega
     simp only [qI,hj,↓reduceDIte,b,zf,ql]
     rcases ad ⟨2*n - 1 - j.1,by omega⟩ with h0 | h1
     ·
      simp only [h0,zero_ne_one,decide_false,_8,_a,↓reduceIte,sub_zero];dsimp only [A] at h0 ag ⊢;linarith
     ·
      simp only [h1,decide_true,_9,_a,↓reduceIte,sub_self];dsimp only [A] at h1 ag ⊢;linarith
   refine ⟨fun i j=>hM.1 ⟨i.1,by omega⟩ j,
    fun i k=>by simpa [A,ql] using hM.2.2.2.1 ⟨i.1,by omega⟩ k,
    fun j k=>?_,
    fun i=>by simpa [A,ql] using hM.2.1 ⟨i.1,by omega⟩,
    fun j=>by simpa [ql] using am j⟩
   have hp:=hM.2.2.2.2 j ⟨k.1,by omega⟩
   dsimp only at hp;rw [ze (by omega) (fun i=>M i j) k] at hp
   simpa [A,boolToInt_false] using hp
  ·
   ext i j;dsimp only [aa,A]
   by_cases h:i.1 < n
   · simp [h]
   ·
    simp only [h,↓reduceDIte];rw [ah i j];congr 1;ext;simp [_c];omega
lemma wf {N:ℕ} (M:Matrix (Fin N) (Fin N) ℤ)
  (hqt:∀ i j,M i j=M j i.rev)
  (hent:∀ i j,M i j=-1∨M i j=0∨M i j=1)
  (hrow:∀ i,∑ j:Fin N,M i j=1)
  (hrowp:∀ i k:Fin N,
   let s:=∑ j∈univ.filter (· ≤ k),M i j
   s=0∨s=1) :
  IsASM M:=by
 refine ⟨hent,hrow,?_,hrowp,?_⟩
 ·
  intro j
  calc
   (∑ i:Fin N,M i j)=∑ i:Fin N,M j i.rev :=
     _E rfl fun i _=>hqt i j
   _ = ∑ i:Fin N,M j i :=
     Equiv.sum_comp (Equiv.ofBijective Fin.rev ⟨Fin.rev_injective,Fin.rev_surjective⟩) (M j)
   _ = 1:=hrow j
 ·
  intro j k;have ab:(∑ i:Fin N,M i j)=1:=by
   calc
    (∑ i:Fin N,M i j)=∑ i:Fin N,M j i.rev :=
      _E rfl fun i _=>hqt i j
    _ = ∑ i:Fin N,M j i :=
      Equiv.sum_comp (Equiv.ofBijective Fin.rev ⟨Fin.rev_injective,Fin.rev_surjective⟩) (M j)
    _ = 1:=hrow j
  by_cases hlast:k.1=N - 1
  ·
   have ac:univ.filter (· ≤ k)=univ:=by
    ext i;simp only [_I,_F,true_and,iff_true,m6]
    have:=i.2;omega
   rw [ac,ab];exact Or.inr rfl
  ·
   have aa:=zh (fun i=>M i j) k;rw [ab] at aa;let k':Fin N:=⟨N - 2 - k.1,by omega⟩
   have hgt:(∑ i∈univ.filter (k < ·),M i j) =
     ∑ c∈univ.filter (· ≤ k'),M j c:=by
    refine sum_bij (fun i _=>i.rev)
     (fun i hi=>by
      simp only [_I,_F,true_and,m7,m6,
       _c] at hi ⊢
      dsimp [k'];omega)
     (fun a _ b _ h=>Fin.rev_injective h)
     (fun c hc=>⟨c.rev,by
      simp only [_I,_F,true_and,m7,m6,
       _c] at hc ⊢
      dsimp [k'] at hc;omega,_o c⟩)
     (fun i _=>hqt i j)
   rcases hrowp j k' with hp | hp
   · right;linarith
   · left;linarith
lemma w6 (m:ℕ) :
  qR m (fun _=>1)=(q - qi)^(m^2)*(qtCount (2*m):qa):=by
 unfold qR qtCount;simp_rw [kj];rw [← _G,← sq,← Nat.cast_sum];congr 1;norm_cast;let aa:Matrix (Fin m) (Fin m) ℤ→Matrix (Fin (2*m)) (Fin (2*m)) ℤ :=
  fun A i j =>
   if hi:i.1 < m then
    if hj:j.1 < m then A ⟨i.1,hi⟩ ⟨j.1,hj⟩
    else A ⟨2*m - 1 - j.1,by omega⟩ ⟨i.1,hi⟩
   else
    if hj:j.1 < m then A ⟨j.1,hj⟩ ⟨2*m - 1 - i.1,by omega⟩
    else A ⟨2*m - 1 - i.1,by omega⟩ ⟨2*m - 1 - j.1,by omega⟩
 let S:(Fin m→Bool)→Set (Matrix (Fin m) (Fin m) ℤ) :=
  fun r=>{A | zT (fun _=>false) (fun _=>false) r (fun i=>!(r i)) A}
 have ai:∀ r,Set.InjOn aa (S r):=by
  intro r A1 _ A2 _ heq;ext i j;have h:=congrFun (congrFun heq ⟨i.1,by omega⟩) ⟨j.1,by omega⟩
  simpa [aa,i.2,j.2] using h
 have ah:∀ r,Set.ncard (S r)=Set.ncard (aa '' S r):=fun r =>
  (Set.InjOn.ncard_image (ai r)).symm
 change (∑ r:Fin m→Bool,Set.ncard (S r))=_;simp_rw [ah];rw [zW (fun r=>aa '' S r)
  (fun r=>(z3 _ _ _ _).image aa)
  (by
   intro r1 r2 hne;rw [Set.disjoint_left]
   rintro M ⟨A1,hA1,rfl⟩ ⟨A2,hA2,heq⟩
   apply hne;funext i;have hA:A1=A2:=by
    ext a b
    have h:=congrFun (congrFun heq ⟨a.1,by omega⟩) ⟨b.1,by omega⟩
    simpa [aa,a.2,b.2] using h.symm
   subst hA;have h1:=hA1.2.2.2.1 i;have h2:=hA2.2.2.2.1 i;simp only [boolToInt_false,x7] at h1 h2;exact q4 (h1.symm.trans h2))]
 congr 1;ext M;simp only [Set.mem_iUnion,Set.mem_image,Set.mem_setOf_eq]
 constructor
 ·
  rintro ⟨r,A,hA,rfl⟩
  have hqt:∀ i j,aa A i j=aa A j i.rev:=by
   intro i j;dsimp only [aa]
   by_cases hi:i.1 < m <;> by_cases hj:j.1 < m
   ·
    have hir:¬ i.rev.1 < m:=by simp [_c];omega
    simp only [hi,hj,hir,↓reduceDIte];congr 1;ext;simp [_c];omega
   ·
    have hir:¬ i.rev.1 < m:=by simp [_c];omega
    simp only [hi,hj,hir,↓reduceDIte];congr 1;ext;simp [_c];omega
   ·
    have hir:i.rev.1 < m:=by simp [_c];omega
    simp only [hi,hj,hir,↓reduceDIte];congr 1;ext;simp [_c];omega
   ·
    have hir:i.rev.1 < m:=by simp [_c];omega
    simp only [hi,hj,hir,↓reduceDIte];congr 1;ext;simp [_c];omega
  have ad:∀ i:Fin (2*m),∑ j:Fin (2*m),aa A i j=1:=by
   intro i;rw [zL]
   by_cases hi:i.1 < m
   ·
    have hL:(∑ j:Fin m,aa A i ⟨j.1,by omega⟩)=ql (r ⟨i.1,hi⟩):=by
     have hr:=hA.2.2.2.1 ⟨i.1,hi⟩;simp only [boolToInt_false,x7] at hr
     simpa [aa,hi,Fin.is_lt] using hr
    have hR:(∑ j:Fin m,aa A i ⟨2*m - 1 - j.1,by omega⟩) =
      ql (!(r ⟨i.1,hi⟩)):=by
     have hc:=hA.2.2.2.2 ⟨i.1,hi⟩;simp only [boolToInt_false,x7] at hc
     convert hc using 1
     refine _E rfl fun j _=>?_;have hge:¬ (2*m - 1 - j.1) < m:=by omega
     simp only [aa,hi,hge,↓reduceDIte];congr 1;ext;dsimp;omega
    rw [hL,hR,zf];ring
   ·
    have hL:(∑ j:Fin m,aa A i ⟨j.1,by omega⟩) =
      ql (!(r ⟨2*m - 1 - i.1,by omega⟩)):=by
     have hc:=hA.2.2.2.2 ⟨2*m - 1 - i.1,by omega⟩
     simp only [boolToInt_false,x7] at hc
     simpa [aa,hi,Fin.is_lt] using hc
    have hR:(∑ j:Fin m,aa A i ⟨2*m - 1 - j.1,by omega⟩) =
      ql (r ⟨2*m - 1 - i.1,by omega⟩):=by
     have hr:=hA.2.2.2.1 ⟨2*m - 1 - i.1,by omega⟩
     simp only [boolToInt_false,x7] at hr
     convert hr using 1
     refine _E rfl fun j _=>?_;have hge:¬ (2*m - 1 - j.1) < m:=by omega
     simp only [aa,hi,hge,↓reduceDIte];congr 1;ext;dsimp;omega
    rw [hL,hR,zf];ring
  refine ⟨wf (aa A) hqt (fun i j=>by dsimp only [aa];split_ifs <;> exact hA.1 _ _) ad ?_,hqt⟩
  intro i k
  by_cases hk:k.1 < m
  ·
   by_cases hi:i.1 < m
   ·
    have hp:=hA.2.1 ⟨i.1,hi⟩ ⟨k.1,hk⟩;simp only [boolToInt_false,x7] at hp;have ab:k=⟨(⟨k.1,hk⟩:Fin m).1,by omega⟩:=rfl
    dsimp only;rw [ab,ze (by omega) (fun j=>aa A i j) ⟨k.1,hk⟩]
    simpa [aa,hi,Fin.is_lt] using hp
   ·
    have hp:=hA.2.2.1 ⟨2*m - 1 - i.1,by omega⟩ ⟨k.1,hk⟩
    simp only [boolToInt_false,x7] at hp;have ab:k=⟨(⟨k.1,hk⟩:Fin m).1,by omega⟩:=rfl
    dsimp only;rw [ab,ze (by omega) (fun j=>aa A i j) ⟨k.1,hk⟩]
    simpa [aa,hi,Fin.is_lt] using hp
  ·
   by_cases hlast:k.1=2*m - 1
   ·
    have aj:univ.filter (· ≤ k)=univ:=by
     ext j;simp only [_I,_F,true_and,iff_true,m6]
     have:=j.2;omega
    rw [aj,ad i];exact Or.inr rfl
   ·
    have ae:=zh (fun j=>aa A i j) k;rw [ad i] at ae;let k':Fin m:=⟨2*m - 2 - k.1,by omega⟩
    by_cases hi:i.1 < m
    ·
     have hgt:(∑ j∈univ.filter (k < ·),aa A i j) =
       ∑ j∈univ.filter (· ≤ k'),A j ⟨i.1,hi⟩:=by
      refine sum_bij (fun j hj=>⟨2*m - 1 - j.1,by
        have:=(_I.mp hj).2;simp only [m7] at this;omega⟩)
       (fun j hj=>by
        simp only [_I,_F,true_and,m7,m6] at hj ⊢;dsimp [k'];omega)
       (fun a _ b _ h=>_b (by have:=_Z Fin.val h;dsimp at this;omega))
       (fun j hj=>⟨⟨2*m - 1 - j.1,by omega⟩,by
        simp only [_I,_F,true_and,m7,m6] at hj ⊢;dsimp [k'] at hj;omega,by ext;dsimp;omega⟩)
       (fun j hj=>by
        have hge:¬ j.1 < m:=by
         have:=(_I.mp hj).2;simp only [m7] at this;omega
        simp [aa,hi,hge])
     have hp:=hA.2.2.1 ⟨i.1,hi⟩ k';simp only [boolToInt_false,x7] at hp
     rcases hp with hp | hp <;> [right;left] <;> linarith
    ·
     have hgt:(∑ j∈univ.filter (k < ·),aa A i j) =
       ∑ j∈univ.filter (· ≤ k'),A ⟨2*m - 1 - i.1,by omega⟩ j:=by
      refine sum_bij (fun j hj=>⟨2*m - 1 - j.1,by
        have:=(_I.mp hj).2;simp only [m7] at this;omega⟩)
       (fun j hj=>by
        simp only [_I,_F,true_and,m7,m6] at hj ⊢;dsimp [k'];omega)
       (fun a _ b _ h=>_b (by have:=_Z Fin.val h;dsimp at this;omega))
       (fun j hj=>⟨⟨2*m - 1 - j.1,by omega⟩,by
        simp only [_I,_F,true_and,m7,m6] at hj ⊢;dsimp [k'] at hj;omega,by ext;dsimp;omega⟩)
       (fun j hj=>by
        have hge:¬ j.1 < m:=by
         have:=(_I.mp hj).2;simp only [m7] at this;omega
        simp [aa,hi,hge])
     have hp:=hA.2.1 ⟨2*m - 1 - i.1,by omega⟩ k'
     simp only [boolToInt_false,x7] at hp
     rcases hp with hp | hp <;> [right;left] <;> linarith
 ·
  rintro ⟨hM,hqt⟩
  let A:Matrix (Fin m) (Fin m) ℤ:=fun i j=>M ⟨i.1,by omega⟩ ⟨j.1,by omega⟩
  let r:Fin m→Bool:=fun i=>decide ((∑ j:Fin m,A i j)=1);refine ⟨r,A,?_,?_⟩
  ·
   have af:∀ i:Fin m,(∑ j:Fin m,A i j)=0∨(∑ j:Fin m,A i j)=1:=by
    intro i
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Fin.elim0 i
    ·
     have hp:=hM.2.2.2.1 ⟨i.1,by omega⟩ ⟨m - 1,by omega⟩
     dsimp only at hp;rw [zU (by omega) (by omega) (fun j=>M ⟨i.1,by omega⟩ j)] at hp
     exact hp
   have ac:∀ i:Fin m,(∑ j:Fin m,A i j)=ql (r i):=by
    intro i;dsimp only [r,ql]
    rcases af i with h | h <;> simp [h]
   have ag:∀ j:Fin m,(∑ i:Fin m,A i j)=ql (!(r j)):=by
    intro j;have ak:=hM.2.1 ⟨j.1,by omega⟩
    rw [zL] at ak;have hR:(∑ i:Fin m,M ⟨j.1,by omega⟩ ⟨2*m - 1 - i.1,by omega⟩) =
      ∑ i:Fin m,A i j:=by
     refine _E rfl fun i _=>?_;dsimp only [A];rw [hqt ⟨i.1,by omega⟩ ⟨j.1,by omega⟩];congr 1;ext;simp [_c];omega
    have hL:=ac j;rw [zf];linarith
   refine ⟨fun i j=>hM.1 _ _,
    fun i k=>?_,
    fun j k=>?_,
    fun i=>by simpa [ql] using ac i,
    fun j=>by simpa [ql] using ag j⟩
   ·
    have hp:=hM.2.2.2.1 ⟨i.1,by omega⟩ ⟨k.1,by omega⟩
    dsimp only at hp;rw [ze (by omega) (fun j=>M ⟨i.1,by omega⟩ j) k] at hp
    simpa [A,boolToInt_false] using hp
   ·
    have hp:=hM.2.2.2.2 ⟨j.1,by omega⟩ ⟨k.1,by omega⟩
    dsimp only at hp;rw [ze (by omega) (fun i=>M i ⟨j.1,by omega⟩) k] at hp
    simpa [A,boolToInt_false] using hp
  ·
   ext i j;dsimp only [aa,A]
   by_cases hi:i.1 < m <;> by_cases hj:j.1 < m
   · simp [hi,hj]
   ·
    simp only [hi,hj,↓reduceDIte];have h:=hqt j.rev i;rw [_o] at h;rw [← h];congr 1;ext;simp [_c];omega
   ·
    simp only [hi,hj,↓reduceDIte];rw [hqt i j];congr 1;ext;simp [_c];omega
   ·
    simp only [hi,hj,↓reduceDIte];have h:=(hqt i j).trans (hqt j i.rev);rw [h];congr 1 <;> (ext;simp [_c];omega)
lemma wr (n:ℕ) :
  qs n (fun _=>1) (fun _=>1) 1 =
   (q - qi)^(2*n^2+2*n)*(htCount (2*n+1):qa):=by
 unfold qs htCount;simp_rw [vr,kj];have aw:∀ (a b:ℕ),
   (q - qi)^(n*(2*n+1))*(a:qa)*((q - qi)^(1*n)*(b:qa)) =
   (q - qi)^(2*n^2+2*n)*((a*b:ℕ):qa):=by
  intro a b;push_cast;have ax:n*(2*n+1)+1*n=2*n^2+2*n:=by ring
  rw [← ax,pow_add];ring
 simp_rw [aw,← _G,← Nat.cast_sum];congr 1;norm_cast;let ap:(Fin n→Bool)→(Fin n→Bool)→Bool→Set (Matrix (Fin n) (Fin (2*n+1)) ℤ) :=
  fun b b' c=>{A | zT (fun _=>false) (fun _=>false) (fun _=>true) (qr b b' c) A}
 let aq:(Fin n→Bool)→(Fin n→Bool)→Bool→Set (Matrix (Fin 1) (Fin n) ℤ) :=
  fun b b' c=>{R | zT (fun _=>false) b (fun _=>c) (fun j=>!(b' j)) R}
 let aa:Matrix (Fin n) (Fin (2*n+1)) ℤ×Matrix (Fin 1) (Fin n) ℤ →
   Matrix (Fin (2*n+1)) (Fin (2*n+1)) ℤ:=fun ⟨A,R⟩ i j =>
  if hi:i.1 < n then A ⟨i.1,hi⟩ j
  else if hi2:i.1=n then
   if hj:j.1 < n then R 0 ⟨j.1,hj⟩
   else if hj2:j.1=n then 1 - 2*∑ k:Fin n,R 0 k
   else R 0 ⟨2*n - j.1,by omega⟩
  else A ⟨2*n - i.1,by omega⟩ j.rev
 let P:(Fin n→Bool)×(Fin n→Bool)×Bool→Set (Matrix (Fin (2*n+1)) (Fin (2*n+1)) ℤ) :=
  fun ⟨b,b',c⟩=>aa '' (ap b b' c ×ˢ aq b b' c)
 have ao:(∑ b:Fin n→Bool,∑ b':Fin n→Bool,∑ c:Bool,
    Set.ncard (ap b b' c)*Set.ncard (aq b b' c)) =
   ∑ p:(Fin n→Bool)×(Fin n→Bool)×Bool,Set.ncard (P p):=by
  rw [_1];refine _E rfl fun b _=>?_;rw [_1];refine _E rfl fun b' _=>_E rfl fun c _=>?_;rw [← Set.ncard_prod]
  symm;refine Set.InjOn.ncard_image ?_
  rintro ⟨A1,R1⟩ _ ⟨A2,R2⟩ _ heq
  have hA:A1=A2:=by
   ext i j
   have h:=congrFun (congrFun heq ⟨i.1,by omega⟩) j
   simpa [aa,i.2] using h
  have hR:R1=R2:=by
   ext i j;fin_cases i
   have h:=congrFun (congrFun heq ⟨n,by omega⟩) ⟨j.1,by omega⟩
   simpa [aa,j.2] using h
  exact Prod.ext hA hR
 rw [ao,zW P
  (fun ⟨b,b',c⟩=>((z3 _ _ _ _).prod (z3 _ _ _ _)).image aa)
  (by
   rintro ⟨b1,b1',c1⟩ ⟨b2,b2',c2⟩ hne
   rw [Set.disjoint_left]
   rintro M ⟨⟨A1,R1⟩,⟨hA1,hR1⟩,rfl⟩ ⟨⟨A2,R2⟩,⟨hA2,hR2⟩,heq⟩
   have hA:A1=A2:=by
    ext i j;have h:=congrFun (congrFun heq ⟨i.1,by omega⟩) j;simpa [aa,i.2] using h.symm
   have hR:R1=R2:=by
    ext i j;fin_cases i
    have h:=congrFun (congrFun heq ⟨n,by omega⟩) ⟨j.1,by omega⟩;simpa [aa,j.2] using h.symm
   subst hA;subst hR;apply hne;refine Prod.ext ?_ (Prod.ext ?_ ?_)
   ·
    funext j;have h1:=hA1.2.2.2.2 ⟨j.1,by omega⟩;have h2:=hA2.2.2.2.2 ⟨j.1,by omega⟩
    simp only [boolToInt_false,x7,qr,j.2,↓reduceDIte] at h1 h2;exact q4 (h1.symm.trans h2)
   ·
    funext j;have h1:=hA1.2.2.2.2 ⟨2*n - j.1,by omega⟩;have h2:=hA2.2.2.2.2 ⟨2*n - j.1,by omega⟩
    have hgt:¬ (2*n - j.1) < n∧(2*n - j.1)≠n:=by omega
    have ac:(⟨2*n - (2*n - j.1),by omega⟩:Fin n)=j:=by ext;dsimp;omega
    simp only [boolToInt_false,x7,qr,hgt.1,hgt.2,
     ↓reduceDIte,ac] at h1 h2
    exact q4 (h1.symm.trans h2)
   ·
    have h1:=hA1.2.2.2.2 ⟨n,by omega⟩;have h2:=hA2.2.2.2.2 ⟨n,by omega⟩
    simp only [boolToInt_false,x7,qr,lt_irrefl,
     ↓reduceDIte] at h1 h2
    exact q4 (h1.symm.trans h2))]
 congr 1;ext M;simp only [Set.mem_iUnion,P,Set.mem_image,Set.mem_prod,Set.mem_setOf_eq,Prod.exists]
 constructor
 ·
  rintro ⟨b,b',c,A,R,⟨hA,hR⟩,rfl⟩
  have aj:∑ k:Fin n,R 0 k=ql c:=by
   have h:=hR.2.2.2.1 0
   simpa [ql] using h
  have ak:∀ j:Fin n,R 0 j=ql (!(b' j)) - ql (b j):=by
   intro j;have h:=hR.2.2.2.2 j;simp only [Fin.sum_univ_one] at h;linarith
  have af:∀ i j,aa (A,R) i j=aa (A,R) i.rev j.rev:=by
   intro i j;dsimp only [aa]
   by_cases hi:i.1 < n
   ·
    have hir:¬ i.rev.1 < n∧i.rev.1≠n:=by simp [_c];omega
    simp only [hi,hir.1,hir.2,↓reduceDIte,_o];congr 1;ext;simp [_c];omega
   ·
    by_cases hi2:i.1=n
    ·
     have hir:¬ i.rev.1 < n∧i.rev.1=n:=by simp [_c];omega
     simp only [y1 hi,dif_pos hi2,y1 hir.1,dif_pos hir.2]
     by_cases hj:j.1 < n
     ·
      have hjr:¬ j.rev.1 < n∧j.rev.1≠n:=by simp [_c];omega
      simp only [dif_pos hj,y1 hjr.1,y1 hjr.2];congr 1;ext;simp [_c];omega
     ·
      by_cases hj2:j.1=n
      ·
       have hjr:¬ j.rev.1 < n∧j.rev.1=n:=by simp [_c];omega
       simp only [y1 hj,dif_pos hj2,y1 hjr.1,dif_pos hjr.2]
      ·
       have hjr:j.rev.1 < n:=by simp [_c];omega
       simp only [y1 hj,y1 hj2,dif_pos hjr];congr 1;ext;simp [_c]
    ·
     have hir:i.rev.1 < n:=by simp [_c];omega
     simp only [y1 hi,y1 hi2,dif_pos hir];congr 1;ext;simp [_c]
  have al:∀ i:Fin (2*n+1),∑ j:Fin (2*n+1),aa (A,R) i j=1:=by
   intro i
   by_cases hi:i.1 < n
   ·
    have h:=hA.2.2.2.1 ⟨i.1,hi⟩;simp only [boolToInt_false,x7,boolToInt_true] at h
    simpa [aa,hi] using h
   ·
    by_cases hi2:i.1=n
    ·
     rw [q7];have hL:(∑ j:Fin n,aa (A,R) i ⟨j.1,by omega⟩)=∑ j:Fin n,R 0 j:=by
      refine _E rfl fun j _=>by simp [aa,y1 hi,dif_pos hi2,j.2]
     have hM:aa (A,R) i ⟨n,by omega⟩=1 - 2*∑ k:Fin n,R 0 k:=by
      simp [aa,y1 hi,dif_pos hi2]
     have hR':(∑ j:Fin n,aa (A,R) i ⟨2*n - j.1,by omega⟩)=∑ j:Fin n,R 0 j:=by
      refine _E rfl fun j _=>?_;have hgt:¬ (2*n - j.1) < n∧(2*n - j.1)≠n:=by omega
      simp only [aa,y1 hi,dif_pos hi2,y1 hgt.1,y1 hgt.2];congr 1;ext;dsimp;omega
     rw [hL,hM,hR'];ring
    ·
     have h:=hA.2.2.2.1 ⟨2*n - i.1,by omega⟩
     simp only [boolToInt_false,x7,boolToInt_true] at h;simp only [aa,hi,hi2,↓reduceDIte];have ag:=Equiv.sum_comp (Equiv.ofBijective Fin.rev ⟨Fin.rev_injective,Fin.rev_surjective⟩)
      (fun j=>A ⟨2*n - i.1,by omega⟩ j)
     exact ag.trans h
  have ar:∀ j:Fin (2*n+1),∑ i:Fin (2*n+1),aa (A,R) i j=1:=by
   intro j;rw [q7];have hT:(∑ i:Fin n,aa (A,R) ⟨i.1,by omega⟩ j)=ql (qr b b' c j):=by
    have h:=hA.2.2.2.2 j;simp only [boolToInt_false,x7] at h
    simpa [aa,Fin.is_lt] using h
   have hB:(∑ i:Fin n,aa (A,R) ⟨2*n - i.1,by omega⟩ j) =
     ql (qr b b' c j.rev):=by
    have h:=hA.2.2.2.2 j.rev;simp only [boolToInt_false,x7] at h
    convert h using 1
    refine _E rfl fun i _=>?_;have hgt:¬ (2*n - i.1) < n∧(2*n - i.1)≠n:=by omega
    simp only [aa,hgt.1,hgt.2,↓reduceDIte];congr 1;ext;dsimp;omega
   rw [hT,hB]
   by_cases hj:j.1 < n
   ·
    have hjr:¬ j.rev.1 < n∧j.rev.1≠n:=by simp [_c];omega
    have ac:(⟨2*n - j.rev.1,by simp [_c];omega⟩:Fin n)=⟨j.1,hj⟩:=by
     ext;simp [_c];omega
    simp only [qr,hj,hjr.1,hjr.2,↓reduceDIte,ac,aa,lt_irrefl];rw [ak ⟨j.1,hj⟩,zf];ring
   ·
    by_cases hj2:j.1=n
    ·
     have hjr:¬ j.rev.1 < n∧j.rev.1=n:=by simp [_c];omega
     simp only [qr,hj,hj2,hjr.1,hjr.2,↓reduceDIte,aa,lt_irrefl,aj];ring
    ·
     have hjr:j.rev.1 < n:=by simp [_c];omega
     have ac:(⟨j.rev.1,hjr⟩:Fin n)=⟨2*n - j.1,by omega⟩:=by
      ext;simp [_c]
     simp only [qr,hj,hj2,hjr,↓reduceDIte,ac,aa,lt_irrefl];rw [ak ⟨2*n - j.1,by omega⟩,zf];ring
  refine ⟨⟨?_,al,ar,?_,?_⟩,af⟩
  ·
   intro i j;dsimp only [aa];split_ifs
   · exact hA.1 _ _
   · exact hR.1 _ _
   · rw [aj];cases c <;> simp [ql]
   · exact hR.1 _ _
   · exact hA.1 _ _
  ·
   intro i k
   by_cases hi:i.1 < n
   ·
    have hp:=hA.2.1 ⟨i.1,hi⟩ k;simp only [boolToInt_false,x7] at hp
    simpa [aa,hi] using hp
   ·
    by_cases hi2:i.1=n
    ·
     by_cases hk:k.1 < n
     ·
      have hp:=hR.2.1 0 ⟨k.1,hk⟩;simp only [boolToInt_false,x7] at hp;have am:k=⟨(⟨k.1,hk⟩:Fin n).1,by omega⟩:=rfl
      dsimp only;rw [am,ze (by omega) (fun j=>aa (A,R) i j) ⟨k.1,hk⟩]
      simpa [aa,hi,hi2,Fin.is_lt] using hp
     ·
      by_cases hk2:k.1=n
      ·
       have ag:(∑ j∈univ.filter (· ≤ k),aa (A,R) i j) =
         (∑ j:Fin n,R 0 j)+(1 - 2*∑ j:Fin n,R 0 j):=by
        have as:(⟨n,by omega⟩:Fin (2*n+1))∈univ.filter (· ≤ k):=by
         simp only [_I,_F,true_and,m6];omega
        rw [← add_sum_erase _ _ as,add_comm];congr 1
        ·
         refine (sum_bij (fun (j:Fin n) _=>(⟨j.1,by omega⟩:Fin (2*n+1)))
          (fun j _=>by simp only [mem_erase,_I,_F,
           true_and,ne_eq,Fin.ext_iff,m6];omega)
          (fun a _ b _ h=>_b (by simpa using _Z Fin.val h))
          (fun j hj=>⟨⟨j.1,by
           simp only [mem_erase,_I,_F,true_and,
            ne_eq,Fin.ext_iff,m6] at hj;omega⟩,_F _,rfl⟩)
          (fun j _=>by simp [aa,hi,hi2,j.2])).symm
        · simp [aa,hi,hi2]
       rw [ag,aj];cases c <;> simp [ql]
      ·
       by_cases hlast:k.1=2*n
       ·
        have an:univ.filter (· ≤ k)=univ:=by
         ext j;simp only [_I,_F,true_and,iff_true,m6]
         have:=j.2;omega
        rw [an,al i];exact Or.inr rfl
       ·
        have ae:=zh (fun j=>aa (A,R) i j) k;rw [al i] at ae;let k':Fin n:=⟨2*n - 1 - k.1,by omega⟩
        have hgt:(∑ j∈univ.filter (k < ·),aa (A,R) i j) =
          ∑ j∈univ.filter (· ≤ k'),R 0 j:=by
         refine sum_bij (fun j hj=>⟨2*n - j.1,by
           have:=(_I.mp hj).2;simp only [m7] at this;omega⟩)
          (fun j hj=>by
           simp only [_I,_F,true_and,m7,m6] at hj ⊢;dsimp [k'];omega)
          (fun a _ b _ h=>_b (by have:=_Z Fin.val h;dsimp at this;omega))
          (fun j hj=>⟨⟨2*n - j.1,by omega⟩,by
           simp only [_I,_F,true_and,m7,m6] at hj ⊢;dsimp [k'] at hj;omega,by ext;dsimp;omega⟩)
          (fun j hj=>by
           have hgt':¬ j.1 < n∧j.1≠n:=by
            have:=(_I.mp hj).2;simp only [m7] at this;omega
           simp [aa,hi,hi2,hgt'.1,hgt'.2])
        have hp:=hR.2.1 0 k';simp only [boolToInt_false,x7] at hp
        rcases hp with hp | hp <;> [right;left] <;> linarith
    ·
     by_cases hlast:k.1=2*n
     ·
      have an:univ.filter (· ≤ k)=univ:=by
       ext j;simp only [_I,_F,true_and,iff_true,m6]
       have:=j.2;omega
      rw [an,al i];exact Or.inr rfl
     ·
      have ae:=zh (fun j=>aa (A,R) i j) k;rw [al i] at ae;let k':Fin (2*n+1):=⟨2*n - 1 - k.1,by omega⟩
      have hgt:(∑ j∈univ.filter (k < ·),aa (A,R) i j) =
        ∑ j∈univ.filter (· ≤ k'),A ⟨2*n - i.1,by omega⟩ j:=by
       refine sum_bij (fun j _=>j.rev)
        (fun j hj=>by
         simp only [_I,_F,true_and,m7,m6,
          _c] at hj ⊢
         dsimp [k'];omega)
        (fun a _ b _ h=>Fin.rev_injective h)
        (fun j hj=>⟨j.rev,by
         simp only [_I,_F,true_and,m7,m6,
          _c] at hj ⊢
         dsimp [k'] at hj;omega,_o j⟩)
        (fun j _=>by simp [aa,hi,hi2])
      have hp:=hA.2.1 ⟨2*n - i.1,by omega⟩ k'
      simp only [boolToInt_false,x7] at hp
      rcases hp with hp | hp <;> [right;left] <;> linarith
  ·
   intro j k
   by_cases hk:k.1 < n
   ·
    have hp:=hA.2.2.1 j ⟨k.1,hk⟩;simp only [boolToInt_false,x7] at hp;have am:k=⟨(⟨k.1,hk⟩:Fin n).1,by omega⟩:=rfl
    dsimp only;rw [am,ze (by omega) (fun i=>aa (A,R) i j) ⟨k.1,hk⟩]
    simpa [aa,Fin.is_lt] using hp
   ·
    by_cases hk2:k.1=n
    ·
     have ag:(∑ i∈univ.filter (· ≤ k),aa (A,R) i j) =
       ql (qr b b' c j)+aa (A,R) ⟨n,by omega⟩ j:=by
      have as:(⟨n,by omega⟩:Fin (2*n+1))∈univ.filter (· ≤ k):=by
       simp only [_I,_F,true_and,m6];omega
      rw [← add_sum_erase _ _ as,add_comm];congr 1;have hc:=hA.2.2.2.2 j;simp only [boolToInt_false,x7] at hc;rw [← hc];refine (sum_bij (fun (i:Fin n) _=>(⟨i.1,by omega⟩:Fin (2*n+1)))
       (fun i _=>by simp only [mem_erase,_I,_F,
        true_and,ne_eq,Fin.ext_iff,m6];omega)
       (fun a _ b _ h=>_b (by simpa using _Z Fin.val h))
       (fun i hi=>⟨⟨i.1,by
        simp only [mem_erase,_I,_F,true_and,
         ne_eq,Fin.ext_iff,m6] at hi;omega⟩,_F _,rfl⟩)
       (fun i _=>by simp [aa,i.2])).symm
     rw [ag]
     by_cases hj:j.1 < n
     ·
      simp only [qr,hj,↓reduceDIte,aa,lt_irrefl,ak ⟨j.1,hj⟩]
      have:=zg (!(b' ⟨j.1,hj⟩));rcases this with h | h <;> [left;right] <;> linarith
     ·
      by_cases hj2:j.1=n
      ·
       simp only [qr,hj,hj2,↓reduceDIte,aa,lt_irrefl,aj]
       cases c <;> simp [ql]
      ·
       simp only [qr,hj,hj2,↓reduceDIte,aa,lt_irrefl,ak ⟨2*n - j.1,by omega⟩,zf]
       have:=zg (b ⟨2*n - j.1,by omega⟩);rcases this with h | h <;> [right;left] <;> linarith
    ·
     by_cases hlast:k.1=2*n
     ·
      have an:univ.filter (· ≤ k)=univ:=by
       ext i;simp only [_I,_F,true_and,iff_true,m6]
       have:=i.2;omega
      rw [an,ar j];exact Or.inr rfl
     ·
      have ae:=zh (fun i=>aa (A,R) i j) k;rw [ar j] at ae;let k':Fin n:=⟨2*n - 1 - k.1,by omega⟩
      have hgt:(∑ i∈univ.filter (k < ·),aa (A,R) i j) =
        ∑ i∈univ.filter (· ≤ k'),A i j.rev:=by
       refine sum_bij (fun i hi=>⟨2*n - i.1,by
         have:=(_I.mp hi).2;simp only [m7] at this;omega⟩)
        (fun i hi=>by
         simp only [_I,_F,true_and,m7,m6] at hi ⊢;dsimp [k'];omega)
        (fun a _ b _ h=>_b (by have:=_Z Fin.val h;dsimp at this;omega))
        (fun i hi=>⟨⟨2*n - i.1,by omega⟩,by
         simp only [_I,_F,true_and,m7,m6] at hi ⊢;dsimp [k'] at hi;omega,by ext;dsimp;omega⟩)
        (fun i hi=>by
         have hgt':¬ i.1 < n∧i.1≠n:=by
          have:=(_I.mp hi).2;simp only [m7] at this;omega
         simp [aa,hgt'.1,hgt'.2])
      have hp:=hA.2.2.1 j.rev k';simp only [boolToInt_false,x7] at hp
      rcases hp with hp | hp <;> [right;left] <;> linarith
 ·
  rintro ⟨hM,af⟩
  let A:Matrix (Fin n) (Fin (2*n+1)) ℤ:=fun i j=>M ⟨i.1,by omega⟩ j
  let R:Matrix (Fin 1) (Fin n) ℤ:=fun _ j=>M ⟨n,by omega⟩ ⟨j.1,by omega⟩
  let b:Fin n→Bool:=fun j=>decide ((∑ i:Fin n,A i ⟨j.1,by omega⟩)=1)
  let b':Fin n→Bool:=fun j=>decide ((∑ i:Fin n,A i ⟨2*n - j.1,by omega⟩)=1)
  let c:Bool:=decide ((∑ i:Fin n,A i ⟨n,by omega⟩)=1)
  have ad:∀ j:Fin (2*n+1),
    (∑ i:Fin n,A i j)=0∨(∑ i:Fin n,A i j)=1:=by
   intro j
   rcases Nat.eq_zero_or_pos n with rfl | hn
   · left;simp
   ·
    have hp:=hM.2.2.2.2 j ⟨n - 1,by omega⟩
    dsimp only at hp;rw [zU (by omega) (by omega) (fun i=>M i j)] at hp
    exact hp
  have ab:∀ j:Fin (2*n+1),(∑ i:Fin n,A i j)=ql (qr b b' c j):=by
   intro j
   by_cases hj:j.1 < n
   ·
    simp only [qr,hj,↓reduceDIte,b,ql]
    rcases ad ⟨j.1,by omega⟩ with h | h <;> simp [A,h]
   ·
    by_cases hj2:j.1=n
    ·
     have ay:j=⟨n,by omega⟩:=_b hj2
     simp only [qr,y1 hj,dif_pos hj2,c,ql,ay]
     rcases ad ⟨n,by omega⟩ with h | h <;> simp [A,h]
    ·
     have ac:(⟨2*n - (2*n - j.1),by omega⟩:Fin (2*n+1))=j:=by ext;dsimp;omega
     simp only [qr,hj,hj2,↓reduceDIte,b',ql,ac]
     rcases ad j with h | h <;> simp [A,h]
  have ah:M ⟨n,by omega⟩ ⟨n,by omega⟩=1 - 2*∑ j:Fin n,R 0 j:=by
   have au:=hM.2.1 ⟨n,by omega⟩
   rw [q7] at au;have hR':(∑ j:Fin n,M ⟨n,by omega⟩ ⟨2*n - j.1,by omega⟩)=∑ j:Fin n,R 0 j:=by
    refine _E rfl fun j _=>?_;rw [af ⟨n,by omega⟩ ⟨2*n - j.1,by omega⟩]
    congr 1 <;> ext <;> simp [_c] <;> omega
   linarith
  have av:M ⟨n,by omega⟩ ⟨n,by omega⟩=1 - 2*ql c:=by
   have au:=hM.2.2.1 ⟨n,by omega⟩
   rw [q7] at au;have hT:(∑ i:Fin n,M ⟨i.1,by omega⟩ ⟨n,by omega⟩)=ql c:=by
    have:=ab ⟨n,by omega⟩;simpa [qr,A] using this
   have hB:(∑ i:Fin n,M ⟨2*n - i.1,by omega⟩ ⟨n,by omega⟩)=ql c:=by
    rw [← hT];refine _E rfl fun i _=>?_;rw [af ⟨2*n - i.1,by omega⟩ ⟨n,by omega⟩]
    congr 1 <;> ext <;> simp [_c] <;> omega
   linarith
  refine ⟨b,b',c,A,R,⟨?_,?_⟩,?_⟩
  ·
   refine ⟨fun i j=>hM.1 _ _,
    fun i k=>by simpa [A,ql] using hM.2.2.2.1 ⟨i.1,by omega⟩ k,
    fun j k=>?_,
    fun i=>by simpa [A,ql] using hM.2.1 ⟨i.1,by omega⟩,
    fun j=>by simpa [ql] using ab j⟩
   have hp:=hM.2.2.2.2 j ⟨k.1,by omega⟩
   dsimp only at hp;rw [ze (by omega) (fun i=>M i j) k] at hp
   simpa [A,boolToInt_false] using hp
  ·
   refine ⟨fun i j=>hM.1 _ _,
    fun i k=>?_,
    fun j k=>?_,
    fun i=>?_,
    fun j=>?_⟩
   ·
    fin_cases i;have hp:=hM.2.2.2.1 ⟨n,by omega⟩ ⟨k.1,by omega⟩
    dsimp only at hp;rw [ze (by omega) (fun j=>M ⟨n,by omega⟩ j) k] at hp
    simpa [R,boolToInt_false] using hp
   ·
    fin_cases k;have ai:=hM.2.2.1 ⟨j.1,by omega⟩
    rw [q7] at ai;have hT:(∑ i:Fin n,M ⟨i.1,by omega⟩ ⟨j.1,by omega⟩)=ql (b j):=by
     have:=ab ⟨j.1,by omega⟩;simpa [qr,j.2,A] using this
    have hB:(∑ i:Fin n,M ⟨2*n - i.1,by omega⟩ ⟨j.1,by omega⟩)=ql (b' j):=by
     have:=ab ⟨2*n - j.1,by omega⟩
     have hgt:¬ (2*n - j.1) < n∧(2*n - j.1)≠n:=by omega
     have ac:(⟨2*n - (2*n - j.1),by omega⟩:Fin n)=j:=by ext;dsimp;omega
     simp only [qr,hgt.1,hgt.2,↓reduceDIte,ac] at this;rw [← this];refine _E rfl fun i _=>?_;rw [af ⟨2*n - i.1,by omega⟩ ⟨j.1,by omega⟩]
     congr 1 <;> ext <;> simp [_c] <;> omega
    have ag:ql (b j)+∑ i∈univ.filter (· ≤ (0:Fin 1)),R i j =
      ql (!(b' j)):=by
     have hf:univ.filter (· ≤ (0:Fin 1))={0}:=by ext i;fin_cases i;simp
     rw [hf,sum_singleton,zf];dsimp only [R];linarith
    change (let s:=ql (b j)+∑ i∈univ.filter (· ≤ (0:Fin 1)),R i j;s=0∨s=1);dsimp only;rw [ag];exact zg _
   ·
    fin_cases i;simp only [boolToInt_false,x7]
    linarith
   ·
    have ai:=hM.2.2.1 ⟨j.1,by omega⟩
    rw [q7] at ai;have hT:(∑ i:Fin n,M ⟨i.1,by omega⟩ ⟨j.1,by omega⟩)=ql (b j):=by
     have:=ab ⟨j.1,by omega⟩;simpa [qr,j.2,A] using this
    have hB:(∑ i:Fin n,M ⟨2*n - i.1,by omega⟩ ⟨j.1,by omega⟩)=ql (b' j):=by
     have:=ab ⟨2*n - j.1,by omega⟩
     have hgt:¬ (2*n - j.1) < n∧(2*n - j.1)≠n:=by omega
     have ac:(⟨2*n - (2*n - j.1),by omega⟩:Fin n)=j:=by ext;dsimp;omega
     simp only [qr,hgt.1,hgt.2,↓reduceDIte,ac] at this;rw [← this];refine _E rfl fun i _=>?_;rw [af ⟨2*n - i.1,by omega⟩ ⟨j.1,by omega⟩]
     congr 1 <;> ext <;> simp [_c] <;> omega
    simp only [Fin.sum_univ_one,zf];dsimp only [R];linarith
  ·
   ext i j;dsimp only [aa,A,R]
   by_cases hi:i.1 < n
   · simp [hi]
   ·
    by_cases hi2:i.1=n
    ·
     simp only [y1 hi,dif_pos hi2]
     by_cases hj:j.1 < n
     · simp only [dif_pos hj];congr 1;ext;dsimp;omega
     ·
      by_cases hj2:j.1=n
      ·
       simp only [y1 hj,dif_pos hj2]
       calc
        1 - 2*∑ k:Fin n,M ⟨n,by omega⟩ ⟨k.1,by omega⟩
         = M ⟨n,by omega⟩ ⟨n,by omega⟩:=ah.symm
        _ = M i j:=by congr 1 <;> (ext;dsimp;omega)
      ·
       simp only [y1 hj,y1 hj2];rw [af i j];congr 1 <;> (ext;simp [_c];try omega)
    ·
     simp only [y1 hi,y1 hi2];rw [af i j];congr 1;ext;simp [_c]
lemma ws (m:ℕ) :
  qt m (fun _=>1) 1=(q - qi)^(m*(m+1))*(qtCount (2*m+1):qa):=by
 unfold qt qtCount;simp_rw [vz,kj];rw [← _G,← Nat.cast_sum];congr 1;norm_cast;let aa:Matrix (Fin m) (Fin (m+1)) ℤ→Matrix (Fin (2*m+1)) (Fin (2*m+1)) ℤ :=
  fun A i j =>
   if hi:i.1 < m then
    if hj:j.1 ≤ m then A ⟨i.1,hi⟩ ⟨j.1,by omega⟩
    else A ⟨2*m - j.1,by omega⟩ ⟨i.1,by omega⟩
   else if hj:j.1 < m then
    A ⟨j.1,hj⟩ ⟨2*m - i.1,by omega⟩
   else if hi2:i.1=m then
    if hj2:j.1=m then if Odd m then -1 else 1
    else A ⟨2*m - j.1,by omega⟩ ⟨m,by omega⟩
   else
    A ⟨2*m - i.1,by omega⟩ ⟨2*m - j.1,by omega⟩
 let S:(Fin m→Bool)→Set (Matrix (Fin m) (Fin (m+1)) ℤ) :=
  fun r=>{A | zT (fun _=>false) (fun _=>false) r
   (qb (fun i=>!(r i)) (decide (Odd m))) A}
 have an:∀ r,Set.InjOn aa (S r):=by
  intro r A1 _ A2 _ heq;ext i j;have h:=congrFun (congrFun heq ⟨i.1,by omega⟩) ⟨j.1,by omega⟩
  have ao:j.1 ≤ m:=by omega
  simpa [aa,i.2,ao] using h
 have al:∀ r,Set.ncard (S r)=Set.ncard (aa '' S r):=fun r =>
  (Set.InjOn.ncard_image (an r)).symm
 change (∑ r:Fin m→Bool,Set.ncard (S r))=_;simp_rw [al];rw [zW (fun r=>aa '' S r)
  (fun r=>(z3 _ _ _ _).image aa)
  (by
   intro r1 r2 hne;rw [Set.disjoint_left]
   rintro M ⟨A1,hA1,rfl⟩ ⟨A2,hA2,heq⟩
   apply hne;funext i;have hA:A1=A2:=by
    ext a b
    have h:=congrFun (congrFun heq ⟨a.1,by omega⟩) ⟨b.1,by omega⟩
    have ap:b.1 ≤ m:=by omega
    simpa [aa,a.2,ap] using h.symm
   subst hA;have h1:=hA1.2.2.2.1 i;have h2:=hA2.2.2.2.1 i;simp only [boolToInt_false,x7] at h1 h2;exact q4 (h1.symm.trans h2))]
 congr 1;ext M;simp only [Set.mem_iUnion,Set.mem_image,Set.mem_setOf_eq]
 constructor
 ·
  rintro ⟨r,A,hA,rfl⟩
  have hqt:∀ i j,aa A i j=aa A j i.rev:=by
   intro i j;dsimp only [aa]
   by_cases hi:i.1 < m
   ·
    by_cases hj:j.1 ≤ m
    ·
     by_cases hjl:j.1 < m
     ·
      have hir:¬ i.rev.1 ≤ m:=by simp [_c];omega
      simp only [dif_pos hi,dif_pos hj,dif_pos hjl,y1 hir];congr 1;all_goals (try ext;simp [_c];try omega)
     ·
      have hjm:j.1=m:=by omega
      have hir:¬ i.rev.1 < m∧i.rev.1≠m:=by simp [_c];omega
      simp only [dif_pos hi,dif_pos hj,y1 hjl,dif_pos hjm,y1 hir.1,y1 hir.2];congr 1;all_goals (try ext;simp [_c,hjm];try omega)
    ·
     have hir:¬ i.rev.1 < m∧i.rev.1≠m:=by simp [_c];omega
     have hjl:¬ j.1 < m∧j.1≠m:=by omega
     simp only [dif_pos hi,y1 hj,y1 hjl.1,y1 hjl.2,y1 hir.1,y1 hir.2];congr 1;all_goals (try ext;simp [_c];try omega)
   ·
    by_cases hjl:j.1 < m
    ·
     have hir:i.rev.1 ≤ m:=by simp [_c];omega
     simp only [y1 hi,dif_pos hjl,dif_pos hir];congr 1;all_goals (try ext;simp [_c];try omega)
    ·
     by_cases hi2:i.1=m
     ·
      by_cases hj2:j.1=m
      ·
       have hir:¬ i.rev.1 < m∧i.rev.1=m:=by simp [_c];omega
       simp only [y1 hi,y1 hjl,dif_pos hi2,dif_pos hj2,y1 hir.1,dif_pos hir.2]
      ·
       have hir:¬ i.rev.1 < m∧i.rev.1=m:=by simp [_c];omega
       simp only [y1 hi,y1 hjl,dif_pos hi2,y1 hj2,y1 hir.1,dif_pos hir.2];congr 1;all_goals (try ext;simp [_c];try omega)
     ·
      have hir:i.rev.1 < m:=by simp [_c];omega
      simp only [y1 hi,y1 hjl,y1 hi2,dif_pos hir];congr 1;all_goals (try ext;simp [_c];try omega)
  have ad:∀ i:Fin (2*m+1),∑ j:Fin (2*m+1),aa A i j=1:=by
   intro i;rw [q7]
   by_cases hi:i.1 < m
   ·
    have hL:(∑ j:Fin m,aa A i ⟨j.1,by omega⟩)+aa A i ⟨m,by omega⟩ =
      ql (r ⟨i.1,hi⟩):=by
     have hr:=hA.2.2.2.1 ⟨i.1,hi⟩;simp only [boolToInt_false,x7] at hr;rw [← hr,_k];congr 1
     · refine _E rfl fun j _=>by simp only [aa,dif_pos hi,dif_pos (show j.1 ≤ m by omega)];rfl
     · simp only [aa,dif_pos hi,dif_pos (le_refl m)];rfl
    have hR:(∑ j:Fin m,aa A i ⟨2*m - j.1,by omega⟩)=ql (!(r ⟨i.1,hi⟩)):=by
     have hc:=hA.2.2.2.2 ⟨i.1,by omega⟩
     simp only [boolToInt_false,x7] at hc;have hsn:qb (fun t=>!(r t)) (decide (Odd m)) ⟨i.1,by omega⟩=!(r ⟨i.1,hi⟩):=by
      simp [qb,hi]
     rw [hsn] at hc;rw [← hc];refine _E rfl fun j _=>?_;have hgt:¬ (2*m - j.1) ≤ m:=by omega
     simp only [aa,dif_pos hi,y1 hgt];congr 1;all_goals (try ext;dsimp;try omega)
    rw [hL,hR,zf];ring
   ·
    by_cases hi2:i.1=m
    ·
     have hC:(∑ j:Fin m,A j (Fin.last m))=ql (decide (Odd m)):=by
      have hc:=hA.2.2.2.2 (Fin.last m)
      simpa [boolToInt_false,snocFun_last] using hc
     have hL:(∑ j:Fin m,aa A i ⟨j.1,by omega⟩)=ql (decide (Odd m)):=by
      rw [← hC];refine _E rfl fun j _=>?_;simp only [aa,y1 hi,dif_pos j.2];congr 1;ext;dsimp;omega
     have hR:(∑ j:Fin m,aa A i ⟨2*m - j.1,by omega⟩)=ql (decide (Odd m)):=by
      rw [← hC];refine _E rfl fun j _=>?_;have hgt:¬ (2*m - j.1) < m∧(2*m - j.1)≠m:=by omega
      simp only [aa,y1 hi,dif_pos hi2,y1 hgt.1,y1 hgt.2];congr 1;all_goals (try ext;simp;try omega)
     have hM:aa A i ⟨m,by omega⟩=if Odd m then -1 else 1:=by
      simp [aa,y1 hi,dif_pos hi2]
     rw [hL,hM,hR];by_cases ho:Odd m <;> simp [ho,ql]
    ·
     have hL:(∑ j:Fin m,aa A i ⟨j.1,by omega⟩) =
       ql (!(r ⟨2*m - i.1,by omega⟩)):=by
      have hc:=hA.2.2.2.2 ⟨2*m - i.1,by omega⟩
      have hsn:qb (fun t=>!(r t)) (decide (Odd m)) ⟨2*m - i.1,by omega⟩ =
        !(r ⟨2*m - i.1,by omega⟩):=by
       simp only [qb,show 2*m - i.1 < m by omega,↓reduceDIte]
      simp only [boolToInt_false,x7,hsn] at hc;rw [← hc];refine _E rfl fun j _=>by simp [aa,y1 hi,dif_pos j.2]
     have hR:aa A i ⟨m,by omega⟩+(∑ j:Fin m,aa A i ⟨2*m - j.1,by omega⟩) =
       ql (r ⟨2*m - i.1,by omega⟩):=by
      have hr:=hA.2.2.2.1 ⟨2*m - i.1,by omega⟩
      simp only [boolToInt_false,x7] at hr;rw [← hr,_k,add_comm];congr 1
      ·
       refine _E rfl fun j _=>?_;have hgt:¬ (2*m - j.1) < m:=by omega
       simp only [aa,y1 hi,y1 hi2,y1 hgt];congr 1;ext;dsimp;omega
      · simp only [aa,y1 hi,y1 hi2,y1 (lt_irrefl m)];congr 1;ext;simp;omega
     rw [add_assoc,hL,hR,zf];ring
  refine ⟨wf (aa A) hqt (fun i j=>by
   dsimp only [aa];split_ifs
   · exact hA.1 _ _
   · exact hA.1 _ _
   · exact hA.1 _ _
   · exact Or.inl rfl
   · exact Or.inr (Or.inr rfl)
   · exact hA.1 _ _
   · exact hA.1 _ _) ad ?_,hqt⟩
  intro i k
  by_cases hi:i.1 < m
  ·
   by_cases hk:k.1 ≤ m
   ·
    have hp:=hA.2.1 ⟨i.1,hi⟩ ⟨k.1,by omega⟩
    simp only [boolToInt_false,x7] at hp;have ae:k=⟨(⟨k.1,by omega⟩:Fin (m+1)).1,by omega⟩:=rfl
    dsimp only;rw [ae,ze (by omega) (fun j=>aa A i j) ⟨k.1,by omega⟩]
    simpa [aa,hi,show ∀ j:Fin (m+1),j.1 ≤ m from fun j=>by omega] using hp
   ·
    by_cases hlast:k.1=2*m
    ·
     have ai:univ.filter (· ≤ k)=univ:=by
      ext j;simp only [_I,_F,true_and,iff_true,m6]
      have:=j.2;omega
     rw [ai,ad i];exact Or.inr rfl
    ·
     have ab:=zh (fun j=>aa A i j) k;rw [ad i] at ab;let k':Fin m:=⟨2*m - 1 - k.1,by omega⟩
     have hgt:(∑ j∈univ.filter (k < ·),aa A i j) =
       ∑ j∈univ.filter (· ≤ k'),A j ⟨i.1,by omega⟩:=by
      refine sum_bij (fun j hj=>⟨2*m - j.1,by
        have:=(_I.mp hj).2;simp only [m7] at this;omega⟩)
       (fun j hj=>by
        simp only [_I,_F,true_and,m7,m6] at hj ⊢;dsimp [k'];omega)
       (fun a _ b _ h=>_b (by have:=_Z Fin.val h;dsimp at this;omega))
       (fun j hj=>⟨⟨2*m - j.1,by omega⟩,by
        simp only [_I,_F,true_and,m7,m6] at hj ⊢;dsimp [k'] at hj;omega,by ext;dsimp;omega⟩)
       (fun j hj=>by
        have hgt':¬ j.1 ≤ m:=by
         have:=(_I.mp hj).2;simp only [m7] at this;omega
        simp [aa,hi,hgt'])
     have hp:=hA.2.2.1 ⟨i.1,by omega⟩ k'
     simp only [boolToInt_false,x7] at hp
     rcases hp with hp | hp <;> [right;left] <;> linarith
  ·
   by_cases hk:k.1 < m
   ·
    have hp:=hA.2.2.1 ⟨2*m - i.1,by omega⟩ ⟨k.1,hk⟩
    simp only [boolToInt_false,x7] at hp;have ae:k=⟨(⟨k.1,hk⟩:Fin m).1,by omega⟩:=rfl
    dsimp only;rw [ae,ze (by omega) (fun j=>aa A i j) ⟨k.1,hk⟩]
    simpa [aa,hi,Fin.is_lt] using hp
   ·
    by_cases hlast:k.1=2*m
    ·
     have ai:univ.filter (· ≤ k)=univ:=by
      ext j;simp only [_I,_F,true_and,iff_true,m6]
      have:=j.2;omega
     rw [ai,ad i];exact Or.inr rfl
    ·
     have ab:=zh (fun j=>aa A i j) k;rw [ad i] at ab
     by_cases hi2:i.1=m
     ·
      let k':Fin m:=⟨2*m - 1 - k.1,by omega⟩
      have hgt:(∑ j∈univ.filter (k < ·),aa A i j) =
        ∑ j∈univ.filter (· ≤ k'),A j (Fin.last m):=by
       refine sum_bij (fun j hj=>⟨2*m - j.1,by
         have:=(_I.mp hj).2;simp only [m7] at this;omega⟩)
        (fun j hj=>by
         simp only [_I,_F,true_and,m7,m6] at hj ⊢;dsimp [k'];omega)
        (fun a _ b _ h=>_b (by have:=_Z Fin.val h;dsimp at this;omega))
        (fun j hj=>⟨⟨2*m - j.1,by omega⟩,by
         simp only [_I,_F,true_and,m7,m6] at hj ⊢;dsimp [k'] at hj;omega,by ext;dsimp;omega⟩)
        (fun j hj=>by
         have hgt':¬ j.1 < m∧j.1≠m:=by
          have:=(_I.mp hj).2;simp only [m7] at this;omega
         simp only [aa,y1 hi,dif_pos hi2,y1 hgt'.1,y1 hgt'.2];congr 1;all_goals (try ext;simp;try omega))
      have hp:=hA.2.2.1 (Fin.last m) k';simp only [boolToInt_false,x7] at hp
      rcases hp with hp | hp <;> [right;left] <;> linarith
     ·
      let k':Fin (m+1):=⟨2*m - 1 - k.1,by omega⟩
      have hgt:(∑ j∈univ.filter (k < ·),aa A i j) =
        ∑ j∈univ.filter (· ≤ k'),A ⟨2*m - i.1,by omega⟩ j:=by
       refine sum_bij (fun j hj=>⟨2*m - j.1,by
         have:=(_I.mp hj).2;simp only [m7] at this;omega⟩)
        (fun j hj=>by
         simp only [_I,_F,true_and,m7,m6] at hj ⊢;dsimp [k'];omega)
        (fun a _ b _ h=>_b (by have:=_Z Fin.val h;dsimp at this;omega))
        (fun j hj=>⟨⟨2*m - j.1,by omega⟩,by
         simp only [_I,_F,true_and,m7,m6] at hj ⊢;dsimp [k'] at hj;omega,by ext;dsimp;omega⟩)
        (fun j hj=>by
         have hgt':¬ j.1 < m:=by
          have:=(_I.mp hj).2;simp only [m7] at this;omega
         simp [aa,hi,hi2,hgt'])
      have hp:=hA.2.1 ⟨2*m - i.1,by omega⟩ k'
      simp only [boolToInt_false,x7] at hp
      rcases hp with hp | hp <;> [right;left] <;> linarith
 ·
  rintro ⟨hM,hqt⟩
  let A:Matrix (Fin m) (Fin (m+1)) ℤ:=fun i j=>M ⟨i.1,by omega⟩ ⟨j.1,by omega⟩
  let r:Fin m→Bool:=fun i=>decide ((∑ j:Fin (m+1),A i j)=1);have ac:M ⟨m,by omega⟩ ⟨m,by omega⟩=if Odd m then -1 else 1:=by
   have af:∑ i:Fin (2*m+1),∑ j:Fin (2*m+1),M i j=(2*m+1:ℤ):=by
    simp_rw [hM.2.1];simp
   have horb:∑ i:Fin (2*m+1),∑ j:Fin (2*m+1),M i j =
     4*(∑ i:Fin m,∑ j:Fin (m+1),A i j)+M ⟨m,by omega⟩ ⟨m,by omega⟩:=by
    have h1:∀ f:Fin (2*m+1)→ℤ,
      ∑ i:Fin (2*m+1),f i =
      (∑ i:Fin m,f ⟨i.1,by omega⟩)+f ⟨m,by omega⟩+(∑ i:Fin m,f ⟨2*m - i.1,by omega⟩) :=
     fun f=>q7 f
    rw [h1];have hQ1:∑ i:Fin m,∑ j:Fin (2*m+1),M ⟨i.1,by omega⟩ j =
      (∑ i:Fin m,∑ j:Fin (m+1),A i j)+(∑ i:Fin m,∑ j:Fin m,A j ⟨i.1,by omega⟩):=by
     rw [← _O];refine _E rfl fun i _=>?_;rw [q7,_k];congr 1;refine _E rfl fun j _=>?_;dsimp only [A];rw [hqt ⟨j.1,by omega⟩ ⟨i.1,by omega⟩];congr 1;ext;simp [_c]
    have hQ2:∑ j:Fin (2*m+1),M ⟨m,by omega⟩ j =
      2*(∑ j:Fin m,A j (Fin.last m))+M ⟨m,by omega⟩ ⟨m,by omega⟩:=by
     rw [q7];have hL:∑ j:Fin m,M ⟨m,by omega⟩ ⟨j.1,by omega⟩=∑ j:Fin m,A j (Fin.last m):=by
      refine _E rfl fun j _=>?_;rw [hqt ⟨m,by omega⟩ ⟨j.1,by omega⟩];dsimp only [A];congr 1;ext;simp [_c];omega
     have hR:∑ j:Fin m,M ⟨m,by omega⟩ ⟨2*m - j.1,by omega⟩=∑ j:Fin m,A j (Fin.last m):=by
      refine _E rfl fun j _=>?_;dsimp only [A];simp only [_g];rw [hqt ⟨j.1,by omega⟩ ⟨m,by omega⟩];congr 1;ext;simp [_c]
     linarith
    have hQ3:∑ i:Fin m,∑ j:Fin (2*m+1),M ⟨2*m - i.1,by omega⟩ j =
      (∑ i:Fin m,∑ j:Fin (m+1),A i j)+(∑ i:Fin m,∑ j:Fin m,A j ⟨i.1,by omega⟩):=by
     rw [← _O];refine _E rfl fun i _=>?_;rw [q7,_k];have hL:∑ j:Fin m,M ⟨2*m - i.1,by omega⟩ ⟨j.1,by omega⟩ =
       ∑ j:Fin m,A j ⟨i.1,by omega⟩:=by
      refine _E rfl fun j _=>?_;rw [hqt ⟨2*m - i.1,by omega⟩ ⟨j.1,by omega⟩];congr 1;ext;simp [_c];omega
     have hM':M ⟨2*m - i.1,by omega⟩ ⟨m,by omega⟩=A i (Fin.last m):=by
      have h:=(hqt ⟨2*m - i.1,by omega⟩ ⟨m,by omega⟩).trans
       (hqt ⟨m,by omega⟩ (⟨2*m - i.1,by omega⟩:Fin (2*m+1)).rev)
      rw [h];congr 1 <;> ext <;> simp [_c] <;> omega
     have hR:∑ j:Fin m,M ⟨2*m - i.1,by omega⟩ ⟨2*m - j.1,by omega⟩ =
       ∑ j:Fin m,A i j.castSucc:=by
      refine _E rfl fun j _=>?_;have h:=(hqt ⟨2*m - i.1,by omega⟩ ⟨2*m - j.1,by omega⟩).trans
       (hqt ⟨2*m - j.1,by omega⟩ (⟨2*m - i.1,by omega⟩:Fin (2*m+1)).rev)
      rw [h];congr 1 <;> ext <;> simp [_c] <;> omega
     linarith
    have hswap:(∑ i:Fin m,∑ j:Fin m,A j ⟨i.1,by omega⟩) +
      (∑ j:Fin m,A j (Fin.last m))=∑ i:Fin m,∑ j:Fin (m+1),A i j:=by
     rw [_H];simp_rw [_k,_O];rfl
    linarith
   have hmod:M ⟨m,by omega⟩ ⟨m,by omega⟩ =
     (2*m+1:ℤ) - 4*(∑ i:Fin m,∑ j:Fin (m+1),A i j):=by linarith
   have am:=hM.1 ⟨m,by omega⟩ ⟨m,by omega⟩
   by_cases ho:Odd m
   ·
    rw [y2 ho]
    rcases ho with ⟨k,rfl⟩
    rcases am with h | h | h <;> omega
   ·
    rw [y3 ho];rw [Nat.not_odd_iff_even] at ho
    rcases ho with ⟨k,rfl⟩
    rcases am with h | h | h <;> omega
  refine ⟨r,A,?_,?_⟩
  ·
   have aj:∀ i:Fin m,(∑ j:Fin (m+1),A i j)=0∨(∑ j:Fin (m+1),A i j)=1:=by
    intro i;have hp:=hM.2.2.2.1 ⟨i.1,by omega⟩ ⟨m,by omega⟩
    dsimp only at hp;have ah:=zU (n:=m+1) (N:=2*m+1) (by omega) (by omega)
     (fun j=>M ⟨i.1,by omega⟩ j)
    simpa [A] using ah ▸ hp
   have ag:∀ i:Fin m,(∑ j:Fin (m+1),A i j)=ql (r i):=by
    intro i;dsimp only [r,ql]
    rcases aj i with h | h <;> simp [h]
   have ak:∀ j:Fin (m+1),
     (∑ i:Fin m,A i j)=ql (qb (fun t=>!(r t)) (decide (Odd m)) j):=by
    intro j;refine Fin.lastCases ?_ (fun j'=>?_) j
    ·
     rw [snocFun_last];have af:=hM.2.1 ⟨m,by omega⟩
     rw [q7,ac] at af;have hL:∑ i:Fin m,M ⟨m,by omega⟩ ⟨i.1,by omega⟩=∑ i:Fin m,A i (Fin.last m):=by
      refine _E rfl fun i _=>?_;rw [hqt ⟨m,by omega⟩ ⟨i.1,by omega⟩];dsimp only [A];congr 1;ext;simp [_c];omega
     have hR:∑ i:Fin m,M ⟨m,by omega⟩ ⟨2*m - i.1,by omega⟩=∑ i:Fin m,A i (Fin.last m):=by
      refine _E rfl fun i _=>?_;dsimp only [A];simp only [_g];have h:=hqt ⟨i.1,by omega⟩ ⟨m,by omega⟩
      rw [h];congr 1;ext;simp [_c]
     by_cases ho:Odd m <;> simp only [ho,decide_true,decide_false,↓reduceIte,boolToInt_true,boolToInt_false] at af ⊢ <;> linarith
    ·
     rw [snocFun_castSucc,zf];have af:=hM.2.1 ⟨j'.1,by omega⟩
     rw [q7] at af;have hL:(∑ i:Fin m,M ⟨j'.1,by omega⟩ ⟨i.1,by omega⟩) +
       M ⟨j'.1,by omega⟩ ⟨m,by omega⟩=ql (r j'):=by
      rw [← ag j',_k];rfl
     have hR:∑ i:Fin m,M ⟨j'.1,by omega⟩ ⟨2*m - i.1,by omega⟩ =
       ∑ i:Fin m,A i j'.castSucc:=by
      refine _E rfl fun i _=>?_;dsimp only [A];simp only [_f];have h:=hqt ⟨i.1,by omega⟩ ⟨j'.1,by omega⟩
      rw [h];congr 1;ext;simp [_c]
     linarith
   refine ⟨fun i j=>hM.1 _ _,
    fun i k=>?_,
    fun j k=>?_,
    fun i=>by simpa [ql] using ag i,
    fun j=>by simpa [ql] using ak j⟩
   ·
    have hp:=hM.2.2.2.1 ⟨i.1,by omega⟩ ⟨k.1,by omega⟩
    dsimp only at hp;rw [ze (by omega) (fun j=>M ⟨i.1,by omega⟩ j) k] at hp
    simpa [A,boolToInt_false] using hp
   ·
    have hp:=hM.2.2.2.2 ⟨j.1,by omega⟩ ⟨k.1,by omega⟩
    dsimp only at hp;rw [ze (by omega) (fun i=>M i ⟨j.1,by omega⟩) k] at hp
    simpa [A,boolToInt_false] using hp
  ·
   ext i j;dsimp only [aa,A]
   by_cases hi:i.1 < m
   ·
    by_cases hj:j.1 ≤ m
    · simp [hi,hj]
    ·
     simp only [dif_pos hi,y1 hj];have h:=hqt j.rev i;rw [_o] at h;rw [← h];congr 1;ext;simp [_c]
   ·
    by_cases hj:j.1 < m
    ·
     simp only [y1 hi,dif_pos hj];rw [hqt i j];congr 1;ext;simp [_c]
    ·
     by_cases hi2:i.1=m
     ·
      by_cases hj2:j.1=m
      ·
       simp only [y1 hi,y1 hj,dif_pos hi2,dif_pos hj2]
       calc
        (if Odd m then (-1:ℤ) else 1)=M ⟨m,by omega⟩ ⟨m,by omega⟩:=ac.symm
        _ = M i j:=by congr 1 <;> (ext;dsimp;omega)
      ·
       simp only [y1 hi,y1 hj,dif_pos hi2,y1 hj2];have h:=hqt j.rev i;rw [_o] at h;rw [← h];congr 1;all_goals (try ext;simp [_c];try omega)
     ·
      simp only [y1 hi,y1 hj,y1 hi2];have h:=(hqt i j).trans (hqt j i.rev);rw [h];congr 1;all_goals (try ext;simp [_c];try omega)
lemma z4 (p:Polynomial qa) (d:ℕ) (hdeg:p.natDegree ≤ d)
  (s:Finset qa) (hcard:d+1 ≤ s.card) (hzero:∀ x∈s,p.eval x=0) :
  p=0:=by
 by_contra hp
 have aa:s ⊆ p.roots.toFinset:=by
  intro x hx;rw [Multiset.mem_toFinset,Polynomial.mem_roots hp];exact hzero x hx
 have h1:s.card ≤ p.roots.toFinset.card:=card_le_card aa;have h2:p.roots.toFinset.card ≤ p.roots.card:=Multiset.toFinset_card_le _;have h3:p.roots.card ≤ p.natDegree:=Polynomial.card_roots' p;omega
lemma q0 (F:qa→qa) (k d:ℕ)
  (hpoly:∃ p:Polynomial qa,p.natDegree ≤ d∧∀ t:qa,F t=t^k*p.eval (t^2))
  (s:Finset qa) (hcard:d+1 ≤ s.card)
  (hnz:k=0∨∀ x∈s,x≠0)
  (hinj:Set.InjOn (fun x:qa=>x^2) (s:Set qa))
  (hzero:∀ x∈s,F x=0) :
  ∀ t:qa,F t=0:=by
 obtain ⟨p,hdeg,hp⟩:=hpoly
 have hp0:p=0:=by
  apply z4 p d hdeg (s.image (fun x=>x^2))
  · rw [card_image_of_injOn hinj];exact hcard
  ·
   intro y hy
   rcases _J.mp hy with ⟨x,hx,rfl⟩
   have hFx:=hzero x hx;rw [hp x] at hFx
   rcases hnz with rfl | hne
   · simpa using hFx
   · exact (n5.mp hFx).resolve_left (n3 k (hne x hx))
 intro t;rw [hp t,hp0,Polynomial.eval_zero,x4]
lemma zI (p:Polynomial qa) (N:ℕ)
  (h:∀ n:ℕ,N ≤ n→p.eval (n:qa)=0):p=0:=by
 let s:Finset qa:=(range (p.natDegree+1)).image (fun k=>((N+k:ℕ):qa));apply z4 p p.natDegree le_rfl s
 ·
  rw [y7]
  · rw [card_range]
  · intro a b hab;have:N+a=N+b:=Nat.cast_injective hab;omega
 ·
  intro x hx
  rcases _J.mp hx with ⟨k,_,rfl⟩
  exact h (N+k) (Nat.le_add_right N k)
lemma qN {m:ℕ} (F:(Fin m→qa)→qa)
  (hpoly:∀ (y:Fin m→qa) (i:Fin m),
   ∃ p:Polynomial qa,∀ t:qa,F (Function.update y i t)=p.eval t)
  (hzero:∀ f:Fin m→ℕ,Function.Injective f→F (fun i=>((f i+1:ℕ):qa))=0) :
  ∀ y:Fin m→qa,F y=0:=by
 have ab:∀ k:ℕ,k ≤ m→∀ (y:Fin m→qa) (f:Fin m→ℕ),
   (∀ i j:Fin m,k ≤ i.1→k ≤ j.1→f i=f j→i=j) →
   (∀ i:Fin m,k ≤ i.1→y i=((f i+1:ℕ):qa))→F y=0:=by
  intro k hk
  induction k with
  | zero =>
   intro y f hfinj hy;have aa:y=fun i=>((f i+1:ℕ):qa):=by
    funext i;exact hy i (Nat.zero_le _)
   rw [aa];exact hzero f (fun i j hij=>hfinj i j (Nat.zero_le _) (Nat.zero_le _) hij)
  | succ k ih =>
   intro y f hfinj hy;let idx:Fin m:=⟨k,hk⟩
   obtain ⟨p,hp⟩:=hpoly y idx
   let N:ℕ:=(univ.sup f)+1;have hp0:p=0:=by
    apply zI p (N+1);intro n hn;rw [← hp];let f':Fin m→ℕ:=Function.update f idx (n - 1);apply ih (by omega) (Function.update y idx (n:qa)) f'
    ·
     intro i j hi hj hfij;dsimp only [f'] at hfij
     by_cases hi':i=idx <;> by_cases hj':j=idx
     · rw [hi',hj']
     ·
      exfalso
      rw [hi',_7,_6 hj'] at hfij;have hle:f j ≤ univ.sup f:=le_sup (_F j);omega
     ·
      exfalso
      rw [hj',_7,_6 hi'] at hfij;have hle:f i ≤ univ.sup f:=le_sup (_F i);omega
     ·
      rw [_6 hi',_6 hj'] at hfij;have hi1:k+1 ≤ i.1:=by
       have:i.1≠k:=fun h=>hi' (_b h);omega
      have hj1:k+1 ≤ j.1:=by
       have:j.1≠k:=fun h=>hj' (_b h);omega
      exact hfinj i j hi1 hj1 hfij
    ·
     intro i hi;dsimp only [f']
     by_cases hi':i=idx
     ·
      rw [hi',_7,_7]
      have:n - 1+1=n:=by omega
      rw [this]
     ·
      rw [_6 hi',_6 hi'];have hi1:k+1 ≤ i.1:=by
       have:i.1≠k:=fun h=>hi' (_b h);omega
      exact hy i hi1
   have ac:Function.update y idx (y idx)=y:=Function.update_eq_self idx y;rw [← ac,hp,hp0,Polynomial.eval_zero]
 intro y;exact ab m le_rfl y (fun _=>0) (fun i _ hi=>by omega) (fun i hi=>by omega)
lemma qU (n:ℕ):((n+1:ℕ):qa)≠0 :=
 Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
lemma qk (a b:ℕ) :
  q^2*((a+1:ℕ):qa)^2≠qi^2*((b+1:ℕ):qa)^2:=by
 intro h;have hre:=_Z qa.re h;simp only [sq,mul_re,mul_im,q_re,q_im,qi_re,qi_im,natCast_re,natCast_im] at hre;have ha:(0:ℚ) < ((a+1:ℕ):ℚ):=by positivity
 nlinarith
lemma qA (a b:ℕ) :
  q^2*((a+1:ℕ):qa)^2≠((b+1:ℕ):qa)^2:=by
 intro h;have him:=_Z qa.im h;simp only [sq,mul_re,mul_im,q_re,q_im,natCast_re,natCast_im] at him;have ha:(0:ℚ) < ((a+1:ℕ):ℚ):=by positivity
 nlinarith
lemma qn (a b:ℕ) :
  qi^2*((a+1:ℕ):qa)^2≠((b+1:ℕ):qa)^2:=by
 intro h;have him:=_Z qa.im h;simp only [sq,mul_re,mul_im,qi_re,qi_im,natCast_re,natCast_im] at him;have ha:(0:ℚ) < ((a+1:ℕ):ℚ):=by positivity
 nlinarith
def qM {N:ℕ} (y:Fin N→qa):qa :=
 (Matrix.vandermonde y).det
def alt {N:ℕ} (μ:Fin N→ℕ) (y:Fin N→qa):qa :=
 (Matrix.of fun i j:Fin N=>y i^μ j).det
lemma kz {N:ℕ} (y:Fin N→qa) :
  qM y=∏ i:Fin N,∏ j∈Ioi i,(y j - y i) :=
 Matrix.det_vandermonde y
lemma zq {N:ℕ} (σ:Equiv.Perm (Fin N)) (y:Fin N→qa) :
  qM (y∘σ)=(σ.sign:qa)*qM y:=by
 unfold qM;have h:Matrix.vandermonde (y∘σ)=(Matrix.vandermonde y).submatrix σ id:=by
  ext i j;simp [Matrix.vandermonde]
 rw [h,Matrix.det_permute]
lemma zb {N:ℕ} (μ:Fin N→ℕ) (σ:Equiv.Perm (Fin N)) (y:Fin N→qa) :
  alt μ (y∘σ)=(σ.sign:qa)*alt μ y:=by
 unfold alt;have h:(Matrix.of fun i j:Fin N=>(y∘σ) i^μ j) =
   (Matrix.of fun i j:Fin N=>y i^μ j).submatrix σ id:=by
  ext i j;simp
 rw [h,Matrix.det_permute]
lemma zc {N:ℕ} (y:Fin N→qa) (hy:Function.Injective y) :
  qM y≠0:=by
 unfold qM;exact Matrix.det_vandermonde_ne_zero_iff.mpr hy
lemma kQ {N:ℕ} (y:Fin (N+2)→qa) :
  qM y=(y 1 - y 0) *
   (∏ k:Fin N,(y ⟨k.1+2,by omega⟩ - y 0)*(y ⟨k.1+2,by omega⟩ - y 1)) *
   qM (fun k:Fin N=>y ⟨k.1+2,by omega⟩):=by
 rw [kz,kz];rw [_h,_h];have h0:(∏ j∈Ioi (0:Fin (N+2)),(y j - y 0)) =
   (y 1 - y 0)*∏ k:Fin N,(y ⟨k.1+2,by omega⟩ - y 0):=by
  let e:Fin (N+1) ↪ Fin (N+2):=⟨Fin.succ,m5 _⟩;have aa:Ioi (0:Fin (N+2))=univ.map e:=by
   ext j;simp only [mem_Ioi,mem_map,_F,true_and,e,
    Function.Embedding.coeFn_mk]
   constructor
   · intro hj;exact ⟨j.pred (Fin.ne_of_gt hj),Fin.succ_pred _ _⟩
   · rintro ⟨k,rfl⟩;exact Fin.succ_pos k
  rw [aa,prod_map,_h];rfl
 have h1:(∏ j∈Ioi (1:Fin (N+2)),(y j - y 1)) =
   ∏ k:Fin N,(y ⟨k.1+2,by omega⟩ - y 1):=by
  let e:Fin N ↪ Fin (N+2) :=
   ⟨fun k=>k.succ.succ,(m5 _).comp (m5 _)⟩
  have aa:Ioi (1:Fin (N+2))=univ.map e:=by
   ext j;simp only [mem_Ioi,mem_map,_F,true_and,e,
    Function.Embedding.coeFn_mk,m7,Fin.val_one]
   constructor
   · intro hj;refine ⟨⟨j.1 - 2,by omega⟩,_b (by simp;omega)⟩
   · rintro ⟨k,rfl⟩;simp
  rw [aa,prod_map];rfl
 have ab:(∏ i:Fin N,∏ j∈Ioi i.succ.succ,(y j - y i.succ.succ)) =
   ∏ i:Fin N,∏ j∈Ioi i,(y ⟨j.1+2,by omega⟩ - y ⟨i.1+2,by omega⟩):=by
  refine _L rfl fun i _=>?_;let e:Fin N ↪ Fin (N+2) :=
   ⟨fun k=>k.succ.succ,(m5 _).comp (m5 _)⟩
  have aa:Ioi i.succ.succ=(Ioi i).map e:=by
   ext j;simp only [mem_Ioi,mem_map,e,Function.Embedding.coeFn_mk,
    m7,_d]
   constructor
   · intro hj;exact ⟨⟨j.1 - 2,by omega⟩,by dsimp;omega,_b (by simp;omega)⟩
   · rintro ⟨k,hk,rfl⟩;simp;omega
  rw [aa,prod_map];rfl
 have hs0:(Fin.succ (0:Fin (N+1)):Fin (N+2))=1:=rfl;rw [h0,hs0,h1,ab,_M];ring
lemma zr {N r:ℕ} (μ:Fin (N+2)→ℕ)
  (hμ0:μ 0=0) (hμ1:μ 1=r)
  (hstep:∀ j:Fin N,μ ⟨j.1+2,by omega⟩=μ ⟨j.1,by omega⟩+3)
  (y:Fin (N+2)→qa) (t a:qa)
  (ha3:a^3=1) (hy0:y 0=t) (hy1:y 1=a*t) :
  alt μ y=(a^r - 1)*t^r *
   (∏ k:Fin N,(y ⟨k.1+2,by omega⟩^3 - t^3)) *
   alt (fun j:Fin N=>μ ⟨j.1,by omega⟩) (fun k:Fin N=>y ⟨k.1+2,by omega⟩):=by
 unfold alt;let M:Matrix (Fin (N+2)) (Fin (N+2)) qa:=Matrix.of fun i j=>y i^μ j;let U:Matrix (Fin (N+2)) (Fin (N+2)) qa:=Matrix.of fun i j =>
  if i=j then 1 else if i.1+2=j.1 then -(t^3) else 0
 have af:U.BlockTriangular id:=by
  intro i j hij;have hne:i≠j:=ne_of_gt hij;have ai:i.1+2≠j.1:=by have:j.1 < i.1:=hij;omega
  simp [U,hne,ai]
 have ag:U.det=1:=by
  rw [Matrix.det_of_upperTriangular af];refine prod_eq_one fun i _=>?_;simp [U]
 have ab:M.det=(M*U).det:=by rw [Matrix.det_mul,ag,x8]
 have ac:∀ i:Fin (N+2),(M*U) i 0=1:=by
  intro i;rw [Matrix.mul_apply,sum_eq_single (0:Fin (N+2))]
  · simp [M,U,hμ0]
  ·
   intro k _ hk;have hne:k.1+2≠(0:Fin (N+2)).1:=by simp
   simp [U,hk,hne]
  · intro h;exact absurd (_F _) h
 have ad:∀ i:Fin (N+2),(M*U) i 1=y i^r:=by
  intro i;rw [Matrix.mul_apply,sum_eq_single (1:Fin (N+2))]
  · simp [M,U,hμ1]
  ·
   intro k _ hk;have hne:k.1+2≠(1:Fin (N+2)).1:=by simp [Fin.val_one]
   simp [U,hk,hne]
  · intro h;exact absurd (_F _) h
 have aa:∀ (i:Fin (N+2)) (l:Fin N),
   (M*U) i ⟨l.1+2,by omega⟩ =
    y i^μ ⟨l.1,by omega⟩*(y i^3 - t^3):=by
  intro i l;let j2:Fin (N+2):=⟨l.1+2,by omega⟩
  let j0:Fin (N+2):=⟨l.1,by omega⟩
  have ae:j0≠j2:=fun h=>by have:=_Z Fin.val h;dsimp [j0,j2] at this;omega
  rw [Matrix.mul_apply];have aj:(∑ k:Fin (N+2),M i k*U k j2)=M i j2*1+M i j0*(-(t^3)):=by
   rw [← add_sum_erase _ _ (_F j2),
     ← add_sum_erase _ _ (mem_erase.mpr ⟨ae,_F j0⟩)]
   have ah:(∑ k∈(univ.erase j2).erase j0,M i k*U k j2)=0:=by
    refine _K fun k hk=>?_;have hk0:k≠j0:=(mem_erase.mp hk).1;have hk2:k≠j2:=(mem_erase.mp (mem_erase.mp hk).2).1;have hk2':k.1+2≠j2.1:=fun h=>hk0 (_b (by dsimp [j0,j2] at h ⊢;omega))
    simp [U,hk2,hk2']
   rw [ah,x6];have hu2:U j2 j2=1:=by simp [U]
   have hu0:U j0 j2=-(t^3):=by simp [U,ae,j0,j2]
   rw [hu2,hu0]
  rw [aj];change y i^μ j2*1+y i^μ j0*-(t^3)=_;rw [hstep l,pow_add];ring
 let e:Fin 2 ⊕ Fin N ≃ Fin (N+2) :=
  {toFun:=fun s=>match s with
    | Sum.inl i=>⟨i.1,by omega⟩
    | Sum.inr k=>⟨k.1+2,by omega⟩
   invFun:=fun i=>if h:i.1 < 2 then Sum.inl ⟨i.1,h⟩ else Sum.inr ⟨i.1 - 2,by omega⟩
   left_inv:=fun s=>by cases s with
    | inl i=>simp [i.2]
    | inr k=>simp
   right_inv:=fun i=>by
    by_cases h:i.1 < 2
    · simp [h]
    · ext;simp [h];omega }
 rw [ab,← Matrix.det_reindex_self e.symm (M*U)];let B11:Matrix (Fin 2) (Fin 2) qa :=
  Matrix.of fun i j=>(M*U) (e (Sum.inl i)) (e (Sum.inl j))
 let B21:Matrix (Fin N) (Fin 2) qa :=
  Matrix.of fun i j=>(M*U) (e (Sum.inr i)) (e (Sum.inl j))
 let B22:Matrix (Fin N) (Fin N) qa :=
  Matrix.of fun i j=>(M*U) (e (Sum.inr i)) (e (Sum.inr j))
 have hre:Matrix.reindex e.symm e.symm (M*U)=Matrix.fromBlocks B11 0 B21 B22:=by
  ext a b
  cases a with
  | inl i =>
   cases b with
   | inl j=>simp [B11]
   | inr l =>
    simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm,
     Matrix.fromBlocks_apply₁₂,Matrix.zero_apply]
    change (M*U) ⟨i.1,by omega⟩ ⟨l.1+2,by omega⟩=0
    rw [aa];fin_cases i
    ·
     change y 0^_*(y 0^3 - t^3)=0;rw [hy0,sub_self,x4]
    ·
     change y 1^_*(y 1^3 - t^3)=0;rw [hy1,n9,n9,ha3,x9,sub_self,x4]
  | inr k =>
   cases b with
   | inl j=>simp [B21]
   | inr l=>simp [B22]
 rw [hre,Matrix.det_fromBlocks_zero₁₂];have ak:B11.det=(a^r - 1)*t^r:=by
  rw [Matrix.det_fin_two];have h00:B11 0 0=1:=ac _;have h10:B11 1 0=1:=ac _;have h01:B11 0 1=t^r:=by
   change (M*U) 0 1=t^r;rw [ad,hy0]
  have h11:B11 1 1=(a*t)^r:=by
   change (M*U) 1 1=(a*t)^r;rw [ad,hy1]
  rw [h00,h10,h01,h11,n9];ring
 have al:B22.det =
   (∏ k:Fin N,(y ⟨k.1+2,by omega⟩^3 - t^3)) *
   (Matrix.of fun k l:Fin N=>y ⟨k.1+2,by omega⟩^μ ⟨l.1,by omega⟩).det:=by
  have am:B22=Matrix.diagonal (fun k:Fin N=>y ⟨k.1+2,by omega⟩^3 - t^3) *
    (Matrix.of fun k l:Fin N=>y ⟨k.1+2,by omega⟩^μ ⟨l.1,by omega⟩):=by
   ext k l
   simp only [Matrix.diagonal_mul,Matrix.of_apply,B22];change (M*U) ⟨k.1+2,by omega⟩ ⟨l.1+2,by omega⟩=_
   rw [aa];ring
  rw [am,Matrix.det_mul,Matrix.det_diagonal]
 rw [ak,al];change (a^r - 1)*t^r*((∏ k:Fin N,(y ⟨k.1+2,by omega⟩^3 - t^3))*_)=_
 ring
lemma wy {N:ℕ} (μ:Fin (N+3)→ℕ)
  (hmod:∀ j:Fin (N+3),μ j % 3=0∨μ j % 3=1)
  (y:Fin (N+3)→qa) (t:qa)
  (hy0:y 0=t) (hy1:y 1=ω*t) (hy2:y 2=ω^2*t) :
  alt μ y=0:=by
 unfold alt;let M:Matrix (Fin (N+3)) (Fin (N+3)) qa:=Matrix.of fun i j=>y i^μ j;let v:Fin (N+3)→qa:=fun i =>
  if i=0 then 1 else if i=1 then ω else if i=2 then ω^2 else 0
 have ab:Matrix.vecMul v M=0:=by
  ext j
  simp only [Matrix.vecMul,dotProduct,Pi.zero_apply];have h01:(0:Fin (N+3))≠1:=fun h=>by
   have:=_Z Fin.val h;simp [Nat.mod_eq_of_lt (show 1 < N+3 by omega)] at this
  have h02:(0:Fin (N+3))≠2:=fun h=>by
   have:=_Z Fin.val h;simp [Nat.mod_eq_of_lt (show 2 < N+3 by omega)] at this
  have h12:(1:Fin (N+3))≠2:=fun h=>by
   have:=_Z Fin.val h
   simp [Nat.mod_eq_of_lt (show 1 < N+3 by omega),Nat.mod_eq_of_lt (show 2 < N+3 by omega)] at this
  rw [← add_sum_erase _ _ (_F (0:Fin (N+3))),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨h01.symm,_F 1⟩),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨h12.symm,
     mem_erase.mpr ⟨h02.symm,_F 2⟩⟩)]
  have ad:(∑ i∈((univ.erase (0:Fin (N+3))).erase 1).erase 2,v i*M i j)=0:=by
   refine _K fun i hi=>?_;have hi2:i≠2:=(mem_erase.mp hi).1;have hi1:i≠1:=(mem_erase.mp (mem_erase.mp hi).2).1;have hi0:i≠0:=(mem_erase.mp (mem_erase.mp (mem_erase.mp hi).2).2).1;simp [v,hi0,hi1,hi2]
  rw [ad,x6];have hv0:v 0=1:=by simp [v]
  have hv1:v 1=ω:=by simp [v,h01.symm]
  have hv2:v 2=ω^2:=by simp [v,h02.symm,h12.symm]
  rw [hv0,hv1,hv2];change 1*y 0^μ j+(ω*y 1^μ j+ω^2*y 2^μ j)=0;rw [hy0,hy1,hy2,n9,n9];have aa:∀ k:ℕ,ω^(3*k)=1:=fun k=>by rw [pow_mul,ω_cube,one_pow]
  have ae:=hmod j;have af:μ j=3*(μ j / 3)+μ j % 3:=(Nat.div_add_mod (μ j) 3).symm
  rcases ae with h0 | h1
  ·
   rw [af,h0,x6,aa,← pow_mul,mul_comm 2,mul_assoc,aa];have ac:(1:qa)+ω+ω^2=0:=by rw [ω_sq];ring
   linear_combination t^(3*(μ j / 3))*ac
  ·
   rw [af,h1,pow_add,pow_one,pow_add,pow_one,aa,x9,← pow_mul,
     mul_comm 2,add_mul,x9,pow_add,mul_assoc 3,aa,x9]
   have ac:(1:qa)+ω^2+ω^4=0:=by
    rw [show (4:ℕ)=3+1 by rfl,pow_add,ω_cube,x9,pow_one,ω_sq];ring
   linear_combination (t^(3*(μ j / 3))*t)*ac
 have h1:=_Z (fun w=>Matrix.vecMul w M.adjugate) ab;rw [Matrix.zero_vecMul,Matrix.vecMul_vecMul,Matrix.mul_adjugate,Matrix.vecMul_smul,
   Matrix.vecMul_one] at h1
 have h0:=congrFun h1 0;simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply,v,↓reduceIte,x8] at h0;exact h0
def muA (n:ℕ):Fin (2*n)→ℕ:=fun j=>3*(j.1 / 2)+j.1 % 2
def muB (n:ℕ):Fin (2*n)→ℕ:=fun j=>3*(j.1 / 2)+2*(j.1 % 2)
def muC (n:ℕ):Fin (2*n+1)→ℕ:=fun j=>3*(j.1 / 2)+j.1 % 2
def muD (n:ℕ):Fin (2*n+1)→ℕ:=fun j=>3*(j.1 / 2)+2*(j.1 % 2)
lemma vN (n:ℕ) (j:Fin (2*n)) :
  muA (n+1) ⟨j.1+2,by omega⟩=muA (n+1) ⟨j.1,by omega⟩+3:=by
 simp only [muA];omega
lemma vu (n:ℕ) (j:Fin (2*n)) :
  muB (n+1) ⟨j.1+2,by omega⟩=muB (n+1) ⟨j.1,by omega⟩+3:=by
 simp only [muB];omega
lemma vv (n:ℕ) (j:Fin (2*n+1)) :
  muC (n+1) ⟨j.1+2,by omega⟩=muC (n+1) ⟨j.1,by omega⟩+3:=by
 simp only [muC];omega
lemma vw (n:ℕ) (j:Fin (2*n+1)) :
  muD (n+1) ⟨j.1+2,by omega⟩=muD (n+1) ⟨j.1,by omega⟩+3:=by
 simp only [muD];omega
def zF (C:ℕ) (u1 u2:qa) (v:Fin C→qa)
  (L1 L2:Bool) (T:Fin C→Bool) (R1 R2:Bool) (Bo:Fin C→Bool):qa :=
 ∑ h1:Fin (C+1)→Bool,∑ h2:Fin (C+1)→Bool,∑ vm:Fin C→Bool,
  if h1 0=L1∧h2 0=L2∧h1 (Fin.last C)=R1∧h2 (Fin.last C)=R2 then
   ∏ j:Fin C,wtV u1 (v j) (h1 j.castSucc) (T j) (h1 j.succ) (vm j) *
          wtV u2 (v j) (h2 j.castSucc) (vm j) (h2 j.succ) (Bo j)
  else 0
def wg (n:ℕ) (α:Type*):(Fin (n+1)→α) ≃ (Fin n→α)×α where
 toFun f:=(f∘Fin.castSucc,f (Fin.last n))
 invFun p:=qb p.1 p.2
 left_inv f:=by
  funext i;dsimp only [qb,_2]
  by_cases h:i.1 < n
  · rw [dif_pos h];congr 1
  · rw [y1 h];congr 1;ext;simp;omega
 right_inv p:=by
  apply Prod.ext
  · funext i;exact snocFun_castSucc p.1 p.2 i
  · exact snocFun_last p.1 p.2
lemma vA (u1 u2:qa) (v:Fin 0→qa)
  (L1 L2:Bool) (T:Fin 0→Bool) (R1 R2:Bool) (Bo:Fin 0→Bool) :
  zF 0 u1 u2 v L1 L2 T R1 R2 Bo=if L1=R1∧L2=R2 then 1 else 0:=by
 unfold zF;have h1:∀ f:Fin 1→Bool,f (Fin.last 0)=f 0:=fun _=>rfl;simp only [h1,univ_eq_empty,prod_empty];let heq:(Fin 1→Bool) ≃ Bool :=
  {toFun:=fun f=>f 0
   invFun:=fun b _=>b
   left_inv:=fun f=>by funext i;fin_cases i;rfl
   right_inv:=fun _=>rfl }
 let hu:(Fin 0→Bool) ≃ Unit :=
  {toFun:=fun _=>(),invFun:=fun _ i=>i.elim0,
   left_inv:=fun f=>by funext i;exact i.elim0,right_inv:=fun _=>rfl }
 rw [← heq.symm.sum_comp];simp_rw [← heq.symm.sum_comp,← hu.symm.sum_comp];simp only [heq,Equiv.coe_fn_symm_mk,Fintype.sum_unique]
 cases L1 <;> cases L2 <;> cases R1 <;> cases R2 <;>
  simp only [_0,_a,Bool.true_eq_false,
   and_self,and_false,false_and,and_true,true_and,↓reduceIte,x6,x7]
lemma vB (C:ℕ) (u1 u2:qa) (v:Fin (C+1)→qa)
  (L1 L2:Bool) (T:Fin (C+1)→Bool) (R1 R2:Bool) (Bo:Fin (C+1)→Bool) :
  zF (C+1) u1 u2 v L1 L2 T R1 R2 Bo =
  ∑ m1:Bool,∑ m2:Bool,∑ tm:Bool,
   zF C u1 u2 (v∘Fin.castSucc) L1 L2 (T∘Fin.castSucc) m1 m2 (Bo∘Fin.castSucc) *
   wtV u1 (v (Fin.last C)) m1 (T (Fin.last C)) R1 tm *
   wtV u2 (v (Fin.last C)) m2 tm R2 (Bo (Fin.last C)):=by
 unfold zF;let e1:=wg (C+1) Bool;let e2:=wg C Bool
 conv_lhs =>
  rw [← e1.symm.sum_comp,_1]
  arg 2;ext h1';arg 2;ext r1
  rw [← e1.symm.sum_comp,_1]
  arg 2;ext h2';arg 2;ext r2
  rw [← e2.symm.sum_comp,_1]
 have aa:∀ (h1' h2':Fin (C+1)→Bool) (r1 r2:Bool) (vm':Fin C→Bool) (tm:Bool),
   (if qb h1' r1 0=L1∧qb h2' r2 0=L2 ∧
     qb h1' r1 (Fin.last (C+1))=R1∧qb h2' r2 (Fin.last (C+1))=R2 then
    ∏ j:Fin (C+1),
     wtV u1 (v j) (qb h1' r1 j.castSucc) (T j) (qb h1' r1 j.succ) (qb vm' tm j) *
     wtV u2 (v j) (qb h2' r2 j.castSucc) (qb vm' tm j) (qb h2' r2 j.succ) (Bo j)
   else 0) =
   (if r1=R1∧r2=R2 then
    (if h1' 0=L1∧h2' 0=L2 then
     (∏ j:Fin C,
      wtV u1 (v j.castSucc) (h1' j.castSucc) (T j.castSucc) (h1' j.succ) (vm' j) *
      wtV u2 (v j.castSucc) (h2' j.castSucc) (vm' j) (h2' j.succ) (Bo j.castSucc)) *
     wtV u1 (v (Fin.last C)) (h1' (Fin.last C)) (T (Fin.last C)) R1 tm *
     wtV u2 (v (Fin.last C)) (h2' (Fin.last C)) tm R2 (Bo (Fin.last C))
    else 0)
   else 0):=by
  intro h1' h2' r1 r2 vm' tm;rw [snocFun_zero,snocFun_zero,snocFun_last,snocFun_last]
  by_cases hr:r1=R1∧r2=R2
  ·
   rcases hr with ⟨rfl,rfl⟩
   simp only [and_self,↓reduceIte,and_true]
   by_cases h0:h1' 0=L1∧h2' 0=L2
   ·
    rw [y2 h0,y2 h0,_j];have ab:(Fin.last C).succ=Fin.last (C+1):=by ext;simp
    simp only [snocFun_castSucc,snocFun_last,ab];have ac:(∏ j:Fin C,
      wtV u1 (v j.castSucc) (h1' j.castSucc) (T j.castSucc)
       (qb h1' r1 j.castSucc.succ) (vm' j) *
      wtV u2 (v j.castSucc) (h2' j.castSucc) (vm' j)
       (qb h2' r2 j.castSucc.succ) (Bo j.castSucc)) =
      ∏ j:Fin C,
       wtV u1 (v j.castSucc) (h1' j.castSucc) (T j.castSucc) (h1' j.succ) (vm' j) *
       wtV u2 (v j.castSucc) (h2' j.castSucc) (vm' j) (h2' j.succ) (Bo j.castSucc):=by
     refine _L rfl fun j _=>?_;have h1c:j.castSucc.succ=j.succ.castSucc:=by ext;simp
     rw [h1c,snocFun_castSucc,snocFun_castSucc]
    rw [ac];ring
   · rw [y3 h0,y3 h0]
  ·
   rw [y3 hr]
   have:¬ (h1' 0=L1∧h2' 0=L2∧r1=R1∧r2=R2):=fun h=>hr ⟨h.2.2.1,h.2.2.2⟩
   rw [y3 this]
 have hL:(∑ h1':Fin (C+1)→Bool,∑ r1:Bool,∑ h2':Fin (C+1)→Bool,∑ r2:Bool,
   ∑ vm':Fin C→Bool,∑ tm:Bool,
   if qb h1' r1 0=L1∧qb h2' r2 0=L2 ∧
     qb h1' r1 (Fin.last (C+1))=R1∧qb h2' r2 (Fin.last (C+1))=R2 then
    ∏ j:Fin (C+1),
     wtV u1 (v j) (qb h1' r1 j.castSucc) (T j) (qb h1' r1 j.succ) (qb vm' tm j) *
     wtV u2 (v j) (qb h2' r2 j.castSucc) (qb vm' tm j) (qb h2' r2 j.succ) (Bo j)
   else 0) =
   ∑ h1':Fin (C+1)→Bool,∑ h2':Fin (C+1)→Bool,∑ vm':Fin C→Bool,∑ tm:Bool,
    if h1' 0=L1∧h2' 0=L2 then
     (∏ j:Fin C,
      wtV u1 (v j.castSucc) (h1' j.castSucc) (T j.castSucc) (h1' j.succ) (vm' j) *
      wtV u2 (v j.castSucc) (h2' j.castSucc) (vm' j) (h2' j.succ) (Bo j.castSucc)) *
     wtV u1 (v (Fin.last C)) (h1' (Fin.last C)) (T (Fin.last C)) R1 tm *
     wtV u2 (v (Fin.last C)) (h2' (Fin.last C)) tm R2 (Bo (Fin.last C))
    else 0:=by
  refine _E rfl fun h1' _=>?_;rw [sum_eq_single R1]
  ·
   refine _E rfl fun h2' _=>?_;rw [sum_eq_single R2]
   ·
    refine _E rfl fun vm' _=>_E rfl fun tm _=>?_;rw [aa];simp
   ·
    intro r2 _ hr2;refine _K fun vm' _=>_K fun tm _=>?_;rw [aa,y3 (fun h=>hr2 h.2)]
   · intro h;exact absurd (_F _) h
  ·
   intro r1 _ hr1;refine _K fun h2' _=>_K fun r2 _ =>
    _K fun vm' _=>_K fun tm _=>?_
   rw [aa,y3 (fun h=>hr1 h.1)]
  · intro h;exact absurd (_F _) h
 dsimp only [e1,e2,wg,Equiv.coe_fn_symm_mk]
 trans (∑ h1':Fin (C+1)→Bool,∑ h2':Fin (C+1)→Bool,∑ vm':Fin C→Bool,∑ tm:Bool,
    if h1' 0=L1∧h2' 0=L2 then
     (∏ j:Fin C,
      wtV u1 (v j.castSucc) (h1' j.castSucc) (T j.castSucc) (h1' j.succ) (vm' j) *
      wtV u2 (v j.castSucc) (h2' j.castSucc) (vm' j) (h2' j.succ) (Bo j.castSucc)) *
     wtV u1 (v (Fin.last C)) (h1' (Fin.last C)) (T (Fin.last C)) R1 tm *
     wtV u2 (v (Fin.last C)) (h2' (Fin.last C)) tm R2 (Bo (Fin.last C))
    else 0)
 · exact hL
 have hR:∀ (h1' h2':Fin (C+1)→Bool) (vm':Fin C→Bool) (tm:Bool),
   (if h1' 0=L1∧h2' 0=L2 then
    (∏ j:Fin C,
     wtV u1 (v j.castSucc) (h1' j.castSucc) (T j.castSucc) (h1' j.succ) (vm' j) *
     wtV u2 (v j.castSucc) (h2' j.castSucc) (vm' j) (h2' j.succ) (Bo j.castSucc)) *
    wtV u1 (v (Fin.last C)) (h1' (Fin.last C)) (T (Fin.last C)) R1 tm *
    wtV u2 (v (Fin.last C)) (h2' (Fin.last C)) tm R2 (Bo (Fin.last C))
   else 0) =
   ∑ m1:Bool,∑ m2:Bool,
    (if h1' 0=L1∧h2' 0=L2∧h1' (Fin.last C)=m1∧h2' (Fin.last C)=m2 then
     ∏ j:Fin C,
      wtV u1 (v j.castSucc) (h1' j.castSucc) (T j.castSucc) (h1' j.succ) (vm' j) *
      wtV u2 (v j.castSucc) (h2' j.castSucc) (vm' j) (h2' j.succ) (Bo j.castSucc)
    else 0) *
    wtV u1 (v (Fin.last C)) m1 (T (Fin.last C)) R1 tm *
    wtV u2 (v (Fin.last C)) m2 tm R2 (Bo (Fin.last C)):=by
  intro h1' h2' vm' tm;rw [sum_eq_single (h1' (Fin.last C)),sum_eq_single (h2' (Fin.last C))]
  · by_cases h0:h1' 0=L1∧h2' 0=L2 <;> simp [h0]
  · intro m2 _ hm2;simp [hm2.symm]
  · intro h;exact absurd (_F _) h
  ·
   intro m1 _ hm1;refine _K fun m2 _=>?_;simp [hm1.symm]
  · intro h;exact absurd (_F _) h
 simp_rw [hR,_N,_2]
 conv_lhs =>
  arg 2;ext h1';arg 2;ext h2';arg 2;ext vm'
  rw [_H]
  arg 2;ext m1;rw [_H]
 conv_lhs =>
  arg 2;ext h1';arg 2;ext h2'
  rw [_H]
  arg 2;ext m1;rw [_H]
  arg 2;ext m2;rw [_H]
 conv_lhs =>
  arg 2;ext h1'
  rw [_H]
  arg 2;ext m1;rw [_H]
  arg 2;ext m2;rw [_H]
  arg 2;ext tm;rw [_H]
 rw [_H]
 conv_lhs =>
  arg 2;ext m1;rw [_H]
  arg 2;ext m2;rw [_H]
  arg 2;ext tm;rw [_H]
 refine _E rfl fun m1 _=>_E rfl fun m2 _ =>
  _E rfl fun tm _=>?_
 rw [_H]
 conv_lhs=>arg 2;ext h2';rw [_H]
lemma vF (C:ℕ) (u1 u2:qa) (v:Fin C→qa)
  (L1 L2:Bool) (T:Fin C→Bool) (R1 R2:Bool) (Bo:Fin C→Bool) :
  (∑ m1:Bool,∑ m2:Bool,
   q9 u1 u2 L1 L2 m1 m2*zF C u1 u2 v m1 m2 T R1 R2 Bo) =
  (∑ m1:Bool,∑ m2:Bool,
   zF C u2 u1 v L1 L2 T m1 m2 Bo*q9 u1 u2 m1 m2 R1 R2):=by
 induction C generalizing R1 R2 with
 | zero =>
  simp only [vA]
  cases L1 <;> cases L2 <;> cases R1 <;> cases R2 <;> simp [_0]
 | succ C ih =>
  simp_rw [vB]
  calc
   (∑ m1:Bool,∑ m2:Bool,q9 u1 u2 L1 L2 m1 m2 *
     ∑ n1:Bool,∑ n2:Bool,∑ tm:Bool,
      zF C u1 u2 (v∘Fin.castSucc) m1 m2 (T∘Fin.castSucc) n1 n2 (Bo∘Fin.castSucc) *
      wtV u1 (v (Fin.last C)) n1 (T (Fin.last C)) R1 tm *
      wtV u2 (v (Fin.last C)) n2 tm R2 (Bo (Fin.last C)))
    = ∑ n1:Bool,∑ n2:Bool,∑ tm:Bool,
      (∑ m1:Bool,∑ m2:Bool,q9 u1 u2 L1 L2 m1 m2 *
       zF C u1 u2 (v∘Fin.castSucc) m1 m2 (T∘Fin.castSucc) n1 n2 (Bo∘Fin.castSucc)) *
      wtV u1 (v (Fin.last C)) n1 (T (Fin.last C)) R1 tm *
      wtV u2 (v (Fin.last C)) n2 tm R2 (Bo (Fin.last C)):=by
       simp_rw [_G,_N,mul_assoc]
       simp only [_0];ring
   _ = ∑ n1:Bool,∑ n2:Bool,∑ tm:Bool,
      (∑ k1:Bool,∑ k2:Bool,
       zF C u2 u1 (v∘Fin.castSucc) L1 L2 (T∘Fin.castSucc) k1 k2 (Bo∘Fin.castSucc) *
       q9 u1 u2 k1 k2 n1 n2) *
      wtV u1 (v (Fin.last C)) n1 (T (Fin.last C)) R1 tm *
      wtV u2 (v (Fin.last C)) n2 tm R2 (Bo (Fin.last C)):=by
       refine _E rfl fun n1 _=>_E rfl fun n2 _ =>
        _E rfl fun tm _=>?_
       rw [ih (v∘Fin.castSucc) (T∘Fin.castSucc) n1 n2 (Bo∘Fin.castSucc)]
   _ = ∑ k1:Bool,∑ k2:Bool,
      zF C u2 u1 (v∘Fin.castSucc) L1 L2 (T∘Fin.castSucc) k1 k2 (Bo∘Fin.castSucc) *
      (∑ n1:Bool,∑ n2:Bool,∑ tm:Bool,
       q9 u1 u2 k1 k2 n1 n2 *
       wtV u1 (v (Fin.last C)) n1 (T (Fin.last C)) R1 tm *
       wtV u2 (v (Fin.last C)) n2 tm R2 (Bo (Fin.last C))):=by
       simp_rw [_G,_N,mul_assoc]
       simp only [_0];ring
   _ = ∑ k1:Bool,∑ k2:Bool,
      zF C u2 u1 (v∘Fin.castSucc) L1 L2 (T∘Fin.castSucc) k1 k2 (Bo∘Fin.castSucc) *
      (∑ m1:Bool,∑ m2:Bool,∑ tm:Bool,
       wtV u2 (v (Fin.last C)) k1 (T (Fin.last C)) m1 tm *
       wtV u1 (v (Fin.last C)) k2 tm m2 (Bo (Fin.last C)) *
       q9 u1 u2 m1 m2 R1 R2):=by
       refine _E rfl fun k1 _=>_E rfl fun k2 _=>?_
       rw [vI]
   _ = ∑ m1:Bool,∑ m2:Bool,
      (∑ k1:Bool,∑ k2:Bool,∑ tm:Bool,
       zF C u2 u1 (v∘Fin.castSucc) L1 L2 (T∘Fin.castSucc) k1 k2 (Bo∘Fin.castSucc) *
       wtV u2 (v (Fin.last C)) k1 (T (Fin.last C)) m1 tm *
       wtV u1 (v (Fin.last C)) k2 tm m2 (Bo (Fin.last C))) *
      q9 u1 u2 m1 m2 R1 R2:=by
       simp_rw [_G,_N,mul_assoc]
       simp only [_0];ring
lemma vq (u v:qa) (a b c d:Bool) :
  q9 u v a b c d=q9 u v c d a b:=by
 cases a <;> cases b <;> cases c <;> cases d <;> rfl
lemma vx (u v:qa) (a b c d:Bool) :
  q9 u v (!a) (!b) (!c) (!d)=q9 u v a b c d:=by
 cases a <;> cases b <;> cases c <;> cases d <;> rfl
lemma wP (u v:qa) (a b c d:Bool) :
  q9 u v (!b) (!a) (!d) (!c)=q9 u v a b c d:=by
 cases a <;> cases b <;> cases c <;> cases d <;> rfl
lemma wH {n:ℕ} (j:Fin n) :
  j.castSucc.rev=j.rev.succ:=by
 ext;simp [_c];omega
lemma ve {n:ℕ} (j:Fin n) :
  j.succ.rev=j.rev.castSucc:=by
 ext;simp [_c]
lemma zo (R C:ℕ) (u:Fin R→qa) (v:Fin C→qa)
  (L:Fin R→Bool) (T:Fin C→Bool) (R_bd:Fin R→Bool) (B_bd:Fin C→Bool) :
  qd R C u v L T R_bd B_bd =
  qd C R (v∘Fin.rev) u (fun j=>!(T j.rev)) R_bd (fun j=>!(B_bd j.rev)) L:=by
 unfold qd;let eH:(Fin R→Fin (C+1)→Bool) ≃ (Fin (C+1)→Fin R→Bool) :=
  {toFun:=fun H j i=>H i j.rev
   invFun:=fun V' i j=>V' j.rev i
   left_inv:=fun H=>by funext i j;simp
   right_inv:=fun V'=>by funext j i;simp }
 let eV:(Fin (R+1)→Fin C→Bool) ≃ (Fin C→Fin (R+1)→Bool) :=
  {toFun:=fun V j i=>!(V i j.rev)
   invFun:=fun H' i j=>!(H' j.rev i)
   left_inv:=fun V=>by funext i j;simp
   right_inv:=fun H'=>by funext j i;simp }
 rw [_H];rw [← eV.symm.sum_comp];refine _E rfl fun H' _=>?_;rw [← eH.symm.sum_comp];refine _E rfl fun V' _=>?_;have hm:qQ L R_bd T B_bd (eH.symm V') (eV.symm H') ↔
   qQ (fun j=>!(T j.rev)) (fun j=>!(B_bd j.rev)) R_bd L H' V':=by
  unfold qQ;simp only [eH,eV,Equiv.coe_fn_symm_mk]
  constructor
  ·
   rintro ⟨hL,hR,hT,hB⟩
   refine ⟨?_,?_,?_,?_⟩
   · intro j;have:=hT j.rev;simp [← this]
   · intro j;have:=hB j.rev;simp [← this]
   · intro i;have:=hR i;rw [show (Fin.last C).rev=0 by ext;simp] at this;exact this
   · intro i;have:=hL i;rw [show (0:Fin (C+1)).rev=Fin.last C by ext;simp] at this;exact this
  ·
   rintro ⟨hT',hB',hR',hL'⟩
   refine ⟨?_,?_,?_,?_⟩
   · intro i;rw [show (0:Fin (C+1)).rev=Fin.last C by ext;simp];exact hL' i
   · intro i;rw [show (Fin.last C).rev=0 by ext;simp];exact hR' i
   · intro j;have:=hT' j.rev;simp [this]
   · intro j;have:=hB' j.rev;simp [this]
 by_cases h:qQ (fun j=>!(T j.rev)) (fun j=>!(B_bd j.rev)) R_bd L H' V'
 ·
  rw [y2 (hm.mpr h),y2 h];unfold q6;rw [prod_comm];rw [← Equiv.prod_comp Fin.revPerm];refine _L rfl fun j _=>_L rfl fun i _=>?_;simp only [eH,eV,Equiv.coe_fn_symm_mk,_2,Fin.revPerm_apply,
   _o,wH,ve]
  rw [vH (u i) (v j.rev)];simp only [_X]
 · rw [y3 (fun h'=>h (hm.mp h')),y3 h]
def qJ {n:ℕ} {α:Type*} (k:Fin n) (hk:k.1+1 < n) :
  (Fin n→α) ≃ α×α×({i:Fin n // i≠k∧i≠⟨k.1+1,hk⟩}→α) where
 toFun f:=(f k,f ⟨k.1+1,hk⟩,fun i=>f i.1)
 invFun p i :=
  if h1:i=k then p.1
  else if h2:i=⟨k.1+1,hk⟩ then p.2.1
  else p.2.2 ⟨i,h1,h2⟩
 left_inv f:=by
  funext i
  by_cases h1:i=k
  · subst h1;simp
  ·
   by_cases h2:i=⟨k.1+1,hk⟩
   · subst h2;simp [h1]
   · simp [h1,h2]
 right_inv p:=by
  have hne:(⟨k.1+1,hk⟩:Fin n)≠k:=fun h=>by
   have:=_Z Fin.val h;dsimp at this;omega
  refine Prod.ext (by simp) (Prod.ext (by simp [hne]) ?_)
  funext ⟨i,h1,h2⟩;simp [h1,h2]
def qY {n:ℕ} {α:Type*} (k:Fin n) :
  (Fin n→α) ≃ α×({i:Fin n // i≠k}→α) where
 toFun f:=(f k,fun i=>f i.1)
 invFun p i:=if h:i=k then p.1 else p.2 ⟨i,h⟩
 left_inv f:=by
  funext i;by_cases h:i=k
  · subst h;simp
  · simp [h]
 right_inv p:=by
  refine Prod.ext (by simp) ?_
  funext ⟨i,h⟩;simp [h]
lemma zN {α β γ:Type*} [Fintype α] [Fintype β] [Fintype γ]
  (f:α→β→γ→qa) :
  (∑ a:α,∑ b:β,∑ c:γ,f a b c)=(∑ c:γ,∑ a:α,∑ b:β,f a b c):=by
 rw [_H]
 conv_lhs=>arg 2;ext b;rw [_H]
 rw [_H];refine _E rfl fun c _=>_H
lemma wz (R C:ℕ) (u:Fin R→qa) (v:Fin C→qa)
  (L:Fin R→Bool) (T:Fin C→Bool) (R_bd:Fin R→Bool) (B_bd:Fin C→Bool)
  (k:Fin R) (hk:k.1+1 < R) :
  let k1:Fin R:=⟨k.1+1,hk⟩
  have hne0:k1.castSucc≠(0:Fin (R+1)):=fun h=>by
   have:=_Z Fin.val h;simp [k1] at this
  have hneL:k1.castSucc≠Fin.last R:=fun h=>by
   have:=_Z Fin.val h;simp [k1] at this;omega
  qd R C u v L T R_bd B_bd =
   ∑ H_rest:{i:Fin R // i≠k∧i≠k1}→Fin (C+1)→Bool,
   ∑ V_rest:{i:Fin (R+1) // i≠k1.castSucc}→Fin C→Bool,
    (if (∀ i:{i:Fin R // i≠k∧i≠k1},H_rest i 0=L i.1∧H_rest i (Fin.last C)=R_bd i.1) ∧
      (∀ j:Fin C,V_rest ⟨0,hne0.symm⟩ j=T j∧V_rest ⟨Fin.last R,hneL.symm⟩ j=B_bd j) then
     (∏ i∈(univ.erase k).erase k1,
      ∏ j:Fin C,
       wtV (u i) (v j)
        ((qJ k hk).symm (fun _=>false,fun _=>false,H_rest) i j.castSucc)
        ((qY k1.castSucc).symm (fun _=>false,V_rest) i.castSucc j)
        ((qJ k hk).symm (fun _=>false,fun _=>false,H_rest) i j.succ)
        ((qY k1.castSucc).symm (fun _=>false,V_rest) i.succ j)) *
     zF C (u k) (u k1) v (L k) (L k1)
      ((qY k1.castSucc).symm (fun _=>false,V_rest) k.castSucc)
      (R_bd k) (R_bd k1)
      ((qY k1.castSucc).symm (fun _=>false,V_rest) k1.succ)
    else 0):=by
 intro k1 hne0 hneL;have hne:k≠k1:=fun h=>by have:=_Z Fin.val h;dsimp [k1] at this;omega
 have hks:k.succ=k1.castSucc:=by ext;simp [k1]
 unfold qd;let eH:=qJ (α:=Fin (C+1)→Bool) k hk;let eV:=qY (α:=Fin C→Bool) k1.castSucc;rw [← eH.symm.sum_comp,_1]
 conv_lhs =>
  arg 2;ext h1
  rw [_1]
  arg 2;ext h2;arg 2;ext H_rest
  rw [← eV.symm.sum_comp,_1]
 rw [zN];refine _E rfl fun H_rest _=>?_
 conv_lhs=>arg 2;ext h1;arg 2;ext h2;rw [_H]
 rw [zN];refine _E rfl fun V_rest _=>?_
 by_cases hcond :
   (∀ i:{i:Fin R // i≠k∧i≠⟨k.1+1,hk⟩},H_rest i 0=L i.1∧H_rest i (Fin.last C)=R_bd i.1) ∧
   (∀ j:Fin C,V_rest ⟨0,hne0.symm⟩ j=T j∧V_rest ⟨Fin.last R,hneL.symm⟩ j=B_bd j)
 ·
  rw [y2 hcond];unfold zF;rw [_G];refine _E rfl fun h1 _=>?_;rw [_G];refine _E rfl fun h2 _=>?_;rw [_G];refine _E rfl fun vm _=>?_;have hgm:qQ L R_bd T B_bd (eH.symm (h1,h2,H_rest)) (eV.symm (vm,V_rest)) ↔
    h1 0=L k∧h2 0=L k1∧h1 (Fin.last C)=R_bd k∧h2 (Fin.last C)=R_bd k1:=by
   unfold qQ
   constructor
   ·
    rintro ⟨hL,hR,_,_⟩
    refine ⟨?_,?_,?_,?_⟩
    · simpa [eH,qJ] using hL k
    · simpa [eH,qJ,hne.symm,k1] using hL k1
    · simpa [eH,qJ] using hR k
    · simpa [eH,qJ,hne.symm,k1] using hR k1
   ·
    rintro ⟨h10,h20,h1L,h2L⟩
    refine ⟨?_,?_,?_,?_⟩
    ·
     intro i;dsimp only [eH,qJ,Equiv.coe_fn_symm_mk]
     by_cases hi1:i=k
     · subst hi1;simpa using h10
     ·
      by_cases hi2:i=k1
      · subst hi2;simpa [hi1,k1] using h20
      · simpa [hi1,hi2,k1] using (hcond.1 ⟨i,hi1,hi2⟩).1
    ·
     intro i;dsimp only [eH,qJ,Equiv.coe_fn_symm_mk]
     by_cases hi1:i=k
     · subst hi1;simpa using h1L
     ·
      by_cases hi2:i=k1
      · subst hi2;simpa [hi1,k1] using h2L
      · simpa [hi1,hi2,k1] using (hcond.1 ⟨i,hi1,hi2⟩).2
    · intro j;simpa [eV,qY,hne0.symm] using (hcond.2 j).1
    · intro j;simpa [eV,qY,hneL.symm] using (hcond.2 j).2
  by_cases h2c:h1 0=L k∧h2 0=L k1∧h1 (Fin.last C)=R_bd k∧h2 (Fin.last C)=R_bd k1
  ·
   rw [y2 (hgm.mpr h2c),y2 h2c];unfold q6;rw [← mul_prod_erase _ _ (_F k),
     ← mul_prod_erase _ _ (mem_erase.mpr ⟨hne.symm,_F k1⟩)]
   have aa:(∏ i∈(univ.erase k).erase k1,
     ∏ j:Fin C,wtV (u i) (v j)
      (eH.symm (h1,h2,H_rest) i j.castSucc) (eV.symm (vm,V_rest) i.castSucc j)
      (eH.symm (h1,h2,H_rest) i j.succ) (eV.symm (vm,V_rest) i.succ j)) =
     (∏ i∈(univ.erase k).erase k1,
      ∏ j:Fin C,wtV (u i) (v j)
       ((qJ k hk).symm (fun _=>false,fun _=>false,H_rest) i j.castSucc)
       ((qY k1.castSucc).symm (fun _=>false,V_rest) i.castSucc j)
       ((qJ k hk).symm (fun _=>false,fun _=>false,H_rest) i j.succ)
       ((qY k1.castSucc).symm (fun _=>false,V_rest) i.succ j)):=by
    refine _L rfl fun i hi=>_L rfl fun j _=>?_;have hi1:i≠k1:=(mem_erase.mp hi).1;have hi0:i≠k:=(mem_erase.mp (mem_erase.mp hi).2).1;have ae:i.castSucc≠k1.castSucc:=fun h=>hi1 (Fin.castSucc_injective _ h);have his:i.succ≠k1.castSucc:=fun h=>by
     have:i.1+1=k.1+1:=_Z Fin.val h
     exact hi0 (_b (by omega))
    have hi1':i≠⟨k.1+1,hk⟩:=hi1;simp [eH,eV,qJ,qY,hi0,hi1',ae,his]
   have ac:(∏ j:Fin C,wtV (u k) (v j)
     (eH.symm (h1,h2,H_rest) k j.castSucc) (eV.symm (vm,V_rest) k.castSucc j)
     (eH.symm (h1,h2,H_rest) k j.succ) (eV.symm (vm,V_rest) k.succ j)) =
     ∏ j:Fin C,wtV (u k) (v j) (h1 j.castSucc)
      ((qY k1.castSucc).symm (fun _=>false,V_rest) k.castSucc j)
      (h1 j.succ) (vm j):=by
    refine _L rfl fun j _=>?_;have af:k.castSucc≠k1.castSucc:=fun h=>hne (Fin.castSucc_injective _ h);simp [eH,eV,qJ,qY,hks,af]
   have ab:(∏ j:Fin C,wtV (u k1) (v j)
     (eH.symm (h1,h2,H_rest) k1 j.castSucc) (eV.symm (vm,V_rest) k1.castSucc j)
     (eH.symm (h1,h2,H_rest) k1 j.succ) (eV.symm (vm,V_rest) k1.succ j)) =
     ∏ j:Fin C,wtV (u k1) (v j) (h2 j.castSucc) (vm j) (h2 j.succ)
      ((qY k1.castSucc).symm (fun _=>false,V_rest) k1.succ j):=by
    refine _L rfl fun j _=>?_;have ag:k1.succ≠k1.castSucc:=fun h=>by
     have:=_Z Fin.val h;simp at this
    have ad:eH.symm (h1,h2,H_rest) k1=h2:=by simp [eH,qJ,hne.symm,k1]
    simp [eV,qY,ag,ad]
   rw [aa,ac,ab,_M];ring
  · rw [y3 (fun h'=>h2c (hgm.mp h')),y3 h2c,x4]
 ·
  rw [y3 hcond];refine _K fun h1 _=>_K fun h2 _ =>
   _K fun vm _=>?_
  rw [y3];intro hgm;apply hcond;refine ⟨fun ⟨i,hi1,hi2⟩=>?_,fun j=>?_⟩
  ·
   have hL:=hgm.1 i;have hR:=hgm.2.1 i
   simpa [eH,qJ,hi1,hi2,k1] using And.intro hL hR
  ·
   have hT:=hgm.2.2.1 j;have hB:=hgm.2.2.2 j
   simpa [eV,qY,hne0.symm,hneL.symm] using And.intro hT hB
lemma kk {α β γ δ:Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
  (f:α→β→γ→δ→qa) :
  (∑ a:α,∑ b:β,∑ c:γ,∑ d:δ,f a b c d) =
  (∑ c:γ,∑ d:δ,∑ a:α,∑ b:β,f a b c d):=by
 rw [_H]
 conv_lhs=>arg 2;ext b;rw [_H]
 rw [_H]
 conv_lhs=>arg 2;ext c;rw [_H];arg 2;ext a;rw [_H]
 conv_lhs=>arg 2;ext c;rw [_H]
lemma zV (R C:ℕ) (u:Fin R→qa) (v:Fin C→qa)
  (L:Fin R→Bool) (T:Fin C→Bool) (R_bd:Fin R→Bool) (B_bd:Fin C→Bool)
  (k:Fin R) (hk:k.1+1 < R) :
  (∑ m1:Bool,∑ m2:Bool,
   q9 (u k) (u ⟨k.1+1,hk⟩) (L k) (L ⟨k.1+1,hk⟩) m1 m2 *
   qd R C u v (Function.update (Function.update L k m1) ⟨k.1+1,hk⟩ m2) T R_bd B_bd) =
  (∑ m1:Bool,∑ m2:Bool,
   qd R C (u∘Equiv.swap k ⟨k.1+1,hk⟩) v L T
    (Function.update (Function.update R_bd k m1) ⟨k.1+1,hk⟩ m2) B_bd *
   q9 (u k) (u ⟨k.1+1,hk⟩) m1 m2 (R_bd k) (R_bd ⟨k.1+1,hk⟩)):=by
 let k1:Fin R:=⟨k.1+1,hk⟩;have hne:k≠k1:=fun h=>by have:=_Z Fin.val h;dsimp [k1] at this;omega
 have ad:k1.castSucc≠(0:Fin (R+1)):=fun h=>by
  have:=_Z Fin.val h;simp [k1] at this
 have ae:k1.castSucc≠Fin.last R:=fun h=>by
  have:=_Z Fin.val h;simp [k1] at this;omega
 simp_rw [wz R C _ v _ T _ B_bd k hk,_G,_N];rw [kk]
 conv_rhs=>rw [kk]
 refine _E rfl fun H_rest _=>_E rfl fun V_rest _=>?_;have aa:(⟨k.1+1,hk⟩:Fin R)=k1:=rfl;simp only [aa];have ab:∀ m1 m2 (i:{i:Fin R // i≠k∧i≠k1}),
   Function.update (Function.update L k m1) k1 m2 i.1=L i.1:=fun m1 m2 i=>by
  rw [_6 i.2.2,_6 i.2.1]
 have ac:∀ m1 m2 (i:{i:Fin R // i≠k∧i≠k1}),
   Function.update (Function.update R_bd k m1) k1 m2 i.1=R_bd i.1:=fun m1 m2 i=>by
  rw [_6 i.2.2,_6 i.2.1]
 simp_rw [ab,ac]
 by_cases hcond :
   (∀ i:{i:Fin R // i≠k∧i≠⟨k.1+1,hk⟩},H_rest i 0=L i.1∧H_rest i (Fin.last C)=R_bd i.1) ∧
   (∀ j:Fin C,V_rest ⟨0,ad.symm⟩ j=T j∧V_rest ⟨Fin.last R,ae.symm⟩ j=B_bd j)
 ·
  simp_rw [y2 hcond];simp only [_6 hne,_7,
   _2,_4,_5]
  have af:(∏ i∈(univ.erase k).erase k1,∏ j:Fin C,
    wtV (u (Equiv.swap k k1 i)) (v j)
     ((qJ k hk).symm (fun _=>false,fun _=>false,H_rest) i j.castSucc)
     ((qY (⟨k.1+1,hk⟩:Fin R).castSucc).symm (fun _=>false,V_rest) i.castSucc j)
     ((qJ k hk).symm (fun _=>false,fun _=>false,H_rest) i j.succ)
     ((qY (⟨k.1+1,hk⟩:Fin R).castSucc).symm (fun _=>false,V_rest) i.succ j)) =
    (∏ i∈(univ.erase k).erase k1,∏ j:Fin C,
     wtV (u i) (v j)
      ((qJ k hk).symm (fun _=>false,fun _=>false,H_rest) i j.castSucc)
      ((qY k1.castSucc).symm (fun _=>false,V_rest) i.castSucc j)
      ((qJ k hk).symm (fun _=>false,fun _=>false,H_rest) i j.succ)
      ((qY k1.castSucc).symm (fun _=>false,V_rest) i.succ j)):=by
   refine _L rfl fun i hi=>?_;have hi1:i≠k1:=(mem_erase.mp hi).1;have hi0:i≠k:=(mem_erase.mp (mem_erase.mp hi).2).1;rw [_3 hi0 hi1]
  let P:=∏ i∈(univ.erase k).erase k1,∏ j:Fin C,
   wtV (u i) (v j)
    ((qJ k hk).symm (fun _=>false,fun _=>false,H_rest) i j.castSucc)
    ((qY k1.castSucc).symm (fun _=>false,V_rest) i.castSucc j)
    ((qJ k hk).symm (fun _=>false,fun _=>false,H_rest) i j.succ)
    ((qY k1.castSucc).symm (fun _=>false,V_rest) i.succ j)
  calc
   (∑ m1:Bool,∑ m2:Bool,
     q9 (u k) (u k1) (L k) (L k1) m1 m2*(P*zF C (u k) (u k1) v m1 m2
      ((qY k1.castSucc).symm (fun _=>false,V_rest) k.castSucc)
      (R_bd k) (R_bd k1)
      ((qY k1.castSucc).symm (fun _=>false,V_rest) k1.succ)))
    = P*∑ m1:Bool,∑ m2:Bool,
      q9 (u k) (u k1) (L k) (L k1) m1 m2*zF C (u k) (u k1) v m1 m2
       ((qY k1.castSucc).symm (fun _=>false,V_rest) k.castSucc)
       (R_bd k) (R_bd k1)
       ((qY k1.castSucc).symm (fun _=>false,V_rest) k1.succ):=by
      rw [_G];refine _E rfl fun _ _=>?_
      rw [_G];refine _E rfl fun _ _=>by ring
   _ = P*∑ m1:Bool,∑ m2:Bool,
      zF C (u k1) (u k) v (L k) (L k1)
       ((qY k1.castSucc).symm (fun _=>false,V_rest) k.castSucc)
       m1 m2
       ((qY k1.castSucc).symm (fun _=>false,V_rest) k1.succ) *
      q9 (u k) (u k1) m1 m2 (R_bd k) (R_bd k1):=by rw [vF]
   _ = _:=by
      rw [_G];refine _E rfl fun _ _=>?_
      rw [_G];refine _E rfl fun _ _=>?_
      change P*_ = (_*_)*_;rw [af];ring
 · simp_rw [y3 hcond,x4,x5]
lemma zA (R C:ℕ) (u:Fin R→qa) (v:Fin C→qa)
  (L:Fin R→Bool) (T:Fin C→Bool) (R_bd:Fin R→Bool) (B_bd:Fin C→Bool)
  (k:Fin C) (hk:k.1+1 < C) :
  (∑ m1:Bool,∑ m2:Bool,
   q9 (v ⟨k.1+1,hk⟩) (v k) (T k) (T ⟨k.1+1,hk⟩) m1 m2 *
   qd R C u v L (Function.update (Function.update T k m1) ⟨k.1+1,hk⟩ m2) R_bd B_bd) =
  (∑ m1:Bool,∑ m2:Bool,
   qd R C u (v∘Equiv.swap k ⟨k.1+1,hk⟩) L T R_bd
    (Function.update (Function.update B_bd k m1) ⟨k.1+1,hk⟩ m2) *
   q9 (v ⟨k.1+1,hk⟩) (v k) m1 m2 (B_bd k) (B_bd ⟨k.1+1,hk⟩)):=by
 let k1:Fin C:=⟨k.1+1,hk⟩;let k':Fin C:=k1.rev;have hk':k'.1+1 < C:=by simp [k',k1,_c];omega
 have hk1':(⟨k'.1+1,hk'⟩:Fin C)=k.rev:=by ext;simp [k',k1,_c];omega
 have aa:=zV C R (v∘Fin.rev) u (fun j=>!(T j.rev)) R_bd (fun j=>!(B_bd j.rev)) L k' hk';simp only [hk1',_2,_o,k'] at aa;have ab:∀ (f:Bool→Bool→qa),
   (∑ m1:Bool,∑ m2:Bool,f m1 m2)=∑ m1:Bool,∑ m2:Bool,f (!m2) (!m1):=by
  intro f;simp only [_0,_8,_9];ring
 rw [ab]
 conv_rhs=>rw [ab]
 have hL:(∑ m1:Bool,∑ m2:Bool,
    q9 (v k1) (v k) (T k) (T k1) (!m2) (!m1) *
    qd R C u v L (Function.update (Function.update T k (!m2)) k1 (!m1)) R_bd B_bd) =
   (∑ m1:Bool,∑ m2:Bool,
    q9 (v k1) (v k) (!(T k1)) (!(T k)) m1 m2 *
    qd C R (v∘Fin.rev) u
     (Function.update (Function.update (fun j=>!(T j.rev)) k1.rev m1) k.rev m2)
     R_bd (fun j=>!(B_bd j.rev)) L):=by
  refine _E rfl fun m1 _=>_E rfl fun m2 _=>?_;rw [← wP (v k1) (v k) (T k) (T k1) (!m2) (!m1),_X,_X,zo];congr 2;funext j;have hne:k≠k1:=fun h=>by have:=_Z Fin.val h;dsimp [k1] at this;omega
  by_cases h1:j=k.rev
  · subst h1;simp [hne]
  ·
   by_cases h2:j=k1.rev
   · subst h2;simp [h1]
   ·
    have hj1:j.rev≠k:=fun h=>h1 (by rw [← h,_o])
    have hj2:j.rev≠k1:=fun h=>h2 (by rw [← h,_o])
    simp [h1,h2,hj1,hj2]
 have hR:(∑ m1:Bool,∑ m2:Bool,
    qd R C u (v∘Equiv.swap k k1) L T R_bd
     (Function.update (Function.update B_bd k (!m2)) k1 (!m1)) *
    q9 (v k1) (v k) (!m2) (!m1) (B_bd k) (B_bd k1)) =
   (∑ m1:Bool,∑ m2:Bool,
    qd C R ((v∘Fin.rev)∘Equiv.swap k1.rev k.rev) u
     (fun j=>!(T j.rev)) R_bd
     (Function.update (Function.update (fun j=>!(B_bd j.rev)) k1.rev m1) k.rev m2) L *
    q9 (v k1) (v k) m1 m2 (!(B_bd k1)) (!(B_bd k))):=by
  refine _E rfl fun m1 _=>_E rfl fun m2 _=>?_;rw [← wP (v k1) (v k) (!m2) (!m1) (B_bd k) (B_bd k1),_X,_X,zo];congr 1;congr 1
  ·
   funext j;simp only [_2]
   by_cases h1:j=k.rev
   · subst h1;simp
   ·
    by_cases h2:j=k1.rev
    · subst h2;simp
    ·
     have hj1:j.rev≠k:=fun h=>h1 (by rw [← h,_o])
     have hj2:j.rev≠k1:=fun h=>h2 (by rw [← h,_o])
     rw [_3 hj1 hj2,_3 h2 h1]
  ·
   funext j;have hne:k≠k1:=fun h=>by have:=_Z Fin.val h;dsimp [k1] at this;omega
   by_cases h1:j=k.rev
   · subst h1;simp [hne]
   ·
    by_cases h2:j=k1.rev
    · subst h2;simp [h1]
    ·
     have hj1:j.rev≠k:=fun h=>h1 (by rw [← h,_o])
     have hj2:j.rev≠k1:=fun h=>h2 (by rw [← h,_o])
     simp [h1,h2,hj1,hj2]
 rw [hL,hR];exact aa
lemma zp {n:ℕ} {α β:Type*} (F:(Fin n→α)→β)
  (hadj:∀ (x:Fin n→α) (k:Fin n) (hk:k.1+1 < n),
   F (x∘Equiv.swap k ⟨k.1+1,hk⟩)=F x) :
  ∀ (σ:Equiv.Perm (Fin n)) (x:Fin n→α),F (x∘σ)=F x:=by
 have ab:∀ (d:ℕ) (i j:Fin n),j.1=i.1+d →
   ∀ x:Fin n→α,F (x∘Equiv.swap i j)=F x:=by
  intro d
  induction d with
  | zero =>
   intro i j hij x
   have:i=j:=_b (by omega)
   subst this;simp
  | succ d ih =>
   intro i j hij x
   cases d with
   | zero =>
    have hi:i.1+1 < n:=by omega
    have hj:j=⟨i.1+1,hi⟩:=_b (by omega)
    rw [hj];exact hadj x i hi
   | succ d =>
    let j':Fin n:=⟨j.1 - 1,by omega⟩
    have hj':j'.1+1 < n:=by dsimp [j'];omega
    have ae:j=⟨j'.1+1,hj'⟩:=_b (by dsimp [j'];omega)
    have hne_ij':i≠j':=fun h=>by have:=_Z Fin.val h;dsimp [j'] at this;omega
    have aa:i≠j:=fun h=>by have:=_Z Fin.val h;omega
    have ad:j'≠j:=fun h=>by have:=_Z Fin.val h;dsimp [j'] at this;omega
    have af:Equiv.swap i j=(Equiv.swap j' j*Equiv.swap i j')*Equiv.swap j' j:=by
     ext a
     simp only [Equiv.Perm.mul_apply]
     by_cases ha1:a=i
     ·
      subst ha1;rw [_4,_3 hne_ij' aa,
        _4,_4]
     ·
      by_cases ha2:a=j
      ·
       subst ha2;rw [_5,_5,
         _5,_3 hne_ij' aa]
      ·
       by_cases ha3:a=j'
       ·
        subst ha3;rw [_3 ha1 ha2,_4,
          _3 aa.symm ad.symm,_5]
       ·
        rw [_3 ha1 ha2,_3 ha3 ha2,
          _3 ha1 ha3,_3 ha3 ha2]
    have ac:x∘Equiv.swap i j =
      ((x∘Equiv.swap j' j)∘Equiv.swap i j')∘Equiv.swap j' j:=by
     funext a;simp only [_2,af,Equiv.Perm.mul_apply]
    rw [ac,ae,hadj _ j' hj',ih i j' (by dsimp [j'];omega),hadj _ j' hj']
 have ag:∀ (i j:Fin n) (x:Fin n→α),F (x∘Equiv.swap i j)=F x:=by
  intro i j x
  by_cases hij:i.1 ≤ j.1
  · exact ab (j.1 - i.1) i j (by omega) x
  · rw [Equiv.swap_comm];exact ab (i.1 - j.1) j i (by omega) x
 intro σ;refine Equiv.Perm.swap_induction_on σ (fun x=>rfl) (fun f i j _ ih x=>?_);have ac:x∘(Equiv.swap i j*f)=(x∘Equiv.swap i j)∘f:=rfl;rw [ac,ih,ag]
lemma qe (c:qa):∃ p:Polynomial qa,∀ t,c=p.eval t :=
 ⟨Polynomial.C c,fun t=>by simp⟩
lemma qZ:∃ p:Polynomial qa,∀ t,t=p.eval t :=
 ⟨Polynomial.X,fun t=>by simp⟩
lemma kA {f g:qa→qa}
  (hf:∃ p:Polynomial qa,∀ t,f t=p.eval t)
  (hg:∃ p:Polynomial qa,∀ t,g t=p.eval t) :
  ∃ p:Polynomial qa,∀ t,f t+g t=p.eval t:=by
 obtain ⟨pf,hpf⟩:=hf;obtain ⟨pg,hpg⟩:=hg
 exact ⟨pf+pg,fun t=>by simp [hpf,hpg]⟩
lemma q1 {f g:qa→qa}
  (hf:∃ p:Polynomial qa,∀ t,f t=p.eval t)
  (hg:∃ p:Polynomial qa,∀ t,g t=p.eval t) :
  ∃ p:Polynomial qa,∀ t,f t - g t=p.eval t:=by
 obtain ⟨pf,hpf⟩:=hf;obtain ⟨pg,hpg⟩:=hg
 exact ⟨pf - pg,fun t=>by simp [hpf,hpg]⟩
lemma qu {f g:qa→qa}
  (hf:∃ p:Polynomial qa,∀ t,f t=p.eval t)
  (hg:∃ p:Polynomial qa,∀ t,g t=p.eval t) :
  ∃ p:Polynomial qa,∀ t,f t*g t=p.eval t:=by
 obtain ⟨pf,hpf⟩:=hf;obtain ⟨pg,hpg⟩:=hg
 exact ⟨pf*pg,fun t=>by simp [hpf,hpg]⟩
lemma qK {ι:Type*} (s:Finset ι) (f:ι→qa→qa)
  (hf:∀ i∈s,∃ p:Polynomial qa,∀ t,f i t=p.eval t) :
  ∃ p:Polynomial qa,∀ t,(∑ i∈s,f i t)=p.eval t:=by
 classical
 induction s using Finset.induction with
 | empty=>exact ⟨0,fun t=>by simp⟩
 | insert a s ha ih =>
  obtain ⟨pa,hpa⟩:=hf a (mem_insert_self a s)
  obtain ⟨ps,hps⟩:=ih (fun i hi=>hf i (mem_insert_of_mem hi))
  refine ⟨pa+ps,fun t=>?_⟩;rw [sum_insert ha,Polynomial.eval_add,hpa,hps]
lemma zJ {ι:Type*} (s:Finset ι) (f:ι→qa→qa)
  (hf:∀ i∈s,∃ p:Polynomial qa,∀ t,f i t=p.eval t) :
  ∃ p:Polynomial qa,∀ t,(∏ i∈s,f i t)=p.eval t:=by
 classical
 induction s using Finset.induction with
 | empty=>exact ⟨1,fun t=>by simp⟩
 | insert a s ha ih =>
  obtain ⟨pa,hpa⟩:=hf a (mem_insert_self a s)
  obtain ⟨ps,hps⟩:=ih (fun i hi=>hf i (mem_insert_of_mem hi))
  refine ⟨pa*ps,fun t=>?_⟩;rw [prod_insert ha,_p,hpa,hps]
lemma vG {f g:qa→qa} (L T R Bo:Bool)
  (hf:∃ p:Polynomial qa,∀ t,f t=p.eval t)
  (hg:∃ p:Polynomial qa,∀ t,g t=p.eval t) :
  ∃ p:Polynomial qa,∀ t,wtV (f t) (g t) L T R Bo=p.eval t:=by
 have hA:=q1 (qu (qe q) (qu hf hf))
            (qu (qe qi) (qu hg hg))
 have hB:=q1 (qu (qe q) (qu hg hg))
            (qu (qe qi) (qu hf hf))
 have hC:=qu (qu (qe (q - qi)) hf) hg
 cases L <;> cases T <;> cases R <;> cases Bo <;> simp only [wtV,wtA,wtB,wtC,sq]
 all_goals first | exact qe 0 | exact hA | exact hB | exact hC
lemma qC {R C:ℕ} (u:qa→Fin R→qa) (v:qa→Fin C→qa)
  (hu:∀ i,∃ p:Polynomial qa,∀ t,u t i=p.eval t)
  (hv:∀ j,∃ p:Polynomial qa,∀ t,v t j=p.eval t)
  (L:Fin R→Bool) (T:Fin C→Bool) (R_bd:Fin R→Bool) (B_bd:Fin C→Bool) :
  ∃ p:Polynomial qa,∀ t,qd R C (u t) (v t) L T R_bd B_bd=p.eval t:=by
 unfold qd;refine qK univ _ fun H _=>qK univ _ fun V _=>?_
 by_cases hm:qQ L R_bd T B_bd H V
 ·
  simp only [hm,↓reduceIte];unfold q6;exact zJ univ _ fun i _=>zJ univ _ fun j _ =>
   vG _ _ _ _ (hu i) (hv j)
 · simp only [hm,↓reduceIte];exact qe 0
lemma qm {m:ℕ} (x:Fin m→qa) (i j:Fin m) :
  ∃ p:Polynomial qa,∀ t,Function.update x i t j=p.eval t:=by
 by_cases h:j=i
 · subst h;simp only [_7];exact qZ
 · simp only [_6 h];exact qe (x j)
lemma za {f:Bool→Bool→qa} (u v:qa) :
  (∑ m1:Bool,∑ m2:Bool,q9 u v false false m1 m2*f m1 m2) =
  (q^2*v^2 - qi^2*u^2)*f false false:=by
 simp [_0,q9]
lemma kR {f:Bool→Bool→qa} (u v:qa) :
  (∑ m1:Bool,∑ m2:Bool,f m1 m2*q9 u v m1 m2 true true) =
  f true true*(q^2*v^2 - qi^2*u^2):=by
 simp [_0,q9]
lemma kB (n:ℕ) (σ:Equiv.Perm (Fin n)) (u v:Fin n→qa) :
  qH n u (v∘σ)=qH n u v:=by
 refine zp (fun v=>qH n u v) (fun v k hk=>?_) σ v;let k1:Fin n:=⟨k.1+1,hk⟩
 suffices h:(fun x:Fin n→qa=>qH n u (x∘Equiv.swap k k1) - qH n u x) v=0 by
  exact n6.mp h
 apply qN (fun x:Fin n→qa=>qH n u (x∘Equiv.swap k k1) - qH n u x)
 ·
  intro x i;refine q1 ?_ ?_
  ·
   exact qC (fun _=>u) (fun t j=>Function.update x i t (Equiv.swap k k1 j))
    (fun j=>qe (u j)) (fun j=>qm x i _) _ _ _ _
  ·
   exact qC (fun _=>u) (fun t=>Function.update x i t)
    (fun j=>qe (u j)) (fun j=>qm x i j) _ _ _ _
 ·
  intro f _;let x:Fin n→qa:=fun i=>((f i+1:ℕ):qa);have hne:q^2*x k^2 - qi^2*x k1^2≠0 :=
   sub_ne_zero.mpr (qk (f k) (f k1))
  have aa:=zA n n u x (fun _=>false) (fun _=>false) (fun _=>true) (fun _=>true) k hk;rw [za,kR] at aa;have ab:Function.update (Function.update (fun _:Fin n=>false) k false) k1 false=fun _=>false:=by
   funext i;by_cases h1:i=k1 <;> by_cases h2:i=k <;> simp [h1,h2]
  have ac:Function.update (Function.update (fun _:Fin n=>true) k true) k1 true=fun _=>true:=by
   funext i;by_cases h1:i=k1 <;> by_cases h2:i=k <;> simp [h1,h2]
  rw [ab,ac] at aa;rw [n6];apply mul_left_cancel₀ hne;unfold qH;linear_combination -aa
lemma kN (m:ℕ) (σ:Equiv.Perm (Fin m)) (x:Fin m→qa) :
  qR m (x∘σ)=qR m x:=by
 refine zp (qR m) (fun x k hk=>?_) σ x;let k1:Fin m:=⟨k.1+1,hk⟩;have aa:k≠k1:=fun h=>by have:=_Z Fin.val h;dsimp [k1] at this;omega
 suffices h:(fun y:Fin m→qa=>qR m (y∘Equiv.swap k k1) - qR m y) x=0 by
  exact n6.mp h
 apply qN (fun y:Fin m→qa=>qR m (y∘Equiv.swap k k1) - qR m y)
 ·
  intro y i;refine q1 ?_ ?_
  ·
   unfold qR;exact qK univ _ fun r _ =>
    qC (fun t j=>Function.update y i t (Equiv.swap k k1 j))
     (fun t j=>Function.update y i t (Equiv.swap k k1 j))
     (fun j=>qm y i _) (fun j=>qm y i _) _ _ _ _
  ·
   unfold qR;exact qK univ _ fun r _ =>
    qC (fun t=>Function.update y i t) (fun t=>Function.update y i t)
     (fun j=>qm y i j) (fun j=>qm y i j) _ _ _ _
 ·
  intro f _;let y:Fin m→qa:=fun i=>((f i+1:ℕ):qa);have hne:q^2*y k1^2 - qi^2*y k^2≠0 :=
   sub_ne_zero.mpr (qk (f k1) (f k))
  have ag:Function.update (Function.update (fun _:Fin m=>false) k false) k1 false=fun _=>false:=by
   funext i;by_cases h1:i=k1 <;> by_cases h2:i=k <;> simp [h1,h2]
  have ah:(q^2*y k1^2 - qi^2*y k^2)*qR m y =
    ∑ r:Fin m→Bool,∑ m1:Bool,∑ m2:Bool,
     qd m m (y∘Equiv.swap k k1) y (fun _=>false) (fun _=>false)
      (Function.update (Function.update r k m1) k1 m2) (fun i=>!(r i)) *
     q9 (y k) (y k1) m1 m2 (r k) (r k1):=by
   unfold qR;rw [_G];refine _E rfl fun r _=>?_;have ab:=zV m m y y (fun _=>false) (fun _=>false) r (fun i=>!(r i)) k hk;rw [za,ag] at ab;exact ab
  have ai:(q^2*y k1^2 - qi^2*y k^2)*qR m (y∘Equiv.swap k k1) =
    ∑ r:Fin m→Bool,∑ m1:Bool,∑ m2:Bool,
     qd m m (y∘Equiv.swap k k1) y (fun _=>false) (fun _=>false)
      (Function.update (Function.update r k m1) k1 m2) (fun i=>!(r i)) *
     q9 (y k) (y k1) m1 m2 (r k) (r k1):=by
   unfold qR;rw [_G];have am:∀ r:Fin m→Bool,
     (q^2*y k1^2 - qi^2*y k^2) *
      qd m m (y∘Equiv.swap k k1) (y∘Equiv.swap k k1)
       (fun _=>false) (fun _=>false) r (fun i=>!(r i)) =
     ∑ b1:Bool,∑ b2:Bool,
      qd m m (y∘Equiv.swap k k1) y (fun _=>false) (fun _=>false) r
       (Function.update (Function.update (fun i=>!(r i)) k b1) k1 b2) *
      q9 (y k) (y k1) b1 b2 (!(r k)) (!(r k1)):=by
    intro r;have aj:(⟨k.1+1,hk⟩:Fin m)=k1:=rfl;have ab:=zA m m (y∘Equiv.swap k k1) (y∘Equiv.swap k k1)
     (fun _=>false) (fun _=>false) r (fun i=>!(r i)) k hk
    simp only [aj,_2,_4,_5] at ab;rw [za,ag] at ab;have ak:(y∘Equiv.swap k k1)∘Equiv.swap k k1=y:=by
     funext i;simp [_2]
    rw [ak] at ab;exact ab
   simp_rw [am];let eR:=qJ (α:=Bool) k hk;rw [← eR.symm.sum_comp,_1]
   conv_rhs=>rw [← eR.symm.sum_comp,_1]
   simp_rw [_1];rw [zN]
   conv_rhs=>rw [zN]
   refine _E rfl fun r_rest _=>?_;have ae:∀ (r1 r2 b1 b2:Bool),
     Function.update (Function.update (fun i=>!(eR.symm (r1,r2,r_rest) i)) k (!b1)) k1 (!b2) =
     (fun i=>!(eR.symm (b1,b2,r_rest) i)):=by
    intro r1 r2 b1 b2;funext i
    by_cases h1:i=k1
    · subst h1;simp [eR,qJ,aa.symm,k1]
    ·
     by_cases h2:i=k
     · subst h2;simp [eR,qJ,h1,k1]
     · simp [eR,qJ,h1,h2,k1]
   have ac:∀ (b1 b2 m1 m2:Bool),
     Function.update (Function.update (eR.symm (b1,b2,r_rest)) k m1) k1 m2 =
     eR.symm (m1,m2,r_rest):=by
    intro b1 b2 m1 m2;funext i
    by_cases h1:i=k1
    · subst h1;simp [eR,qJ,aa.symm,k1]
    ·
     by_cases h2:i=k
     · subst h2;simp [eR,qJ,h1,k1]
     · simp [eR,qJ,h1,h2,k1]
   have af:∀ r1 r2,eR.symm (r1,r2,r_rest) k=r1:=fun r1 r2=>by
    simp [eR,qJ]
   have ad:∀ r1 r2,eR.symm (r1,r2,r_rest) k1=r2:=fun r1 r2=>by
    simp [eR,qJ,aa.symm,k1]
   simp_rw [af,ad,ac];have al:∀ (g:Bool→Bool→qa),
     (∑ b1:Bool,∑ b2:Bool,g b1 b2)=∑ b1:Bool,∑ b2:Bool,g (!b1) (!b2):=by
    intro g;simp only [_0,_8,_9];ring
   conv_lhs=>arg 2;ext r1;arg 2;ext r2;rw [al]
   simp_rw [ae,vx];rw [kk];refine _E rfl fun b1 _=>_E rfl fun b2 _ =>
    _E rfl fun m1 _=>_E rfl fun m2 _=>?_
   rw [vq]
  rw [n6];apply mul_left_cancel₀ hne;rw [ai,← ah]
lemma zw (m:ℕ) (σ:Equiv.Perm (Fin m)) (x:Fin m→qa) (z:qa) :
  qt m (x∘σ) z=qt m x z:=by
 refine zp (fun x=>qt m x z) (fun x k hk=>?_) σ x;let k1:Fin m:=⟨k.1+1,hk⟩;have aa:k≠k1:=fun h=>by have:=_Z Fin.val h;dsimp [k1] at this;omega
 suffices h:(fun y:Fin m→qa=>qt m (y∘Equiv.swap k k1) z - qt m y z) x=0 by
  exact n6.mp h
 apply qN (fun y:Fin m→qa=>qt m (y∘Equiv.swap k k1) z - qt m y z)
 ·
  intro y i;refine q1 ?_ ?_
  ·
   unfold qt;refine qK univ _ fun r _ =>
    qC (fun t j=>Function.update y i t (Equiv.swap k k1 j))
     (fun t=>qb (fun j=>Function.update y i t (Equiv.swap k k1 j)) z)
     (fun j=>qm y i _) (fun j=>?_) _ _ _ _
   refine Fin.lastCases ?_ (fun j'=>?_) j
   · simp only [snocFun_last];exact qe z
   · simp only [snocFun_castSucc];exact qm y i _
  ·
   unfold qt;refine qK univ _ fun r _ =>
    qC (fun t=>Function.update y i t)
     (fun t=>qb (Function.update y i t) z)
     (fun j=>qm y i j) (fun j=>?_) _ _ _ _
   refine Fin.lastCases ?_ (fun j'=>?_) j
   · simp only [snocFun_last];exact qe z
   · simp only [snocFun_castSucc];exact qm y i j'
 ·
  intro f _;let y:Fin m→qa:=fun i=>((f i+1:ℕ):qa);have hne:q^2*y k1^2 - qi^2*y k^2≠0 :=
   sub_ne_zero.mpr (qk (f k1) (f k))
  have ac:Function.update (Function.update (fun _:Fin m=>false) k false) k1 false=fun _=>false:=by
   funext i;by_cases h1:i=k1 <;> by_cases h2:i=k <;> simp [h1,h2]
  have hupd0':Function.update (Function.update (fun _:Fin (m+1)=>false) k.castSucc false)
    k1.castSucc false=fun _=>false:=by
   funext i;by_cases h1:i=k1.castSucc <;> by_cases h2:i=k.castSucc <;> simp [h1,h2]
  have ai:(q^2*y k1^2 - qi^2*y k^2)*qt m y z =
    ∑ r:Fin m→Bool,∑ m1:Bool,∑ m2:Bool,
     qd m (m+1) (y∘Equiv.swap k k1) (qb y z)
      (fun _=>false) (fun _=>false)
      (Function.update (Function.update r k m1) k1 m2)
      (qb (fun i=>!(r i)) (decide (Odd m))) *
     q9 (y k) (y k1) m1 m2 (r k) (r k1):=by
   unfold qt;rw [_G];refine _E rfl fun r _=>?_;have aj:(⟨k.1+1,hk⟩:Fin m)=k1:=rfl;have ab:=zV m (m+1) y (qb y z) (fun _=>false) (fun _=>false)
    r (qb (fun i=>!(r i)) (decide (Odd m))) k hk
   simp only [aj] at ab;rw [za,ac] at ab;exact ab
  have ak:(q^2*y k1^2 - qi^2*y k^2)*qt m (y∘Equiv.swap k k1) z =
    ∑ r:Fin m→Bool,∑ m1:Bool,∑ m2:Bool,
     qd m (m+1) (y∘Equiv.swap k k1) (qb y z)
      (fun _=>false) (fun _=>false)
      (Function.update (Function.update r k m1) k1 m2)
      (qb (fun i=>!(r i)) (decide (Odd m))) *
     q9 (y k) (y k1) m1 m2 (r k) (r k1):=by
   unfold qt;rw [_G];have ah:k.castSucc.1+1 < m+1:=by simp [hk]
   have al:(⟨k.castSucc.1+1,ah⟩:Fin (m+1))=k1.castSucc:=by ext;simp [k1]
   have ao:∀ r:Fin m→Bool,
     (q^2*y k1^2 - qi^2*y k^2) *
      qd m (m+1) (y∘Equiv.swap k k1) (qb (y∘Equiv.swap k k1) z)
       (fun _=>false) (fun _=>false) r
       (qb (fun i=>!(r i)) (decide (Odd m))) =
     ∑ b1:Bool,∑ b2:Bool,
      qd m (m+1) (y∘Equiv.swap k k1) (qb y z)
       (fun _=>false) (fun _=>false) r
       (Function.update (Function.update (qb (fun i=>!(r i)) (decide (Odd m)))
        k.castSucc b1) k1.castSucc b2) *
      q9 (y k) (y k1) b1 b2 (!(r k)) (!(r k1)):=by
    intro r;have ab:=zA m (m+1) (y∘Equiv.swap k k1) (qb (y∘Equiv.swap k k1) z)
     (fun _=>false) (fun _=>false) r (qb (fun i=>!(r i)) (decide (Odd m)))
     k.castSucc ah
    simp only [al,snocFun_castSucc,_2,_4,
     _5] at ab
    rw [za,hupd0'] at ab;have am:qb (y∘Equiv.swap k k1) z∘Equiv.swap k.castSucc k1.castSucc =
      qb y z:=by
     funext j;refine Fin.lastCases ?_ (fun j'=>?_) j
     ·
      have h1:Fin.last m≠k.castSucc:=Fin.ne_of_gt (Fin.castSucc_lt_last k);have h2:Fin.last m≠k1.castSucc:=Fin.ne_of_gt (Fin.castSucc_lt_last k1);simp [_2,_3 h1 h2]
     ·
      simp only [_2,snocFun_castSucc]
      by_cases h1:j'=k
      · subst h1;simp
      ·
       by_cases h2:j'=k1
       · subst h2;simp
       ·
        have hc1:j'.castSucc≠k.castSucc:=fun h=>h1 (Fin.castSucc_injective _ h);have hc2:j'.castSucc≠k1.castSucc:=fun h=>h2 (Fin.castSucc_injective _ h);rw [_3 hc1 hc2,snocFun_castSucc,
          _2,_3 h1 h2]
    rw [am] at ab;exact ab
   simp_rw [ao];let eR:=qJ (α:=Bool) k hk;rw [← eR.symm.sum_comp,_1]
   conv_rhs=>rw [← eR.symm.sum_comp,_1]
   simp_rw [_1];rw [zN]
   conv_rhs=>rw [zN]
   refine _E rfl fun r_rest _=>?_;have af:∀ (r1 r2 b1 b2:Bool),
     Function.update (Function.update
      (qb (fun i=>!(eR.symm (r1,r2,r_rest) i)) (decide (Odd m)))
      k.castSucc (!b1)) k1.castSucc (!b2) =
     qb (fun i=>!(eR.symm (b1,b2,r_rest) i)) (decide (Odd m)):=by
    intro r1 r2 b1 b2;funext j;refine Fin.lastCases ?_ (fun i=>?_) j
    ·
     have h1:Fin.last m≠k.castSucc:=Fin.ne_of_gt (Fin.castSucc_lt_last k);have h2:Fin.last m≠k1.castSucc:=Fin.ne_of_gt (Fin.castSucc_lt_last k1);simp [h1,h2]
    ·
     by_cases h1:i=k1
     ·
      subst h1;rw [_7,snocFun_castSucc];simp [eR,qJ,aa.symm,k1]
     ·
      by_cases h2:i=k
      ·
       subst h2;have hc:i.castSucc≠k1.castSucc:=fun h=>aa (Fin.castSucc_injective _ h);rw [_6 hc,_7,snocFun_castSucc];simp [eR,qJ]
      ·
       have hc1:i.castSucc≠k1.castSucc:=fun h=>h1 (Fin.castSucc_injective _ h);have hc2:i.castSucc≠k.castSucc:=fun h=>h2 (Fin.castSucc_injective _ h);rw [_6 hc1,_6 hc2,snocFun_castSucc,snocFun_castSucc];have h1':i≠⟨k.1+1,hk⟩:=h1;simp [eR,qJ,h1',h2]
   have ad:∀ (b1 b2 m1 m2:Bool),
     Function.update (Function.update (eR.symm (b1,b2,r_rest)) k m1) k1 m2 =
     eR.symm (m1,m2,r_rest):=by
    intro b1 b2 m1 m2;funext i
    by_cases h1:i=k1
    · subst h1;simp [eR,qJ,aa.symm,k1]
    ·
     by_cases h2:i=k
     · subst h2;simp [eR,qJ,h1,k1]
     · simp [eR,qJ,h1,h2,k1]
   have ag:∀ r1 r2,eR.symm (r1,r2,r_rest) k=r1:=fun r1 r2=>by
    simp [eR,qJ]
   have ae:∀ r1 r2,eR.symm (r1,r2,r_rest) k1=r2:=fun r1 r2=>by
    simp [eR,qJ,aa.symm,k1]
   simp_rw [ag,ae,ad];have an:∀ (g:Bool→Bool→qa),
     (∑ b1:Bool,∑ b2:Bool,g b1 b2)=∑ b1:Bool,∑ b2:Bool,g (!b1) (!b2):=by
    intro g;simp only [_0,_8,_9];ring
   conv_lhs=>arg 2;ext r1;arg 2;ext r2;rw [an]
   simp_rw [af,vx];rw [kk];refine _E rfl fun b1 _=>_E rfl fun b2 _ =>
    _E rfl fun m1 _=>_E rfl fun m2 _=>?_
   rw [vq]
  rw [n6];apply mul_left_cancel₀ hne;rw [ak,← ai]
lemma kZ (u v:qa) (a b c d:Bool) :
  q9 u v (!b) (!a) (!d) (!c)=q9 u v c d a b:=by
 cases a <;> cases b <;> cases c <;> cases d <;> simp [q9]
lemma w7 (n:ℕ) (σ:Equiv.Perm (Fin n)) (u v:Fin n→qa) :
  qE n u (v∘σ)=qE n u v:=by
 refine zp (fun v=>qE n u v) (fun v k hk=>?_) σ v;let k1:Fin n:=⟨k.1+1,hk⟩;have ag:k≠k1:=fun h=>by have:=_Z Fin.val h;dsimp [k1] at this;omega
 suffices h:(fun y:Fin n→qa=>qE n u (y∘Equiv.swap k k1) - qE n u y) v=0 by
  exact n6.mp h
 apply qN (fun y:Fin n→qa=>qE n u (y∘Equiv.swap k k1) - qE n u y)
 ·
  intro y i;refine q1 ?_ ?_
  ·
   unfold qE;refine qK univ _ fun b _ =>
    qC (fun _=>u) (fun t=>qo (Function.update y i t∘Equiv.swap k k1))
     (fun j=>qe _) (fun j=>?_) _ _ _ _
   dsimp only [qo,_2];split_ifs <;> exact qm y i _
  ·
   unfold qE;refine qK univ _ fun b _ =>
    qC (fun _=>u) (fun t=>qo (Function.update y i t))
     (fun j=>qe _) (fun j=>?_) _ _ _ _
   dsimp only [qo];split_ifs <;> exact qm y i _
 ·
  intro f _;let y:Fin n→qa:=fun i=>((f i+1:ℕ):qa);have hne:q^2*y k^2 - qi^2*y k1^2≠0 :=
   sub_ne_zero.mpr (qk (f k) (f k1))
  let lk:Fin (2*n):=⟨k.1,by omega⟩
  have hlk:lk.1+1 < 2*n:=by simp [lk];omega
  let lk1:Fin (2*n):=⟨lk.1+1,hlk⟩;let rk:Fin (2*n):=⟨2*n - 2 - k.1,by omega⟩
  have hrk:rk.1+1 < 2*n:=by simp [rk];omega
  let rk1:Fin (2*n):=⟨rk.1+1,hrk⟩;have hne_l:lk≠lk1:=fun h=>by have:=_Z Fin.val h;dsimp [lk,lk1] at this;omega
  have hne_r:rk≠rk1:=fun h=>by have:=_Z Fin.val h;dsimp [rk,rk1] at this;omega
  have ak:Function.update (Function.update (fun _:Fin (2*n)=>false) lk false) lk1 false=fun _=>false:=by
   funext j;by_cases h1:j=lk1 <;> by_cases h2:j=lk <;> simp [h1,h2]
  have al:Function.update (Function.update (fun _:Fin (2*n)=>false) rk false) rk1 false=fun _=>false:=by
   funext j;by_cases h1:j=rk1 <;> by_cases h2:j=rk <;> simp [h1,h2]
  have aj:qo (y∘Equiv.swap k k1)∘Equiv.swap rk rk1 =
    qo y∘Equiv.swap lk lk1:=by
   have ah:k.1 < n:=k.2;funext j;simp only [_2]
   by_cases h1:j=lk
   ·
    subst h1;have ad:lk≠rk:=fun h=>by have:=_Z Fin.val h;dsimp [lk,rk] at this;omega
    have ae:lk≠rk1:=fun h=>by have:=_Z Fin.val h;dsimp [lk,rk1,rk] at this;omega
    rw [_3 ad ae,_4];simp [qo,lk,lk1,k1,hk,ah]
   ·
    by_cases h2:j=lk1
    ·
     subst h2;have ad:lk1≠rk:=fun h=>by have:=_Z Fin.val h;dsimp [lk1,lk,rk] at this;omega
     have ae:lk1≠rk1:=fun h=>by have:=_Z Fin.val h;dsimp [lk1,lk,rk1,rk] at this;omega
     rw [_3 ad ae,_5];simp [qo,lk,lk1,k1,hk,ah]
    ·
     rw [_3 h1 h2]
     by_cases h3:j=rk
     ·
      subst h3;rw [_4];have ab:¬ rk.1 < n:=by dsimp [rk];omega
      have aa:¬ rk1.1 < n:=by dsimp [rk1,rk];omega
      simp only [qo,ab,aa,↓reduceDIte,_2];have hi1:(⟨2*n - 1 - rk1.1,by dsimp [rk1,rk];omega⟩:Fin n)=k:=by
       ext;dsimp [rk1,rk];omega
      have hi2:(⟨2*n - 1 - rk.1,by dsimp [rk];omega⟩:Fin n)=k1:=by
       ext;dsimp [rk,k1];omega
      rw [hi1,hi2,_4]
     ·
      by_cases h4:j=rk1
      ·
       subst h4;rw [_5];have ab:¬ rk.1 < n:=by dsimp [rk];omega
       have aa:¬ rk1.1 < n:=by dsimp [rk1,rk];omega
       simp only [qo,ab,aa,↓reduceDIte,_2];have hi1:(⟨2*n - 1 - rk.1,by dsimp [rk];omega⟩:Fin n)=k1:=by
        ext;dsimp [rk,k1];omega
       have hi2:(⟨2*n - 1 - rk1.1,by dsimp [rk1,rk];omega⟩:Fin n)=k:=by
        ext;dsimp [rk1,rk];omega
       rw [hi1,hi2,_5]
      ·
       rw [_3 h3 h4];simp only [qo];split_ifs with hlt
       ·
        have hj1:(⟨j.1,hlt⟩:Fin n)≠k:=fun h=>h1 (_b (by
         have:=_Z Fin.val h;dsimp [lk] at this ⊢;exact this))
        have hj2:(⟨j.1,hlt⟩:Fin n)≠k1:=fun h=>h2 (_b (by
         have:=_Z Fin.val h;dsimp [k1,lk1,lk] at this ⊢;exact this))
        simp [_2,_3 hj1 hj2]
       ·
        have hj1:(⟨2*n - 1 - j.1,by omega⟩:Fin n)≠k:=fun h=>h4 (_b (by
         have:=_Z Fin.val h;dsimp [rk1,rk] at this ⊢;omega))
        have hj2:(⟨2*n - 1 - j.1,by omega⟩:Fin n)≠k1:=fun h=>h3 (_b (by
         have:=_Z Fin.val h;dsimp [k1,rk] at this ⊢;omega))
        simp [_2,_3 hj1 hj2]
  have ao:(q^2*y k^2 - qi^2*y k1^2)*qE n u y =
    ∑ b:Fin n→Bool,∑ m1:Bool,∑ m2:Bool,
     qd n (2*n) u (qo y∘Equiv.swap lk lk1)
      (fun _=>false) (fun _=>false) (fun _=>true)
      (Function.update (Function.update (qI b) lk m1) lk1 m2) *
     q9 (y k1) (y k) m1 m2 (b k) (b k1):=by
   unfold qE;rw [_G];refine _E rfl fun b _=>?_;have af:=zA n (2*n) u (qo y)
    (fun _=>false) (fun _=>false) (fun _=>true) (qI b) lk hlk
   have am:(⟨lk.1+1,hlk⟩:Fin (2*n))=lk1:=rfl;simp only [am] at af;rw [za,ak] at af;have hc0:qo y lk=y k:=by simp [qo,lk,show k.1 < n from k.2]
   have hc1:qo y lk1=y k1:=by simp [qo,lk1,lk,k1,hk]
   have hb0:qI b lk=b k:=by simp [qI,lk,show k.1 < n from k.2]
   have hb1:qI b lk1=b k1:=by simp [qI,lk1,lk,k1,hk]
   simpa only [hc0,hc1,hb0,hb1] using af
  have ap:(q^2*y k^2 - qi^2*y k1^2)*qE n u (y∘Equiv.swap k k1) =
    ∑ b:Fin n→Bool,∑ m1:Bool,∑ m2:Bool,
     qd n (2*n) u (qo y∘Equiv.swap lk lk1)
      (fun _=>false) (fun _=>false) (fun _=>true)
      (Function.update (Function.update (qI b) rk m1) rk1 m2) *
     q9 (y k1) (y k) m1 m2 (!(b k1)) (!(b k)):=by
   unfold qE;rw [_G];refine _E rfl fun b _=>?_;have af:=zA n (2*n) u (qo (y∘Equiv.swap k k1))
    (fun _=>false) (fun _=>false) (fun _=>true) (qI b) rk hrk
   have an:(⟨rk.1+1,hrk⟩:Fin (2*n))=rk1:=rfl;simp only [an] at af;rw [za,al,aj] at af;have ab:¬ rk.1 < n:=by dsimp [rk];omega
   have aa:¬ rk1.1 < n:=by dsimp [rk1,rk];omega
   have hi1:(⟨2*n - 1 - rk.1,by dsimp [rk];omega⟩:Fin n)=k1:=by ext;dsimp [rk,k1];omega
   have hi2:(⟨2*n - 1 - rk1.1,by dsimp [rk1,rk];omega⟩:Fin n)=k:=by ext;dsimp [rk1,rk];omega
   have hc0:qo (y∘Equiv.swap k k1) rk=y k:=by
    simp only [qo,ab,↓reduceDIte,_2,hi1,_5]
   have hc1:qo (y∘Equiv.swap k k1) rk1=y k1:=by
    simp only [qo,aa,↓reduceDIte,_2,hi2,_4]
   have hb0:qI b rk=!(b k1):=by simp only [qI,ab,↓reduceDIte,hi1]
   have hb1:qI b rk1=!(b k):=by simp only [qI,aa,↓reduceDIte,hi2]
   simpa only [hc0,hc1,hb0,hb1] using af
  rw [n6];apply mul_left_cancel₀ hne;rw [ao,ap];let eB:=qJ (α:=Bool) k hk;rw [← eB.symm.sum_comp,_1]
  conv_rhs=>rw [← eB.symm.sum_comp,_1]
  simp_rw [_1];rw [zN]
  conv_rhs=>rw [zN]
  refine _E rfl fun b_rest _=>?_;have ai:∀ b1 b2,eB.symm (b1,b2,b_rest) k=b1:=fun b1 b2=>by simp [eB,qJ]
  have ac:∀ b1 b2,eB.symm (b1,b2,b_rest) k1=b2:=fun b1 b2=>by
   simp [eB,qJ,ag.symm,k1]
  simp_rw [ai,ac];have aq:∀ (g:Bool→Bool→qa),
    (∑ m1:Bool,∑ m2:Bool,g m1 m2)=∑ m1:Bool,∑ m2:Bool,g (!m2) (!m1):=by
   intro g;simp only [_0,_8,_9];ring
  conv_lhs=>arg 2;ext b1;arg 2;ext b2;rw [aq]
  rw [kk];refine _E rfl fun b1 _=>_E rfl fun b2 _ =>
   _E rfl fun m1 _=>_E rfl fun m2 _=>?_
  have ar:Function.update (Function.update (qI (eB.symm (m1,m2,b_rest))) rk (!b2)) rk1 (!b1) =
    Function.update (Function.update (qI (eB.symm (b1,b2,b_rest))) lk m1) lk1 m2:=by
   have ah:k.1 < n:=k.2;funext j
   by_cases h1:j=lk1
   ·
    subst h1;have ad:lk1≠rk:=fun h=>by have:=_Z Fin.val h;dsimp [lk1,lk,rk] at this;omega
    have ae:lk1≠rk1:=fun h=>by have:=_Z Fin.val h;dsimp [lk1,lk,rk1,rk] at this;omega
    rw [_6 ae,_6 ad,_7];simp [qI,lk1,lk,k1,hk,eB,qJ,ag.symm]
   ·
    by_cases h2:j=lk
    ·
     subst h2;have ad:lk≠rk:=fun h=>by have:=_Z Fin.val h;dsimp [lk,rk] at this;omega
     have ae:lk≠rk1:=fun h=>by have:=_Z Fin.val h;dsimp [lk,rk1,rk] at this;omega
     rw [_6 ae,_6 ad,_6 h1,_7];simp [qI,lk,ah,eB,qJ]
    ·
     rw [_6 h1,_6 h2]
     by_cases h3:j=rk1
     ·
      subst h3;rw [_7];have aa:¬ rk1.1 < n:=by dsimp [rk1,rk];omega
      have hi2:(⟨2*n - 1 - rk1.1,by dsimp [rk1,rk];omega⟩:Fin n)=k:=by ext;dsimp [rk1,rk];omega
      simp only [qI,aa,↓reduceDIte,hi2,ai]
     ·
      by_cases h4:j=rk
      ·
       subst h4;rw [_6 h3,_7];have ab:¬ rk.1 < n:=by dsimp [rk];omega
       have hi1:(⟨2*n - 1 - rk.1,by dsimp [rk];omega⟩:Fin n)=k1:=by ext;dsimp [rk,k1];omega
       simp only [qI,ab,↓reduceDIte,hi1,ac]
      ·
       rw [_6 h3,_6 h4];simp only [qI];split_ifs with hlt
       ·
        have hj1:(⟨j.1,hlt⟩:Fin n)≠k:=fun h=>h2 (_b (by
         have:=_Z Fin.val h;dsimp [lk] at this ⊢;exact this))
        have hj2:(⟨j.1,hlt⟩:Fin n)≠⟨k.1+1,hk⟩:=fun h=>h1 (_b (by
         have:=_Z Fin.val h;dsimp [lk1,lk] at this ⊢;exact this))
        simp [eB,qJ,hj1,hj2]
       ·
        have hj1:(⟨2*n - 1 - j.1,by omega⟩:Fin n)≠k:=fun h=>h3 (_b (by
         have:=_Z Fin.val h;dsimp [rk1,rk] at this ⊢;omega))
        have hj2:(⟨2*n - 1 - j.1,by omega⟩:Fin n)≠⟨k.1+1,hk⟩:=fun h=>h4 (_b (by
         have:=_Z Fin.val h;dsimp [rk] at this ⊢;omega))
        simp [eB,qJ,hj1,hj2]
  rw [ar,kZ]
lemma vf (n:ℕ) (σ:Equiv.Perm (Fin n)) (u v:Fin n→qa) (z:qa) :
  qs n (u∘σ) v z=qs n u v z:=by
 refine zp (fun u=>qs n u v z) (fun u k hk=>?_) σ u;let k1:Fin n:=⟨k.1+1,hk⟩
 suffices h:(fun x:Fin n→qa=>qs n (x∘Equiv.swap k k1) v z - qs n x v z) u=0 by
  exact n6.mp h
 apply qN (fun x:Fin n→qa=>qs n (x∘Equiv.swap k k1) v z - qs n x v z)
 ·
  intro x i;refine q1 ?_ ?_
  ·
   unfold qs;exact qK univ _ fun b _=>qK univ _ fun b' _ =>
    qK univ _ fun c _ =>
     qu
      (qC (fun t j=>Function.update x i t (Equiv.swap k k1 j)) (fun _=>qj v z)
       (fun j=>qm x i _) (fun j=>qe _) _ _ _ _)
      (qe _)
  ·
   unfold qs;exact qK univ _ fun b _=>qK univ _ fun b' _ =>
    qK univ _ fun c _ =>
     qu
      (qC (fun t=>Function.update x i t) (fun _=>qj v z)
       (fun j=>qm x i j) (fun j=>qe _) _ _ _ _)
      (qe _)
 ·
  intro f _;let x:Fin n→qa:=fun i=>((f i+1:ℕ):qa);have hne:q^2*x k1^2 - qi^2*x k^2≠0 :=
   sub_ne_zero.mpr (qk (f k1) (f k))
  have aa:Function.update (Function.update (fun _:Fin n=>false) k false) k1 false=fun _=>false:=by
   funext i;by_cases h1:i=k1 <;> by_cases h2:i=k <;> simp [h1,h2]
  have ab:Function.update (Function.update (fun _:Fin n=>true) k true) k1 true=fun _=>true:=by
   funext i;by_cases h1:i=k1 <;> by_cases h2:i=k <;> simp [h1,h2]
  rw [n6];apply mul_left_cancel₀ hne;unfold qs;simp_rw [_G];refine _E rfl fun b _=>_E rfl fun b' _=>_E rfl fun c _=>?_;have ac:=zV n (2*n+1) x (qj v z)
   (fun _=>false) (fun _=>false) (fun _=>true) (qr b b' c) k hk
  rw [za,kR,aa,ab] at ac;have ad:(q^2*x k1^2 - qi^2*x k^2) *
    qd n (2*n+1) (x∘Equiv.swap k k1) (qj v z)
     (fun _=>false) (fun _=>false) (fun _=>true) (qr b b' c) =
    (q^2*x k1^2 - qi^2*x k^2) *
    qd n (2*n+1) x (qj v z)
     (fun _=>false) (fun _=>false) (fun _=>true) (qr b b' c):=by
   linear_combination -ac
  linear_combination ad*qd 1 n (fun _=>z) v (fun _=>false) b (fun _=>c) (fun j=>!(b' j))
lemma vg (n:ℕ) (σ:Equiv.Perm (Fin n)) (u v:Fin n→qa) (z:qa) :
  qs n u (v∘σ) z=qs n u v z:=by
 refine zp (fun v=>qs n u v z) (fun v k hk=>?_) σ v;let k1:Fin n:=⟨k.1+1,hk⟩;have ah:k≠k1:=fun h=>by have:=_Z Fin.val h;dsimp [k1] at this;omega
 suffices h:(fun y:Fin n→qa=>qs n u (y∘Equiv.swap k k1) z - qs n u y z) v=0 by
  exact n6.mp h
 apply qN (fun y:Fin n→qa=>qs n u (y∘Equiv.swap k k1) z - qs n u y z)
 ·
  intro y i;refine q1 ?_ ?_
  ·
   unfold qs;refine qK univ _ fun b _=>qK univ _ fun b' _ =>
    qK univ _ fun c _=>qu ?_ ?_
   ·
    refine qC (fun _=>u) (fun t=>qj (Function.update y i t∘Equiv.swap k k1) z)
     (fun j=>qe _) (fun j=>?_) _ _ _ _
    dsimp only [qj,_2];split_ifs
    · exact qm y i _
    · exact qe z
    · exact qm y i _
   ·
    exact qC (fun _=>fun _=>z) (fun t j=>Function.update y i t (Equiv.swap k k1 j))
     (fun _=>qe z) (fun j=>qm y i _) _ _ _ _
  ·
   unfold qs;refine qK univ _ fun b _=>qK univ _ fun b' _ =>
    qK univ _ fun c _=>qu ?_ ?_
   ·
    refine qC (fun _=>u) (fun t=>qj (Function.update y i t) z)
     (fun j=>qe _) (fun j=>?_) _ _ _ _
    dsimp only [qj];split_ifs
    · exact qm y i _
    · exact qe z
    · exact qm y i _
   ·
    exact qC (fun _=>fun _=>z) (fun t=>Function.update y i t)
     (fun _=>qe z) (fun j=>qm y i j) _ _ _ _
 ·
  intro f _;let y:Fin n→qa:=fun i=>((f i+1:ℕ):qa);have hne:q^2*y k^2 - qi^2*y k1^2≠0 :=
   sub_ne_zero.mpr (qk (f k) (f k1))
  let lk:Fin (2*n+1):=⟨k.1,by omega⟩
  have hlk:lk.1+1 < 2*n+1:=by simp [lk];omega
  let lk1:Fin (2*n+1):=⟨lk.1+1,hlk⟩;let rk:Fin (2*n+1):=⟨2*n - 1 - k.1,by omega⟩
  have hrk:rk.1+1 < 2*n+1:=by simp [rk];omega
  let rk1:Fin (2*n+1):=⟨rk.1+1,hrk⟩;have ai:Function.update (Function.update (fun _:Fin (2*n+1)=>false) lk false) lk1 false=fun _=>false:=by
   funext j;by_cases h1:j=lk1 <;> by_cases h2:j=lk <;> simp [h1,h2]
  have aj:Function.update (Function.update (fun _:Fin (2*n+1)=>false) rk false) rk1 false=fun _=>false:=by
   funext j;by_cases h1:j=rk1 <;> by_cases h2:j=rk <;> simp [h1,h2]
  have ag:qj (y∘Equiv.swap k k1) z∘Equiv.swap rk rk1 =
    qj y z∘Equiv.swap lk lk1:=by
   have am:k.1 < n:=k.2;funext j;simp only [_2]
   by_cases h1:j=lk
   ·
    subst h1;have an:lk≠rk:=fun h=>by have:=_Z Fin.val h;dsimp [lk,rk] at this;omega
    have ao:lk≠rk1:=fun h=>by have:=_Z Fin.val h;dsimp [lk,rk1,rk] at this;omega
    rw [_3 an ao,_4];simp [qj,lk,lk1,k1,hk,am]
   ·
    by_cases h2:j=lk1
    ·
     subst h2;have an:lk1≠rk:=fun h=>by have:=_Z Fin.val h;dsimp [lk1,lk,rk] at this;omega
     have ao:lk1≠rk1:=fun h=>by have:=_Z Fin.val h;dsimp [lk1,lk,rk1,rk] at this;omega
     rw [_3 an ao,_5];simp [qj,lk,lk1,k1,hk,am]
    ·
     rw [_3 h1 h2]
     by_cases h3:j=rk
     ·
      subst h3;rw [_4];have ab:¬ rk.1 < n∧rk.1≠n:=by dsimp [rk];omega
      have aa:¬ rk1.1 < n∧rk1.1≠n:=by dsimp [rk1,rk];omega
      simp only [qj,ab.1,ab.2,aa.1,aa.2,↓reduceDIte,_2];have hi1:(⟨2*n - rk1.1,by dsimp [rk1,rk];omega⟩:Fin n)=k:=by ext;dsimp [rk1,rk];omega
      have hi2:(⟨2*n - rk.1,by dsimp [rk];omega⟩:Fin n)=k1:=by ext;dsimp [rk,k1];omega
      rw [hi1,hi2,_4]
     ·
      by_cases h4:j=rk1
      ·
       subst h4;rw [_5];have ab:¬ rk.1 < n∧rk.1≠n:=by dsimp [rk];omega
       have aa:¬ rk1.1 < n∧rk1.1≠n:=by dsimp [rk1,rk];omega
       simp only [qj,ab.1,ab.2,aa.1,aa.2,↓reduceDIte,_2];have hi1:(⟨2*n - rk.1,by dsimp [rk];omega⟩:Fin n)=k1:=by ext;dsimp [rk,k1];omega
       have hi2:(⟨2*n - rk1.1,by dsimp [rk1,rk];omega⟩:Fin n)=k:=by ext;dsimp [rk1,rk];omega
       rw [hi1,hi2,_5]
      ·
       rw [_3 h3 h4];simp only [qj];split_ifs with hlt heq
       ·
        have hj1:(⟨j.1,hlt⟩:Fin n)≠k:=fun h=>h1 (_b (by
         have:=_Z Fin.val h;dsimp [lk] at this ⊢;exact this))
        have hj2:(⟨j.1,hlt⟩:Fin n)≠k1:=fun h=>h2 (_b (by
         have:=_Z Fin.val h;dsimp [k1,lk1,lk] at this ⊢;exact this))
        simp [_2,_3 hj1 hj2]
       · rfl
       ·
        have hj1:(⟨2*n - j.1,by omega⟩:Fin n)≠k:=fun h=>h4 (_b (by
         have:=_Z Fin.val h;dsimp [rk1,rk] at this ⊢;omega))
        have hj2:(⟨2*n - j.1,by omega⟩:Fin n)≠k1:=fun h=>h3 (_b (by
         have:=_Z Fin.val h;dsimp [k1,rk] at this ⊢;omega))
        simp [_2,_3 hj1 hj2]
  let eB:=qJ (α:=Bool) k hk;have ad:∀ b1 b2 rest,eB.symm (b1,b2,rest) k=b1:=fun b1 b2 rest=>by simp [eB,qJ]
  have ac:∀ b1 b2 rest,eB.symm (b1,b2,rest) k1=b2:=fun b1 b2 rest=>by
   simp [eB,qJ,ah.symm,k1]
  have ap:(q^2*y k^2 - qi^2*y k1^2)*qs n u y z =
    ∑ b:Fin n→Bool,∑ b':Fin n→Bool,∑ c:Bool,∑ m1:Bool,∑ m2:Bool,
     qd n (2*n+1) u (qj y z∘Equiv.swap lk lk1)
      (fun _=>false) (fun _=>false) (fun _=>true) (qr b b' c) *
     (qd 1 n (fun _=>z) (y∘Equiv.swap k k1) (fun _=>false) b (fun _=>c)
      (Function.update (Function.update (fun j=>!(b' j)) k m1) k1 m2) *
     q9 (y k1) (y k) m1 m2 (!(b' k)) (!(b' k1))):=by
   have az:(q^2*y k^2 - qi^2*y k1^2)*qs n u y z =
     ∑ b':Fin n→Bool,∑ c:Bool,∑ b:Fin n→Bool,∑ m1:Bool,∑ m2:Bool,
      qd n (2*n+1) u (qj y z∘Equiv.swap lk lk1)
       (fun _=>false) (fun _=>false) (fun _=>true)
       (Function.update (Function.update (qr b b' c) lk m1) lk1 m2) *
      q9 (y k1) (y k) m1 m2 (b k) (b k1) *
      qd 1 n (fun _=>z) y (fun _=>false) b (fun _=>c) (fun j=>!(b' j)):=by
    unfold qs;simp_rw [_G]
    conv_lhs=>rw [_H]
    conv_lhs=>arg 2;ext b';rw [_H]
    refine _E rfl fun b' _=>_E rfl fun c _=>?_;refine _E rfl fun b _=>?_;have ae:=zA n (2*n+1) u (qj y z)
     (fun _=>false) (fun _=>false) (fun _=>true) (qr b b' c) lk hlk
    have ak:(⟨lk.1+1,hlk⟩:Fin (2*n+1))=lk1:=rfl;simp only [ak] at ae;rw [za,ai] at ae;have hc0:qj y z lk=y k:=by simp [qj,lk,show k.1 < n from k.2]
    have hc1:qj y z lk1=y k1:=by simp [qj,lk1,lk,k1,hk]
    have hb0:qr b b' c lk=b k:=by simp [qr,lk,show k.1 < n from k.2]
    have hb1:qr b b' c lk1=b k1:=by simp [qr,lk1,lk,k1,hk]
    simp only [hc0,hc1,hb0,hb1] at ae;rw [← mul_assoc,ae,_N];refine _E rfl fun m1 _=>?_;rw [_N]
   rw [az]
   conv_rhs=>rw [_H]
   conv_rhs=>arg 2;ext b';rw [_H]
   refine _E rfl fun b' _=>_E rfl fun c _=>?_;rw [← eB.symm.sum_comp,_1]
   conv_rhs=>rw [← eB.symm.sum_comp,_1]
   simp_rw [_1];rw [zN]
   conv_rhs=>rw [zN]
   refine _E rfl fun b_rest _=>?_;simp_rw [ad,ac];have aq:∀ b1 b2 m1 m2,
     Function.update (Function.update (qr (eB.symm (b1,b2,b_rest)) b' c) lk m1) lk1 m2 =
     qr (eB.symm (m1,m2,b_rest)) b' c:=by
    intro b1 b2 m1 m2;funext j
    by_cases h1:j=lk1
    ·
     subst h1;rw [_7];simp [qr,lk1,lk,k1,hk,ac]
    ·
     by_cases h2:j=lk
     ·
      subst h2;rw [_6 h1,_7];simp [qr,lk,show k.1 < n from k.2,ad]
     ·
      rw [_6 h1,_6 h2];simp only [qr];split_ifs with hlt heq
      ·
       have hj1:(⟨j.1,hlt⟩:Fin n)≠k:=fun h=>h2 (_b (by
        have:=_Z Fin.val h;dsimp [lk] at this ⊢;exact this))
       have hj2:(⟨j.1,hlt⟩:Fin n)≠⟨k.1+1,hk⟩:=fun h=>h1 (_b (by
        have:=_Z Fin.val h;dsimp [lk1,lk] at this ⊢;exact this))
       simp [eB,qJ,hj1,hj2]
      · rfl
      · rfl
   simp_rw [aq];rw [kk];refine _E rfl fun m1 _=>_E rfl fun m2 _=>?_;have ar:∀ b1 b2,
     eB.symm (b1,b2,b_rest) =
     Function.update (Function.update (eB.symm (m1,m2,b_rest)) k b1) k1 b2:=by
    intro b1 b2;funext j
    by_cases h1:j=k1
    · subst h1;simp [ac]
    ·
     by_cases h2:j=k
     · subst h2;simp [ad,h1]
     · simp [eB,qJ,h1,h2,k1]
   have af:=zA 1 n (fun _=>z) y
    (fun _=>false) (eB.symm (m1,m2,b_rest)) (fun _=>c) (fun j=>!(b' j)) k hk
   have as:(⟨k.1+1,hk⟩:Fin n)=k1:=rfl;simp only [as,ad,ac] at af
   calc
    (∑ b1:Bool,∑ b2:Bool,
      qd n (2*n+1) u (qj y z∘Equiv.swap lk lk1)
       (fun _=>false) (fun _=>false) (fun _=>true)
       (qr (eB.symm (m1,m2,b_rest)) b' c) *
      q9 (y k1) (y k) m1 m2 b1 b2 *
      qd 1 n (fun _=>z) y (fun _=>false) (eB.symm (b1,b2,b_rest))
       (fun _=>c) (fun j=>!(b' j)))
     = qd n (2*n+1) u (qj y z∘Equiv.swap lk lk1)
       (fun _=>false) (fun _=>false) (fun _=>true)
       (qr (eB.symm (m1,m2,b_rest)) b' c) *
      (∑ b1:Bool,∑ b2:Bool,
       q9 (y k1) (y k) m1 m2 b1 b2 *
       qd 1 n (fun _=>z) y (fun _=>false)
        (Function.update (Function.update (eB.symm (m1,m2,b_rest)) k b1) k1 b2)
        (fun _=>c) (fun j=>!(b' j))):=by
       rw [_G];refine _E rfl fun b1 _=>?_
       rw [_G];refine _E rfl fun b2 _=>?_
       rw [← ar b1 b2];ring
    _ = _:=by
       rw [af,_G]
       refine _E rfl fun b1 _=>?_
       rw [_G]
  have au:(q^2*y k^2 - qi^2*y k1^2)*qs n u (y∘Equiv.swap k k1) z =
    ∑ b:Fin n→Bool,∑ b':Fin n→Bool,∑ c:Bool,∑ m1:Bool,∑ m2:Bool,
     qd n (2*n+1) u (qj y z∘Equiv.swap lk lk1)
      (fun _=>false) (fun _=>false) (fun _=>true)
      (Function.update (Function.update (qr b b' c) rk m1) rk1 m2) *
     q9 (y k1) (y k) m1 m2 (b' k1) (b' k) *
     qd 1 n (fun _=>z) (y∘Equiv.swap k k1) (fun _=>false) b (fun _=>c) (fun j=>!(b' j)):=by
   unfold qs;simp_rw [_G];refine _E rfl fun b _=>_E rfl fun b' _=>_E rfl fun c _=>?_;have ae:=zA n (2*n+1) u (qj (y∘Equiv.swap k k1) z)
    (fun _=>false) (fun _=>false) (fun _=>true) (qr b b' c) rk hrk
   have al:(⟨rk.1+1,hrk⟩:Fin (2*n+1))=rk1:=rfl;simp only [al] at ae;rw [za,aj,ag] at ae;have ab:¬ rk.1 < n∧rk.1≠n:=by dsimp [rk];omega
   have aa:¬ rk1.1 < n∧rk1.1≠n:=by dsimp [rk1,rk];omega
   have hi1:(⟨2*n - rk.1,by dsimp [rk];omega⟩:Fin n)=k1:=by ext;dsimp [rk,k1];omega
   have hi2:(⟨2*n - rk1.1,by dsimp [rk1,rk];omega⟩:Fin n)=k:=by ext;dsimp [rk1,rk];omega
   have hc0:qj (y∘Equiv.swap k k1) z rk=y k:=by
    simp only [qj,ab.1,ab.2,↓reduceDIte,_2,hi1,_5]
   have hc1:qj (y∘Equiv.swap k k1) z rk1=y k1:=by
    simp only [qj,aa.1,aa.2,↓reduceDIte,_2,hi2,_4]
   have hb0:qr b b' c rk=b' k1:=by simp only [qr,ab.1,ab.2,↓reduceDIte,hi1]
   have hb1:qr b b' c rk1=b' k:=by simp only [qr,aa.1,aa.2,↓reduceDIte,hi2]
   simp only [hc0,hc1,hb0,hb1] at ae;rw [← mul_assoc,ae,_N];refine _E rfl fun m1 _=>?_;rw [_N]
  rw [n6];apply mul_left_cancel₀ hne;rw [ap,au];refine _E rfl fun b _=>?_;rw [_H]
  conv_rhs=>rw [_H]
  refine _E rfl fun c _=>?_;rw [← eB.symm.sum_comp,_1]
  conv_rhs=>rw [← eB.symm.sum_comp,_1]
  simp_rw [_1];rw [zN]
  conv_rhs=>rw [zN]
  refine _E rfl fun p_rest _=>?_;simp_rw [ad,ac];have av:∀ (g:Bool→Bool→qa),
    (∑ m1:Bool,∑ m2:Bool,g m1 m2)=∑ m1:Bool,∑ m2:Bool,g (!m1) (!m2):=by
   intro g;simp only [_0,_8,_9];ring
  have aw:∀ (g:Bool→Bool→qa),
    (∑ m1:Bool,∑ m2:Bool,g m1 m2)=∑ m1:Bool,∑ m2:Bool,g m2 m1:=by
   intro g;simp only [_0];ring
  conv_lhs=>arg 2;ext p1;arg 2;ext p2;rw [aw]
  conv_rhs=>arg 2;ext p1;arg 2;ext p2;rw [av]
  rw [kk];refine _E rfl fun p1 _=>_E rfl fun p2 _ =>
   _E rfl fun m1 _=>_E rfl fun m2 _=>?_
  have ax:Function.update (Function.update (qr b (eB.symm (m1,m2,p_rest)) c) rk p2) rk1 p1 =
    qr b (eB.symm (p1,p2,p_rest)) c:=by
   funext j
   by_cases h1:j=rk1
   ·
    subst h1;rw [_7];have aa:¬ rk1.1 < n∧rk1.1≠n:=by dsimp [rk1,rk];omega
    have hi2:(⟨2*n - rk1.1,by dsimp [rk1,rk];omega⟩:Fin n)=k:=by ext;dsimp [rk1,rk];omega
    simp only [qr,aa.1,aa.2,↓reduceDIte,hi2,ad]
   ·
    by_cases h2:j=rk
    ·
     subst h2;rw [_6 h1,_7];have ab:¬ rk.1 < n∧rk.1≠n:=by dsimp [rk];omega
     have hi1:(⟨2*n - rk.1,by dsimp [rk];omega⟩:Fin n)=k1:=by ext;dsimp [rk,k1];omega
     simp only [qr,ab.1,ab.2,↓reduceDIte,hi1,ac]
    ·
     rw [_6 h1,_6 h2];simp only [qr];split_ifs with hlt heq
     · rfl
     · rfl
     ·
      have hj1:(⟨2*n - j.1,by omega⟩:Fin n)≠k:=fun h=>h1 (_b (by
       have:=_Z Fin.val h;dsimp [rk1,rk] at this ⊢;omega))
      have hj2:(⟨2*n - j.1,by omega⟩:Fin n)≠⟨k.1+1,hk⟩:=fun h=>h2 (_b (by
       have:=_Z Fin.val h;dsimp [rk] at this ⊢;omega))
      simp [eB,qJ,hj1,hj2]
  have ay:Function.update (Function.update (fun j=>!(eB.symm (p1,p2,p_rest) j)) k (!m1)) k1 (!m2) =
    fun j=>!(eB.symm (m1,m2,p_rest) j):=by
   funext j
   by_cases h1:j=k1
   · subst h1;simp [ac]
   ·
    by_cases h2:j=k
    · subst h2;simp [ad,h1]
    · simp [eB,qJ,h1,h2,k1]
  rw [ax,ay,kZ];ring
lemma qv (R C:ℕ) (u:Fin (R+1)→qa) (v:Fin C→qa)
  (L R_bd:Fin (R+1)→Bool) (T B_bd:Fin C→Bool) :
  qd (R+1) C u v L T R_bd B_bd =
  ∑ m:Fin C→Bool,
   qd 1 C (fun _=>u 0) v (fun _=>L 0) T (fun _=>R_bd 0) m *
   qd R C (u∘Fin.succ) v (L∘Fin.succ) m (R_bd∘Fin.succ) B_bd:=by
 conv_lhs=>unfold qd
 let eH:(Fin (R+1)→Fin (C+1)→Bool) ≃
   (Fin (C+1)→Bool)×(Fin R→Fin (C+1)→Bool) :=
  {toFun:=fun H=>(H 0,fun i=>H i.succ)
   invFun:=fun p i=>Fin.cases p.1 p.2 i
   left_inv:=fun H=>by funext i;refine Fin.cases rfl (fun _=>rfl) i
   right_inv:=fun ⟨h0,hR⟩=>rfl }
 let eV:(Fin (R+2)→Fin C→Bool) ≃
   (Fin C→Bool)×(Fin C→Bool)×(Fin R→Fin C→Bool) :=
  {toFun:=fun V=>(V 0,V 1,fun i=>V i.succ.succ)
   invFun:=fun p i=>Fin.cases p.1 (fun j=>Fin.cases p.2.1 p.2.2 j) i
   left_inv:=fun V=>by
    funext i;refine Fin.cases rfl (fun j=>Fin.cases rfl (fun _=>rfl) j) i
   right_inv:=fun ⟨v0,v1,vR⟩=>rfl }
 rw [← eH.symm.sum_comp,_1]
 conv_lhs=>arg 2;ext h0;arg 2;ext hR;rw [← eV.symm.sum_comp,_1]
 simp_rw [_1];have ab:∀ m:Fin C→Bool,
   qd 1 C (fun _=>u 0) v (fun _=>L 0) T (fun _=>R_bd 0) m =
   ∑ h0:Fin (C+1)→Bool,
    if h0 0=L 0∧h0 (Fin.last C)=R_bd 0 then
     ∏ j:Fin C,wtV (u 0) (v j) (h0 j.castSucc) (T j) (h0 j.succ) (m j)
    else 0:=by
  intro m;unfold qd;let eH1:(Fin 1→Fin (C+1)→Bool) ≃ (Fin (C+1)→Bool) :=
   {toFun:=fun H=>H 0,invFun:=fun h _=>h
    left_inv:=fun H=>by funext i;fin_cases i;rfl
    right_inv:=fun _=>rfl }
  let eV1:(Fin 2→Fin C→Bool) ≃ (Fin C→Bool)×(Fin C→Bool) :=
   {toFun:=fun V=>(V 0,V 1)
    invFun:=fun p i=>Fin.cases p.1 (fun _=>p.2) i
    left_inv:=fun V=>by funext i;fin_cases i <;> rfl
    right_inv:=fun ⟨_,_⟩=>rfl }
  rw [← eH1.symm.sum_comp];refine _E rfl fun h0 _=>?_;rw [← eV1.symm.sum_comp,_1];have aa:∀ v0 v1:Fin C→Bool,
    qQ (fun _:Fin 1=>L 0) (fun _:Fin 1=>R_bd 0) T m
     (eH1.symm h0) (eV1.symm (v0,v1)) ↔
    (h0 0=L 0∧h0 (Fin.last C)=R_bd 0)∧v0=T∧v1=m:=by
   intro v0 v1;unfold qQ
   constructor
   ·
    rintro ⟨hL,hR,hT,hB⟩
    exact ⟨⟨hL 0,hR 0⟩,funext hT,funext hB⟩
   ·
    rintro ⟨⟨hL,hR⟩,rfl,rfl⟩
    exact ⟨fun i=>by fin_cases i;exact hL,fun i=>by fin_cases i;exact hR,
     fun _=>rfl,fun _=>rfl⟩
  simp_rw [aa]
  by_cases hc:h0 0=L 0∧h0 (Fin.last C)=R_bd 0
  ·
   simp only [hc,true_and,↓reduceIte];rw [sum_eq_single T]
   ·
    rw [sum_eq_single m]
    · simp [q6,eH1,eV1]
    · intro v1 _ hne;simp [hne]
    · intro h;exact absurd (_F m) h
   · intro v0 _ hne;refine _K fun v1 _=>by simp [hne]
   · intro h;exact absurd (_F T) h
  · simp only [hc,false_and,↓reduceIte,sum_const_zero]
 have ac:(∑ m:Fin C→Bool,
    qd 1 C (fun _=>u 0) v (fun _=>L 0) T (fun _=>R_bd 0) m *
    qd R C (u∘Fin.succ) v (L∘Fin.succ) m (R_bd∘Fin.succ) B_bd) =
   ∑ h0:Fin (C+1)→Bool,∑ hR:Fin R→Fin (C+1)→Bool,
   ∑ v1:Fin C→Bool,∑ vR:Fin R→Fin C→Bool,
    if (h0 0=L 0∧h0 (Fin.last C)=R_bd 0) ∧
      qQ (L∘Fin.succ) (R_bd∘Fin.succ) v1 B_bd hR
       (fun i=>Fin.cases v1 vR i) then
     (∏ j:Fin C,wtV (u 0) (v j) (h0 j.castSucc) (T j) (h0 j.succ) (v1 j)) *
     q6 (u∘Fin.succ) v hR (fun i=>Fin.cases v1 vR i)
    else 0:=by
  simp_rw [ab];let eVR:(Fin (R+1)→Fin C→Bool) ≃ (Fin C→Bool)×(Fin R→Fin C→Bool) :=
   {toFun:=fun V=>(V 0,fun i=>V i.succ)
    invFun:=fun p i=>Fin.cases p.1 p.2 i
    left_inv:=fun V=>by funext i;refine Fin.cases rfl (fun _=>rfl) i
    right_inv:=fun ⟨_,_⟩=>rfl }
  have hZ2:∀ v1:Fin C→Bool,
    qd R C (u∘Fin.succ) v (L∘Fin.succ) v1 (R_bd∘Fin.succ) B_bd =
    ∑ hR:Fin R→Fin (C+1)→Bool,∑ vR:Fin R→Fin C→Bool,
     if qQ (L∘Fin.succ) (R_bd∘Fin.succ) v1 B_bd hR (fun i=>Fin.cases v1 vR i) then
      q6 (u∘Fin.succ) v hR (fun i=>Fin.cases v1 vR i)
     else 0:=by
   intro v1;unfold qd;refine _E rfl fun hR _=>?_;rw [← eVR.symm.sum_comp,_1];rw [sum_eq_single v1]
   · rfl
   ·
    intro w _ hne;refine _K fun vR _=>?_;rw [y3];intro hgm;exact hne (funext fun j=>hgm.2.2.1 j)
   · intro h;exact absurd (_F v1) h
  simp_rw [hZ2,_N,_G];rw [_H];refine _E rfl fun h0 _=>?_;rw [_H];refine _E rfl fun hR _=>?_;refine _E rfl fun v1 _=>_E rfl fun vR _=>?_
  by_cases h1:h0 0=L 0∧h0 (Fin.last C)=R_bd 0 <;>
  by_cases h2:qQ (L∘Fin.succ) (R_bd∘Fin.succ) v1 B_bd hR (fun i=>Fin.cases v1 vR i) <;>
  simp [h1,h2]
 rw [ac];refine _E rfl fun h0 _=>_E rfl fun hR _=>?_;rw [sum_eq_single T]
 ·
  refine _E rfl fun v1 _=>_E rfl fun vR _=>?_;have hgm:qQ L R_bd T B_bd (eH.symm (h0,hR)) (eV.symm (T,v1,vR)) ↔
    (h0 0=L 0∧h0 (Fin.last C)=R_bd 0) ∧
    qQ (L∘Fin.succ) (R_bd∘Fin.succ) v1 B_bd hR (fun i=>Fin.cases v1 vR i):=by
   unfold qQ
   constructor
   ·
    rintro ⟨hL,hR',_,hB⟩
    refine ⟨⟨hL 0,hR' 0⟩,fun i=>hL i.succ,fun i=>hR' i.succ,fun _=>rfl,fun j=>?_⟩
    simpa [eV,Fin.last] using hB j
   ·
    rintro ⟨⟨hL0,hR0⟩,hLs,hRs,_,hB⟩
    refine ⟨fun i=>Fin.cases hL0 hLs i,fun i=>Fin.cases hR0 hRs i,fun _=>rfl,fun j=>?_⟩
    simpa [eV,Fin.last] using hB j
  by_cases hc:qQ L R_bd T B_bd (eH.symm (h0,hR)) (eV.symm (T,v1,vR))
  ·
   rw [y2 hc,y2 (hgm.mp hc)];unfold q6;rw [_h];rfl
  · rw [y3 hc,y3 (mt hgm.mpr hc)]
 ·
  intro v0 _ hne;refine _K fun v1 _=>_K fun vR _=>?_;rw [y3];intro hgm;exact hne (funext fun j=>hgm.2.2.1 j)
 · intro h;exact absurd (_F T) h
lemma qX (R C:ℕ) (u:Fin R→qa) (v:Fin (C+1)→qa)
  (L R_bd:Fin R→Bool) (T B_bd:Fin (C+1)→Bool) :
  qd R (C+1) u v L T R_bd B_bd =
  ∑ m:Fin R→Bool,
   qd R 1 u (fun _=>v 0) L (fun _=>T 0) m (fun _=>B_bd 0) *
   qd R C u (v∘Fin.succ) m (T∘Fin.succ) R_bd (B_bd∘Fin.succ):=by
 have aa:∀ (R' C':ℕ) (u':Fin R'→qa) (v':Fin C'→qa)
   (L':Fin R'→Bool) (T':Fin C'→Bool) (R'_bd:Fin R'→Bool) (B'_bd:Fin C'→Bool),
   qd R' C' u' v' L' T' R'_bd B'_bd =
   qd C' R' v' (u'∘Fin.rev) B'_bd (fun i=>!(L' i.rev)) T' (fun i=>!(R'_bd i.rev)):=by
  intro R' C' u' v' L' T' R'_bd B'_bd;rw [zo,zo,zo];congr 1 <;> (try funext i;simp [_2,_o])
 rw [aa R (C+1) u v L T R_bd B_bd,qv];let eM:(Fin R→Bool) ≃ (Fin R→Bool) :=
  {toFun:=fun m i=>!(m i.rev)
   invFun:=fun m i=>!(m i.rev)
   left_inv:=fun m=>by funext i;simp
   right_inv:=fun m=>by funext i;simp }
 rw [← eM.sum_comp];refine _E rfl fun m _=>?_;rw [aa R 1 u (fun _=>v 0) L (fun _=>T 0) m (fun _=>B_bd 0),
   aa R C u (v∘Fin.succ) m (T∘Fin.succ) R_bd (B_bd∘Fin.succ)]
 rfl
lemma qB (R C:ℕ) (u:Fin R→qa) (v:Fin (C+1)→qa)
  (L R_bd:Fin R→Bool) (T B_bd:Fin (C+1)→Bool) :
  qd R (C+1) u v L T R_bd B_bd =
  ∑ m:Fin R→Bool,
   qd R C u (v∘Fin.castSucc) L (T∘Fin.castSucc) m (B_bd∘Fin.castSucc) *
   qd R 1 u (fun _=>v (Fin.last C)) m (fun _=>T (Fin.last C)) R_bd (fun _=>B_bd (Fin.last C)):=by
 rw [zo,qv];refine _E rfl fun m _=>?_;rw [zo R C u (v∘Fin.castSucc) L (T∘Fin.castSucc) m (B_bd∘Fin.castSucc),
   zo R 1 u (fun _=>v (Fin.last C)) m (fun _=>T (Fin.last C)) R_bd (fun _=>B_bd (Fin.last C)),
   mul_comm]
 congr 1
 ·
  congr 1
  · funext j;simp only [_2];congr 1;ext;simp [_c]
  · funext j;simp only [_2];congr 2;ext;simp [_c]
  · funext j;simp only [_2];congr 2;ext;simp [_c]
lemma zs (u:Fin 1→qa) (v:Fin 0→qa)
  (L R_bd:Fin 1→Bool) (T B_bd:Fin 0→Bool) :
  qd 1 0 u v L T R_bd B_bd=if L 0=R_bd 0 then 1 else 0:=by
 unfold qd;let eH:(Fin 1→Fin 1→Bool) ≃ Bool :=
  {toFun:=fun H=>H 0 0,invFun:=fun b _ _=>b
   left_inv:=fun H=>by funext i j;fin_cases i;fin_cases j;rfl
   right_inv:=fun _=>rfl }
 rw [← eH.symm.sum_comp];have hV:Fintype.card (Fin 2→Fin 0→Bool)=1:=by simp
 have aa:∀ V:Fin 2→Fin 0→Bool,V=fun _ j=>Fin.elim0 j:=by
  intro V;funext i j;exact Fin.elim0 j
 simp_rw [Fintype.sum_eq_single (fun _ j=>Fin.elim0 j) (fun V hne=>absurd (aa V) hne)];simp only [qQ,q6,univ_eq_empty,prod_empty,prod_const_one,
  Fin.forall_fin_one,Fin.forall_fin_zero_pi,Fin.isEmpty',IsEmpty.forall_iff,and_true,eH,
  Equiv.coe_fn_symm_mk]
 by_cases h:L 0=R_bd 0
 ·
  rw [y2 h,sum_eq_single (L 0)]
  · simp [h]
  · intro b _ hne;simp [hne]
  · intro hm;exact absurd (_F _) hm
 ·
  rw [y3 h];refine _K fun b _=>?_;rw [y3];rintro ⟨rfl,h2⟩;exact h h2
lemma q8 (u v:Fin 1→qa) (L T R_bd B_bd:Fin 1→Bool) :
  qd 1 1 u v L T R_bd B_bd=wtV (u 0) (v 0) (L 0) (T 0) (R_bd 0) (B_bd 0):=by
 unfold qd;let eH:(Fin 1→Fin 2→Bool) ≃ Bool×Bool :=
  {toFun:=fun H=>(H 0 0,H 0 1)
   invFun:=fun p _ j=>Fin.cases p.1 (fun _=>p.2) j
   left_inv:=fun H=>by funext i j;fin_cases i;fin_cases j <;> rfl
   right_inv:=fun ⟨_,_⟩=>rfl }
 let eV:(Fin 2→Fin 1→Bool) ≃ Bool×Bool :=
  {toFun:=fun V=>(V 0 0,V 1 0)
   invFun:=fun p i _=>Fin.cases p.1 (fun _=>p.2) i
   left_inv:=fun V=>by funext i j;fin_cases i <;> fin_cases j <;> rfl
   right_inv:=fun ⟨_,_⟩=>rfl }
 rw [← eH.symm.sum_comp,_1];simp_rw [← eV.symm.sum_comp,_1];rw [sum_eq_single (L 0)]
 ·
  rw [sum_eq_single (R_bd 0)]
  ·
   rw [sum_eq_single (T 0)]
   ·
    rw [sum_eq_single (B_bd 0)]
    ·
     have hgm:qQ L R_bd T B_bd (eH.symm (L 0,R_bd 0)) (eV.symm (T 0,B_bd 0)) :=
      ⟨fun i=>by fin_cases i;rfl,fun i=>by fin_cases i;rfl,
       fun j=>by fin_cases j;rfl,fun j=>by fin_cases j;rfl⟩
     rw [y2 hgm];simp [q6,eH,eV]
    · intro b _ hne;rw [y3];intro hgm;exact hne (hgm.2.2.2 0)
    · intro h;exact absurd (_F _) h
   ·
    intro t _ hne;refine _K fun b _=>?_;rw [y3];intro hgm;exact hne (hgm.2.2.1 0)
   · intro h;exact absurd (_F _) h
  ·
   intro r _ hne;refine _K fun t _=>_K fun b _=>?_;rw [y3];intro hgm;exact hne (hgm.2.1 0)
  · intro h;exact absurd (_F _) h
 ·
  intro l _ hne;refine _K fun r _=>_K fun t _ =>
   _K fun b _=>?_
  rw [y3];intro hgm;exact hne (hgm.1 0)
 · intro h;exact absurd (_F _) h
lemma zm (C:ℕ) (a:qa) (v:Fin (C+1)→qa)
  (l r:Bool) (T B_bd:Fin (C+1)→Bool) :
  qd 1 (C+1) (fun _=>a) v (fun _=>l) T (fun _=>r) B_bd =
  ∑ m:Bool,
   wtV a (v 0) l (T 0) m (B_bd 0) *
   qd 1 C (fun _=>a) (v∘Fin.succ) (fun _=>m) (T∘Fin.succ) (fun _=>r) (B_bd∘Fin.succ):=by
 rw [qX];let e1:(Fin 1→Bool) ≃ Bool :=
  {toFun:=fun f=>f 0,invFun:=fun b _=>b
   left_inv:=fun f=>by funext i;fin_cases i;rfl
   right_inv:=fun _=>rfl }
 rw [← e1.symm.sum_comp];refine _E rfl fun m _=>?_;rw [q8];rfl
@[simp] private lemma const_comp {α β γ:Type*} (c:γ) (f:α→β) :
  (fun _:β=>c)∘f=fun _:α=>c:=rfl
lemma zj (u:Fin 0→qa) (v:Fin 1→qa)
  (L R_bd:Fin 0→Bool) (T B_bd:Fin 1→Bool) :
  qd 0 1 u v L T R_bd B_bd=if T 0=B_bd 0 then 1 else 0:=by
 rw [zo,zs];have aa:((!T (0:Fin 1).rev)=(!B_bd (0:Fin 1).rev))↔(T 0=B_bd 0):=by
  simp [Fin.rev_zero]
 simpa only [aa]
lemma zi (C:ℕ) (a:qa) (v:Fin C→qa) (B_bd:Fin C→Bool) :
  qd 1 C (fun _=>a) v (fun _=>false) (fun _=>false) (fun _=>false) B_bd =
  if B_bd=fun _=>false then ∏ j:Fin C,wtA a (v j) else 0:=by
 induction C with
 | zero =>
  rw [zs];simp [Subsingleton.elim B_bd (fun _=>false)]
 | succ C ih =>
  rw [zm,_0]
  cases hb:B_bd 0
  ·
   simp only [wtV,x5,x6,const_comp,ih]
   by_cases hrest:(B_bd∘Fin.succ)=fun _=>false
   ·
    have aa:B_bd=fun _=>false:=by
     funext j;refine Fin.cases hb (fun j'=>congrFun hrest j') j
    rw [y2 aa,_h];simp [hrest]
   ·
    have aa:B_bd≠fun _=>false:=fun h=>hrest (by funext j;exact congrFun h j.succ)
    rw [y3 aa];simp [hrest]
  ·
   have aa:B_bd≠fun _=>false:=fun h=>by
    have:=congrFun h 0;rw [hb] at this;exact Bool.noConfusion this
   rw [y3 aa];have ab:∀ b:Fin C→Bool,
     qd 1 C (fun _=>a) (v∘Fin.succ) (fun _=>true) (fun _=>false) (fun _=>false) b=0:=by
    clear ih hb aa B_bd
    induction C with
    | zero=>intro b;rw [zs];simp
    | succ C ih' =>
     intro b;rw [zm,_0]
     cases hb0:b 0 <;> simp [wtV,ih']
   simp [wtV,ab]
lemma wn (C:ℕ) (a:qa) (v:Fin C→qa) (B_bd:Fin C→Bool) :
  qd 1 C (fun _=>a) v (fun _=>true) (fun _=>false) (fun _=>true) B_bd =
  if B_bd=fun _=>false then ∏ j:Fin C,wtB a (v j) else 0:=by
 induction C with
 | zero =>
  rw [zs];simp [Subsingleton.elim B_bd (fun _=>false)]
 | succ C ih =>
  rw [zm,_0]
  cases hb:B_bd 0
  ·
   simp only [wtV,x5,x7,const_comp,ih]
   by_cases hrest:(B_bd∘Fin.succ)=fun _=>false
   ·
    have aa:B_bd=fun _=>false:=by
     funext j;refine Fin.cases hb (fun j'=>congrFun hrest j') j
    rw [y2 aa,_h];simp [hrest]
   ·
    have aa:B_bd≠fun _=>false:=fun h=>hrest (by funext j;exact congrFun h j.succ)
    rw [y3 aa];simp [hrest]
  ·
   have aa:B_bd≠fun _=>false:=fun h=>by
    have:=congrFun h 0;rw [hb] at this;exact Bool.noConfusion this
   rw [y3 aa];simp [wtV]
lemma zv (R:ℕ) (u:Fin R→qa) (b:qa) (R_bd:Fin R→Bool) :
  qd R 1 u (fun _=>b) (fun _=>false) (fun _=>false) R_bd (fun _=>false) =
  if R_bd=fun _=>false then ∏ i:Fin R,wtA (u i) b else 0:=by
 induction R with
 | zero =>
  rw [zj];simp [Subsingleton.elim R_bd (fun _=>false)]
 | succ R ih =>
  rw [qv];let e1:(Fin 1→Bool) ≃ Bool :=
   {toFun:=fun f=>f 0,invFun:=fun x _=>x
    left_inv:=fun f=>by funext i;fin_cases i;rfl
    right_inv:=fun _=>rfl }
  rw [← e1.symm.sum_comp,_0];simp_rw [q8];have he1:∀ b:Bool,e1.symm b=fun _=>b:=fun _=>rfl;simp_rw [he1]
  cases hr:R_bd 0
  ·
   simp only [wtV,x5,x6,const_comp,ih]
   by_cases hrest:(R_bd∘Fin.succ)=fun _=>false
   ·
    have aa:R_bd=fun _=>false:=by
     funext i;refine Fin.cases hr (fun i'=>congrFun hrest i') i
    rw [y2 aa,_h];simp [hrest]
   ·
    have aa:R_bd≠fun _=>false:=fun h=>hrest (by funext i;exact congrFun h i.succ)
    rw [y3 aa];simp [hrest]
  ·
   have aa:R_bd≠fun _=>false:=fun h=>by
    have:=congrFun h 0;rw [hr] at this;exact Bool.noConfusion this
   rw [y3 aa];have ab:∀ r:Fin R→Bool,
     qd R 1 (u∘Fin.succ) (fun _=>b) (fun _=>false) (fun _=>true) r (fun _=>false)=0:=by
    clear ih hr aa R_bd
    induction R with
    | zero=>intro r;rw [zj];simp
    | succ R ih' =>
     intro r;rw [qv,← e1.symm.sum_comp,_0];simp_rw [q8,he1]
     cases hr0:r 0 <;> simp [wtV,const_comp,ih']
   simp [wtV,ab]
lemma kc (R:ℕ) (u:Fin R→qa) (b:qa) (R_bd:Fin R→Bool) :
  qd R 1 u (fun _=>b) (fun _=>false) (fun _=>true) R_bd (fun _=>true) =
  if R_bd=fun _=>false then ∏ i:Fin R,wtB (u i) b else 0:=by
 induction R with
 | zero =>
  rw [zj];simp [Subsingleton.elim R_bd (fun _=>false)]
 | succ R ih =>
  rw [qv];let e1:(Fin 1→Bool) ≃ Bool :=
   {toFun:=fun f=>f 0,invFun:=fun x _=>x
    left_inv:=fun f=>by funext i;fin_cases i;rfl
    right_inv:=fun _=>rfl }
  rw [← e1.symm.sum_comp,_0];simp_rw [q8];have he1:∀ b:Bool,e1.symm b=fun _=>b:=fun _=>rfl;simp_rw [he1]
  cases hr:R_bd 0
  ·
   simp only [wtV,x5,x7,const_comp,ih]
   by_cases hrest:(R_bd∘Fin.succ)=fun _=>false
   ·
    have aa:R_bd=fun _=>false:=by
     funext i;refine Fin.cases hr (fun i'=>congrFun hrest i') i
    rw [y2 aa,_h];simp [hrest]
   ·
    have aa:R_bd≠fun _=>false:=fun h=>hrest (by funext i;exact congrFun h i.succ)
    rw [y3 aa];simp [hrest]
  ·
   have aa:R_bd≠fun _=>false:=fun h=>by
    have:=congrFun h 0;rw [hr] at this;exact Bool.noConfusion this
   rw [y3 aa];simp [wtV]
lemma kS (R:ℕ) (u:Fin R→qa) (b:qa) (L_bd:Fin R→Bool) :
  qd R 1 u (fun _=>b) L_bd (fun _=>true) (fun _=>true) (fun _=>true) =
  if L_bd=fun _=>true then ∏ i:Fin R,wtA (u i) b else 0:=by
 induction R with
 | zero =>
  rw [zj];simp [Subsingleton.elim L_bd (fun _=>true)]
 | succ R ih =>
  rw [qv];let e1:(Fin 1→Bool) ≃ Bool :=
   {toFun:=fun f=>f 0,invFun:=fun x _=>x
    left_inv:=fun f=>by funext i;fin_cases i;rfl
    right_inv:=fun _=>rfl }
  rw [← e1.symm.sum_comp,_0];simp_rw [q8];have he1:∀ b:Bool,e1.symm b=fun _=>b:=fun _=>rfl;simp_rw [he1]
  cases hl:L_bd 0
  ·
   have aa:L_bd≠fun _=>true:=fun h=>by
    have:=congrFun h 0;rw [hl] at this;exact Bool.noConfusion this
   rw [y3 aa];simp [wtV]
  ·
   simp only [wtV,x5,x7,const_comp,ih]
   by_cases hrest:(L_bd∘Fin.succ)=fun _=>true
   ·
    have aa:L_bd=fun _=>true:=by
     funext i;refine Fin.cases hl (fun i'=>congrFun hrest i') i
    rw [y2 aa,_h];simp [hrest]
   ·
    have aa:L_bd≠fun _=>true:=fun h=>hrest (by funext i;exact congrFun h i.succ)
    rw [y3 aa];simp [hrest]
lemma kg (R:ℕ) (u:Fin R→qa) (b:qa) (L_bd:Fin R→Bool) :
  qd R 1 u (fun _=>b) L_bd (fun _=>false) (fun _=>true) (fun _=>false) =
  if L_bd=fun _=>true then ∏ i:Fin R,wtB (u i) b else 0:=by
 induction R with
 | zero =>
  rw [zj];simp [Subsingleton.elim L_bd (fun _=>true)]
 | succ R ih =>
  rw [qv];let e1:(Fin 1→Bool) ≃ Bool :=
   {toFun:=fun f=>f 0,invFun:=fun x _=>x
    left_inv:=fun f=>by funext i;fin_cases i;rfl
    right_inv:=fun _=>rfl }
  rw [← e1.symm.sum_comp,_0];simp_rw [q8];have he1:∀ b:Bool,e1.symm b=fun _=>b:=fun _=>rfl;simp_rw [he1]
  cases hl:L_bd 0
  ·
   have aa:L_bd≠fun _=>true:=fun h=>by
    have:=congrFun h 0;rw [hl] at this;exact Bool.noConfusion this
   rw [y3 aa];have ab:∀ l:Fin R→Bool,
     qd R 1 (u∘Fin.succ) (fun _=>b) l (fun _=>true) (fun _=>true) (fun _=>false)=0:=by
    clear ih hl aa L_bd
    induction R with
    | zero=>intro l;rw [zj];simp
    | succ R ih' =>
     intro l;rw [qv,← e1.symm.sum_comp,_0];simp_rw [q8,he1]
     cases hl0:l 0 <;> simp [wtV,const_comp,ih']
   simp [wtV,ab]
  ·
   simp only [wtV,x5,x6,const_comp,ih]
   by_cases hrest:(L_bd∘Fin.succ)=fun _=>true
   ·
    have aa:L_bd=fun _=>true:=by
     funext i;refine Fin.cases hl (fun i'=>congrFun hrest i') i
    rw [y2 aa,_h];simp [hrest]
   ·
    have aa:L_bd≠fun _=>true:=fun h=>hrest (by funext i;exact congrFun h i.succ)
    rw [y3 aa];simp [hrest]
lemma zP (C:ℕ) (v:Fin (C+1)→qa) (B_bd:Fin (C+1)→Bool) :
  qd 1 (C+1) (fun _=>qi*v 0) v (fun _=>false) (fun _=>false) (fun _=>true) B_bd =
  if B_bd=Function.update (fun _=>false) 0 true then
   wtC (qi*v 0) (v 0)*∏ j:Fin C,wtB (qi*v 0) (v j.succ)
  else 0:=by
 rw [zm,_0]
 cases hb:B_bd 0
 ·
  have hne:B_bd≠Function.update (fun _=>false) 0 true:=fun h=>by
   have:=congrFun h 0;simp [hb] at this
  rw [y3 hne];simp [wtV,k6]
 ·
  simp only [wtV,x5,x7,const_comp,wn]
  by_cases hrest:(B_bd∘Fin.succ)=fun _=>false
  ·
   have aa:B_bd=Function.update (fun _=>false) 0 true:=by
    funext j;refine Fin.cases (by simp [hb]) (fun j'=>by
     have:=congrFun hrest j';simp [Fin.succ_ne_zero];exact this) j
   rw [y2 aa];simp [hrest]
  ·
   have aa:B_bd≠Function.update (fun _=>false) 0 true:=fun h=>hrest (by
    funext j;have:=congrFun h j.succ;simp [Fin.succ_ne_zero] at this;exact this)
   rw [y3 aa];simp [hrest]
lemma kv (C:ℕ) (v:Fin (C+1)→qa) (B_bd:Fin (C+1)→Bool) :
  qd 1 (C+1) (fun _=>q*v (Fin.last C)) v (fun _=>false) (fun _=>false) (fun _=>true) B_bd =
  if B_bd=Function.update (fun _=>false) (Fin.last C) true then
   (∏ j:Fin C,wtA (q*v (Fin.last C)) (v j.castSucc))*wtC (q*v (Fin.last C)) (v (Fin.last C))
  else 0:=by
 rw [qB];let e1:(Fin 1→Bool) ≃ Bool :=
  {toFun:=fun f=>f 0,invFun:=fun b _=>b
   left_inv:=fun f=>by funext i;fin_cases i;rfl
   right_inv:=fun _=>rfl }
 rw [← e1.symm.sum_comp,_0];simp_rw [q8];have he1:∀ b:Bool,e1.symm b=fun _=>b:=fun _=>rfl;simp_rw [he1]
 cases hb:B_bd (Fin.last C)
 ·
  have hne:B_bd≠Function.update (fun _=>false) (Fin.last C) true:=fun h=>by
   have:=congrFun h (Fin.last C);simp [hb] at this
  rw [y3 hne];simp [wtV,vp]
 ·
  simp only [wtV,x4,x6,const_comp,zi]
  by_cases hrest:(B_bd∘Fin.castSucc)=fun _=>false
  ·
   have aa:B_bd=Function.update (fun _=>false) (Fin.last C) true:=by
    funext j;refine Fin.lastCases (by simp [hb]) (fun j'=>by
     have:=congrFun hrest j'
     simp [Fin.ne_of_lt (Fin.castSucc_lt_last j')];exact this) j
   rw [y2 aa];simp [hrest]
  ·
   have aa:B_bd≠Function.update (fun _=>false) (Fin.last C) true:=fun h=>hrest (by
    funext j;have:=congrFun h j.castSucc;simp [Fin.ne_of_lt (Fin.castSucc_lt_last j)] at this;exact this)
   rw [y3 aa];simp [hrest]
def qy (k d:ℕ) (f:qa→qa):Prop :=
 ∃ p:Polynomial qa,p.natDegree ≤ d∧∀ t:qa,f t=t^k*p.eval (t^2)
lemma qL (c:qa):qy 0 0 (fun _=>c) :=
 ⟨Polynomial.C c,by simp,fun t=>by simp⟩
lemma zn (k d:ℕ):qy k d (fun _=>0) :=
 ⟨0,by simp,fun t=>by simp⟩
lemma vy:qy 1 0 (fun t=>t) :=
 ⟨1,by simp,fun t=>by simp⟩
lemma qP {k d1 d2:ℕ} {f:qa→qa} (h:d1 ≤ d2)
  (hf:qy k d1 f):qy k d2 f:=by
 rcases hf with ⟨p,hd,hp⟩;exact ⟨p,le_trans hd h,hp⟩
lemma wG {k d:ℕ} {f g:qa→qa}
  (hf:qy k d f) (hg:qy k d g):qy k d (fun t=>f t+g t):=by
 rcases hf with ⟨p,hdp,hp⟩;rcases hg with ⟨r,hdr,hr⟩
 refine ⟨p+r,le_trans (Polynomial.natDegree_add_le p r) (max_le hdp hdr),fun t=>?_⟩;dsimp only;rw [hp t,hr t,Polynomial.eval_add];ring
lemma zB {k d:ℕ} {f g:qa→qa}
  (hf:qy k d f) (hg:qy k d g):qy k d (fun t=>f t - g t):=by
 rcases hf with ⟨p,hdp,hp⟩;rcases hg with ⟨r,hdr,hr⟩
 refine ⟨p - r,le_trans (Polynomial.natDegree_sub_le p r) (max_le hdp hdr),fun t=>?_⟩;dsimp only;rw [hp t,hr t,_r];ring
lemma qx {k1 k2 d1 d2:ℕ} {f g:qa→qa}
  (hf:qy k1 d1 f) (hg:qy k2 d2 g) :
  qy (k1+k2) (d1+d2) (fun t=>f t*g t):=by
 rcases hf with ⟨p,hdp,hp⟩;rcases hg with ⟨r,hdr,hr⟩
 refine ⟨p*r,le_trans _z (add_le_add hdp hdr),fun t=>?_⟩;dsimp only;rw [hp t,hr t,_p,pow_add];ring
lemma kh {k d:ℕ} {f:qa→qa}
  (hf:qy (k+2) d f):qy k (d+1) f:=by
 rcases hf with ⟨p,hdp,hp⟩
 refine ⟨Polynomial.X*p,?_,fun t=>?_⟩
 · exact le_trans _z (by simp;omega)
 · rw [hp t,_p,_t,pow_add];ring
lemma qG {ι:Type*} (s:Finset ι) {k d:ℕ} (f:ι→qa→qa)
  (hf:∀ i∈s,qy k d (f i)):qy k d (fun t=>∑ i∈s,f i t):=by
 classical
 induction s using Finset.induction with
 | empty=>simpa using zn k d
 | insert a s ha ih =>
  simp_rw [sum_insert ha];exact wG (hf a (mem_insert_self a s))
   (ih fun i hi=>hf i (mem_insert_of_mem hi))
lemma wQ (v:qa):qy 0 1 (fun t=>wtA t v):=by
 refine ⟨Polynomial.C q*Polynomial.X - Polynomial.C (qi*v^2),?_,fun t=>by simp [wtA]⟩
 exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le
  (le_trans _z (by simp only [_B,Polynomial.natDegree_X];omega))
  (by simp only [_B];omega))
lemma kT (v:qa):qy 0 1 (fun t=>wtB t v):=by
 refine ⟨Polynomial.C (q*v^2) - Polynomial.C qi*Polynomial.X,?_,fun t=>by simp [wtB]⟩
 exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le
  (by simp only [_B];omega)
  (le_trans _z (by simp only [_B,Polynomial.natDegree_X];omega)))
lemma wR (v:qa):qy 1 0 (fun t=>wtC t v) :=
 ⟨Polynomial.C ((q - qi)*v),by simp only [_B,le_refl],
  fun t=>by simp [wtC];ring⟩
lemma wI (u:qa):qy 0 1 (fun t=>wtB u t):=by
 refine ⟨Polynomial.C q*Polynomial.X - Polynomial.C (qi*u^2),?_,fun t=>by simp [wtB]⟩
 exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le
  (le_trans _z (by simp only [_B,Polynomial.natDegree_X];omega))
  (by simp only [_B];omega))
lemma q3 (C:ℕ) (v:Fin C→qa) (l r:Bool) (T B_bd:Fin C→Bool) :
  qy (if l=r then 0 else 1) (if l=r then C else C - 1)
   (fun t=>qd 1 C (fun _=>t) v (fun _=>l) T (fun _=>r) B_bd):=by
 induction C generalizing l with
 | zero =>
  simp_rw [zs]
  by_cases h:l=r
  · simp only [h,↓reduceIte];exact qL 1
  · simp only [h,↓reduceIte];exact zn 1 0
 | succ C ih =>
  simp_rw [zm];refine qG univ _ fun m _=>?_;have ab:=ih (v∘Fin.succ) m (T∘Fin.succ) (B_bd∘Fin.succ)
  by_cases hlm:l=m
  ·
   subst hlm;have hwt:qy 0 1 (fun t=>wtV t (v 0) l (T 0) l (B_bd 0)):=by
    cases l <;> cases T 0 <;> cases B_bd 0 <;> simp only [wtV]
    all_goals first | exact zn 0 1 | exact wQ _ | exact kT _
   have aa:=qx hwt ab
   by_cases hlr:l=r
   ·
    simp only [hlr,↓reduceIte,x7] at aa ⊢;exact qP (by omega) aa
   ·
    simp only [hlr,↓reduceIte,x7] at aa ⊢
    rcases C with _ | C
    · simp_rw [zs,y3 hlr,x4];exact zn 1 0
    · exact qP (by omega) aa
  ·
   have hwt:qy 1 0 (fun t=>wtV t (v 0) l (T 0) m (B_bd 0)):=by
    cases l <;> cases m <;> cases T 0 <;> cases B_bd 0 <;> simp_all only [wtV]
    all_goals first | exact zn 1 0 | exact wR _
   have aa:=qx hwt ab
   by_cases hlr:l=r
   ·
    have hmr:m≠r:=fun h=>hlm (hlr.trans h.symm);simp only [hlr,hmr,↓reduceIte] at aa ⊢;exact qP (by omega) (kh aa)
   ·
    have hmr:m=r:=by cases l <;> cases m <;> cases r <;> simp_all
    simp only [hlr,hmr,↓reduceIte,x6,x7] at aa ⊢;exact qP (by omega) aa
lemma qW (R:ℕ) (u:Fin R→qa) (t0 b0:Bool) (L R_bd:Fin R→Bool) :
  qy (if t0=b0 then 0 else 1) (if t0=b0 then R else R - 1)
   (fun t=>qd R 1 u (fun _=>t) L (fun _=>t0) R_bd (fun _=>b0)):=by
 have aa:∀ t:qa,
   qd R 1 u (fun _=>t) L (fun _=>t0) R_bd (fun _=>b0) =
   qd 1 R (fun _=>t) u (fun _=>!t0) R_bd (fun _=>!b0) L:=by
  intro t;rw [zo];rfl
 simp_rw [aa];have h:=q3 R u (!t0) (!b0) R_bd L;have ab:((!t0)=(!b0))↔(t0=b0):=by cases t0 <;> cases b0 <;> simp
 simpa only [ab] using h
def qh {n:ℕ} (u v:Fin n→qa):Fin (2*n)→qa :=
 fun i=>if h:i.1 < n then u ⟨i.1,h⟩ else v ⟨i.1 - n,by omega⟩
def qc {n:ℕ} (u v:Fin n→qa) (z:qa):Fin (2*n+1)→qa :=
 qb (qh u v) z
lemma kW {N M:ℕ} (μ:Fin (N+1)→ℕ) (hM:∀ j,μ j ≤ M)
  (y:Fin (N+1)→qa) :
  qy 0 M (fun t=>alt μ (Function.update y 0 (t^2))):=by
 have aa:∀ t:qa,alt μ (Function.update y 0 (t^2)) =
   ∑ j:Fin (N+1),((-1:qa)^j.1 *
    (Matrix.of fun (i:Fin N) (k:Fin N) =>
     y i.succ^μ (j.succAbove k)).det)*(t^2)^μ j:=by
  intro t;unfold alt;rw [Matrix.det_succ_row_zero];refine _E rfl fun j _=>?_;have ab:(Matrix.of (fun i k=>Function.update y 0 (t^2) i^μ k)).submatrix Fin.succ j.succAbove =
    Matrix.of (fun (i:Fin N) (k:Fin N)=>y i.succ^μ (j.succAbove k)):=by
   ext i k;simp [Fin.succ_ne_zero]
  rw [ab];simp only [Matrix.of_apply,_7];ring
 simp_rw [aa];refine qG univ _ fun j _=>?_;refine ⟨Polynomial.C ((-1:qa)^j.1 *
   (Matrix.of fun (i:Fin N) (k:Fin N)=>y i.succ^μ (j.succAbove k)).det) *
   Polynomial.X^μ j,?_,fun t=>by simp⟩
 refine le_trans _z ?_;simp only [_B,x7,Polynomial.natDegree_X_pow];exact hM j
lemma wA {N:ℕ} (y:Fin (N+1)→qa) :
  qy 0 N (fun t=>qM (Function.update y 0 (t^2))):=by
 have hv:∀ t,qM (Function.update y 0 (t^2)) =
   alt (fun j:Fin (N+1)=>j.1) (Function.update y 0 (t^2)):=by
  intro t;unfold qM alt;congr 1
 simp_rw [hv];exact kW (fun j:Fin (N+1)=>j.1) (fun j=>by omega) y
lemma z0 {N:ℕ} (μ:Fin N→ℕ) (y:Fin N→qa)
  {i j:Fin N} (hne:i≠j) (heq:y i=y j):alt μ y=0:=by
 unfold alt;exact Matrix.det_zero_of_row_eq hne (by funext k;simp [heq])
lemma ks {N:ℕ} (y:Fin N→qa)
  {i j:Fin N} (hne:i≠j) (heq:y i=y j):qM y=0:=by
 unfold qM;exact Matrix.det_zero_of_row_eq hne (by funext k;simp [heq])
lemma zC (a b:qa):wtB (qi*a) b=q*(b^2 - q^2*a^2):=by
 unfold wtB;have h1:qi^3=-1:=by
  calc
   qi^3=qi^3*(q^3*(-1)):=by rw [wx];ring
   _ = (q*qi)^3*(-1):=by ring
   _ = -1:=by rw [q5];ring
 have h2:q^3=-1:=wx;linear_combination (-a^2)*h1+a^2*h2
lemma zD (a b:qa):wtB a b=-qi*(a^2 - q^2*b^2):=by
 unfold wtB;have h:qi*q^2=q:=by
  calc
   qi*q^2=(q*qi)*q:=by ring
   _ = q:=by rw [q5,x9]
 linear_combination (-b^2)*h
lemma z5 (a b:qa):wtA (q*a) b=-qi*(b^2 - qi^2*a^2):=by
 unfold wtA;have h1:q^3=-1:=wx;have h2:qi^3=-1:=by
  calc
   qi^3=qi^3*(q^3*(-1)):=by rw [wx];ring
   _ = (q*qi)^3*(-1):=by ring
   _ = -1:=by rw [q5];ring
 linear_combination a^2*h1 - a^2*h2
lemma kO (a b:qa):wtA a b=q*(a^2 - qi^2*b^2):=by
 unfold wtA;have h:q*qi^2=qi:=by
  calc
   q*qi^2=(q*qi)*qi:=by ring
   _ = qi:=by rw [q5,x9]
 linear_combination b^2*h
lemma wS:(q^2)^3=1:=by
 calc
  (q^2)^3=(q^3)^2:=by ring
  _ = (-1)^2:=by rw [wx]
  _ = 1:=by ring
lemma k7:(qi^2)^3=1:=by
 have h:qi^3=-1:=by
  calc
   qi^3=qi^3*(q^3*(-1)):=by rw [wx];ring
   _ = (q*qi)^3*(-1):=by ring
   _ = -1:=by rw [q5];ring
 calc
  (qi^2)^3=(qi^3)^2:=by ring
  _ = (-1)^2:=by rw [h]
  _ = 1:=by ring
lemma zM (w t:qa) :
  w^3 - t^3=(w - t)*(w - qi^2*t)*(w - q^2*t):=by
 have h1:qi^2+q^2=-1:=by
  have hq2:=vX;have hqi:qi=1 - q:=by
   have:q*(1 - q)=1:=by linear_combination -vX
   calc
    qi=qi*(q*(1 - q)):=by rw [this,x8]
    _ = (q*qi)*(1 - q):=by ring
    _ = 1 - q:=by rw [q5,x9]
  rw [hqi];linear_combination 2*hq2
 have h2:qi^2*q^2=1:=by
  calc
   qi^2*q^2=(q*qi)^2:=by ring
   _ = 1:=by rw [q5,one_pow]
 linear_combination (w - t)*w*t*h1 - (w - t)*t^2*h2
lemma kC (n:ℕ) (u v:Fin (n+1)→qa) (hu0:u 0=qi*v 0) :
  qH (n+1) u v =
   wtC (qi*v 0) (v 0)*(∏ j:Fin n,wtB (qi*v 0) (v j.succ)) *
   (∏ i:Fin n,wtB (u i.succ) (v 0))*qH n (u∘Fin.succ) (v∘Fin.succ):=by
 unfold qH;rw [qv];have hu0':(fun _:Fin 1=>u 0)=fun _=>qi*v 0:=by funext _;exact hu0
 simp_rw [hu0',zP];rw [sum_eq_single (Function.update (fun _=>false) 0 true)]
 ·
  rw [y2 rfl,qX];have hT0:Function.update (fun _:Fin (n+1)=>false) 0 true 0=true:=by simp
  have hTs:Function.update (fun _:Fin (n+1)=>false) 0 true∘Fin.succ=fun _=>false:=by
   funext j;simp [Fin.succ_ne_zero]
  simp_rw [hT0,hTs,const_comp,kc];rw [sum_eq_single (fun _=>false)]
  · rw [y2 rfl];simp only [_2];ring
  · intro m _ hne;rw [y3 hne,x5]
  · intro h;exact absurd (_F _) h
 · intro m _ hne;rw [y3 hne,x5]
 · intro h;exact absurd (_F _) h
def zE (n:ℕ):Equiv.Perm (Fin (2*(n+1))) where
 toFun i :=
  if h0:i.1=0 then ⟨1,by omega⟩
  else if h1:i.1 < n+1 then ⟨i.1+1,by omega⟩
  else if h2:i.1=n+1 then ⟨0,by omega⟩
  else ⟨i.1,by omega⟩
 invFun j :=
  if h0:j.1=0 then ⟨n+1,by omega⟩
  else if h1:j.1=1 then ⟨0,by omega⟩
  else if h2:j.1 < n+2 then ⟨j.1 - 1,by omega⟩
  else ⟨j.1,by omega⟩
 left_inv i:=by
  ext;dsimp only
  have h1m:1 % (2*(n+1))=1:=Nat.mod_eq_of_lt (by omega)
  by_cases h0:i.1=0
  · simp [h0,h1m]
  ·
   by_cases h1:i.1 < n+1
   ·
    simp only [y1 h0,dif_pos h1];have ha:i.1+1≠0∧i.1+1≠1∧i.1+1 < n+2:=by omega
    simp only [y1 ha.1,y1 ha.2.1,dif_pos ha.2.2];omega
   ·
    by_cases h2:i.1=n+1
    · simp [y1 h0,y1 h1,dif_pos h2,h2]
    ·
     simp only [y1 h0,y1 h1,y1 h2];have ha:i.1≠0∧i.1≠1∧¬ i.1 < n+2:=by omega
     simp only [y1 ha.1,y1 ha.2.1,y1 ha.2.2]
 right_inv j:=by
  ext;dsimp only
  have h1m:1 % (2*(n+1))=1:=Nat.mod_eq_of_lt (by omega)
  by_cases h0:j.1=0
  ·
   simp only [dif_pos h0];have ha:n+1≠0∧¬ n+1 < n+1:=by omega
   simp [y1 ha.1,y1 ha.2,h0]
  ·
   by_cases h1:j.1=1
   · simp [h0,h1,h1m]
   ·
    by_cases h2:j.1 < n+2
    ·
     simp only [y1 h0,y1 h1,dif_pos h2];have hb:j.1 - 1≠0∧j.1 - 1 < n+1:=by omega
     simp only [y1 hb.1,dif_pos hb.2];omega
    ·
     simp only [y1 h0,y1 h1,y1 h2];have hc:j.1≠0∧¬ j.1 < n+1∧j.1≠n+1:=by omega
     simp only [y1 hc.1,y1 hc.2.1,y1 hc.2.2]
lemma zX {n:ℕ} (u v:Fin (n+1)→qa) :
  (qh u v∘(zE n).symm) 0=v 0 ∧
  (qh u v∘(zE n).symm) 1=u 0 ∧
  (∀ k:Fin (2*n),(qh u v∘(zE n).symm) ⟨k.1+2,by omega⟩ =
   qh (u∘Fin.succ) (v∘Fin.succ) k):=by
 refine ⟨?_,?_,fun k=>?_⟩
 · simp [zE,qh]
 ·
  have h1v:(1:Fin (2*(n+1))).1=1:=Nat.mod_eq_of_lt (show 1 < 2*(n+1) by omega)
  simp only [_2,zE,Equiv.coe_fn_symm_mk,h1v];simp [qh]
 ·
  simp only [_2,zE,Equiv.coe_fn_symm_mk,qh]
  by_cases hk:k.1 < n
  ·
   have h1:¬ k.1+2=0:=by omega
   have h2:¬ k.1+2=1:=by omega
   have h3:k.1+2 < n+2:=by omega
   have h4:k.1+2 - 1 < n+1:=by omega
   simp only [h1,h2,h3,h4,hk,↓reduceDIte];congr 1
  ·
   have h1:¬ k.1+2=0:=by omega
   have h2:¬ k.1+2=1:=by omega
   have h3:¬ k.1+2 < n+2:=by omega
   have h4:¬ k.1+2 < n+1:=by omega
   simp only [h1,h2,h3,h4,hk,↓reduceDIte];congr 1;ext;dsimp;omega
lemma wv {n:ℕ} (u v:Fin n→qa) :
  (∏ i:Fin (2*n),qh u v i)=(∏ i:Fin n,u i)*(∏ j:Fin n,v j):=by
 have aa:(∏ i:Fin (2*n),qh u v i) =
   (∏ i∈univ.filter (fun i:Fin (2*n)=>i.1 < n),qh u v i) *
   (∏ i∈univ.filter (fun i:Fin (2*n)=>¬ i.1 < n),qh u v i):=by
  rw [prod_filter_mul_prod_filter_not]
 rw [aa];congr 1
 ·
  refine (prod_bij (fun (i:Fin n) _=>(⟨i.1,by omega⟩:Fin (2*n)))
   (fun i _=>by simp [i.2])
   (fun a _ b _ h=>_b (by simpa using _Z Fin.val h))
   (fun j hj=>⟨⟨j.1,(_I.mp hj).2⟩,_F _,rfl⟩)
   (fun i _=>by simp [qh,i.2])).symm
 ·
  refine (prod_bij (fun (j:Fin n) _=>(⟨n+j.1,by omega⟩:Fin (2*n)))
   (fun j _=>by simp)
   (fun a _ b _ h=>_b (by have:=_Z Fin.val h;dsimp at this;omega))
   (fun j hj=>⟨⟨j.1 - n,by have:=(_I.mp hj).2;omega⟩,
    _F _,by ext;dsimp;have:=(_I.mp hj).2;omega⟩)
   (fun j _=>by
    have hge:¬ (n+j.1) < n:=by omega
    simp only [qh,hge,↓reduceDIte];congr 1;ext;dsimp;omega)).symm
lemma w8 (n:ℕ):(n+1)*n / 2=n*(n - 1) / 2+n:=by
 cases n with
 | zero=>simp
 | succ m =>
  have h1:(m+2)*(m+1)=(m+1)*m+2*(m+1):=by ring
  rw [show m+1 - 1=m by omega,h1,Nat.add_mul_div_left _ _ (by omega)]
lemma q2 {f:qa→qa} (k:ℕ)
  (hf:∃ p:Polynomial qa,∀ t,f t=p.eval t) :
  ∃ p:Polynomial qa,∀ t,f t^k=p.eval t:=by
 induction k with
 | zero=>simpa using qe 1
 | succ k ih=>simpa [p0] using qu ih hf
lemma kD {N:ℕ} (μ:Fin N→ℕ) (y:qa→Fin N→qa)
  (hy:∀ i,∃ p:Polynomial qa,∀ t,y t i=p.eval t) :
  ∃ p:Polynomial qa,∀ t,alt μ (y t)=p.eval t:=by
 unfold alt;simp_rw [Matrix.det_apply,Units.smul_def,zsmul_eq_mul,Matrix.of_apply];refine qK univ _ fun σ _=>qu (qe _)
  (zJ univ _ fun i _=>q2 (μ i) (hy (σ i)))
lemma ww {N:ℕ} (y:qa→Fin N→qa)
  (hy:∀ i,∃ p:Polynomial qa,∀ t,y t i=p.eval t) :
  ∃ p:Polynomial qa,∀ t,qM (y t)=p.eval t:=by
 have hv:∀ t,qM (y t)=alt (fun j:Fin N=>j.1) (y t):=fun t=>by unfold qM alt;congr 1
 simp_rw [hv];exact kD (fun j:Fin N=>j.1) y hy
lemma wh (n:ℕ) (u1 v1:Fin (n+1)→qa)
  (hu10:u1 0=qi*v1 0)
  (hih:qH n (u1∘Fin.succ) (v1∘Fin.succ) *
    qM (fun i=>qh (u1∘Fin.succ) (v1∘Fin.succ) i^2) =
   (-1)^(n*(n - 1) / 2)*(q - qi)^n *
    (∏ i:Fin (2*n),qh (u1∘Fin.succ) (v1∘Fin.succ) i) *
    alt (muA n) (fun i=>qh (u1∘Fin.succ) (v1∘Fin.succ) i^2)) :
  qH (n+1) u1 v1*qM (fun i=>qh u1 v1 i^2) =
  (-1)^((n+1)*n / 2)*(q - qi)^(n+1) *
   (∏ i:Fin (2*(n+1)),qh u1 v1 i) *
   alt (muA (n+1)) (fun i=>qh u1 v1 i^2):=by
 let π:=(zE n).symm;have hπ_nz:(Equiv.Perm.sign π:qa)≠0:=by
  rcases m8 (Equiv.Perm.sign π) with h | h <;> simp [h]
 apply mul_left_cancel₀ hπ_nz;let y:Fin (2*(n+1))→qa:=fun i=>qh u1 v1 (π i)^2;have hv_π:qM y=(Equiv.Perm.sign π:qa)*qM (fun i=>qh u1 v1 i^2) :=
  zq π (fun i=>qh u1 v1 i^2)
 have ha_π:alt (muA (n+1)) y =
   (Equiv.Perm.sign π:qa)*alt (muA (n+1)) (fun i=>qh u1 v1 i^2) :=
  zb (muA (n+1)) π (fun i=>qh u1 v1 i^2)
 have ag:=zX u1 v1;have hy0:y 0=v1 0^2:=by
  dsimp only [y];rw [show qh u1 v1 (π 0)=v1 0 from ag.1]
 have hy1:y 1=qi^2*v1 0^2:=by
  dsimp only [y];rw [show qh u1 v1 (π 1)=u1 0 from ag.2.1,hu10,n9]
 have ah:(fun k:Fin (2*n)=>y ⟨k.1+2,by omega⟩) =
   (fun k:Fin (2*n)=>qh (u1∘Fin.succ) (v1∘Fin.succ) k^2):=by
  funext k;dsimp only [y];rw [show qh u1 v1 (π ⟨k.1+2,by omega⟩) =
   qh (u1∘Fin.succ) (v1∘Fin.succ) k from ag.2.2 k]
 have ae:=kQ y;have hyk:∀ k:Fin (2*n),y ⟨k.1+2,by omega⟩ =
   qh (u1∘Fin.succ) (v1∘Fin.succ) k^2:=fun k=>congrFun ah k
 simp_rw [hy0,hy1,hyk] at ae;have aa:=zr (N:=2*n) (r:=1) (muA (n+1))
  (by simp [muA]) (by simp [muA,Nat.mod_eq_of_lt (show 1 < 2*(n+1) by omega)]) (vN n)
  y (v1 0^2) (qi^2) k7 hy0 hy1
 simp_rw [hyk] at aa;have ai:(fun j:Fin (2*n)=>muA (n+1) ⟨j.1,by omega⟩)=muA n:=by funext j;rfl
 rw [ai] at aa;have aj:=kC n u1 v1 hu10;have af:(∏ j:Fin n,wtB (qi*v1 0) (v1 j.succ)) *
   (∏ i:Fin n,wtB (u1 i.succ) (v1 0)) =
   (-1)^n*∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - q^2*v1 0^2):=by
  simp_rw [zC,zD,_M,prod_const,
   _Q,_R]
  have ak:q^n*(-qi)^n=(-1)^n:=by
   rw [← n9];congr 1;linear_combination -q5
  have ac:(∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - q^2*v1 0^2)) =
    (∏ i:Fin n,(u1 i.succ^2 - q^2*v1 0^2)) *
    (∏ j:Fin n,(v1 j.succ^2 - q^2*v1 0^2)):=by
   rw [← prod_filter_mul_prod_filter_not univ (fun k:Fin (2*n)=>k.1 < n)];congr 1
   ·
    refine (prod_bij (fun (i:Fin n) _=>(⟨i.1,by omega⟩:Fin (2*n)))
     (fun i _=>by simp [i.2])
     (fun a _ b _ h=>_b (by simpa using _Z Fin.val h))
     (fun k hk=>⟨⟨k.1,(_I.mp hk).2⟩,_F _,rfl⟩)
     (fun i _=>by simp [qh,i.2])).symm
   ·
    refine (prod_bij (fun (j:Fin n) _=>(⟨n+j.1,by omega⟩:Fin (2*n)))
     (fun j _=>by simp)
     (fun a _ b _ h=>_b (by have:=_Z Fin.val h;dsimp at this;omega))
     (fun k hk=>⟨⟨k.1 - n,by have:=(_I.mp hk).2;omega⟩,
      _F _,by ext;dsimp;have:=(_I.mp hk).2;omega⟩)
     (fun j _=>by
      have hge:¬ (n+j.1) < n:=by omega
      simp only [qh,hge,↓reduceDIte,_2];congr 3;ext;dsimp;omega)).symm
  rw [ac];linear_combination
   ((∏ j:Fin n,(v1 j.succ^2 - q^2*v1 0^2)) *
    (∏ i:Fin n,(u1 i.succ^2 - q^2*v1 0^2)))*ak
 have ad:(∏ k:Fin (2*n),((qh (u1∘Fin.succ) (v1∘Fin.succ) k^2)^3 - (v1 0^2)^3)) =
   (∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - v1 0^2) *
    (qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - qi^2*v1 0^2)) *
   (∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - q^2*v1 0^2)):=by
  rw [← _M];refine _L rfl fun k _=>zM _ _
 have ab:(∏ i:Fin (2*(n+1)),qh u1 v1 i) =
   qi*v1 0^2*∏ k:Fin (2*n),qh (u1∘Fin.succ) (v1∘Fin.succ) k:=by
  rw [wv,wv,_h,_h,hu10];simp only [_2];ring
 have al:(Equiv.Perm.sign π:qa) *
   (qH (n+1) u1 v1*qM (fun i=>qh u1 v1 i^2)) =
   qH (n+1) u1 v1*qM y:=by rw [hv_π];ring
 have am:(Equiv.Perm.sign π:qa) *
   ((-1)^((n+1)*n / 2)*(q - qi)^(n+1) *
    (∏ i:Fin (2*(n+1)),qh u1 v1 i) *
    alt (muA (n+1)) (fun i=>qh u1 v1 i^2)) =
   (-1)^((n+1)*n / 2)*(q - qi)^(n+1) *
    (∏ i:Fin (2*(n+1)),qh u1 v1 i)*alt (muA (n+1)) y:=by rw [ha_π];ring
 rw [al,am,aj,ae,aa,ad,ab,w8,pow_add,p0];have an:wtC (qi*v1 0) (v1 0)=(q - qi)*qi*v1 0^2:=by unfold wtC;ring
 rw [an]
 calc
  ((q - qi)*qi*v1 0^2*(∏ j:Fin n,wtB (qi*v1 0) (v1 j.succ)) *
    (∏ i:Fin n,wtB (u1 i.succ) (v1 0))*qH n (u1∘Fin.succ) (v1∘Fin.succ)) *
    ((qi^2*v1 0^2 - v1 0^2) *
     (∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - v1 0^2) *
      (qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - qi^2*v1 0^2)) *
     qM (fun k=>qh (u1∘Fin.succ) (v1∘Fin.succ) k^2))
   = (q - qi)*qi*v1 0^2*(qi^2*v1 0^2 - v1 0^2) *
    ((∏ j:Fin n,wtB (qi*v1 0) (v1 j.succ))*(∏ i:Fin n,wtB (u1 i.succ) (v1 0))) *
    (∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - v1 0^2) *
     (qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - qi^2*v1 0^2)) *
    (qH n (u1∘Fin.succ) (v1∘Fin.succ) *
     qM (fun k=>qh (u1∘Fin.succ) (v1∘Fin.succ) k^2)):=by ring
  _ = (q - qi)*qi*v1 0^2*(qi^2*v1 0^2 - v1 0^2) *
    ((-1)^n*∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - q^2*v1 0^2)) *
    (∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - v1 0^2) *
     (qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - qi^2*v1 0^2)) *
    ((-1)^(n*(n - 1) / 2)*(q - qi)^n *
     (∏ k:Fin (2*n),qh (u1∘Fin.succ) (v1∘Fin.succ) k) *
     alt (muA n) (fun k=>qh (u1∘Fin.succ) (v1∘Fin.succ) k^2)):=by
    rw [af,hih]
  _ = _:=by ring
def kq (n:ℕ) (w:Fin (2*n+1)→qa) (t:qa):qa :=
 let u':Fin (n+1)→qa:=Fin.cases t (fun i=>w ⟨i.1,by omega⟩)
 let v':Fin (n+1)→qa:=fun j=>w ⟨n+j.1,by omega⟩
 qH (n+1) u' v'*qM (fun i=>qh u' v' i^2) -
 (-1)^((n+1)*n / 2)*(q - qi)^(n+1) *
  (∏ i:Fin (2*(n+1)),qh u' v' i)*alt (muA (n+1)) (fun i=>qh u' v' i^2)
theorem wT (n:ℕ) (u v:Fin n→qa) :
  qH n u v*qM (fun i=>qh u v i^2) =
  (-1)^(n*(n - 1) / 2)*(q - qi)^n *
   (∏ i:Fin (2*n),qh u v i)*alt (muA n) (fun i=>qh u v i^2):=by
 induction n with
 | zero =>
  have hZ:qH 0 u v=1:=by
   unfold qH qd;simp [qQ,q6]
  have hV:qM (fun i:Fin 0=>qh u v i^2)=1:=by
   unfold qM;simp
  have hA:alt (muA 0) (fun i:Fin 0=>qh u v i^2)=1:=by
   unfold alt;simp
  rw [hZ,hV,hA];simp
 | succ n ih =>
  have ae:kq n (fun k=>if h:k.1 < n then u ⟨k.1+1,by omega⟩ else v ⟨k.1 - n,by omega⟩) (u 0)=0:=by
   revert u v
   suffices hall:∀ (w:Fin (2*n+1)→qa) (t:qa),kq n w t=0 by
    intro u v;exact hall _ _
   intro w t;apply qN (fun w=>kq n w t)
   ·
    intro w idx;unfold kq;have ab:∀ i:Fin (2*(n+1)),
      ∃ p:Polynomial qa,∀ s,
       qh (Fin.cases t (fun i'=>Function.update w idx s ⟨i'.1,by omega⟩))
        (fun j=>Function.update w idx s ⟨n+j.1,by omega⟩) i=p.eval s:=by
     intro i;dsimp only [qh];split_ifs with hlt
     · refine Fin.cases (qe t) (fun i'=>qm w idx _) (⟨i.1,hlt⟩:Fin (n+1))
     · exact qm w idx _
    refine q1 ?_ ?_
    ·
     refine qu ?_ (ww _ fun i=>q2 2 (ab i));unfold qH;exact qC _ _
      (fun i=>Fin.cases (qe t) (fun i'=>qm w idx _) i)
      (fun j=>qm w idx _) _ _ _ _
    ·
     exact qu (qu (qe _) (zJ univ _ fun i _=>ab i))
      (kD (muA (n+1)) _ fun i=>q2 2 (ab i))
   ·
    intro f hf;let w':Fin (2*n+1)→qa:=fun k=>((f k+1:ℕ):qa);let aa:Fin n→qa:=fun i=>w' ⟨i.1,by omega⟩
    let v':Fin (n+1)→qa:=fun j=>w' ⟨n+j.1,by omega⟩
    revert t
    refine q0 (kq n w') 1 (3*n+1) ?_
     (univ.image w'∪univ.image (fun j:Fin (n+1)=>qi*v' j)) ?_ ?_ ?_ ?_
    ·
     unfold kq;refine zB ?_ ?_
     ·
      have hZ:qy 1 n (fun s=>qH (n+1) (Fin.cases s aa) v'):=by
       have al:∀ s,qH (n+1) (Fin.cases s aa) v' =
         ∑ m:Fin (n+1)→Bool,
          qd 1 (n+1) (fun _=>s) v' (fun _=>false) (fun _=>false) (fun _=>true) m *
          qd n (n+1) aa v' (fun _=>false) m (fun _=>true) (fun _=>true):=by
        intro s;unfold qH;rw [qv];rfl
       simp_rw [al];refine qG univ _ fun m _=>?_;have h1:=q3 (n+1) v' false true (fun _=>false) m;simp only [_a,↓reduceIte,Nat.add_sub_cancel] at h1
       simpa using qx h1 (qL _)
      have hV:qy 0 (2*n+1) (fun s=>qM (fun i=>qh (Fin.cases s aa) v' i^2)):=by
       let y0:Fin (2*n+2)→qa:=fun i=>qh (Fin.cases 0 aa) v' i^2;have heq:∀ s,(fun i=>qh (Fin.cases s aa) v' i^2) =
         Function.update y0 0 (s^2):=by
        intro s;funext i
        by_cases hi:i=0
        · subst hi;simp [qh]
        ·
         rw [_6 hi];dsimp only [y0,qh];split_ifs with hlt
         ·
          have hne:(⟨i.1,hlt⟩:Fin (n+1))≠0:=fun h=>hi (_b (by simpa using _Z Fin.val h))
          rcases m9 hne with ⟨k,hk⟩
          rw [hk];rfl
         · rfl
       simp_rw [heq];exact wA y0
      have am:=qx hZ hV
      simpa [show 1+0=1 by rfl,show n+(2*n+1)=3*n+1 by omega] using am
     ·
      have hP:qy 1 0 (fun s=>(-1)^((n+1)*n / 2)*(q - qi)^(n+1) *
        ∏ i:Fin (2*(n+1)),qh (Fin.cases s aa) v' i):=by
       have au:∀ s,(∏ i:Fin (2*(n+1)),qh (Fin.cases s aa) v' i) =
         s*((∏ i:Fin n,aa i)*(∏ j:Fin (n+1),v' j)):=by
        intro s;rw [wv,_h];simp [mul_assoc]
       simp_rw [au]
       have:=qx (qL ((-1)^((n+1)*n / 2)*(q - qi)^(n+1) *
        ((∏ i:Fin n,aa i)*(∏ j:Fin (n+1),v' j)))) vy
       convert this using 1;ext s;ring
      have hA:qy 0 (3*n+1) (fun s =>
        alt (muA (n+1)) (fun i=>qh (Fin.cases s aa) v' i^2)):=by
       let y0:Fin (2*n+2)→qa:=fun i=>qh (Fin.cases 0 aa) v' i^2;have heq:∀ s,(fun i=>qh (Fin.cases s aa) v' i^2) =
         Function.update y0 0 (s^2):=by
        intro s;funext i
        by_cases hi:i=0
        · subst hi;simp [qh]
        ·
         rw [_6 hi];dsimp only [y0,qh];split_ifs with hlt
         ·
          have hne:(⟨i.1,hlt⟩:Fin (n+1))≠0:=fun h=>hi (_b (by simpa using _Z Fin.val h))
          rcases m9 hne with ⟨k,hk⟩
          rw [hk];rfl
         · rfl
       simp_rw [heq];exact kW (muA (n+1)) (fun j=>by simp only [muA];omega) y0
      have am:=qx hP hA
      simpa [show 1+0=1 by rfl,show 0+(3*n+1)=3*n+1 by omega] using am
    ·
     have an:Disjoint (univ.image w')
       (univ.image (fun j:Fin (n+1)=>qi*v' j)):=by
      rw [y9];intro x hx1 hx2
      rcases _J.mp hx1 with ⟨k,_,rfl⟩
      rcases _J.mp hx2 with ⟨j,_,heq⟩
      have hsq:qi^2*((f ⟨n+j.1,by omega⟩+1:ℕ):qa)^2 =
        ((f k+1:ℕ):qa)^2:=by
       have:=_Z (fun a=>a^2) heq;dsimp [w',v'] at this;linear_combination this
      exact qn _ _ hsq
     have aj:Function.Injective w':=fun a b h=>hf (by
      have:(f a+1:ℕ)=f b+1:=Nat.cast_injective h
      omega)
     have ao:Function.Injective (fun j:Fin (n+1)=>qi*v' j):=fun a b h=>by
      have h1:v' a=v' b:=mul_left_cancel₀ qS h;have h2:=aj h1;exact _b (by have:=_Z Fin.val h2;dsimp at this;omega)
     rw [y8 an,y7 _ aj,
       y7 _ ao,_Q,_Q,
       _R,_R]
     omega
    ·
     right;intro x hx
     rcases y4.mp hx with hx | hx
     · rcases _J.mp hx with ⟨k,_,rfl⟩;exact qU _
     ·
      rcases _J.mp hx with ⟨j,_,rfl⟩
      exact n4 qS (qU _)
    ·
     intro x hx y hy hsq
     rcases y4.mp hx with hx | hx <;> rcases y4.mp hy with hy | hy
     ·
      rcases _J.mp hx with ⟨a,_,rfl⟩
      rcases _J.mp hy with ⟨b,_,rfl⟩
      have hq:(((f a+1)^2:ℕ):qa)=(((f b+1)^2:ℕ):qa):=by
       rw [Nat.cast_pow,Nat.cast_pow];exact hsq
      have av:((f a+1)^2:ℕ)=(f b+1)^2:=Nat.cast_injective hq
      have:f a+1=f b+1:=by nlinarith
      simp [w',show f a=f b by omega]
     ·
      rcases _J.mp hx with ⟨a,_,rfl⟩
      rcases _J.mp hy with ⟨j,_,rfl⟩
      exfalso;apply qn (f ⟨n+j.1,by omega⟩) (f a)
      dsimp [w',v'] at hsq;linear_combination -hsq
     ·
      rcases _J.mp hx with ⟨j,_,rfl⟩
      rcases _J.mp hy with ⟨a,_,rfl⟩
      exfalso;apply qn (f ⟨n+j.1,by omega⟩) (f a)
      dsimp [w',v'] at hsq;linear_combination hsq
     ·
      rcases _J.mp hx with ⟨a,_,rfl⟩
      rcases _J.mp hy with ⟨b,_,rfl⟩
      have hsq':v' a^2=v' b^2:=mul_left_cancel₀ (n3 2 qS)
       (by linear_combination hsq)
      have hq:(((f ⟨n+a.1,by omega⟩+1)^2:ℕ):qa) =
        (((f ⟨n+b.1,by omega⟩+1)^2:ℕ):qa):=by
       rw [Nat.cast_pow,Nat.cast_pow];exact hsq'
      have av:((f ⟨n+a.1,by omega⟩+1)^2:ℕ)=(f ⟨n+b.1,by omega⟩+1)^2 :=
       Nat.cast_injective hq
      have:f ⟨n+a.1,by omega⟩=f ⟨n+b.1,by omega⟩:=by nlinarith
      simp [v',w',this]
    ·
     intro x hx
     rcases y4.mp hx with hx | hx
     ·
      rcases _J.mp hx with ⟨k,_,rfl⟩
      let idx:Fin (2*(n+1)):=⟨k.1+1,by omega⟩
      have hne:(0:Fin (2*(n+1)))≠idx:=fun h=>by
       have:=_Z Fin.val h;dsimp [idx] at this;omega
      have heq:qh (Fin.cases (w' k) aa) v' 0^2 =
        qh (Fin.cases (w' k) aa) v' idx^2:=by
       congr 1;simp only [qh,idx];have ak:(0:Fin (2*(n+1))).1 < n+1:=Nat.zero_lt_succ n;have ap:(⟨(0:Fin (2*(n+1))).1,ak⟩:Fin (n+1))=0:=rfl;rw [dif_pos ak,ap,_l]
       by_cases hk:k.1 < n
       ·
        have hlt:k.1+1 < n+1:=by omega
        rw [dif_pos hlt];have hsk:(⟨k.1+1,hlt⟩:Fin (n+1))=(⟨k.1,hk⟩:Fin n).succ:=rfl;rw [hsk,_m]
       ·
        have hge:¬ k.1+1 < n+1:=by omega
        rw [y1 hge];dsimp only [v'];congr 1;ext;dsimp;omega
      dsimp only [kq];rw [ks _ hne heq,z0 _ _ hne heq];ring
     ·
      rcases _J.mp hx with ⟨j,_,rfl⟩
      let u1:Fin (n+1)→qa:=Fin.cases (qi*v' j) aa;let σv:Equiv.Perm (Fin (n+1)):=Equiv.swap 0 j;let v1:Fin (n+1)→qa:=v'∘σv;have ai:qH (n+1) u1 v'=qH (n+1) u1 v1:=(kB (n+1) σv u1 v').symm;let τ:Equiv.Perm (Fin (2*(n+1))) :=
       Equiv.swap ⟨n+1,by omega⟩ ⟨n+1+j.1,by omega⟩
      have ac:qh u1 v1=qh u1 v'∘τ:=by
       funext i;simp only [_2,qh,v1,σv,τ];have hi_lt:i.1 < 2*(n+1):=i.2
       by_cases hi:i.1 < n+1
       ·
        have h1:i≠⟨n+1,by omega⟩:=fun h=>by
         have:=_Z Fin.val h;dsimp at this;omega
        have h2:i≠⟨n+1+j.1,by omega⟩:=fun h=>by
         have:=_Z Fin.val h;dsimp at this;omega
        rw [_3 h1 h2,dif_pos hi,dif_pos hi]
       ·
        rw [y1 hi]
        by_cases hj0:i.1 - (n+1)=0
        ·
         have af:i=⟨n+1,by omega⟩:=_b (by dsimp;omega)
         have hsw:Equiv.swap (⟨n+1,by omega⟩:Fin (2*(n+1))) ⟨n+1+j.1,by omega⟩ i =
           ⟨n+1+j.1,by omega⟩:=by rw [af];exact _4 _ _
         rw [hsw,y1 (by dsimp;omega)]
         have h0:(⟨i.1 - (n+1),by omega⟩:Fin (n+1))=0:=by ext;dsimp;omega
         rw [h0,_4];congr 1;ext;dsimp;omega
        ·
         by_cases hjj:i.1 - (n+1)=j.1
         ·
          have af:i=⟨n+1+j.1,by omega⟩:=_b (by dsimp;omega)
          have hsw:Equiv.swap (⟨n+1,by omega⟩:Fin (2*(n+1))) ⟨n+1+j.1,by omega⟩ i =
            ⟨n+1,by omega⟩:=by rw [af];exact _5 _ _
          rw [hsw,y1 (by dsimp;omega)]
          have aq:(⟨i.1 - (n+1),by omega⟩:Fin (n+1))=j:=by ext;dsimp;omega
          rw [aq,_5];congr 1;ext;dsimp;omega
         ·
          have h1:i≠⟨n+1,by omega⟩:=fun h=>hj0 (by
           have:=_Z Fin.val h;dsimp at this;omega)
          have h2:i≠⟨n+1+j.1,by omega⟩:=fun h=>hjj (by
           have:=_Z Fin.val h;dsimp at this;omega)
          rw [_3 h1 h2,y1 hi];have h1':(⟨i.1 - (n+1),by omega⟩:Fin (n+1))≠0:=fun h=>hj0 (by
           have:=_Z Fin.val h;dsimp at this;omega)
          have h2':(⟨i.1 - (n+1),by omega⟩:Fin (n+1))≠j:=fun h=>hjj (by
           have:=_Z Fin.val h;dsimp at this;omega)
          rw [_3 h1' h2']
      have ag:(Equiv.Perm.sign τ:qa)≠0:=by
       rcases m8 (Equiv.Perm.sign τ) with h | h <;> simp [h]
      have ad:(∏ i:Fin (2*(n+1)),qh u1 v1 i) =
        ∏ i:Fin (2*(n+1)),qh u1 v' i:=by
       rw [ac];exact Equiv.prod_comp τ (qh u1 v')
      suffices h0:qH (n+1) u1 v1*qM (fun i=>qh u1 v1 i^2) =
        (-1)^((n+1)*n / 2)*(q - qi)^(n+1) *
        (∏ i:Fin (2*(n+1)),qh u1 v1 i) *
        alt (muA (n+1)) (fun i=>qh u1 v1 i^2) by
       dsimp only [kq];rw [n6];apply mul_left_cancel₀ ag;have ah:qM (fun i=>qh u1 v1 i^2) =
         (Equiv.Perm.sign τ:qa)*qM (fun i=>qh u1 v' i^2):=by
        have:=zq τ (fun i=>qh u1 v' i^2)
        simpa only [ac,Function.comp_def] using this
       have ar:alt (muA (n+1)) (fun i=>qh u1 v1 i^2) =
         (Equiv.Perm.sign τ:qa)*alt (muA (n+1)) (fun i=>qh u1 v' i^2):=by
        have:=zb (muA (n+1)) τ (fun i=>qh u1 v' i^2)
        simpa only [ac,Function.comp_def] using this
       rw [ai];linear_combination h0 - qH (n+1) u1 v1*ah +
        ((-1)^((n+1)*n / 2)*(q - qi)^(n+1) *
         (∏ i:Fin (2*(n+1)),qh u1 v' i))*ar +
        ((-1)^((n+1)*n / 2)*(q - qi)^(n+1) *
         alt (muA (n+1)) (fun i=>qh u1 v1 i^2))*ad
      exact wh n u1 v1 (by simp [u1,v1,σv]) (ih _ _)
  have as:Fin.cases (u 0) (fun i:Fin n =>
    (if h:i.1 < n then u ⟨i.1+1,by omega⟩ else v ⟨i.1 - n,by omega⟩))=u:=by
   funext i;refine Fin.cases rfl (fun i'=>by rw [_m,dif_pos i'.2];rfl) i
  have ah:(fun j:Fin (n+1) =>
    (if h:n+j.1 < n then u ⟨n+j.1+1,by omega⟩ else v ⟨n+j.1 - n,by omega⟩))=v:=by
   funext j;simp only [show ¬ n+j.1 < n by omega,↓reduceDIte];congr 1;ext;dsimp;omega
  dsimp only [kq] at ae;rw [as,ah,n6] at ae;exact ae
lemma wB (n:ℕ) (u v:Fin (n+1)→qa) (hu0:u 0=q*v 0) :
  qH (n+1) u v =
   wtC (q*v 0) (v 0)*(∏ j:Fin n,wtA (q*v 0) (v j.succ)) *
   (∏ i:Fin n,wtA (u i.succ) (v 0))*qH n (u∘Fin.succ) (v∘Fin.succ):=by
 let aa:Equiv.Perm (Fin (n+1)):=Equiv.ofBijective Fin.rev ⟨Fin.rev_injective,Fin.rev_surjective⟩;have ag:=(kB (n+1) aa u v).symm;rw [ag];unfold qH;rw [qv];have ad:(v∘aa) (Fin.last n)=v 0:=by
  change v (Fin.rev (Fin.last n))=v 0;rw [Fin.rev_last]
 have hu0':(fun _:Fin 1=>u 0)=fun _=>q*(v∘aa) (Fin.last n):=by
  funext _;rw [ad,hu0]
 simp_rw [hu0',kv];rw [sum_eq_single (Function.update (fun _=>false) (Fin.last n) true)]
 ·
  rw [y2 rfl,qB];have hTL:Function.update (fun _:Fin (n+1)=>false) (Fin.last n) true (Fin.last n)=true:=by simp
  have hTc:Function.update (fun _:Fin (n+1)=>false) (Fin.last n) true∘Fin.castSucc=fun _=>false:=by
   funext j;simp [Fin.ne_of_lt (Fin.castSucc_lt_last j)]
  simp_rw [hTL,hTc,const_comp,kS,ad];rw [sum_eq_single (fun _=>true)]
  ·
   rw [y2 rfl];let ac:Equiv.Perm (Fin n):=Equiv.ofBijective Fin.rev ⟨Fin.rev_injective,Fin.rev_surjective⟩;have ae:(v∘aa)∘Fin.castSucc=(v∘Fin.succ)∘ac:=by
    funext j;change v (Fin.rev j.castSucc)=v (Fin.rev j).succ;congr 1;ext;simp [_c];omega
   have af:qd n n (u∘Fin.succ) ((v∘aa)∘Fin.castSucc)
     (fun _=>false) (fun _=>false) (fun _=>true) (fun _=>true) =
     qH n (u∘Fin.succ) (v∘Fin.succ):=by
    rw [ae];exact kB n ac (u∘Fin.succ) (v∘Fin.succ)
   have ab:(∏ j:Fin n,wtA (q*v 0) ((v∘aa) j.castSucc)) =
     ∏ j:Fin n,wtA (q*v 0) (v j.succ):=by
    have:(fun j:Fin n=>wtA (q*v 0) ((v∘aa) j.castSucc)) =
      (fun j:Fin n=>wtA (q*v 0) (v (ac j).succ)):=by
     funext j;exact _Z (wtA (q*v 0)) (congrFun ae j)
    rw [this];exact Equiv.prod_comp ac (fun j:Fin n=>wtA (q*v 0) (v j.succ))
   rw [af,ab];unfold qH;simp only [_2];ring
  · intro m _ hne;rw [y3 hne,x4]
  · intro h;exact absurd (_F _) h
 · intro m _ hne;rw [y3 hne,x5]
 · intro h;exact absurd (_F _) h
lemma kl (R:ℕ) (u:Fin R→qa) (b:qa)
  (R_bd:Fin R→Bool) (b0:Bool) :
  qd R 1 u (fun _=>b) (fun _=>false) (fun _=>true) R_bd (fun _=>b0) =
  if b0=true∧R_bd=fun _=>false then ∏ i:Fin R,wtB (u i) b else 0:=by
 cases b0
 ·
  simp only [_a,false_and,↓reduceIte]
  induction R with
  | zero=>rw [zj];simp
  | succ R ih =>
   rw [qv];let e1:(Fin 1→Bool) ≃ Bool :=
    {toFun:=fun f=>f 0,invFun:=fun x _=>x
     left_inv:=fun f=>by funext i;fin_cases i;rfl
     right_inv:=fun _=>rfl }
   rw [← e1.symm.sum_comp,_0];simp_rw [q8];have he1:∀ x:Bool,e1.symm x=fun _=>x:=fun _=>rfl;simp_rw [he1]
   cases hr:R_bd 0 <;> simp [wtV,ih]
 · simpa using kc R u b R_bd
lemma kt (R:ℕ) (u:Fin R→qa) (b:qa)
  (L_bd:Fin R→Bool) (b0:Bool) :
  qd R 1 u (fun _=>b) L_bd (fun _=>true) (fun _=>true) (fun _=>b0) =
  if b0=true∧L_bd=fun _=>true then ∏ i:Fin R,wtA (u i) b else 0:=by
 cases b0
 ·
  simp only [_a,false_and,↓reduceIte]
  induction R with
  | zero=>rw [zj];simp
  | succ R ih =>
   rw [qv];let e1:(Fin 1→Bool) ≃ Bool :=
    {toFun:=fun f=>f 0,invFun:=fun x _=>x
     left_inv:=fun f=>by funext i;fin_cases i;rfl
     right_inv:=fun _=>rfl }
   rw [← e1.symm.sum_comp,_0];simp_rw [q8];have he1:∀ x:Bool,e1.symm x=fun _=>x:=fun _=>rfl;simp_rw [he1]
   cases hl:L_bd 0 <;> simp [wtV,ih]
 · simpa using kS R u b L_bd
lemma zY {n:ℕ} (v:Fin (n+1)→qa) :
  (qo v∘Fin.succ)∘Fin.castSucc=qo (v∘Fin.succ):=by
 funext j;simp only [_2,qo];have hj2:j.1 < 2*n:=j.2
 by_cases hj:j.1 < n
 ·
  have hlt:j.1+1 < n+1:=by omega
  simp only [_d,_f,hlt,hj,↓reduceDIte];rfl
 ·
  have hge:¬ j.1+1 < n+1:=by omega
  simp only [_d,_f,hge,hj,↓reduceDIte];congr 1;ext;dsimp;omega
lemma k0 {n:ℕ} (b:Fin (n+1)→Bool) :
  (qI b∘Fin.succ)∘Fin.castSucc=qI (b∘Fin.succ):=by
 funext j;simp only [_2,qI];have hj2:j.1 < 2*n:=j.2
 by_cases hj:j.1 < n
 ·
  have hlt:j.1+1 < n+1:=by omega
  simp only [_d,_f,hlt,hj,↓reduceDIte];rfl
 ·
  have hge:¬ j.1+1 < n+1:=by omega
  simp only [_d,_f,hge,hj,↓reduceDIte];congr 2;ext;dsimp;omega
lemma kJ (n:ℕ) (u v:Fin (n+1)→qa) (hu0:u 0=qi*v 0) :
  qE (n+1) u v =
   wtC (qi*v 0) (v 0)*wtB (qi*v 0) (v 0) *
   (∏ j:Fin n,wtB (qi*v 0) (v j.succ))^2 *
   (∏ i:Fin n,wtB (u i.succ) (v 0))^2 *
   qE n (u∘Fin.succ) (v∘Fin.succ):=by
 unfold qE;have hcast:2*(n+1)=(2*n+1)+1:=by omega
 have ad:∀ b:Fin (n+1)→Bool,
   qd (n+1) (2*(n+1)) u (qo v)
    (fun _=>false) (fun _=>false) (fun _=>true) (qI b) =
   if b 0=true then
    wtC (qi*v 0) (v 0)*(∏ j:Fin (2*n+1),wtB (qi*v 0) (qo v j.succ)) *
    (∏ i:Fin n,wtB (u i.succ) (v 0))^2 *
    qd n (2*n) (u∘Fin.succ) (qo (v∘Fin.succ))
     (fun _=>false) (fun _=>false) (fun _=>true) (qI (b∘Fin.succ))
   else 0:=by
  intro b;rw [qv];have hc0:qo v 0=v 0:=by simp [qo]
  have hu0':(fun _:Fin 1=>u 0)=fun _=>qi*qo v 0:=by
   funext _;rw [hc0,hu0]
  have hfr:∀ m:Fin (2*(n+1))→Bool,
    qd 1 (2*(n+1)) (fun _=>u 0) (qo v)
     (fun _=>false) (fun _=>false) (fun _=>true) m =
    if m=Function.update (fun _=>false) 0 true then
     wtC (qi*qo v 0) (qo v 0) *
     ∏ j:Fin (2*n+1),wtB (qi*qo v 0) (qo v j.succ)
    else 0:=fun m=>by rw [hu0'];exact zP (2*n+1) (qo v) m
  simp_rw [hfr];rw [sum_eq_single (Function.update (fun _:Fin (2*(n+1))=>false) 0 true)]
  ·
   rw [y2 rfl];rw [show qd n (2*(n+1)) (u∘Fin.succ) (qo v) ((fun _=>false)∘Fin.succ)
      (Function.update (fun _=>false) 0 true) ((fun _=>true)∘Fin.succ) (qI b) =
     qd n ((2*n+1)+1) (u∘Fin.succ) (qo v) ((fun _=>false)∘Fin.succ)
      (Function.update (fun _=>false) 0 true) ((fun _=>true)∘Fin.succ) (qI b) from rfl]
   rw [qX];have hT0:Function.update (fun _:Fin ((2*n+1)+1)=>false) 0 true 0=true:=by simp
   have hTs:Function.update (fun _:Fin ((2*n+1)+1)=>false) 0 true∘Fin.succ=fun _=>false:=by
    funext j;simp [Fin.succ_ne_zero]
   have hb0:qI b 0=b 0:=by simp [qI]
   simp_rw [hc0,hT0,hTs,hb0,const_comp,kl]
   cases hb0v:b 0
   · simp
   ·
    simp only [true_and,↓reduceIte];rw [sum_eq_single (fun _=>false)]
    ·
     rw [y2 rfl,qB];have aa:(qo v∘Fin.succ) (Fin.last (2*n))=v 0:=by
      simp only [_2,qo,_d,_g];rw [y1 (by omega)];congr 1;ext;dsimp;omega
     have ab:(qI b∘Fin.succ) (Fin.last (2*n))=false:=by
      simp only [_2,qI,_d,_g];rw [y1 (by omega)]
      have h0:(⟨2*(n+1) - 1 - (2*n+1),by omega⟩:Fin (n+1))=0:=by ext;dsimp;omega
      rw [h0,hb0v];rfl
     simp_rw [aa,ab,const_comp,kg];rw [sum_eq_single (fun _=>true)]
     · rw [y2 rfl,zY,k0];simp only [_2];ring
     · intro m _ hne;rw [y3 hne,x4]
     · intro h;exact absurd (_F _) h
    · intro m _ hne;rw [y3 hne,x5]
    · intro h;exact absurd (_F _) h
  · intro m _ hne;rw [y3 hne,x5]
  · intro h;exact absurd (_F _) h
 simp_rw [ad];let eB:(Fin (n+1)→Bool) ≃ Bool×(Fin n→Bool) :=
  {toFun:=fun b=>(b 0,b∘Fin.succ)
   invFun:=fun p i=>Fin.cases p.1 p.2 i
   left_inv:=fun b=>by funext i;refine Fin.cases rfl (fun _=>rfl) i
   right_inv:=fun ⟨_,_⟩=>rfl }
 rw [← eB.symm.sum_comp,_1,_0];simp only [eB,Equiv.coe_fn_symm_mk,_l,_a,↓reduceIte,
  sum_const_zero,x6]
 have ae:∀ r:Fin n→Bool,(fun i=>Fin.cases true r i)∘Fin.succ=r:=fun r=>by
  funext i;rfl
 simp_rw [ae,← _G];have ac:(∏ j:Fin (2*n+1),wtB (qi*v 0) (qo v j.succ)) =
   wtB (qi*v 0) (v 0)*(∏ j:Fin n,wtB (qi*v 0) (v j.succ))^2:=by
  rw [_j];have af:qo v (Fin.last (2*n)).succ=v 0:=by
   simp only [qo,_d,_g];rw [y1 (by omega)];congr 1;ext;dsimp;omega
  rw [af];have ag:(∏ j:Fin (2*n),wtB (qi*v 0) (qo v j.castSucc.succ)) =
    (∏ j:Fin n,wtB (qi*v 0) (v j.succ))^2:=by
   have heq:(fun j:Fin (2*n)=>wtB (qi*v 0) (qo v j.castSucc.succ)) =
     (fun j:Fin (2*n)=>wtB (qi*v 0) (qo (v∘Fin.succ) j)):=by
    funext j;exact _Z (wtB (qi*v 0)) (congrFun (zY v) j)
   rw [heq,← prod_filter_mul_prod_filter_not univ (fun j:Fin (2*n)=>j.1 < n),sq];congr 1
   ·
    refine (prod_bij (fun (j:Fin n) _=>(⟨j.1,by omega⟩:Fin (2*n)))
     (fun j _=>by simp [j.2])
     (fun a _ b _ h=>_b (by simpa using _Z Fin.val h))
     (fun j hj=>⟨⟨j.1,(_I.mp hj).2⟩,_F _,rfl⟩)
     (fun j _=>by simp [qo,j.2])).symm
   ·
    refine (prod_bij (fun (j:Fin n) _=>(⟨2*n - 1 - j.1,by omega⟩:Fin (2*n)))
     (fun j _=>by simp;omega)
     (fun a _ b _ h=>_b (by have:=_Z Fin.val h;dsimp at this;omega))
     (fun j hj=>⟨⟨2*n - 1 - j.1,by have:=(_I.mp hj).2;omega⟩,
      _F _,by ext;dsimp;have:=(_I.mp hj).2;omega⟩)
     (fun j _=>by
      have hge:¬ 2*n - 1 - j.1 < n:=by omega
      simp only [qo,hge,↓reduceDIte,_2];congr 2;ext;dsimp;omega)).symm
  rw [ag];ring
 rw [ac];ring
lemma wU (n:ℕ) (u v:Fin (n+1)→qa) (hu0:u 0=q*v 0) :
  qE (n+1) u v =
   wtC (q*v 0) (v 0)*wtA (q*v 0) (v 0) *
   (∏ j:Fin n,wtA (q*v 0) (v j.succ))^2 *
   (∏ i:Fin n,wtA (u i.succ) (v 0))^2 *
   qE n (u∘Fin.succ) (v∘Fin.succ):=by
 unfold qE;have ad:∀ b:Fin (n+1)→Bool,
   qd (n+1) (2*(n+1)) u (qo v)
    (fun _=>false) (fun _=>false) (fun _=>true) (qI b) =
   if b 0=false then
    (∏ j:Fin (2*n+1),wtA (q*v 0) (qo v j.castSucc))*wtC (q*v 0) (v 0) *
    (∏ i:Fin n,wtA (u i.succ) (v 0))^2 *
    qd n (2*n) (u∘Fin.succ) (qo (v∘Fin.succ))
     (fun _=>false) (fun _=>false) (fun _=>true) (qI (b∘Fin.succ))
   else 0:=by
  intro b;rw [qv];have aa:qo v (Fin.last (2*n+1))=v 0:=by
   simp only [qo,_g];rw [y1 (by omega)];congr 1;ext;dsimp;omega
  have hu0':(fun _:Fin 1=>u 0)=fun _=>q*qo v (Fin.last (2*n+1)):=by
   funext _;rw [aa,hu0]
  let m0:Fin (2*(n+1))→Bool:=Function.update (fun _=>false) (Fin.last (2*n+1)) true;have hfr:∀ m:Fin (2*(n+1))→Bool,
    qd 1 (2*(n+1)) (fun _=>u 0) (qo v)
     (fun _=>false) (fun _=>false) (fun _=>true) m =
    if m=m0 then
     (∏ j:Fin (2*n+1),wtA (q*qo v (Fin.last (2*n+1))) (qo v j.castSucc)) *
     wtC (q*qo v (Fin.last (2*n+1))) (qo v (Fin.last (2*n+1)))
    else 0:=fun m=>by rw [hu0'];exact kv (2*n+1) (qo v) m
  simp_rw [hfr];rw [sum_eq_single m0]
  ·
   rw [y2 rfl];rw [show qd n (2*(n+1)) (u∘Fin.succ) (qo v) ((fun _=>false)∘Fin.succ)
      m0 ((fun _=>true)∘Fin.succ) (qI b) =
     qd n ((2*n+1)+1) (u∘Fin.succ) (qo v) ((fun _=>false)∘Fin.succ)
      m0 ((fun _=>true)∘Fin.succ) (qI b) from rfl]
   rw [qB];have hTL:m0 (Fin.last (2*n+1))=true:=by simp [m0]
   have hTc:m0∘Fin.castSucc=fun _=>false:=by
    funext j;simp [m0,Fin.ne_of_lt (Fin.castSucc_lt_last j)]
   have ab:qI b (Fin.last (2*n+1))=!(b 0):=by
    simp only [qI,_g];rw [y1 (by omega)]
    congr 2;ext;dsimp;omega
   simp_rw [aa,hTL,hTc,ab,const_comp,kt]
   cases hb0v:b 0
   ·
    simp only [_8,true_and,↓reduceIte];rw [sum_eq_single (fun _=>true)]
    ·
     rw [y2 rfl,qX];have hc0:(qo v∘Fin.castSucc) 0=v 0:=by simp [qo]
     have hb0:(qI b∘Fin.castSucc) 0=false:=by simp [qI,hb0v]
     simp_rw [hc0,hb0,zv];rw [sum_eq_single (fun _=>false)]
     ·
      rw [y2 rfl];have hce:(qo v∘Fin.castSucc)∘Fin.succ=qo (v∘Fin.succ):=by
       funext j;exact congrFun (zY v) j
      have hbe:(qI b∘Fin.castSucc)∘Fin.succ=qI (b∘Fin.succ):=by
       funext j;exact congrFun (k0 b) j
      rw [hce,hbe];simp only [Function.comp_def];ring
     · intro m _ hne;rw [y3 hne,x5]
     · intro h;exact absurd (_F _) h
    · intro m _ hne;rw [y3 hne,x4]
    · intro h;exact absurd (_F _) h
   · simp
  · intro m _ hne;rw [y3 hne,x5]
  · intro h;exact absurd (_F _) h
 simp_rw [ad];let eB:(Fin (n+1)→Bool) ≃ Bool×(Fin n→Bool) :=
  {toFun:=fun b=>(b 0,b∘Fin.succ)
   invFun:=fun p i=>Fin.cases p.1 p.2 i
   left_inv:=fun b=>by funext i;refine Fin.cases rfl (fun _=>rfl) i
   right_inv:=fun ⟨_,_⟩=>rfl }
 rw [← eB.symm.sum_comp,_1,_0];simp only [eB,Equiv.coe_fn_symm_mk,_l,Bool.true_eq_false,↓reduceIte,
  sum_const_zero,x7]
 have ae:∀ r:Fin n→Bool,(fun i=>Fin.cases false r i)∘Fin.succ=r:=fun r=>by
  funext i;rfl
 simp_rw [ae,← _G];have ac:(∏ j:Fin (2*n+1),wtA (q*v 0) (qo v j.castSucc)) =
   wtA (q*v 0) (v 0)*(∏ j:Fin n,wtA (q*v 0) (v j.succ))^2:=by
  rw [_h];have hc0:qo v (0:Fin (2*n+1)).castSucc=v 0:=by simp [qo]
  rw [hc0];have af:(∏ j:Fin (2*n),wtA (q*v 0) (qo v j.succ.castSucc)) =
    (∏ j:Fin n,wtA (q*v 0) (v j.succ))^2:=by
   have heq:(fun j:Fin (2*n)=>wtA (q*v 0) (qo v j.succ.castSucc)) =
     (fun j:Fin (2*n)=>wtA (q*v 0) (qo (v∘Fin.succ) j)):=by
    funext j;exact _Z (wtA (q*v 0)) (congrFun (zY v) j)
   rw [heq,← prod_filter_mul_prod_filter_not univ (fun j:Fin (2*n)=>j.1 < n),sq];congr 1
   ·
    refine (prod_bij (fun (j:Fin n) _=>(⟨j.1,by omega⟩:Fin (2*n)))
     (fun j _=>by simp [j.2])
     (fun a _ b _ h=>_b (by simpa using _Z Fin.val h))
     (fun j hj=>⟨⟨j.1,(_I.mp hj).2⟩,_F _,rfl⟩)
     (fun j _=>by simp [qo,j.2])).symm
   ·
    refine (prod_bij (fun (j:Fin n) _=>(⟨2*n - 1 - j.1,by omega⟩:Fin (2*n)))
     (fun j _=>by simp;omega)
     (fun a _ b _ h=>_b (by have:=_Z Fin.val h;dsimp at this;omega))
     (fun j hj=>⟨⟨2*n - 1 - j.1,by have:=(_I.mp hj).2;omega⟩,
      _F _,by ext;dsimp;have:=(_I.mp hj).2;omega⟩)
     (fun j _=>by
      have hge:¬ 2*n - 1 - j.1 < n:=by omega
      simp only [qo,hge,↓reduceDIte,_2];congr 2;ext;dsimp;omega)).symm
  rw [af]
 rw [ac];ring
lemma kP (n:ℕ) (u1 v1:Fin (n+1)→qa)
  (hih:qE n (u1∘Fin.succ) (v1∘Fin.succ) *
    qM (fun i=>qh (u1∘Fin.succ) (v1∘Fin.succ) i^2) =
   (-1)^(n*(n - 1) / 2)*(q - qi)^n*qH n (u1∘Fin.succ) (v1∘Fin.succ) *
    alt (muB n) (fun i=>qh (u1∘Fin.succ) (v1∘Fin.succ) i^2))
  (hcase:u1 0=qi*v1 0∨u1 0=q*v1 0) :
  qE (n+1) u1 v1*qM (fun i=>qh u1 v1 i^2) =
  (-1)^((n+1)*n / 2)*(q - qi)^(n+1)*qH (n+1) u1 v1 *
   alt (muB (n+1)) (fun i=>qh u1 v1 i^2):=by
 let π:=(zE n).symm;have hπ_nz:(Equiv.Perm.sign π:qa)≠0:=by
  rcases m8 (Equiv.Perm.sign π) with h | h <;> simp [h]
 apply mul_left_cancel₀ hπ_nz;let y:Fin (2*(n+1))→qa:=fun i=>qh u1 v1 (π i)^2;have hv_π:qM y=(Equiv.Perm.sign π:qa)*qM (fun i=>qh u1 v1 i^2) :=
  zq π (fun i=>qh u1 v1 i^2)
 have ha_π:alt (muB (n+1)) y =
   (Equiv.Perm.sign π:qa)*alt (muB (n+1)) (fun i=>qh u1 v1 i^2) :=
  zb (muB (n+1)) π (fun i=>qh u1 v1 i^2)
 have af:=zX u1 v1;have hy0:y 0=v1 0^2:=by
  dsimp only [y];rw [show qh u1 v1 (π 0)=v1 0 from af.1]
 have al:(fun k:Fin (2*n)=>y ⟨k.1+2,by omega⟩) =
   (fun k:Fin (2*n)=>qh (u1∘Fin.succ) (v1∘Fin.succ) k^2):=by
  funext k;dsimp only [y];rw [show qh u1 v1 (π ⟨k.1+2,by omega⟩) =
   qh (u1∘Fin.succ) (v1∘Fin.succ) k from af.2.2 k]
 have hyk:∀ k:Fin (2*n),y ⟨k.1+2,by omega⟩ =
   qh (u1∘Fin.succ) (v1∘Fin.succ) k^2:=fun k=>congrFun al k
 have an:(Equiv.Perm.sign π:qa) *
   (qE (n+1) u1 v1*qM (fun i=>qh u1 v1 i^2)) =
   qE (n+1) u1 v1*qM y:=by rw [hv_π];ring
 have ao:(Equiv.Perm.sign π:qa) *
   ((-1)^((n+1)*n / 2)*(q - qi)^(n+1)*qH (n+1) u1 v1 *
    alt (muB (n+1)) (fun i=>qh u1 v1 i^2)) =
   (-1)^((n+1)*n / 2)*(q - qi)^(n+1)*qH (n+1) u1 v1 *
    alt (muB (n+1)) y:=by rw [ha_π];ring
 rw [an,ao];have ai:(fun j:Fin (2*n)=>muB (n+1) ⟨j.1,by omega⟩)=muB n:=by funext j;rfl
 rcases hcase with hu10 | hu10
 ·
  have hy1:y 1=qi^2*v1 0^2:=by
   dsimp only [y];rw [show qh u1 v1 (π 1)=u1 0 from af.2.1,hu10,n9]
  have ad:=kQ y;simp_rw [hy0,hy1,hyk] at ad;have aa:=zr (N:=2*n) (r:=2) (muB (n+1))
   (by simp [muB]) (by simp [muB,Nat.mod_eq_of_lt (show 1 < 2*(n+1) by omega)]) (vu n)
   y (v1 0^2) (qi^2) k7 hy0 hy1
  simp_rw [hyk] at aa;rw [ai] at aa;have aj:=kJ n u1 v1 hu10;have ak:=kC n u1 v1 hu10;have ag:(∏ j:Fin n,wtB (qi*v1 0) (v1 j.succ)) *
    (∏ i:Fin n,wtB (u1 i.succ) (v1 0)) =
    (-1)^n*∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - q^2*v1 0^2):=by
   simp_rw [zC,zD,_M,prod_const,
    _Q,_R]
   have am:q^n*(-qi)^n=(-1)^n:=by
    rw [← n9];congr 1;linear_combination -q5
   have ab:(∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - q^2*v1 0^2)) =
     (∏ i:Fin n,(u1 i.succ^2 - q^2*v1 0^2)) *
     (∏ j:Fin n,(v1 j.succ^2 - q^2*v1 0^2)):=by
    rw [← prod_filter_mul_prod_filter_not univ (fun k:Fin (2*n)=>k.1 < n)];congr 1
    ·
     refine (prod_bij (fun (i:Fin n) _=>(⟨i.1,by omega⟩:Fin (2*n)))
      (fun i _=>by simp [i.2])
      (fun a _ b _ h=>_b (by simpa using _Z Fin.val h))
      (fun k hk=>⟨⟨k.1,(_I.mp hk).2⟩,_F _,rfl⟩)
      (fun i _=>by simp [qh,i.2])).symm
    ·
     refine (prod_bij (fun (j:Fin n) _=>(⟨n+j.1,by omega⟩:Fin (2*n)))
      (fun j _=>by simp)
      (fun a _ b _ h=>_b (by have:=_Z Fin.val h;dsimp at this;omega))
      (fun k hk=>⟨⟨k.1 - n,by have:=(_I.mp hk).2;omega⟩,
       _F _,by ext;dsimp;have:=(_I.mp hk).2;omega⟩)
      (fun j _=>by
       have hge:¬ (n+j.1) < n:=by omega
       simp only [qh,hge,↓reduceDIte,_2];congr 3;ext;dsimp;omega)).symm
   rw [ab];linear_combination
    ((∏ j:Fin n,(v1 j.succ^2 - q^2*v1 0^2)) *
     (∏ i:Fin n,(u1 i.succ^2 - q^2*v1 0^2)))*am
  have ac:(∏ k:Fin (2*n),((qh (u1∘Fin.succ) (v1∘Fin.succ) k^2)^3 - (v1 0^2)^3)) =
    (∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - v1 0^2) *
     (qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - qi^2*v1 0^2)) *
    (∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - q^2*v1 0^2)):=by
   rw [← _M];refine _L rfl fun k _=>zM _ _
  have ae:wtB (qi*v1 0) (v1 0)*(qi^2*v1 0^2 - v1 0^2) =
    (q - qi)*((qi^2)^2 - 1)*(v1 0^2)^2:=by
   unfold wtB;apply qa.ext <;> simp [sq] <;> ring
  rw [aj,ak,ad,aa,ac,w8,pow_add,p0]
  calc
   (wtC (qi*v1 0) (v1 0)*wtB (qi*v1 0) (v1 0) *
     (∏ j:Fin n,wtB (qi*v1 0) (v1 j.succ))^2 *
     (∏ i:Fin n,wtB (u1 i.succ) (v1 0))^2*qE n (u1∘Fin.succ) (v1∘Fin.succ)) *
     ((qi^2*v1 0^2 - v1 0^2) *
      (∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - v1 0^2) *
       (qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - qi^2*v1 0^2)) *
      qM (fun k=>qh (u1∘Fin.succ) (v1∘Fin.succ) k^2))
    = wtC (qi*v1 0) (v1 0)*(wtB (qi*v1 0) (v1 0)*(qi^2*v1 0^2 - v1 0^2)) *
     (∏ j:Fin n,wtB (qi*v1 0) (v1 j.succ))*(∏ i:Fin n,wtB (u1 i.succ) (v1 0)) *
     ((∏ j:Fin n,wtB (qi*v1 0) (v1 j.succ))*(∏ i:Fin n,wtB (u1 i.succ) (v1 0))) *
     (∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - v1 0^2) *
      (qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - qi^2*v1 0^2)) *
     (qE n (u1∘Fin.succ) (v1∘Fin.succ) *
      qM (fun k=>qh (u1∘Fin.succ) (v1∘Fin.succ) k^2)):=by ring
   _ = wtC (qi*v1 0) (v1 0)*((q - qi)*((qi^2)^2 - 1)*(v1 0^2)^2) *
     (∏ j:Fin n,wtB (qi*v1 0) (v1 j.succ))*(∏ i:Fin n,wtB (u1 i.succ) (v1 0)) *
     ((-1)^n*∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - q^2*v1 0^2)) *
     (∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - v1 0^2) *
      (qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - qi^2*v1 0^2)) *
     ((-1)^(n*(n - 1) / 2)*(q - qi)^n*qH n (u1∘Fin.succ) (v1∘Fin.succ) *
      alt (muB n) (fun k=>qh (u1∘Fin.succ) (v1∘Fin.succ) k^2)):=by
     rw [ae,ag,hih]
   _ = _:=by ring
 ·
  have hy1:y 1=q^2*v1 0^2:=by
   dsimp only [y];rw [show qh u1 v1 (π 1)=u1 0 from af.2.1,hu10,n9]
  have ad:=kQ y;simp_rw [hy0,hy1,hyk] at ad;have aa:=zr (N:=2*n) (r:=2) (muB (n+1))
   (by simp [muB]) (by simp [muB,Nat.mod_eq_of_lt (show 1 < 2*(n+1) by omega)]) (vu n)
   y (v1 0^2) (q^2) wS hy0 hy1
  simp_rw [hyk] at aa;rw [ai] at aa;have aj:=wU n u1 v1 hu10;have ak:=wB n u1 v1 hu10;have ah:(∏ j:Fin n,wtA (q*v1 0) (v1 j.succ)) *
    (∏ i:Fin n,wtA (u1 i.succ) (v1 0)) =
    (-1)^n*∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - qi^2*v1 0^2):=by
   simp_rw [z5,kO,_M,prod_const,
    _Q,_R]
   have am:(-qi)^n*q^n=(-1)^n:=by
    rw [← n9];congr 1;linear_combination -q5
   have ab:(∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - qi^2*v1 0^2)) =
     (∏ i:Fin n,(u1 i.succ^2 - qi^2*v1 0^2)) *
     (∏ j:Fin n,(v1 j.succ^2 - qi^2*v1 0^2)):=by
    rw [← prod_filter_mul_prod_filter_not univ (fun k:Fin (2*n)=>k.1 < n)];congr 1
    ·
     refine (prod_bij (fun (i:Fin n) _=>(⟨i.1,by omega⟩:Fin (2*n)))
      (fun i _=>by simp [i.2])
      (fun a _ b _ h=>_b (by simpa using _Z Fin.val h))
      (fun k hk=>⟨⟨k.1,(_I.mp hk).2⟩,_F _,rfl⟩)
      (fun i _=>by simp [qh,i.2])).symm
    ·
     refine (prod_bij (fun (j:Fin n) _=>(⟨n+j.1,by omega⟩:Fin (2*n)))
      (fun j _=>by simp)
      (fun a _ b _ h=>_b (by have:=_Z Fin.val h;dsimp at this;omega))
      (fun k hk=>⟨⟨k.1 - n,by have:=(_I.mp hk).2;omega⟩,
       _F _,by ext;dsimp;have:=(_I.mp hk).2;omega⟩)
      (fun j _=>by
       have hge:¬ (n+j.1) < n:=by omega
       simp only [qh,hge,↓reduceDIte,_2];congr 3;ext;dsimp;omega)).symm
   rw [ab];linear_combination
    ((∏ j:Fin n,(v1 j.succ^2 - qi^2*v1 0^2)) *
     (∏ i:Fin n,(u1 i.succ^2 - qi^2*v1 0^2)))*am
  have ac:(∏ k:Fin (2*n),((qh (u1∘Fin.succ) (v1∘Fin.succ) k^2)^3 - (v1 0^2)^3)) =
    (∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - v1 0^2) *
     (qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - q^2*v1 0^2)) *
    (∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - qi^2*v1 0^2)):=by
   rw [← _M];refine _L rfl fun k _=>by rw [zM];ring
  have ae:wtA (q*v1 0) (v1 0)*(q^2*v1 0^2 - v1 0^2) =
    (q - qi)*((q^2)^2 - 1)*(v1 0^2)^2:=by
   unfold wtA;apply qa.ext <;> simp [sq] <;> ring
  rw [aj,ak,ad,aa,ac,w8,pow_add,p0]
  calc
   (wtC (q*v1 0) (v1 0)*wtA (q*v1 0) (v1 0) *
     (∏ j:Fin n,wtA (q*v1 0) (v1 j.succ))^2 *
     (∏ i:Fin n,wtA (u1 i.succ) (v1 0))^2*qE n (u1∘Fin.succ) (v1∘Fin.succ)) *
     ((q^2*v1 0^2 - v1 0^2) *
      (∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - v1 0^2) *
       (qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - q^2*v1 0^2)) *
      qM (fun k=>qh (u1∘Fin.succ) (v1∘Fin.succ) k^2))
    = wtC (q*v1 0) (v1 0)*(wtA (q*v1 0) (v1 0)*(q^2*v1 0^2 - v1 0^2)) *
     (∏ j:Fin n,wtA (q*v1 0) (v1 j.succ))*(∏ i:Fin n,wtA (u1 i.succ) (v1 0)) *
     ((∏ j:Fin n,wtA (q*v1 0) (v1 j.succ))*(∏ i:Fin n,wtA (u1 i.succ) (v1 0))) *
     (∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - v1 0^2) *
      (qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - q^2*v1 0^2)) *
     (qE n (u1∘Fin.succ) (v1∘Fin.succ) *
      qM (fun k=>qh (u1∘Fin.succ) (v1∘Fin.succ) k^2)):=by ring
   _ = wtC (q*v1 0) (v1 0)*((q - qi)*((q^2)^2 - 1)*(v1 0^2)^2) *
     (∏ j:Fin n,wtA (q*v1 0) (v1 j.succ))*(∏ i:Fin n,wtA (u1 i.succ) (v1 0)) *
     ((-1)^n*∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - qi^2*v1 0^2)) *
     (∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - v1 0^2) *
      (qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - q^2*v1 0^2)) *
     ((-1)^(n*(n - 1) / 2)*(q - qi)^n*qH n (u1∘Fin.succ) (v1∘Fin.succ) *
      alt (muB n) (fun k=>qh (u1∘Fin.succ) (v1∘Fin.succ) k^2)):=by
     rw [ae,ah,hih]
   _ = _:=by ring
def zK (n:ℕ) (w:Fin (2*n+1)→qa) (t:qa):qa :=
 let u':Fin (n+1)→qa:=Fin.cases t (fun i=>w ⟨i.1,by omega⟩)
 let v':Fin (n+1)→qa:=fun j=>w ⟨n+j.1,by omega⟩
 qE (n+1) u' v'*qM (fun i=>qh u' v' i^2) -
 (-1)^((n+1)*n / 2)*(q - qi)^(n+1)*qH (n+1) u' v' *
  alt (muB (n+1)) (fun i=>qh u' v' i^2)
theorem wi (n:ℕ) (u v:Fin n→qa) :
  qE n u v*qM (fun i=>qh u v i^2) =
  (-1)^(n*(n - 1) / 2)*(q - qi)^n*qH n u v *
   alt (muB n) (fun i=>qh u v i^2):=by
 induction n with
 | zero =>
  have hZ:qE 0 u v=1:=by
   unfold qE qd;simp [qQ,q6]
  have hA:qH 0 u v=1:=by
   unfold qH qd;simp [qQ,q6]
  have hV:qM (fun i:Fin 0=>qh u v i^2)=1:=by unfold qM;simp
  have hB:alt (muB 0) (fun i:Fin 0=>qh u v i^2)=1:=by unfold alt;simp
  rw [hZ,hA,hV,hB];simp
 | succ n ih =>
  have ag:zK n (fun k=>if h:k.1 < n then u ⟨k.1+1,by omega⟩ else v ⟨k.1 - n,by omega⟩) (u 0)=0:=by
   revert u v
   suffices hall:∀ (w:Fin (2*n+1)→qa) (t:qa),zK n w t=0 by
    intro u v;exact hall _ _
   intro w t;apply qN (fun w=>zK n w t)
   ·
    intro w idx;unfold zK;have ab:∀ i:Fin (2*(n+1)),
      ∃ p:Polynomial qa,∀ s,
       qh (Fin.cases t (fun i'=>Function.update w idx s ⟨i'.1,by omega⟩))
        (fun j=>Function.update w idx s ⟨n+j.1,by omega⟩) i=p.eval s:=by
     intro i;dsimp only [qh];split_ifs with hlt
     · refine Fin.cases (qe t) (fun i'=>qm w idx _) (⟨i.1,hlt⟩:Fin (n+1))
     · exact qm w idx _
    refine q1 ?_ ?_
    ·
     refine qu ?_ (ww _ fun i=>q2 2 (ab i));unfold qE;refine qK univ _ fun b _ =>
      qC _ _
       (fun i=>Fin.cases (qe t) (fun i'=>qm w idx _) i)
       (fun j=>by dsimp only [qo];split_ifs <;> exact qm w idx _)
       _ _ _ _
    ·
     refine qu (qu (qe _) ?_)
      (kD (muB (n+1)) _ fun i=>q2 2 (ab i))
     unfold qH;exact qC _ _
      (fun i=>Fin.cases (qe t) (fun i'=>qm w idx _) i)
      (fun j=>qm w idx _) _ _ _ _
   ·
    intro f hf;let w':Fin (2*n+1)→qa:=fun k=>((f k+1:ℕ):qa);let aa:Fin n→qa:=fun i=>w' ⟨i.1,by omega⟩
    let v':Fin (n+1)→qa:=fun j=>w' ⟨n+j.1,by omega⟩
    let S0:=univ.image w';let S1:=univ.image (fun j:Fin (n+1)=>qi*v' j);let S2:=univ.image (fun j:Fin (n+1)=>q*v' j)
    revert t
    refine q0 (zK n w') 1 (4*n+2) ?_ (S0∪(S1∪S2)) ?_ ?_ ?_ ?_
    ·
     unfold zK;refine zB ?_ ?_
     ·
      have hZ:qy 1 (2*n+1) (fun s=>qE (n+1) (Fin.cases s aa) v'):=by
       have ae:∀ s,qE (n+1) (Fin.cases s aa) v' =
         ∑ b:Fin (n+1)→Bool,∑ m:Fin (2*(n+1))→Bool,
          qd 1 (2*(n+1)) (fun _=>s) (qo v')
           (fun _=>false) (fun _=>false) (fun _=>true) m *
          qd n (2*(n+1)) aa (qo v')
           (fun _=>false) m (fun _=>true) (qI b):=by
        intro s;unfold qE;refine _E rfl fun b _=>?_;rw [qv];rfl
       simp_rw [ae];refine qG univ _ fun b _=>qG univ _ fun m _=>?_;have h1:=q3 (2*(n+1)) (qo v') false true (fun _=>false) m;simp only [_a,↓reduceIte,show 2*(n+1) - 1=2*n+1 by omega] at h1
       simpa using qx h1 (qL _)
      have hV:qy 0 (2*n+1) (fun s=>qM (fun i=>qh (Fin.cases s aa) v' i^2)):=by
       let y0:Fin (2*n+2)→qa:=fun i=>qh (Fin.cases 0 aa) v' i^2;have heq:∀ s,(fun i=>qh (Fin.cases s aa) v' i^2) =
         Function.update y0 0 (s^2):=by
        intro s;funext i
        by_cases hi:i=0
        · subst hi;simp [qh]
        ·
         rw [_6 hi];dsimp only [y0,qh];split_ifs with hlt
         ·
          have hne:(⟨i.1,hlt⟩:Fin (n+1))≠0:=fun h=>hi (_b (by simpa using _Z Fin.val h))
          rcases m9 hne with ⟨k,hk⟩;rw [hk];rfl
         · rfl
       simp_rw [heq];exact wA y0
      have an:=qx hZ hV
      simpa [show 1+0=1 by rfl,show 2*n+1+(2*n+1)=4*n+2 by omega] using an
     ·
      have hA:qy 1 n (fun s=>(-1)^((n+1)*n / 2)*(q - qi)^(n+1) *
        qH (n+1) (Fin.cases s aa) v'):=by
       have hZ:qy 1 n (fun s=>qH (n+1) (Fin.cases s aa) v'):=by
        have ae:∀ s,qH (n+1) (Fin.cases s aa) v' =
          ∑ m:Fin (n+1)→Bool,
           qd 1 (n+1) (fun _=>s) v' (fun _=>false) (fun _=>false) (fun _=>true) m *
           qd n (n+1) aa v' (fun _=>false) m (fun _=>true) (fun _=>true):=by
         intro s;unfold qH;rw [qv];rfl
        simp_rw [ae];refine qG univ _ fun m _=>?_;have h1:=q3 (n+1) v' false true (fun _=>false) m;simp only [_a,↓reduceIte,Nat.add_sub_cancel] at h1
        simpa using qx h1 (qL _)
       simpa [x7] using qx (qL _) hZ
      have hB:qy 0 (3*n+2) (fun s =>
        alt (muB (n+1)) (fun i=>qh (Fin.cases s aa) v' i^2)):=by
       let y0:Fin (2*n+2)→qa:=fun i=>qh (Fin.cases 0 aa) v' i^2;have heq:∀ s,(fun i=>qh (Fin.cases s aa) v' i^2) =
         Function.update y0 0 (s^2):=by
        intro s;funext i
        by_cases hi:i=0
        · subst hi;simp [qh]
        ·
         rw [_6 hi];dsimp only [y0,qh];split_ifs with hlt
         ·
          have hne:(⟨i.1,hlt⟩:Fin (n+1))≠0:=fun h=>hi (_b (by simpa using _Z Fin.val h))
          rcases m9 hne with ⟨k,hk⟩;rw [hk];rfl
         · rfl
       simp_rw [heq];exact kW (muB (n+1)) (fun j=>by simp only [muB];omega) y0
      have an:=qx hA hB
      simpa [show 1+0=1 by rfl,show n+(3*n+2)=4*n+2 by omega] using an
    ·
     have ah:Function.Injective w':=fun a b h=>hf (by
      have:(f a+1:ℕ)=f b+1:=Nat.cast_injective h;omega)
     have ao:Function.Injective (fun j:Fin (n+1)=>qi*v' j):=fun a b h=>by
      have h1:=ah (mul_left_cancel₀ qS h);exact _b (by have:=_Z Fin.val h1;dsimp at this;omega)
     have ap:Function.Injective (fun j:Fin (n+1)=>q*v' j):=fun a b h=>by
      have h1:=ah (mul_left_cancel₀ qT h);exact _b (by have:=_Z Fin.val h1;dsimp at this;omega)
     have ax:Disjoint S1 S2:=by
      rw [y9];intro x hx1 hx2
      rcases _J.mp hx1 with ⟨a,_,rfl⟩
      rcases _J.mp hx2 with ⟨b,_,heq⟩
      apply qk (f ⟨n+b.1,by omega⟩) (f ⟨n+a.1,by omega⟩)
      have:=_Z (fun z=>z^2) heq;dsimp [v',w'] at this;linear_combination this
     have aq:Disjoint S0 (S1∪S2):=by
      rw [y9];intro x hx0 hx12
      rcases _J.mp hx0 with ⟨k,_,rfl⟩
      rcases y4.mp hx12 with hx1 | hx2
      ·
       rcases _J.mp hx1 with ⟨a,_,heq⟩
       apply qn (f ⟨n+a.1,by omega⟩) (f k)
       have:=_Z (fun z=>z^2) heq;dsimp [v',w'] at this;linear_combination this
      ·
       rcases _J.mp hx2 with ⟨b,_,heq⟩
       apply qA (f ⟨n+b.1,by omega⟩) (f k)
       have:=_Z (fun z=>z^2) heq;dsimp [v',w'] at this;linear_combination this
     rw [y8 aq,y8 ax];simp only [S0,S1,S2,y7 _ ah,
      y7 _ ao,y7 _ ap,
      _Q,_R]
     omega
    ·
     right;intro x hx
     rcases y4.mp hx with hx0 | hx12
     · rcases _J.mp hx0 with ⟨k,_,rfl⟩;exact qU _
     ·
      rcases y4.mp hx12 with hx1 | hx2
      · rcases _J.mp hx1 with ⟨j,_,rfl⟩;exact n4 qS (qU _)
      · rcases _J.mp hx2 with ⟨j,_,rfl⟩;exact n4 qT (qU _)
    ·
     intro x hx y hy hsq
     rcases y4.mp hx with hx0 | hx12 <;> rcases y4.mp hy with hy0 | hy12
     ·
      rcases _J.mp hx0 with ⟨a,_,rfl⟩
      rcases _J.mp hy0 with ⟨b,_,rfl⟩
      have hq:(((f a+1)^2:ℕ):qa)=(((f b+1)^2:ℕ):qa):=by
       rw [Nat.cast_pow,Nat.cast_pow];exact hsq
      have ar:((f a+1)^2:ℕ)=(f b+1)^2:=Nat.cast_injective hq
      have:f a=f b:=by nlinarith
      simp [w',this]
     ·
      rcases _J.mp hx0 with ⟨a,_,rfl⟩
      rcases y4.mp hy12 with hy1 | hy2
      ·
       rcases _J.mp hy1 with ⟨j,_,rfl⟩
       exfalso;apply qn (f ⟨n+j.1,by omega⟩) (f a)
       dsimp [w',v'] at hsq;linear_combination -hsq
      ·
       rcases _J.mp hy2 with ⟨j,_,rfl⟩
       exfalso;apply qA (f ⟨n+j.1,by omega⟩) (f a)
       dsimp [w',v'] at hsq;linear_combination -hsq
     ·
      rcases _J.mp hy0 with ⟨a,_,rfl⟩
      rcases y4.mp hx12 with hx1 | hx2
      ·
       rcases _J.mp hx1 with ⟨j,_,rfl⟩
       exfalso;apply qn (f ⟨n+j.1,by omega⟩) (f a)
       dsimp [w',v'] at hsq;linear_combination hsq
      ·
       rcases _J.mp hx2 with ⟨j,_,rfl⟩
       exfalso;apply qA (f ⟨n+j.1,by omega⟩) (f a)
       dsimp [w',v'] at hsq;linear_combination hsq
     ·
      rcases y4.mp hx12 with hx1 | hx2 <;> rcases y4.mp hy12 with hy1 | hy2
      ·
       rcases _J.mp hx1 with ⟨a,_,rfl⟩
       rcases _J.mp hy1 with ⟨b,_,rfl⟩
       have hsq':v' a^2=v' b^2:=mul_left_cancel₀ (n3 2 qS)
        (by linear_combination hsq)
       have hq:(((f ⟨n+a.1,by omega⟩+1)^2:ℕ):qa) =
         (((f ⟨n+b.1,by omega⟩+1)^2:ℕ):qa):=by
        rw [Nat.cast_pow,Nat.cast_pow];exact hsq'
       have ar:((f ⟨n+a.1,by omega⟩+1)^2:ℕ)=(f ⟨n+b.1,by omega⟩+1)^2 :=
        Nat.cast_injective hq
       have:f ⟨n+a.1,by omega⟩=f ⟨n+b.1,by omega⟩:=by nlinarith
       simp [v',w',this]
      ·
       rcases _J.mp hx1 with ⟨a,_,rfl⟩
       rcases _J.mp hy2 with ⟨b,_,rfl⟩
       exfalso;apply qk (f ⟨n+b.1,by omega⟩) (f ⟨n+a.1,by omega⟩)
       dsimp [v',w'] at hsq;linear_combination -hsq
      ·
       rcases _J.mp hx2 with ⟨a,_,rfl⟩
       rcases _J.mp hy1 with ⟨b,_,rfl⟩
       exfalso;apply qk (f ⟨n+a.1,by omega⟩) (f ⟨n+b.1,by omega⟩)
       dsimp [v',w'] at hsq;linear_combination hsq
      ·
       rcases _J.mp hx2 with ⟨a,_,rfl⟩
       rcases _J.mp hy2 with ⟨b,_,rfl⟩
       have hsq':v' a^2=v' b^2:=mul_left_cancel₀ (n3 2 qT)
        (by linear_combination hsq)
       have hq:(((f ⟨n+a.1,by omega⟩+1)^2:ℕ):qa) =
         (((f ⟨n+b.1,by omega⟩+1)^2:ℕ):qa):=by
        rw [Nat.cast_pow,Nat.cast_pow];exact hsq'
       have ar:((f ⟨n+a.1,by omega⟩+1)^2:ℕ)=(f ⟨n+b.1,by omega⟩+1)^2 :=
        Nat.cast_injective hq
       have:f ⟨n+a.1,by omega⟩=f ⟨n+b.1,by omega⟩:=by nlinarith
       simp [v',w',this]
    ·
     intro x hx
     rcases y4.mp hx with hx0 | hx12
     ·
      rcases _J.mp hx0 with ⟨k,_,rfl⟩
      let idx:Fin (2*(n+1)):=⟨k.1+1,by omega⟩
      have hne:(0:Fin (2*(n+1)))≠idx:=fun h=>by
       have:=_Z Fin.val h;dsimp [idx] at this;omega
      have heq:qh (Fin.cases (w' k) aa) v' 0^2 =
        qh (Fin.cases (w' k) aa) v' idx^2:=by
       congr 1;simp only [qh,idx];have am:(0:Fin (2*(n+1))).1 < n+1:=Nat.zero_lt_succ n;have as:(⟨(0:Fin (2*(n+1))).1,am⟩:Fin (n+1))=0:=rfl;rw [dif_pos am,as,_l]
       by_cases hk:k.1 < n
       ·
        have hlt:k.1+1 < n+1:=by omega
        rw [dif_pos hlt];have hsk:(⟨k.1+1,hlt⟩:Fin (n+1))=(⟨k.1,hk⟩:Fin n).succ:=rfl;rw [hsk,_m]
       ·
        have hge:¬ k.1+1 < n+1:=by omega
        rw [y1 hge];dsimp only [v'];congr 1;ext;dsimp;omega
      dsimp only [zK];rw [ks _ hne heq,z0 _ _ hne heq];ring
     ·
      have ac:∀ (j:Fin (n+1)) (c:qa) (hc:c=qi∨c=q),
        zK n w' (c*v' j)=0:=by
       intro j c hc;let u1:Fin (n+1)→qa:=Fin.cases (c*v' j) aa;let σv:Equiv.Perm (Fin (n+1)):=Equiv.swap 0 j;let v1:Fin (n+1)→qa:=v'∘σv;have ai:qE (n+1) u1 v'=qE (n+1) u1 v1 :=
        (w7 (n+1) σv u1 v').symm
       have af:qH (n+1) u1 v'=qH (n+1) u1 v1 :=
        (kB (n+1) σv u1 v').symm
       let τ:Equiv.Perm (Fin (2*(n+1))) :=
        Equiv.swap ⟨n+1,by omega⟩ ⟨n+1+j.1,by omega⟩
       have ad:qh u1 v1=qh u1 v'∘τ:=by
        funext i;simp only [_2,qh,v1,σv,τ];have hi_lt:i.1 < 2*(n+1):=i.2
        by_cases hi:i.1 < n+1
        ·
         have h1:i≠⟨n+1,by omega⟩:=fun h=>by have:=_Z Fin.val h;dsimp at this;omega
         have h2:i≠⟨n+1+j.1,by omega⟩:=fun h=>by have:=_Z Fin.val h;dsimp at this;omega
         rw [_3 h1 h2,dif_pos hi,dif_pos hi]
        ·
         rw [y1 hi]
         by_cases hj0:i.1 - (n+1)=0
         ·
          have aj:i=⟨n+1,by omega⟩:=_b (by dsimp;omega)
          have hsw:Equiv.swap (⟨n+1,by omega⟩:Fin (2*(n+1))) ⟨n+1+j.1,by omega⟩ i =
            ⟨n+1+j.1,by omega⟩:=by rw [aj];exact _4 _ _
          rw [hsw,y1 (by dsimp;omega)]
          have h0:(⟨i.1 - (n+1),by omega⟩:Fin (n+1))=0:=by ext;dsimp;omega
          rw [h0,_4];congr 1;ext;dsimp;omega
         ·
          by_cases hjj:i.1 - (n+1)=j.1
          ·
           have aj:i=⟨n+1+j.1,by omega⟩:=_b (by dsimp;omega)
           have hsw:Equiv.swap (⟨n+1,by omega⟩:Fin (2*(n+1))) ⟨n+1+j.1,by omega⟩ i =
             ⟨n+1,by omega⟩:=by rw [aj];exact _5 _ _
           rw [hsw,y1 (by dsimp;omega)]
           have au:(⟨i.1 - (n+1),by omega⟩:Fin (n+1))=j:=by ext;dsimp;omega
           rw [au,_5];congr 1;ext;dsimp;omega
          ·
           have h1:i≠⟨n+1,by omega⟩:=fun h=>hj0 (by have:=_Z Fin.val h;dsimp at this;omega)
           have h2:i≠⟨n+1+j.1,by omega⟩:=fun h=>hjj (by have:=_Z Fin.val h;dsimp at this;omega)
           rw [_3 h1 h2,y1 hi];have h1':(⟨i.1 - (n+1),by omega⟩:Fin (n+1))≠0:=fun h=>hj0 (by have:=_Z Fin.val h;dsimp at this;omega)
           have h2':(⟨i.1 - (n+1),by omega⟩:Fin (n+1))≠j:=fun h=>hjj (by have:=_Z Fin.val h;dsimp at this;omega)
           rw [_3 h1' h2']
       have ak:(Equiv.Perm.sign τ:qa)≠0:=by
        rcases m8 (Equiv.Perm.sign τ) with h | h <;> simp [h]
       have h0:=kP n u1 v1 (ih _ _) (by
        rcases hc with rfl | rfl
        · left;simp [u1,v1,σv]
        · right;simp [u1,v1,σv])
       dsimp only [zK];rw [n6];apply mul_left_cancel₀ ak;have al:qM (fun i=>qh u1 v1 i^2) =
         (Equiv.Perm.sign τ:qa)*qM (fun i=>qh u1 v' i^2):=by
        have:=zq τ (fun i=>qh u1 v' i^2)
        simpa only [ad,Function.comp_def] using this
       have av:alt (muB (n+1)) (fun i=>qh u1 v1 i^2) =
         (Equiv.Perm.sign τ:qa)*alt (muB (n+1)) (fun i=>qh u1 v' i^2):=by
        have:=zb (muB (n+1)) τ (fun i=>qh u1 v' i^2)
        simpa only [ad,Function.comp_def] using this
       rw [ai,af];linear_combination h0 - qE (n+1) u1 v1*al +
        ((-1)^((n+1)*n / 2)*(q - qi)^(n+1)*qH (n+1) u1 v1)*av
      rcases y4.mp hx12 with hx1 | hx2
      · rcases _J.mp hx1 with ⟨j,_,rfl⟩;exact ac j qi (Or.inl rfl)
      · rcases _J.mp hx2 with ⟨j,_,rfl⟩;exact ac j q (Or.inr rfl)
  have aw:Fin.cases (u 0) (fun i:Fin n =>
    (if h:i.1 < n then u ⟨i.1+1,by omega⟩ else v ⟨i.1 - n,by omega⟩))=u:=by
   funext i;refine Fin.cases rfl (fun i'=>by rw [_m,dif_pos i'.2];rfl) i
  have al:(fun j:Fin (n+1) =>
    (if h:n+j.1 < n then u ⟨n+j.1+1,by omega⟩ else v ⟨n+j.1 - n,by omega⟩))=v:=by
   funext j;simp only [show ¬ n+j.1 < n by omega,↓reduceDIte];congr 1;ext;dsimp;omega
  dsimp only [zK] at ag;rw [aw,al,n6] at ag;exact ag
lemma wo (p:Polynomial qa) (S:Finset qa)
  (hroots:∀ a∈S,p.IsRoot a) :
  (∏ a∈S,(Polynomial.X - Polynomial.C a))∣p:=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp
 | @insert a s ha ih =>
  rw [prod_insert ha]
  obtain ⟨q,hq⟩:=ih (fun b hb=>hroots b (mem_insert_of_mem hb))
  have aa:p.eval a=0:=hroots a (mem_insert_self a s);rw [hq,_p,Polynomial.eval_prod] at aa;have hne:(∏ b∈s,(Polynomial.X - Polynomial.C b).eval a)≠0:=by
   rw [prod_ne_zero_iff];intro b hb;simp only [_r,_t,_s,sub_ne_zero];exact fun heq=>ha (heq ▸ hb)
  have hqa:q.IsRoot a:=(n5.mp aa).resolve_left hne
  obtain ⟨r,hr⟩:=Polynomial.dvd_iff_isRoot.mpr hqa
  refine ⟨r,?_⟩;rw [hq,hr];ring
lemma k3 {N M:ℕ} (μ:Fin (N+1)→ℕ) (hM:∀ j,μ j ≤ M)
  (y:Fin (N+1)→qa) (hinj:Function.Injective (y∘Fin.succ)) :
  ∃ p:Polynomial qa,p.natDegree ≤ M - N ∧
   ∀ t:qa,alt μ (Function.update y 0 t)=p.eval t*qM (Function.update y 0 t):=by
 let A:Polynomial qa:=∑ j:Fin (N+1),
  Polynomial.C ((-1:qa)^j.1 *
   (Matrix.of fun (i:Fin N) (k:Fin N)=>y i.succ^μ (j.succAbove k)).det) *
  Polynomial.X^μ j
 have aa:∀ t:qa,alt μ (Function.update y 0 t)=A.eval t:=by
  intro t;unfold alt;rw [Matrix.det_succ_row_zero,Polynomial.eval_finsetSum];refine _E rfl fun j _=>?_;have ai:(Matrix.of (fun i k=>Function.update y 0 t i^μ k)).submatrix Fin.succ j.succAbove =
    Matrix.of (fun (i:Fin N) (k:Fin N)=>y i.succ^μ (j.succAbove k)):=by
   ext i k;simp [Fin.succ_ne_zero]
  rw [ai];simp only [Matrix.of_apply,_7,_p,
   _s,_u,_t];ring
 have aj:A.natDegree ≤ M:=by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _=>?_;refine le_trans _z ?_;simp only [_B,x7,Polynomial.natDegree_X_pow];exact hM j
 let Q:Polynomial qa:=∏ k:Fin N,(Polynomial.X - Polynomial.C (y k.succ));have ac:Q.Monic:=Polynomial.monic_prod_of_monic _ _ (fun k _=>Polynomial.monic_X_sub_C _);have ak:Q.natDegree=N:=by
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _=>Polynomial.monic_X_sub_C _)]
  simp
 have ad:Q∣A:=by
  have ae:Q=∏ a∈univ.image (y∘Fin.succ),(Polynomial.X - Polynomial.C a):=by
   rw [prod_image (fun a _ b _ h=>hinj h)];rfl
  rw [ae];refine wo A _ ?_;intro a ha
  rcases _J.mp ha with ⟨k,_,rfl⟩
  show A.eval (y k.succ)=0
  rw [← aa];refine z0 μ (Function.update y 0 (y k.succ)) (Fin.succ_ne_zero k).symm ?_;simp [Fin.succ_ne_zero]
 obtain ⟨R,hR⟩:=ad
 have af:R.natDegree ≤ M - N:=by
  by_cases hR0:R=0
  · simp [hR0]
  ·
   have hmul:A.natDegree=Q.natDegree+R.natDegree:=by
    rw [hR,Polynomial.natDegree_mul ac.ne_zero hR0]
   omega
 have ab:∀ t:qa,qM (Function.update y 0 t) =
   (-1:qa)^N*qM (y∘Fin.succ)*Q.eval t:=by
  intro t;rw [kz,kz,_h];have h1:(∏ j∈Ioi (0:Fin (N+1)),
    (Function.update y 0 t j - Function.update y 0 t 0)) =
    (-1:qa)^N*Q.eval t:=by
   rw [Polynomial.eval_prod];have ag:(∏ j∈Ioi (0:Fin (N+1)),
     (Function.update y 0 t j - Function.update y 0 t 0)) =
     ∏ k:Fin N,(y k.succ - t):=by
    refine (prod_bij (fun (k:Fin N) _=>k.succ)
     (fun k _=>by simp [Fin.succ_pos])
     (fun a _ b _ h=>m5 _ h)
     (fun j hj=>by
      simp only [mem_Ioi] at hj
      rcases m9 (Fin.ne_of_gt hj) with ⟨k,hk⟩
      exact ⟨k,_F _,hk.symm⟩)
     (fun k _=>by simp [Fin.succ_ne_zero])).symm
   rw [ag];have al:∀ k:Fin N,y k.succ - t=(-1:qa)*(Polynomial.X - Polynomial.C (y k.succ)).eval t:=by
    intro k;simp
   simp_rw [al,_M,prod_const,_Q,_R]
  have h2:(∏ i:Fin N,∏ j∈Ioi i.succ,
    (Function.update y 0 t j - Function.update y 0 t i.succ)) =
    ∏ i:Fin N,∏ j∈Ioi i,
     ((y∘Fin.succ) j - (y∘Fin.succ) i):=by
   refine _L rfl fun i _=>?_;refine (prod_bij (fun (j:Fin N) _=>j.succ)
    (fun j hj=>by
     simp only [mem_Ioi] at hj ⊢;exact Fin.succ_lt_succ_iff.mpr hj)
    (fun a _ b _ h=>m5 _ h)
    (fun j hj=>by
     simp only [mem_Ioi] at hj;have hne:j≠0:=fun h0=>by rw [h0] at hj;exact absurd hj (Fin.not_lt_zero _)
     rcases m9 hne with ⟨k,hk⟩
     refine ⟨k,?_,hk.symm⟩;simp only [mem_Ioi];rw [hk] at hj;exact Fin.succ_lt_succ_iff.mp hj)
    (fun j _=>by simp [Fin.succ_ne_zero])).symm
  rw [h1,h2];ring
 let c:qa:=(-1:qa)^N*qM (y∘Fin.succ);have ah:c≠0:=n4 (n3 N (by norm_num)) (zc (y∘Fin.succ) hinj)
 refine ⟨Polynomial.C c⁻¹*R,?_,fun t=>?_⟩
 ·
  refine le_trans _z ?_;simp only [_B,x7];exact af
 ·
  rw [aa,hR,ab,_p,_p,_s]
  calc
   Q.eval t*R.eval t=(c⁻¹*c)*(Q.eval t*R.eval t):=by rw [inv_mul_cancel₀ ah,x9]
   _ = c⁻¹*R.eval t*(c*Q.eval t):=by ring
lemma z2 {n:ℕ} (v:Fin (n+1)→qa) (z:qa) :
  (qj v z∘Fin.succ)∘Fin.castSucc=qj (v∘Fin.succ) z:=by
 funext j;simp only [_2,qj];have hj2:j.1 < 2*n+1:=j.2
 by_cases h1:j.1 < n
 ·
  have h1':j.1+1 < n+1:=by omega
  simp only [_d,_f,h1,h1',↓reduceDIte];rfl
 ·
  by_cases h2:j.1=n
  ·
   have h1':¬ j.1+1 < n+1:=by omega
   have h2':j.1+1=n+1:=by omega
   simp only [_d,_f];rw [y1 h1',dif_pos h2',y1 h1,dif_pos h2]
  ·
   have h1':¬ j.1+1 < n+1:=by omega
   have h2':j.1+1≠n+1:=by omega
   simp only [_d,_f,h1,h2,h1',h2',↓reduceDIte];congr 1;ext;dsimp;omega
lemma wj {n:ℕ} (b b':Fin (n+1)→Bool) (c:Bool) :
  (qr b b' c∘Fin.succ)∘Fin.castSucc=qr (b∘Fin.succ) (b'∘Fin.succ) c:=by
 funext j;simp only [_2,qr];have hj2:j.1 < 2*n+1:=j.2
 by_cases h1:j.1 < n
 ·
  have h1':j.1+1 < n+1:=by omega
  simp only [_d,_f,h1,h1',↓reduceDIte];rfl
 ·
  by_cases h2:j.1=n
  ·
   have h1':¬ j.1+1 < n+1:=by omega
   have h2':j.1+1=n+1:=by omega
   simp only [_d,_f];rw [y1 h1',dif_pos h2',y1 h1,dif_pos h2]
  ·
   have h1':¬ j.1+1 < n+1:=by omega
   have h2':j.1+1≠n+1:=by omega
   simp only [_d,_f,h1,h2,h1',h2',↓reduceDIte];congr 1;ext;dsimp;omega
lemma kU (n:ℕ) (u v:Fin (n+1)→qa) (z:qa) (hu0:u 0=qi*v 0) :
  qs (n+1) u v z =
   wtC (qi*v 0) (v 0)*wtB (qi*v 0) (v 0)*wtB (qi*v 0) z*wtB z (v 0) *
   (∏ j:Fin n,wtB (qi*v 0) (v j.succ))^2 *
   (∏ i:Fin n,wtB (u i.succ) (v 0))^2 *
   qs n (u∘Fin.succ) (v∘Fin.succ) z:=by
 unfold qs;have af:∀ (b b':Fin (n+1)→Bool) (c:Bool),
   qd (n+1) (2*(n+1)+1) u (qj v z)
    (fun _=>false) (fun _=>false) (fun _=>true) (qr b b' c) *
   qd 1 (n+1) (fun _=>z) v (fun _=>false) b (fun _=>c) (fun j=>!(b' j)) =
   if b 0=true∧b' 0=false then
    wtC (qi*v 0) (v 0)*(∏ j:Fin (2*n+2),wtB (qi*v 0) (qj v z j.succ)) *
    (∏ i:Fin n,wtB (u i.succ) (v 0))^2*wtB z (v 0) *
    (qd n (2*n+1) (u∘Fin.succ) (qj (v∘Fin.succ) z)
     (fun _=>false) (fun _=>false) (fun _=>true)
     (qr (b∘Fin.succ) (b'∘Fin.succ) c) *
     qd 1 n (fun _=>z) (v∘Fin.succ)
     (fun _=>false) (b∘Fin.succ) (fun _=>c) (fun j=>!(b' j.succ)))
   else 0:=by
  intro b b' c;rw [qv];have hc0:qj v z 0=v 0:=by simp [qj]
  have hu0':(fun _:Fin 1=>u 0)=fun _=>qi*qj v z 0:=by
   funext _;rw [hc0,hu0]
  let m0:Fin (2*(n+1)+1)→Bool:=Function.update (fun _=>false) 0 true;have hfr:∀ m:Fin (2*(n+1)+1)→Bool,
    qd 1 (2*(n+1)+1) (fun _=>u 0) (qj v z)
     (fun _=>false) (fun _=>false) (fun _=>true) m =
    if m=m0 then
     wtC (qi*qj v z 0) (qj v z 0) *
     ∏ j:Fin (2*n+2),wtB (qi*qj v z 0) (qj v z j.succ)
    else 0:=fun m=>by rw [hu0'];exact zP (2*n+2) (qj v z) m
  simp_rw [hfr];rw [sum_eq_single m0]
  ·
   rw [y2 rfl];rw [show qd n (2*(n+1)+1) (u∘Fin.succ) (qj v z) ((fun _=>false)∘Fin.succ)
      m0 ((fun _=>true)∘Fin.succ) (qr b b' c) =
     qd n ((2*n+2)+1) (u∘Fin.succ) (qj v z) ((fun _=>false)∘Fin.succ)
      m0 ((fun _=>true)∘Fin.succ) (qr b b' c) from rfl]
   rw [qX];have hT0:m0 0=true:=by simp [m0]
   have hTs:m0∘Fin.succ=fun _=>false:=by
    funext j;simp [m0,Fin.succ_ne_zero]
   have hb0:qr b b' c 0=b 0:=by simp [qr]
   simp_rw [hc0,hT0,hTs,hb0,const_comp,kl]
   cases hb0v:b 0
   · simp
   ·
    simp only [true_and,↓reduceIte];rw [sum_eq_single (fun _=>false)]
    ·
     rw [y2 rfl];rw [zm,_0];simp only [hb0v]
     cases hbp0v:b' 0
     ·
      simp only [_8,wtV,x5,x7,↓reduceIte];rw [qB (C:=2*n+1)];have ab:(qj v z∘Fin.succ) (Fin.last (2*n+1))=v 0:=by
       simp only [_2,qj,_d,_g];rw [y1 (by omega),y1 (by omega)];congr 1;ext;dsimp;omega
      have ac:(qr b b' c∘Fin.succ) (Fin.last (2*n+1))=false:=by
       simp only [_2,qr,_d,_g];rw [y1 (by omega),y1 (by omega)]
       have h0:(⟨2*(n+1) - (2*n+1+1),by omega⟩:Fin (n+1))=0:=by ext;dsimp;omega
       rw [h0,hbp0v]
      simp_rw [ab,ac,kg];rw [sum_eq_single (fun _=>true)]
      ·
       rw [y2 rfl,z2,wj];simp only [Function.comp_def];ring
      · intro m _ hne;rw [y3 hne,x4]
      · intro h;exact absurd (_F _) h
     · simp [wtV]
    · intro m _ hne;rw [y3 hne,x5]
    · intro h;exact absurd (_F _) h
  · intro m _ hne;rw [y3 hne,x5]
  · intro h;exact absurd (_F _) h
 simp_rw [af];let eB:(Fin (n+1)→Bool) ≃ Bool×(Fin n→Bool) :=
  {toFun:=fun b=>(b 0,b∘Fin.succ)
   invFun:=fun p i=>Fin.cases p.1 p.2 i
   left_inv:=fun b=>by funext i;refine Fin.cases rfl (fun _=>rfl) i
   right_inv:=fun ⟨_,_⟩=>rfl }
 rw [← eB.symm.sum_comp,_1,_0];simp only [eB,Equiv.coe_fn_symm_mk,_l,_a,false_and,↓reduceIte,
  sum_const_zero,x6,true_and]
 have ad:∀ r:Fin n→Bool,
   (∑ b':Fin (n+1)→Bool,∑ c:Bool,
    if b' 0=false then
     wtC (qi*v 0) (v 0)*(∏ j:Fin (2*n+2),wtB (qi*v 0) (qj v z j.succ)) *
     (∏ i:Fin n,wtB (u i.succ) (v 0))^2*wtB z (v 0) *
     (qd n (2*n+1) (u∘Fin.succ) (qj (v∘Fin.succ) z)
      (fun _=>false) (fun _=>false) (fun _=>true)
      (qr ((fun i=>Fin.cases true r i)∘Fin.succ) (b'∘Fin.succ) c) *
      qd 1 n (fun _=>z) (v∘Fin.succ)
      (fun _=>false) ((fun i=>Fin.cases true r i)∘Fin.succ) (fun _=>c) (fun j=>!(b' j.succ)))
    else 0) =
   wtC (qi*v 0) (v 0)*(∏ j:Fin (2*n+2),wtB (qi*v 0) (qj v z j.succ)) *
   (∏ i:Fin n,wtB (u i.succ) (v 0))^2*wtB z (v 0) *
   ∑ r':Fin n→Bool,∑ c:Bool,
    qd n (2*n+1) (u∘Fin.succ) (qj (v∘Fin.succ) z)
     (fun _=>false) (fun _=>false) (fun _=>true) (qr r r' c) *
    qd 1 n (fun _=>z) (v∘Fin.succ) (fun _=>false) r (fun _=>c) (fun j=>!(r' j)):=by
  intro r;rw [← eB.symm.sum_comp,_1,_0];simp only [eB,Equiv.coe_fn_symm_mk,_l,Bool.true_eq_false,↓reduceIte,
   sum_const_zero,x7]
  have hc1:(fun i=>Fin.cases true r i)∘Fin.succ=r:=by funext i;rfl
  have hc2:∀ r':Fin n→Bool,(fun i=>Fin.cases false r' i)∘Fin.succ=r':=fun r'=>by funext i;rfl
  simp_rw [hc1,hc2,_m,← _G]
 simp_rw [ad,← _G];have ae:(∏ j:Fin (2*n+2),wtB (qi*v 0) (qj v z j.succ)) =
   wtB (qi*v 0) (v 0)*wtB (qi*v 0) z*(∏ j:Fin n,wtB (qi*v 0) (v j.succ))^2:=by
  rw [_j];have ag:qj v z (Fin.last (2*n+1)).succ=v 0:=by
   simp only [qj,_d,_g];rw [y1 (by omega),y1 (by omega)];congr 1;ext;dsimp;omega
  rw [ag];have ah:(∏ j:Fin (2*n+1),wtB (qi*v 0) (qj v z j.castSucc.succ)) =
    wtB (qi*v 0) z*(∏ j:Fin n,wtB (qi*v 0) (v j.succ))^2:=by
   have heq:(fun j:Fin (2*n+1)=>wtB (qi*v 0) (qj v z j.castSucc.succ)) =
     (fun j:Fin (2*n+1)=>wtB (qi*v 0) (qj (v∘Fin.succ) z j)):=by
    funext j;exact _Z (wtB (qi*v 0)) (congrFun (z2 v z) j)
   rw [heq];rw [← mul_prod_erase univ _ (_F (⟨n,by omega⟩:Fin (2*n+1)))]
   have aa:qj (v∘Fin.succ) z ⟨n,by omega⟩=z:=by simp [qj]
   rw [aa];congr 1;let S:=univ.erase (⟨n,by omega⟩:Fin (2*n+1))
   rw [← prod_filter_mul_prod_filter_not S (fun j:Fin (2*n+1)=>j.1 < n),sq];congr 1
   ·
    refine (prod_bij (fun (j:Fin n) _=>(⟨j.1,by omega⟩:Fin (2*n+1)))
     (fun j _=>by
      simp only [_I,mem_erase,_F,and_true,S];exact ⟨fun h=>by have:=_Z Fin.val h;dsimp at this;omega,j.2⟩)
     (fun a _ b _ h=>_b (by simpa using _Z Fin.val h))
     (fun j hj=>⟨⟨j.1,(_I.mp hj).2⟩,_F _,rfl⟩)
     (fun j _=>by simp [qj,j.2])).symm
   ·
    refine (prod_bij (fun (j:Fin n) _=>(⟨2*n - j.1,by omega⟩:Fin (2*n+1)))
     (fun j _=>by
      simp only [_I,mem_erase,_F,and_true,S];exact ⟨fun h=>by have:=_Z Fin.val h;dsimp at this;omega,by omega⟩)
     (fun a _ b _ h=>_b (by have:=_Z Fin.val h;dsimp at this;omega))
     (fun j hj=>by
      simp only [_I,mem_erase,_F,and_true,S] at hj;have hne:j.1≠n:=fun h=>hj.1 (_b h);exact ⟨⟨2*n - j.1,by omega⟩,_F _,by ext;dsimp;omega⟩)
     (fun j _=>by
      have h1:¬ 2*n - j.1 < n:=by omega
      have h2:2*n - j.1≠n:=by omega
      simp only [qj,h1,h2,↓reduceDIte,_2];congr 2;ext;dsimp;omega)).symm
  rw [ah];ring
 rw [ae];ring
lemma k4 (n:ℕ) (u v:Fin (n+1)→qa) (z:qa) (hu0:u 0=q*v 0) :
  qs (n+1) u v z =
   wtC (q*v 0) (v 0)*wtA (q*v 0) (v 0)*wtA (q*v 0) z*wtA z (v 0) *
   (∏ j:Fin n,wtA (q*v 0) (v j.succ))^2 *
   (∏ i:Fin n,wtA (u i.succ) (v 0))^2 *
   qs n (u∘Fin.succ) (v∘Fin.succ) z:=by
 unfold qs;have af:∀ (b b':Fin (n+1)→Bool) (c:Bool),
   qd (n+1) (2*(n+1)+1) u (qj v z)
    (fun _=>false) (fun _=>false) (fun _=>true) (qr b b' c) *
   qd 1 (n+1) (fun _=>z) v (fun _=>false) b (fun _=>c) (fun j=>!(b' j)) =
   if b 0=false∧b' 0=true then
    (∏ j:Fin (2*n+2),wtA (q*v 0) (qj v z j.castSucc))*wtC (q*v 0) (v 0) *
    (∏ i:Fin n,wtA (u i.succ) (v 0))^2*wtA z (v 0) *
    (qd n (2*n+1) (u∘Fin.succ) (qj (v∘Fin.succ) z)
     (fun _=>false) (fun _=>false) (fun _=>true)
     (qr (b∘Fin.succ) (b'∘Fin.succ) c) *
     qd 1 n (fun _=>z) (v∘Fin.succ)
     (fun _=>false) (b∘Fin.succ) (fun _=>c) (fun j=>!(b' j.succ)))
   else 0:=by
  intro b b' c;rw [qv];have aa:qj v z (Fin.last (2*n+2))=v 0:=by
   simp only [qj,_g];rw [y1 (by omega),y1 (by omega)]
   congr 1;ext;dsimp;omega
  have hu0':(fun _:Fin 1=>u 0)=fun _=>q*qj v z (Fin.last (2*n+2)):=by
   funext _;rw [aa,hu0]
  let m0:Fin (2*(n+1)+1)→Bool:=Function.update (fun _=>false) (Fin.last (2*n+2)) true;have hfr:∀ m:Fin (2*(n+1)+1)→Bool,
    qd 1 (2*(n+1)+1) (fun _=>u 0) (qj v z)
     (fun _=>false) (fun _=>false) (fun _=>true) m =
    if m=m0 then
     (∏ j:Fin (2*n+2),wtA (q*qj v z (Fin.last (2*n+2))) (qj v z j.castSucc)) *
     wtC (q*qj v z (Fin.last (2*n+2))) (qj v z (Fin.last (2*n+2)))
    else 0:=fun m=>by rw [hu0'];exact kv (2*n+2) (qj v z) m
  simp_rw [hfr];rw [sum_eq_single m0]
  ·
   rw [y2 rfl];rw [show qd n (2*(n+1)+1) (u∘Fin.succ) (qj v z) ((fun _=>false)∘Fin.succ)
      m0 ((fun _=>true)∘Fin.succ) (qr b b' c) =
     qd n ((2*n+2)+1) (u∘Fin.succ) (qj v z) ((fun _=>false)∘Fin.succ)
      m0 ((fun _=>true)∘Fin.succ) (qr b b' c) from rfl]
   rw [qB];have hTL:m0 (Fin.last (2*n+2))=true:=by simp [m0]
   have hTc:m0∘Fin.castSucc=fun _=>false:=by
    funext j;simp only [_2,m0];exact _6 (Fin.ne_of_lt (Fin.castSucc_lt_last j)) _ _
   have ac:qr b b' c (Fin.last (2*n+2))=b' 0:=by
    simp only [qr,_g];rw [y1 (by omega),y1 (by omega)]
    congr 1;ext;dsimp;omega
   simp_rw [aa,hTL,hTc,ac,const_comp,kt]
   cases hbp0v:b' 0
   · simp
   ·
    simp only [true_and];rw [sum_eq_single (fun _=>true)]
    ·
     rw [y2 rfl];rw [zm,_0];simp only [hbp0v,_9]
     cases hb0v:b 0
     ·
      simp only [wtV,x5,x7,and_self,↓reduceIte];rw [qX (C:=2*n+1)];have hc0:(qj v z∘Fin.castSucc) 0=v 0:=by simp [qj]
      have hb0:(qr b b' c∘Fin.castSucc) 0=false:=by simp [qr,hb0v]
      simp_rw [hc0,hb0,zv];rw [sum_eq_single (fun _=>false)]
      ·
       rw [y2 rfl];have hce:(qj v z∘Fin.castSucc)∘Fin.succ=qj (v∘Fin.succ) z:=by
        funext j;exact congrFun (z2 v z) j
       have hbe:(qr b b' c∘Fin.castSucc)∘Fin.succ =
         qr (b∘Fin.succ) (b'∘Fin.succ) c:=by
        funext j;exact congrFun (wj b b' c) j
       rw [hce,hbe];simp only [Function.comp_def];ring
      · intro m _ hne;rw [y3 hne,x5]
      · intro h;exact absurd (_F _) h
     · simp [wtV]
    · intro m _ hne;rw [y3 hne,x4]
    · intro h;exact absurd (_F _) h
  · intro m _ hne;rw [y3 hne,x5]
  · intro h;exact absurd (_F _) h
 simp_rw [af];let eB:(Fin (n+1)→Bool) ≃ Bool×(Fin n→Bool) :=
  {toFun:=fun b=>(b 0,b∘Fin.succ)
   invFun:=fun p i=>Fin.cases p.1 p.2 i
   left_inv:=fun b=>by funext i;refine Fin.cases rfl (fun _=>rfl) i
   right_inv:=fun ⟨_,_⟩=>rfl }
 rw [← eB.symm.sum_comp,_1,_0];simp only [eB,Equiv.coe_fn_symm_mk,_l,Bool.true_eq_false,false_and,↓reduceIte,
  sum_const_zero,x7,true_and]
 have ad:∀ r:Fin n→Bool,
   (∑ b':Fin (n+1)→Bool,∑ c:Bool,
    if b' 0=true then
     (∏ j:Fin (2*n+2),wtA (q*v 0) (qj v z j.castSucc))*wtC (q*v 0) (v 0) *
     (∏ i:Fin n,wtA (u i.succ) (v 0))^2*wtA z (v 0) *
     (qd n (2*n+1) (u∘Fin.succ) (qj (v∘Fin.succ) z)
      (fun _=>false) (fun _=>false) (fun _=>true)
      (qr ((fun i=>Fin.cases false r i)∘Fin.succ) (b'∘Fin.succ) c) *
      qd 1 n (fun _=>z) (v∘Fin.succ)
      (fun _=>false) ((fun i=>Fin.cases false r i)∘Fin.succ) (fun _=>c) (fun j=>!(b' j.succ)))
    else 0) =
   (∏ j:Fin (2*n+2),wtA (q*v 0) (qj v z j.castSucc))*wtC (q*v 0) (v 0) *
   (∏ i:Fin n,wtA (u i.succ) (v 0))^2*wtA z (v 0) *
   ∑ r':Fin n→Bool,∑ c:Bool,
    qd n (2*n+1) (u∘Fin.succ) (qj (v∘Fin.succ) z)
     (fun _=>false) (fun _=>false) (fun _=>true) (qr r r' c) *
    qd 1 n (fun _=>z) (v∘Fin.succ) (fun _=>false) r (fun _=>c) (fun j=>!(r' j)):=by
  intro r;rw [← eB.symm.sum_comp,_1,_0];simp only [eB,Equiv.coe_fn_symm_mk,_l,_a,↓reduceIte,
   sum_const_zero,x6]
  have hc1:(fun i=>Fin.cases false r i)∘Fin.succ=r:=by funext i;rfl
  have hc2:∀ r':Fin n→Bool,(fun i=>Fin.cases true r' i)∘Fin.succ=r':=fun r'=>by funext i;rfl
  simp_rw [hc1,hc2,_m,← _G]
 simp_rw [ad,← _G];have ae:(∏ j:Fin (2*n+2),wtA (q*v 0) (qj v z j.castSucc)) =
   wtA (q*v 0) (v 0)*wtA (q*v 0) z*(∏ j:Fin n,wtA (q*v 0) (v j.succ))^2:=by
  rw [_h];have hc0:qj v z (0:Fin (2*n+2)).castSucc=v 0:=by simp [qj]
  rw [hc0];have ag:(∏ j:Fin (2*n+1),wtA (q*v 0) (qj v z j.succ.castSucc)) =
    wtA (q*v 0) z*(∏ j:Fin n,wtA (q*v 0) (v j.succ))^2:=by
   have heq:(fun j:Fin (2*n+1)=>wtA (q*v 0) (qj v z j.succ.castSucc)) =
     (fun j:Fin (2*n+1)=>wtA (q*v 0) (qj (v∘Fin.succ) z j)):=by
    funext j;exact _Z (wtA (q*v 0)) (congrFun (z2 v z) j)
   rw [heq];rw [← mul_prod_erase univ _ (_F (⟨n,by omega⟩:Fin (2*n+1)))]
   have ab:qj (v∘Fin.succ) z ⟨n,by omega⟩=z:=by simp [qj]
   rw [ab];congr 1;let S:=univ.erase (⟨n,by omega⟩:Fin (2*n+1))
   rw [← prod_filter_mul_prod_filter_not S (fun j:Fin (2*n+1)=>j.1 < n),sq];congr 1
   ·
    refine (prod_bij (fun (j:Fin n) _=>(⟨j.1,by omega⟩:Fin (2*n+1)))
     (fun j _=>by
      simp only [_I,mem_erase,_F,and_true,S];exact ⟨fun h=>by have:=_Z Fin.val h;dsimp at this;omega,j.2⟩)
     (fun a _ b _ h=>_b (by simpa using _Z Fin.val h))
     (fun j hj=>⟨⟨j.1,(_I.mp hj).2⟩,_F _,rfl⟩)
     (fun j _=>by simp [qj,j.2])).symm
   ·
    refine (prod_bij (fun (j:Fin n) _=>(⟨2*n - j.1,by omega⟩:Fin (2*n+1)))
     (fun j _=>by
      simp only [_I,mem_erase,_F,and_true,S];exact ⟨fun h=>by have:=_Z Fin.val h;dsimp at this;omega,by omega⟩)
     (fun a _ b _ h=>_b (by have:=_Z Fin.val h;dsimp at this;omega))
     (fun j hj=>by
      simp only [_I,mem_erase,_F,and_true,S] at hj;have hne:j.1≠n:=fun h=>hj.1 (_b h);exact ⟨⟨2*n - j.1,by omega⟩,_F _,by ext;dsimp;omega⟩)
     (fun j _=>by
      have h1:¬ 2*n - j.1 < n:=by omega
      have h2:2*n - j.1≠n:=by omega
      simp only [qj,h1,h2,↓reduceDIte,_2];congr 2;ext;dsimp;omega)).symm
  rw [ag];ring
 rw [ae];ring
lemma kw {α:Type*} [AddCommMonoid α] (g:(Fin 3→Bool)→α) :
  (∑ f:Fin 3→Bool,g f) =
   g ![false,false,false]+g ![false,false,true] +
   g ![false,true,false]+g ![false,true,true] +
   g ![true,false,false]+g ![true,false,true] +
   g ![true,true,false]+g ![true,true,true]:=by
 let e:(Fin 3→Bool) ≃ Bool×Bool×Bool :=
  {toFun:=fun f=>(f 0,f 1,f 2)
   invFun:=fun p=>![p.1,p.2.1,p.2.2]
   left_inv:=fun f=>by funext i;fin_cases i <;> rfl
   right_inv:=fun ⟨_,_,_⟩=>rfl }
 rw [← e.symm.sum_comp,_1,_0];simp only [_1,_0,e,Equiv.coe_fn_symm_mk]
 abel
lemma vO {α:Type*} [AddCommMonoid α] (g:(Fin 2→Bool)→α) :
  (∑ f:Fin 2→Bool,g f) =
   g ![false,false]+g ![false,true]+g ![true,false]+g ![true,true]:=by
 let e:(Fin 2→Bool) ≃ Bool×Bool :=
  {toFun:=fun f=>(f 0,f 1)
   invFun:=fun p=>![p.1,p.2]
   left_inv:=fun f=>by funext i;fin_cases i <;> rfl
   right_inv:=fun ⟨_,_⟩=>rfl }
 rw [← e.symm.sum_comp,_1,_0];simp only [_0,e,Equiv.coe_fn_symm_mk]
 abel
lemma wV (u:Fin 2→qa) (v:qa) (L R:Fin 2→Bool) (t0 b0:Bool) :
  qd 2 1 u (fun _=>v) L (fun _=>t0) R (fun _=>b0) =
   ∑ m:Bool,wtV (u 0) v (L 0) t0 (R 0) m*wtV (u 1) v (L 1) m (R 1) b0:=by
 rw [qv];let e:(Fin 1→Bool) ≃ Bool :=
  {toFun:=fun f=>f 0,invFun:=fun b _=>b
   left_inv:=fun f=>by funext i;fin_cases i;rfl
   right_inv:=fun _=>rfl }
 rw [← e.symm.sum_comp];refine _E rfl fun m _=>?_;simp only [e,Equiv.coe_fn_symm_mk,q8,_2];rfl
lemma kx (u:Fin 3→qa) (v:qa) (L R:Fin 3→Bool) (t0 b0:Bool) :
  qd 3 1 u (fun _=>v) L (fun _=>t0) R (fun _=>b0) =
   ∑ m1:Bool,∑ m2:Bool,
    wtV (u 0) v (L 0) t0 (R 0) m1*wtV (u 1) v (L 1) m1 (R 1) m2*wtV (u 2) v (L 2) m2 (R 2) b0:=by
 rw [qv];let e:(Fin 1→Bool) ≃ Bool :=
  {toFun:=fun f=>f 0,invFun:=fun b _=>b
   left_inv:=fun f=>by funext i;fin_cases i;rfl
   right_inv:=fun _=>rfl }
 rw [← e.symm.sum_comp];refine _E rfl fun m1 _=>?_;simp only [e,Equiv.coe_fn_symm_mk,q8,wV,_2,_G];refine _E rfl fun m2 _=>?_;simp only [_n,Fin.succ_one_eq_two,mul_assoc]
def zO (c:(Fin 3→Bool)→qa):Prop :=
 c ![true,true,true]=0 ∧
 c ![false,false,true]+c ![false,true,false]+c ![true,false,false]=0 ∧
 c ![false,true,true]+c ![true,false,true]+c ![true,true,false]=0
def wb (d:(Fin 2→Bool)→qa):Prop :=
 d ![false,false]=0∧d ![true,true]=0∧d ![false,true]+d ![true,false]=0
lemma wJ (t v:qa) (c:(Fin 3→Bool)→qa) (hc:zO c) :
  (∑ L:Fin 3→Bool,
   c L*qd 3 1 ![t,q*t,q^2*t] (fun _=>v) L (fun _=>false) ![true,true,true] (fun _=>false))=0:=by
 obtain ⟨h111,h1,h2⟩:=hc
 have aa:c ![true,false,false]=-(c ![false,false,true]+c ![false,true,false]):=by linear_combination h1
 have ab:c ![true,true,false]=-(c ![false,true,true]+c ![true,false,true]):=by linear_combination h2
 simp only [kw,kx,_0,n0,Matrix.cons_val_one,
  Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,wtV,x5,x4,
  x6,x7,h111,aa,ab,wtA,wtB,wtC]
lemma wK (t v:qa) (c:(Fin 3→Bool)→qa) (hc:zO c) :
  (∑ L:Fin 3→Bool,
   c L*qd 3 1 ![t,q*t,q^2*t] (fun _=>v) L (fun _=>false) ![false,false,true] (fun _=>false)) +
  (∑ L:Fin 3→Bool,
   c L*qd 3 1 ![t,q*t,q^2*t] (fun _=>v) L (fun _=>false) ![false,true,false] (fun _=>false)) +
  (∑ L:Fin 3→Bool,
   c L*qd 3 1 ![t,q*t,q^2*t] (fun _=>v) L (fun _=>false) ![true,false,false] (fun _=>false))=0:=by
 obtain ⟨h111,h1,h2⟩:=hc
 have aa:c ![true,false,false]=-(c ![false,false,true]+c ![false,true,false]):=by linear_combination h1
 have ab:c ![true,true,false]=-(c ![false,true,true]+c ![true,false,true]):=by linear_combination h2
 simp only [kw,kx,_0,n0,Matrix.cons_val_one,
  Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,wtV,x5,x4,
  x6,x7,h111,aa,ab,wtA,wtB,wtC]
 apply qa.ext <;> simp [sq] <;> ring
lemma wL (t v:qa) (c:(Fin 3→Bool)→qa) (hc:zO c) :
  (∑ L:Fin 3→Bool,
   c L*qd 3 1 ![t,q*t,q^2*t] (fun _=>v) L (fun _=>false) ![false,true,true] (fun _=>false)) +
  (∑ L:Fin 3→Bool,
   c L*qd 3 1 ![t,q*t,q^2*t] (fun _=>v) L (fun _=>false) ![true,false,true] (fun _=>false)) +
  (∑ L:Fin 3→Bool,
   c L*qd 3 1 ![t,q*t,q^2*t] (fun _=>v) L (fun _=>false) ![true,true,false] (fun _=>false))=0:=by
 obtain ⟨h111,h1,h2⟩:=hc
 have aa:c ![true,false,false]=-(c ![false,false,true]+c ![false,true,false]):=by linear_combination h1
 have ab:c ![true,true,false]=-(c ![false,true,true]+c ![true,false,true]):=by linear_combination h2
 simp only [kw,kx,_0,n0,Matrix.cons_val_one,
  Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,wtV,x5,x4,
  x6,x7,h111,aa,ab,wtA,wtB,wtC]
 apply qa.ext <;> simp [sq] <;> ring
lemma wW (t v:qa) (c:(Fin 3→Bool)→qa) (hc:zO c) :
  (∑ L:Fin 3→Bool,
   c L*qd 3 1 ![t,q*t,q^2*t] (fun _=>v) L (fun _=>false) ![true,true,true] (fun _=>true))=0:=by
 obtain ⟨h111,h1,h2⟩:=hc
 have aa:c ![true,false,false]=-(c ![false,false,true]+c ![false,true,false]):=by linear_combination h1
 have ab:c ![true,true,false]=-(c ![false,true,true]+c ![true,false,true]):=by linear_combination h2
 simp only [kw,kx,_0,n0,Matrix.cons_val_one,
  Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,wtV,x5,x4,
  x6,x7,h111,aa,ab,wtA,wtB,wtC]
 apply qa.ext <;> simp [sq] <;> ring
lemma wX (t v:qa) (c:(Fin 3→Bool)→qa) (hc:zO c) :
  (∑ L:Fin 3→Bool,
   c L*qd 3 1 ![t,q*t,q^2*t] (fun _=>v) L (fun _=>false) ![false,false,true] (fun _=>true)) +
  (∑ L:Fin 3→Bool,
   c L*qd 3 1 ![t,q*t,q^2*t] (fun _=>v) L (fun _=>false) ![false,true,false] (fun _=>true)) +
  (∑ L:Fin 3→Bool,
   c L*qd 3 1 ![t,q*t,q^2*t] (fun _=>v) L (fun _=>false) ![true,false,false] (fun _=>true))=0:=by
 obtain ⟨h111,h1,h2⟩:=hc
 have aa:c ![true,false,false]=-(c ![false,false,true]+c ![false,true,false]):=by linear_combination h1
 have ab:c ![true,true,false]=-(c ![false,true,true]+c ![true,false,true]):=by linear_combination h2
 simp only [kw,kx,_0,n0,Matrix.cons_val_one,
  Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,wtV,x5,x4,
  x6,x7,h111,aa,ab,wtA,wtB,wtC]
 apply qa.ext <;> simp [sq] <;> ring
lemma wY (t v:qa) (c:(Fin 3→Bool)→qa) (hc:zO c) :
  (∑ L:Fin 3→Bool,
   c L*qd 3 1 ![t,q*t,q^2*t] (fun _=>v) L (fun _=>false) ![false,true,true] (fun _=>true)) +
  (∑ L:Fin 3→Bool,
   c L*qd 3 1 ![t,q*t,q^2*t] (fun _=>v) L (fun _=>false) ![true,false,true] (fun _=>true)) +
  (∑ L:Fin 3→Bool,
   c L*qd 3 1 ![t,q*t,q^2*t] (fun _=>v) L (fun _=>false) ![true,true,false] (fun _=>true))=0:=by
 obtain ⟨h111,h1,h2⟩:=hc
 have aa:c ![true,false,false]=-(c ![false,false,true]+c ![false,true,false]):=by linear_combination h1
 have ab:c ![true,true,false]=-(c ![false,true,true]+c ![true,false,true]):=by linear_combination h2
 simp only [kw,kx,_0,n0,Matrix.cons_val_one,
  Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,wtV,x5,x4,
  x6,x7,h111,aa,ab,wtA,wtB,wtC]
 apply qa.ext <;> simp [sq] <;> ring
lemma vC (t v:qa) (b:Bool) (c:(Fin 3→Bool)→qa) (hc:zO c) :
  zO (fun R=>∑ L:Fin 3→Bool,
   c L*qd 3 1 ![t,q*t,q^2*t] (fun _=>v) L (fun _=>false) R (fun _=>b)):=by
 cases b
 · exact ⟨wJ t v c hc,wK t v c hc,wL t v c hc⟩
 · exact ⟨wW t v c hc,wX t v c hc,wY t v c hc⟩
lemma kK (C:ℕ) (t:qa) (v:Fin C→qa) (B_bd:Fin C→Bool) :
  zO (fun R=>qd 3 C ![t,q*t,q^2*t] v (fun _=>false) (fun _=>false) R B_bd):=by
 induction C with
 | zero =>
  have h0:∀ R:Fin 3→Bool,
    qd 3 0 ![t,q*t,q^2*t] v (fun _=>false) (fun _=>false) R B_bd =
    if R=fun _=>false then 1 else 0:=by
   intro R;unfold qd;let eH:(Fin 3→Fin 1→Bool) ≃ (Fin 3→Bool) :=
    {toFun:=fun H i=>H i 0,invFun:=fun f i _=>f i
     left_inv:=fun H=>by funext i j;fin_cases j;rfl
     right_inv:=fun _=>rfl }
   let eV:(Fin 4→Fin 0→Bool) ≃ Unit :=
    {toFun:=fun _=>(),invFun:=fun _ _ j=>Fin.elim0 j
     left_inv:=fun V=>by funext i j;exact Fin.elim0 j
     right_inv:=fun _=>rfl }
   rw [← eH.symm.sum_comp];simp_rw [← eV.symm.sum_comp,Fintype.sum_unique];rw [sum_eq_single (fun _=>false)]
   ·
    by_cases hR:R=fun _=>false
    · subst hR;simp [qQ,q6,eH,eV]
    ·
     rw [y3 hR,y3];intro hm;apply hR;funext i;exact (hm.2.1 i).symm
   ·
    intro f _ hf;rw [y3];intro hm;apply hf;funext i
    simpa [eH] using hm.1 i
   · intro h;exact absurd (_F _) h
  simp only [h0,zO];refine ⟨?_,?_,?_⟩ <;>
  ·
   simp only [show (![true,true,true]:Fin 3→Bool)≠fun _=>false from fun h=>by
     have:=congrFun h 0;simp at this,
    show (![false,false,true]:Fin 3→Bool)≠fun _=>false from fun h=>by
     have:=congrFun h 2;simp at this,
    show (![false,true,false]:Fin 3→Bool)≠fun _=>false from fun h=>by
     have:=congrFun h 1;simp at this,
    show (![true,false,false]:Fin 3→Bool)≠fun _=>false from fun h=>by
     have:=congrFun h 0;simp at this,
    show (![false,true,true]:Fin 3→Bool)≠fun _=>false from fun h=>by
     have:=congrFun h 1;simp at this,
    show (![true,false,true]:Fin 3→Bool)≠fun _=>false from fun h=>by
     have:=congrFun h 0;simp at this,
    show (![true,true,false]:Fin 3→Bool)≠fun _=>false from fun h=>by
     have:=congrFun h 0;simp at this,
    ↓reduceIte,x6]
 | succ C ih =>
  have aa:(fun R=>qd 3 (C+1) ![t,q*t,q^2*t] v (fun _=>false) (fun _=>false) R B_bd) =
    (fun R=>∑ m:Fin 3→Bool,
     qd 3 C ![t,q*t,q^2*t] (v∘Fin.castSucc) (fun _=>false) (fun _=>false) m (B_bd∘Fin.castSucc) *
     qd 3 1 ![t,q*t,q^2*t] (fun _=>v (Fin.last C)) m (fun _=>false) R (fun _=>B_bd (Fin.last C))):=by
   funext R;rw [qB];rfl
  rw [aa];exact vC t (v (Fin.last C)) (B_bd (Fin.last C)) _ (ih (v∘Fin.castSucc) (B_bd∘Fin.castSucc))
lemma wZ (C:ℕ) (t:qa) (v:Fin C→qa) (B_bd:Fin C→Bool) :
  qd 3 C ![t,q*t,q^2*t] v (fun _=>false) (fun _=>false) (fun _=>true) B_bd=0:=by
 have h:=(kK C t v B_bd).1;have aa:(![true,true,true]:Fin 3→Bool)=fun _=>true:=by
  funext i;fin_cases i <;> rfl
 rwa [aa] at h
lemma vD (t:qa) (c:(Fin 3→Bool)→qa) (hc:zO c) :
  wb (fun R=>∑ L:Fin 3→Bool,
   c L*qd 2 1 ![t,q*t] (fun _=>q^2*t) (fun i=>L i.castSucc) (fun _=>false) R (fun _=>L 2)):=by
 obtain ⟨h111,h1,h2⟩:=hc
 have aa:c ![true,false,false]=-(c ![false,false,true]+c ![false,true,false]):=by
  linear_combination h1
 have ab:c ![true,true,false]=-(c ![false,true,true]+c ![true,false,true]):=by
  linear_combination h2
 refine ⟨?_,?_,?_⟩ <;>
  simp only [kw,wV,_0,n0,Matrix.cons_val_one,
   Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Fin.castSucc_zero,Fin.castSucc_one,
   wtV,x5,x4,x6,x7,h111,aa,ab,wtA,wtB,wtC] <;>
  (apply qa.ext <;> simp [sq] <;> ring)
lemma w3 (t v:qa) (b:Bool) (d:(Fin 2→Bool)→qa) (hd:wb d) :
  wb (fun R=>∑ L:Fin 2→Bool,
   d L*qd 2 1 ![t,q*t] (fun _=>v) L (fun _=>false) R (fun _=>b)):=by
 obtain ⟨h00,h11,hsum⟩:=hd
 have h10:d ![true,false]=-d ![false,true]:=by linear_combination hsum
 cases b <;> refine ⟨?_,?_,?_⟩ <;>
  simp only [vO,wV,_0,n0,Matrix.cons_val_one,
   Matrix.head_cons,Matrix.tail_cons,wtV,x5,x4,
   x6,x7,h00,h11,h10,wtA,wtB,wtC] <;>
  (apply qa.ext <;> simp [sq] <;> ring)
lemma kL (R C:ℕ) (u:Fin (R+1)→qa) (v:Fin C→qa)
  (L R_bd:Fin (R+1)→Bool) (T B_bd:Fin C→Bool) :
  qd (R+1) C u v L T R_bd B_bd =
  ∑ m:Fin C→Bool,
   qd R C (u∘Fin.castSucc) v (L∘Fin.castSucc) T (R_bd∘Fin.castSucc) m *
   qd 1 C (fun _=>u (Fin.last R)) v (fun _=>L (Fin.last R)) m (fun _=>R_bd (Fin.last R)) B_bd:=by
 rw [zo,qB];let e:(Fin C→Bool) ≃ (Fin C→Bool) :=
  {toFun:=fun m j=>!(m j.rev)
   invFun:=fun m j=>!(m j.rev)
   left_inv:=fun m=>by funext j;simp
   right_inv:=fun m=>by funext j;simp }
 rw [← e.symm.sum_comp];refine _E rfl fun m _=>?_;rw [zo R C (u∘Fin.castSucc) v (L∘Fin.castSucc) T (R_bd∘Fin.castSucc) m,
   zo 1 C (fun _=>u (Fin.last R)) v (fun _=>L (Fin.last R)) m (fun _=>R_bd (Fin.last R)) B_bd]
 rfl
lemma wC (t:qa) (v:Fin 2→qa) :
  qs 2 ![t,q*t] v (q^2*t)=0:=by
 unfold qs;rw [_H];refine _K fun b' _=>?_;have ad:∀ (b:Fin 2→Bool) (c:Bool),
   qd 2 5 ![t,q*t] (qj v (q^2*t))
    (fun _=>false) (fun _=>false) (fun _=>true) (qr b b' c) =
   ∑ m2:Fin 2→Bool,∑ m3:Fin 2→Bool,∑ m4:Fin 2→Bool,
    qd 2 2 ![t,q*t] v (fun _=>false) (fun _=>false) m2 b *
    qd 2 1 ![t,q*t] (fun _=>q^2*t) m2 (fun _=>false) m3 (fun _=>c) *
    qd 2 1 ![t,q*t] (fun _=>v 1) m3 (fun _=>false) m4 (fun _=>b' 1) *
    qd 2 1 ![t,q*t] (fun _=>v 0) m4 (fun _=>false) (fun _=>true) (fun _=>b' 0):=by
  intro b c;rw [qB (C:=4)];have h4:qj v (q^2*t) (Fin.last 4)=v 0:=by simp [qj]
  have hb4:qr b b' c (Fin.last 4)=b' 0:=by simp [qr]
  simp_rw [h4,hb4]
  conv_lhs=>arg 2;ext m4;rw [qB (C:=3)]
  have h3:(qj v (q^2*t)∘Fin.castSucc) (Fin.last 3)=v 1:=by simp [qj]
  have hb3:(qr b b' c∘Fin.castSucc) (Fin.last 3)=b' 1:=by simp [qr]
  simp_rw [h3,hb3]
  conv_lhs=>arg 2;ext m4;arg 1;arg 2;ext m3;rw [qB (C:=2)]
  have h2:((qj v (q^2*t)∘Fin.castSucc)∘Fin.castSucc) (Fin.last 2)=q^2*t:=by simp [qj]
  have hb2:((qr b b' c∘Fin.castSucc)∘Fin.castSucc) (Fin.last 2)=c:=by simp [qr]
  have hv2:(((qj v (q^2*t)∘Fin.castSucc)∘Fin.castSucc)∘Fin.castSucc)=v:=by
   funext j;fin_cases j <;> simp [qj]
  have ag:(((qr b b' c∘Fin.castSucc)∘Fin.castSucc)∘Fin.castSucc)=b:=by
   funext j;fin_cases j <;> simp [qr]
  simp_rw [h2,hb2,hv2,ag,const_comp,_N];rw [_H]
  conv_lhs=>arg 2;ext m3;rw [_H]
  rw [_H]
 have aa:∀ (m2:Fin 2→Bool) (c:Bool),
   (∑ b:Fin 2→Bool,
    qd 2 2 ![t,q*t] v (fun _=>false) (fun _=>false) m2 b *
    qd 1 2 (fun _=>q^2*t) v (fun _=>false) b (fun _=>c) (fun j=>!(b' j))) =
   qd 3 2 ![t,q*t,q^2*t] v (fun _=>false) (fun _=>false)
    ![m2 0,m2 1,c] (fun j=>!(b' j)):=by
  intro m2 c;rw [kL (R:=2) (C:=2)];refine _E rfl fun b _=>?_;have hu:(![t,q*t,q^2*t]:Fin 3→qa)∘Fin.castSucc=![t,q*t]:=by
   funext i;fin_cases i <;> rfl
  have hr:(![m2 0,m2 1,c]:Fin 3→Bool)∘Fin.castSucc=m2:=by
   funext i;fin_cases i <;> rfl
  rw [hu,hr,const_comp];rfl
 let w:(Fin 3→Bool)→qa:=fun R =>
  qd 3 2 ![t,q*t,q^2*t] v (fun _=>false) (fun _=>false) R (fun j=>!(b' j))
 have hw:zO w:=kK 2 t v (fun j=>!(b' j));let d3:(Fin 2→Bool)→qa:=fun m3 =>
  ∑ L:Fin 3→Bool,w L *
   qd 2 1 ![t,q*t] (fun _=>q^2*t) (fun i=>L i.castSucc) (fun _=>false) m3 (fun _=>L 2)
 have hd3:wb d3:=vD t w hw;let d4:(Fin 2→Bool)→qa:=fun m4 =>
  ∑ m3:Fin 2→Bool,d3 m3*qd 2 1 ![t,q*t] (fun _=>v 1) m3 (fun _=>false) m4 (fun _=>b' 1)
 have hd4:wb d4:=w3 t (v 1) (b' 1) d3 hd3;let d5:(Fin 2→Bool)→qa:=fun R =>
  ∑ m4:Fin 2→Bool,d4 m4*qd 2 1 ![t,q*t] (fun _=>v 0) m4 (fun _=>false) R (fun _=>b' 0)
 have hd5:wb d5:=w3 t (v 0) (b' 0) d4 hd4;have ab :
   (∑ b:Fin 2→Bool,∑ c:Bool,
    qd 2 5 ![t,q*t] (qj v (q^2*t))
     (fun _=>false) (fun _=>false) (fun _=>true) (qr b b' c) *
    qd 1 2 (fun _=>q^2*t) v (fun _=>false) b (fun _=>c) (fun j=>!(b' j))) =
   d5 ![true,true]:=by
  simp_rw [ad,_N];rw [_H];have h1:∀ c:Bool,
    (∑ b:Fin 2→Bool,∑ m2:Fin 2→Bool,∑ m3:Fin 2→Bool,∑ m4:Fin 2→Bool,
     qd 2 2 ![t,q*t] v (fun _=>false) (fun _=>false) m2 b *
     qd 2 1 ![t,q*t] (fun _=>q^2*t) m2 (fun _=>false) m3 (fun _=>c) *
     qd 2 1 ![t,q*t] (fun _=>v 1) m3 (fun _=>false) m4 (fun _=>b' 1) *
     qd 2 1 ![t,q*t] (fun _=>v 0) m4 (fun _=>false) (fun _=>true) (fun _=>b' 0) *
     qd 1 2 (fun _=>q^2*t) v (fun _=>false) b (fun _=>c) (fun j=>!(b' j))) =
    ∑ m4:Fin 2→Bool,∑ m3:Fin 2→Bool,∑ m2:Fin 2→Bool,
     w ![m2 0,m2 1,c] *
     qd 2 1 ![t,q*t] (fun _=>q^2*t) m2 (fun _=>false) m3 (fun _=>c) *
     qd 2 1 ![t,q*t] (fun _=>v 1) m3 (fun _=>false) m4 (fun _=>b' 1) *
     qd 2 1 ![t,q*t] (fun _=>v 0) m4 (fun _=>false) (fun _=>true) (fun _=>b' 0):=by
   intro c;rw [_H]
   conv_lhs=>arg 2;ext m2;rw [_H]
   conv_lhs=>arg 2;ext m2;arg 2;ext m3;rw [_H]
   have ac:∀ m2 m3 m4:Fin 2→Bool,
     (∑ b:Fin 2→Bool,
      qd 2 2 ![t,q*t] v (fun _=>false) (fun _=>false) m2 b *
      qd 2 1 ![t,q*t] (fun _=>q^2*t) m2 (fun _=>false) m3 (fun _=>c) *
      qd 2 1 ![t,q*t] (fun _=>v 1) m3 (fun _=>false) m4 (fun _=>b' 1) *
      qd 2 1 ![t,q*t] (fun _=>v 0) m4 (fun _=>false) (fun _=>true) (fun _=>b' 0) *
      qd 1 2 (fun _=>q^2*t) v (fun _=>false) b (fun _=>c) (fun j=>!(b' j))) =
     w ![m2 0,m2 1,c] *
     qd 2 1 ![t,q*t] (fun _=>q^2*t) m2 (fun _=>false) m3 (fun _=>c) *
     qd 2 1 ![t,q*t] (fun _=>v 1) m3 (fun _=>false) m4 (fun _=>b' 1) *
     qd 2 1 ![t,q*t] (fun _=>v 0) m4 (fun _=>false) (fun _=>true) (fun _=>b' 0):=by
    intro m2 m3 m4;dsimp only [w];rw [← aa m2 c,_N,_N,_N];refine _E rfl fun b _=>by ring
   simp_rw [ac];rw [_H]
   conv_lhs=>arg 2;ext m3;rw [_H]
   rw [_H]
  simp_rw [h1];rw [_H]
  conv_lhs=>arg 2;ext m4;rw [_H]
  have ae:(fun _:Fin 2=>true)=![true,true]:=by funext i;fin_cases i <;> rfl
  simp_rw [ae];dsimp only [d5,d4,d3];refine _E rfl fun m4 _=>?_;rw [_N];refine _E rfl fun m3 _=>?_;rw [_N,_N];let e3:(Fin 3→Bool) ≃ Bool×(Fin 2→Bool) :=
   {toFun:=fun L=>(L 2,fun i=>L i.castSucc)
    invFun:=fun p=>![p.2 0,p.2 1,p.1]
    left_inv:=fun L=>by funext i;fin_cases i <;> rfl
    right_inv:=fun ⟨c,m2⟩=>Prod.ext rfl (by funext i;fin_cases i <;> rfl) }
  rw [← e3.symm.sum_comp,_1];refine _E rfl fun c _=>_E rfl fun m2 _=>?_;have af:(fun i:Fin 2=>(![m2 0,m2 1,c]:Fin 3→Bool) i.castSucc)=m2:=by
   funext i;fin_cases i <;> rfl
  simp only [e3,Equiv.coe_fn_symm_mk,af,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
 rw [ab];exact hd5.2.1
def zt (n:ℕ):Equiv.Perm (Fin (2*(n+1)+1)) where
 toFun i :=
  if h0:i.1=0 then ⟨1,by omega⟩
  else if h1:i.1 < n+1 then ⟨i.1+1,by omega⟩
  else if h2:i.1=n+1 then ⟨0,by omega⟩
  else ⟨i.1,by omega⟩
 invFun j :=
  if h0:j.1=0 then ⟨n+1,by omega⟩
  else if h1:j.1=1 then ⟨0,by omega⟩
  else if h2:j.1 < n+2 then ⟨j.1 - 1,by omega⟩
  else ⟨j.1,by omega⟩
 left_inv i:=by
  ext;dsimp only
  have h1m:1 % (2*(n+1)+1)=1:=Nat.mod_eq_of_lt (by omega)
  by_cases h0:i.1=0
  · simp [h0,h1m]
  ·
   by_cases h1:i.1 < n+1
   ·
    simp only [y1 h0,dif_pos h1];have ha:i.1+1≠0∧i.1+1≠1∧i.1+1 < n+2:=by omega
    simp only [y1 ha.1,y1 ha.2.1,dif_pos ha.2.2];omega
   ·
    by_cases h2:i.1=n+1
    · simp [y1 h0,y1 h1,dif_pos h2,h2]
    ·
     simp only [y1 h0,y1 h1,y1 h2];have ha:i.1≠0∧i.1≠1∧¬ i.1 < n+2:=by omega
     simp only [y1 ha.1,y1 ha.2.1,y1 ha.2.2]
 right_inv j:=by
  ext;dsimp only
  have h1m:1 % (2*(n+1)+1)=1:=Nat.mod_eq_of_lt (by omega)
  by_cases h0:j.1=0
  ·
   simp only [dif_pos h0];have ha:n+1≠0∧¬ n+1 < n+1:=by omega
   simp [y1 ha.1,y1 ha.2,h0]
  ·
   by_cases h1:j.1=1
   · simp [h0,h1,h1m]
   ·
    by_cases h2:j.1 < n+2
    ·
     simp only [y1 h0,y1 h1,dif_pos h2];have hb:j.1 - 1≠0∧j.1 - 1 < n+1:=by omega
     simp only [y1 hb.1,dif_pos hb.2];omega
    ·
     simp only [y1 h0,y1 h1,y1 h2];have hc:j.1≠0∧¬ j.1 < n+1∧j.1≠n+1:=by omega
     simp only [y1 hc.1,y1 hc.2.1,y1 hc.2.2]
lemma zQ {n:ℕ} (u v:Fin (n+1)→qa) (z:qa) :
  (qc u v z∘(zt n).symm) 0=v 0 ∧
  (qc u v z∘(zt n).symm) 1=u 0 ∧
  (∀ k:Fin (2*n+1),(qc u v z∘(zt n).symm) ⟨k.1+2,by omega⟩ =
   qc (u∘Fin.succ) (v∘Fin.succ) z k):=by
 refine ⟨?_,?_,fun k=>?_⟩
 · simp [zt,qc,qb,qh]
 ·
  have h1v:(1:Fin (2*(n+1)+1)).1=1:=Nat.mod_eq_of_lt (show (1:ℕ) < 2*(n+1)+1 by omega)
  simp only [_2,zt,Equiv.coe_fn_symm_mk,h1v];simp [qc,qb,qh]
 ·
  simp only [_2,zt,Equiv.coe_fn_symm_mk,qc,qb,qh];have h0:k.1+2≠0:=by omega
  have h1:k.1+2≠1:=by omega
  simp only [y1 h0,y1 h1]
  by_cases h2:k.1+2 < n+2
  ·
   have hk:k.1 < 2*n:=by omega
   have hkn:k.1 < n:=by omega
   have aa:k.1+2 - 1 < 2*(n+1):=by omega
   have ab:k.1+2 - 1 < n+1:=by omega
   simp only [dif_pos h2,dif_pos aa,dif_pos ab,dif_pos hk,dif_pos hkn];rfl
  ·
   by_cases hk:k.1 < 2*n
   ·
    have aa:k.1+2 < 2*(n+1):=by omega
    have ac:¬ k.1+2 < n+1:=by omega
    have ad:¬ k.1 < n:=by omega
    simp only [y1 h2,dif_pos aa,y1 ac,dif_pos hk,y1 ad];congr 1;ext;dsimp;omega
   ·
    have hk2:k.1 < 2*n+1:=k.2;have ae:¬ k.1+2 < 2*(n+1):=by omega
    simp only [y1 h2,y1 ae,y1 hk]
lemma k8 (n:ℕ) (u1 v1:Fin (n+1)→qa) (z:qa)
  (hih:z*qs n (u1∘Fin.succ) (v1∘Fin.succ) z *
    qM (fun i=>qc (u1∘Fin.succ) (v1∘Fin.succ) z i^2)^2 =
   (3:qa)^n*(∏ i:Fin (2*n+1),qc (u1∘Fin.succ) (v1∘Fin.succ) z i) *
    alt (muC n) (fun i=>qc (u1∘Fin.succ) (v1∘Fin.succ) z i^2) *
    alt (muD n) (fun i=>qc (u1∘Fin.succ) (v1∘Fin.succ) z i^2))
  (hu10:u1 0=qi*v1 0) :
  z*qs (n+1) u1 v1 z*qM (fun i=>qc u1 v1 z i^2)^2 =
  (3:qa)^(n+1)*(∏ i:Fin (2*(n+1)+1),qc u1 v1 z i) *
   alt (muC (n+1)) (fun i=>qc u1 v1 z i^2) *
   alt (muD (n+1)) (fun i=>qc u1 v1 z i^2):=by
 let π:=(zt n).symm;have hπ_sq:(Equiv.Perm.sign π:qa)^2=1:=by
  rcases m8 (Equiv.Perm.sign π) with h | h <;> simp [h]
 let y:Fin (2*(n+1)+1)→qa:=fun i=>qc u1 v1 z (π i)^2;have hv_π:qM y=(Equiv.Perm.sign π:qa)*qM (fun i=>qc u1 v1 z i^2) :=
  zq π (fun i=>qc u1 v1 z i^2)
 have hC_π:alt (muC (n+1)) y =
   (Equiv.Perm.sign π:qa)*alt (muC (n+1)) (fun i=>qc u1 v1 z i^2) :=
  zb (muC (n+1)) π (fun i=>qc u1 v1 z i^2)
 have hD_π:alt (muD (n+1)) y =
   (Equiv.Perm.sign π:qa)*alt (muD (n+1)) (fun i=>qc u1 v1 z i^2) :=
  zb (muD (n+1)) π (fun i=>qc u1 v1 z i^2)
 have aa:=zQ u1 v1 z;have hy0:y 0=v1 0^2:=by dsimp only [y];rw [show qc u1 v1 z (π 0)=v1 0 from aa.1]
 have hy1:y 1=qi^2*v1 0^2:=by
  dsimp only [y];rw [show qc u1 v1 z (π 1)=u1 0 from aa.2.1,hu10,n9]
 have hyk:∀ k:Fin (2*n+1),y ⟨k.1+2,by omega⟩ =
   qc (u1∘Fin.succ) (v1∘Fin.succ) z k^2:=fun k=>by
  dsimp only [y];rw [show qc u1 v1 z (π ⟨k.1+2,by omega⟩) =
   qc (u1∘Fin.succ) (v1∘Fin.succ) z k from aa.2.2 k]
 have hprod_π:(∏ i:Fin (2*(n+1)+1),qc u1 v1 z i) =
   v1 0*u1 0*∏ k:Fin (2*n+1),qc (u1∘Fin.succ) (v1∘Fin.succ) z k:=by
  rw [← Equiv.prod_comp π (qc u1 v1 z),_h];have am:(∏ i:Fin (2*(n+1)),qc u1 v1 z (π i.succ)) =
    qc u1 v1 z (π (0:Fin (2*n+2)).succ) *
    ∏ k:Fin (2*n+1),qc u1 v1 z (π k.succ.succ) :=
   _h (n:=2*n+1) (fun i:Fin (2*n+2)=>qc u1 v1 z (π i.succ))
  rw [am];have h0:qc u1 v1 z (π 0)=v1 0:=aa.1;have h1:qc u1 v1 z (π (0:Fin (2*n+2)).succ)=u1 0:=aa.2.1;rw [h0,h1,← mul_assoc];congr 1;refine _L rfl fun k _=>aa.2.2 k
 have ao:qM (fun i=>qc u1 v1 z i^2)^2=qM y^2:=by
  rw [hv_π,n9,hπ_sq,x9]
 have an:alt (muC (n+1)) (fun i=>qc u1 v1 z i^2) *
   alt (muD (n+1)) (fun i=>qc u1 v1 z i^2) =
   alt (muC (n+1)) y*alt (muD (n+1)) y:=by
  rw [hC_π,hD_π];linear_combination -(alt (muC (n+1)) (fun i=>qc u1 v1 z i^2) *
   alt (muD (n+1)) (fun i=>qc u1 v1 z i^2))*hπ_sq
 rw [ao,hprod_π];rw [mul_assoc ((3:qa)^(n+1)*_),an];have ai:(fun j:Fin (2*n+1)=>muC (n+1) ⟨j.1,by omega⟩)=muC n:=by funext j;rfl
 have aj:(fun j:Fin (2*n+1)=>muD (n+1) ⟨j.1,by omega⟩)=muD n:=by funext j;rfl
 have ae:=kQ y;simp_rw [hy0,hy1,hyk] at ae;have ab:=zr (N:=2*n+1) (r:=1) (muC (n+1))
  (by simp [muC]) (by simp [muC,Nat.mod_eq_of_lt (show 1 < 2*(n+1)+1 by omega)]) (vv n)
  y (v1 0^2) (qi^2) k7 hy0 hy1
 have ac:=zr (N:=2*n+1) (r:=2) (muD (n+1))
  (by simp [muD]) (by simp [muD,Nat.mod_eq_of_lt (show 1 < 2*(n+1)+1 by omega)]) (vw n)
  y (v1 0^2) (qi^2) k7 hy0 hy1
 simp_rw [hyk] at ab ac;rw [ai] at ab;rw [aj] at ac;have ap:=kU n u1 v1 z hu10;have af:wtB (qi*v1 0) z*wtB z (v1 0) *
   (∏ j:Fin n,wtB (qi*v1 0) (v1 j.succ))^2 *
   (∏ i:Fin n,wtB (u1 i.succ) (v1 0))^2 =
   -(∏ k:Fin (2*n+1),(qc (u1∘Fin.succ) (v1∘Fin.succ) z k^2 - q^2*v1 0^2))^2:=by
  have ak:wtB (qi*v1 0) z*wtB z (v1 0)=-(z^2 - q^2*v1 0^2)^2:=by
   rw [zC,zD];linear_combination -(z^2 - q^2*v1 0^2)^2*q5
  have ag:(∏ j:Fin n,wtB (qi*v1 0) (v1 j.succ))*(∏ i:Fin n,wtB (u1 i.succ) (v1 0)) =
    (-1)^n*∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - q^2*v1 0^2):=by
   simp_rw [zC,zD,_M,prod_const,
    _Q,_R]
   have as:q^n*(-qi)^n=(-1)^n:=by rw [← n9];congr 1;linear_combination -q5
   have aq:(∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - q^2*v1 0^2)) =
     (∏ i:Fin n,(u1 i.succ^2 - q^2*v1 0^2)) *
     (∏ j:Fin n,(v1 j.succ^2 - q^2*v1 0^2)):=by
    rw [← prod_filter_mul_prod_filter_not univ (fun k:Fin (2*n)=>k.1 < n)];congr 1
    ·
     refine (prod_bij (fun (i:Fin n) _=>(⟨i.1,by omega⟩:Fin (2*n)))
      (fun i _=>by simp [i.2]) (fun a _ b _ h=>_b (by simpa using _Z Fin.val h))
      (fun k hk=>⟨⟨k.1,(_I.mp hk).2⟩,_F _,rfl⟩)
      (fun i _=>by simp [qh,i.2])).symm
    ·
     refine (prod_bij (fun (j:Fin n) _=>(⟨n+j.1,by omega⟩:Fin (2*n)))
      (fun j _=>by simp) (fun a _ b _ h=>_b (by have:=_Z Fin.val h;dsimp at this;omega))
      (fun k hk=>by
       have hk2:k.1 < 2*n:=k.2;have hge:=(_I.mp hk).2;exact ⟨⟨k.1 - n,by omega⟩,_F _,by ext;dsimp;omega⟩)
      (fun j _=>by
       have hge:¬ (n+j.1) < n:=by omega
       simp only [qh,hge,↓reduceDIte,_2];congr 3;ext;dsimp;omega)).symm
   rw [aq];linear_combination ((∏ j:Fin n,(v1 j.succ^2 - q^2*v1 0^2)) *
    (∏ i:Fin n,(u1 i.succ^2 - q^2*v1 0^2)))*as
  have ar:(∏ k:Fin (2*n+1),(qc (u1∘Fin.succ) (v1∘Fin.succ) z k^2 - q^2*v1 0^2)) =
    (∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - q^2*v1 0^2)) *
    (z^2 - q^2*v1 0^2):=by
   rw [_j];simp [qc]
  rw [ar,ak];have hsq:((∏ j:Fin n,wtB (qi*v1 0) (v1 j.succ))*(∏ i:Fin n,wtB (u1 i.succ) (v1 0)))^2 =
    (∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - q^2*v1 0^2))^2:=by
   rw [ag,n9,← pow_mul,mul_comm n 2,pow_mul];norm_num
  linear_combination -(z^2 - q^2*v1 0^2)^2*hsq
 have ad:(∏ k:Fin (2*n+1),((qc (u1∘Fin.succ) (v1∘Fin.succ) z k^2)^3 - (v1 0^2)^3)) =
   (∏ k:Fin (2*n+1),(qc (u1∘Fin.succ) (v1∘Fin.succ) z k^2 - v1 0^2) *
    (qc (u1∘Fin.succ) (v1∘Fin.succ) z k^2 - qi^2*v1 0^2)) *
   (∏ k:Fin (2*n+1),(qc (u1∘Fin.succ) (v1∘Fin.succ) z k^2 - q^2*v1 0^2)):=by
  rw [← _M];refine _L rfl fun k _=>zM _ _
 have al:-(wtC (qi*v1 0) (v1 0)*wtB (qi*v1 0) (v1 0)*(qi^2*v1 0^2 - v1 0^2)^2) =
   3*(v1 0*(qi*v1 0))*(((qi^2)^1 - 1)*(v1 0^2)^1)*(((qi^2)^2 - 1)*(v1 0^2)^2):=by
  have ah:-(wtC qi 1*wtB qi 1*(qi^2 - 1)^2) =
    (3:qa)*qi*((qi^2)^1 - 1)*((qi^2)^2 - 1):=by
   have h3:(3:qa)=⟨3,0⟩:=rfl;rw [h3];unfold wtC wtB;apply qa.ext <;> simp [sq] <;> norm_num
  unfold wtC wtB at ah ⊢;linear_combination v1 0^8*ah
 rw [ap,ae,ab,ac,ad,hu10,p0 (3:qa) n];set Pq:=∏ k:Fin (2*n+1),(qc (u1∘Fin.succ) (v1∘Fin.succ) z k^2 - q^2*v1 0^2);set P1:=∏ k:Fin (2*n+1),(qc (u1∘Fin.succ) (v1∘Fin.succ) z k^2 - v1 0^2) *
   (qc (u1∘Fin.succ) (v1∘Fin.succ) z k^2 - qi^2*v1 0^2)
 set V:=qM (fun k=>qc (u1∘Fin.succ) (v1∘Fin.succ) z k^2);set Z0:=qs n (u1∘Fin.succ) (v1∘Fin.succ) z;set Bprod:=wtB (qi*v1 0) z*wtB z (v1 0)*(∏ j:Fin n,wtB (qi*v1 0) (v1 j.succ))^2 *
   (∏ i:Fin n,wtB (u1 i.succ) (v1 0))^2
 have hB:Bprod=-Pq^2:=af;have hL:z*(wtC (qi*v1 0) (v1 0)*wtB (qi*v1 0) (v1 0)*wtB (qi*v1 0) z*wtB z (v1 0) *
   (∏ j:Fin n,wtB (qi*v1 0) (v1 j.succ))^2*(∏ i:Fin n,wtB (u1 i.succ) (v1 0))^2*Z0) *
   ((qi^2*v1 0^2 - v1 0^2)*P1*V)^2 =
   -(wtC (qi*v1 0) (v1 0)*wtB (qi*v1 0) (v1 0)*(qi^2*v1 0^2 - v1 0^2)^2) *
   Pq^2*P1^2*(z*Z0*V^2):=by
  have:z*(wtC (qi*v1 0) (v1 0)*wtB (qi*v1 0) (v1 0)*wtB (qi*v1 0) z*wtB z (v1 0) *
    (∏ j:Fin n,wtB (qi*v1 0) (v1 j.succ))^2*(∏ i:Fin n,wtB (u1 i.succ) (v1 0))^2*Z0) *
    ((qi^2*v1 0^2 - v1 0^2)*P1*V)^2 =
    wtC (qi*v1 0) (v1 0)*wtB (qi*v1 0) (v1 0)*(qi^2*v1 0^2 - v1 0^2)^2 *
    Bprod*P1^2*(z*Z0*V^2):=by dsimp only [Bprod];ring
  rw [this,hB];ring
 calc
  _ = -(wtC (qi*v1 0) (v1 0)*wtB (qi*v1 0) (v1 0)*(qi^2*v1 0^2 - v1 0^2)^2) *
     Pq^2*P1^2*(z*Z0*V^2):=hL
  _ = _:=by rw [al,hih];ring
lemma wk (n:ℕ) (u1 v1:Fin (n+1)→qa) (z:qa)
  (hih:z*qs n (u1∘Fin.succ) (v1∘Fin.succ) z *
    qM (fun i=>qc (u1∘Fin.succ) (v1∘Fin.succ) z i^2)^2 =
   (3:qa)^n*(∏ i:Fin (2*n+1),qc (u1∘Fin.succ) (v1∘Fin.succ) z i) *
    alt (muC n) (fun i=>qc (u1∘Fin.succ) (v1∘Fin.succ) z i^2) *
    alt (muD n) (fun i=>qc (u1∘Fin.succ) (v1∘Fin.succ) z i^2))
  (hu10:u1 0=q*v1 0) :
  z*qs (n+1) u1 v1 z*qM (fun i=>qc u1 v1 z i^2)^2 =
  (3:qa)^(n+1)*(∏ i:Fin (2*(n+1)+1),qc u1 v1 z i) *
   alt (muC (n+1)) (fun i=>qc u1 v1 z i^2) *
   alt (muD (n+1)) (fun i=>qc u1 v1 z i^2):=by
 let π:=(zt n).symm;have hπ_sq:(Equiv.Perm.sign π:qa)^2=1:=by
  rcases m8 (Equiv.Perm.sign π) with h | h <;> simp [h]
 let y:Fin (2*(n+1)+1)→qa:=fun i=>qc u1 v1 z (π i)^2;have hv_π:qM y=(Equiv.Perm.sign π:qa)*qM (fun i=>qc u1 v1 z i^2) :=
  zq π (fun i=>qc u1 v1 z i^2)
 have hC_π:alt (muC (n+1)) y =
   (Equiv.Perm.sign π:qa)*alt (muC (n+1)) (fun i=>qc u1 v1 z i^2) :=
  zb (muC (n+1)) π (fun i=>qc u1 v1 z i^2)
 have hD_π:alt (muD (n+1)) y =
   (Equiv.Perm.sign π:qa)*alt (muD (n+1)) (fun i=>qc u1 v1 z i^2) :=
  zb (muD (n+1)) π (fun i=>qc u1 v1 z i^2)
 have aa:=zQ u1 v1 z;have hy0:y 0=v1 0^2:=by dsimp only [y];rw [show qc u1 v1 z (π 0)=v1 0 from aa.1]
 have hy1:y 1=q^2*v1 0^2:=by
  dsimp only [y];rw [show qc u1 v1 z (π 1)=u1 0 from aa.2.1,hu10,n9]
 have hyk:∀ k:Fin (2*n+1),y ⟨k.1+2,by omega⟩ =
   qc (u1∘Fin.succ) (v1∘Fin.succ) z k^2:=fun k=>by
  dsimp only [y];rw [show qc u1 v1 z (π ⟨k.1+2,by omega⟩) =
   qc (u1∘Fin.succ) (v1∘Fin.succ) z k from aa.2.2 k]
 have hprod_π:(∏ i:Fin (2*(n+1)+1),qc u1 v1 z i) =
   v1 0*u1 0*∏ k:Fin (2*n+1),qc (u1∘Fin.succ) (v1∘Fin.succ) z k:=by
  rw [← Equiv.prod_comp π (qc u1 v1 z),_h];have am:(∏ i:Fin (2*(n+1)),qc u1 v1 z (π i.succ)) =
    qc u1 v1 z (π (0:Fin (2*n+2)).succ) *
    ∏ k:Fin (2*n+1),qc u1 v1 z (π k.succ.succ) :=
   _h (n:=2*n+1) (fun i:Fin (2*n+2)=>qc u1 v1 z (π i.succ))
  rw [am];have h0:qc u1 v1 z (π 0)=v1 0:=aa.1;have h1:qc u1 v1 z (π (0:Fin (2*n+2)).succ)=u1 0:=aa.2.1;rw [h0,h1,← mul_assoc];congr 1;refine _L rfl fun k _=>aa.2.2 k
 have ao:qM (fun i=>qc u1 v1 z i^2)^2=qM y^2:=by
  rw [hv_π,n9,hπ_sq,x9]
 have an:alt (muC (n+1)) (fun i=>qc u1 v1 z i^2) *
   alt (muD (n+1)) (fun i=>qc u1 v1 z i^2) =
   alt (muC (n+1)) y*alt (muD (n+1)) y:=by
  rw [hC_π,hD_π];linear_combination -(alt (muC (n+1)) (fun i=>qc u1 v1 z i^2) *
   alt (muD (n+1)) (fun i=>qc u1 v1 z i^2))*hπ_sq
 rw [ao,hprod_π];rw [mul_assoc ((3:qa)^(n+1)*_),an];have ai:(fun j:Fin (2*n+1)=>muC (n+1) ⟨j.1,by omega⟩)=muC n:=by funext j;rfl
 have aj:(fun j:Fin (2*n+1)=>muD (n+1) ⟨j.1,by omega⟩)=muD n:=by funext j;rfl
 have ae:=kQ y;simp_rw [hy0,hy1,hyk] at ae;have ab:=zr (N:=2*n+1) (r:=1) (muC (n+1))
  (by simp [muC]) (by simp [muC,Nat.mod_eq_of_lt (show 1 < 2*(n+1)+1 by omega)]) (vv n)
  y (v1 0^2) (q^2) wS hy0 hy1
 have ac:=zr (N:=2*n+1) (r:=2) (muD (n+1))
  (by simp [muD]) (by simp [muD,Nat.mod_eq_of_lt (show 1 < 2*(n+1)+1 by omega)]) (vw n)
  y (v1 0^2) (q^2) wS hy0 hy1
 simp_rw [hyk] at ab ac;rw [ai] at ab;rw [aj] at ac;have ap:=k4 n u1 v1 z hu10;have af:wtA (q*v1 0) z*wtA z (v1 0) *
   (∏ j:Fin n,wtA (q*v1 0) (v1 j.succ))^2 *
   (∏ i:Fin n,wtA (u1 i.succ) (v1 0))^2 =
   -(∏ k:Fin (2*n+1),(qc (u1∘Fin.succ) (v1∘Fin.succ) z k^2 - qi^2*v1 0^2))^2:=by
  have ak:wtA (q*v1 0) z*wtA z (v1 0)=-(z^2 - qi^2*v1 0^2)^2:=by
   rw [z5,kO];linear_combination -(z^2 - qi^2*v1 0^2)^2*q5
  have ag:(∏ j:Fin n,wtA (q*v1 0) (v1 j.succ))*(∏ i:Fin n,wtA (u1 i.succ) (v1 0)) =
    (-1)^n*∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - qi^2*v1 0^2):=by
   simp_rw [z5,kO,_M,prod_const,
    _Q,_R]
   have as:(-qi)^n*q^n=(-1)^n:=by rw [← n9];congr 1;linear_combination -q5
   have aq:(∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - qi^2*v1 0^2)) =
     (∏ i:Fin n,(u1 i.succ^2 - qi^2*v1 0^2)) *
     (∏ j:Fin n,(v1 j.succ^2 - qi^2*v1 0^2)):=by
    rw [← prod_filter_mul_prod_filter_not univ (fun k:Fin (2*n)=>k.1 < n)];congr 1
    ·
     refine (prod_bij (fun (i:Fin n) _=>(⟨i.1,by omega⟩:Fin (2*n)))
      (fun i _=>by simp [i.2]) (fun a _ b _ h=>_b (by simpa using _Z Fin.val h))
      (fun k hk=>⟨⟨k.1,(_I.mp hk).2⟩,_F _,rfl⟩)
      (fun i _=>by simp [qh,i.2])).symm
    ·
     refine (prod_bij (fun (j:Fin n) _=>(⟨n+j.1,by omega⟩:Fin (2*n)))
      (fun j _=>by simp) (fun a _ b _ h=>_b (by have:=_Z Fin.val h;dsimp at this;omega))
      (fun k hk=>by
       have hk2:k.1 < 2*n:=k.2;have hge:=(_I.mp hk).2;exact ⟨⟨k.1 - n,by omega⟩,_F _,by ext;dsimp;omega⟩)
      (fun j _=>by
       have hge:¬ (n+j.1) < n:=by omega
       simp only [qh,hge,↓reduceDIte,_2];congr 3;ext;dsimp;omega)).symm
   rw [aq];linear_combination ((∏ j:Fin n,(v1 j.succ^2 - qi^2*v1 0^2)) *
    (∏ i:Fin n,(u1 i.succ^2 - qi^2*v1 0^2)))*as
  have ar:(∏ k:Fin (2*n+1),(qc (u1∘Fin.succ) (v1∘Fin.succ) z k^2 - qi^2*v1 0^2)) =
    (∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - qi^2*v1 0^2)) *
    (z^2 - qi^2*v1 0^2):=by
   rw [_j];simp [qc]
  rw [ar,ak];have hsq:((∏ j:Fin n,wtA (q*v1 0) (v1 j.succ))*(∏ i:Fin n,wtA (u1 i.succ) (v1 0)))^2 =
    (∏ k:Fin (2*n),(qh (u1∘Fin.succ) (v1∘Fin.succ) k^2 - qi^2*v1 0^2))^2:=by
   rw [ag,n9,← pow_mul,mul_comm n 2,pow_mul];norm_num
  linear_combination -(z^2 - qi^2*v1 0^2)^2*hsq
 have ad:(∏ k:Fin (2*n+1),((qc (u1∘Fin.succ) (v1∘Fin.succ) z k^2)^3 - (v1 0^2)^3)) =
   (∏ k:Fin (2*n+1),(qc (u1∘Fin.succ) (v1∘Fin.succ) z k^2 - v1 0^2) *
    (qc (u1∘Fin.succ) (v1∘Fin.succ) z k^2 - q^2*v1 0^2)) *
   (∏ k:Fin (2*n+1),(qc (u1∘Fin.succ) (v1∘Fin.succ) z k^2 - qi^2*v1 0^2)):=by
  rw [← _M];refine _L rfl fun k _=>by rw [zM];ring
 have al:-(wtC (q*v1 0) (v1 0)*wtA (q*v1 0) (v1 0)*(q^2*v1 0^2 - v1 0^2)^2) =
   3*(v1 0*(q*v1 0))*(((q^2)^1 - 1)*(v1 0^2)^1)*(((q^2)^2 - 1)*(v1 0^2)^2):=by
  have ah:-(wtC q 1*wtA q 1*(q^2 - 1)^2) =
    (3:qa)*q*((q^2)^1 - 1)*((q^2)^2 - 1):=by
   have h3:(3:qa)=⟨3,0⟩:=rfl;rw [h3];unfold wtC wtA;apply qa.ext <;> simp [sq] <;> norm_num
  unfold wtC wtA at ah ⊢;linear_combination v1 0^8*ah
 rw [ap,ae,ab,ac,ad,hu10,p0 (3:qa) n];set Pqi:=∏ k:Fin (2*n+1),(qc (u1∘Fin.succ) (v1∘Fin.succ) z k^2 - qi^2*v1 0^2);set P1:=∏ k:Fin (2*n+1),(qc (u1∘Fin.succ) (v1∘Fin.succ) z k^2 - v1 0^2) *
   (qc (u1∘Fin.succ) (v1∘Fin.succ) z k^2 - q^2*v1 0^2)
 set V:=qM (fun k=>qc (u1∘Fin.succ) (v1∘Fin.succ) z k^2);set Z0:=qs n (u1∘Fin.succ) (v1∘Fin.succ) z;set Aprod:=wtA (q*v1 0) z*wtA z (v1 0)*(∏ j:Fin n,wtA (q*v1 0) (v1 j.succ))^2 *
   (∏ i:Fin n,wtA (u1 i.succ) (v1 0))^2
 have hA:Aprod=-Pqi^2:=af;have hL:z*(wtC (q*v1 0) (v1 0)*wtA (q*v1 0) (v1 0)*wtA (q*v1 0) z*wtA z (v1 0) *
   (∏ j:Fin n,wtA (q*v1 0) (v1 j.succ))^2*(∏ i:Fin n,wtA (u1 i.succ) (v1 0))^2*Z0) *
   ((q^2*v1 0^2 - v1 0^2)*P1*V)^2 =
   -(wtC (q*v1 0) (v1 0)*wtA (q*v1 0) (v1 0)*(q^2*v1 0^2 - v1 0^2)^2) *
   Pqi^2*P1^2*(z*Z0*V^2):=by
  have:z*(wtC (q*v1 0) (v1 0)*wtA (q*v1 0) (v1 0)*wtA (q*v1 0) z*wtA z (v1 0) *
    (∏ j:Fin n,wtA (q*v1 0) (v1 j.succ))^2*(∏ i:Fin n,wtA (u1 i.succ) (v1 0))^2*Z0) *
    ((q^2*v1 0^2 - v1 0^2)*P1*V)^2 =
    wtC (q*v1 0) (v1 0)*wtA (q*v1 0) (v1 0)*(q^2*v1 0^2 - v1 0^2)^2 *
    Aprod*P1^2*(z*Z0*V^2):=by dsimp only [Aprod];ring
  rw [this,hA];ring
 calc
  _ = -(wtC (q*v1 0) (v1 0)*wtA (q*v1 0) (v1 0)*(q^2*v1 0^2 - v1 0^2)^2) *
     Pqi^2*P1^2*(z*Z0*V^2):=hL
  _ = _:=by rw [al,hih];ring
lemma kV (n:ℕ) (u1 v1:Fin (n+1)→qa) (z:qa)
  (hih:z*qs n (u1∘Fin.succ) (v1∘Fin.succ) z *
    qM (fun i=>qc (u1∘Fin.succ) (v1∘Fin.succ) z i^2)^2 =
   (3:qa)^n*(∏ i:Fin (2*n+1),qc (u1∘Fin.succ) (v1∘Fin.succ) z i) *
    alt (muC n) (fun i=>qc (u1∘Fin.succ) (v1∘Fin.succ) z i^2) *
    alt (muD n) (fun i=>qc (u1∘Fin.succ) (v1∘Fin.succ) z i^2))
  (hcase:u1 0=qi*v1 0∨u1 0=q*v1 0) :
  z*qs (n+1) u1 v1 z*qM (fun i=>qc u1 v1 z i^2)^2 =
  (3:qa)^(n+1)*(∏ i:Fin (2*(n+1)+1),qc u1 v1 z i) *
   alt (muC (n+1)) (fun i=>qc u1 v1 z i^2) *
   alt (muD (n+1)) (fun i=>qc u1 v1 z i^2):=by
 rcases hcase with h | h
 · exact k8 n u1 v1 z hih h
 · exact wk n u1 v1 z hih h
lemma kX (u v:Fin 1→qa) (z:qa) :
  z*qs 1 u v z*qM (fun i=>qc u v z i^2)^2 =
  (3:qa)^1*(∏ i:Fin 3,qc u v z i) *
   alt (muC 1) (fun i=>qc u v z i^2) *
   alt (muD 1) (fun i=>qc u v z i^2):=by
 have hC1:∀ y:Fin 3→qa,alt (muC 1) y=(y 0+y 1+y 2)*qM y:=by
  intro y;unfold alt qM;rw [Matrix.det_fin_three,Matrix.det_fin_three];simp only [Matrix.of_apply,muC];norm_num;ring
 have hD1:∀ y:Fin 3→qa,alt (muD 1) y=(y 0*y 1+y 0*y 2+y 1*y 2)*qM y:=by
  intro y;unfold alt qM;rw [Matrix.det_fin_three,Matrix.det_fin_three];simp only [Matrix.of_apply,muD];norm_num;ring
 have aa:(∏ i:Fin 3,qc u v z i)=u 0*v 0*z:=by
  rw [Fin.prod_univ_three];simp [qc,qb,qh]
 have hy0:qc u v z 0=u 0:=by simp [qc,qb,qh]
 have hy1:qc u v z 1=v 0:=by simp [qc,qb,qh]
 have hy2:qc u v z 2=z:=by simp [qc,qb,qh]
 have hZ1:qs 1 u v z =
   wtC (u 0) (v 0)*(wtA (u 0) (v 0)*wtA (u 0) z*wtA z (v 0) +
    wtB (u 0) (v 0)*wtB (u 0) z*wtB z (v 0)) +
   wtA (u 0) (v 0)*wtB (u 0) (v 0)*wtC (u 0) z*wtC z (v 0):=by
  unfold qs;let e1:(Fin 1→Bool) ≃ Bool :=
   {toFun:=fun f=>f 0,invFun:=fun b _=>b
    left_inv:=fun f=>by funext i;fin_cases i;rfl
    right_inv:=fun _=>rfl }
  rw [← e1.symm.sum_comp];simp_rw [← e1.symm.sum_comp,_0];have h3:∀ (b b' c:Bool),
    qd 1 3 u (qj v z) (fun _=>false) (fun _=>false) (fun _=>true)
     (qr (n:=1) (fun _=>b) (fun _=>b') c) =
    ∑ m1:Bool,∑ m2:Bool,
     wtV (u 0) (v 0) false false m1 b *
     wtV (u 0) z m1 false m2 c *
     wtV (u 0) (v 0) m2 false true b':=by
   intro b b' c;have hu:u=fun _=>u 0:=by funext i;fin_cases i;rfl
   rw [hu,zm (C:=2)];refine _E rfl fun m1 _=>?_;rw [zm (C:=1),_G];refine _E rfl fun m2 _=>?_;rw [zm (C:=0),_0];simp [zs,qj,qr,_2];ring
  simp_rw [e1,Equiv.coe_fn_symm_mk,h3,q8,_0];simp only [_8,_9,wtV,x5,x4,x6,x7];ring
 have ac:∀ A B C:qa,
   (q - qi)*((q*A - qi*B)*(q*A - qi*C)*(q*C - qi*B) +
    (q*B - qi*A)*(q*C - qi*A)*(q*B - qi*C)) +
   (q - qi)^2*C*(q*A - qi*B)*(q*B - qi*A) =
   3*(A+B+C)*(A*B+A*C+B*C):=by
  intro A B C;have h3:(3:qa)=⟨3,0⟩:=rfl;rw [h3];apply qa.ext <;> simp [sq] <;> ring
 rw [hC1,hD1,aa,hy0,hy1,hy2,hZ1];have ab:qs 1 u v z =
   3*(u 0*v 0)*(u 0^2+v 0^2+z^2) *
    (u 0^2*v 0^2+u 0^2*z^2+v 0^2*z^2):=by
  rw [hZ1];unfold wtA wtB wtC;linear_combination (u 0*v 0)*ac (u 0^2) (v 0^2) (z^2)
 rw [← hZ1,ab];ring
lemma zk (n:ℕ)
  (hih:∀ (u v:Fin n→qa) (z:qa),
   z*qs n u v z*qM (fun i=>qc u v z i^2)^2 =
   (3:qa)^n*(∏ i:Fin (2*n+1),qc u v z i) *
    alt (muC n) (fun i=>qc u v z i^2) *
    alt (muD n) (fun i=>qc u v z i^2))
  (u_rest:Fin n→qa) (v':Fin (n+1)→qa) (z:qa)
  (hinj_rest:Function.Injective (fun k:Fin (2*n+2) =>
   qc (Fin.cases 0 u_rest) v' z k.succ^2))
  (hv_nz:∀ j:Fin (n+1),v' j≠0)
  (hv_sq_inj:Function.Injective (fun j:Fin (n+1)=>v' j^2))
  (hdisj_qqi:∀ a b:Fin (n+1),q^2*v' a^2≠qi^2*v' b^2)
  (x0:qa) (hx0_nz:x0≠0)
  (hx0_qi:∀ j:Fin (n+1),x0^2≠qi^2*v' j^2)
  (hx0_q:∀ j:Fin (n+1),x0^2≠q^2*v' j^2)
  (hx0_vand:qM (fun i=>qc (Fin.cases x0 u_rest) v' z i^2)≠0)
  (hqi_ne_rest:∀ (j:Fin (n+1)) (k:Fin (2*n+2)),
   qi^2*v' j^2≠qc (Fin.cases 0 u_rest) v' z k.succ^2)
  (hq_ne_rest:∀ (j:Fin (n+1)) (k:Fin (2*n+2)),
   q^2*v' j^2≠qc (Fin.cases 0 u_rest) v' z k.succ^2)
  (hx0_eq:z*qs (n+1) (Fin.cases x0 u_rest) v' z *
    qM (fun i=>qc (Fin.cases x0 u_rest) v' z i^2)^2 =
   (3:qa)^(n+1)*(∏ i:Fin (2*(n+1)+1),qc (Fin.cases x0 u_rest) v' z i) *
    alt (muC (n+1)) (fun i=>qc (Fin.cases x0 u_rest) v' z i^2) *
    alt (muD (n+1)) (fun i=>qc (Fin.cases x0 u_rest) v' z i^2)) :
  ∀ t:qa,
   z*qs (n+1) (Fin.cases t u_rest) v' z *
    qM (fun i=>qc (Fin.cases t u_rest) v' z i^2)^2 =
   (3:qa)^(n+1)*(∏ i:Fin (2*(n+1)+1),qc (Fin.cases t u_rest) v' z i) *
    alt (muC (n+1)) (fun i=>qc (Fin.cases t u_rest) v' z i^2) *
    alt (muD (n+1)) (fun i=>qc (Fin.cases t u_rest) v' z i^2):=by
 let y0:Fin (2*n+3)→qa:=fun i=>qc (Fin.cases 0 u_rest) v' z i^2;have ag:∀ t:qa,(fun i=>qc (Fin.cases t u_rest) v' z i^2) =
   Function.update y0 0 (t^2):=by
  intro t;funext i
  by_cases hi:i=0
  · subst hi;simp [qc,qb,qh]
  ·
   rw [_6 hi];dsimp only [y0,qc,qb,qh];split_ifs with h1 h2
   ·
    have hne:(⟨i.1,h2⟩:Fin (n+1))≠0:=fun h=>hi (_b (by simpa using _Z Fin.val h))
    rcases m9 hne with ⟨k,hk⟩;rw [hk];rfl
   · rfl
   · rfl
 obtain ⟨pC,hpC_deg,hpC_eq⟩:=k3 (M:=3*(n+1)) (muC (n+1))
  (fun j=>by simp only [muC];omega) y0 hinj_rest
 obtain ⟨pD,hpD_deg,hpD_eq⟩:=k3 (M:=3*(n+1)) (muD (n+1))
  (fun j=>by simp only [muD];omega) y0 hinj_rest
 let ad:qa:=∏ k:Fin (2*n+2),qc (Fin.cases 0 u_rest) v' z k.succ;have ak:∀ t:qa,(∏ i:Fin (2*(n+1)+1),qc (Fin.cases t u_rest) v' z i) =
   t*ad:=by
  intro t;rw [_h];have h0:qc (Fin.cases t u_rest) v' z 0=t:=by simp [qc,qb,qh]
  rw [h0];congr 1
 let F:qa→qa:=fun t =>
  z*qs (n+1) (Fin.cases t u_rest) v' z -
  (3:qa)^(n+1)*(t*ad)*pC.eval (t^2)*pD.eval (t^2)
 have ae:∀ t:qa,
   z*qs (n+1) (Fin.cases t u_rest) v' z *
    qM (fun i=>qc (Fin.cases t u_rest) v' z i^2)^2 -
   (3:qa)^(n+1)*(∏ i:Fin (2*(n+1)+1),qc (Fin.cases t u_rest) v' z i) *
    alt (muC (n+1)) (fun i=>qc (Fin.cases t u_rest) v' z i^2) *
    alt (muD (n+1)) (fun i=>qc (Fin.cases t u_rest) v' z i^2) =
   F t*qM (fun i=>qc (Fin.cases t u_rest) v' z i^2)^2:=by
  intro t;dsimp only [F];rw [ak,ag,hpC_eq,hpD_eq];ring
 suffices hF0:∀ t:qa,F t=0 by
  intro t;rw [← n6,ae,hF0 t,x5]
 let S1:=univ.image (fun j:Fin (n+1)=>qi*v' j);let S2:=univ.image (fun j:Fin (n+1)=>q*v' j);let S:=insert x0 (S1∪S2);refine q0 F 1 (2*n+2) ?_ S ?_ ?_ ?_ ?_
 ·
  refine zB ?_ ?_
  ·
   have hZ:qy 1 (2*n+2) (fun s=>qs (n+1) (Fin.cases s u_rest) v' z):=by
    have an:∀ s,qs (n+1) (Fin.cases s u_rest) v' z =
      ∑ b:Fin (n+1)→Bool,∑ b':Fin (n+1)→Bool,∑ c:Bool,∑ m:Fin (2*(n+1)+1)→Bool,
       qd 1 (2*(n+1)+1) (fun _=>s) (qj v' z)
        (fun _=>false) (fun _=>false) (fun _=>true) m *
       (qd n (2*(n+1)+1) u_rest (qj v' z)
        (fun _=>false) m (fun _=>true) (qr b b' c) *
        qd 1 (n+1) (fun _=>z) v' (fun _=>false) b (fun _=>c) (fun j=>!(b' j))):=by
     intro s;unfold qs;refine _E rfl fun b _=>_E rfl fun b' _=>_E rfl fun c _=>?_;rw [qv,_N];refine _E rfl fun m _=>?_;have ao:(fun i=>Fin.cases s u_rest i)∘Fin.succ=u_rest:=rfl;simp only [_l,const_comp,ao];ring
    simp_rw [an];refine qG univ _ fun b _=>qG univ _ fun b' _ =>
     qG univ _ fun c _=>qG univ _ fun m _=>?_
    have h1:=q3 (2*(n+1)+1) (qj v' z) false true (fun _=>false) m;simp only [_a,↓reduceIte,show 2*(n+1)+1 - 1=2*n+2 by omega] at h1
    simpa using qx h1 (qL _)
   simpa [x7] using qx (qL z) hZ
  ·
   have ap:qy 0 (n+1) (fun s=>pC.eval (s^2)) :=
    ⟨pC,by omega,fun s=>by simp⟩
   have aq:qy 0 (n+1) (fun s=>pD.eval (s^2)) :=
    ⟨pD,by omega,fun s=>by simp⟩
   have ar:qy 1 0 (fun s=>(3:qa)^(n+1)*(s*ad)) :=
    ⟨Polynomial.C ((3:qa)^(n+1)*ad),by rw [_B],fun s=>by simp;ring⟩
   have as:=qx (qx ar ap) aq;have al:0+(n+1)+(n+1)=2*n+2:=by omega
   rw [al] at as;exact as
 ·
  have au:Function.Injective (fun j:Fin (n+1)=>qi*v' j):=fun a b h =>
   hv_sq_inj (by dsimp only;rw [mul_left_cancel₀ qS h])
  have av:Function.Injective (fun j:Fin (n+1)=>q*v' j):=fun a b h =>
   hv_sq_inj (by dsimp only;rw [mul_left_cancel₀ qT h])
  have aA:Disjoint S1 S2:=by
   rw [y9];intro x hx1 hx2
   rcases _J.mp hx1 with ⟨a,_,rfl⟩
   rcases _J.mp hx2 with ⟨b,_,heq⟩
   have h:=_Z (fun w=>w^2) heq;rw [n9,n9] at h;exact hdisj_qqi b a h
  have am:x0∉S1∪S2:=by
   intro hmem;rcases y4.mp hmem with h1 | h2
   ·
    rcases _J.mp h1 with ⟨j,_,heq⟩
    exact hx0_qi j (by rw [← heq,n9])
   ·
    rcases _J.mp h2 with ⟨j,_,heq⟩
    exact hx0_q j (by rw [← heq,n9])
  rw [card_insert_of_notMem am,y8 aA];simp only [S1,S2,y7 _ au,y7 _ av,
   _Q,_R]
  omega
 ·
  right;intro x hx
  rcases mem_insert.mp hx with rfl | hx12
  · exact hx0_nz
  ·
   rcases y4.mp hx12 with h1 | h2
   · rcases _J.mp h1 with ⟨j,_,rfl⟩;exact n4 qS (hv_nz j)
   · rcases _J.mp h2 with ⟨j,_,rfl⟩;exact n4 qT (hv_nz j)
 ·
  intro x hx y hy hsq;dsimp only at hsq
  rcases mem_insert.mp hx with rfl | hx12 <;> rcases mem_insert.mp hy with rfl | hy12
  · rfl
  ·
   exfalso;rcases y4.mp hy12 with h1 | h2
   · rcases _J.mp h1 with ⟨j,_,rfl⟩;rw [n9] at hsq;exact hx0_qi j hsq
   · rcases _J.mp h2 with ⟨j,_,rfl⟩;rw [n9] at hsq;exact hx0_q j hsq
  ·
   exfalso;rcases y4.mp hx12 with h1 | h2
   · rcases _J.mp h1 with ⟨j,_,rfl⟩;rw [n9] at hsq;exact hx0_qi j hsq.symm
   · rcases _J.mp h2 with ⟨j,_,rfl⟩;rw [n9] at hsq;exact hx0_q j hsq.symm
  ·
   rcases y4.mp hx12 with hx1 | hx2 <;> rcases y4.mp hy12 with hy1 | hy2
   ·
    rcases _J.mp hx1 with ⟨a,_,rfl⟩
    rcases _J.mp hy1 with ⟨b,_,rfl⟩
    rw [n9,n9] at hsq;have hab:=hv_sq_inj (mul_left_cancel₀ (n3 2 qS) hsq);rw [hab]
   ·
    rcases _J.mp hx1 with ⟨a,_,rfl⟩
    rcases _J.mp hy2 with ⟨b,_,rfl⟩
    rw [n9,n9] at hsq;exact absurd hsq.symm (hdisj_qqi b a)
   ·
    rcases _J.mp hx2 with ⟨a,_,rfl⟩
    rcases _J.mp hy1 with ⟨b,_,rfl⟩
    rw [n9,n9] at hsq;exact absurd hsq (hdisj_qqi a b)
   ·
    rcases _J.mp hx2 with ⟨a,_,rfl⟩
    rcases _J.mp hy2 with ⟨b,_,rfl⟩
    rw [n9,n9] at hsq;have hab:=hv_sq_inj (mul_left_cancel₀ (n3 2 qT) hsq);rw [hab]
 ·
  intro x hx
  rcases mem_insert.mp hx with hx0 | hx12
  ·
   rw [hx0];have h0:=ae x0;rw [hx0_eq,sub_self] at h0;exact (n5.mp h0.symm).resolve_right (n3 2 hx0_vand)
  ·
   have ac:∀ (j:Fin (n+1)) (c:qa) (hc:c=qi∨c=q)
     (hvand_ne:qM (fun i=>qc (Fin.cases (c*v' j) u_rest) v' z i^2)≠0),
     F (c*v' j)=0:=by
    intro j c hc hvand_ne;let u1:Fin (n+1)→qa:=Fin.cases (c*v' j) u_rest;let σv:Equiv.Perm (Fin (n+1)):=Equiv.swap 0 j;let v1:Fin (n+1)→qa:=v'∘σv;have ah:qs (n+1) u1 v' z=qs (n+1) u1 v1 z :=
     (vg (n+1) σv u1 v' z).symm
    let τ:Equiv.Perm (Fin (2*(n+1)+1)) :=
     Equiv.swap ⟨n+1,by omega⟩ ⟨n+1+j.1,by omega⟩
    have aa:qc u1 v1 z=qc u1 v' z∘τ:=by
     funext i;simp only [_2,qc,qb,qh,v1,σv,τ];have hi_lt:i.1 < 2*(n+1)+1:=i.2
     by_cases hlt2:i.1 < 2*(n+1)
     ·
      by_cases hi:i.1 < n+1
      ·
       have h1:i≠⟨n+1,by omega⟩:=fun h=>by have:=_Z Fin.val h;dsimp at this;omega
       have h2:i≠⟨n+1+j.1,by omega⟩:=fun h=>by have:=_Z Fin.val h;dsimp at this;omega
       rw [_3 h1 h2,dif_pos hlt2,dif_pos hlt2,dif_pos hi,dif_pos hi]
      ·
       rw [dif_pos hlt2,y1 hi]
       by_cases hj0:i.1 - (n+1)=0
       ·
        have ai:i=⟨n+1,by omega⟩:=_b (by dsimp;omega)
        have hsw:Equiv.swap (⟨n+1,by omega⟩:Fin (2*(n+1)+1)) ⟨n+1+j.1,by omega⟩ i =
          ⟨n+1+j.1,by omega⟩:=by rw [ai];exact _4 _ _
        rw [hsw,dif_pos (by dsimp;omega),y1 (by dsimp;omega)]
        have h0:(⟨i.1 - (n+1),by omega⟩:Fin (n+1))=0:=by ext;dsimp;omega
        rw [h0,_4];congr 1;ext;dsimp;omega
       ·
        by_cases hjj:i.1 - (n+1)=j.1
        ·
         have ai:i=⟨n+1+j.1,by omega⟩:=_b (by dsimp;omega)
         have hsw:Equiv.swap (⟨n+1,by omega⟩:Fin (2*(n+1)+1)) ⟨n+1+j.1,by omega⟩ i =
           ⟨n+1,by omega⟩:=by rw [ai];exact _5 _ _
         rw [hsw,dif_pos (by dsimp;omega),y1 (by dsimp;omega)]
         have aw:(⟨i.1 - (n+1),by omega⟩:Fin (n+1))=j:=by ext;dsimp;omega
         rw [aw,_5];congr 1;ext;dsimp;omega
        ·
         have h1:i≠⟨n+1,by omega⟩:=fun h=>hj0 (by have:=_Z Fin.val h;dsimp at this;omega)
         have h2:i≠⟨n+1+j.1,by omega⟩:=fun h=>hjj (by have:=_Z Fin.val h;dsimp at this;omega)
         rw [_3 h1 h2,dif_pos hlt2,y1 hi];have h1':(⟨i.1 - (n+1),by omega⟩:Fin (n+1))≠0:=fun h=>hj0 (by have:=_Z Fin.val h;dsimp at this;omega)
         have h2':(⟨i.1 - (n+1),by omega⟩:Fin (n+1))≠j:=fun h=>hjj (by have:=_Z Fin.val h;dsimp at this;omega)
         rw [_3 h1' h2']
     ·
      have h1:i≠⟨n+1,by omega⟩:=fun h=>by have:=_Z Fin.val h;dsimp at this;omega
      have h2:i≠⟨n+1+j.1,by omega⟩:=fun h=>by have:=_Z Fin.val h;dsimp at this;omega
      rw [_3 h1 h2,y1 hlt2,y1 hlt2]
    have aj:(Equiv.Perm.sign τ:qa)^2=1:=by
     rcases m8 (Equiv.Perm.sign τ) with h | h <;> simp [h]
    have af:(∏ i:Fin (2*(n+1)+1),qc u1 v1 z i) =
      ∏ i:Fin (2*(n+1)+1),qc u1 v' z i:=by
     rw [aa];exact Equiv.prod_comp τ (qc u1 v' z)
    have ax:qM (fun i=>qc u1 v1 z i^2) =
      (Equiv.Perm.sign τ:qa)*qM (fun i=>qc u1 v' z i^2):=by
     have:=zq τ (fun i=>qc u1 v' z i^2)
     simpa only [aa,Function.comp_def] using this
    have ay:alt (muC (n+1)) (fun i=>qc u1 v1 z i^2) =
      (Equiv.Perm.sign τ:qa)*alt (muC (n+1)) (fun i=>qc u1 v' z i^2):=by
     have:=zb (muC (n+1)) τ (fun i=>qc u1 v' z i^2)
     simpa only [aa,Function.comp_def] using this
    have az:alt (muD (n+1)) (fun i=>qc u1 v1 z i^2) =
      (Equiv.Perm.sign τ:qa)*alt (muD (n+1)) (fun i=>qc u1 v' z i^2):=by
     have:=zb (muD (n+1)) τ (fun i=>qc u1 v' z i^2)
     simpa only [aa,Function.comp_def] using this
    have h0:=kV n u1 v1 z (hih _ _ _) (by
     rcases hc with rfl | rfl
     · left;simp [u1,v1,σv]
     · right;simp [u1,v1,σv])
    rw [← ah,ax,ay,az,af] at h0;have h1:z*qs (n+1) u1 v' z*qM (fun i=>qc u1 v' z i^2)^2 =
      (3:qa)^(n+1)*(∏ i:Fin (2*(n+1)+1),qc u1 v' z i) *
       alt (muC (n+1)) (fun i=>qc u1 v' z i^2) *
       alt (muD (n+1)) (fun i=>qc u1 v' z i^2):=by
     linear_combination h0 - (z*qs (n+1) u1 v' z*qM (fun i=>qc u1 v' z i^2)^2 -
      (3:qa)^(n+1)*(∏ i:Fin (2*(n+1)+1),qc u1 v' z i) *
       alt (muC (n+1)) (fun i=>qc u1 v' z i^2) *
       alt (muD (n+1)) (fun i=>qc u1 v' z i^2))*aj
    have h2:=ae (c*v' j);rw [h1,sub_self] at h2;exact (n5.mp h2.symm).resolve_right (n3 2 hvand_ne)
   have ab:∀ s:qa,(∀ k:Fin (2*n+2),s^2≠y0 k.succ) →
     qM (fun i=>qc (Fin.cases s u_rest) v' z i^2)≠0:=by
    intro s hs;rw [ag];refine zc _ fun a b hab=>?_
    by_cases ha:a=0 <;> by_cases hb:b=0
    · rw [ha,hb]
    ·
     rcases m9 hb with ⟨k,rfl⟩
     rw [ha,_7,_6 (Fin.succ_ne_zero k)] at hab;exact absurd hab (hs k)
    ·
     rcases m9 ha with ⟨k,rfl⟩
     rw [hb,_7,_6 (Fin.succ_ne_zero k)] at hab;exact absurd hab.symm (hs k)
    ·
     rcases m9 ha with ⟨a',rfl⟩
     rcases m9 hb with ⟨b',rfl⟩
     rw [_6 (Fin.succ_ne_zero a'),_6 (Fin.succ_ne_zero b')] at hab;exact _Z Fin.succ (hinj_rest hab)
   rcases y4.mp hx12 with hx1 | hx2
   ·
    rcases _J.mp hx1 with ⟨j,_,rfl⟩
    exact ac j qi (Or.inl rfl) (ab _ fun k=>by rw [n9];exact hqi_ne_rest j k)
   ·
    rcases _J.mp hx2 with ⟨j,_,rfl⟩
    exact ac j q (Or.inr rfl) (ab _ fun k=>by rw [n9];exact hq_ne_rest j k)
def qV (n:ℕ) (u v:Fin n→qa) (z:qa):qa :=
 z*qs n u v z*qM (fun i=>qc u v z i^2)^2 -
 (3:qa)^n*(∏ i:Fin (2*n+1),qc u v z i) *
  alt (muC n) (fun i=>qc u v z i^2) *
  alt (muD n) (fun i=>qc u v z i^2)
lemma zH (n:ℕ) (σ:Equiv.Perm (Fin n)) (u v:Fin n→qa) (z:qa) :
  qV n (u∘σ) v z=qV n u v z:=by
 unfold qV;have hZ:=vf n σ u v z;let τ:Equiv.Perm (Fin (2*n+1)) :=
  {toFun:=fun i=>if h:i.1 < n then ⟨(σ ⟨i.1,h⟩).1,by omega⟩ else i
   invFun:=fun i=>if h:i.1 < n then ⟨(σ.symm ⟨i.1,h⟩).1,by omega⟩ else i
   left_inv:=fun i=>by
    ext;dsimp only;by_cases h:i.1 < n
    · simp [dif_pos h,(σ ⟨i.1,h⟩).2]
    · simp [y1 h]
   right_inv:=fun i=>by
    ext;dsimp only;by_cases h:i.1 < n
    · simp [dif_pos h,(σ.symm ⟨i.1,h⟩).2]
    · simp [y1 h] }
 have aa:qc (u∘σ) v z=qc u v z∘τ:=by
  funext i;simp only [_2,qc,qb,qh,τ,Equiv.coe_fn_mk]
  by_cases h1:i.1 < n
  ·
   have h2:i.1 < 2*n:=by omega
   have h3:(σ ⟨i.1,h1⟩).1 < 2*n:=by omega
   have h4:(σ ⟨i.1,h1⟩).1 < n:=(σ ⟨i.1,h1⟩).2;simp only [h1,h2,h3,h4,↓reduceDIte]
  ·
   by_cases h2:i.1 < 2*n
   · simp only [h1,h2,↓reduceDIte]
   · simp only [h1,h2,↓reduceDIte]
 have ab:(Equiv.Perm.sign τ:qa)^2=1:=by
  rcases m8 (Equiv.Perm.sign τ) with h | h <;> simp [h]
 have ac:(∏ i:Fin (2*n+1),qc (u∘σ) v z i) =
   ∏ i:Fin (2*n+1),qc u v z i:=by
  rw [aa];exact Equiv.prod_comp τ (qc u v z)
 have hv:qM (fun i=>qc (u∘σ) v z i^2) =
   (Equiv.Perm.sign τ:qa)*qM (fun i=>qc u v z i^2):=by
  have h1:(fun i=>qc (u∘σ) v z i^2)=(fun i=>qc u v z i^2)∘τ:=by
   funext i;simp only [aa,_2]
  rw [h1];exact zq τ (fun i=>qc u v z i^2)
 have hC:alt (muC n) (fun i=>qc (u∘σ) v z i^2) =
   (Equiv.Perm.sign τ:qa)*alt (muC n) (fun i=>qc u v z i^2):=by
  have h1:(fun i=>qc (u∘σ) v z i^2)=(fun i=>qc u v z i^2)∘τ:=by
   funext i;simp only [aa,_2]
  rw [h1];exact zb (muC n) τ (fun i=>qc u v z i^2)
 have hD:alt (muD n) (fun i=>qc (u∘σ) v z i^2) =
   (Equiv.Perm.sign τ:qa)*alt (muD n) (fun i=>qc u v z i^2):=by
  have h1:(fun i=>qc (u∘σ) v z i^2)=(fun i=>qc u v z i^2)∘τ:=by
   funext i;simp only [aa,_2]
  rw [h1];exact zb (muD n) τ (fun i=>qc u v z i^2)
 rw [hZ,ac,hv,hC,hD];linear_combination (z*qs n u v z*qM (fun i=>qc u v z i^2)^2 -
  (3:qa)^n*(∏ i,qc u v z i)*alt (muC n) (fun i=>qc u v z i^2) *
   alt (muD n) (fun i=>qc u v z i^2))*ab
lemma zu (n:ℕ)
  (fu:Fin n→qa→qa) (fv:Fin n→qa→qa) (fz:qa→qa)
  (hu:∀ i,∃ p:Polynomial qa,∀ s,fu i s=p.eval s)
  (hv:∀ j,∃ p:Polynomial qa,∀ s,fv j s=p.eval s)
  (hz:∃ p:Polynomial qa,∀ s,fz s=p.eval s) :
  ∃ p:Polynomial qa,∀ s,qV n (fun i=>fu i s) (fun j=>fv j s) (fz s)=p.eval s:=by
 have aa:∀ i:Fin (2*n+1),
   ∃ p:Polynomial qa,∀ s,qc (fun k=>fu k s) (fun k=>fv k s) (fz s) i=p.eval s:=by
  intro i;dsimp only [qc,qb,qh];split_ifs <;> first | exact hu _ | exact hv _ | exact hz
 unfold qV;refine q1 ?_ ?_
 ·
  refine qu (qu hz ?_) (q2 2 (ww _ fun i=>q2 2 (aa i)));unfold qs;refine qK univ _ fun b _=>qK univ _ fun b' _ =>
   qK univ _ fun c _=>qu ?_ ?_
  · refine qC _ _ hu (fun j=>by dsimp only [qj];split_ifs <;> first | exact hv _ | exact hz) _ _ _ _
  · exact qC _ _ (fun _=>hz) hv _ _ _ _
 ·
  refine qu (qu (qu (qe _) (zJ univ _ fun i _=>aa i))
   (kD (muC n) _ fun i=>q2 2 (aa i)))
   (kD (muD n) _ fun i=>q2 2 (aa i))
lemma wl:q^2=ω^2:=by
 apply qa.ext <;> simp [sq] <;> ring
lemma kM:q^4=ω:=by
 apply qa.ext <;> simp [p0] <;> ring
lemma kd:q^4=qi^2:=by
 apply qa.ext <;> simp [p0,sq] <;> ring
lemma zR (f:qa→qa)
  (hpoly:∃ p:Polynomial qa,∀ s,f s=p.eval s)
  (N:ℕ) (hroot:∀ k:ℕ,N ≤ k→f (k:qa)=0) (x:qa):f x=0:=by
 obtain ⟨p,hp⟩:=hpoly
 rw [hp,zI p N (fun k hk=>by rw [← hp];exact hroot k hk),Polynomial.eval_zero]
lemma wm (m C:ℕ) (t:qa) (u:Fin (m+3)→qa)
  (v:Fin C→qa) (B_bd:Fin C→Bool)
  (h0:u 0=t) (h1:u 1=q*t) (h2:u 2=q^2*t) :
  qd (m+3) C u v (fun _=>false) (fun _=>false) (fun _=>true) B_bd=0:=by
 induction m generalizing B_bd with
 | zero =>
  have hu:u=![t,q*t,q^2*t]:=by
   funext i;fin_cases i
   · exact h0
   · exact h1
   · exact h2
  rw [hu];exact wZ C t v B_bd
 | succ m ih =>
  change qd ((m+3)+1) C u v (fun _=>false) (fun _=>false) (fun _=>true) B_bd=0;rw [kL];refine _K fun mid _=>?_;have aa:qd (m+3) C (u∘Fin.castSucc) v (fun _=>false) (fun _=>false) (fun _=>true) mid=0 :=
   ih (u∘Fin.castSucc) mid h0 h1 h2
  simp only [const_comp,aa,x5]
def qz {m:ℕ} (a0 a1 a2:qa) (w:Fin (2*m+4)→qa):Fin (m+3)→qa :=
 fun i =>
  if h0:i.1=0 then a0
  else if h1:i.1=1 then a1
  else if h2:i.1=2 then a2
  else w ⟨i.1 - 3,by omega⟩
def z6 {m:ℕ} (w:Fin (2*m+4)→qa):Fin (m+3)→qa :=
 fun j=>w ⟨m+j.1,by omega⟩
def z7 {m:ℕ} (w:Fin (2*m+4)→qa):qa :=
 w ⟨2*m+3,by omega⟩
def kE (m:ℕ) (a0 a1 a2:qa) (w:Fin (2*m+4)→qa):qa :=
 qV (m+3) (qz a0 a1 a2 w) (z6 w) (z7 w)
lemma w9 (f:Fin 2→ℕ) (hf:Function.Injective f)
  (m':ℕ) (hm:f 0+f 1+2 ≤ m'.succ) (u0:qa) :
  qV 2 ![u0,q*((m'+1:ℕ):qa)] (fun j=>((f j+1:ℕ):qa))
   (q^2*((m'+1:ℕ):qa))=0:=by
 let v':Fin 2→qa:=fun j=>((f j+1:ℕ):qa);let t:qa:=((m'+1:ℕ):qa);have ai:∀ j:Fin 2,v' j≠0:=fun j=>qU _;have ac:Function.Injective (fun j:Fin 2=>v' j^2):=fun a b h=>hf (by
  have hq:(((f a+1)^2:ℕ):qa)=(((f b+1)^2:ℕ):qa):=by
   rw [Nat.cast_pow,Nat.cast_pow];exact h
  have al:(f a+1)^2=(f b+1)^2:=Nat.cast_injective hq
  nlinarith)
 have ae:∀ a b:Fin 2,q^2*v' a^2≠qi^2*v' b^2:=fun a b =>
  qk (f a) (f b)
 have aj:∀ j:Fin 2,m'≠f j:=fun j=>by fin_cases j <;> dsimp <;> omega
 have ab:∀ j:Fin 2,t^2≠v' j^2:=fun j h=>aj j (by
  have hq:(((m'+1)^2:ℕ):qa)=(((f j+1)^2:ℕ):qa):=by
   rw [Nat.cast_pow,Nat.cast_pow];exact h
  have al:(m'+1)^2=(f j+1)^2:=Nat.cast_injective hq
  nlinarith)
 have aa:(q^2*t)^2=qi^2*t^2:=by
  rw [n9,← pow_mul,show 2*2=4 by rfl,kd]
 have ad:∀ (x0 x1:qa) (i:Fin 5),
   qc (Fin.cases x0 ![x1]) v' (q^2*t) i=(![x0,x1,v' 0,v' 1,q^2*t]:Fin 5→qa) i:=by
  intro x0 x1 i;fin_cases i <;> simp [qc,qb,qh] <;> rfl
 have ag:(![u0,q*t]:Fin 2→qa)=Fin.cases u0 ![q*t]:=by
  funext i;fin_cases i <;> rfl
 rw [ag];unfold qV;rw [n6];refine zk 1 kX ![q*t] v' (q^2*t)
  ?_ ai ac ae t (qU m') ?_ ?_ ?_ ?_ ?_ ?_ u0
 ·
  intro a b hab;dsimp only at hab;rw [ad,ad] at hab;fin_cases a <;> fin_cases b <;> simp only [_n,Fin.succ_one_eq_two,
   n0,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ] at hab ⊢
  all_goals first
   | rfl
   | (exfalso;dsimp [v',t] at hab;rw [aa] at hab;exact qn _ _ hab)
   | (exfalso;dsimp [v',t] at hab;rw [aa] at hab;exact qn _ _ hab.symm)
   | (exfalso;dsimp [v',t] at hab;rw [aa,n9] at hab;exact qk _ _ hab)
   | (exfalso;dsimp [v',t] at hab;rw [aa,n9] at hab;exact qk _ _ hab.symm)
   | (exfalso;dsimp [v',t] at hab;rw [n9] at hab;exact qA _ _ hab)
   | (exfalso;dsimp [v',t] at hab;rw [n9] at hab;exact qA _ _ hab.symm)
   | (exfalso;have:=ac hab;simp at this)
 · intro j h;exact qn (f j) m' h.symm
 · intro j h;exact qA (f j) m' h.symm
 ·
  refine zc _ fun a b hab=>?_;rw [ad,ad] at hab;fin_cases a <;> fin_cases b <;> simp only [n0,Matrix.cons_val_one,
   Matrix.cons_val_two,Matrix.cons_val_succ] at hab ⊢
  all_goals first
   | rfl
   | (exfalso;exact ab _ hab)
   | (exfalso;exact ab _ hab.symm)
   | (exfalso;dsimp [v',t] at hab;rw [aa] at hab;exact qn _ _ hab)
   | (exfalso;dsimp [v',t] at hab;rw [aa] at hab;exact qn _ _ hab.symm)
   | (exfalso;dsimp [v',t] at hab;rw [aa,n9] at hab;exact qk _ _ hab)
   | (exfalso;dsimp [v',t] at hab;rw [aa,n9] at hab;exact qk _ _ hab.symm)
   | (exfalso;dsimp [v',t] at hab;rw [n9] at hab;exact qA _ _ hab)
   | (exfalso;dsimp [v',t] at hab;rw [n9] at hab;exact qA _ _ hab.symm)
   | (exfalso;have:=ac hab;simp at this)
 ·
  intro j k h;rw [ad] at h;fin_cases k
  ·
   change qi^2*v' j^2=(q*t)^2 at h;rw [n9] at h;exact qk m' (f j) h.symm
  · change qi^2*v' j^2=v' 0^2 at h;exact qn (f j) (f 0) h
  · change qi^2*v' j^2=v' 1^2 at h;exact qn (f j) (f 1) h
  ·
   change qi^2*v' j^2=(q^2*t)^2 at h;rw [aa] at h;exact ab j (mul_left_cancel₀ (n3 2 qS) h).symm
 ·
  intro j k h;rw [ad] at h;fin_cases k
  ·
   change q^2*v' j^2=(q*t)^2 at h;rw [n9] at h;exact ab j (mul_left_cancel₀ (n3 2 qT) h).symm
  · change q^2*v' j^2=v' 0^2 at h;exact qA (f j) (f 0) h
  · change q^2*v' j^2=v' 1^2 at h;exact qA (f j) (f 1) h
  ·
   change q^2*v' j^2=(q^2*t)^2 at h;rw [aa] at h;exact qk (f j) m' h
 ·
  have af:Fin.cases t ![q*t]=![t,q*t]:=by funext i;fin_cases i <;> rfl
  rw [af,wC t v',x4,x5];let πw:Equiv.Perm (Fin 5):=Equiv.swap 1 4*Equiv.swap 2 4;have hC0:alt (muC 2) (fun i=>qc ![t,q*t] v' (q^2*t) i^2)=0:=by
   have ak:=zb (muC 2) πw (fun i=>qc ![t,q*t] v' (q^2*t) i^2);have ah:(Equiv.Perm.sign πw:qa)≠0:=by
    rcases m8 (Equiv.Perm.sign πw) with h | h <;> simp [h]
   apply mul_left_cancel₀ ah;rw [x4,← ak];refine wy (muC 2) (fun j=>by simp only [muC];omega) _ (t^2) ?_ ?_ ?_
   ·
    simp only [_2,πw,Equiv.Perm.mul_apply];have h0:Equiv.swap (1:Fin 5) 4 (Equiv.swap (2:Fin 5) 4 0)=0:=by decide
    rw [h0];simp [qc,qb,qh]
   ·
    simp only [_2,πw,Equiv.Perm.mul_apply];have h1:Equiv.swap (1:Fin 5) 4 (Equiv.swap (2:Fin 5) 4 1)=4:=by decide
    rw [h1];simp only [qc,qb,show ¬ (4:Fin 5).1 < 4 by decide,↓reduceDIte]
    rw [n9,← pow_mul,show 2*2=4 by rfl,kM]
   ·
    simp only [_2,πw,Equiv.Perm.mul_apply];have h2:Equiv.swap (1:Fin 5) 4 (Equiv.swap (2:Fin 5) 4 2)=1:=by decide
    rw [h2];simp only [qc,qb,qh,show (1:Fin 5).1 < 4 by decide,
     show (1:Fin 5).1 < 2 by decide,↓reduceDIte]
    have am:(![t,q*t]:Fin 2→qa) ⟨(1:Fin 5).1,by decide⟩=q*t:=rfl
    rw [am,n9,wl]
  rw [hC0];ring
lemma vs (u v:Fin 2→qa) (z:qa) :
  z*qs 2 u v z*qM (fun i=>qc u v z i^2)^2 =
  (3:qa)^2*(∏ i:Fin 5,qc u v z i) *
   alt (muC 2) (fun i=>qc u v z i^2) *
   alt (muD 2) (fun i=>qc u v z i^2):=by
 rw [← n6];change qV 2 u v z=0;have as:∀ (v u:Fin 2→qa) (z:qa),qV 2 u v z=0:=by
  intro v u z;apply qN (fun v=>qV 2 u v z)
  ·
   intro v idx;exact zu 2 (fun i _=>u i) (fun j s=>Function.update v idx s j) (fun _=>z)
    (fun i=>qe _) (fun j=>qm v idx j) (qe _)
  ·
   intro f hf;let v':Fin 2→qa:=fun j=>((f j+1:ℕ):qa);have am:∀ j:Fin 2,v' j≠0:=fun j=>qU _;have ac:Function.Injective (fun j:Fin 2=>v' j^2):=fun a b h=>hf (by
    have hq:(((f a+1)^2:ℕ):qa)=(((f b+1)^2:ℕ):qa):=by
     rw [Nat.cast_pow,Nat.cast_pow];exact h
    have an:(f a+1)^2=(f b+1)^2:=Nat.cast_injective hq
    nlinarith)
   have af:∀ a b:Fin 2,q^2*v' a^2≠qi^2*v' b^2:=fun a b =>
    qk (f a) (f b)
   have ao:z=q^2*((q^2)⁻¹*z):=by
    rw [← mul_assoc,mul_inv_cancel₀ (n3 2 qT),x9]
   rw [ao];refine zR (fun s=>qV 2 u v' (q^2*s)) ?_ (f 0+f 1+2) ?_ _
   ·
    exact zu 2 (fun i _=>u i) (fun j _=>v' j) (fun s=>q^2*s)
     (fun i=>qe _) (fun j=>qe _)
     (qu (qe _) qZ)
   ·
    intro m hm
    obtain ⟨m',rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:m≠0)
    let t:qa:=((m'+1:ℕ):qa);have ap:(↑(m'+1):qa)=t:=rfl;rw [ap];have aq:∀ j:Fin 2,m'≠f j:=fun j=>by fin_cases j <;> dsimp <;> omega
    have ae:∀ j:Fin 2,t^2≠v' j^2:=fun j h=>aq j (by
     have hq:(((m'+1)^2:ℕ):qa)=(((f j+1)^2:ℕ):qa):=by
      rw [Nat.cast_pow,Nat.cast_pow];exact h
     have an:(m'+1)^2=(f j+1)^2:=Nat.cast_injective hq
     nlinarith)
    have aa:(q^2*t)^2=qi^2*t^2:=by
     rw [n9,← pow_mul,show 2*2=4 by rfl,kd]
    have ad:∀ (x0 x1:qa) (i:Fin 5),
      qc (Fin.cases x0 ![x1]) v' (q^2*t) i=(![x0,x1,v' 0,v' 1,q^2*t]:Fin 5→qa) i:=by
     intro x0 x1 i;fin_cases i <;> simp [qc,qb,qh] <;> rfl
    have aj:∀ u0:qa,qV 2 ![u0,q*t] v' (q^2*t)=0 :=
     w9 f hf m' hm
    have ak:u=![u 0,u 1]:=by funext i;fin_cases i <;> rfl
    rw [ak];refine zR (fun s=>qV 2 ![s,u 1] v' (q^2*t)) ?_ (m'+f 0+f 1+2) ?_ (u 0)
    ·
     exact zu 2 (fun i s=>(![s,u 1]:Fin 2→qa) i) (fun j _=>v' j) (fun _=>q^2*t)
      (fun i=>by fin_cases i <;> [exact qZ;exact qe _])
      (fun j=>qe _) (qe _)
    ·
     intro k hk
     obtain ⟨k',rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:k≠0)
     let a0:qa:=((k'+1:ℕ):qa);have al:(↑(k'+1):qa)=a0:=rfl;rw [al];have ai:∀ j:Fin 2,k'≠f j:=fun j=>by fin_cases j <;> dsimp <;> omega
     have ab:∀ j:Fin 2,a0^2≠v' j^2:=fun j h=>ai j (by
      have hq:(((k'+1)^2:ℕ):qa)=(((f j+1)^2:ℕ):qa):=by
       rw [Nat.cast_pow,Nat.cast_pow];exact h
      have an:(k'+1)^2=(f j+1)^2:=Nat.cast_injective hq
      nlinarith)
     have ar:qV 2 ![a0,u 1] v' (q^2*t)=qV 2 ![u 1,a0] v' (q^2*t):=by
      have:=zH 2 (Equiv.swap 0 1) ![u 1,a0] v' (q^2*t)
      convert this using 2;funext i;fin_cases i <;> rfl
     rw [ar];have ah:(![u 1,a0]:Fin 2→qa)=Fin.cases (u 1) ![a0]:=by
      funext i;fin_cases i <;> rfl
     rw [ah];unfold qV;rw [n6];refine zk 1 kX ![a0] v' (q^2*t)
      ?_ am ac af (q*t) (n4 qT (qU m'))
      ?_ ?_ ?_ ?_ ?_ ?_ (u 1)
     ·
      intro a b hab;dsimp only at hab;rw [ad,ad] at hab;fin_cases a <;> fin_cases b <;> simp only [_n,Fin.succ_one_eq_two,
       n0,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ] at hab ⊢
      all_goals first
       | rfl
       | (exfalso;exact ab _ hab)
       | (exfalso;exact ab _ hab.symm)
       | (exfalso;dsimp [v',t,a0] at hab;rw [aa] at hab;exact qn _ _ hab)
       | (exfalso;dsimp [v',t,a0] at hab;rw [aa] at hab;exact qn _ _ hab.symm)
       | (exfalso;have:=ac hab;simp at this)
     · intro j h;rw [n9] at h;exact qk m' (f j) h
     ·
      intro j h;rw [n9] at h;exact ae j (mul_left_cancel₀ (n3 2 qT) h)
     ·
      refine zc _ fun a b hab=>?_;rw [ad,ad] at hab;fin_cases a <;> fin_cases b <;> simp only [n0,Matrix.cons_val_one,
       Matrix.cons_val_two,Matrix.cons_val_succ] at hab ⊢
      all_goals first
       | rfl
       | (exfalso;exact ab _ hab)
       | (exfalso;exact ab _ hab.symm)
       | (exfalso;dsimp [v',t,a0] at hab;rw [aa] at hab;exact qn _ _ hab)
       | (exfalso;dsimp [v',t,a0] at hab;rw [aa] at hab;exact qn _ _ hab.symm)
       | (exfalso;dsimp [v',t,a0] at hab;rw [aa,n9] at hab;exact qk _ _ hab)
       | (exfalso;dsimp [v',t,a0] at hab;rw [aa,n9] at hab;exact qk _ _ hab.symm)
       | (exfalso;dsimp [v',t,a0] at hab;rw [n9] at hab;exact qA _ _ hab)
       | (exfalso;dsimp [v',t,a0] at hab;rw [n9] at hab;exact qA _ _ hab.symm)
       | (exfalso;have:=ac hab;simp at this)
     ·
      intro j k h;rw [ad] at h;fin_cases k
      · change qi^2*v' j^2=a0^2 at h;exact qn (f j) k' h
      · change qi^2*v' j^2=v' 0^2 at h;exact qn (f j) (f 0) h
      · change qi^2*v' j^2=v' 1^2 at h;exact qn (f j) (f 1) h
      ·
       change qi^2*v' j^2=(q^2*t)^2 at h;rw [aa] at h;exact ae j (mul_left_cancel₀ (n3 2 qS) h).symm
     ·
      intro j k h;rw [ad] at h;fin_cases k
      · change q^2*v' j^2=a0^2 at h;exact qA (f j) k' h
      · change q^2*v' j^2=v' 0^2 at h;exact qA (f j) (f 0) h
      · change q^2*v' j^2=v' 1^2 at h;exact qA (f j) (f 1) h
      ·
       change q^2*v' j^2=(q^2*t)^2 at h;rw [aa] at h;exact qk (f j) m' h
     ·
      have ag:Fin.cases (q*t) ![a0]=![q*t,a0]:=by funext i;fin_cases i <;> rfl
      rw [ag,← n6];change qV 2 ![q*t,a0] v' (q^2*t)=0;have hsw:=zH 2 (Equiv.swap 0 1) ![a0,q*t] v' (q^2*t);have h1:(![a0,q*t]:Fin 2→qa)∘Equiv.swap 0 1=![q*t,a0]:=by
       funext i;fin_cases i <;> rfl
      rw [← h1,hsw];exact aj a0
 exact as v u z
lemma vh (m:ℕ)
  (ih:∀ (u v:Fin (m+2)→qa) (z:qa),
   z*qs (m+2) u v z*qM (fun i=>qc u v z i^2)^2 =
   (3:qa)^(m+2)*(∏ i:Fin (2*(m+2)+1),qc u v z i) *
    alt (muC (m+2)) (fun i=>qc u v z i^2) *
    alt (muD (m+2)) (fun i=>qc u v z i^2))
  (u v:Fin (m+3)→qa) (z:qa) :
  z*qs (m+3) u v z*qM (fun i=>qc u v z i^2)^2 =
  (3:qa)^(m+3)*(∏ i:Fin (2*(m+3)+1),qc u v z i) *
   alt (muC (m+3)) (fun i=>qc u v z i^2) *
   alt (muD (m+3)) (fun i=>qc u v z i^2):=by
 rw [← n6];change qV (m+3) u v z=0;let am:Fin (2*m+4)→qa:=fun k =>
  if h1:k.1 < m then u ⟨k.1+3,by omega⟩
  else if h2:k.1 < 2*m+3 then v ⟨k.1 - m,by omega⟩
  else z
 have al:qz (u 0) (u 1) (u 2) am=u ∧
   z6 am=v∧z7 am=z:=by
  refine ⟨?_,?_,?_⟩
  ·
   funext i;simp only [qz,am]
   by_cases h0:i.1=0
   · rw [dif_pos h0];congr 1;ext;exact h0.symm
   ·
    by_cases h1:i.1=1
    · rw [y1 h0,dif_pos h1];congr 1;ext;exact h1.symm
    ·
     by_cases h2:i.1=2
     · rw [y1 h0,y1 h1,dif_pos h2];congr 1;ext;exact h2.symm
     ·
      rw [y1 h0,y1 h1,y1 h2,dif_pos (by omega)]
      congr 1;ext;dsimp;omega
  ·
   funext j;simp only [z6,am];rw [y1 (by omega),dif_pos (by omega)];congr 1;ext;dsimp;omega
  ·
   simp only [z7,am];rw [y1 (by omega),y1 (by omega)]
 rw [← al.1,← al.2.1,← al.2.2];change kE m (u 0) (u 1) (u 2) am=0;have az:∀ (a0 a1 a2:qa) (w:Fin (2*m+4)→qa),kE m a0 a1 a2 w=0:=by
  intro a0 a1 a2 w;apply qN (kE m a0 a1 a2)
  ·
   intro w idx;unfold kE;exact zu (m+3)
    (fun i s=>qz a0 a1 a2 (Function.update w idx s) i)
    (fun j s=>z6 (Function.update w idx s) j)
    (fun s=>z7 (Function.update w idx s))
    (fun i=>by
     dsimp only [qz];split_ifs
     · exact qe _
     · exact qe _
     · exact qe _
     · exact qm w idx _)
    (fun j=>qm w idx _)
    (qm w idx _)
  ·
   intro f hf;unfold kE;let w':Fin (2*m+4)→qa:=fun k=>((f k+1:ℕ):qa);let v':Fin (m+3)→qa:=z6 w';let z':qa:=z7 w';have ah:Function.Injective (fun k:Fin (2*m+4)=>w' k^2):=fun a b h=>hf (by
    have hq:(((f a+1)^2:ℕ):qa)=(((f b+1)^2:ℕ):qa):=by
     rw [Nat.cast_pow,Nat.cast_pow];exact h
    have aq:(f a+1)^2=(f b+1)^2:=Nat.cast_injective hq
    nlinarith)
   have an:∀ j:Fin (m+3),v' j≠0:=fun j=>qU _;have aj:Function.Injective (fun j:Fin (m+3)=>v' j^2):=fun a b h=>by
    have:=ah h
    exact _b (by have:=_Z Fin.val this;dsimp at this;omega)
   have ak:∀ a b:Fin (m+3),q^2*v' a^2≠qi^2*v' b^2:=fun a b =>
    qk _ _
   let M:ℕ:=univ.sup f+1;have ao:∀ k:Fin (2*m+4),f k < M:=fun k =>
    Nat.lt_succ_of_le (le_sup (_F k))
   let t:qa:=((M+1:ℕ):qa);have ac:∀ k:Fin (2*m+4),t^2≠w' k^2:=fun k h=>by
    have hq:(((M+1)^2:ℕ):qa)=(((f k+1)^2:ℕ):qa):=by
     rw [Nat.cast_pow,Nat.cast_pow];exact h
    have aq:(M+1)^2=(f k+1)^2:=Nat.cast_injective hq
    have:=ao k;nlinarith
   have ab:(q^2*t)^2=qi^2*t^2:=by
    rw [n9,← pow_mul,show 2*2=4 by rfl,kd]
   have aa:∀ (x0 x1 x2:qa) (i:Fin (2*(m+3)+1)),
     qc (qz x0 x1 x2 w') v' z' i =
     if h0:i.1=0 then x0
     else if h1:i.1=1 then x1
     else if h2:i.1=2 then x2
     else w' ⟨i.1 - 3,by omega⟩:=by
    intro x0 x1 x2 i;simp only [qc,qb,qh,qz,v',z',z6,z7]
    by_cases h0:i.1=0
    · rw [dif_pos (by omega),dif_pos (by omega),dif_pos h0]
    ·
     by_cases h1:i.1=1
     · rw [dif_pos (by omega),dif_pos (by omega),y1 h0,dif_pos h1]
     ·
      by_cases h2:i.1=2
      · rw [dif_pos (by omega),dif_pos (by omega),y1 h0,y1 h1,dif_pos h2]
      ·
       rw [y1 h0,y1 h1,y1 h2]
       by_cases hlt1:i.1 < 2*(m+3)
       ·
        rw [dif_pos hlt1]
        by_cases hlt2:i.1 < m+3
        · rw [dif_pos hlt2,y1 h0,y1 h1,y1 h2]
        · rw [y1 hlt2];congr 1;ext;dsimp;omega
       · rw [y1 hlt1];congr 1;ext;dsimp;omega
   have ar:∀ x0:qa,qV (m+3) (qz x0 (q*t) (q^2*t) w') v' z'=0:=by
    intro x0;let af:Fin (m+2)→qa:=fun i=>qz 0 (q*t) (q^2*t) w' i.succ;have ad:∀ s:qa,qz s (q*t) (q^2*t) w'=Fin.cases s af:=by
     intro s;funext i;refine Fin.cases (by simp [qz]) (fun j=>?_) i
     simp only [_m,af,qz,_d,Nat.succ_ne_zero,↓reduceDIte]
    rw [ad];unfold qV;rw [n6];refine zk (m+2) ih af v' z'
     ?_ an aj ak t (qU M) ?_ ?_ ?_ ?_ ?_ ?_ x0
    ·
     intro a b hab;dsimp only at hab;rw [← ad 0,aa,aa] at hab;have ha0:a.succ.1≠0:=by simp
     have hb0:b.succ.1≠0:=by simp
     simp only [y1 ha0,y1 hb0] at hab
     by_cases ha1:a.succ.1=1 <;> by_cases hb1:b.succ.1=1
     · exact m5 _ (_b (by omega))
     ·
      rw [dif_pos ha1,y1 hb1] at hab
      by_cases hb2:b.succ.1=2
      · rw [dif_pos hb2,ab,n9] at hab;exact absurd hab (qk M M)
      · rw [y1 hb2,n9] at hab;exact absurd hab (qA M _)
     ·
      rw [y1 ha1,dif_pos hb1] at hab
      by_cases ha2:a.succ.1=2
      · rw [dif_pos ha2,ab,n9] at hab;exact absurd hab.symm (qk M M)
      · rw [y1 ha2,n9] at hab;exact absurd hab.symm (qA M _)
     ·
      rw [y1 ha1,y1 hb1] at hab
      by_cases ha2:a.succ.1=2 <;> by_cases hb2:b.succ.1=2
      · exact m5 _ (_b (by omega))
      · rw [dif_pos ha2,y1 hb2,ab] at hab;exact absurd hab (qn M _)
      · rw [y1 ha2,dif_pos hb2,ab] at hab;exact absurd hab.symm (qn M _)
      ·
       rw [y1 ha2,y1 hb2] at hab
       have:=ah hab;exact m5 _ (_b (by have:=_Z Fin.val this;simp only at this;omega))
    · intro j h;exact qn _ M h.symm
    · intro j h;exact qA _ M h.symm
    ·
     rw [← ad t];refine zc _ fun a b hab=>?_;rw [aa,aa] at hab
     by_cases ha0:a.1=0 <;> by_cases hb0:b.1=0
     · exact _b (by omega)
     ·
      rw [dif_pos ha0,y1 hb0] at hab
      by_cases hb1:b.1=1
      · rw [dif_pos hb1,n9] at hab;exact absurd hab.symm (qA M M)
      ·
       by_cases hb2:b.1=2
       · rw [y1 hb1,dif_pos hb2,ab] at hab;exact absurd hab.symm (qn M M)
       · rw [y1 hb1,y1 hb2] at hab;exact absurd hab (ac _)
     ·
      rw [y1 ha0,dif_pos hb0] at hab
      by_cases ha1:a.1=1
      · rw [dif_pos ha1,n9] at hab;exact absurd hab (qA M M)
      ·
       by_cases ha2:a.1=2
       · rw [y1 ha1,dif_pos ha2,ab] at hab;exact absurd hab (qn M M)
       · rw [y1 ha1,y1 ha2] at hab;exact absurd hab.symm (ac _)
     ·
      rw [y1 ha0,y1 hb0] at hab
      by_cases ha1:a.1=1 <;> by_cases hb1:b.1=1
      · exact _b (by omega)
      ·
       rw [dif_pos ha1,y1 hb1] at hab
       by_cases hb2:b.1=2
       · rw [dif_pos hb2,ab,n9] at hab;exact absurd hab (qk M M)
       · rw [y1 hb2,n9] at hab;exact absurd hab (qA M _)
      ·
       rw [y1 ha1,dif_pos hb1] at hab
       by_cases ha2:a.1=2
       · rw [dif_pos ha2,ab,n9] at hab;exact absurd hab.symm (qk M M)
       · rw [y1 ha2,n9] at hab;exact absurd hab.symm (qA M _)
      ·
       rw [y1 ha1,y1 hb1] at hab
       by_cases ha2:a.1=2 <;> by_cases hb2:b.1=2
       · exact _b (by omega)
       · rw [dif_pos ha2,y1 hb2,ab] at hab;exact absurd hab (qn M _)
       · rw [y1 ha2,dif_pos hb2,ab] at hab;exact absurd hab.symm (qn M _)
       ·
        rw [y1 ha2,y1 hb2] at hab
        have:=ah hab;exact _b (by have:=_Z Fin.val this;dsimp at this;omega)
    ·
     intro j k h;rw [← ad 0,aa] at h;have hk0:k.succ.1≠0:=by simp
     rw [y1 hk0] at h
     by_cases hk1:k.succ.1=1
     · rw [dif_pos hk1,n9] at h;exact qk M _ h.symm
     ·
      by_cases hk2:k.succ.1=2
      ·
       rw [y1 hk1,dif_pos hk2,ab] at h;exact ac _ (mul_left_cancel₀ (n3 2 qS) h).symm
      · rw [y1 hk1,y1 hk2] at h;exact qn _ _ h
    ·
     intro j k h;rw [← ad 0,aa] at h;have hk0:k.succ.1≠0:=by simp
     rw [y1 hk0] at h
     by_cases hk1:k.succ.1=1
     ·
      rw [dif_pos hk1,n9] at h;exact ac _ (mul_left_cancel₀ (n3 2 qT) h).symm
     ·
      by_cases hk2:k.succ.1=2
      · rw [y1 hk1,dif_pos hk2,ab] at h;exact qk _ M h
      · rw [y1 hk1,y1 hk2] at h;exact qA _ _ h
    ·
     rw [← ad t];have hZ0:qs (m+3) (qz t (q*t) (q^2*t) w') v' z'=0:=by
      unfold qs;refine _K fun b _=>_K fun b' _=>_K fun c _=>?_;have as:=wm m (2*(m+3)+1) t
       (qz t (q*t) (q^2*t) w') (qj v' z') (qr b b' c)
       (by simp [qz]) (by simp [qz,Nat.mod_eq_of_lt (show 1 < m+3 by omega)])
       (by simp [qz,Nat.mod_eq_of_lt (show 2 < m+3 by omega)])
      rw [as,x5]
     have hC0:alt (muC (m+3)) (fun i=>qc (qz t (q*t) (q^2*t) w') v' z' i^2)=0:=by
      let πw:Equiv.Perm (Fin (2*(m+3)+1)):=Equiv.swap 1 2;have ay:=zb (muC (m+3)) πw
       (fun i=>qc (qz t (q*t) (q^2*t) w') v' z' i^2)
      have ap:(Equiv.Perm.sign πw:qa)≠0:=by
       rcases m8 (Equiv.Perm.sign πw) with h | h <;> simp [h]
      apply mul_left_cancel₀ ap;rw [x4,← ay];refine wy (N:=2*m+4) (muC (m+3))
       (fun j=>by simp only [muC];omega) _ (t^2) ?_ ?_ ?_
      ·
       simp only [_2,πw];have h0:Equiv.swap (1:Fin (2*(m+3)+1)) 2 0=0 :=
        _3 (fun h=>by have:=_Z Fin.val h;simp [Nat.mod_eq_of_lt (show 1 < 2*(m+3)+1 by omega)] at this)
         (fun h=>by have:=_Z Fin.val h;simp [Nat.mod_eq_of_lt (show 2 < 2*(m+3)+1 by omega)] at this)
       rw [h0,aa];simp
      ·
       simp only [_2,πw,_4];rw [aa];have h2v:(2:Fin (2*(m+3)+1)).1=2:=Nat.mod_eq_of_lt (show (2:ℕ) < 2*(m+3)+1 by omega)
       simp only [h2v,show (2:ℕ)≠0 by omega,show (2:ℕ)≠1 by omega,↓reduceDIte]
       rw [n9,← pow_mul,show 2*2=4 by rfl,kM]
      ·
       simp only [_2,πw,_5];rw [aa];have h1v:(1:Fin (2*(m+3)+1)).1=1:=Nat.mod_eq_of_lt (show (1:ℕ) < 2*(m+3)+1 by omega)
       simp only [h1v,show (1:ℕ)≠0 by omega,↓reduceDIte]
       rw [n9,wl]
     rw [hZ0,hC0];ring
   refine zR (fun s=>qV (m+3) (qz s a1 a2 w') v' z') ?_ (M+1) ?_ a0
   ·
    exact zu (m+3) (fun i s=>qz s a1 a2 w' i) (fun j _=>v' j) (fun _=>z')
     (fun i=>by dsimp only [qz];split_ifs <;> first | exact qZ | exact qe _)
     (fun j=>qe _) (qe _)
   ·
    intro ka hka
    obtain ⟨ka',rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:ka≠0)
    let x0:qa:=((ka'+1:ℕ):qa);have au:(↑(ka'+1):qa)=x0:=rfl;rw [au];have ae:∀ k:Fin (2*m+4),x0^2≠w' k^2:=fun k h=>by
     have hq:(((ka'+1)^2:ℕ):qa)=(((f k+1)^2:ℕ):qa):=by
      rw [Nat.cast_pow,Nat.cast_pow];exact h
     have aq:(ka'+1)^2=(f k+1)^2:=Nat.cast_injective hq
     have:=ao k;nlinarith
    have av:∀ x1:qa,qV (m+3) (qz x0 x1 (q^2*t) w') v' z'=0:=by
     intro x1;have hsw:qV (m+3) (qz x0 x1 (q^2*t) w') v' z' =
       qV (m+3) (qz x1 x0 (q^2*t) w') v' z':=by
      have:=zH (m+3) (Equiv.swap 0 1) (qz x1 x0 (q^2*t) w') v' z'
      convert this using 2;funext i;simp only [_2,qz]
      have h1v:(1:Fin (m+3)).1=1:=Nat.mod_eq_of_lt (show (1:ℕ) < m+3 by omega)
      by_cases h0:i=0
      · subst h0;rw [_4];simp only [h1v,Fin.val_zero,show (1:ℕ)≠0 by omega,↓reduceDIte]
      ·
       by_cases h1:i=1
       · subst h1;rw [_5];simp only [h1v,Fin.val_zero,show (1:ℕ)≠0 by omega,↓reduceDIte]
       ·
        rw [_3 h0 h1];have hi0:i.1≠0:=fun h=>h0 (_b h);have hi1:i.1≠1:=fun h=>h1 (_b (by rw [h1v];exact h))
        simp only [y1 hi0,y1 hi1]
     rw [hsw];let af:Fin (m+2)→qa:=fun i=>qz 0 x0 (q^2*t) w' i.succ;have ad:∀ s:qa,qz s x0 (q^2*t) w'=Fin.cases s af:=by
      intro s;funext i;refine Fin.cases (by simp [qz]) (fun j=>?_) i
      simp only [_m,af,qz,_d,Nat.succ_ne_zero,↓reduceDIte]
     rw [ad];unfold qV;rw [n6];refine zk (m+2) ih af v' z'
      ?_ an aj ak (q*t) (n4 qT (qU M)) ?_ ?_ ?_ ?_ ?_ ?_ x1
     ·
      intro a b hab;dsimp only at hab;rw [← ad 0,aa,aa] at hab;have ha0:a.succ.1≠0:=by simp
      have hb0:b.succ.1≠0:=by simp
      simp only [y1 ha0,y1 hb0] at hab
      by_cases ha1:a.succ.1=1 <;> by_cases hb1:b.succ.1=1
      · exact m5 _ (_b (by omega))
      ·
       rw [dif_pos ha1,y1 hb1] at hab
       by_cases hb2:b.succ.1=2
       · rw [dif_pos hb2,ab] at hab;exact absurd hab.symm (qn M ka')
       · rw [y1 hb2] at hab;exact absurd hab (ae _)
      ·
       rw [y1 ha1,dif_pos hb1] at hab
       by_cases ha2:a.succ.1=2
       · rw [dif_pos ha2,ab] at hab;exact absurd hab (qn M ka')
       · rw [y1 ha2] at hab;exact absurd hab.symm (ae _)
      ·
       rw [y1 ha1,y1 hb1] at hab
       by_cases ha2:a.succ.1=2 <;> by_cases hb2:b.succ.1=2
       · exact m5 _ (_b (by omega))
       · rw [dif_pos ha2,y1 hb2,ab] at hab;exact absurd hab (qn M _)
       · rw [y1 ha2,dif_pos hb2,ab] at hab;exact absurd hab.symm (qn M _)
       ·
        rw [y1 ha2,y1 hb2] at hab
        have:=ah hab;exact m5 _ (_b (by have:=_Z Fin.val this;simp only at this;omega))
     · intro j h;rw [n9] at h;exact qk M _ h
     · intro j h;rw [n9] at h;exact ac _ (mul_left_cancel₀ (n3 2 qT) h)
     ·
      rw [← ad (q*t)];refine zc _ fun a b hab=>?_;rw [aa,aa] at hab
      by_cases ha0:a.1=0 <;> by_cases hb0:b.1=0
      · exact _b (by omega)
      ·
       rw [dif_pos ha0,y1 hb0] at hab
       by_cases hb1:b.1=1
       · rw [dif_pos hb1,n9] at hab;exact absurd hab (qA M ka')
       ·
        by_cases hb2:b.1=2
        · rw [y1 hb1,dif_pos hb2,ab,n9] at hab;exact absurd hab (qk M M)
        · rw [y1 hb1,y1 hb2,n9] at hab;exact absurd hab (qA M _)
      ·
       rw [y1 ha0,dif_pos hb0] at hab
       by_cases ha1:a.1=1
       · rw [dif_pos ha1,n9] at hab;exact absurd hab.symm (qA M ka')
       ·
        by_cases ha2:a.1=2
        · rw [y1 ha1,dif_pos ha2,ab,n9] at hab;exact absurd hab.symm (qk M M)
        · rw [y1 ha1,y1 ha2,n9] at hab;exact absurd hab.symm (qA M _)
      ·
       rw [y1 ha0,y1 hb0] at hab
       by_cases ha1:a.1=1 <;> by_cases hb1:b.1=1
       · exact _b (by omega)
       ·
        rw [dif_pos ha1,y1 hb1] at hab
        by_cases hb2:b.1=2
        · rw [dif_pos hb2,ab] at hab;exact absurd hab.symm (qn M ka')
        · rw [y1 hb2] at hab;exact absurd hab (ae _)
       ·
        rw [y1 ha1,dif_pos hb1] at hab
        by_cases ha2:a.1=2
        · rw [dif_pos ha2,ab] at hab;exact absurd hab (qn M ka')
        · rw [y1 ha2] at hab;exact absurd hab.symm (ae _)
       ·
        rw [y1 ha1,y1 hb1] at hab
        by_cases ha2:a.1=2 <;> by_cases hb2:b.1=2
        · exact _b (by omega)
        · rw [dif_pos ha2,y1 hb2,ab] at hab;exact absurd hab (qn M _)
        · rw [y1 ha2,dif_pos hb2,ab] at hab;exact absurd hab.symm (qn M _)
        ·
         rw [y1 ha2,y1 hb2] at hab
         have:=ah hab;exact _b (by have:=_Z Fin.val this;dsimp at this;omega)
     ·
      intro j k h;rw [← ad 0,aa] at h;have hk0:k.succ.1≠0:=by simp
      rw [y1 hk0] at h
      by_cases hk1:k.succ.1=1
      · rw [dif_pos hk1] at h;exact qn _ ka' h
      ·
       by_cases hk2:k.succ.1=2
       ·
        rw [y1 hk1,dif_pos hk2,ab] at h;exact ac _ (mul_left_cancel₀ (n3 2 qS) h).symm
       · rw [y1 hk1,y1 hk2] at h;exact qn _ _ h
     ·
      intro j k h;rw [← ad 0,aa] at h;have hk0:k.succ.1≠0:=by simp
      rw [y1 hk0] at h
      by_cases hk1:k.succ.1=1
      · rw [dif_pos hk1] at h;exact qA _ ka' h
      ·
       by_cases hk2:k.succ.1=2
       · rw [y1 hk1,dif_pos hk2,ab] at h;exact qk _ M h
       · rw [y1 hk1,y1 hk2] at h;exact qA _ _ h
     ·
      rw [← ad (q*t),← n6];change qV (m+3) (qz (q*t) x0 (q^2*t) w') v' z'=0;have aw:=zH (m+3) (Equiv.swap 0 1) (qz x0 (q*t) (q^2*t) w') v' z';have h1:qz x0 (q*t) (q^2*t) w'∘Equiv.swap 0 1=qz (q*t) x0 (q^2*t) w':=by
       funext i;simp only [_2,qz];have h1v:(1:Fin (m+3)).1=1:=Nat.mod_eq_of_lt (show (1:ℕ) < m+3 by omega)
       by_cases h0:i=0
       · subst h0;rw [_4];simp only [h1v,Fin.val_zero,show (1:ℕ)≠0 by omega,↓reduceDIte]
       ·
        by_cases h1:i=1
        · subst h1;rw [_5];simp only [h1v,Fin.val_zero,show (1:ℕ)≠0 by omega,↓reduceDIte]
        ·
         rw [_3 h0 h1];have hi0:i.1≠0:=fun h=>h0 (_b h);have hi1:i.1≠1:=fun h=>h1 (_b (by rw [h1v];exact h))
         simp only [y1 hi0,y1 hi1]
      rw [← h1,aw];exact ar x0
    refine zR (fun s=>qV (m+3) (qz x0 s a2 w') v' z') ?_ (ka'+2) ?_ a1
    ·
     exact zu (m+3) (fun i s=>qz x0 s a2 w' i) (fun j _=>v' j) (fun _=>z')
      (fun i=>by dsimp only [qz];split_ifs <;> first | exact qZ | exact qe _)
      (fun j=>qe _) (qe _)
    ·
     intro kb hkb
     obtain ⟨kb',rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:kb≠0)
     let x1:qa:=((kb'+1:ℕ):qa);have ax:(↑(kb'+1):qa)=x1:=rfl;rw [ax];have ai:∀ k:Fin (2*m+4),x1^2≠w' k^2:=fun k h=>by
      have hq:(((kb'+1)^2:ℕ):qa)=(((f k+1)^2:ℕ):qa):=by
       rw [Nat.cast_pow,Nat.cast_pow];exact h
      have aq:(kb'+1)^2=(f k+1)^2:=Nat.cast_injective hq
      have:=ao k;nlinarith
     have ag:x1^2≠x0^2:=fun h=>by
      have hq:(((kb'+1)^2:ℕ):qa)=(((ka'+1)^2:ℕ):qa):=by
       rw [Nat.cast_pow,Nat.cast_pow];exact h
      have aq:(kb'+1)^2=(ka'+1)^2:=Nat.cast_injective hq
      nlinarith
     have hsw:qV (m+3) (qz x0 x1 a2 w') v' z' =
       qV (m+3) (qz a2 x1 x0 w') v' z':=by
      have:=zH (m+3) (Equiv.swap 0 2) (qz a2 x1 x0 w') v' z'
      convert this using 2;funext i;simp only [_2,qz]
      have h2v:(2:Fin (m+3)).1=2:=Nat.mod_eq_of_lt (show (2:ℕ) < m+3 by omega)
      by_cases h0:i=0
      · subst h0;rw [_4];simp only [h2v,Fin.val_zero,show (2:ℕ)≠0 by omega,show (2:ℕ)≠1 by omega,↓reduceDIte]
      ·
       by_cases h2:i=2
       · subst h2;rw [_5];simp only [h2v,Fin.val_zero,show (2:ℕ)≠0 by omega,show (2:ℕ)≠1 by omega,↓reduceDIte]
       ·
        rw [_3 h0 h2];have hi0:i.1≠0:=fun h=>h0 (_b h);have hi2:i.1≠2:=fun h=>h2 (_b (by rw [h2v];exact h))
        simp only [y1 hi0,y1 hi2]
     rw [hsw];let af:Fin (m+2)→qa:=fun i=>qz 0 x1 x0 w' i.succ;have ad:∀ s:qa,qz s x1 x0 w'=Fin.cases s af:=by
      intro s;funext i;refine Fin.cases (by simp [qz]) (fun j=>?_) i
      simp only [_m,af,qz,_d,Nat.succ_ne_zero,↓reduceDIte]
     rw [ad];unfold qV;rw [n6];refine zk (m+2) ih af v' z'
      ?_ an aj ak (q^2*t) (n4 (n3 2 qT) (qU M))
      ?_ ?_ ?_ ?_ ?_ ?_ a2
     ·
      intro a b hab;dsimp only at hab;rw [← ad 0,aa,aa] at hab;have ha0:a.succ.1≠0:=by simp
      have hb0:b.succ.1≠0:=by simp
      simp only [y1 ha0,y1 hb0] at hab
      by_cases ha1:a.succ.1=1 <;> by_cases hb1:b.succ.1=1
      · exact m5 _ (_b (by omega))
      ·
       rw [dif_pos ha1,y1 hb1] at hab
       by_cases hb2:b.succ.1=2
       · rw [dif_pos hb2] at hab;exact absurd hab ag
       · rw [y1 hb2] at hab;exact absurd hab (ai _)
      ·
       rw [y1 ha1,dif_pos hb1] at hab
       by_cases ha2:a.succ.1=2
       · rw [dif_pos ha2] at hab;exact absurd hab.symm ag
       · rw [y1 ha2] at hab;exact absurd hab.symm (ai _)
      ·
       rw [y1 ha1,y1 hb1] at hab
       by_cases ha2:a.succ.1=2 <;> by_cases hb2:b.succ.1=2
       · exact m5 _ (_b (by omega))
       · rw [dif_pos ha2,y1 hb2] at hab;exact absurd hab (ae _)
       · rw [y1 ha2,dif_pos hb2] at hab;exact absurd hab.symm (ae _)
       ·
        rw [y1 ha2,y1 hb2] at hab
        have:=ah hab;exact m5 _ (_b (by have:=_Z Fin.val this;simp only at this;omega))
     · intro j h;rw [ab] at h;exact ac _ (mul_left_cancel₀ (n3 2 qS) h)
     · intro j h;rw [ab] at h;exact qk _ M h.symm
     ·
      rw [← ad (q^2*t)];refine zc _ fun a b hab=>?_;rw [aa,aa] at hab
      by_cases ha0:a.1=0 <;> by_cases hb0:b.1=0
      · exact _b (by omega)
      ·
       rw [dif_pos ha0,y1 hb0] at hab
       by_cases hb1:b.1=1
       · rw [dif_pos hb1,ab] at hab;exact absurd hab (qn M kb')
       ·
        by_cases hb2:b.1=2
        · rw [y1 hb1,dif_pos hb2,ab] at hab;exact absurd hab (qn M ka')
        · rw [y1 hb1,y1 hb2,ab] at hab;exact absurd hab (qn M _)
      ·
       rw [y1 ha0,dif_pos hb0] at hab
       by_cases ha1:a.1=1
       · rw [dif_pos ha1,ab] at hab;exact absurd hab.symm (qn M kb')
       ·
        by_cases ha2:a.1=2
        · rw [y1 ha1,dif_pos ha2,ab] at hab;exact absurd hab.symm (qn M ka')
        · rw [y1 ha1,y1 ha2,ab] at hab;exact absurd hab.symm (qn M _)
      ·
       rw [y1 ha0,y1 hb0] at hab
       by_cases ha1:a.1=1 <;> by_cases hb1:b.1=1
       · exact _b (by omega)
       ·
        rw [dif_pos ha1,y1 hb1] at hab
        by_cases hb2:b.1=2
        · rw [dif_pos hb2] at hab;exact absurd hab ag
        · rw [y1 hb2] at hab;exact absurd hab (ai _)
       ·
        rw [y1 ha1,dif_pos hb1] at hab
        by_cases ha2:a.1=2
        · rw [dif_pos ha2] at hab;exact absurd hab.symm ag
        · rw [y1 ha2] at hab;exact absurd hab.symm (ai _)
       ·
        rw [y1 ha1,y1 hb1] at hab
        by_cases ha2:a.1=2 <;> by_cases hb2:b.1=2
        · exact _b (by omega)
        · rw [dif_pos ha2,y1 hb2] at hab;exact absurd hab (ae _)
        · rw [y1 ha2,dif_pos hb2] at hab;exact absurd hab.symm (ae _)
        ·
         rw [y1 ha2,y1 hb2] at hab
         have:=ah hab;exact _b (by have:=_Z Fin.val this;dsimp at this;omega)
     ·
      intro j k h;rw [← ad 0,aa] at h;have hk0:k.succ.1≠0:=by simp
      rw [y1 hk0] at h
      by_cases hk1:k.succ.1=1
      · rw [dif_pos hk1] at h;exact qn _ kb' h
      ·
       by_cases hk2:k.succ.1=2
       · rw [y1 hk1,dif_pos hk2] at h;exact qn _ ka' h
       · rw [y1 hk1,y1 hk2] at h;exact qn _ _ h
     ·
      intro j k h;rw [← ad 0,aa] at h;have hk0:k.succ.1≠0:=by simp
      rw [y1 hk0] at h
      by_cases hk1:k.succ.1=1
      · rw [dif_pos hk1] at h;exact qA _ kb' h
      ·
       by_cases hk2:k.succ.1=2
       · rw [y1 hk1,dif_pos hk2] at h;exact qA _ ka' h
       · rw [y1 hk1,y1 hk2] at h;exact qA _ _ h
     ·
      rw [← ad (q^2*t),← n6];change qV (m+3) (qz (q^2*t) x1 x0 w') v' z'=0;have aw:=zH (m+3) (Equiv.swap 0 2) (qz x0 x1 (q^2*t) w') v' z';have h1:qz x0 x1 (q^2*t) w'∘Equiv.swap 0 2=qz (q^2*t) x1 x0 w':=by
       funext i;simp only [_2,qz];have h2v:(2:Fin (m+3)).1=2:=Nat.mod_eq_of_lt (show (2:ℕ) < m+3 by omega)
       by_cases h0:i=0
       · subst h0;rw [_4];simp only [h2v,Fin.val_zero,show (2:ℕ)≠0 by omega,show (2:ℕ)≠1 by omega,↓reduceDIte]
       ·
        by_cases h2:i=2
        · subst h2;rw [_5];simp only [h2v,Fin.val_zero,show (2:ℕ)≠0 by omega,show (2:ℕ)≠1 by omega,↓reduceDIte]
        ·
         rw [_3 h0 h2];have hi0:i.1≠0:=fun h=>h0 (_b h);have hi2:i.1≠2:=fun h=>h2 (_b (by rw [h2v];exact h))
         simp only [y1 hi0,y1 hi2]
      rw [← h1,aw];exact av x1
 exact az (u 0) (u 1) (u 2) am
theorem wt (n:ℕ) (u v:Fin n→qa) (z:qa) :
  z*qs n u v z*qM (fun i=>qc u v z i^2)^2 =
  (3:qa)^n*(∏ i:Fin (2*n+1),qc u v z i) *
   alt (muC n) (fun i=>qc u v z i^2) *
   alt (muD n) (fun i=>qc u v z i^2):=by
 induction n generalizing z with
 | zero =>
  have hZ:qs 0 u v z=1:=by
   unfold qs;rw [Fintype.sum_unique,Fintype.sum_unique,_0];have h0:∀ b b':Fin 0→Bool,qd 0 (2*0+1) u (qj v z) (fun _=>false) (fun _=>false)
     (fun _=>true) (qr b b' false)=1:=fun b b'=>by
    change qd 0 1 _ _ _ _ _ _ = 1;rw [zj];simp [qr]
   have h1:∀ b b':Fin 0→Bool,qd 0 (2*0+1) u (qj v z) (fun _=>false) (fun _=>false)
     (fun _=>true) (qr b b' true)=0:=fun b b'=>by
    change qd 0 1 _ _ _ _ _ _ = 0;rw [zj];simp [qr]
   rw [h0,h1,zs,zs];norm_num
  have hV:qM (fun i:Fin 1=>qc u v z i^2)=1:=by unfold qM;simp
  have hC:alt (muC 0) (fun i:Fin 1=>qc u v z i^2)=1:=by unfold alt;simp [muC]
  have hD:alt (muD 0) (fun i:Fin 1=>qc u v z i^2)=1:=by unfold alt;simp [muD]
  have hP:(∏ i:Fin 1,qc u v z i)=z:=by simp [qc,qb]
  rw [hZ,hV,hC,hD,hP];ring
 | succ n ih =>
  cases n with
  | zero=>exact kX u v z
  | succ n =>
   cases n with
   | zero=>exact vs u v z
   | succ m=>exact vh m ih u v z
lemma kF (R:ℕ) (u:Fin R→qa) (a:qa)
  (R_bd:Fin R→Bool) (b0:Bool) :
  qd R 1 u (fun _=>a) (fun _=>false) (fun _=>true) R_bd (fun _=>b0) =
  if b0=true∧R_bd=fun _=>false then ∏ i:Fin R,wtB (u i) a else 0:=by
 induction R with
 | zero =>
  rw [zj];have hR:R_bd=fun _=>false:=Subsingleton.elim _ _
  cases b0 <;> simp [hR]
 | succ R ih =>
  rw [qv];let e1:(Fin 1→Bool) ≃ Bool :=
   {toFun:=fun f=>f 0,invFun:=fun b _=>b
    left_inv:=fun f=>by funext i;fin_cases i;rfl
    right_inv:=fun _=>rfl }
  rw [← e1.symm.sum_comp,_0];have he1:∀ b:Bool,e1.symm b=fun _=>b:=fun _=>rfl;simp_rw [he1,q8]
  cases hr0:R_bd 0
  ·
   simp only [wtV,x5,x6,const_comp,ih]
   by_cases hcond:b0=true∧(R_bd∘Fin.succ)=fun _=>false
   ·
    have aa:b0=true∧R_bd=fun _=>false :=
     ⟨hcond.1,by funext i;exact Fin.cases hr0 (fun j=>congrFun hcond.2 j) i⟩
    rw [y2 aa,y2 hcond,_h];simp only [_2]
   ·
    have aa:¬ (b0=true∧R_bd=fun _=>false):=fun h =>
     hcond ⟨h.1,by funext j;exact congrFun h.2 j.succ⟩
    rw [y3 aa,y3 hcond,x4]
  ·
   have aa:¬ (b0=true∧R_bd=fun _=>false):=fun h=>by
    have:=congrFun h.2 0;rw [hr0] at this;exact Bool.noConfusion this
   rw [y3 aa];simp [wtV]
lemma wM (m:ℕ) (x:Fin (m+2)→qa) (hx0:x 0=qi*x 1) :
  qR (m+2) x =
  wtA (x 0) (x 0)*wtA (x 1) (x 0)*wtC (x 0) (x 1)*wtB (x 1) (x 1) *
   (∏ i:Fin m,wtA (x i.succ.succ) (x 0)*wtB (x 0) (x i.succ.succ) *
    wtB (x i.succ.succ) (x 1)*wtA (x 1) (x i.succ.succ)) *
   qR m (x∘Fin.succ∘Fin.succ):=by
 unfold qR;let aa:(Fin (m+2)→Bool) ≃ Bool×Bool×(Fin m→Bool) :=
  {toFun:=fun r=>(r 0,r 1,fun i=>r i.succ.succ)
   invFun:=fun p=>Fin.cases p.1 (Fin.cases p.2.1 p.2.2)
   left_inv:=fun r=>by
    funext i;refine Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>rfl) j) i
   right_inv:=fun ⟨r0,r1,r'⟩=>Prod.ext rfl (Prod.ext rfl rfl) }
 rw [← aa.symm.sum_comp,_1,_0];have ad:(∑ p:Bool×(Fin m→Bool),
   qd (m+2) (m+2) x x (fun _=>false) (fun _=>false)
    (aa.symm (false,p)) (fun i=>!(aa.symm (false,p) i)))=0:=by
  refine _K fun ⟨r1,r'⟩ _=>?_;rw [qv];refine _K fun m0 _=>?_;have hr0:aa.symm (false,r1,r') 0=false:=rfl;simp only [hr0,zi];split_ifs with hm0
  ·
   have ae:(∏ j:Fin (m+2),wtA (x 0) (x j))=0:=by
    refine prod_eq_zero (_F (1:Fin (m+2))) ?_;rw [hx0];exact k6 (x 1)
   rw [ae,x5]
  · rw [x5]
 rw [ad,x6,_1,_0];have af:∀ (r1:Bool) (r':Fin m→Bool),
   qd (m+2) (m+2) x x (fun _=>false) (fun _=>false)
    (aa.symm (true,r1,r')) (fun i=>!(aa.symm (true,r1,r') i)) =
   if r1=false then
    (∏ i:Fin (m+2),wtA (x i) (x 0)) *
    (wtC (x 0) (x 1)*∏ j:Fin m,wtB (x 0) (x j.succ.succ)) *
    (∏ i:Fin (m+1),wtB (x i.succ) (x 1)) *
    (∏ j:Fin m,wtA (x 1) (x j.succ.succ)) *
    qd m m (x∘Fin.succ∘Fin.succ) (x∘Fin.succ∘Fin.succ)
     (fun _=>false) (fun _=>false) r' (fun i=>!(r' i))
   else 0:=by
  intro r1 r';rw [qX];have hb0:(fun i:Fin (m+2)=>!(aa.symm (true,r1,r') i)) 0=false:=rfl;simp_rw [hb0,zv];simp only [ite_mul,x5,y5,_F,↓reduceIte];rw [qv];have hr0:aa.symm (true,r1,r') 0=true:=rfl;have hx0':x 0=qi*(x∘Fin.succ) 0:=hx0;simp only [hr0,hx0',const_comp,zP,ite_mul,x5,y5,_F,↓reduceIte];rw [← hx0'];rw [qX];have ag:Function.update (fun _:Fin (m+1)=>false) 0 true 0=true:=by simp
  have ah:Function.update (fun _:Fin (m+1)=>false) 0 true∘Fin.succ=fun _=>false:=by
   funext j;simp [Fin.succ_ne_zero]
  have hb1':((fun i=>!(aa.symm (true,r1,r') i))∘Fin.succ) 0=!r1:=rfl;simp only [ag,ah,hb1',const_comp,kF]
  cases r1
  ·
   simp only [_8,true_and,ite_mul,x5,y5,_F,↓reduceIte];rw [qv];have hr1:(aa.symm (true,false,r')∘Fin.succ) 0=false:=rfl;simp only [hr1,zi,ite_mul,x5,y5,_F,↓reduceIte];have ab:(aa.symm (true,false,r')∘Fin.succ)∘Fin.succ=r':=rfl;have ac:((fun i=>!(aa.symm (true,false,r') i))∘Fin.succ)∘Fin.succ=fun i=>!(r' i):=rfl;have hx1:(x∘Fin.succ) 0=x 1:=rfl;have ai:(x∘Fin.succ)∘Fin.succ=x∘Fin.succ∘Fin.succ:=rfl;simp only [ab,ac,hx1,ai,_2,const_comp];ring
  ·
   simp only [_9,_a,false_and,↓reduceIte,x5,sum_const_zero,x4]
   simp
 simp only [af,Bool.true_eq_false,↓reduceIte,sum_const_zero,x6,← _G];congr 1;have hp1:(∏ i:Fin (m+2),wtA (x i) (x 0)) =
   wtA (x 0) (x 0)*wtA (x 1) (x 0)*∏ i:Fin m,wtA (x i.succ.succ) (x 0):=by
  rw [_h,_h];simp only [_n];ring
 have hp2:(∏ i:Fin (m+1),wtB (x i.succ) (x 1)) =
   wtB (x 1) (x 1)*∏ i:Fin m,wtB (x i.succ.succ) (x 1):=by
  rw [_h];rfl
 rw [hp1,hp2];simp_rw [_M];ring
lemma wN (m:ℕ) (x_rest:Fin (m+1)→qa) :
  qy 3 (2*m+1) (fun t=>qR (m+2) (Fin.cases t x_rest)):=by
 unfold qR;refine qG univ _ fun r _=>?_;have ab:∀ t:qa,
   qd (m+2) (m+2) (Fin.cases t x_rest) (Fin.cases t x_rest)
    (fun _=>false) (fun _=>false) r (fun i=>!(r i)) =
   ∑ c0:Fin (m+2)→Bool,∑ b00:Bool,∑ m0:Fin (m+1)→Bool,
    wtV t t false false (c0 0) b00 *
    qd (m+1) 1 x_rest (fun _=>t) (fun _=>false) (fun _=>b00)
     (c0∘Fin.succ) (fun _=>!(r 0)) *
    qd 1 (m+1) (fun _=>t) x_rest (fun _=>c0 0) (fun _=>false) (fun _=>r 0) m0 *
    qd (m+1) (m+1) x_rest x_rest (c0∘Fin.succ) m0 (r∘Fin.succ) ((fun i=>!(r i))∘Fin.succ):=by
  intro t;rw [qX];refine _E rfl fun c0 _=>?_;rw [qv (R:=m+1) (C:=1),qv (R:=m+1) (C:=m+1)];let e1:(Fin 1→Bool) ≃ Bool :=
   {toFun:=fun f=>f 0,invFun:=fun b _=>b
    left_inv:=fun f=>by funext i;fin_cases i;rfl
    right_inv:=fun _=>rfl }
  rw [← e1.symm.sum_comp,_N];refine _E rfl fun b00 _=>?_;rw [_G];refine _E rfl fun m0 _=>?_;have he1:e1.symm b00=fun _=>b00:=rfl;rw [he1,q8];simp only [_l,const_comp,Function.comp_def,_m];ring
 simp_rw [ab];refine qG univ _ fun c0 _=>qG univ _ fun b00 _ =>
  qG univ _ fun m0 _=>?_
 cases hc0:c0 0 <;> cases b00
 ·
  have h00:qy 2 0 (fun t=>wtV t t false false false false) :=
   ⟨Polynomial.C (q - qi),by rw [_B],fun t=>by simp [wtV,wtA];ring⟩
  have ac:=qW (m+1) x_rest false (!(r 0)) (fun _=>false) (c0∘Fin.succ);have ad:=q3 (m+1) x_rest false (r 0) (fun _=>false) m0;have aa:=qx (qx (qx h00 ac) ad)
   (qL (qd (m+1) (m+1) x_rest x_rest (c0∘Fin.succ) m0 (r∘Fin.succ) ((fun i=>!(r i))∘Fin.succ)))
  cases hr0:r 0 <;> simp only [hr0,_8,_9,_a,↓reduceIte] at aa
  · exact qP (by omega) aa
  · exact qP (by omega) aa
 ·
  simp only [wtV,x5];exact zn 3 (2*m+1)
 ·
  simp only [wtV,x5];exact zn 3 (2*m+1)
 ·
  have h00:qy 2 0 (fun t=>wtV t t false false true true) :=
   ⟨Polynomial.C (q - qi),by rw [_B],fun t=>by simp [wtV,wtC];ring⟩
  have ac:=qW (m+1) x_rest true (!(r 0)) (fun _=>false) (c0∘Fin.succ);have ad:=q3 (m+1) x_rest true (r 0) (fun _=>false) m0;have aa:=qx (qx (qx h00 ac) ad)
   (qL (qd (m+1) (m+1) x_rest x_rest (c0∘Fin.succ) m0 (r∘Fin.succ) ((fun i=>!(r i))∘Fin.succ)))
  cases hr0:r 0 <;> simp only [hr0,_8,_9,Bool.true_eq_false,↓reduceIte] at aa
  · exact qP (by omega) aa
  · exact qP (by omega) aa
def qq {n:ℕ} (w:Fin (2*n)→qa):Fin n→qa :=
 fun i=>w ⟨i.1,by omega⟩
def qp {n:ℕ} (w:Fin (2*n)→qa):Fin n→qa :=
 fun j=>w ⟨n+j.1,by omega⟩
lemma ku {n:ℕ} (w:Fin (2*n)→qa) :
  qh (qq w) (qp w)=w:=by
 funext i;dsimp only [qh,qq,qp];split_ifs with h
 · rfl
 · congr 1;ext;dsimp;omega
lemma vl {n:ℕ} (u v:Fin n→qa) :
  qq (qh u v)=u:=by
 funext i;simp [qq,qh,i.2]
lemma vn {n:ℕ} (u v:Fin n→qa) :
  qp (qh u v)=v:=by
 funext j;simp only [qp,qh,show ¬ n+j.1 < n by omega,↓reduceDIte]
 congr 1;ext;dsimp;omega
lemma zy (n:ℕ) (σ:Equiv.Perm (Fin (2*n))) (w:Fin (2*n)→qa) :
  qH n (qq (w∘σ)) (qp (w∘σ))=qH n (qq w) (qp w):=by
 rw [← n6];apply qN (fun w=>qH n (qq (w∘σ)) (qp (w∘σ)) - qH n (qq w) (qp w))
 ·
  intro w idx;refine q1 ?_ ?_
  ·
   unfold qH;exact qC _ _ (fun i=>qm w idx (σ ⟨i.1,by omega⟩))
    (fun j=>qm w idx (σ ⟨n+j.1,by omega⟩)) _ _ _ _
  ·
   unfold qH;exact qC _ _ (fun i=>qm w idx ⟨i.1,by omega⟩)
    (fun j=>qm w idx ⟨n+j.1,by omega⟩) _ _ _ _
 ·
  intro f hf;let w':Fin (2*n)→qa:=fun k=>((f k+1:ℕ):qa);have aa:qM (fun i=>w' i^2)≠0:=by
   refine zc _ fun a b h=>hf (by
    have hq:(((f a+1)^2:ℕ):qa)=(((f b+1)^2:ℕ):qa):=by
     rw [Nat.cast_pow,Nat.cast_pow];exact h
    have hnat:(f a+1)^2=(f b+1)^2:=Nat.cast_injective hq
    nlinarith)
  have h1:=wT n (qq (w'∘σ)) (qp (w'∘σ));have h2:=wT n (qq w') (qp w');rw [ku] at h1;rw [ku] at h2;have hv:=zq σ (fun i=>w' i^2);have ha:=zb (muA n) σ (fun i=>w' i^2);have hp:=Equiv.prod_comp σ w';have ab:(Equiv.Perm.sign σ:qa)≠0:=by
   rcases m8 (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have ac:qH n (qq (w'∘σ)) (qp (w'∘σ))*((Equiv.Perm.sign σ:qa)*qM (fun i=>w' i^2)) =
    qH n (qq w') (qp w')*((Equiv.Perm.sign σ:qa)*qM (fun i=>w' i^2)):=by
   have h1':(fun i=>(w'∘σ) i^2)=(fun i=>w' i^2)∘σ:=rfl
   calc
    qH n (qq (w'∘σ)) (qp (w'∘σ))*((Equiv.Perm.sign σ:qa)*qM (fun i=>w' i^2))
     = qH n (qq (w'∘σ)) (qp (w'∘σ))*qM (fun i=>(w'∘σ) i^2):=by rw [h1',hv]
    _ = ((-1)^(n*(n - 1) / 2)*(q - qi)^n*∏ i,w' (σ i))*alt (muA n) ((fun i=>w' i^2)∘σ):=h1
    _ = (Equiv.Perm.sign σ:qa)*(((-1)^(n*(n - 1) / 2)*(q - qi)^n*∏ i,w' i)*alt (muA n) (fun i=>w' i^2)):=by
      rw [hp,ha];ring
    _ = qH n (qq w') (qp w')*((Equiv.Perm.sign σ:qa)*qM (fun i=>w' i^2)):=by
      rw [← h2];ring
  exact n6.mpr (mul_right_cancel₀ (n4 ab aa) ac)
lemma ke (n:ℕ) (σ:Equiv.Perm (Fin (2*n))) (w:Fin (2*n)→qa) :
  qE n (qq (w∘σ)) (qp (w∘σ))=qE n (qq w) (qp w):=by
 rw [← n6];apply qN (fun w=>qE n (qq (w∘σ)) (qp (w∘σ)) - qE n (qq w) (qp w))
 ·
  intro w idx;refine q1 ?_ ?_
  ·
   unfold qE;refine qK univ _ fun b _ =>
    qC _ _
     (fun i=>qm w idx (σ ⟨i.1,by omega⟩))
     (fun j=>by
      have:(fun s=>qo (qp (Function.update w idx s∘σ)) j) =
        fun s=>Function.update w idx s (σ (if h:j.1 < n then ⟨n+j.1,by omega⟩ else ⟨n+(2*n - 1 - j.1),by omega⟩)):=by
       funext s;simp only [qo,qp,_2];split_ifs <;> rfl
      simp_rw [congrFun this];exact qm w idx _) _ _ _ _
  ·
   unfold qE;refine qK univ _ fun b _ =>
    qC _ _
     (fun i=>qm w idx ⟨i.1,by omega⟩)
     (fun j=>by
      have:(fun s=>qo (qp (Function.update w idx s)) j) =
        fun s=>Function.update w idx s (if h:j.1 < n then ⟨n+j.1,by omega⟩ else ⟨n+(2*n - 1 - j.1),by omega⟩):=by
       funext s;simp only [qo,qp];split_ifs <;> rfl
      simp_rw [congrFun this];exact qm w idx _) _ _ _ _
 ·
  intro f hf;let w':Fin (2*n)→qa:=fun k=>((f k+1:ℕ):qa);have aa:qM (fun i=>w' i^2)≠0:=by
   refine zc _ fun a b h=>hf (by
    have hq:(((f a+1)^2:ℕ):qa)=(((f b+1)^2:ℕ):qa):=by
     rw [Nat.cast_pow,Nat.cast_pow];exact h
    have hnat:(f a+1)^2=(f b+1)^2:=Nat.cast_injective hq
    nlinarith)
  have h1:=wi n (qq (w'∘σ)) (qp (w'∘σ));have h2:=wi n (qq w') (qp w');rw [ku] at h1;rw [ku] at h2;have hA:=zy n σ w';have hv:=zq σ (fun i=>w' i^2);have hb:=zb (muB n) σ (fun i=>w' i^2);have ab:(Equiv.Perm.sign σ:qa)≠0:=by
   rcases m8 (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have ac:qE n (qq (w'∘σ)) (qp (w'∘σ))*((Equiv.Perm.sign σ:qa)*qM (fun i=>w' i^2)) =
    qE n (qq w') (qp w')*((Equiv.Perm.sign σ:qa)*qM (fun i=>w' i^2)):=by
   have h1':(fun i=>(w'∘σ) i^2)=(fun i=>w' i^2)∘σ:=rfl
   calc
    qE n (qq (w'∘σ)) (qp (w'∘σ))*((Equiv.Perm.sign σ:qa)*qM (fun i=>w' i^2))
     = qE n (qq (w'∘σ)) (qp (w'∘σ))*qM (fun i=>(w'∘σ) i^2):=by rw [h1',hv]
    _ = (-1)^(n*(n - 1) / 2)*(q - qi)^n*qH n (qq (w'∘σ)) (qp (w'∘σ)) *
       alt (muB n) ((fun i=>w' i^2)∘σ):=h1
    _ = (Equiv.Perm.sign σ:qa)*((-1)^(n*(n - 1) / 2)*(q - qi)^n*qH n (qq w') (qp w') *
       alt (muB n) (fun i=>w' i^2)):=by rw [hA,hb];ring
    _ = qE n (qq w') (qp w')*((Equiv.Perm.sign σ:qa)*qM (fun i=>w' i^2)):=by
      rw [← h2];ring
  exact n6.mpr (mul_right_cancel₀ (n4 ab aa) ac)
theorem va (n:ℕ) (u v:Fin n→qa) :
  qR (2*n) (qh u v)=qE n u v*qH n u v^2:=by
 induction n with
 | zero =>
  have hQT:qR 0 (qh u v)=1:=by
   unfold qR;rw [Fintype.sum_unique];unfold qd qQ q6;simp
  have hHT:qE 0 u v=1:=by
   unfold qE;rw [Fintype.sum_unique];unfold qd qQ q6;simp
  have ai:qH 0 u v=1:=by unfold qH qd qQ q6;simp
  rw [hQT,hHT,ai];ring
 | succ n ih =>
  suffices hall:∀ w:Fin (2*(n+1))→qa,
    qR (2*(n+1)) w=qE (n+1) (qq w) (qp w)*qH (n+1) (qq w) (qp w)^2 by
   have h:=hall (qh u v)
   rwa [vl,vn] at h
  intro w;have ax:w=Fin.cases (w 0) (w∘Fin.succ):=by
   funext i;refine Fin.cases rfl (fun j=>rfl) i
  rw [ax,← n6];let G:qa→(Fin (2*n+1)→qa)→qa:=fun t w_rest =>
   qR (2*(n+1)) (Fin.cases t w_rest) -
   qE (n+1) (qq (Fin.cases t w_rest)) (qp (Fin.cases t w_rest)) *
   qH (n+1) (qq (Fin.cases t w_rest)) (qp (Fin.cases t w_rest))^2
  change G (w 0) (w∘Fin.succ)=0;apply qN (G (w 0))
  ·
   intro w_rest idx;have af:∀ i:Fin (2*(n+1)),
     ∃ p:Polynomial qa,∀ s,Fin.cases (w 0) (Function.update w_rest idx s) i=p.eval s:=by
    intro i;refine Fin.cases (qe _) (fun j=>qm w_rest idx j) i
   unfold G;refine q1 ?_ (qu ?_ (q2 2 ?_))
   ·
    unfold qR;refine qK univ _ fun r _ =>
     qC _ _ af af _ _ _ _
   ·
    unfold qE;refine qK univ _ fun b _ =>
     qC _ _ (fun i=>af ⟨i.1,by omega⟩)
      (fun j=>by
       dsimp only [qo,qp];split_ifs <;> exact af _) _ _ _ _
   ·
    unfold qH;exact qC _ _ (fun i=>af ⟨i.1,by omega⟩) (fun j=>af ⟨n+1+j.1,by omega⟩) _ _ _ _
  ·
   intro f hf;let w':Fin (2*n+1)→qa:=fun k=>((f k+1:ℕ):qa);have an:∀ k:Fin (2*n+1),w' k≠0:=fun k=>qU _;have aa:Function.Injective (fun k:Fin (2*n+1)=>w' k^2):=fun a b h=>hf (by
    have hq:(((f a+1)^2:ℕ):qa)=(((f b+1)^2:ℕ):qa):=by
     rw [Nat.cast_pow,Nat.cast_pow];exact h
    have hnat:(f a+1)^2=(f b+1)^2:=Nat.cast_injective hq
    nlinarith)
   have ab:∀ a b:Fin (2*n+1),q^2*w' a^2≠qi^2*w' b^2:=fun a b =>
    qk (f a) (f b)
   let S1:=univ.image (fun k:Fin (2*n+1)=>qi*w' k);let S2:=univ.image (fun k:Fin (2*n+1)=>q*w' k);let S:=S1∪S2;refine q0 (fun t=>G t w') 3 (4*n+1) ?_ S ?_ ?_ ?_ ?_ (w 0)
   ·
    unfold G;refine zB ?_ ?_
    ·
     have ap:qy 3 (4*n+1) (fun t=>qR (2*(n+1)) (Fin.cases t w')):=by
      have h:=wN (2*n) w';exact qP (by omega) h
     exact ap
    ·
     have aq:∀ t:qa,qq (fun i=>Fin.cases t w' i) =
       Fin.cases t (fun i:Fin n=>w' ⟨i.1,by omega⟩):=by
      intro t;funext i;refine Fin.cases rfl (fun j=>?_) i;simp only [qq,_m];have h1:(⟨j.succ.1,by omega⟩:Fin (2*(n+1)))=(⟨j.1,by omega⟩:Fin (2*n+1)).succ:=by
       ext;rfl
      rw [h1,_m]
     have ag:∀ t:qa,qp (fun i=>Fin.cases t w' i) =
       fun j:Fin (n+1)=>w' ⟨n+j.1,by omega⟩:=by
      intro t;funext j;simp only [qp];have hne:(⟨n+1+j.1,by omega⟩:Fin (2*(n+1)))=(⟨n+j.1,by omega⟩:Fin (2*n+1)).succ:=by
       ext;dsimp;omega
      rw [hne,_m]
     have aj:(fun t=>qE (n+1) (qq (fun i=>Fin.cases t w' i)) (qp (fun i=>Fin.cases t w' i)) *
        qH (n+1) (qq (fun i=>Fin.cases t w' i)) (qp (fun i=>Fin.cases t w' i))^2) =
       (fun t=>qE (n+1) (Fin.cases t (fun i:Fin n=>w' ⟨i.1,by omega⟩))
        (fun j:Fin (n+1)=>w' ⟨n+j.1,by omega⟩) *
        qH (n+1) (Fin.cases t (fun i:Fin n=>w' ⟨i.1,by omega⟩))
        (fun j:Fin (n+1)=>w' ⟨n+j.1,by omega⟩)^2) :=
      funext fun t=>by rw [aq t,ag t]
     suffices hRHS:qy 3 (4*n+1)
       (fun t=>qE (n+1) (Fin.cases t (fun i:Fin n=>w' ⟨i.1,by omega⟩))
        (fun j:Fin (n+1)=>w' ⟨n+j.1,by omega⟩) *
        qH (n+1) (Fin.cases t (fun i:Fin n=>w' ⟨i.1,by omega⟩))
        (fun j:Fin (n+1)=>w' ⟨n+j.1,by omega⟩)^2) by
      exact aj.symm ▸ hRHS
     have hHT:qy 1 (2*n+1)
       (fun t=>qE (n+1) (Fin.cases t (fun i:Fin n=>w' ⟨i.1,by omega⟩))
        (fun j:Fin (n+1)=>w' ⟨n+j.1,by omega⟩)):=by
      unfold qE;refine qG univ _ fun b _=>?_;have ac:∀ t,qd (n+1) (2*(n+1))
        (Fin.cases t (fun i:Fin n=>w' ⟨i.1,by omega⟩))
        (qo (fun j:Fin (n+1)=>w' ⟨n+j.1,by omega⟩))
        (fun _=>false) (fun _=>false) (fun _=>true) (qI b) =
        ∑ m0:Fin (2*(n+1))→Bool,
         qd 1 (2*(n+1)) (fun _=>t) (qo (fun j:Fin (n+1)=>w' ⟨n+j.1,by omega⟩))
          (fun _=>false) (fun _=>false) (fun _=>true) m0 *
         qd n (2*(n+1)) (fun i:Fin n=>w' ⟨i.1,by omega⟩)
          (qo (fun j:Fin (n+1)=>w' ⟨n+j.1,by omega⟩))
          (fun _=>false) m0 (fun _=>true) (qI b):=by
       intro t;rw [qv];rfl
      simp_rw [ac];refine qG univ _ fun m0 _=>?_;have h1:=q3 (2*(n+1))
       (qo (fun j:Fin (n+1)=>w' ⟨n+j.1,by omega⟩)) false true (fun _=>false) m0
      simp only [_a,↓reduceIte,show 2*(n+1) - 1=2*n+1 by omega] at h1
      simpa using qx h1 (qL _)
     have ai:qy 1 n
       (fun t=>qH (n+1) (Fin.cases t (fun i:Fin n=>w' ⟨i.1,by omega⟩))
        (fun j:Fin (n+1)=>w' ⟨n+j.1,by omega⟩)):=by
      unfold qH;have ac:∀ t,qd (n+1) (n+1)
        (Fin.cases t (fun i:Fin n=>w' ⟨i.1,by omega⟩))
        (fun j:Fin (n+1)=>w' ⟨n+j.1,by omega⟩)
        (fun _=>false) (fun _=>false) (fun _=>true) (fun _=>true) =
        ∑ m0:Fin (n+1)→Bool,
         qd 1 (n+1) (fun _=>t) (fun j:Fin (n+1)=>w' ⟨n+j.1,by omega⟩)
          (fun _=>false) (fun _=>false) (fun _=>true) m0 *
         qd n (n+1) (fun i:Fin n=>w' ⟨i.1,by omega⟩)
          (fun j:Fin (n+1)=>w' ⟨n+j.1,by omega⟩)
          (fun _=>false) m0 (fun _=>true) (fun _=>true):=by
       intro t;rw [qv];rfl
      simp_rw [ac];refine qG univ _ fun m0 _=>?_;have h1:=q3 (n+1) (fun j:Fin (n+1)=>w' ⟨n+j.1,by omega⟩)
       false true (fun _=>false) m0
      simp only [_a,↓reduceIte,Nat.add_sub_cancel] at h1
      simpa using qx h1 (qL _)
     have ay:qy 2 (2*n)
       (fun t=>qH (n+1) (Fin.cases t (fun i:Fin n=>w' ⟨i.1,by omega⟩))
        (fun j:Fin (n+1)=>w' ⟨n+j.1,by omega⟩)^2):=by
      simpa [sq,show 1+1=2 by rfl,show n+n=2*n by omega] using qx ai ai
     simpa [show 1+2=3 by rfl,show (2*n+1)+2*n=4*n+1 by omega] using qx hHT ay
   ·
    have az:Function.Injective (fun k:Fin (2*n+1)=>qi*w' k):=fun a b h =>
     aa (by dsimp only;rw [mul_left_cancel₀ qS h])
    have aA:Function.Injective (fun k:Fin (2*n+1)=>q*w' k):=fun a b h =>
     aa (by dsimp only;rw [mul_left_cancel₀ qT h])
    have aE:Disjoint S1 S2:=by
     rw [y9];intro x hx1 hx2
     rcases _J.mp hx1 with ⟨a,_,rfl⟩
     rcases _J.mp hx2 with ⟨b,_,heq⟩
     have h:=_Z (fun z=>z^2) heq;rw [n9,n9] at h;exact ab b a h
    rw [y8 aE];simp only [S1,S2,y7 _ az,y7 _ aA,
     _Q,_R];omega
   ·
    right;intro x hx
    rcases y4.mp hx with h1 | h2
    · rcases _J.mp h1 with ⟨k,_,rfl⟩;exact n4 qS (an k)
    · rcases _J.mp h2 with ⟨k,_,rfl⟩;exact n4 qT (an k)
   ·
    intro x hx y hy hsq;dsimp only at hsq
    rcases y4.mp hx with hx1 | hx2 <;> rcases y4.mp hy with hy1 | hy2
    ·
     rcases _J.mp hx1 with ⟨a,_,rfl⟩
     rcases _J.mp hy1 with ⟨b,_,rfl⟩
     rw [n9,n9] at hsq;rw [aa (mul_left_cancel₀ (n3 2 qS) hsq)]
    ·
     rcases _J.mp hx1 with ⟨a,_,rfl⟩
     rcases _J.mp hy2 with ⟨b,_,rfl⟩
     rw [n9,n9] at hsq;exact absurd hsq.symm (ab b a)
    ·
     rcases _J.mp hx2 with ⟨a,_,rfl⟩
     rcases _J.mp hy1 with ⟨b,_,rfl⟩
     rw [n9,n9] at hsq;exact absurd hsq (ab a b)
    ·
     rcases _J.mp hx2 with ⟨a,_,rfl⟩
     rcases _J.mp hy2 with ⟨b,_,rfl⟩
     rw [n9,n9] at hsq;rw [aa (mul_left_cancel₀ (n3 2 qT) hsq)]
   ·
    have ae:∀ x:Fin (2*(n+1))→qa,x 0=qi*x 1 →
      qR (2*(n+1)) x =
      qE (n+1) (qq x) (qp x)*qH (n+1) (qq x) (qp x)^2:=by
     intro x hx01;let σ1:Equiv.Perm (Fin (2*(n+1))):=Equiv.swap 1 ⟨n+1,by omega⟩
     let y:=x∘σ1;rw [← ke (n+1) σ1 x,← zy (n+1) σ1 x];have aB:qq y 0=x 0:=by
      simp only [qq,y,_2,σ1];have h0:(⟨(0:Fin (n+1)).1,by omega⟩:Fin (2*(n+1)))=0:=rfl
      have h01:(0:Fin (2*(n+1)))≠1:=by
       intro h;have:=_Z Fin.val h;simp [Nat.mod_eq_of_lt (show 1 < 2*(n+1) by omega)] at this
      have h0n:(0:Fin (2*(n+1)))≠⟨n+1,by omega⟩:=by
       intro h;have:=_Z Fin.val h;dsimp at this;omega
      rw [h0,_3 h01 h0n]
     have ao:qp y 0=x 1:=by
      simp only [qp,y,_2,σ1];have h:(⟨n+1+(0:Fin (n+1)).1,by omega⟩:Fin (2*(n+1)))=⟨n+1,by omega⟩:=by ext;simp
      rw [h,_5]
     have ah:qq y 0=qi*qp y 0:=by rw [aB,ao];exact hx01
     change qR (2*n+2) x=_;rw [wM (2*n) x hx01,
       kJ n (qq y) (qp y) ah,
       kC n (qq y) (qp y) ah]
     rw [ao,← hx01];have ad:∃ τ:Equiv.Perm (Fin (2*n)),
       qh (qq y∘Fin.succ) (qp y∘Fin.succ)=(x∘Fin.succ∘Fin.succ)∘τ:=by
      by_cases hn0:n=0
      · subst hn0;exact ⟨Equiv.refl _,funext fun k=>k.elim0⟩
      obtain ⟨n',rfl⟩:∃ n',n=n'+1:=⟨n - 1,by omega⟩
      let τ:Equiv.Perm (Fin (2*(n'+1))) :=
       {toFun:=fun k =>
         if h0:k.1=0 then ⟨n',by omega⟩
         else if h1:k.1 < n'+1 then ⟨k.1 - 1,by omega⟩
         else k
        invFun:=fun k =>
         if h1:k.1 < n' then ⟨k.1+1,by omega⟩
         else if h2:k.1=n' then ⟨0,by omega⟩
         else k
        left_inv:=fun k=>by
         have hk2:=k.2;ext;dsimp only
         by_cases h0:k.1=0
         · simp only [dif_pos h0,lt_irrefl,↓reduceDIte];omega
         ·
          by_cases h1:k.1 < n'+1
          · simp only [y1 h0,dif_pos h1,show k.1 - 1 < n' by omega,↓reduceDIte];omega
          · simp only [y1 h0,y1 h1,show ¬ k.1 < n' by omega,show k.1≠n' by omega,↓reduceDIte]
        right_inv:=fun k=>by
         have hk2:=k.2;ext;dsimp only
         by_cases h1:k.1 < n'
         · simp only [dif_pos h1,show k.1+1≠0 by omega,show k.1+1 < n'+1 by omega,↓reduceDIte];omega
         ·
          by_cases h2:k.1=n'
          · simp only [y1 h1,dif_pos h2,↓reduceDIte];omega
          · simp only [y1 h1,y1 h2,show k.1≠0 by omega,show ¬ k.1 < n'+1 by omega,↓reduceDIte] }
      refine ⟨τ,?_⟩;funext k;simp only [qh,qq,qp,y,_2,σ1,τ,Equiv.coe_fn_mk];have h1v:(1:Fin (2*(n'+1+1))).1=1:=Nat.mod_eq_of_lt (show 1 < 2*(n'+1+1) by omega)
      by_cases hk:k.1 < n'+1
      ·
       rw [dif_pos hk]
       by_cases h0:k.1=0
       ·
        rw [dif_pos h0];have aC:(⟨(⟨k.1,hk⟩:Fin (n'+1)).succ.1,by omega⟩:Fin (2*(n'+1+1)))=1:=by
         ext;rw [h1v];simp [h0]
        rw [aC,_4];congr 1
       ·
        rw [y1 h0,dif_pos hk];have ar:(⟨(⟨k.1,hk⟩:Fin (n'+1)).succ.1,by omega⟩:Fin (2*(n'+1+1)))≠1:=fun h=>by
         have:=_Z Fin.val h;rw [h1v] at this;simp only [Fin.val_mk,_d] at this;omega
        have as:(⟨(⟨k.1,hk⟩:Fin (n'+1)).succ.1,by omega⟩:Fin (2*(n'+1+1)))≠⟨n'+1+1,by omega⟩:=fun h=>by
         have:=_Z Fin.val h;simp [_d] at this;omega
        rw [_3 ar as];congr 1;ext;simp [_d];omega
      ·
       have h0:k.1≠0:=by omega
       rw [y1 hk,y1 h0,y1 hk];have ar:(⟨n'+1+1+(⟨k.1 - (n'+1),by omega⟩:Fin (n'+1)).succ.1,by omega⟩:Fin (2*(n'+1+1)))≠1:=fun h=>by
        have:=_Z Fin.val h;rw [h1v] at this;simp at this;omega
       have as:(⟨n'+1+1+(⟨k.1 - (n'+1),by omega⟩:Fin (n'+1)).succ.1,by omega⟩:Fin (2*(n'+1+1)))≠⟨n'+1+1,by omega⟩:=fun h=>by
        have:=_Z Fin.val h;simp at this
       rw [_3 ar as];congr 1;ext;simp [_d];omega
     rcases ad with ⟨τ,hτ⟩
     have au:qR (2*n) (x∘Fin.succ∘Fin.succ) =
       qE n (qq y∘Fin.succ) (qp y∘Fin.succ) *
       qH n (qq y∘Fin.succ) (qp y∘Fin.succ)^2:=by
      rw [← ih,hτ];exact (kN (2*n) τ (x∘Fin.succ∘Fin.succ)).symm
     rw [au];have ak:(∏ i:Fin (2*n),wtA (x i.succ.succ) (x 0)*wtB (x 0) (x i.succ.succ) *
       wtB (x i.succ.succ) (x 1)*wtA (x 1) (x i.succ.succ)) =
       ∏ i:Fin (2*n),(x i.succ.succ^2 - q^2*x 1^2)^4:=by
      refine _L rfl fun i _=>?_;rw [hx01];have h1:wtA (x i.succ.succ) (qi*x 1)=q*(x i.succ.succ^2 - q^2*x 1^2):=by
       unfold wtA;have hq1:qi*qi^2=q*q^2:=by apply qa.ext <;> simp [sq] <;> norm_num
       linear_combination -x 1^2*hq1
      have h2:wtB (qi*x 1) (x i.succ.succ)=q*(x i.succ.succ^2 - q^2*x 1^2) :=
       zC (x 1) (x i.succ.succ)
      have h3:wtB (x i.succ.succ) (x 1)=-qi*(x i.succ.succ^2 - q^2*x 1^2) :=
       zD (x i.succ.succ) (x 1)
      have h4:wtA (x 1) (x i.succ.succ)=-qi*(x i.succ.succ^2 - q^2*x 1^2):=by
       unfold wtA;have hq2:q=-qi*(-q^2):=by apply qa.ext <;> simp [sq] <;> norm_num
       linear_combination x 1^2*hq2
      rw [h1,h2,h3,h4];have hqq:q*q*(-qi)*(-qi)=1:=by apply qa.ext <;> simp [sq] <;> norm_num
      linear_combination (x i.succ.succ^2 - q^2*x 1^2)^4*hqq
     have al:(∏ j:Fin n,wtB (x 0) (qp y j.succ))^4 *
       (∏ i:Fin n,wtB (qq y i.succ) (x 1))^4 =
       ∏ i:Fin (2*n),(x i.succ.succ^2 - q^2*x 1^2)^4:=by
      rw [hx01];simp_rw [zC,zD,_M,prod_const,
       _Q,_R,n9]
      have aD:(q^n)^4*((-qi)^n)^4=1:=by
       rw [← n9,← n9];have h1:q*(-qi)=-1:=by linear_combination -q5
       rw [h1,← pow_mul,mul_comm n 4,pow_mul];norm_num
      have am:(∏ i:Fin n,(qq y i.succ^2 - q^2*x 1^2)) *
        (∏ j:Fin n,(qp y j.succ^2 - q^2*x 1^2)) =
        ∏ k:Fin (2*n),(x k.succ.succ^2 - q^2*x 1^2):=by
       have av:(∏ k:Fin (2*n),(qh (qq y∘Fin.succ) (qp y∘Fin.succ) k^2 - q^2*x 1^2)) =
         (∏ i:Fin n,(qq y i.succ^2 - q^2*x 1^2)) *
         (∏ j:Fin n,(qp y j.succ^2 - q^2*x 1^2)):=by
        rw [← prod_filter_mul_prod_filter_not univ (fun k:Fin (2*n)=>k.1 < n)];congr 1
        ·
         refine (prod_bij (fun (i:Fin n) _=>(⟨i.1,by omega⟩:Fin (2*n)))
          (fun i _=>by simp [i.2]) (fun a _ b _ h=>_b (by simpa using _Z Fin.val h))
          (fun k hk=>⟨⟨k.1,(_I.mp hk).2⟩,_F _,rfl⟩)
          (fun i _=>by simp [qh,i.2])).symm
        ·
         refine (prod_bij (fun (j:Fin n) _=>(⟨n+j.1,by omega⟩:Fin (2*n)))
          (fun j _=>by simp) (fun a _ b _ h=>_b (by have:=_Z Fin.val h;dsimp at this;omega))
          (fun k hk=>by
           have hk2:k.1 < 2*n:=k.2;have hge:=(_I.mp hk).2;exact ⟨⟨k.1 - n,by omega⟩,_F _,by ext;dsimp;omega⟩)
          (fun j _=>by
           have hge:¬ (n+j.1) < n:=by omega
           simp only [qh,hge,↓reduceDIte,_2];congr 3;ext;dsimp;omega)).symm
       rw [← av,hτ];exact Equiv.prod_comp τ (fun k:Fin (2*n)=>x k.succ.succ^2 - q^2*x 1^2)
      have h4:(∏ i:Fin n,(qq y i.succ^2 - q^2*x 1^2))^4 *
        (∏ j:Fin n,(qp y j.succ^2 - q^2*x 1^2))^4 =
        ∏ k:Fin (2*n),(x k.succ.succ^2 - q^2*x 1^2)^4:=by
       rw [← n9,am,prod_pow]
      rw [← h4];linear_combination ((∏ i:Fin n,(qq y i.succ^2 - q^2*x 1^2))^4 *
       (∏ j:Fin n,(qp y j.succ^2 - q^2*x 1^2))^4)*aD
     have aw:wtA (x 0) (x 0)*wtA (x 1) (x 0)*wtC (x 0) (x 1)*wtB (x 1) (x 1) =
       wtC (x 0) (x 1)*wtB (x 0) (x 1)*wtC (x 0) (x 1)^2:=by
      rw [hx01];have hc1:wtA qi qi*wtA 1 qi*wtC qi 1*wtB 1 1=wtC qi 1*wtB qi 1*wtC qi 1^2:=by
       unfold wtA wtB wtC;apply qa.ext <;> simp [sq] <;> norm_num
      unfold wtA wtB wtC at hc1 ⊢;linear_combination x 1^8*hc1
     rw [ak,← al,aw];ring
    intro t ht;unfold G;rw [n6]
    rcases y4.mp ht with h1 | h2
    ·
     rcases _J.mp h1 with ⟨k,_,rfl⟩
     let σk:Equiv.Perm (Fin (2*(n+1))):=Equiv.swap 1 k.succ;rw [← kN (2*(n+1)) σk,← ke (n+1) σk,← zy (n+1) σk];refine ae _ ?_;simp only [_2,σk];have h01:(0:Fin (2*(n+1)))≠1:=fun h=>by
      have:=_Z Fin.val h;simp [Nat.mod_eq_of_lt (show 1 < 2*(n+1) by omega)] at this
     rw [_3 h01 (Fin.succ_ne_zero k).symm,_4]
     simp
    ·
     rcases _J.mp h2 with ⟨k,_,rfl⟩
     let σk:Equiv.Perm (Fin (2*(n+1))):=Equiv.swap 1 k.succ*Equiv.swap 0 1;rw [← kN (2*(n+1)) σk,← ke (n+1) σk,← zy (n+1) σk];refine ae _ ?_;simp only [_2,σk,Equiv.Perm.mul_apply,_4,_5];have h01:(0:Fin (2*(n+1)))≠1:=fun h=>by
      have:=_Z Fin.val h;simp [Nat.mod_eq_of_lt (show 1 < 2*(n+1) by omega)] at this
     rw [_3 h01 (Fin.succ_ne_zero k).symm];simp only [_l,_m];linear_combination -w' k*q5
lemma km (m:ℕ) (x:Fin (m+2)→qa) (z:qa) (hx0:x 0=qi*x 1) :
  qt (m+2) x z =
  wtA (x 0) (x 0)*wtA (x 1) (x 0)*wtC (x 0) (x 1)*wtB (x 1) (x 1) *
   wtB (x 0) z*wtA (x 1) z *
   (∏ i:Fin m,wtA (x i.succ.succ) (x 0)*wtB (x 0) (x i.succ.succ) *
    wtB (x i.succ.succ) (x 1)*wtA (x 1) (x i.succ.succ)) *
   qt m (x∘Fin.succ∘Fin.succ) z:=by
 unfold qt;let aa:(Fin (m+2)→Bool) ≃ Bool×Bool×(Fin m→Bool) :=
  {toFun:=fun r=>(r 0,r 1,fun i=>r i.succ.succ)
   invFun:=fun p=>Fin.cases p.1 (Fin.cases p.2.1 p.2.2)
   left_inv:=fun r=>by
    funext i;refine Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>rfl) j) i
   right_inv:=fun ⟨r0,r1,r'⟩=>Prod.ext rfl (Prod.ext rfl rfl) }
 have ak:decide (Odd (m+2))=decide (Odd m):=by
  congr 1;apply propext;simp only [Odd];constructor <;> rintro ⟨k,hk⟩
  · exact ⟨k - 1,by omega⟩
  · exact ⟨k+1,by omega⟩
 rw [← aa.symm.sum_comp,_1,_0];have af:(∑ p:Bool×(Fin m→Bool),
   qd (m+2) (m+3) x (qb x z) (fun _=>false) (fun _=>false)
    (aa.symm (false,p)) (qb (fun i=>!(aa.symm (false,p) i)) (decide (Odd (m+2)))))=0:=by
  refine _K fun ⟨r1,r'⟩ _=>?_;rw [qv];refine _K fun m0 _=>?_;have hr0:aa.symm (false,r1,r') 0=false:=rfl;simp only [hr0,zi];split_ifs with hm0
  ·
   have ag:(∏ j:Fin (m+3),wtA (x 0) (qb x z j))=0:=by
    refine prod_eq_zero (_F (1:Fin (m+3))) ?_;have h1:qb x z (1:Fin (m+3))=x 1:=by
     simp [qb,Nat.mod_eq_of_lt (show 1 < m+3 by omega)]
    rw [h1,hx0];exact k6 (x 1)
   rw [ag,x5]
  · rw [x5]
 rw [af,x6,_1,_0];have ac:qb x z∘Fin.succ=qb (x∘Fin.succ) z:=by
  funext j;simp only [_2,qb]
  by_cases h:j.1 < m+1
  · rw [dif_pos (by simp [_d];omega),dif_pos h];rfl
  · rw [y1 (by simp [_d];omega),y1 h]
 have ab:qb (x∘Fin.succ) z∘Fin.succ=qb (x∘Fin.succ∘Fin.succ) z:=by
  funext j;simp only [_2,qb]
  by_cases h:j.1 < m
  · rw [dif_pos (by simp [_d];omega),dif_pos h];rfl
  · rw [y1 (by simp [_d];omega),y1 h]
 have ah:∀ (r1:Bool) (r':Fin m→Bool),
   qd (m+2) (m+3) x (qb x z) (fun _=>false) (fun _=>false)
    (aa.symm (true,r1,r')) (qb (fun i=>!(aa.symm (true,r1,r') i)) (decide (Odd (m+2)))) =
   if r1=false then
    (∏ i:Fin (m+2),wtA (x i) (x 0)) *
    (wtC (x 0) (x 1)*∏ j:Fin (m+1),wtB (x 0) (qb (x∘Fin.succ∘Fin.succ) z j)) *
    (∏ i:Fin (m+1),wtB (x i.succ) (x 1)) *
    (∏ j:Fin (m+1),wtA (x 1) (qb (x∘Fin.succ∘Fin.succ) z j)) *
    qd m (m+1) (x∘Fin.succ∘Fin.succ) (qb (x∘Fin.succ∘Fin.succ) z)
     (fun _=>false) (fun _=>false) r' (qb (fun i=>!(r' i)) (decide (Odd m)))
   else 0:=by
  intro r1 r';rw [qX];have hb0:qb (fun i=>!(aa.symm (true,r1,r') i)) (decide (Odd (m+2))) 0=false:=by
   simp [qb,aa]
  have hv0:qb x z 0=x 0:=by simp [qb]
  simp only [hb0,hv0,ac,const_comp,zv,ite_mul,x5,y5,_F,↓reduceIte];rw [qv];have hr0:aa.symm (true,r1,r') 0=true:=rfl;have hx0':x 0=qi*qb (x∘Fin.succ) z 0:=by simp [qb,hx0]
  simp only [hr0,hx0',const_comp,zP,ite_mul,x5,y5,_F,↓reduceIte];rw [← hx0'];rw [qX];have ai:Function.update (fun _:Fin (m+2)=>false) 0 true 0=true:=by simp
  have aj:Function.update (fun _:Fin (m+2)=>false) 0 true∘Fin.succ=fun _=>false:=by
   funext j;simp [Fin.succ_ne_zero]
  have hv1:qb (x∘Fin.succ) z 0=x 1:=by simp [qb]
  have hb1:(qb (fun i=>!(aa.symm (true,r1,r') i)) (decide (Odd (m+2)))∘Fin.succ) 0=!r1:=by
   simp only [_2,qb,aa,Equiv.coe_fn_symm_mk,_d,Fin.val_zero,x7,
    show 1 < m+2 by omega,↓reduceDIte];rfl
  simp only [ai,aj,hv1,ab,hb1,kF]
  cases r1
  ·
   simp only [_8,true_and,ite_mul,x5,y5,_F,↓reduceIte];rw [qv];have hr1:(aa.symm (true,false,r')∘Fin.succ) 0=false:=rfl;simp only [hr1,zi,ite_mul,x5,y5,_F,↓reduceIte];have ad:(qb (fun i=>!(aa.symm (true,false,r') i)) (decide (Odd (m+2)))∘Fin.succ)∘Fin.succ =
     qb (fun i=>!(r' i)) (decide (Odd m)):=by
    funext j;simp only [_2,qb]
    by_cases hj:j.1 < m
    ·
     have h1:j.succ.succ.1 < m+2:=by simp only [_d];omega
     rw [dif_pos h1,dif_pos hj]
     have:(⟨j.succ.succ.1,h1⟩:Fin (m+2))=(⟨j.1,hj⟩:Fin m).succ.succ:=by ext;simp
     rw [this];rfl
    ·
     have h1:¬ j.succ.succ.1 < m+2:=by simp only [_d];omega
     rw [y1 h1,y1 hj,ak]
   have ae:(aa.symm (true,false,r')∘Fin.succ)∘Fin.succ=r':=rfl;have hss:∀ j:Fin (m+1),qb (x∘Fin.succ) z j.succ=qb (x∘Fin.succ∘Fin.succ) z j:=fun j =>
    congrFun ab j
   have hx1:(x∘Fin.succ) 0=x 1:=rfl;have al:(x∘Fin.succ)∘Fin.succ=x∘Fin.succ∘Fin.succ:=rfl;simp only [hss,ad,ae,hx1,al,_2,const_comp];ring
  ·
   simp only [_9,_a,false_and,↓reduceIte,x5,sum_const_zero,x4]
   simp
 simp only [ah,Bool.true_eq_false,↓reduceIte,sum_const_zero,x6,← _G];congr 1;have hp1:(∏ i:Fin (m+2),wtA (x i) (x 0)) =
   wtA (x 0) (x 0)*wtA (x 1) (x 0)*∏ i:Fin m,wtA (x i.succ.succ) (x 0):=by
  rw [_h,_h];simp only [_n];ring
 have hp2:(∏ i:Fin (m+1),wtB (x i.succ) (x 1)) =
   wtB (x 1) (x 1)*∏ i:Fin m,wtB (x i.succ.succ) (x 1):=by
  rw [_h];rfl
 have hp3:(∏ j:Fin (m+1),wtB (x 0) (qb (x∘Fin.succ∘Fin.succ) z j)) =
   (∏ j:Fin m,wtB (x 0) (x j.succ.succ))*wtB (x 0) z:=by
  rw [_j];simp [qb]
 have hp4:(∏ j:Fin (m+1),wtA (x 1) (qb (x∘Fin.succ∘Fin.succ) z j)) =
   (∏ j:Fin m,wtA (x 1) (x j.succ.succ))*wtA (x 1) z:=by
  rw [_j];simp [qb]
 rw [hp1,hp2,hp3,hp4];simp_rw [_M];ring
lemma vi (R:ℕ) (u:Fin R→qa) (a:qa)
  (t0 b0:Bool) (L R_bd:Fin R→Bool) :
  qd R 1 u (fun _=>-a) L (fun _=>t0) R_bd (fun _=>b0) =
  (if t0=b0 then 1 else -1)*qd R 1 u (fun _=>a) L (fun _=>t0) R_bd (fun _=>b0):=by
 induction R generalizing t0 with
 | zero =>
  rw [zj,zj];by_cases h:t0=b0 <;> simp [h]
 | succ R ih =>
  rw [qv,qv];let e1:(Fin 1→Bool) ≃ Bool :=
   {toFun:=fun f=>f 0,invFun:=fun b _=>b
    left_inv:=fun f=>by funext i;fin_cases i;rfl
    right_inv:=fun _=>rfl }
  rw [← e1.symm.sum_comp,← e1.symm.sum_comp,_G];refine _E rfl fun m0 _=>?_;have he1:e1.symm m0=fun _=>m0:=rfl;rw [he1,q8,q8,ih (u∘Fin.succ) m0 (L∘Fin.succ) (R_bd∘Fin.succ)];have hwt:wtV (u 0) (-a) (L 0) t0 (R_bd 0) m0 =
    (if t0=m0 then 1 else -1)*wtV (u 0) a (L 0) t0 (R_bd 0) m0:=by
   cases L 0 <;> cases t0 <;> cases R_bd 0 <;> cases m0 <;> simp [wtV,wtA,wtB,wtC]
  rw [hwt]
  cases t0 <;> cases m0 <;> cases b0 <;> simp <;> ring
lemma vo (m:ℕ) (x:Fin m→qa) (z:qa) :
  qt m x (-z)=(if Odd m then -1 else 1)*qt m x z:=by
 unfold qt;rw [_G];refine _E rfl fun r _=>?_;rw [qB,qB,_G];refine _E rfl fun m0 _=>?_;have ac:∀ a:qa,qb x a∘Fin.castSucc=x:=fun a=>by funext i;simp [qb]
 have ad:∀ a:qa,qb x a (Fin.last m)=a:=fun a=>by simp [qb]
 have aa:qb (fun i=>!(r i)) (decide (Odd m))∘Fin.castSucc=fun i=>!(r i):=by
  funext i;simp [qb]
 have ab:qb (fun i=>!(r i)) (decide (Odd m)) (Fin.last m)=decide (Odd m):=by simp [qb]
 simp only [ac,ad,aa,ab,vi]
 by_cases ho:Odd m <;> simp [ho] <;> ring
def qO {n:ℕ} (f:Fin n→Bool):ℕ :=
 (univ.filter (fun i=>f i=true)).card
lemma kf (R C:ℕ) (u:Fin R→qa) (v:Fin C→qa)
  (L R_bd:Fin R→Bool) (T B_bd:Fin C→Bool)
  (hne:qd R C u v L T R_bd B_bd≠0) :
  qO L+qO B_bd=qO R_bd+qO T:=by
 induction R generalizing T with
 | zero =>
  unfold qd at hne;have aa:∀ (j:Fin C),T j=B_bd j:=by
   by_contra hc;push_neg at hc
   apply hne;refine _K fun H _=>_K fun V _=>?_;rw [y3];intro hm
   rcases hc with ⟨j,hj⟩
   have h1:=hm.2.2.1 j;have h2:=hm.2.2.2 j;have h0:(Fin.last 0:Fin 1)=0:=rfl;rw [h0] at h2;exact hj (h1.symm.trans h2)
  have hL:qO L=0:=by unfold qO;simp
  have hR:qO R_bd=0:=by unfold qO;simp
  have hTB:T=B_bd:=funext aa;rw [hL,hR,hTB]
 | succ R ih =>
  rw [qv] at hne
  obtain ⟨m0,_,hm0⟩:=exists_ne_zero_of_sum_ne_zero hne
  have ad:qd 1 C (fun _=>u 0) v (fun _=>L 0) T (fun _=>R_bd 0) m0≠0 :=
   left_ne_zero_of_mul hm0
  have hbot:=ih (u∘Fin.succ) (L∘Fin.succ) (R_bd∘Fin.succ) m0 (right_ne_zero_of_mul hm0);have h1:∀ (C:ℕ) (a:qa) (v:Fin C→qa) (l r:Bool) (T B:Fin C→Bool),
    qd 1 C (fun _=>a) v (fun _=>l) T (fun _=>r) B≠0 →
    (if l then 1 else 0)+qO B=(if r then 1 else 0)+qO T:=by
   intro C;induction C with
   | zero =>
    intro a v l r T B h;rw [zs] at h;have hlr:l=r:=by by_contra hne;exact h (y3 hne)
    have hT:qO T=0:=by unfold qO;simp
    have hB:qO B=0:=by unfold qO;simp
    rw [hlr,hT,hB]
   | succ C ihC =>
    intro a v l r T B h;rw [zm] at h
    obtain ⟨m,_,hm⟩:=exists_ne_zero_of_sum_ne_zero h
    have hwt:=left_ne_zero_of_mul hm;have hrest:=ihC a (v∘Fin.succ) m r (T∘Fin.succ) (B∘Fin.succ) (right_ne_zero_of_mul hm);have hv1:(if l then 1 else 0)+(if B 0 then 1 else 0)=(if m then 1 else 0)+(if T 0 then 1 else 0):=by
     cases hl:l <;> cases hT:T 0 <;> cases hm:m <;> cases hB:B 0 <;>
      simp only [hl,hT,hm,hB,wtV] at hwt ⊢ <;>
      first | rfl | exact absurd rfl hwt
    have hcs:∀ (f:Fin (C+1)→Bool),qO f=(if f 0 then 1 else 0)+qO (f∘Fin.succ):=fun f=>by
     unfold qO
     have:(univ.filter (fun i:Fin (C+1)=>f i=true)).card =
       (if f 0=true then 1 else 0)+(univ.filter (fun j:Fin C=>f j.succ=true)).card:=by
      rw [card_filter,card_filter,Fin.sum_univ_succ]
     simpa using this
    rw [hcs B,hcs T];omega
  have ab:=h1 C (u 0) v (L 0) (R_bd 0) T m0 ad;have ac:∀ (f:Fin (R+1)→Bool),qO f=(if f 0 then 1 else 0)+qO (f∘Fin.succ):=fun f=>by
   unfold qO
   have:(univ.filter (fun i:Fin (R+1)=>f i=true)).card =
     (if f 0=true then 1 else 0)+(univ.filter (fun j:Fin R=>f j.succ=true)).card:=by
    rw [card_filter,card_filter,Fin.sum_univ_succ]
   simpa using this
  rw [ac L,ac R_bd];omega
lemma z8 (R:ℕ) (u:Fin R→qa) (t0 b0:Bool) (L R_bd:Fin R→Bool) :
  qd R 1 u (fun _=>0) L (fun _=>t0) R_bd (fun _=>b0) =
  if t0=b0∧L=R_bd then ∏ i:Fin R,(if L i=t0 then q*u i^2 else -qi*u i^2) else 0:=by
 induction R generalizing t0 with
 | zero =>
  rw [zj];have hLR:L=R_bd:=Subsingleton.elim _ _
  by_cases h:t0=b0 <;> simp [h,hLR]
 | succ R ih =>
  rw [qv];let e1:(Fin 1→Bool) ≃ Bool :=
   {toFun:=fun f=>f 0,invFun:=fun b _=>b
    left_inv:=fun f=>by funext i;fin_cases i;rfl
    right_inv:=fun _=>rfl }
  rw [← e1.symm.sum_comp,_0];have he1:∀ b:Bool,e1.symm b=fun _=>b:=fun _=>rfl;simp_rw [he1,q8,ih];have ab:∀ (m0:Bool),wtV (u 0) 0 (L 0) t0 (R_bd 0) m0 =
    if m0=t0∧L 0=R_bd 0 then (if L 0=t0 then q*u 0^2 else -qi*u 0^2) else 0:=fun m0=>by
   cases L 0 <;> cases t0 <;> cases R_bd 0 <;> cases m0 <;> simp [wtV,wtA,wtB,wtC]
  simp_rw [ab]
  by_cases h0:L 0=R_bd 0
  ·
   cases t0 <;> simp only [h0,and_true,true_and,↓reduceIte,_a,Bool.true_eq_false,
    x5,x6,x7]
   ·
    by_cases hrest:false=b0∧L∘Fin.succ=R_bd∘Fin.succ
    ·
     have aa:false=b0∧L=R_bd:=⟨hrest.1,by funext i;exact Fin.cases h0 (fun j=>congrFun hrest.2 j) i⟩
     rw [y2 aa,y2 hrest,_h,h0];simp only [_2]
    ·
     have aa:¬ (false=b0∧L=R_bd):=fun h=>hrest ⟨h.1,by funext j;exact congrFun h.2 j.succ⟩
     rw [y3 aa,y3 hrest,x4]
   ·
    by_cases hrest:true=b0∧L∘Fin.succ=R_bd∘Fin.succ
    ·
     have aa:true=b0∧L=R_bd:=⟨hrest.1,by funext i;exact Fin.cases h0 (fun j=>congrFun hrest.2 j) i⟩
     rw [y2 aa,y2 hrest,_h,h0];simp only [_2]
    ·
     have aa:¬ (true=b0∧L=R_bd):=fun h=>hrest ⟨h.1,by funext j;exact congrFun h.2 j.succ⟩
     rw [y3 aa,y3 hrest,x4]
  ·
   have aa:¬ (t0=b0∧L=R_bd):=fun h=>h0 (congrFun h.2 0);rw [y3 aa];simp [h0]
lemma zG {n:ℕ} (p:Fin n→Prop) [DecidablePred p] :
  (univ.filter p).card+(univ.filter (fun i=>¬ p i)).card=n:=by
 rw [card_filter,card_filter,← _O];have h1:∀ i:Fin n,(if p i then 1 else 0)+(if ¬ p i then 1 else 0)=1:=fun i=>by
  by_cases h:p i <;> simp [h]
 simp only [h1,sum_const,_Q,_R,smul_eq_mul,x8]
lemma z9 (n:ℕ) (x:Fin (2*n)→qa) (r:Fin (2*n)→Bool)
  (t0:Bool) (hcnt:qO r=n) :
  (∏ i:Fin (2*n),(if r i=t0 then q*x i^2 else -qi*x i^2)) =
  (-1)^n*∏ i:Fin (2*n),x i^2:=by
 have h1:(∏ i:Fin (2*n),(if r i=t0 then q*x i^2 else -qi*x i^2)) =
   (∏ i:Fin (2*n),(if r i=t0 then q else -qi))*(∏ i:Fin (2*n),x i^2):=by
  rw [← _M];refine _L rfl fun i _=>by split_ifs <;> rfl
 rw [h1];congr 1;rw [← prod_filter_mul_prod_filter_not univ (fun i:Fin (2*n)=>r i=t0)];have hp1:(∏ i∈univ.filter (fun i:Fin (2*n)=>r i=t0),(if r i=t0 then q else -qi)) =
   q^(univ.filter (fun i:Fin (2*n)=>r i=t0)).card:=by
  rw [← prod_const];exact _L rfl fun i hi=>y2 (_I.mp hi).2
 have hp2:(∏ i∈univ.filter (fun i:Fin (2*n)=>¬ r i=t0),(if r i=t0 then q else -qi)) =
   (-qi)^(univ.filter (fun i:Fin (2*n)=>¬ r i=t0)).card:=by
  rw [← prod_const];exact _L rfl fun i hi=>y3 (_I.mp hi).2
 rw [hp1,hp2];have ac:(univ.filter (fun i:Fin (2*n)=>r i=t0)).card +
   (univ.filter (fun i:Fin (2*n)=>¬ r i=t0)).card=2*n :=
  zG (fun i:Fin (2*n)=>r i=t0)
 have ab:(univ.filter (fun i:Fin (2*n)=>r i=t0)).card=n:=by
  cases t0
  ·
   have ad:univ.filter (fun i:Fin (2*n)=>r i=false) =
     univ.filter (fun i:Fin (2*n)=>¬ r i=true):=by
    ext i;simp
   have hsum2:=zG (fun i:Fin (2*n)=>r i=true);rw [ad];unfold qO at hcnt;omega
  · exact hcnt
 have aa:(univ.filter (fun i:Fin (2*n)=>¬ r i=t0)).card=n:=by omega
 rw [ab,aa,← n9];congr 1;linear_combination -q5
lemma ky (n:ℕ) (x:Fin (2*n)→qa) :
  qt (2*n) x 0=(-1)^n*(∏ i:Fin (2*n),x i^2)*qR (2*n) x:=by
 unfold qt qR;rw [_G];refine _E rfl fun r _=>?_;rw [qB];have ac:qb x 0∘Fin.castSucc=x:=by funext i;simp [qb]
 have ad:qb x 0 (Fin.last (2*n))=0:=by simp [qb]
 have aa:qb (fun i=>!(r i)) (decide (Odd (2*n)))∘Fin.castSucc=fun i=>!(r i):=by
  funext i;simp [qb]
 have ab:qb (fun i=>!(r i)) (decide (Odd (2*n))) (Fin.last (2*n))=false:=by
  simp [qb,Nat.not_odd_iff_even.mpr (even_two_mul n)]
 simp only [ac,ad,aa,ab,const_comp,z8,true_and,mul_ite,x4,
  y5,_F,↓reduceIte]
 by_cases hz:qd (2*n) (2*n) x x (fun _=>false) (fun _=>false) r (fun i=>!(r i))=0
 · rw [hz,x5,x4]
 ·
  have hbal:=kf (2*n) (2*n) x x (fun _=>false) r (fun _=>false) (fun i=>!(r i)) hz;have hL:qO (fun _:Fin (2*n)=>false)=0:=by unfold qO;simp
  have hB:qO (fun i:Fin (2*n)=>!(r i))+qO r=2*n:=by
   unfold qO
   have:univ.filter (fun i:Fin (2*n)=>(fun i=>!(r i)) i=true) =
     univ.filter (fun i:Fin (2*n)=>¬ r i=true):=by ext i;simp
   rw [this,add_comm];exact zG (fun i:Fin (2*n)=>r i=true)
  have ae:qO r=n:=by omega
  rw [z9 n x r false ae];ring
lemma vb {ι:Type*} (s:Finset ι) (f g:ι→Polynomial qa)
  (t0 c:qa) (Q1 Q2 G:Polynomial qa)
  (h1:∀ t,(∑ i∈s,(f i).eval t*(g i).eval (c*t0))=(t - t0)^2*Q1.eval t)
  (h2:∀ z,(∑ i∈s,(f i).eval t0*(g i).eval z)=(z - c*t0)^2*Q2.eval z)
  (h3:∀ t,(∑ i∈s,(f i).eval t*(g i).eval (c*t))=(t - t0)*G.eval t) :
  G.eval t0=0:=by
 have ac:∀ (p:Polynomial qa) (x0:qa),
   ∃ (a b:qa) (q:Polynomial qa),
    ∀ x,p.eval x=a+b*(x - x0)+(x - x0)^2*q.eval x:=by
  intro p x0;let p':=p.comp (Polynomial.X+Polynomial.C x0);let a:=p'.coeff 0;let b:=p'.coeff 1;let q':=(p' - Polynomial.C a - Polynomial.C b*Polynomial.X) /ₘ (Polynomial.X^2);have ai:Polynomial.X^2∣(p' - Polynomial.C a - Polynomial.C b*Polynomial.X):=by
   have h0:(p' - Polynomial.C a - Polynomial.C b*Polynomial.X).coeff 0=0:=by simp [a,b]
   have h1:(p' - Polynomial.C a - Polynomial.C b*Polynomial.X).coeff 1=0:=by simp [a,b]
   rw [Polynomial.X_pow_dvd_iff];intro d hd;interval_cases d <;> [exact h0;exact h1]
  rcases ai with ⟨r,hr⟩
  refine ⟨a,b,r.comp (Polynomial.X - Polynomial.C x0),fun x=>?_⟩;have hpx:p.eval x=p'.eval (x - x0):=by simp [p',_v]
  have aj:p'.eval (x - x0) - a - b*(x - x0)=(x - x0)^2*r.eval (x - x0):=by
   have:=_Z (Polynomial.eval (x - x0)) hr
   simpa only [_r,_p,_u,_s,_t] using this
  rw [hpx];simp only [_v,_r,_t,_s];linear_combination aj
 choose af bf qf hpf using fun i=>ac (f i) t0
 choose ag bg qg hpg using fun i=>ac (g i) (c*t0)
 have aa:∀ P Q:Polynomial qa,(∀ t,P.eval t=Q.eval t)→P=Q:=fun P Q h =>
  n6.mp (zI (P - Q) 0 fun k _=>by simp [h])
 have hA0:(∑ i∈s,af i*ag i)=0:=by
  have:=h1 t0
  simp only [hpf,hpg,sub_self,x4,x6,zero_pow (by decide:2≠0),x5] at this
  exact this
 have hB0:(∑ i∈s,bf i*ag i)=0:=by
  let P1:Polynomial qa:=Polynomial.C (∑ i∈s,bf i*ag i)*(Polynomial.X - Polynomial.C t0) +
   (Polynomial.X - Polynomial.C t0)^2*(∑ i∈s,Polynomial.C (ag i)*qf i)
  have hP1:∀ t,P1.eval t=(t - t0)^2*Q1.eval t:=fun t=>by
   rw [← h1 t];simp only [P1,Polynomial.eval_add,_p,_s,
    _r,_t,_u,Polynomial.eval_finsetSum]
   have:(∑ i∈s,(f i).eval t*(g i).eval (c*t0)) =
     (∑ i∈s,af i*ag i)+(∑ i∈s,bf i*ag i)*(t - t0) +
     (t - t0)^2*(∑ i∈s,ag i*(qf i).eval t):=by
    simp_rw [hpf,hpg,sub_self,x4,x6,zero_pow (by decide:2≠0),x5,x6,
     _N,_G,← _O]
    refine _E rfl fun i _=>by ring
   rw [this,hA0,x7]
  have ad:P1=(Polynomial.X - Polynomial.C t0)^2*Q1 :=
   aa _ _ fun t=>by simpa using hP1 t
  have ae:(Polynomial.X - Polynomial.C t0)*Polynomial.C (∑ i∈s,bf i*ag i) =
    (Polynomial.X - Polynomial.C t0)*((Polynomial.X - Polynomial.C t0)*(Q1 - ∑ i∈s,Polynomial.C (ag i)*qf i)):=by
   linear_combination ad
  have hne:(Polynomial.X - Polynomial.C t0:Polynomial qa)≠0:=Polynomial.X_sub_C_ne_zero t0;have ab:=mul_left_cancel₀ hne ae;have hev:=_Z (Polynomial.eval t0) ab
  simpa [Polynomial.eval_finsetSum,_p,_s] using hev
 have hC0:(∑ i∈s,af i*bg i)=0:=by
  let P2:Polynomial qa:=Polynomial.C (∑ i∈s,af i*bg i)*(Polynomial.X - Polynomial.C (c*t0)) +
   (Polynomial.X - Polynomial.C (c*t0))^2*(∑ i∈s,Polynomial.C (af i)*qg i)
  have hP2:∀ z,P2.eval z=(z - c*t0)^2*Q2.eval z:=fun z=>by
   rw [← h2 z];simp only [P2,Polynomial.eval_add,_p,_s,
    _r,_t,_u,Polynomial.eval_finsetSum]
   have:(∑ i∈s,(f i).eval t0*(g i).eval z) =
     (∑ i∈s,af i*ag i)+(∑ i∈s,af i*bg i)*(z - c*t0) +
     (z - c*t0)^2*(∑ i∈s,af i*(qg i).eval z):=by
    simp_rw [hpf,hpg,sub_self,x4,x6,zero_pow (by decide:2≠0),x5,x6,
     _N,_G,← _O]
    refine _E rfl fun i _=>by ring
   rw [this,hA0,x7]
  have ad:P2=(Polynomial.X - Polynomial.C (c*t0))^2*Q2 :=
   aa _ _ fun z=>by simpa using hP2 z
  have ae:(Polynomial.X - Polynomial.C (c*t0))*Polynomial.C (∑ i∈s,af i*bg i) =
    (Polynomial.X - Polynomial.C (c*t0))*((Polynomial.X - Polynomial.C (c*t0))*(Q2 - ∑ i∈s,Polynomial.C (af i)*qg i)):=by
   linear_combination ad
  have hne:(Polynomial.X - Polynomial.C (c*t0):Polynomial qa)≠0:=Polynomial.X_sub_C_ne_zero (c*t0);have ab:=mul_left_cancel₀ hne ae;have hev:=_Z (Polynomial.eval (c*t0)) ab
  simpa [Polynomial.eval_finsetSum,_p,_s] using hev
 let Q3:Polynomial qa:=∑ i∈s,
  (Polynomial.C (bf i*bg i*c) +
   Polynomial.C (ag i)*qf i +
   Polynomial.C (af i*c^2)*(qg i).comp (Polynomial.C c*Polynomial.X) +
   Polynomial.C (bg i*c)*(Polynomial.X - Polynomial.C t0)*qf i +
   Polynomial.C (bf i*c^2)*(Polynomial.X - Polynomial.C t0)*(qg i).comp (Polynomial.C c*Polynomial.X) +
   Polynomial.C (c^2)*(Polynomial.X - Polynomial.C t0)^2*qf i*(qg i).comp (Polynomial.C c*Polynomial.X))
 have ah:∀ t,((Polynomial.X - Polynomial.C t0)*G).eval t =
   ((Polynomial.X - Polynomial.C t0)*((Polynomial.X - Polynomial.C t0)*Q3)).eval t:=fun t=>by
  simp only [_p,_r,_t,_s,
   Q3,Polynomial.eval_finsetSum,Polynomial.eval_add,_u,_v]
  rw [← h3 t];have ak:(∑ i∈s,(f i).eval t*(g i).eval (c*t)) =
    (∑ i∈s,af i*ag i) +
    (∑ i∈s,bf i*ag i)*(t - t0) +
    c*(∑ i∈s,af i*bg i)*(t - t0) +
    (t - t0)*((t - t0)*∑ i∈s,
     (bf i*bg i*c +
      ag i*(qf i).eval t +
      af i*c^2*(qg i).eval (c*t) +
      bg i*c*(t - t0)*(qf i).eval t +
      bf i*c^2*(t - t0)*(qg i).eval (c*t) +
      c^2*(t - t0)^2*(qf i).eval t*(qg i).eval (c*t))):=by
   simp only [hpf,hpg,_G,_N,← _O];refine _E rfl fun i _=>by ring
  rw [ak,hA0,hB0,hC0];ring
 have ad:=aa _ _ ah;have hG:=mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero t0) ad;have hev:=_Z (Polynomial.eval t0) hG
 simpa using hev
def zd (m:ℕ) (t:qa) (x':Fin m→qa):qa :=
 ∑ r':Fin m→Bool,∑ m0:Fin m→Bool,∑ b0m:Bool,∑ mid:Bool,
  qd 1 m (fun _=>t) x' (fun _=>false) (fun _=>false) (fun _=>mid) m0 *
  (if mid=false∧b0m=true then (q - qi)*q
   else if mid=true∧b0m=false then q*q^2 - qi else 0) *
  qd m (m+1) x' (qb x' (q*t)) (fun _=>false) (qb m0 b0m)
   r' (qb (fun i=>!(r' i)) (decide (Odd (m+1))))
lemma zz (m:ℕ) (t:qa) (x':Fin m→qa) :
  qt (m+1) (Fin.cases t x') (q*t) =
  (wtA t t*∏ i:Fin m,wtA (x' i) t)*t^2*zd m t x':=by
 unfold qt zd;let aa:(Fin (m+1)→Bool) ≃ Bool×(Fin m→Bool) :=
  {toFun:=fun r=>(r 0,fun i=>r i.succ)
   invFun:=fun p=>Fin.cases p.1 p.2
   left_inv:=fun r=>by funext i;refine Fin.cases rfl (fun j=>rfl) i
   right_inv:=fun ⟨r0,r'⟩=>Prod.ext rfl rfl }
 rw [← aa.symm.sum_comp,_1,_0];have ac:(∑ r':Fin m→Bool,
   qd (m+1) (m+2) (Fin.cases t x') (qb (Fin.cases t x') (q*t))
    (fun _=>false) (fun _=>false) (aa.symm (false,r'))
    (qb (fun i=>!(aa.symm (false,r') i)) (decide (Odd (m+1)))))=0:=by
  refine _K fun r' _=>?_;rw [qv];refine _K fun m0 _=>?_;have hr0:aa.symm (false,r') 0=false:=rfl;simp only [_l,hr0,zi];split_ifs with hm0
  ·
   have ad:(∏ j:Fin (m+2),wtA t (qb (Fin.cases t x') (q*t) j))=0:=by
    refine prod_eq_zero (_F (Fin.last (m+1))) ?_;simp only [snocFun_last];exact wq t
   rw [ad,x5]
  · rw [x5]
 rw [ac,x6,_G];refine _E rfl fun r' _=>?_;rw [qX];have hv0:qb (Fin.cases t x') (q*t) 0=t:=by simp [qb]
 have hvs:qb (Fin.cases t x') (q*t)∘Fin.succ=qb x' (q*t):=by
  funext j;simp only [_2,qb]
  by_cases h:j.1 < m
  · rw [dif_pos (by simp [_d];omega),dif_pos h];rfl
  · rw [y1 (by simp [_d];omega),y1 h]
 have hb0:qb (fun i=>!(aa.symm (true,r') i)) (decide (Odd (m+1))) 0=false:=by
  simp [qb,aa]
 have hbs:qb (fun i=>!(aa.symm (true,r') i)) (decide (Odd (m+1)))∘Fin.succ =
   qb (fun i=>!(r' i)) (decide (Odd (m+1))):=by
  funext j;simp only [_2,qb,aa]
  by_cases h:j.1 < m
  · rw [dif_pos (by simp [_d];omega),dif_pos h];rfl
  · rw [y1 (by simp [_d];omega),y1 h]
 simp only [hv0,hvs,hb0,hbs,const_comp,zv,ite_mul,x5,y5,
  _F,↓reduceIte]
 have ab:(∏ i:Fin (m+1),wtA (Fin.cases t x' i) t)=wtA t t*∏ i:Fin m,wtA (x' i) t:=by
  rw [_h];simp
 rw [ab,qv];let eM:(Fin (m+1)→Bool) ≃ (Fin m→Bool)×Bool :=
  {toFun:=fun f=>(f∘Fin.castSucc,f (Fin.last m))
   invFun:=fun p=>qb p.1 p.2
   left_inv:=fun f=>by
    funext j;simp only [qb];split_ifs with h
    · rfl
    ·
     have:j=Fin.last m:=_b (by have:=j.2;simp only [_g];omega)
     rw [this]
   right_inv:=fun ⟨f,b⟩=>Prod.ext (by funext i;simp [qb,i.2]) (by simp [qb]) }
 rw [← eM.symm.sum_comp,_1];simp only [_G];refine _E rfl fun m0 _=>?_;refine _E rfl fun b0m _=>?_;rw [qB,_N,_G];let e1:(Fin 1→Bool) ≃ Bool :=
  {toFun:=fun f=>f 0,invFun:=fun b _=>b
   left_inv:=fun f=>by funext i;fin_cases i;rfl
   right_inv:=fun _=>rfl }
 rw [← e1.symm.sum_comp];refine _E rfl fun mid _=>?_;have he1:e1.symm mid=fun _=>mid:=rfl;have hxc:qb x' (q*t)∘Fin.castSucc=x':=by funext i;simp [qb]
 have hxl:qb x' (q*t) (Fin.last m)=q*t:=by simp [qb]
 have hmc:qb m0 b0m∘Fin.castSucc=m0:=by funext i;simp [qb,i.2]
 have hml:eM.symm (m0,b0m) (Fin.last m)=b0m:=by simp [eM,qb]
 have ae:eM.symm (m0,b0m)=qb m0 b0m:=rfl;have hr0:aa.symm (true,r') 0=true:=rfl;have hrs:aa.symm (true,r')∘Fin.succ=r':=rfl;have hcs:(Fin.cases (motive:=fun _=>qa) t x')∘Fin.succ=x':=rfl;simp only [he1,q8,hxc,hxl,hml,ae,hmc,hr0,hrs,hcs,_l,const_comp];have hwt:wtV t (q*t) mid false true b0m =
   t^2*(if mid=false∧b0m=true then (q - qi)*q
    else if mid=true∧b0m=false then q*q^2 - qi else 0):=by
  cases mid <;> cases b0m <;> simp [wtV,wtB,wtC] <;> ring
 rw [hwt];ring
lemma z1 (m:ℕ) (x':Fin m→qa) :
  qy (if Even m then 0 else 1) (if Even m then 2*m else 2*m - 1)
   (fun t=>zd m t x'):=by
 unfold zd;refine qG univ _ fun r' _=>qG univ _ fun m0 _ =>
  qG univ _ fun b0m _=>qG univ _ fun mid _=>?_
 have ae:∀ t:qa,
   qd m (m+1) x' (qb x' (q*t)) (fun _=>false) (qb m0 b0m)
    r' (qb (fun i=>!(r' i)) (decide (Odd (m+1)))) =
   ∑ c:Fin m→Bool,
    qd m m x' x' (fun _=>false) m0 c (fun i=>!(r' i)) *
    qd m 1 x' (fun _=>q*t) c (fun _=>b0m) r' (fun _=>decide (Odd (m+1))):=fun t=>by
  rw [qB];refine _E rfl fun c _=>?_;have h1:qb x' (q*t)∘Fin.castSucc=x':=by funext i;simp [qb]
  have h2:qb x' (q*t) (Fin.last m)=q*t:=by simp [qb]
  have h3:qb m0 b0m∘Fin.castSucc=m0:=by funext i;simp [qb]
  have h4:qb m0 b0m (Fin.last m)=b0m:=by simp [qb]
  have h5:qb (fun i=>!(r' i)) (decide (Odd (m+1)))∘Fin.castSucc=fun i=>!(r' i):=by
   funext i;simp [qb]
  have h6:qb (fun i=>!(r' i)) (decide (Odd (m+1))) (Fin.last m)=decide (Odd (m+1)):=by
   simp [qb]
  simp only [h1,h2,h3,h4,h5,h6]
 simp_rw [ae,_G];refine qG univ _ fun c _=>?_;have af:qy (if b0m=decide (Odd (m+1)) then 0 else 1)
   (if b0m=decide (Odd (m+1)) then m else m - 1)
   (fun t=>qd m 1 x' (fun _=>q*t) c (fun _=>b0m) r' (fun _=>decide (Odd (m+1)))):=by
  obtain ⟨P,hPdeg,hPeq⟩:=qW m x' b0m (decide (Odd (m+1))) c r'
  refine ⟨P.comp (Polynomial.C (q^2)*Polynomial.X) *
    Polynomial.C (q^(if b0m=decide (Odd (m+1)) then 0 else 1)),?_,fun t=>?_⟩
  ·
   calc (P.comp (Polynomial.C (q^2)*Polynomial.X) *
       Polynomial.C (q^(if b0m=decide (Odd (m+1)) then 0 else 1))).natDegree
     ≤ (P.comp (Polynomial.C (q^2)*Polynomial.X)).natDegree +
       (Polynomial.C (q^(if b0m=decide (Odd (m+1)) then 0 else 1)):Polynomial qa).natDegree :=
      _z
    _ ≤ P.natDegree*(Polynomial.C (q^2)*Polynomial.X).natDegree:=by
      rw [_B,x6];exact Polynomial.natDegree_comp_le
    _ ≤ P.natDegree*1:=by
      have h1:(Polynomial.C (q^2)*Polynomial.X:Polynomial qa).natDegree ≤ 1:=by
       calc
        (Polynomial.C (q^2)*Polynomial.X:Polynomial qa).natDegree
         ≤ (Polynomial.C (q^2):Polynomial qa).natDegree+(Polynomial.X:Polynomial qa).natDegree :=
          _z
        _ = 1:=by simp
      exact Nat.mul_le_mul_left _ h1
    _ ≤ _:=by simpa using hPdeg
  ·
   rw [hPeq (q*t)];simp only [_p,_v,_s,_t];rw [n9,n9];ring
 have ai:=q3 m x' false mid (fun _=>false) m0;have ac:=qL (if mid=false∧b0m=true then (q - qi)*q
  else if mid=true∧b0m=false then q*q^2 - qi else 0)
 have ab:=qL (qd m m x' x' (fun _=>false) m0 c (fun i=>!(r' i)));have aa:=qx (qx ai ac) (qx ab af)
 cases mid <;> cases b0m
 ·
  simp only [_a,and_false,and_true,↓reduceIte,x4,x5];exact zn _ _
 ·
  by_cases hev:Even m
  ·
   have ag:Odd (m+1):=hev.add_one;simp only [hev,ag,decide_true,↓reduceIte,x6,x7] at aa ⊢;exact qP (by omega) aa
  ·
   have ah:1 ≤ m:=by rcases Nat.not_even_iff_odd.mp hev with ⟨k,rfl⟩;omega
   have ad:¬ Odd (m+1):=fun h=>hev (by rcases h with ⟨k,hk⟩;exact ⟨k,by omega⟩)
   simp only [hev,ad,decide_false,Bool.true_eq_false,↓reduceIte,x6,x7] at aa ⊢;exact qP (by omega) aa
 ·
  by_cases hev:Even m
  ·
   have ag:Odd (m+1):=hev.add_one;simp only [hev,ag,decide_true,_a,↓reduceIte,x6,x7] at aa ⊢
   rcases m with _ | m'
   ·
    have h0:∀ t,qd 1 0 (fun _=>t) x' (fun _=>false) (fun _=>false) (fun _=>true) m0=0:=fun t=>by
     rw [zs];simp
    simp_rw [h0,x5];exact zn 0 0
   · exact qP (by omega) (kh aa)
  ·
   have ah:1 ≤ m:=by rcases Nat.not_even_iff_odd.mp hev with ⟨k,rfl⟩;omega
   have ad:¬ Odd (m+1):=fun h=>hev (by rcases h with ⟨k,hk⟩;exact ⟨k,by omega⟩)
   simp only [hev,ad,decide_false,_a,↓reduceIte,x6,x7] at aa ⊢;exact qP (by omega) aa
 ·
  simp only [Bool.true_eq_false,and_false,and_true,↓reduceIte,x4,x5];exact zn _ _
lemma wF (n:ℕ) (x':Fin (2*n)→qa) :
  zd (2*n) 0 x' =
  q^(2*n)*((q - qi)*q)*(∏ i:Fin (2*n),wtB 0 (x' i))*qt (2*n) x' 0:=by
 unfold zd;have ac:∀ (mid:Bool) (m0:Fin (2*n)→Bool),
   qd 1 (2*n) (fun _=>0) x' (fun _=>false) (fun _=>false) (fun _=>mid) m0 =
   if mid=false∧m0=fun _=>false then ∏ i:Fin (2*n),wtA 0 (x' i) else 0:=by
  intro mid m0
  cases mid
  · simp only [true_and,zi]
  ·
   simp only [Bool.true_eq_false,false_and,↓reduceIte];have ad:∀ (C:ℕ) (v:Fin C→qa) (B:Fin C→Bool),
     qd 1 C (fun _=>0) v (fun _=>false) (fun _=>false) (fun _=>true) B=0:=by
    intro C;induction C with
    | zero=>intro v B;rw [zs];simp
    | succ C ih =>
     intro v B;rw [zm,_0]
     cases hB0:B 0 <;> simp [wtV,wtC,ih]
   exact ad (2*n) x' m0
 simp_rw [ac];have ab:∀ r':Fin (2*n)→Bool,
   (∑ m0:Fin (2*n)→Bool,∑ b0m:Bool,∑ mid:Bool,
    (if mid=false∧m0=fun _=>false then ∏ i:Fin (2*n),wtA 0 (x' i) else 0) *
    (if mid=false∧b0m=true then (q - qi)*q
     else if mid=true∧b0m=false then q*q^2 - qi else 0) *
    qd (2*n) (2*n+1) x' (qb x' (q*0)) (fun _=>false) (qb m0 b0m)
     r' (qb (fun i=>!(r' i)) (decide (Odd (2*n+1))))) =
   (∏ i:Fin (2*n),wtA 0 (x' i))*((q - qi)*q) *
    qd (2*n) (2*n+1) x' (qb x' 0) (fun _=>false) (qb (fun _=>false) true)
     r' (qb (fun i=>!(r' i)) true):=fun r'=>by
  have ag:decide (Odd (2*n+1))=true:=by simp [Odd]
  rw [x4,ag];simp only [_0,Bool.true_eq_false,_a,false_and,true_and,and_true,and_false,
   ↓reduceIte,x5,x4,x7,x6,ite_mul,ite_self]
  rw [y5];simp only [_F,↓reduceIte]
 simp_rw [ab,← _G];have aa:(∑ r':Fin (2*n)→Bool,
   qd (2*n) (2*n+1) x' (qb x' 0) (fun _=>false) (qb (fun _=>false) true)
    r' (qb (fun i=>!(r' i)) true)) =
   (-1)^n*(∏ i:Fin (2*n),x' i^2)*qR (2*n) x':=by
  unfold qR;rw [_G];refine _E rfl fun r' _=>?_;rw [qB];have h1:qb x' 0∘Fin.castSucc=x':=by funext i;simp [qb]
  have h2:qb x' 0 (Fin.last (2*n))=0:=by simp [qb]
  have h3:qb (fun _:Fin (2*n)=>false) true∘Fin.castSucc=fun _=>false:=by funext i;simp [qb]
  have h4:qb (fun _:Fin (2*n)=>false) true (Fin.last (2*n))=true:=by simp [qb]
  have h5:qb (fun i=>!(r' i)) true∘Fin.castSucc=fun i=>!(r' i):=by funext i;simp [qb]
  have h6:qb (fun i=>!(r' i)) true (Fin.last (2*n))=true:=by simp [qb]
  simp only [h1,h2,h3,h4,h5,h6,z8,true_and,mul_ite,x4,
   y5,_F,↓reduceIte]
  by_cases hz:qd (2*n) (2*n) x' x' (fun _=>false) (fun _=>false) r' (fun i=>!(r' i))=0
  · rw [hz,x5,x4]
  ·
   have hbal:=kf (2*n) (2*n) x' x' (fun _=>false) r' (fun _=>false) (fun i=>!(r' i)) hz;have hL:qO (fun _:Fin (2*n)=>false)=0:=by unfold qO;simp
   have hB:qO (fun i:Fin (2*n)=>!(r' i))+qO r'=2*n:=by
    unfold qO
    have:univ.filter (fun i:Fin (2*n)=>(fun i=>!(r' i)) i=true) =
      univ.filter (fun i:Fin (2*n)=>¬ r' i=true):=by ext i;simp
    rw [this,add_comm];exact zG (fun i:Fin (2*n)=>r' i=true)
   have ah:qO r'=n:=by omega
   rw [z9 n x' r' true ah];ring
 rw [aa,ky];have ae:(∏ i:Fin (2*n),wtA 0 (x' i))=(-qi)^(2*n)*∏ i:Fin (2*n),x' i^2:=by
  simp_rw [wtA,zero_pow (by decide:2≠0),x4,zero_sub,← neg_mul,
   _M,prod_const,_Q,_R]
 have af:(∏ i:Fin (2*n),wtB 0 (x' i))=q^(2*n)*∏ i:Fin (2*n),x' i^2:=by
  simp_rw [wtB,zero_pow (by decide:2≠0),x4,sub_zero,
   _M,prod_const,_Q,_R]
 have ai:(-qi)^(2*n)=q^(2*n)*q^(2*n):=by
  rw [← n9,pow_mul,pow_mul];congr 1;apply qa.ext <;> simp [sq] <;> norm_num
 rw [ae,af,ai];ring
lemma wD {ι:Type*} (s:Finset ι) (f:ι→qa→qa)
  (hf:∀ i∈s,qy 0 1 (f i)) :
  qy 0 s.card (fun t=>∏ i∈s,f i t):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using qL 1
 | insert a s ha ih =>
  simp_rw [prod_insert ha];rw [card_insert_of_notMem ha];have h1:=hf a (mem_insert_self a s);have h2:=ih (fun i hi=>hf i (mem_insert_of_mem hi));have aa:=qx h1 h2
  simpa [add_comm] using aa
lemma vj (R C:ℕ) (a:qa) (ha:a≠0)
  (u_rest:Fin R→qa) (v_rest:Fin C→qa)
  (r1:Bool) (r_rest:Fin R→Bool) (B:Fin (C+1)→Bool) :
  qd (R+2) (C+1) (Fin.cases (q*a) (Fin.cases a u_rest)) (qb v_rest (q*(q*a)))
   (fun _=>false) (fun _=>false) (Fin.cases true (Fin.cases r1 r_rest)) B=0:=by
 let i1:Fin (R+2):=(0:Fin (R+1)).succ;have h01:(0:Fin (R+2))≠i1:=(Fin.succ_ne_zero 0).symm;have ad:(⟨(0:Fin (R+2)).1+1,by simp⟩:Fin (R+2))=i1:=_b rfl
 have ae:(Fin.cases (motive:=fun _=>qa) a (Fin.cases (q*a) u_rest)) ∘
   Equiv.swap (0:Fin (R+2)) i1=Fin.cases (q*a) (Fin.cases a u_rest):=by
  funext i;refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun l=>?_) j) i
  · simp only [_2,_4,i1,_m,_l]
  ·
   simp only [_2,show (0:Fin (R+1)).succ=i1 from rfl,_5,_l];rfl
  ·
   have af:l.succ.succ≠(0:Fin (R+2)):=Fin.succ_ne_zero _;have ag:l.succ.succ≠i1:=fun h=>Fin.succ_ne_zero l (m5 _ h);simp only [_2,_3 af ag,_m]
 have ah:(Fin.cases (motive:=fun _=>qa) (q*a) (Fin.cases a u_rest)) ∘
   Equiv.swap (0:Fin (R+2)) i1=Fin.cases a (Fin.cases (q*a) u_rest):=by
  funext i;refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun l=>?_) j) i
  · simp only [_2,_4,i1,_m,_l]
  ·
   simp only [_2,show (0:Fin (R+1)).succ=i1 from rfl,_5,_l];rfl
  ·
   have af:l.succ.succ≠(0:Fin (R+2)):=Fin.succ_ne_zero _;have ag:l.succ.succ≠i1:=fun h=>Fin.succ_ne_zero l (m5 _ h);simp only [_2,_3 af ag,_m]
 have ac:∀ (b0 b1:Bool),
   Function.update (Function.update (Fin.cases (motive:=fun _=>Bool) b0 (Fin.cases b1 r_rest)) 0 b0) i1 b1 =
   Fin.cases b0 (Fin.cases b1 r_rest):=fun b0 b1=>by
  funext i;refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun l=>?_) j) i
  · simp only [_6 h01,_7,_l]
  · simp only [show (0:Fin (R+1)).succ=i1 from rfl,_7];rfl
  ·
   have af:l.succ.succ≠(0:Fin (R+2)):=Fin.succ_ne_zero _;have ag:l.succ.succ≠i1:=fun h=>Fin.succ_ne_zero l (m5 _ h);simp only [_6 ag,_6 af]
 cases r1
 ·
  have ab:=zV (R+2) (C+1) (Fin.cases a (Fin.cases (q*a) u_rest))
   (qb v_rest (q*(q*a))) (fun _=>false) (fun _=>false)
   (Fin.cases true (Fin.cases false r_rest)) B 0 (by simp)
  simp only [ad,ae] at ab;have hu1:Fin.cases (motive:=fun _=>qa) a (Fin.cases (q*a) u_rest) i1=q*a:=rfl;have ai:Fin.cases (motive:=fun _=>Bool) true (Fin.cases false r_rest) i1=false:=rfl;simp only [_l,hu1,ai] at ab;have hr0:q9 a (q*a) false false false false=0:=by
   unfold q9;have h1:q^2*q^2 - qi^2=0:=by apply qa.ext <;> simp [sq] <;> norm_num
   linear_combination a^2*h1
  have hL0:(∑ m1:Bool,∑ m2:Bool,
    q9 a (q*a) false false m1 m2 *
    qd (R+2) (C+1) (Fin.cases a (Fin.cases (q*a) u_rest)) (qb v_rest (q*(q*a)))
     (Function.update (Function.update (fun _=>false) 0 m1) i1 m2)
     (fun _=>false) (Fin.cases true (Fin.cases false r_rest)) B)=0:=by
   simp only [_0,hr0,x5,x6,x7];simp [q9]
  rw [hL0] at ab;simp only [_0,q9,x5,x6,x7,x4] at ab;have ao:qd (R+2) (C+1) (Fin.cases (q*a) (Fin.cases a u_rest)) (qb v_rest (q*(q*a)))
    (fun _=>false) (fun _=>false)
    (Function.update (Function.update (Fin.cases true (Fin.cases false r_rest)) 0 false) i1 true) B=0:=by
   rw [qv];refine _K fun m0 _=>?_;have aj:Function.update (Function.update (Fin.cases (motive:=fun _=>Bool) true (Fin.cases false r_rest)) 0 false)
     i1 true 0=false:=by simp only [_6 h01,_7]
   simp only [_l,aj,zi];split_ifs
   ·
    have hp0:(∏ j:Fin (C+1),wtA (q*a) (qb v_rest (q*(q*a)) j))=0:=by
     refine prod_eq_zero (_F (Fin.last C)) ?_;simp only [snocFun_last];exact wq (q*a)
    rw [hp0,x5]
   · rw [x5]
  rw [ao,x5,x6,ac true false] at ab;have aa:(q^2 - qi^2)*a*(q*a)≠0:=by
   have hq2:q^2 - qi^2≠0:=by
    intro h;have:=_Z qa.im h;simp [sq] at this;norm_num at this
   exact n4 (n4 hq2 ha) (n4 qT ha)
  exact mul_right_cancel₀ aa (by rw [x5];exact ab.symm)
 ·
  have ab:=zV (R+2) (C+1) (Fin.cases (q*a) (Fin.cases a u_rest))
   (qb v_rest (q*(q*a))) (fun _=>false) (fun _=>false)
   (Fin.cases true (Fin.cases true r_rest)) B 0 (by simp)
  simp only [ad,ah] at ab;have hu1:Fin.cases (motive:=fun _=>qa) (q*a) (Fin.cases a u_rest) i1=a:=rfl;have ai:Fin.cases (motive:=fun _=>Bool) true (Fin.cases true r_rest) i1=true:=rfl;simp only [_l,hu1,ai,_0,q9,x5,x6,x7,x4] at ab;have ak:Function.update (Function.update (fun _:Fin (R+2)=>false) 0 false) i1 false =
    fun _=>false:=by
   funext i;by_cases hi1:i=i1
   · subst hi1;simp
   ·
    by_cases hi0:i=0
    · subst hi0;simp [hi1]
    · simp [_6 hi1,_6 hi0]
  rw [ak,ac true true] at ab;have hR0:qd (R+2) (C+1) (Fin.cases a (Fin.cases (q*a) u_rest)) (qb v_rest (q*(q*a)))
    (fun _=>false) (fun _=>false) (Fin.cases true (Fin.cases true r_rest)) B=0:=by
   rw [qv];refine _K fun m0 _=>?_
   by_cases hm0:m0 (Fin.last C)=false
   ·
    have al:qd 1 (C+1) (fun _=>a) (qb v_rest (q*(q*a)))
      (fun _=>false) (fun _=>false) (fun _=>true) m0=0:=by
     rw [qB];refine _K fun mid _=>?_;simp only [q8,snocFun_last,hm0];have ap:wtB a (q*(q*a))=0:=by
      unfold wtB;have h1:q*(q*q)^2 - qi=0:=by apply qa.ext <;> simp [sq] <;> norm_num
      linear_combination a^2*h1
     cases mid 0 <;> simp [wtV,ap]
    simp only [_l,al,x5]
   ·
    have am:m0 (Fin.last C)=true:=by cases h:m0 (Fin.last C) <;> simp_all
    have an:qd (R+1) (C+1) (Fin.cases (q*a) u_rest) (qb v_rest (q*(q*a)))
      (fun _=>false) m0 (Fin.cases true r_rest) B=0:=by
     rw [qv];refine _K fun m1 _=>?_;have h1:qd 1 (C+1) (fun _=>q*a) (qb v_rest (q*(q*a)))
       (fun _=>false) m0 (fun _=>true) m1=0:=by
      rw [qB];refine _K fun mid _=>?_;simp only [q8,snocFun_last,am]
      cases mid 0 <;> cases m1 (Fin.last C) <;> simp [wtV,wq]
     simp only [_l,h1,x5]
    have aq:(Fin.cases (motive:=fun _=>qa) a (Fin.cases (q*a) u_rest))∘Fin.succ=Fin.cases (q*a) u_rest:=rfl;have ar:(Fin.cases (motive:=fun _=>Bool) true (Fin.cases true r_rest))∘Fin.succ=Fin.cases true r_rest:=rfl;simp only [aq,ar,const_comp,an,x4]
  rw [hR0,x5] at ab;have aa:q^2*a^2 - qi^2*(q*a)^2≠0:=by
   have h1:q^2*a^2 - qi^2*(q*a)^2=(q^2 - 1)*a^2:=by
    have h2:qi^2*q^2=1:=by rw [← n9,mul_comm,q5,one_pow]
    linear_combination -a^2*h2
   rw [h1];have hq2:q^2 - 1≠0:=by
    intro h;have:=_Z qa.im h;simp [sq] at this
   exact n4 hq2 (n3 2 ha)
  exact mul_left_cancel₀ aa (by rw [x4];exact ab)
lemma w2 (m:ℕ) (x':Fin (m+1)→qa)
  (hx_nz:∀ k:Fin (m+1),x' k≠0) (k:Fin (m+1)) :
  zd (m+1) (q*x' k) x'=0:=by
 let σ:Equiv.Perm (Fin (m+1)):=Equiv.swap 0 k;let y:=x'∘σ;have am:∀ t:qa,zd (m+1) t y=zd (m+1) t x':=by
  have af:∃ P:Polynomial qa,∀ t,zd (m+1) t y - zd (m+1) t x'=P.eval t:=by
   obtain ⟨P1,_,hP1⟩:=z1 (m+1) y
   obtain ⟨P2,_,hP2⟩:=z1 (m+1) x'
   refine ⟨Polynomial.X^(if Even (m+1) then 0 else 1)*(P1.comp (Polynomial.X^2) - P2.comp (Polynomial.X^2)),fun t=>?_⟩;dsimp only at hP1 hP2;simp only [_p,_u,_r,_v,_t];rw [hP1 t,hP2 t];ring
  rcases af with ⟨P,hP⟩
  have ag:P=0:=by
   let ab:Polynomial qa :=
    Polynomial.C (q - qi)*Polynomial.X^4 *
    ∏ i:Fin (m+1),(Polynomial.C (q*x' i^2) - Polynomial.C qi*Polynomial.X^2)
   have aa:∀ t:qa,ab.eval t=(wtA t t*∏ i:Fin (m+1),wtA (x' i) t)*t^2:=fun t=>by
    simp only [ab,_p,_s,_u,_t,
     Polynomial.eval_prod,_r,wtA];ring
   have an:ab*P=0:=by
    refine zI (ab*P) 0 fun N _=>?_;simp only [_p,aa,← hP];have ac:(∏ i:Fin (m+1),wtA (y i) (N:qa))=∏ i:Fin (m+1),wtA (x' i) (N:qa) :=
     Equiv.prod_comp σ (fun i=>wtA (x' i) (N:qa))
    rw [mul_sub,← zz,← ac,← zz];let σ':Equiv.Perm (Fin (m+2)) :=
     {toFun:=Fin.cases 0 (fun j=>(σ j).succ)
      invFun:=Fin.cases 0 (fun j=>(σ.symm j).succ)
      left_inv:=fun i=>by refine Fin.cases rfl (fun j=>by simp) i
      right_inv:=fun i=>by refine Fin.cases rfl (fun j=>by simp) i }
    have ah:Fin.cases (motive:=fun _=>qa) (N:qa) x'∘σ'=Fin.cases (N:qa) y:=by
     funext i;refine Fin.cases rfl (fun j=>rfl) i
    rw [← ah,zw,sub_self]
   have ad:ab≠0:=by
    refine n4 (n4 (Polynomial.C_ne_zero.mpr zx) (n3 4 Polynomial.X_ne_zero)) ?_;rw [prod_ne_zero_iff];intro i _ h0
    have:=_Z (fun p:Polynomial qa=>p.coeff 2) h0
    simp only [Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_C,Polynomial.coeff_X_pow,
     OfNat.ofNat_ne_zero,↓reduceIte,x8,zero_sub,neg_eq_zero,Polynomial.coeff_zero] at this
    exact qS this
   exact (n5.mp an).resolve_left ad
  intro t;rw [← n6,hP t,ag,Polynomial.eval_zero]
 rw [← am (q*x' k)];have hy0:y 0=x' k:=by simp [y,σ]
 have ae:y 0≠0:=hy0 ▸ hx_nz k;rw [← hy0];have ao:(q*y 0)^2*zd (m+1) (q*y 0) y =
   ∑ r':Fin (m+1)→Bool,
    qd (m+2) (m+2) (Fin.cases (q*y 0) y) (qb y (q*(q*y 0)))
     (fun _=>false) (fun _=>false) (Fin.cases true r')
     (qb (fun i=>!(r' i)) (decide (Odd (m+2)))):=by
  unfold zd;rw [_G];refine _E rfl fun r' _=>?_;rw [qv];let eM:(Fin (m+2)→Bool) ≃ (Fin (m+1)→Bool)×Bool :=
   {toFun:=fun f=>(f∘Fin.castSucc,f (Fin.last (m+1)))
    invFun:=fun p=>qb p.1 p.2
    left_inv:=fun f=>by
     funext j;simp only [qb];split_ifs with h
     · rfl
     ·
      have:j=Fin.last (m+1):=_b (by have:=j.2;simp only [_g];omega)
      rw [this]
    right_inv:=fun ⟨f,b⟩=>Prod.ext (by funext i;simp [qb,i.2]) (by simp [qb]) }
  rw [← eM.symm.sum_comp,_1];simp only [_G];refine _E rfl fun m0 _=>_E rfl fun b0m _=>?_
  conv_rhs=>rw [qB,_N]
  let e1:(Fin 1→Bool) ≃ Bool :=
   {toFun:=fun f=>f 0,invFun:=fun b _=>b
    left_inv:=fun f=>by funext i;fin_cases i;rfl
    right_inv:=fun _=>rfl }
  rw [← e1.symm.sum_comp];refine _E rfl fun mid _=>?_;have he1:e1.symm mid=fun _=>mid:=rfl;have hxc:qb y (q*(q*y 0))∘Fin.castSucc=y:=by funext i;simp [qb,i.2]
  have hxl:qb y (q*(q*y 0)) (Fin.last (m+1))=q*(q*y 0):=by simp [qb]
  have hmc:qb m0 b0m∘Fin.castSucc=m0:=by funext i;simp [qb,i.2]
  have hml:eM.symm (m0,b0m) (Fin.last (m+1))=b0m:=by simp [eM,qb]
  have ai:eM.symm (m0,b0m)=qb m0 b0m:=rfl;have ap:(Fin.cases (motive:=fun _=>qa) (q*y 0) y)∘Fin.succ=y:=rfl;have aq:(Fin.cases (motive:=fun _=>Bool) true r')∘Fin.succ=r':=rfl;simp only [he1,q8,hxc,hxl,hml,ai,hmc,ap,aq,_l,const_comp];have hwt:wtV (q*y 0) (q*(q*y 0)) mid false true b0m =
    (q*y 0)^2*(if mid=false∧b0m=true then (q - qi)*q
     else if mid=true∧b0m=false then q*q^2 - qi else 0):=by
   cases mid <;> cases b0m <;> simp [wtV,wtB,wtC] <;> ring
  rw [hwt];ring
 have aj:(∑ r':Fin (m+1)→Bool,
   qd (m+2) (m+2) (Fin.cases (q*y 0) y) (qb y (q*(q*y 0)))
    (fun _=>false) (fun _=>false) (Fin.cases true r')
    (qb (fun i=>!(r' i)) (decide (Odd (m+2)))))=0:=by
  refine _K fun r' _=>?_;have ak:Fin.cases (y 0) (y∘Fin.succ)=y:=by funext i;refine Fin.cases rfl (fun j=>rfl) i
  have al:Fin.cases (r' 0) (r'∘Fin.succ)=r':=by funext i;refine Fin.cases rfl (fun j=>rfl) i
  have hv:=vj m (m+1) (y 0) ae (y∘Fin.succ) y (r' 0) (r'∘Fin.succ)
   (qb (fun i=>!(r' i)) (decide (Odd (m+2))))
  rwa [ak,al] at hv
 exact mul_left_cancel₀ (n3 2 (n4 qT ae)) (by rw [x4,ao,aj])
lemma k9 (m:ℕ)
  (ih_minus:∀ x:Fin (m+1)→qa,
   qt (m+1) x (qi*x 0) =
   qi^m*wtA (x 0) (x 0)*wtC (x 0) (qi*x 0) *
    (∏ i:Fin m,wtB (x i.succ) (x 0)*wtA (x 0) (x i.succ)) *
    qt m (x∘Fin.succ) (x 0)) :
  ∀ x:Fin (m+2)→qa,
   qt (m+2) x (q*x 0) =
   q^(m+1)*wtA (x 0) (x 0)*wtC (x 0) (q*x 0) *
    (∏ i:Fin (m+1),wtA (x i.succ) (x 0)*wtB (x 0) (x i.succ)) *
    qt (m+1) (x∘Fin.succ) (x 0):=by
 intro x;have ap:x=Fin.cases (x 0) (x∘Fin.succ):=by funext i;refine Fin.cases rfl (fun j=>rfl) i
 conv_lhs=>rw [ap];simp only [_l]
 rw [zz];have aq:q^(m+1)*wtA (x 0) (x 0)*wtC (x 0) (q*x 0) *
   (∏ i:Fin (m+1),wtA (x i.succ) (x 0)*wtB (x 0) (x i.succ)) *
   qt (m+1) (x∘Fin.succ) (x 0) =
   (wtA (x 0) (x 0)*∏ i:Fin (m+1),wtA (x i.succ) (x 0))*x 0^2 *
   (q^(m+1)*((q - qi)*q)*(∏ i:Fin (m+1),wtB (x 0) (x i.succ)) *
    qt (m+1) (x∘Fin.succ) (x 0)):=by
  simp only [_M,wtC];ring
 rw [aq];congr 1;rw [← n6];let G:qa→(Fin (m+1)→qa)→qa:=fun t x' =>
  zd (m+1) t x' -
  q^(m+1)*((q - qi)*q)*(∏ i:Fin (m+1),wtB t (x' i))*qt (m+1) x' t
 change G (x 0) (x∘Fin.succ)=0;apply qN (G (x 0))
 ·
  intro x' idx;unfold G zd;refine q1 ?_ (qu (qu (qe _) ?_) ?_)
  ·
   refine qK univ _ fun r' _=>qK univ _ fun m0 _ =>
    qK univ _ fun b0m _=>qK univ _ fun mid _ =>
     qu (qu (qC _ _ (fun _=>qe _) (fun j=>qm x' idx j) _ _ _ _)
      (qe _))
      (qC _ _ (fun i=>qm x' idx i)
       (fun j=>by dsimp only [qb];split_ifs <;> [exact qm x' idx _;exact qe _]) _ _ _ _)
  ·
   refine zJ univ _ fun i _=>?_;unfold wtB;exact q1 (qu (qe _) (q2 2 (qm x' idx i))) (qe _)
  ·
   unfold qt;refine qK univ _ fun r _ =>
    qC _ _ (fun i=>qm x' idx i)
     (fun j=>by dsimp only [qb];split_ifs <;> [exact qm x' idx _;exact qe _]) _ _ _ _
 ·
  intro f hf;let x':Fin (m+1)→qa:=fun k=>((f k+1:ℕ):qa);have af:∀ k:Fin (m+1),x' k≠0:=fun k=>qU _;have aa:Function.Injective (fun k:Fin (m+1)=>x' k^2):=fun a b h=>hf (by
   have hq:(((f a+1)^2:ℕ):qa)=(((f b+1)^2:ℕ):qa):=by
    rw [Nat.cast_pow,Nat.cast_pow];exact h
   have hnat:(f a+1)^2=(f b+1)^2:=Nat.cast_injective hq
   nlinarith)
  have ab:∀ a b:Fin (m+1),q^2*x' a^2≠qi^2*x' b^2:=fun a b =>
   qk (f a) (f b)
  have ad:qy (if Even (m+1) then 0 else 1)
    (if Even (m+1) then 2*(m+1) else 2*(m+1) - 1) (fun t=>G t x'):=by
   unfold G;refine zB (z1 (m+1) x') ?_;have hB:qy 0 (m+1) (fun t=>∏ i:Fin (m+1),wtB t (x' i)):=by
    simpa using wD univ (fun i t=>wtB t (x' i)) (fun i _=>kT (x' i))
   have hZ:qy (if Even (m+1) then 0 else 1)
     (if Even (m+1) then m+1 else m) (fun t=>qt (m+1) x' t):=by
    unfold qt;refine qG univ _ fun r _=>?_;have hst:∀ t,qd (m+1) (m+2) x' (qb x' t) (fun _=>false) (fun _=>false)
      r (qb (fun i=>!(r i)) (decide (Odd (m+1)))) =
      ∑ c:Fin (m+1)→Bool,
       qd (m+1) (m+1) x' x' (fun _=>false) (fun _=>false) c (fun i=>!(r i)) *
       qd (m+1) 1 x' (fun _=>t) c (fun _=>false) r (fun _=>decide (Odd (m+1))):=fun t=>by
     rw [qB];refine _E rfl fun c _=>?_;have h1:qb x' t∘Fin.castSucc=x':=by funext i;simp [qb,i.2]
     have h2:qb x' t (Fin.last (m+1))=t:=by simp [qb]
     have h3:qb (fun i=>!(r i)) (decide (Odd (m+1)))∘Fin.castSucc=fun i=>!(r i):=by
      funext i;simp [qb,i.2]
     have h4:qb (fun i=>!(r i)) (decide (Odd (m+1))) (Fin.last (m+1))=decide (Odd (m+1)):=by
      simp [qb]
     simp only [h1,h2,h3,h4,const_comp]
    simp_rw [hst];refine qG univ _ fun c _=>?_;have ay:=qW (m+1) x' false (decide (Odd (m+1))) c r;have ag:=qx (qL (qd (m+1) (m+1) x' x' (fun _=>false) (fun _=>false) c (fun i=>!(r i)))) ay
    by_cases hev:Even (m+1)
    ·
     have ar:¬ Odd (m+1):=Nat.not_odd_iff_even.mpr hev;simp only [hev,ar,decide_false,↓reduceIte,x7] at ag ⊢;exact ag
    ·
     have az:Odd (m+1):=Nat.not_even_iff_odd.mp hev;simp only [hev,az,decide_true,_a,↓reduceIte,x7,Nat.add_sub_cancel] at ag ⊢;exact ag
   have ag:=qx (qx (qL (q^(m+1)*((q - qi)*q))) hB) hZ
   by_cases hev:Even (m+1) <;> simp only [hev,↓reduceIte,x7] at ag ⊢
   · exact qP (by omega) ag
   · exact qP (by omega) ag
  have aA:∀ k:Fin (m+1),G (q*x' k) x'=0:=by
   intro k;unfold G;have hR0:(∏ i:Fin (m+1),wtB (q*x' k) (x' i))=0 :=
    prod_eq_zero (_F k) (vp (x' k))
   rw [hR0,x4,x5,sub_zero];exact w2 m x' af k
  have as:∀ k:Fin (m+1),G (qi*x' k) x'=0:=by
   intro k;have ak:(wtA (qi*x' k) (qi*x' k)*∏ i:Fin (m+1),wtA (x' i) (qi*x' k))*(qi*x' k)^2≠0:=by
    refine n4 (n4 ?_ ?_) (n3 2 (n4 qS (af k)))
    ·
     unfold wtA;have h1:q*(qi*x' k)^2 - qi*(qi*x' k)^2=(q - qi)*(qi*x' k)^2:=by ring
     rw [h1];exact n4 zx (n3 2 (n4 qS (af k)))
    ·
     rw [prod_ne_zero_iff];intro i _ h0;unfold wtA at h0;have h1:q*x' i^2=qi*(qi*x' k)^2:=n6.mp h0;rw [n9] at h1;have h2:q^2*x' i^2=q*x' k^2*(-1):=by
      have hq3:qi^3=-1:=by apply qa.ext <;> simp [sq,p0] <;> norm_num
      have:q*(q*x' i^2)=q*(qi^3*x' k^2):=by
       rw [h1];ring
      linear_combination this+q*x' k^2*hq3
     have h3:q^2*x' i^2=qi^2*x' k^2:=by
      have hq3:q*(qi*qi^2)=qi^2:=by apply qa.ext <;> simp [sq] <;> norm_num
      have hq2:q*(q*x' i^2)=q^2*x' i^2:=by ring
      rw [← hq2,h1];linear_combination x' k^2*hq3
     exact ab i k h3
   apply mul_left_cancel₀ ak;rw [x4];have al:(wtA (qi*x' k) (qi*x' k)*∏ i:Fin (m+1),wtA (x' i) (qi*x' k))*(qi*x' k)^2 *
     G (qi*x' k) x' =
     qt (m+2) (Fin.cases (qi*x' k) x') (q*(qi*x' k)) -
     q^(m+1)*wtA (qi*x' k) (qi*x' k)*wtC (qi*x' k) (q*(qi*x' k)) *
      (∏ i:Fin (m+1),wtA (x' i) (qi*x' k)*wtB (qi*x' k) (x' i)) *
      qt (m+1) x' (qi*x' k):=by
    rw [zz];unfold G;simp only [_M,wtC];ring
   rw [al,n6];let σ0:Equiv.Perm (Fin (m+1)):=Equiv.swap 0 k;let y':=x'∘σ0;let σ1:Equiv.Perm (Fin (m+2)):=Equiv.swap 1 k.succ;have am:Fin.cases (motive:=fun _=>qa) (qi*x' k) x'∘σ1 =
     Fin.cases (qi*y' 0) y':=by
    funext i;refine Fin.cases ?_ (fun j=>?_) i
    ·
     simp only [_2,σ1,y',σ0,_4,_l];have h01:(0:Fin (m+2))≠1:=fun h=>by
      have:=_Z Fin.val h;simp [Nat.mod_eq_of_lt (show 1 < m+2 by omega)] at this
     rw [_3 h01 (Fin.succ_ne_zero k).symm];simp
    ·
     simp only [_2,σ1,y',σ0,_m]
     by_cases hj0:j=0
     · subst hj0;simp only [_n,_4];simp
     ·
      by_cases hjk:j=k
      · subst hjk;rw [_5,_5];rfl
      ·
       rw [_3 (fun h=>hj0 (m5 _ (by simpa [_n] using h)))
        (fun h=>hjk (m5 _ h)),_3 hj0 hjk]
       simp
   have hy0:y' 0=x' k:=by simp [y',σ0]
   rw [← zw (m+2) σ1,am,← zw (m+1) σ0];rw [← hy0];have aB:(Fin.cases (motive:=fun _=>qa) (qi*y' 0) y') 0 =
     qi*(Fin.cases (motive:=fun _=>qa) (qi*y' 0) y') 1:=by
    simp only [_l,← _n,_m]
   have aC:q*(qi*y' 0)=y' 0:=by linear_combination y' 0*q5
   rw [km m _ _ aB,ih_minus y',aC];have au:(Fin.cases (motive:=fun _=>qa) (qi*y' 0) y')∘Fin.succ∘Fin.succ=y'∘Fin.succ:=rfl;have ai:(∏ i:Fin (m+1),wtA (x' i) (qi*y' 0)*wtB (qi*y' 0) (x' i)) =
     (wtA (y' 0) (qi*y' 0)*wtB (qi*y' 0) (y' 0)) *
     ∏ i:Fin m,wtA (y' i.succ) (qi*y' 0)*wtB (qi*y' 0) (y' i.succ):=by
    rw [← Equiv.prod_comp σ0 (fun i=>wtA (x' i) (qi*y' 0)*wtB (qi*y' 0) (x' i)),_h];rfl
   rw [au,ai];simp only [_l,_m,_2,_M];have av:q^(m+1)*qi^m=q:=by
    rw [p0,mul_assoc,mul_comm q (qi^m),← mul_assoc,← n9,q5,one_pow,x9]
   have hcw:q*wtC (y' 0) (qi*y' 0)=wtB (y' 0) (y' 0):=by
    unfold wtC wtB;linear_combination (q - qi)*y' 0^2*q5
   have an:q^(m+1)*qi^m*wtC (y' 0) (qi*y' 0)=wtB (y' 0) (y' 0):=by
    rw [av,hcw]
   have h1:(Fin.cases (motive:=fun _=>qa) (qi*y' 0) y') 1=y' 0:=rfl;rw [h1];linear_combination -(wtA (qi*y' 0) (qi*y' 0)*wtA (y' 0) (qi*y' 0)*wtC (qi*y' 0) (y' 0) *
    wtB (qi*y' 0) (y' 0)*wtA (y' 0) (y' 0) *
    (∏ x:Fin m,wtA (y' x.succ) (qi*y' 0))*(∏ x:Fin m,wtB (qi*y' 0) (y' x.succ)) *
    (∏ x:Fin m,wtB (y' x.succ) (y' 0))*(∏ x:Fin m,wtA (y' 0) (y' x.succ)) *
    qt m (y'∘Fin.succ) (y' 0))*an
  let S1:=univ.image (fun k:Fin (m+1)=>qi*x' k);let S2:=univ.image (fun k:Fin (m+1)=>q*x' k);have aw:Function.Injective (fun k:Fin (m+1)=>qi*x' k):=fun a b h =>
   aa (by dsimp only;rw [mul_left_cancel₀ qS h])
  have ax:Function.Injective (fun k:Fin (m+1)=>q*x' k):=fun a b h =>
   aa (by dsimp only;rw [mul_left_cancel₀ qT h])
  have aD:Disjoint S1 S2:=by
   rw [y9];intro a ha1 ha2
   rcases _J.mp ha1 with ⟨i,_,rfl⟩
   rcases _J.mp ha2 with ⟨j,_,heq⟩
   have h:=_Z (fun z=>z^2) heq;rw [n9,n9] at h;exact ab j i h
  have aj:(S1∪S2).card=2*(m+1):=by
   rw [y8 aD];simp only [S1,S2,y7 _ aw,y7 _ ax,
    _Q,_R];omega
  have ac:∀ a∈S1∪S2,a≠0:=by
   intro a ha;rcases y4.mp ha with h1 | h2
   · rcases _J.mp h1 with ⟨k,_,rfl⟩;exact n4 qS (af k)
   · rcases _J.mp h2 with ⟨k,_,rfl⟩;exact n4 qT (af k)
  have ah:Set.InjOn (fun a:qa=>a^2) ↑(S1∪S2):=by
   intro a ha b hb hsq;dsimp only at hsq
   rcases y4.mp ha with ha1 | ha2 <;> rcases y4.mp hb with hb1 | hb2
   ·
    rcases _J.mp ha1 with ⟨i,_,rfl⟩;rcases _J.mp hb1 with ⟨j,_,rfl⟩
    rw [n9,n9] at hsq;rw [aa (mul_left_cancel₀ (n3 2 qS) hsq)]
   ·
    rcases _J.mp ha1 with ⟨i,_,rfl⟩;rcases _J.mp hb2 with ⟨j,_,rfl⟩
    rw [n9,n9] at hsq;exact absurd hsq.symm (ab j i)
   ·
    rcases _J.mp ha2 with ⟨i,_,rfl⟩;rcases _J.mp hb1 with ⟨j,_,rfl⟩
    rw [n9,n9] at hsq;exact absurd hsq (ab i j)
   ·
    rcases _J.mp ha2 with ⟨i,_,rfl⟩;rcases _J.mp hb2 with ⟨j,_,rfl⟩
    rw [n9,n9] at hsq;rw [aa (mul_left_cancel₀ (n3 2 qT) hsq)]
  have ae:∀ a∈S1∪S2,G a x'=0:=by
   intro a ha;rcases y4.mp ha with h1 | h2
   · rcases _J.mp h1 with ⟨k,_,rfl⟩;exact as k
   · rcases _J.mp h2 with ⟨k,_,rfl⟩;exact aA k
  by_cases hev:Even (m+1)
  ·
   have hG_sq':qy 0 (2*(m+1)) (fun t=>G t x'):=by simpa [hev] using ad
   have ao:(0:qa)∉S1∪S2:=fun h=>ac 0 h rfl;refine q0 (fun t=>G t x') 0 (2*(m+1)) hG_sq' (insert 0 (S1∪S2))
    (by rw [card_insert_of_notMem ao,aj]) (Or.inl rfl) ?_ ?_ (x 0)
   ·
    intro a ha b hb hsq
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
    · rfl
    · exfalso;exact ac b hb' (sq_eq_zero_iff.mp (by simpa using hsq.symm))
    · exfalso;exact ac a ha' (sq_eq_zero_iff.mp (by simpa using hsq))
    · exact ah ha' hb' hsq
   ·
    intro a ha;rcases mem_insert.mp ha with rfl | ha'
    ·
     unfold G;rw [n6];have h0:∀ (M:ℕ),Even M→∀ (z':Fin M→qa),
       zd M 0 z'=q^M*((q - qi)*q)*(∏ i:Fin M,wtB 0 (z' i))*qt M z' 0:=by
      intro M hM;rcases hM with ⟨n,hn⟩;have hn2:M=2*n:=by omega
      subst hn2;exact wF n
     exact h0 (m+1) hev x'
    · exact ae a ha'
  ·
   have hG_sq':qy 1 (2*(m+1) - 1) (fun t=>G t x'):=by simpa [hev] using ad
   exact q0 (fun t=>G t x') 1 (2*(m+1) - 1) hG_sq' (S1∪S2)
    (by omega) (Or.inr ac) ah ae (x 0)
def zl (m:ℕ) (t:qa) (x':Fin m→qa):qa :=
 ∑ r':Fin m→Bool,
  ((q - qi)*qi *
   qd m (m+2) x' (Fin.cases t (qb x' (qi*t)))
    (fun _=>false) (Function.update (fun _=>false) (Fin.last (m+1)) true)
    r' (Fin.cases false (qb (fun i=>!(r' i)) (decide (Odd (m+1))))) +
   (q - qi*qi^2) *
   qd m (m+2) x' (Fin.cases t (qb x' (qi*t)))
    (fun _=>false) (fun _=>false)
    r' (Fin.cases true (qb (fun i=>!(r' i)) (decide (Odd (m+1))))))
lemma zS (m:ℕ) (t:qa) (x':Fin m→qa) :
  qt (m+1) (Fin.cases t x') (qi*t) =
  (wtA t t*∏ i:Fin m,wtA t (x' i))*t^2*zl m t x':=by
 unfold qt zl;let aa:(Fin (m+1)→Bool) ≃ Bool×(Fin m→Bool) :=
  {toFun:=fun r=>(r 0,fun i=>r i.succ)
   invFun:=fun p=>Fin.cases p.1 p.2
   left_inv:=fun r=>by funext i;refine Fin.cases rfl (fun j=>rfl) i
   right_inv:=fun ⟨r0,r'⟩=>Prod.ext rfl rfl }
 rw [← aa.symm.sum_comp,_1,_0,_G,← _O];refine _E rfl fun r' _=>?_;have ae:qb (Fin.cases (motive:=fun _=>qa) t x') (qi*t) =
   Fin.cases t (qb x' (qi*t)):=by
  funext j;refine Fin.cases (by simp [qb]) (fun k=>?_) j
  simp only [_m,qb]
  by_cases h:k.1 < m
  · rw [dif_pos (by simp [_d];omega),dif_pos h];rfl
  · rw [y1 (by simp [_d];omega),y1 h]
 have ag:∀ b:Bool,
   qb (fun i=>!(aa.symm (b,r') i)) (decide (Odd (m+1))) =
   Fin.cases (!b) (qb (fun i=>!(r' i)) (decide (Odd (m+1)))):=fun b=>by
  funext j;refine Fin.cases (by simp [qb,aa]) (fun k=>?_) j
  simp only [_m,qb,aa]
  by_cases h:k.1 < m
  · rw [dif_pos (by simp [_d];omega),dif_pos h];rfl
  · rw [y1 (by simp [_d];omega),y1 h]
 rw [ae,ag true,ag false];rw [qv,qv];have af:aa.symm (true,r') 0=true:=rfl;have ab:aa.symm (false,r') 0=false:=rfl;have ak:∀ b:Bool,aa.symm (b,r')∘Fin.succ=r':=fun _=>rfl;have hcs:(Fin.cases (motive:=fun _=>qa) t x')∘Fin.succ=x':=rfl;simp only [_l,af,ab,ak,hcs,_9,_8,const_comp];have ah:(∑ m0:Fin (m+2)→Bool,
   qd 1 (m+2) (fun _=>t) (Fin.cases t (qb x' (qi*t)))
    (fun _=>false) (fun _=>false) (fun _=>false) m0 *
   qd m (m+2) x' (Fin.cases t (qb x' (qi*t))) (fun _=>false) m0 r'
    (Fin.cases true (qb (fun i=>!(r' i)) (decide (Odd (m+1)))))) =
   (wtA t t*∏ i:Fin m,wtA t (x' i))*t^2 *
   ((q - qi*qi^2)*qd m (m+2) x' (Fin.cases t (qb x' (qi*t)))
    (fun _=>false) (fun _=>false) r' (Fin.cases true (qb (fun i=>!(r' i)) (decide (Odd (m+1)))))):=by
  simp only [zi,ite_mul,x5,y5,_F,↓reduceIte];have hp:(∏ j:Fin (m+2),wtA t (Fin.cases t (qb x' (qi*t)) j)) =
    (wtA t t*∏ i:Fin m,wtA t (x' i))*t^2*(q - qi*qi^2):=by
   rw [_h,_l];simp only [_m];rw [_j];simp only [snocFun_castSucc,snocFun_last];have hwt:wtA t (qi*t)=t^2*(q - qi*qi^2):=by unfold wtA;ring
   rw [hwt];ring
  rw [hp];ring
 have ac:∀ m0:Fin (m+2)→Bool,
   qd 1 (m+2) (fun _=>t) (Fin.cases t (qb x' (qi*t)))
    (fun _=>false) (fun _=>false) (fun _=>true) m0 =
   if m0=Function.update (fun _=>false) (Fin.last (m+1)) true then
    (wtA t t*∏ i:Fin m,wtA t (x' i))*t^2*((q - qi)*qi)
   else 0:=by
  intro m0;rw [qB];let e1:(Fin 1→Bool) ≃ Bool :=
   {toFun:=fun f=>f 0,invFun:=fun b _=>b
    left_inv:=fun f=>by funext i;fin_cases i;rfl
    right_inv:=fun _=>rfl }
  rw [← e1.symm.sum_comp,_0];have he1:∀ b:Bool,e1.symm b=fun _=>b:=fun _=>rfl;have ad:(Fin.cases (motive:=fun _=>qa) t (qb x' (qi*t))) (Fin.last (m+1))=qi*t:=by
   have:(Fin.last (m+1):Fin (m+2))=(Fin.last m).succ:=rfl
   rw [this,_m,snocFun_last]
  simp_rw [he1,q8,ad];have aj:wtV t (qi*t) true false true (m0 (Fin.last (m+1)))=0:=by
   cases m0 (Fin.last (m+1)) <;> simp [wtV,vc]
  rw [aj,x4,x7]
  cases hm_last:m0 (Fin.last (m+1))
  ·
   have hne:m0≠Function.update (fun _=>false) (Fin.last (m+1)) true:=fun h=>by
    have:=congrFun h (Fin.last (m+1));simp [hm_last] at this
   rw [y3 hne];simp [wtV]
  ·
   simp only [wtV,const_comp,zi]
   by_cases hrest:m0∘Fin.castSucc=fun _=>false
   ·
    have ai:m0=Function.update (fun _=>false) (Fin.last (m+1)) true:=by
     funext j
     by_cases hj:j=Fin.last (m+1)
     · subst hj;simp [hm_last]
     ·
      obtain ⟨k,rfl⟩:=Fin.exists_castSucc_eq.mpr hj
      simp only [_6 hj];exact congrFun hrest k
    rw [y2 ai,y2 hrest];have hp:(∏ j:Fin (m+1),wtA t (Fin.cases t (qb x' (qi*t)) j.castSucc)) =
      wtA t t*∏ i:Fin m,wtA t (x' i):=by
     rw [_h];simp only [Fin.castSucc_zero,_l];congr 1;refine _L rfl fun i _=>?_
     have:(i.succ.castSucc:Fin (m+2))=i.castSucc.succ:=rfl
     rw [this,_m,snocFun_castSucc]
    have al:wtC t (qi*t)=t^2*((q - qi)*qi):=by unfold wtC;ring
    simp only [_2,hp,al];ring
   ·
    have ai:m0≠Function.update (fun _=>false) (Fin.last (m+1)) true:=fun h=>hrest (by
     funext k;have:=congrFun h k.castSucc;simp [Fin.castSucc_ne_last] at this;exact this)
    rw [y3 ai,y3 hrest,x5]
 change (∑ m0:Fin (m+2)→Bool,
   qd 1 (m+2) (fun _=>t) (Fin.cases t (qb x' (qi*t)))
    (fun _=>false) (fun _=>false) (fun _=>true) m0 *
   qd m (m+2) x' (Fin.cases t (qb x' (qi*t))) (fun _=>false) m0 r'
    (Fin.cases false (qb (fun i=>!(r' i)) (decide (Odd (m+1)))))) +
  (∑ m0:Fin (m+2)→Bool,
   qd 1 (m+2) (fun _=>t) (Fin.cases t (qb x' (qi*t)))
    (fun _=>false) (fun _=>false) (fun _=>false) m0 *
   qd m (m+2) x' (Fin.cases t (qb x' (qi*t))) (fun _=>false) m0 r'
    (Fin.cases true (qb (fun i=>!(r' i)) (decide (Odd (m+1))))))=_
 rw [ah];simp only [ac,ite_mul,x5,y5,_F,↓reduceIte];ring
lemma wp (m:ℕ) (x':Fin m→qa) :
  qy (if Even m then 0 else 1) (if Even m then 2*m else 2*m - 1)
   (fun t=>zl m t x'):=by
 unfold zl;refine qG univ _ fun r' _=>wG ?_ ?_
 ·
  have ac:∀ t:qa,
    qd m (m+2) x' (Fin.cases t (qb x' (qi*t)))
     (fun _=>false) (Function.update (fun _=>false) (Fin.last (m+1)) true)
     r' (Fin.cases false (qb (fun i=>!(r' i)) (decide (Odd (m+1))))) =
    ∑ c0:Fin m→Bool,∑ cm:Fin m→Bool,
     qd m 1 x' (fun _=>t) (fun _=>false) (fun _=>false) c0 (fun _=>false) *
     qd m m x' x' c0 (fun _=>false) cm (fun i=>!(r' i)) *
     qd m 1 x' (fun _=>qi*t) cm (fun _=>true) r' (fun _=>decide (Odd (m+1))):=fun t=>by
   rw [qX];refine _E rfl fun c0 _=>?_
   conv_lhs=>arg 2;rw [qB]
   rw [_G];refine _E rfl fun cm _=>?_;have h1:Function.update (fun _:Fin (m+2)=>false) (Fin.last (m+1)) true 0=false:=by
    simp [Function.update,(Fin.last_pos (n:=m+1)).ne']
   have h2:(Function.update (fun _:Fin (m+2)=>false) (Fin.last (m+1)) true∘Fin.succ)∘Fin.castSucc =
     fun _=>false:=by
    funext i;simp only [_2,Function.update];have hne:(i.castSucc.succ:Fin (m+2))≠Fin.last (m+1):=by
     intro h;have:=_Z Fin.val h;simp at this;omega
    simp [hne]
   have h3:(Function.update (fun _:Fin (m+2)=>false) (Fin.last (m+1)) true∘Fin.succ) (Fin.last m)=true:=by
    simp only [_2]
    have:(Fin.last m).succ=Fin.last (m+1):=rfl
    rw [this,_7]
   have h4:qb x' (qi*t)∘Fin.castSucc=x':=by funext i;simp [qb]
   have h5:qb x' (qi*t) (Fin.last m)=qi*t:=by simp [qb]
   have h6:qb (fun i=>!(r' i)) (decide (Odd (m+1)))∘Fin.castSucc=fun i=>!(r' i):=by
    funext i;simp [qb]
   have h7:qb (fun i=>!(r' i)) (decide (Odd (m+1))) (Fin.last m)=decide (Odd (m+1)):=by
    simp [qb]
   have h8:(Fin.cases (motive:=fun _=>qa) t (qb x' (qi*t)))∘Fin.succ=qb x' (qi*t):=rfl;have h9:(Fin.cases (motive:=fun _=>Bool) false (qb (fun i=>!(r' i)) (decide (Odd (m+1)))))∘Fin.succ =
     qb (fun i=>!(r' i)) (decide (Odd (m+1))):=rfl
   simp only [_l,h1,h2,h3,h4,h5,h6,h7,h8,h9];ring
  simp_rw [ac,_G];refine qG univ _ fun c0 _=>qG univ _ fun cm _=>?_;have ab:=qW m x' false false (fun _=>false) c0;simp only [↓reduceIte] at ab;have ad:qy (if true=decide (Odd (m+1)) then 0 else 1)
    (if true=decide (Odd (m+1)) then m else m - 1)
    (fun t=>qd m 1 x' (fun _=>qi*t) cm (fun _=>true) r' (fun _=>decide (Odd (m+1)))):=by
   obtain ⟨P,hPdeg,hPeq⟩:=qW m x' true (decide (Odd (m+1))) cm r'
   refine ⟨P.comp (Polynomial.C (qi^2)*Polynomial.X) *
     Polynomial.C (qi^(if true=decide (Odd (m+1)) then 0 else 1)),?_,fun t=>?_⟩
   ·
    calc (P.comp (Polynomial.C (qi^2)*Polynomial.X) *
        Polynomial.C (qi^(if true=decide (Odd (m+1)) then 0 else 1))).natDegree
      ≤ (P.comp (Polynomial.C (qi^2)*Polynomial.X)).natDegree +
        (Polynomial.C (qi^(if true=decide (Odd (m+1)) then 0 else 1)):Polynomial qa).natDegree :=
       _z
     _ ≤ P.natDegree*(Polynomial.C (qi^2)*Polynomial.X).natDegree:=by
       rw [_B,x6];exact Polynomial.natDegree_comp_le
     _ ≤ P.natDegree*1:=by
       have h1:(Polynomial.C (qi^2)*Polynomial.X:Polynomial qa).natDegree ≤ 1:=by
        calc
         (Polynomial.C (qi^2)*Polynomial.X:Polynomial qa).natDegree
          ≤ (Polynomial.C (qi^2):Polynomial qa).natDegree+(Polynomial.X:Polynomial qa).natDegree :=
           _z
         _ = 1:=by simp
       exact Nat.mul_le_mul_left _ h1
     _ ≤ _:=by simpa using hPdeg
   ·
    rw [hPeq (qi*t)];simp only [_p,_v,_s,_t];rw [n9,n9];ring
  have aa:=qx (qL ((q - qi)*qi))
   (qx (qx ab (qL (qd m m x' x' c0 (fun _=>false) cm (fun i=>!(r' i))))) ad)
  by_cases hev:Even m
  ·
   have af:Odd (m+1):=hev.add_one;simp only [hev,af,decide_true,↓reduceIte,x6,x7] at aa ⊢;exact qP (by omega) aa
  ·
   have ae:¬ Odd (m+1):=fun h=>hev (by rcases h with ⟨k,hk⟩;exact ⟨k,by omega⟩)
   simp only [hev,ae,decide_false,Bool.true_eq_false,↓reduceIte,x6,x7] at aa ⊢;exact qP (by omega) aa
 ·
  have ac:∀ t:qa,
    qd m (m+2) x' (Fin.cases t (qb x' (qi*t)))
     (fun _=>false) (fun _=>false)
     r' (Fin.cases true (qb (fun i=>!(r' i)) (decide (Odd (m+1))))) =
    ∑ c0:Fin m→Bool,∑ cm:Fin m→Bool,
     qd m 1 x' (fun _=>t) (fun _=>false) (fun _=>false) c0 (fun _=>true) *
     qd m m x' x' c0 (fun _=>false) cm (fun i=>!(r' i)) *
     qd m 1 x' (fun _=>qi*t) cm (fun _=>false) r' (fun _=>decide (Odd (m+1))):=fun t=>by
   rw [qX];refine _E rfl fun c0 _=>?_
   conv_lhs=>arg 2;rw [qB]
   rw [_G];refine _E rfl fun cm _=>?_;have h4:qb x' (qi*t)∘Fin.castSucc=x':=by funext i;simp [qb]
   have h5:qb x' (qi*t) (Fin.last m)=qi*t:=by simp [qb]
   have h6:qb (fun i=>!(r' i)) (decide (Odd (m+1)))∘Fin.castSucc=fun i=>!(r' i):=by
    funext i;simp [qb]
   have h7:qb (fun i=>!(r' i)) (decide (Odd (m+1))) (Fin.last m)=decide (Odd (m+1)):=by
    simp [qb]
   have h8:(Fin.cases (motive:=fun _=>qa) t (qb x' (qi*t)))∘Fin.succ=qb x' (qi*t):=rfl;have h9:(Fin.cases (motive:=fun _=>Bool) true (qb (fun i=>!(r' i)) (decide (Odd (m+1)))))∘Fin.succ =
     qb (fun i=>!(r' i)) (decide (Odd (m+1))):=rfl
   simp only [_l,const_comp,h4,h5,h6,h7,h8,h9];ring
  simp_rw [ac,_G];refine qG univ _ fun c0 _=>qG univ _ fun cm _=>?_;have ab:=qW m x' false true (fun _=>false) c0;simp only [_a,↓reduceIte] at ab;have ad:qy (if false=decide (Odd (m+1)) then 0 else 1)
    (if false=decide (Odd (m+1)) then m else m - 1)
    (fun t=>qd m 1 x' (fun _=>qi*t) cm (fun _=>false) r' (fun _=>decide (Odd (m+1)))):=by
   obtain ⟨P,hPdeg,hPeq⟩:=qW m x' false (decide (Odd (m+1))) cm r'
   refine ⟨P.comp (Polynomial.C (qi^2)*Polynomial.X) *
     Polynomial.C (qi^(if false=decide (Odd (m+1)) then 0 else 1)),?_,fun t=>?_⟩
   ·
    calc (P.comp (Polynomial.C (qi^2)*Polynomial.X) *
        Polynomial.C (qi^(if false=decide (Odd (m+1)) then 0 else 1))).natDegree
      ≤ (P.comp (Polynomial.C (qi^2)*Polynomial.X)).natDegree +
        (Polynomial.C (qi^(if false=decide (Odd (m+1)) then 0 else 1)):Polynomial qa).natDegree :=
       _z
     _ ≤ P.natDegree*(Polynomial.C (qi^2)*Polynomial.X).natDegree:=by
       rw [_B,x6];exact Polynomial.natDegree_comp_le
     _ ≤ P.natDegree*1:=by
       have h1:(Polynomial.C (qi^2)*Polynomial.X:Polynomial qa).natDegree ≤ 1:=by
        calc
         (Polynomial.C (qi^2)*Polynomial.X:Polynomial qa).natDegree
          ≤ (Polynomial.C (qi^2):Polynomial qa).natDegree+(Polynomial.X:Polynomial qa).natDegree :=
           _z
         _ = 1:=by simp
       exact Nat.mul_le_mul_left _ h1
     _ ≤ _:=by simpa using hPdeg
   ·
    rw [hPeq (qi*t)];simp only [_p,_v,_s,_t];rw [n9,n9];ring
  have aa:=qx (qL (q - qi*qi^2))
   (qx (qx ab (qL (qd m m x' x' c0 (fun _=>false) cm (fun i=>!(r' i))))) ad)
  by_cases hev:Even m
  ·
   have af:Odd (m+1):=hev.add_one;simp only [hev,af,decide_true,_a,↓reduceIte,x6,x7] at aa ⊢
   rcases m with _ | m'
   ·
    have h0:∀ t,qd 0 1 x' (fun _=>t) (fun _=>false) (fun _=>false) c0 (fun _=>true)=0:=fun t=>by
     rw [zj];simp
    simp_rw [h0,x5,x4];exact zn 0 0
   · exact qP (by omega) (kh aa)
  ·
   have ae:¬ Odd (m+1):=fun h=>hev (by rcases h with ⟨k,hk⟩;exact ⟨k,by omega⟩)
   simp only [hev,ae,decide_false,↓reduceIte,x6,x7] at aa ⊢;exact qP (by omega) aa
lemma wE (n:ℕ) (x':Fin (2*n)→qa) :
  zl (2*n) 0 x' =
  qi^(2*n)*((q - qi)*qi)*(∏ i:Fin (2*n),wtB (x' i) 0)*qt (2*n) x' 0:=by
 unfold zl;have ae:decide (Odd (2*n+1))=true:=by simp [Odd]
 have aa:∀ r':Fin (2*n)→Bool,
   qd (2*n) (2*n+2) x' (Fin.cases 0 (qb x' (qi*0)))
    (fun _=>false) (fun _=>false) r' (Fin.cases true (qb (fun i=>!(r' i)) (decide (Odd (2*n+1)))))=0:=by
  intro r';rw [qX];refine _K fun c0 _=>?_;simp only [_l,z8,_a,false_and,↓reduceIte,x5]
 have ab:∀ r':Fin (2*n)→Bool,
   qd (2*n) (2*n+2) x' (Fin.cases 0 (qb x' (qi*0)))
    (fun _=>false) (Function.update (fun _=>false) (Fin.last (2*n+1)) true)
    r' (Fin.cases false (qb (fun i=>!(r' i)) (decide (Odd (2*n+1))))) =
   (∏ i:Fin (2*n),wtA (x' i) 0)*(-1)^n*(∏ i:Fin (2*n),x' i^2) *
    qd (2*n) (2*n) x' x' (fun _=>false) (fun _=>false) r' (fun i=>!(r' i)):=by
  intro r';rw [qX];have h1:Function.update (fun _:Fin (2*n+2)=>false) (Fin.last (2*n+1)) true 0=false:=by
   simp [Function.update,(Fin.last_pos (n:=2*n+1)).ne']
  simp only [_l,h1,zv,ite_mul,x5,y5,
   _F,↓reduceIte]
  rw [qB];have h2:(Function.update (fun _:Fin (2*n+2)=>false) (Fin.last (2*n+1)) true∘Fin.succ)∘Fin.castSucc =
    fun _=>false:=by
   funext i;simp only [_2,Function.update];have hne:(i.castSucc.succ:Fin (2*n+2))≠Fin.last (2*n+1):=by
    intro h;have:=_Z Fin.val h;simp at this;omega
   simp [hne]
  have h3:(Function.update (fun _:Fin (2*n+2)=>false) (Fin.last (2*n+1)) true∘Fin.succ) (Fin.last (2*n))=true:=by
   simp only [_2]
   have:(Fin.last (2*n)).succ=Fin.last (2*n+1):=rfl
   rw [this,_7]
  have h4:qb x' 0∘Fin.castSucc=x':=by funext i;simp [qb]
  have h5:qb x' 0 (Fin.last (2*n))=0:=by simp [qb]
  have h6:qb (fun i=>!(r' i)) (decide (Odd (2*n+1)))∘Fin.castSucc=fun i=>!(r' i):=by
   funext i;simp [qb]
  have h7:qb (fun i=>!(r' i)) (decide (Odd (2*n+1))) (Fin.last (2*n))=true:=by
   simp [qb,ae]
  have h8:(Fin.cases (motive:=fun _=>qa) 0 (qb x' 0))∘Fin.succ=qb x' 0:=rfl;have h9:(Fin.cases (motive:=fun _=>Bool) false (qb (fun i=>!(r' i)) (decide (Odd (2*n+1)))))∘Fin.succ =
    qb (fun i=>!(r' i)) (decide (Odd (2*n+1))):=rfl
  simp only [h2,h3,h4,h5,h6,h7,h8,h9,z8,true_and,mul_ite,x4,
   y5,_F,↓reduceIte]
  by_cases hz:qd (2*n) (2*n) x' x' (fun _=>false) (fun _=>false) r' (fun i=>!(r' i))=0
  · rw [hz,x5,x4,x4]
  ·
   have hbal:=kf (2*n) (2*n) x' x' (fun _=>false) r' (fun _=>false) (fun i=>!(r' i)) hz;have hL:qO (fun _:Fin (2*n)=>false)=0:=by unfold qO;simp
   have hB:qO (fun i:Fin (2*n)=>!(r' i))+qO r'=2*n:=by
    unfold qO
    have:univ.filter (fun i:Fin (2*n)=>(fun i=>!(r' i)) i=true) =
      univ.filter (fun i:Fin (2*n)=>¬ r' i=true):=by ext i;simp
    rw [this,add_comm];exact zG (fun i:Fin (2*n)=>r' i=true)
   have af:qO r'=n:=by omega
   rw [z9 n x' r' true af];ring
 simp_rw [aa,ab];simp only [x4,x6,← _G];have hZ:(∑ r':Fin (2*n)→Bool,
   qd (2*n) (2*n) x' x' (fun _=>false) (fun _=>false) r' (fun i=>!(r' i)))=qR (2*n) x':=rfl
 rw [hZ,ky];have ac:(∏ i:Fin (2*n),wtA (x' i) 0)=q^(2*n)*∏ i:Fin (2*n),x' i^2:=by
  simp_rw [wtA,zero_pow (by decide:2≠0),x4,sub_zero,
   _M,prod_const,_Q,_R]
 have ad:(∏ i:Fin (2*n),wtB (x' i) 0)=(-qi)^(2*n)*∏ i:Fin (2*n),x' i^2:=by
  simp_rw [wtB,zero_pow (by decide:2≠0),x4,zero_sub,← neg_mul,
   _M,prod_const,_Q,_R]
 have ag:q^(2*n)=qi^(2*n)*(-qi)^(2*n):=by
  rw [← n9,pow_mul,pow_mul];congr 1;apply qa.ext <;> simp [sq] <;> norm_num
 rw [ac,ad,ag];ring
lemma wO (m:ℕ)
  (hplus_cur:∀ x:Fin (m+2)→qa,
   qt (m+2) x (q*x 0) =
   q^(m+1)*wtA (x 0) (x 0)*wtC (x 0) (q*x 0) *
    (∏ i:Fin (m+1),wtA (x i.succ) (x 0)*wtB (x 0) (x i.succ)) *
    qt (m+1) (x∘Fin.succ) (x 0))
  (x':Fin (m+1)→qa)
  (hx_nz:∀ k:Fin (m+1),x' k≠0)
  (hx_sq_inj:Function.Injective (fun k:Fin (m+1)=>x' k^2))
  (k:Fin (m+1)) :
  zl (m+1) (qi*x' k) x'=0:=by
 let t0:=qi*x' k;have af:∀ t z:qa,
   qt (m+2) (Fin.cases t x') z =
   ∑ rc:(Fin (m+2)→Bool)×(Fin (m+2)→Bool),
    qd (m+2) (m+2) (Fin.cases t x') (Fin.cases t x')
     (fun _=>false) (fun _=>false) rc.2 (fun i=>!(rc.1 i)) *
    qd (m+2) 1 (Fin.cases t x') (fun _=>z) rc.2 (fun _=>false) rc.1
     (fun _=>decide (Odd (m+2))):=by
  intro t z;unfold qt;rw [_1];refine _E rfl fun r _=>?_;rw [qB];refine _E rfl fun c _=>?_;have h1:qb (Fin.cases (motive:=fun _=>qa) t x') z∘Fin.castSucc=Fin.cases t x':=by
   funext i;simp [qb,i.2]
  have h2:qb (Fin.cases (motive:=fun _=>qa) t x') z (Fin.last (m+2))=z:=by simp [qb]
  have h3:qb (fun i=>!(r i)) (decide (Odd (m+2)))∘Fin.castSucc=fun i=>!(r i):=by
   funext i;simp [qb,i.2]
  have h4:qb (fun i=>!(r i)) (decide (Odd (m+2))) (Fin.last (m+2))=decide (Odd (m+2)):=by
   simp [qb]
  simp only [h1,h2,h3,h4,const_comp]
 have ab:∀ t z:qa,
   qt (m+2) (Fin.cases t x') z =
   ∑ idx:(Fin (m+2)→Bool)×(Fin (m+2)→Bool)×Bool×Fin 3,
    (qd (m+2) (m+2) (Fin.cases t x') (Fin.cases t x')
     (fun _=>false) (fun _=>false) idx.2.1 (fun i=>!(idx.1 i)) *
     (if idx.2.2.2=0 then
      (if idx.2.1 0=false∧idx.1 0=false∧idx.2.2.1=false then q*t^2
       else if idx.2.1 0=true∧idx.1 0=true∧idx.2.2.1=false then -qi*t^2 else 0)
      else if idx.2.2.2=1 then
      (if idx.2.1 0=false∧idx.1 0=false∧idx.2.2.1=false then -qi
       else if idx.2.1 0=true∧idx.1 0=true∧idx.2.2.1=false then q else 0)
      else
      (if idx.2.1 0=false∧idx.1 0=true∧idx.2.2.1=true then (q - qi)*t else 0))) *
    ((if idx.2.2.2=0 then (1:qa) else if idx.2.2.2=1 then z^2 else z) *
     qd (m+1) 1 x' (fun _=>z) (idx.2.1∘Fin.succ) (fun _=>idx.2.2.1)
     (idx.1∘Fin.succ) (fun _=>decide (Odd (m+2)))):=by
  intro t z;rw [af]
  conv_lhs=>rw [_1]
  conv_rhs=>rw [_1]
  refine _E rfl fun r _=>?_
  conv_rhs=>rw [_1]
  refine _E rfl fun c _=>?_
  conv_rhs=>rw [_1]
  conv_lhs=>arg 2;rw [qv]
  rw [_G];let e1:(Fin 1→Bool) ≃ Bool :=
   {toFun:=fun f=>f 0,invFun:=fun b _=>b
    left_inv:=fun f=>by funext i;fin_cases i;rfl
    right_inv:=fun _=>rfl }
  rw [← e1.symm.sum_comp];refine _E rfl fun b0 _=>?_;have he1:e1.symm b0=fun _=>b0:=rfl;rw [he1,q8,_l,Fin.sum_univ_three];have hcs:(Fin.cases (motive:=fun _=>qa) t x')∘Fin.succ=x':=rfl;rw [hcs];simp only [Fin.reduceEq,↓reduceIte];have ah:wtV t z (c 0) false (r 0) b0 =
    (if c 0=false∧r 0=false∧b0=false then q*t^2
     else if c 0=true∧r 0=true∧b0=false then -qi*t^2 else 0)*1 +
    (if c 0=false∧r 0=false∧b0=false then -qi
     else if c 0=true∧r 0=true∧b0=false then q else 0)*z^2 +
    (if c 0=false∧r 0=true∧b0=true then (q - qi)*t else 0)*z:=by
   cases c 0 <;> cases r 0 <;> cases b0 <;> simp [wtV,wtA,wtB,wtC] <;> ring
  rw [ah];ring
 have al:∀ idx:(Fin (m+2)→Bool)×(Fin (m+2)→Bool)×Bool×Fin 3,
   ∃ p:Polynomial qa,∀ t,
    qd (m+2) (m+2) (Fin.cases t x') (Fin.cases t x')
     (fun _=>false) (fun _=>false) idx.2.1 (fun i=>!(idx.1 i)) *
     (if idx.2.2.2=0 then
      (if idx.2.1 0=false∧idx.1 0=false∧idx.2.2.1=false then q*t^2
       else if idx.2.1 0=true∧idx.1 0=true∧idx.2.2.1=false then -qi*t^2 else 0)
      else if idx.2.2.2=1 then
      (if idx.2.1 0=false∧idx.1 0=false∧idx.2.2.1=false then -qi
       else if idx.2.1 0=true∧idx.1 0=true∧idx.2.2.1=false then q else 0)
      else
      (if idx.2.1 0=false∧idx.1 0=true∧idx.2.2.1=true then (q - qi)*t else 0))=p.eval t:=by
  intro idx;refine qu (qC _ _ (fun i=>Fin.cases qZ (fun _=>qe _) i)
   (fun j=>Fin.cases qZ (fun _=>qe _) j) _ _ _ _) ?_
  split_ifs
  · exact qu (qe _) (q2 2 qZ)
  · exact qu (qe _) (q2 2 qZ)
  · exact qe _
  · exact qe _
  · exact qe _
  · exact qe _
  · exact qu (qe _) qZ
  · exact qe _
 have am:∀ idx:(Fin (m+2)→Bool)×(Fin (m+2)→Bool)×Bool×Fin 3,
   ∃ p:Polynomial qa,∀ z,
    (if idx.2.2.2=0 then (1:qa) else if idx.2.2.2=1 then z^2 else z) *
    qd (m+1) 1 x' (fun _=>z) (idx.2.1∘Fin.succ) (fun _=>idx.2.2.1)
     (idx.1∘Fin.succ) (fun _=>decide (Odd (m+2)))=p.eval z:=by
  intro idx;have hZ:∃ p:Polynomial qa,∀ z,
    qd (m+1) 1 x' (fun _=>z) (idx.2.1∘Fin.succ) (fun _=>idx.2.2.1)
     (idx.1∘Fin.succ) (fun _=>decide (Odd (m+2)))=p.eval z :=
   qC _ _ (fun i=>qe (x' i)) (fun _=>qZ) _ _ _ _
  have hA:∃ p:Polynomial qa,∀ z,
    (if idx.2.2.2=0 then (1:qa) else if idx.2.2.2=1 then z^2 else z)=p.eval z:=by
   split_ifs
   · exact qe _
   · exact q2 2 qZ
   · exact qZ
  exact qu hA hZ
 choose pf hpf using al
 choose pg hpg using am
 have an:qi*t0=-q*x' k:=by
  dsimp only [t0];have h1:qi*qi=-q:=by apply qa.ext <;> simp [sq] <;> norm_num
  linear_combination x' k*h1
 have ao:∃ Q1:Polynomial qa,∀ t,
   (∑ idx,(pf idx).eval t*(pg idx).eval (qi*t0))=(t - t0)^2*Q1.eval t:=by
  let σk:Equiv.Perm (Fin (m+2)):=Equiv.swap 0 k.succ;have ap:∀ t:qa,wtA t (x' k)*wtB (x' k) t=(t - t0)^2*(q^2*(t+t0)^2):=fun t=>by
   unfold wtA wtB;dsimp only [t0];have ha:q*t^2 - qi*x' k^2=q*(t - qi*x' k)*(t+qi*x' k):=by
    have hq:q*qi^2=qi:=by apply qa.ext <;> simp [sq] <;> norm_num
    linear_combination x' k^2*hq
   rw [ha];ring
  have ac:∃ P:Polynomial qa,∀ t:qa,
    (if Odd (m+2) then (-1:qa) else 1) *
    (q^(m+1)*wtA (x' k) (x' k)*wtC (x' k) (q*x' k) *
     (∏ i∈univ.erase k,wtA ((Fin.cases t x'∘σk) i.succ) (x' k) *
      wtB (x' k) ((Fin.cases t x'∘σk) i.succ)) *
     qt (m+1) (Fin.cases t x'∘σk∘Fin.succ) (x' k)) *
    (q^2*(t+t0)^2)=P.eval t:=by
   refine qu (qu (qe _) (qu (qu (qe _) ?_) ?_)) ?_
   ·
    refine zJ _ _ fun i _=>qu ?_ ?_
    ·
     unfold wtA;refine q1 (qu (qe _) (q2 2 ?_)) (qe _);exact Fin.cases (motive:=fun j=>∃ p:Polynomial qa,∀ t:qa,(Fin.cases t x' j)=p.eval t)
      qZ (fun l=>qe (x' l)) (σk i.succ)
    ·
     unfold wtB;refine q1 (qu (qe _) (q2 2 ?_)) (qe _);exact Fin.cases (motive:=fun j=>∃ p:Polynomial qa,∀ t:qa,(Fin.cases t x' j)=p.eval t)
      qZ (fun l=>qe (x' l)) (σk i.succ)
   ·
    unfold qt;refine qK univ _ fun r _ =>
     qC _ _
      (fun i=>Fin.cases (motive:=fun j=>∃ p:Polynomial qa,∀ t:qa,(Fin.cases t x' j)=p.eval t)
       qZ (fun l=>qe (x' l)) (σk i.succ))
      (fun j=>by
       dsimp only [qb];split_ifs with h
       ·
        exact Fin.cases (motive:=fun a=>∃ p:Polynomial qa,∀ t:qa,(Fin.cases t x' a)=p.eval t)
         qZ (fun l=>qe (x' l)) (σk (⟨j.1,h⟩:Fin (m+1)).succ)
       · exact qe (x' k)) _ _ _ _
   · exact qu (qe _) (q2 2 (kA qZ (qe _)))
  rcases ac with ⟨Q1,hQ1⟩
  refine ⟨Q1,fun t=>?_⟩;rw [← hQ1 t];have aa:(∑ idx,(pf idx).eval t*(pg idx).eval (qi*t0)) =
    qt (m+2) (Fin.cases t x') (qi*t0):=by
   rw [ab];refine _E rfl fun idx _=>by rw [hpf,hpg]
  rw [aa,an,neg_mul,vo,← zw (m+2) σk];have hy0:(Fin.cases (motive:=fun _=>qa) t x'∘σk) 0=x' k:=by simp [σk]
  rw [← hy0,hplus_cur,hy0];rw [← mul_prod_erase univ _ (_F k)];have hyk:(Fin.cases (motive:=fun _=>qa) t x'∘σk) k.succ=t:=by simp [σk]
  have ai:((Fin.cases (motive:=fun _=>qa) t x')∘σk)∘Fin.succ =
    (Fin.cases (motive:=fun _=>qa) t x')∘σk∘Fin.succ:=rfl
  rw [hyk,ap,ai];ring
 have aq:∃ Q2:Polynomial qa,∀ z,
   (∑ idx,(pf idx).eval t0*(pg idx).eval z)=(z - qi*t0)^2*Q2.eval z:=by
  let σ1:Equiv.Perm (Fin (m+2)):=Equiv.swap 1 k.succ;let y:=Fin.cases (motive:=fun _=>qa) t0 x'∘σ1;have hy0:y 0=t0:=by
   simp only [y,_2,σ1];have h01:(0:Fin (m+2))≠1:=fun h=>by
    have:=_Z Fin.val h;simp [Nat.mod_eq_of_lt (show 1 < m+2 by omega)] at this
   rw [_3 h01 (Fin.succ_ne_zero k).symm];simp
  have hy1:y 1=x' k:=by simp [y,σ1]
  have au:y 0=qi*y 1:=by rw [hy0,hy1]
  have ar:∀ z:qa,wtB t0 z*wtA (x' k) z=(z - qi*t0)^2*(q*(-qi)*(z+qi*t0)^2):=fun z=>by
   unfold wtB wtA;dsimp only [t0];have hb:q*z^2 - qi*(qi*x' k)^2=q*(z - qi*(qi*x' k))*(z+qi*(qi*x' k)):=by
    have h1:q*qi^2*qi^2=qi*qi^2:=by apply qa.ext <;> simp [sq] <;> norm_num
    linear_combination x' k^2*h1
   have ha:q*x' k^2 - qi*z^2=-qi*(z - qi*(qi*x' k))*(z+qi*(qi*x' k)):=by
    have h1:-qi*qi^2*qi^2=-q:=by apply qa.ext <;> simp [sq] <;> norm_num
    linear_combination x' k^2*h1
   rw [hb,ha];ring
  have aj:∃ P:Polynomial qa,∀ z:qa,
    wtA (y 0) (y 0)*wtA (y 1) (y 0)*wtC (y 0) (y 1)*wtB (y 1) (y 1) *
     (∏ i:Fin m,wtA (y i.succ.succ) (y 0)*wtB (y 0) (y i.succ.succ) *
      wtB (y i.succ.succ) (y 1)*wtA (y 1) (y i.succ.succ)) *
     qt m (y∘Fin.succ∘Fin.succ) z *
     (q*(-qi)*(z+qi*t0)^2)=P.eval z:=by
   refine qu (qu (qe _) ?_) (qu (qe _) (q2 2 (kA qZ (qe _))));unfold qt;refine qK univ _ fun r _ =>
    qC _ _ (fun i=>qe ((y∘Fin.succ∘Fin.succ) i))
     (fun j=>by dsimp only [qb];split_ifs with h <;> [exact qe ((y∘Fin.succ∘Fin.succ) ⟨j.1,h⟩);exact qZ]) _ _ _ _
  rcases aj with ⟨Q2,hQ2⟩
  refine ⟨Q2,fun z=>?_⟩;rw [← hQ2 z];have aa:(∑ idx,(pf idx).eval t0*(pg idx).eval z) =
    qt (m+2) (Fin.cases t0 x') z:=by
   rw [ab];refine _E rfl fun idx _=>by rw [hpf,hpg]
  rw [aa,← zw (m+2) σ1];change qt (m+2) y z=_;rw [km m y z au,hy0,hy1];linear_combination (wtA t0 t0*wtA (x' k) t0*wtC t0 (x' k)*wtB (x' k) (x' k) *
   (∏ i:Fin m,wtA (y i.succ.succ) t0*wtB t0 (y i.succ.succ) *
    wtB (y i.succ.succ) (x' k)*wtA (x' k) (y i.succ.succ)) *
   qt m (y∘Fin.succ∘Fin.succ) z)*ar z
 have ae:∃ Gd:Polynomial qa,∀ t:qa,
   q*(t+t0)*(wtA t t*∏ i∈univ.erase k,wtA t (x' i))*t^2 *
    zl (m+1) t x'=Gd.eval t:=by
  refine qu (qu (qu (qu (qe _) (kA qZ (qe _)))
   (qu ?_ ?_)) (q2 2 qZ)) ?_
  ·
   unfold wtA;exact q1 (qu (qe _) (q2 2 qZ))
    (qu (qe _) (q2 2 qZ))
  ·
   refine zJ _ _ fun i _=>?_;unfold wtA;exact q1 (qu (qe _) (q2 2 qZ)) (qe _)
  ·
   unfold zl;refine qK univ _ fun r' _=>kA (qu (qe _) ?_) (qu (qe _) ?_)
   ·
    exact qC _ _ (fun i=>qe (x' i))
     (fun j=>Fin.cases qZ (fun l=>by
      simp only [_m,qb];split_ifs with h <;> [exact qe (x' ⟨l.1,h⟩);exact qu (qe qi) qZ]) j) _ _ _ _
   ·
    exact qC _ _ (fun i=>qe (x' i))
     (fun j=>Fin.cases qZ (fun l=>by
      simp only [_m,qb];split_ifs with h <;> [exact qe (x' ⟨l.1,h⟩);exact qu (qe qi) qZ]) j) _ _ _ _
 rcases ao with ⟨Q1,hQ1⟩
 rcases aq with ⟨Q2,hQ2⟩
 rcases ae with ⟨Gd,hGd⟩
 have h3:∀ t,(∑ idx,(pf idx).eval t*(pg idx).eval (qi*t))=(t - t0)*Gd.eval t:=by
  intro t;rw [← hGd t];have aa:(∑ idx,(pf idx).eval t*(pg idx).eval (qi*t)) =
    qt (m+2) (Fin.cases t x') (qi*t):=by
   rw [ab];refine _E rfl fun idx _=>by rw [hpf,hpg]
  rw [aa,zS,← mul_prod_erase univ _ (_F k)];have ag:wtA t (x' k)=q*(t - t0)*(t+t0):=by
   unfold wtA;dsimp only [t0];have hq:q*qi^2=qi:=by apply qa.ext <;> simp [sq] <;> norm_num
   linear_combination x' k^2*hq
  rw [ag];ring
 have as:=vb univ pf pg t0 qi Q1 Q2 Gd hQ1 hQ2 h3;rw [← hGd t0] at as;have ak:q*(t0+t0)*(wtA t0 t0*∏ i∈univ.erase k,wtA t0 (x' i))*t0^2≠0:=by
  have ad:t0≠0:=n4 qS (hx_nz k);refine n4 (n4 (n4 qT ?_) (n4 ?_ ?_)) (n3 2 ad)
  ·
   have av:(2:qa)≠0:=by simpa using qU 1
   have:t0+t0=2*t0:=by ring
   rw [this];exact n4 av ad
  ·
   unfold wtA
   have:q*t0^2 - qi*t0^2=(q - qi)*t0^2:=by ring
   rw [this];exact n4 zx (n3 2 ad)
  ·
   rw [prod_ne_zero_iff];intro i hi h0;have hik:i≠k:=ne_of_mem_erase hi;unfold wtA at h0;have h1:q*t0^2=qi*x' i^2:=n6.mp h0;dsimp only [t0] at h1;rw [n9] at h1;have hq:q*qi^2=qi:=by apply qa.ext <;> simp [sq] <;> norm_num
   have h2:qi*x' k^2=qi*x' i^2:=by linear_combination h1 - x' k^2*hq
   exact hik (hx_sq_inj (mul_left_cancel₀ qS h2).symm)
 exact mul_left_cancel₀ ak (by rw [x4];exact as)
lemma kY (m:ℕ)
  (ih_plus:∀ x:Fin (m+1)→qa,
   qt (m+1) x (q*x 0) =
   q^m*wtA (x 0) (x 0)*wtC (x 0) (q*x 0) *
    (∏ i:Fin m,wtA (x i.succ) (x 0)*wtB (x 0) (x i.succ)) *
    qt m (x∘Fin.succ) (x 0))
  (hplus_cur:∀ x:Fin (m+2)→qa,
   qt (m+2) x (q*x 0) =
   q^(m+1)*wtA (x 0) (x 0)*wtC (x 0) (q*x 0) *
    (∏ i:Fin (m+1),wtA (x i.succ) (x 0)*wtB (x 0) (x i.succ)) *
    qt (m+1) (x∘Fin.succ) (x 0)) :
  ∀ x:Fin (m+2)→qa,
   qt (m+2) x (qi*x 0) =
   qi^(m+1)*wtA (x 0) (x 0)*wtC (x 0) (qi*x 0) *
    (∏ i:Fin (m+1),wtB (x i.succ) (x 0)*wtA (x 0) (x i.succ)) *
    qt (m+1) (x∘Fin.succ) (x 0):=by
 intro x;have av:x=Fin.cases (x 0) (x∘Fin.succ):=by funext i;refine Fin.cases rfl (fun j=>rfl) i
 conv_lhs=>rw [av];simp only [_l]
 rw [zS];have aw:qi^(m+1)*wtA (x 0) (x 0)*wtC (x 0) (qi*x 0) *
   (∏ i:Fin (m+1),wtB (x i.succ) (x 0)*wtA (x 0) (x i.succ)) *
   qt (m+1) (x∘Fin.succ) (x 0) =
   (wtA (x 0) (x 0)*∏ i:Fin (m+1),wtA (x 0) (x i.succ))*x 0^2 *
   (qi^(m+1)*((q - qi)*qi)*(∏ i:Fin (m+1),wtB (x i.succ) (x 0)) *
    qt (m+1) (x∘Fin.succ) (x 0)):=by
  simp only [_M,wtC];ring
 rw [aw];congr 1;rw [← n6];let G:qa→(Fin (m+1)→qa)→qa:=fun t x' =>
  zl (m+1) t x' -
  qi^(m+1)*((q - qi)*qi)*(∏ i:Fin (m+1),wtB (x' i) t)*qt (m+1) x' t
 change G (x 0) (x∘Fin.succ)=0;apply qN (G (x 0))
 ·
  intro x' idx;unfold G zl;refine q1 ?_ (qu (qu (qe _) ?_) ?_)
  ·
   refine qK univ _ fun r' _=>kA (qu (qe _) ?_) (qu (qe _) ?_)
   ·
    exact qC _ _ (fun i=>qm x' idx i)
     (fun j=>Fin.cases (qe _) (fun k=>by
      simp only [_m,qb];split_ifs <;> [exact qm x' idx _;exact qe _]) j) _ _ _ _
   ·
    exact qC _ _ (fun i=>qm x' idx i)
     (fun j=>Fin.cases (qe _) (fun k=>by
      simp only [_m,qb];split_ifs <;> [exact qm x' idx _;exact qe _]) j) _ _ _ _
  ·
   refine zJ univ _ fun i _=>?_;unfold wtB;exact q1 (qe _) (qu (qe _) (q2 2 (qm x' idx i)))
  ·
   unfold qt;refine qK univ _ fun r _ =>
    qC _ _ (fun i=>qm x' idx i)
     (fun j=>by dsimp only [qb];split_ifs <;> [exact qm x' idx _;exact qe _]) _ _ _ _
 ·
  intro f hf;let x':Fin (m+1)→qa:=fun k=>((f k+1:ℕ):qa);have af:∀ k:Fin (m+1),x' k≠0:=fun k=>qU _;have aa:Function.Injective (fun k:Fin (m+1)=>x' k^2):=fun a b h=>hf (by
   have hq:(((f a+1)^2:ℕ):qa)=(((f b+1)^2:ℕ):qa):=by
    rw [Nat.cast_pow,Nat.cast_pow];exact h
   have hnat:(f a+1)^2=(f b+1)^2:=Nat.cast_injective hq
   nlinarith)
  have ab:∀ a b:Fin (m+1),q^2*x' a^2≠qi^2*x' b^2:=fun a b =>
   qk (f a) (f b)
  have ad:qy (if Even (m+1) then 0 else 1)
    (if Even (m+1) then 2*(m+1) else 2*(m+1) - 1) (fun t=>G t x'):=by
   unfold G;refine zB (wp (m+1) x') ?_;have hB:qy 0 (m+1) (fun t=>∏ i:Fin (m+1),wtB (x' i) t):=by
    simpa using wD univ (fun i t=>wtB (x' i) t) (fun i _=>wI (x' i))
   have hZ:qy (if Even (m+1) then 0 else 1)
     (if Even (m+1) then m+1 else m) (fun t=>qt (m+1) x' t):=by
    unfold qt;refine qG univ _ fun r _=>?_;have hst:∀ t,qd (m+1) (m+2) x' (qb x' t) (fun _=>false) (fun _=>false)
      r (qb (fun i=>!(r i)) (decide (Odd (m+1)))) =
      ∑ c:Fin (m+1)→Bool,
       qd (m+1) (m+1) x' x' (fun _=>false) (fun _=>false) c (fun i=>!(r i)) *
       qd (m+1) 1 x' (fun _=>t) c (fun _=>false) r (fun _=>decide (Odd (m+1))):=fun t=>by
     rw [qB];refine _E rfl fun c _=>?_;have h1:qb x' t∘Fin.castSucc=x':=by funext i;simp [qb,i.2]
     have h2:qb x' t (Fin.last (m+1))=t:=by simp [qb]
     have h3:qb (fun i=>!(r i)) (decide (Odd (m+1)))∘Fin.castSucc=fun i=>!(r i):=by
      funext i;simp [qb,i.2]
     have h4:qb (fun i=>!(r i)) (decide (Odd (m+1))) (Fin.last (m+1))=decide (Odd (m+1)):=by
      simp [qb]
     simp only [h1,h2,h3,h4,const_comp]
    simp_rw [hst];refine qG univ _ fun c _=>?_;have aE:=qW (m+1) x' false (decide (Odd (m+1))) c r;have ag:=qx (qL (qd (m+1) (m+1) x' x' (fun _=>false) (fun _=>false) c (fun i=>!(r i)))) aE
    by_cases hev:Even (m+1)
    ·
     have ax:¬ Odd (m+1):=Nat.not_odd_iff_even.mpr hev;simp only [hev,ax,decide_false,↓reduceIte,x7] at ag ⊢;exact ag
    ·
     have aF:Odd (m+1):=Nat.not_even_iff_odd.mp hev;simp only [hev,aF,decide_true,_a,↓reduceIte,x7,Nat.add_sub_cancel] at ag ⊢;exact ag
   have ag:=qx (qx (qL (qi^(m+1)*((q - qi)*qi))) hB) hZ
   by_cases hev:Even (m+1) <;> simp only [hev,↓reduceIte,x7] at ag ⊢
   · exact qP (by omega) ag
   · exact qP (by omega) ag
  have aG:∀ k:Fin (m+1),G (q*x' k) x'=0:=by
   intro k;have ak:(wtA (q*x' k) (q*x' k)*∏ i:Fin (m+1),wtA (q*x' k) (x' i))*(q*x' k)^2≠0:=by
    refine n4 (n4 ?_ ?_) (n3 2 (n4 qT (af k)))
    ·
     unfold wtA;have h1:q*(q*x' k)^2 - qi*(q*x' k)^2=(q - qi)*(q*x' k)^2:=by ring
     rw [h1];exact n4 zx (n3 2 (n4 qT (af k)))
    ·
     rw [prod_ne_zero_iff];intro i _ h0;unfold wtA at h0;have h1:q*(q*x' k)^2=qi*x' i^2:=n6.mp h0;rw [n9] at h1;have h2:qi^2*x' k^2=x' i^2:=by
      have hq4:q*(q*q^2)=qi^2:=by apply qa.ext <;> simp [sq] <;> norm_num
      have aH:q*qi=1:=q5;have h3:q*(q*(q^2*x' k^2))=q*(qi*x' i^2):=_Z (q*·) h1;linear_combination h3 - x' k^2*hq4+x' i^2*aH
     have him:=_Z qa.im h2;have ap:(x' k^2).re=((f k+1:ℕ):ℚ)^2:=by
      simp only [x',sq,qa.mul_re,qa.natCast_re,qa.natCast_im];ring
     have aq:(x' k^2).im=0:=by
      simp only [x',sq,qa.mul_im,qa.natCast_re,qa.natCast_im];ring
     have ar:(x' i^2).im=0:=by
      simp only [x',sq,qa.mul_im,qa.natCast_re,qa.natCast_im];ring
     have al:(qi^2).re=0:=by simp [sq]
     have am:(qi^2).im=1:=by simp [sq]
     simp only [qa.mul_im,al,am,ap,aq,ar] at him;have hpos:(0:ℚ) < ((f k+1:ℕ):ℚ):=by positivity
     nlinarith
   apply mul_left_cancel₀ ak;rw [x4];have an:(wtA (q*x' k) (q*x' k)*∏ i:Fin (m+1),wtA (q*x' k) (x' i))*(q*x' k)^2 *
     G (q*x' k) x' =
     qt (m+2) (Fin.cases (q*x' k) x') (qi*(q*x' k)) -
     qi^(m+1)*wtA (q*x' k) (q*x' k)*wtC (q*x' k) (qi*(q*x' k)) *
      (∏ i:Fin (m+1),wtB (x' i) (q*x' k)*wtA (q*x' k) (x' i)) *
      qt (m+1) x' (q*x' k):=by
    rw [zS];unfold G;simp only [_M,wtC];ring
   rw [an,n6];let σ0:Equiv.Perm (Fin (m+1)):=Equiv.swap 0 k;let y':=x'∘σ0;let σ1:Equiv.Perm (Fin (m+2)):=Equiv.swap 1 k.succ*Equiv.swap 0 1;have ao:Fin.cases (motive:=fun _=>qa) (q*x' k) x'∘σ1 =
     Fin.cases (y' 0) (Fin.cases (q*y' 0) (y'∘Fin.succ)):=by
    funext i;refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun l=>?_) j) i
    ·
     simp only [_2,σ1,y',σ0,Equiv.Perm.mul_apply,_4,_l]
     simp
    ·
     simp only [_2,σ1,y',σ0,Equiv.Perm.mul_apply,_n,
      _5]
     have h01:(0:Fin (m+2))≠1:=fun h=>by
      have:=_Z Fin.val h;simp [Nat.mod_eq_of_lt (show 1 < m+2 by omega)] at this
     rw [_3 h01 (Fin.succ_ne_zero k).symm];simp only [_l,_4];rfl
    ·
     simp only [_2,σ1,y',σ0,Equiv.Perm.mul_apply,_m];have aI:l.succ.succ≠(0:Fin (m+2)):=Fin.succ_ne_zero _;have ay:l.succ.succ≠(1:Fin (m+2)):=fun h=>Fin.succ_ne_zero l (m5 _ h);rw [_3 aI ay]
     by_cases hlk:l.succ=k
     · rw [hlk,_5,_5];rfl
     ·
      rw [_3 ay (fun h=>hlk (m5 _ h)),
        _3 (Fin.succ_ne_zero l) hlk];simp
   have hy0:y' 0=x' k:=by simp [y',σ0]
   rw [← zw (m+2) σ1,ao,← zw (m+1) σ0,← hy0];have aJ:(Fin.cases (motive:=fun _=>qa) (y' 0) (Fin.cases (q*y' 0) (y'∘Fin.succ))) 0 =
     qi*(Fin.cases (motive:=fun _=>qa) (y' 0) (Fin.cases (q*y' 0) (y'∘Fin.succ))) 1:=by
    simp only [_l];have h1:(Fin.cases (motive:=fun _=>qa) (y' 0) (Fin.cases (q*y' 0) (y'∘Fin.succ))) 1=q*y' 0:=rfl;rw [h1];linear_combination -y' 0*q5
   have aK:qi*(q*y' 0)=y' 0:=by linear_combination y' 0*q5
   rw [km m _ _ aJ,ih_plus y',aK];have az:(Fin.cases (motive:=fun _=>qa) (y' 0) (Fin.cases (q*y' 0) (y'∘Fin.succ)))∘Fin.succ∘Fin.succ =
     y'∘Fin.succ:=rfl
   have ai:(∏ i:Fin (m+1),wtB (x' i) (q*y' 0)*wtA (q*y' 0) (x' i)) =
     (wtB (y' 0) (q*y' 0)*wtA (q*y' 0) (y' 0)) *
     ∏ i:Fin m,wtB (y' i.succ) (q*y' 0)*wtA (q*y' 0) (y' i.succ):=by
    rw [← Equiv.prod_comp σ0 (fun i=>wtB (x' i) (q*y' 0)*wtA (q*y' 0) (x' i)),_h];rfl
   rw [az,ai];simp only [_l,_m,_2,_M];have h1:(Fin.cases (motive:=fun _=>qa) (y' 0) (Fin.cases (q*y' 0) (y'∘Fin.succ))) 1=q*y' 0:=rfl;rw [h1];have aA:qi^(m+1)*q^m=qi:=by
    rw [p0,mul_assoc,mul_comm qi (q^m),← mul_assoc,← n9,mul_comm qi q,q5,one_pow,x9]
   have as:wtA (y' 0) (y' 0)*wtA (q*y' 0) (y' 0)*wtC (y' 0) (q*y' 0)*wtB (q*y' 0) (q*y' 0) *
     wtB (y' 0) (y' 0)*wtA (q*y' 0) (y' 0) =
     qi*wtA (q*y' 0) (q*y' 0)*wtC (q*y' 0) (y' 0) *
      (wtB (y' 0) (q*y' 0)*wtA (q*y' 0) (y' 0))*wtA (y' 0) (y' 0)*wtC (y' 0) (q*y' 0):=by
    have hc1:wtA 1 1*wtA q 1*wtC 1 q*wtB q q*wtB 1 1*wtA q 1 =
      qi*wtA q q*wtC q 1*(wtB 1 q*wtA q 1)*wtA 1 1*wtC 1 q:=by
     unfold wtA wtB wtC;apply qa.ext <;> simp [sq] <;> norm_num
    unfold wtA wtB wtC at hc1 ⊢;linear_combination y' 0^12*hc1
   linear_combination -(wtA (q*y' 0) (q*y' 0)*wtC (q*y' 0) (y' 0) *
    (wtB (y' 0) (q*y' 0)*wtA (q*y' 0) (y' 0))*wtA (y' 0) (y' 0)*wtC (y' 0) (q*y' 0) *
    (∏ x:Fin m,wtA (y' x.succ) (y' 0))*(∏ x:Fin m,wtB (y' 0) (y' x.succ)) *
    (∏ x:Fin m,wtB (y' x.succ) (q*y' 0))*(∏ x:Fin m,wtA (q*y' 0) (y' x.succ)) *
    qt m (y'∘Fin.succ) (y' 0))*aA +
    ((∏ x:Fin m,wtA (y' x.succ) (y' 0))*(∏ x:Fin m,wtB (y' 0) (y' x.succ)) *
    (∏ x:Fin m,wtB (y' x.succ) (q*y' 0))*(∏ x:Fin m,wtA (q*y' 0) (y' x.succ)) *
    qt m (y'∘Fin.succ) (y' 0))*as
  have aB:∀ k:Fin (m+1),G (qi*x' k) x'=0:=by
   intro k;unfold G;have hR0:(∏ i:Fin (m+1),wtB (x' i) (qi*x' k))=0 :=
    prod_eq_zero (_F k) (vc (x' k))
   rw [hR0,x4,x5,sub_zero];exact wO m hplus_cur x' af aa k
  let S1:=univ.image (fun k:Fin (m+1)=>qi*x' k);let S2:=univ.image (fun k:Fin (m+1)=>q*x' k);have aC:Function.Injective (fun k:Fin (m+1)=>qi*x' k):=fun a b h =>
   aa (by dsimp only;rw [mul_left_cancel₀ qS h])
  have aD:Function.Injective (fun k:Fin (m+1)=>q*x' k):=fun a b h =>
   aa (by dsimp only;rw [mul_left_cancel₀ qT h])
  have aL:Disjoint S1 S2:=by
   rw [y9];intro a ha1 ha2
   rcases _J.mp ha1 with ⟨i,_,rfl⟩
   rcases _J.mp ha2 with ⟨j,_,heq⟩
   have h:=_Z (fun z=>z^2) heq;rw [n9,n9] at h;exact ab j i h
  have aj:(S1∪S2).card=2*(m+1):=by
   rw [y8 aL];simp only [S1,S2,y7 _ aC,y7 _ aD,
    _Q,_R];omega
  have ac:∀ a∈S1∪S2,a≠0:=by
   intro a ha;rcases y4.mp ha with h1 | h2
   · rcases _J.mp h1 with ⟨k,_,rfl⟩;exact n4 qS (af k)
   · rcases _J.mp h2 with ⟨k,_,rfl⟩;exact n4 qT (af k)
  have ah:Set.InjOn (fun a:qa=>a^2) ↑(S1∪S2):=by
   intro a ha b hb hsq;dsimp only at hsq
   rcases y4.mp ha with ha1 | ha2 <;> rcases y4.mp hb with hb1 | hb2
   ·
    rcases _J.mp ha1 with ⟨i,_,rfl⟩;rcases _J.mp hb1 with ⟨j,_,rfl⟩
    rw [n9,n9] at hsq;rw [aa (mul_left_cancel₀ (n3 2 qS) hsq)]
   ·
    rcases _J.mp ha1 with ⟨i,_,rfl⟩;rcases _J.mp hb2 with ⟨j,_,rfl⟩
    rw [n9,n9] at hsq;exact absurd hsq.symm (ab j i)
   ·
    rcases _J.mp ha2 with ⟨i,_,rfl⟩;rcases _J.mp hb1 with ⟨j,_,rfl⟩
    rw [n9,n9] at hsq;exact absurd hsq (ab i j)
   ·
    rcases _J.mp ha2 with ⟨i,_,rfl⟩;rcases _J.mp hb2 with ⟨j,_,rfl⟩
    rw [n9,n9] at hsq;rw [aa (mul_left_cancel₀ (n3 2 qT) hsq)]
  have ae:∀ a∈S1∪S2,G a x'=0:=by
   intro a ha;rcases y4.mp ha with h1 | h2
   · rcases _J.mp h1 with ⟨k,_,rfl⟩;exact aB k
   · rcases _J.mp h2 with ⟨k,_,rfl⟩;exact aG k
  by_cases hev:Even (m+1)
  ·
   have hG_sq':qy 0 (2*(m+1)) (fun t=>G t x'):=by simpa [hev] using ad
   have au:(0:qa)∉S1∪S2:=fun h=>ac 0 h rfl;refine q0 (fun t=>G t x') 0 (2*(m+1)) hG_sq' (insert 0 (S1∪S2))
    (by rw [card_insert_of_notMem au,aj]) (Or.inl rfl) ?_ ?_ (x 0)
   ·
    intro a ha b hb hsq
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
    · rfl
    · exfalso;exact ac b hb' (sq_eq_zero_iff.mp (by simpa using hsq.symm))
    · exfalso;exact ac a ha' (sq_eq_zero_iff.mp (by simpa using hsq))
    · exact ah ha' hb' hsq
   ·
    intro a ha;rcases mem_insert.mp ha with rfl | ha'
    ·
     unfold G;rw [n6];have h0:∀ (M:ℕ),Even M→∀ (z':Fin M→qa),
       zl M 0 z'=qi^M*((q - qi)*qi)*(∏ i:Fin M,wtB (z' i) 0)*qt M z' 0:=by
      intro M hM;rcases hM with ⟨n,hn⟩;have hn2:M=2*n:=by omega
      subst hn2;exact wE n
     exact h0 (m+1) hev x'
    · exact ae a ha'
  ·
   have hG_sq':qy 1 (2*(m+1) - 1) (fun t=>G t x'):=by simpa [hev] using ad
   exact q0 (fun t=>G t x') 1 (2*(m+1) - 1) hG_sq' (S1∪S2)
    (by omega) (Or.inr ac) ah ae (x 0)
theorem kG (m:ℕ) :
  (∀ x:Fin (m+1)→qa,
   qt (m+1) x (q*x 0) =
   q^m*wtA (x 0) (x 0)*wtC (x 0) (q*x 0) *
    (∏ i:Fin m,wtA (x i.succ) (x 0)*wtB (x 0) (x i.succ)) *
    qt m (x∘Fin.succ) (x 0)) ∧
  (∀ x:Fin (m+1)→qa,
   qt (m+1) x (qi*x 0) =
   qi^m*wtA (x 0) (x 0)*wtC (x 0) (qi*x 0) *
    (∏ i:Fin m,wtB (x i.succ) (x 0)*wtA (x 0) (x i.succ)) *
    qt m (x∘Fin.succ) (x 0)):=by
 induction m with
 | zero =>
  have h1:∀ (x:Fin 1→qa) (z:qa),qt 1 x z=wtA (x 0) (x 0)*wtC (x 0) z:=by
   intro x z;have hx1:x=fun _=>x 0:=by funext i;fin_cases i;rfl
   rw [hx1];set a:=x 0;unfold qt;let e1:(Fin 1→Bool) ≃ Bool :=
    {toFun:=fun f=>f 0,invFun:=fun b _=>b
     left_inv:=fun f=>by funext i;fin_cases i;rfl
     right_inv:=fun _=>rfl }
   rw [← e1.symm.sum_comp,_0];have he1:∀ b:Bool,e1.symm b=fun _=>b:=fun _=>rfl;have ad:decide (Odd 1)=true:=by decide
   have h0:qb (fun _:Fin 1=>a) z 0=a:=snocFun_castSucc (fun _:Fin 1=>a) z 0;have ab:qb (fun _:Fin 1=>a) z∘Fin.succ=fun _=>z:=by
    funext i;fin_cases i;change qb (fun _:Fin 1=>a) z (Fin.last 1)=z;exact snocFun_last (fun _:Fin 1=>a) z
   have hb0:∀ b:Bool,qb (fun _:Fin 1=>b) (decide (Odd 1)) 0=b:=fun b =>
    snocFun_castSucc (fun _:Fin 1=>b) (decide (Odd 1)) 0
   have hb1:∀ b:Bool,qb (fun _:Fin 1=>b) (decide (Odd 1))∘Fin.succ=fun _=>true:=fun b=>by
    funext i;fin_cases i;change qb (fun _:Fin 1=>b) (decide (Odd 1)) (Fin.last 1)=true;rw [snocFun_last,ad]
   simp only [he1,zm,_0,ab,hb1,const_comp,zs,h0,hb0,
    wtV,_9,_8,_a,↓reduceIte,x5,x4,
    x6,x8];ring
  have h0:∀ (x:Fin 0→qa) (z:qa),qt 0 x z=1:=by
   intro x z;unfold qt;rw [Fintype.sum_unique];rw [zj];have h0l:(0:Fin 1)=Fin.last 0:=rfl;rw [h0l,snocFun_last];decide
  constructor
  · intro x;rw [h1,h0];simp
  · intro x;rw [h1,h0];simp
 | succ m ih =>
  have aa:=k9 m ih.2;have ac:=kY m ih.1 aa;exact ⟨aa,ac⟩
def qF {n:ℕ} (w:Fin (2*n+1)→qa):Fin n→qa :=
 fun i=>w ⟨i.1,by omega⟩
def qD {n:ℕ} (w:Fin (2*n+1)→qa):Fin n→qa :=
 fun j=>w ⟨n+j.1,by omega⟩
def qw {n:ℕ} (w:Fin (2*n+1)→qa):qa :=
 w (Fin.last (2*n))
lemma k5 {n:ℕ} (w:Fin (2*n+1)→qa) :
  qc (qF w) (qD w) (qw w)=w:=by
 funext i;dsimp only [qc,qb,qh,qF,qD,qw];split_ifs with h1 h2
 · rfl
 · congr 1;ext;dsimp;omega
 ·
  have:i=Fin.last (2*n):=_b (by have:=i.2;simp only [_g];omega)
  rw [this]
lemma kH (R C1 C2:ℕ) (u:Fin R→qa) (v:Fin (C1+C2)→qa)
  (L R_bd:Fin R→Bool) (T B_bd:Fin (C1+C2)→Bool) :
  qd R (C1+C2) u v L T R_bd B_bd =
  ∑ m:Fin R→Bool,
   qd R C1 u (fun j=>v ⟨j.1,by omega⟩) L (fun j=>T ⟨j.1,by omega⟩) m (fun j=>B_bd ⟨j.1,by omega⟩) *
   qd R C2 u (fun j=>v ⟨C1+j.1,by omega⟩) m (fun j=>T ⟨C1+j.1,by omega⟩) R_bd (fun j=>B_bd ⟨C1+j.1,by omega⟩):=by
 induction C2 generalizing R_bd with
 | zero =>
  have h0:∀ (m:Fin R→Bool),
    qd R 0 u (fun j=>v ⟨C1+j.1,by omega⟩) m (fun j=>T ⟨C1+j.1,by omega⟩) R_bd (fun j=>B_bd ⟨C1+j.1,by omega⟩) =
    if m=R_bd then 1 else 0:=fun m=>by
   unfold qd;have h1:∀ (H:Fin R→Fin 1→Bool) (V:Fin (R+1)→Fin 0→Bool),
     q6 u (fun j:Fin 0=>v ⟨C1+j.1,by omega⟩) H V=1:=fun _ _=>by unfold q6;simp
   simp_rw [h1];rw [_H,Fintype.sum_unique];let eH:(Fin R→Fin 1→Bool) ≃ (Fin R→Bool) :=
    {toFun:=fun H i=>H i 0,invFun:=fun f i _=>f i
     left_inv:=fun H=>by funext i j;fin_cases j;rfl
     right_inv:=fun f=>rfl }
   rw [← eH.symm.sum_comp];have aa:∀ (f:Fin R→Bool) (V:Fin (R+1)→Fin 0→Bool),
     qQ m R_bd (fun j:Fin 0=>T ⟨C1+j.1,by omega⟩) (fun j:Fin 0=>B_bd ⟨C1+j.1,by omega⟩)
      (eH.symm f) V↔(f=m∧f=R_bd):=fun f V=>by
    unfold qQ;constructor
    ·
     rintro ⟨hL,hR,_,_⟩
     exact ⟨funext fun i=>hL i,funext fun i=>by simpa [eH,Fin.last] using hR i⟩
    ·
     rintro ⟨rfl,hLm⟩
     exact ⟨fun _=>rfl,fun i=>by simpa [eH,Fin.last] using congrFun hLm i,fun j=>j.elim0,fun j=>j.elim0⟩
   simp_rw [aa]
   by_cases hLm:m=R_bd
   · subst hLm;rw [y2 rfl];simp only [and_self,y5,_F,↓reduceIte]
   ·
    rw [y3 hLm];refine _K fun f _=>?_;rw [y3];rintro ⟨rfl,rfl⟩;exact hLm rfl
  simp only [h0,mul_ite,x8,x4,y5,_F,↓reduceIte];rfl
 | succ C2 ih =>
  have ab:=qB R (C1+C2) u v L R_bd T B_bd;change qd R (C1+C2+1) u v L T R_bd B_bd=_;rw [ab];simp_rw [ih,_N];rw [_H];refine _E rfl fun m _=>?_;rw [qB (C:=C2),_G];refine _E rfl fun m' _=>?_;have h1:(fun j:Fin C1=>(v∘Fin.castSucc) ⟨j.1,Nat.lt_of_lt_of_le j.2 (Nat.le_add_right C1 C2)⟩)=fun j:Fin C1=>v ⟨j.1,by omega⟩:=rfl
  have h2:(fun j:Fin C1=>(T∘Fin.castSucc) ⟨j.1,Nat.lt_of_lt_of_le j.2 (Nat.le_add_right C1 C2)⟩)=fun j:Fin C1=>T ⟨j.1,by omega⟩:=rfl
  have h3:(fun j:Fin C1=>(B_bd∘Fin.castSucc) ⟨j.1,Nat.lt_of_lt_of_le j.2 (Nat.le_add_right C1 C2)⟩)=fun j:Fin C1=>B_bd ⟨j.1,by omega⟩:=rfl
  have h4:(fun j:Fin C2=>(v∘Fin.castSucc) ⟨C1+j.1,Nat.add_lt_add_left j.2 C1⟩)=(fun j:Fin (C2+1)=>v ⟨C1+j.1,by omega⟩)∘Fin.castSucc:=rfl
  have h5:(fun j:Fin C2=>(T∘Fin.castSucc) ⟨C1+j.1,Nat.add_lt_add_left j.2 C1⟩)=(fun j:Fin (C2+1)=>T ⟨C1+j.1,by omega⟩)∘Fin.castSucc:=rfl
  have h6:(fun j:Fin C2=>(B_bd∘Fin.castSucc) ⟨C1+j.1,Nat.add_lt_add_left j.2 C1⟩)=(fun j:Fin (C2+1)=>B_bd ⟨C1+j.1,by omega⟩)∘Fin.castSucc:=rfl
  have h7:v (Fin.last (C1+C2))=v ⟨C1+(Fin.last C2).1,by omega⟩:=rfl
  have h8:T (Fin.last (C1+C2))=T ⟨C1+(Fin.last C2).1,by omega⟩:=rfl
  have h9:B_bd (Fin.last (C1+C2))=B_bd ⟨C1+(Fin.last C2).1,by omega⟩:=rfl
  rw [h1,h2,h3,h4,h5,h6,h7,h8,h9];ring
lemma v3 (R C C1 C2:ℕ) (hC:C=C1+C2) (u:Fin R→qa) (v:Fin C→qa)
  (L R_bd:Fin R→Bool) (T B_bd:Fin C→Bool) :
  qd R C u v L T R_bd B_bd =
  ∑ m:Fin R→Bool,
   qd R C1 u (fun j=>v ⟨j.1,by omega⟩) L (fun j=>T ⟨j.1,by omega⟩) m (fun j=>B_bd ⟨j.1,by omega⟩) *
   qd R C2 u (fun j=>v ⟨C1+j.1,by omega⟩) m (fun j=>T ⟨C1+j.1,by omega⟩) R_bd (fun j=>B_bd ⟨C1+j.1,by omega⟩):=by
 subst hC;exact kH R C1 C2 u v L R_bd T B_bd
lemma kn (n:ℕ) (σ:Equiv.Perm (Fin (2*n+1))) (w:Fin (2*n+1)→qa) :
  qw (w∘σ)*qs n (qF (w∘σ)) (qD (w∘σ)) (qw (w∘σ)) =
  qw w*qs n (qF w) (qD w) (qw w):=by
 rw [← n6];apply qN (fun w =>
  qw (w∘σ)*qs n (qF (w∘σ)) (qD (w∘σ)) (qw (w∘σ)) -
  qw w*qs n (qF w) (qD w) (qw w))
 ·
  intro w idx;refine q1 ?_ ?_
  ·
   refine qu (qm w idx _) ?_;unfold qs;refine qK univ _ fun b _=>qK univ _ fun b' _ =>
    qK univ _ fun c _=>qu ?_ ?_
   ·
    exact qC _ _ (fun i=>qm w idx _)
     (fun j=>by dsimp only [qj,qD,qw,_2];split_ifs <;> exact qm w idx _)
     _ _ _ _
   · exact qC _ _ (fun _=>qm w idx _) (fun j=>qm w idx _) _ _ _ _
  ·
   refine qu (qm w idx _) ?_;unfold qs;refine qK univ _ fun b _=>qK univ _ fun b' _ =>
    qK univ _ fun c _=>qu ?_ ?_
   ·
    exact qC _ _ (fun i=>qm w idx _)
     (fun j=>by dsimp only [qj,qD,qw];split_ifs <;> exact qm w idx _)
     _ _ _ _
   · exact qC _ _ (fun _=>qm w idx _) (fun j=>qm w idx _) _ _ _ _
 ·
  intro f hf;let w':Fin (2*n+1)→qa:=fun k=>((f k+1:ℕ):qa);have ab:qM (fun i=>w' i^2)≠0:=by
   refine zc _ fun a b h=>hf (by
    have hq:(((f a+1)^2:ℕ):qa)=(((f b+1)^2:ℕ):qa):=by
     rw [Nat.cast_pow,Nat.cast_pow];exact h
    have hnat:(f a+1)^2=(f b+1)^2:=Nat.cast_injective hq
    nlinarith)
  have h1:=wt n (qF (w'∘σ)) (qD (w'∘σ)) (qw (w'∘σ));have h2:=wt n (qF w') (qD w') (qw w');rw [k5] at h1;rw [k5] at h2;have hv:=zq σ (fun i=>w' i^2);have hC:=zb (muC n) σ (fun i=>w' i^2);have hD:=zb (muD n) σ (fun i=>w' i^2);have hp:=Equiv.prod_comp σ w';have aa:(Equiv.Perm.sign σ:qa)^2=1:=by
   rcases m8 (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have h1':(fun i=>(w'∘σ) i^2)=(fun i=>w' i^2)∘σ:=rfl;have ac:qw (w'∘σ)*qs n (qF (w'∘σ)) (qD (w'∘σ)) (qw (w'∘σ)) *
     qM (fun i=>w' i^2)^2 =
    qw w'*qs n (qF w') (qD w') (qw w') *
     qM (fun i=>w' i^2)^2:=by
   calc
    _ = qw (w'∘σ)*qs n (qF (w'∘σ)) (qD (w'∘σ)) (qw (w'∘σ)) *
      qM (fun i=>(w'∘σ) i^2)^2:=by rw [h1',hv,n9,aa,x9]
    _ = (3:qa)^n*(∏ i,w' (σ i))*alt (muC n) ((fun i=>w' i^2)∘σ) *
      alt (muD n) ((fun i=>w' i^2)∘σ):=h1
    _ = (3:qa)^n*(∏ i,w' i)*alt (muC n) (fun i=>w' i^2) *
      alt (muD n) (fun i=>w' i^2)*(Equiv.Perm.sign σ:qa)^2:=by rw [hp,hC,hD];ring
    _ = qw w'*qs n (qF w') (qD w') (qw w') *
      qM (fun i=>w' i^2)^2:=by rw [aa,x8,← h2]
  exact n6.mpr (mul_right_cancel₀ (n3 2 ab) ac)
lemma ko (n:ℕ)
  (ih:∀ (x:Fin (2*n)→qa) (z:qa),
   qt (2*n) x z=qs n (qq x) (qp x) z*qH n (qq x) (qp x)^2) :
  ∀ (x:Fin (2*n+1)→qa) (z:qa),
   z*qt (2*n+1) x z =
   qw x*qs n (qF x) (qD x) (qw x) *
    qH (n+1) (qq (qb x z)) (qp (qb x z))^2:=by
 intro x z;rw [← n6];let G:(Fin (2*n+1)→qa)→qa→qa:=fun x z =>
  z*qt (2*n+1) x z -
  qw x*qs n (qF x) (qD x) (qw x) *
   qH (n+1) (qq (qb x z)) (qp (qb x z))^2
 change G x z=0;apply qN (fun x=>G x z)
 ·
  intro x idx;unfold G;refine q1 (qu (qe _) ?_) (qu (qu (qm x idx _) ?_) (q2 2 ?_))
  ·
   unfold qt;refine qK univ _ fun r _ =>
    qC _ _ (fun i=>qm x idx i)
     (fun j=>by dsimp only [qb];split_ifs <;> [exact qm x idx _;exact qe _]) _ _ _ _
  ·
   unfold qs;refine qK univ _ fun b _=>qK univ _ fun b' _ =>
    qK univ _ fun c _=>qu ?_ ?_
   ·
    exact qC _ _ (fun i=>qm x idx _)
     (fun j=>by dsimp only [qj,qD,qw];split_ifs <;> exact qm x idx _)
     _ _ _ _
   · exact qC _ _ (fun _=>qm x idx _) (fun j=>qm x idx _) _ _ _ _
  ·
   unfold qH;exact qC _ _
    (fun i=>by dsimp only [qq,qb];split_ifs <;> [exact qm x idx _;exact qe _])
    (fun j=>by dsimp only [qp,qb];split_ifs <;> [exact qm x idx _;exact qe _]) _ _ _ _
 ·
  intro f hf;let x':Fin (2*n+1)→qa:=fun k=>((f k+1:ℕ):qa);have ap:∀ k:Fin (2*n+1),x' k≠0:=fun k=>qU _;have aa:Function.Injective (fun k:Fin (2*n+1)=>x' k^2):=fun a b h=>hf (by
   have hq:(((f a+1)^2:ℕ):qa)=(((f b+1)^2:ℕ):qa):=by
    rw [Nat.cast_pow,Nat.cast_pow];exact h
   have hnat:(f a+1)^2=(f b+1)^2:=Nat.cast_injective hq
   nlinarith)
  have aq:qy 2 (2*n) (fun s=>G x' s):=by
   unfold G;refine zB ?_ ?_
   ·
    have hZ:qy 1 (2*n) (fun s=>qt (2*n+1) x' s):=by
     unfold qt;refine qG univ _ fun r _=>?_;have hst:∀ s,qd (2*n+1) (2*n+2) x' (qb x' s) (fun _=>false) (fun _=>false)
       r (qb (fun i=>!(r i)) (decide (Odd (2*n+1)))) =
       ∑ c:Fin (2*n+1)→Bool,
        qd (2*n+1) (2*n+1) x' x' (fun _=>false) (fun _=>false) c (fun i=>!(r i)) *
        qd (2*n+1) 1 x' (fun _=>s) c (fun _=>false) r (fun _=>true):=fun s=>by
      rw [qB];refine _E rfl fun c _=>?_;have h1:qb x' s∘Fin.castSucc=x':=by funext i;simp [qb,i.2]
      have h2:qb x' s (Fin.last (2*n+1))=s:=by simp [qb]
      have h3:qb (fun i=>!(r i)) (decide (Odd (2*n+1)))∘Fin.castSucc=fun i=>!(r i):=by
       funext i;simp [qb,i.2]
      have h4:qb (fun i=>!(r i)) (decide (Odd (2*n+1))) (Fin.last (2*n+1))=true:=by
       simp [qb,Odd]
      simp only [h1,h2,h3,h4,const_comp]
     simp_rw [hst];refine qG univ _ fun c _=>?_;have ag:=qW (2*n+1) x' false true c r;simp only [_a,↓reduceIte,Nat.add_sub_cancel] at ag
     simpa using qx (qL _) ag
    have hs:qy 1 0 (fun s:qa=>s) :=
     ⟨Polynomial.C 1,by rw [_B],fun s=>by simp⟩
    simpa using qx hs hZ
   ·
    have ar:qy 1 n (fun s=>qH (n+1) (qq (qb x' s)) (qp (qb x' s))):=by
     have az:∀ s,qq (qb x' s)=fun i:Fin (n+1)=>x' ⟨i.1,by omega⟩:=fun s=>by
      funext i;simp [qq,qb,show i.1 < 2*n+1 by omega]
     have aA:∀ s,qp (qb x' s)=qb (fun j:Fin n=>x' ⟨n+1+j.1,by omega⟩) s:=fun s=>by
      funext j;simp only [qp,qb]
      by_cases hj:j.1 < n
      · rw [dif_pos (by omega),dif_pos hj]
      · rw [y1 (by omega),y1 hj]
     simp_rw [az,aA];unfold qH;have hst:∀ s,qd (n+1) (n+1) (fun i:Fin (n+1)=>x' ⟨i.1,by omega⟩)
       (qb (fun j:Fin n=>x' ⟨n+1+j.1,by omega⟩) s)
       (fun _=>false) (fun _=>false) (fun _=>true) (fun _=>true) =
       ∑ c:Fin (n+1)→Bool,
        qd (n+1) n (fun i:Fin (n+1)=>x' ⟨i.1,by omega⟩)
         (fun j:Fin n=>x' ⟨n+1+j.1,by omega⟩)
         (fun _=>false) (fun _=>false) c (fun _=>true) *
        qd (n+1) 1 (fun i:Fin (n+1)=>x' ⟨i.1,by omega⟩) (fun _=>s)
         c (fun _=>false) (fun _=>true) (fun _=>true):=fun s=>by
      rw [qB];refine _E rfl fun c _=>?_;have h1:qb (fun j:Fin n=>x' ⟨n+1+j.1,by omega⟩) s∘Fin.castSucc =
        fun j:Fin n=>x' ⟨n+1+j.1,by omega⟩:=by funext j;simp [qb]
      have h2:qb (fun j:Fin n=>x' ⟨n+1+j.1,by omega⟩) s (Fin.last n)=s:=by simp [qb]
      simp only [h1,h2,const_comp]
     simp_rw [hst];refine qG univ _ fun c _=>?_;have ag:=qW (n+1) (fun i:Fin (n+1)=>x' ⟨i.1,by omega⟩) false true c (fun _=>true)
     simp only [_a,↓reduceIte,Nat.add_sub_cancel] at ag
     simpa using qx (qL _) ag
    have as:qy 2 (2*n)
      (fun s=>qH (n+1) (qq (qb x' s)) (qp (qb x' s))^2):=by
     simpa [sq,show 1+1=2 by rfl,show n+n=2*n by omega] using qx ar ar
    simpa [x7] using qx (qL _) as
  let S:=univ.image (fun k:Fin (2*n+1)=>q*x' k);have au:Function.Injective (fun k:Fin (2*n+1)=>q*x' k):=fun a b h =>
   aa (by dsimp only;rw [mul_left_cancel₀ qT h])
  refine q0 (fun s=>G x' s) 2 (2*n) aq S
   (by simp only [S,y7 _ au,_Q,_R];exact le_rfl)
   (Or.inr fun s hs=>by rcases _J.mp hs with ⟨k,_,rfl⟩;exact n4 qT (ap k))
   (fun a ha b hb hsq=>by
    rcases _J.mp ha with ⟨i,_,rfl⟩;rcases _J.mp hb with ⟨j,_,rfl⟩
    dsimp only at hsq;rw [n9,n9] at hsq;rw [aa (mul_left_cancel₀ (n3 2 qT) hsq)])
   ?_ z
  intro s hs;rcases _J.mp hs with ⟨k,_,rfl⟩;unfold G;rw [n6];let σ0:Equiv.Perm (Fin (2*n+1)):=Equiv.swap 0 k;let y:=x'∘σ0;have hy0:y 0=x' k:=by simp [y,σ0]
  rw [← zw (2*n+1) σ0,← kn n σ0];let τ:Equiv.Perm (Fin (2*(n+1))) :=
   {toFun:=fun i =>
     if h0:i.1=0 then Fin.last (2*n+1)
     else if h1:i.1 < n+1 then (σ0 ⟨i.1,by omega⟩).castSucc
     else if h2:i.1=n+1 then (σ0 0).castSucc
     else (σ0 ⟨i.1 - 1,by omega⟩).castSucc
    invFun:=fun j =>
     if hj:j=Fin.last (2*n+1) then 0
     else
      let r:=σ0.symm ⟨j.1,by have:=j.2;have:j.1≠2*n+1:=fun h=>hj (_b h);omega⟩
      if hr0:r.1=0 then ⟨n+1,by omega⟩
      else if hr1:r.1 < n+1 then ⟨r.1,by omega⟩
      else ⟨r.1+1,by omega⟩
    left_inv:=fun i=>by
     have hi2:=i.2;ext;dsimp only
     by_cases h0:i.1=0
     · simp only [dif_pos h0,↓reduceDIte,Fin.val_zero];omega
     ·
      by_cases h1:i.1 < n+1
      · simp only [y1 h0,dif_pos h1,Fin.castSucc_ne_last,↓reduceDIte,_f,Fin.eta,_V]
      ·
       by_cases h2:i.1=n+1
       ·
        simp only [y1 h0,y1 h1,dif_pos h2,Fin.castSucc_ne_last,↓reduceDIte,_f,Fin.eta,_V];simp only [Fin.val_zero,↓reduceDIte];omega
       ·
        simp only [y1 h0,y1 h1,y1 h2,Fin.castSucc_ne_last,↓reduceDIte,_f,Fin.eta,_V];have ab:i.1 - 1≠0:=by omega
        have hge:¬ i.1 - 1 < n+1:=by omega
        simp only [y1 ab,y1 hge];omega
    right_inv:=fun j=>by
     have hj2:=j.2;ext;dsimp only
     by_cases hj:j=Fin.last (2*n+1)
     · subst hj;simp
     ·
      simp only [y1 hj];have ae:j.1 < 2*n+1:=by
       have:j.1≠2*n+1:=fun h=>hj (_b h);omega
      by_cases hr0:(σ0.symm ⟨j.1,ae⟩).1=0
      ·
       have av:σ0.symm ⟨j.1,ae⟩=0:=_b hr0;simp only [dif_pos hr0,show n+1≠0 by omega,show ¬ n+1 < n+1 by omega,↓reduceDIte,
        _f,← av,_W]
      ·
       by_cases hr1:(σ0.symm ⟨j.1,ae⟩).1 < n+1
       · simp only [y1 hr0,dif_pos hr1,_f,Fin.eta,_W]
       ·
        have ab:(σ0.symm ⟨j.1,ae⟩).1+1≠0:=by omega
        have al:¬ (σ0.symm ⟨j.1,ae⟩).1+1 < n+1:=by omega
        have am:(σ0.symm ⟨j.1,ae⟩).1+1≠n+1:=by omega
        simp only [y1 hr0,y1 hr1,y1 ab,y1 al,y1 am,
         _f,Nat.add_sub_cancel,Fin.eta,_W] }
  rw [← zy (n+1) τ];let wτ:=qb x' (q*x' k)∘τ;have aw:qq wτ 0=q*y 0:=by
   simp [wτ,qq,τ,qb,hy0]
  have aj:qp wτ 0=y 0:=by
   simp [wτ,qp,τ,snocFun_castSucc,y]
  have ac:qq wτ∘Fin.succ=qq (y∘Fin.succ):=by
   funext i;simp only [_2,wτ,qq,τ,Equiv.coe_fn_mk,y];have ab:i.succ.1≠0:=by simp
   have hlt:i.succ.1 < n+1:=i.succ.2;simp only [y1 ab,dif_pos hlt,snocFun_castSucc];rfl
  have ad:qp wτ∘Fin.succ=qp (y∘Fin.succ):=by
   funext j;simp only [_2,wτ,qp,τ,Equiv.coe_fn_mk,y];have ab:n+1+j.succ.1≠0:=by omega
   have al:¬ n+1+j.succ.1 < n+1:=by omega
   have am:n+1+j.succ.1≠n+1:=by simp
   simp only [y1 ab,y1 al,y1 am,snocFun_castSucc];congr 2;ext;dsimp;omega
  have an:qq wτ 0=q*qp wτ 0:=by rw [aw,aj]
  rw [← hy0,(kG (2*n)).1 y,ih (y∘Fin.succ) (y 0)];change _ = qw y*qs n (qF y) (qD y) (qw y) *
   qH (n+1) (qq wτ) (qp wτ)^2
  rw [wB n (qq wτ) (qp wτ) an,aj,ac,ad];have hw_us':∀ i:Fin n,qq wτ i.succ=qq (y∘Fin.succ) i:=congrFun ac;have hw_vs':∀ j:Fin n,qp wτ j.succ=qp (y∘Fin.succ) j:=congrFun ad;simp_rw [hw_us',hw_vs'];let π_cyc:Equiv.Perm (Fin (2*n+1)) :=
   {toFun:=fun i=>if h:i.1 < 2*n then ⟨i.1+1,by omega⟩ else 0
    invFun:=fun j=>if h:j.1=0 then Fin.last (2*n) else ⟨j.1 - 1,by omega⟩
    left_inv:=fun i=>by
     have hi2:=i.2;ext;dsimp only
     by_cases h:i.1 < 2*n
     · simp only [dif_pos h,show i.1+1≠0 by omega,↓reduceDIte];omega
     · simp only [y1 h,Fin.val_zero,↓reduceDIte,_g];omega
    right_inv:=fun j=>by
     have hj2:=j.2;ext;dsimp only
     by_cases h:j.1=0
     · simp only [dif_pos h,_g,lt_irrefl,↓reduceDIte,Fin.val_zero];omega
     · simp only [y1 h,show j.1 - 1 < 2*n by omega,↓reduceDIte];omega }
  have ai:y 0*qs n (qq (y∘Fin.succ)) (qp (y∘Fin.succ)) (y 0) =
    qw y*qs n (qF y) (qD y) (qw y):=by
   have h:=kn n π_cyc y;have hu:qF (y∘π_cyc)=qq (y∘Fin.succ):=by
    funext i;simp only [qF,qq,_2,π_cyc,Equiv.coe_fn_mk,
     show i.1 < 2*n by omega,↓reduceDIte];rfl
   have hv:qD (y∘π_cyc)=qp (y∘Fin.succ):=by
    funext j;simp only [qD,qp,_2,π_cyc,Equiv.coe_fn_mk,
     show n+j.1 < 2*n by omega,↓reduceDIte];rfl
   have hz:qw (y∘π_cyc)=y 0:=by
    simp [qw,π_cyc]
   rwa [hu,hv,hz] at h
  have ah:q^(2*n+1)*wtA (y 0) (y 0)*wtC (y 0) (q*y 0) *
    (∏ i:Fin (2*n),wtA (y i.succ) (y 0)*wtB (y 0) (y i.succ)) =
    wtC (q*y 0) (y 0)^2 *
    (∏ j:Fin n,wtA (q*y 0) (qp (y∘Fin.succ) j))^2 *
    (∏ i:Fin n,wtA (qq (y∘Fin.succ) i) (y 0))^2:=by
   have ao:(∏ i:Fin (2*n),wtA (y i.succ) (y 0)*wtB (y 0) (y i.succ)) =
     (∏ i:Fin n,wtA (qq (y∘Fin.succ) i) (y 0)*wtB (y 0) (qq (y∘Fin.succ) i)) *
     (∏ j:Fin n,wtA (qp (y∘Fin.succ) j) (y 0)*wtB (y 0) (qp (y∘Fin.succ) j)):=by
    rw [← prod_filter_mul_prod_filter_not univ (fun k:Fin (2*n)=>k.1 < n)];congr 1
    ·
     refine (prod_bij (fun (i:Fin n) _=>(⟨i.1,by omega⟩:Fin (2*n)))
      (fun i _=>by simp [i.2]) (fun a _ b _ h=>_b (by simpa using _Z Fin.val h))
      (fun k hk=>⟨⟨k.1,(_I.mp hk).2⟩,_F _,rfl⟩)
      (fun i _=>rfl)).symm
    ·
     refine (prod_bij (fun (j:Fin n) _=>(⟨n+j.1,by omega⟩:Fin (2*n)))
      (fun j _=>by simp) (fun a _ b _ h=>_b (by have:=_Z Fin.val h;dsimp at this;omega))
      (fun k hk=>by
       have hk2:=k.2;have hge:=(_I.mp hk).2;exact ⟨⟨k.1 - n,by omega⟩,_F _,by ext;dsimp;omega⟩)
      (fun j _=>rfl)).symm
   have ak:∀ a:qa,wtB (y 0) a=wtA a (y 0):=fun a=>by unfold wtB wtA;ring
   have ax:∀ a:qa,wtA a (y 0)*wtB (y 0) a=qi^2*wtA (q*y 0) a^2:=fun a=>by
    rw [ak,z5,kO];have h1:q^2=qi^2*(-qi)^2:=by apply qa.ext <;> simp [sq] <;> norm_num
    linear_combination (a^2 - qi^2*y 0^2)^2*h1
   rw [ao];have aB:(∏ i:Fin n,wtA (qq (y∘Fin.succ) i) (y 0)*wtB (y 0) (qq (y∘Fin.succ) i)) =
     (∏ i:Fin n,wtA (qq (y∘Fin.succ) i) (y 0))^2:=by
    simp_rw [ak,← sq,prod_pow]
   have aC:(∏ j:Fin n,wtA (qp (y∘Fin.succ) j) (y 0)*wtB (y 0) (qp (y∘Fin.succ) j)) =
     qi^(2*n)*(∏ j:Fin n,wtA (q*y 0) (qp (y∘Fin.succ) j))^2:=by
    simp_rw [ax,_M,prod_const,_Q,_R,
     ← pow_mul,prod_pow]
   rw [aB,aC];have af:q^(2*n+1)*qi^(2*n)=q:=by
    rw [p0,mul_assoc,mul_comm q (qi^(2*n)),← mul_assoc,← n9,q5,one_pow,x9]
   have ay:q*wtA (y 0) (y 0)*wtC (y 0) (q*y 0)=wtC (q*y 0) (y 0)^2:=by
    unfold wtA wtC;ring
   linear_combination ((wtA (y 0) (y 0)*wtC (y 0) (q*y 0)) *
    (∏ i:Fin n,wtA (qq (y∘Fin.succ) i) (y 0))^2 *
    (∏ j:Fin n,wtA (q*y 0) (qp (y∘Fin.succ) j))^2)*af +
    ((∏ i:Fin n,wtA (qq (y∘Fin.succ) i) (y 0))^2 *
    (∏ j:Fin n,wtA (q*y 0) (qp (y∘Fin.succ) j))^2)*ay
  linear_combination (qs n (qq (y∘Fin.succ)) (qp (y∘Fin.succ)) (y 0)*y 0 *
   qH n (qq (y∘Fin.succ)) (qp (y∘Fin.succ))^2)*ah +
   (wtC (q*y 0) (y 0)^2*(∏ j:Fin n,wtA (q*y 0) (qp (y∘Fin.succ) j))^2 *
   (∏ i:Fin n,wtA (qq (y∘Fin.succ) i) (y 0))^2 *
   qH n (qq (y∘Fin.succ)) (qp (y∘Fin.succ))^2)*ai
lemma wa (n:ℕ)
  (ih:∀ (x:Fin (2*n+1)→qa) (z:qa),
   z*qt (2*n+1) x z =
   qw x*qs n (qF x) (qD x) (qw x) *
    qH (n+1) (qq (qb x z)) (qp (qb x z))^2) :
  ∀ (x:Fin (2*(n+1))→qa) (z:qa),
   qt (2*(n+1)) x z =
   qs (n+1) (qq x) (qp x) z*qH (n+1) (qq x) (qp x)^2:=by
 intro x z;rw [← n6];let G:(Fin (2*(n+1))→qa)→qa→qa:=fun x z =>
  qt (2*(n+1)) x z -
  qs (n+1) (qq x) (qp x) z*qH (n+1) (qq x) (qp x)^2
 change G x z=0;apply qN (fun x=>G x z)
 ·
  intro x idx;unfold G;refine q1 ?_ (qu ?_ (q2 2 ?_))
  ·
   unfold qt;refine qK univ _ fun r _ =>
    qC _ _ (fun i=>qm x idx i)
     (fun j=>by dsimp only [qb];split_ifs <;> [exact qm x idx _;exact qe _]) _ _ _ _
  ·
   unfold qs;refine qK univ _ fun b _=>qK univ _ fun b' _ =>
    qK univ _ fun c _=>qu ?_ ?_
   ·
    exact qC _ _ (fun i=>qm x idx _)
     (fun j=>by dsimp only [qj,qp];split_ifs <;> first | exact qm x idx _ | exact qe _)
     _ _ _ _
   · exact qC _ _ (fun _=>qe _) (fun j=>qm x idx _) _ _ _ _
  ·
   unfold qH;exact qC _ _ (fun i=>qm x idx _) (fun j=>qm x idx _) _ _ _ _
 ·
  intro f hf;let x':Fin (2*(n+1))→qa:=fun k=>((f k+1:ℕ):qa);have aC:∀ k:Fin (2*(n+1)),x' k≠0:=fun k=>qU _;have aa:Function.Injective (fun k:Fin (2*(n+1))=>x' k^2):=fun a b h=>hf (by
   have hq:(((f a+1)^2:ℕ):qa)=(((f b+1)^2:ℕ):qa):=by
    rw [Nat.cast_pow,Nat.cast_pow];exact h
   have hnat:(f a+1)^2=(f b+1)^2:=Nat.cast_injective hq
   nlinarith)
  have ab:∀ a b:Fin (2*(n+1)),q^2*x' a^2≠qi^2*x' b^2:=fun a b =>
   qk (f a) (f b)
  have aD:qy 0 (4*n+3) (fun s=>G x' s):=by
   refine qP (by omega:2*(n+1) ≤ 4*n+3) ?_
   unfold G;refine zB ?_ ?_
   ·
    unfold qt;refine qG univ _ fun r _=>?_;have hst:∀ s,qd (2*(n+1)) (2*(n+1)+1) x' (qb x' s) (fun _=>false) (fun _=>false)
      r (qb (fun i=>!(r i)) (decide (Odd (2*(n+1))))) =
      ∑ c:Fin (2*(n+1))→Bool,
       qd (2*(n+1)) (2*(n+1)) x' x' (fun _=>false) (fun _=>false) c (fun i=>!(r i)) *
       qd (2*(n+1)) 1 x' (fun _=>s) c (fun _=>false) r (fun _=>false):=fun s=>by
     rw [qB];refine _E rfl fun c _=>?_;have h1:qb x' s∘Fin.castSucc=x':=by funext i;simp [qb]
     have h2:qb x' s (Fin.last (2*(n+1)))=s:=by simp [qb]
     have h3:qb (fun i=>!(r i)) (decide (Odd (2*(n+1))))∘Fin.castSucc=fun i=>!(r i):=by
      funext i;simp [qb]
     have h4:qb (fun i=>!(r i)) (decide (Odd (2*(n+1)))) (Fin.last (2*(n+1)))=false:=by
      simp [qb,Nat.not_odd_iff_even.mpr (even_two_mul (n+1))]
     simp only [h1,h2,h3,h4,const_comp]
    simp_rw [hst];refine qG univ _ fun c _=>?_;have au:=qW (2*(n+1)) x' false false c r;simp only [↓reduceIte] at au
    simpa using qx (qL _) au
   ·
    have hHT:qy 0 (2*(n+1)) (fun s=>qs (n+1) (qq x') (qp x') s):=by
     unfold qs;refine qG univ _ fun b _=>qG univ _ fun b' _ =>
      qG univ _ fun c _=>?_
     have af:∀ s,qd (n+1) (2*(n+1)+1) (qq x') (qj (qp x') s)
       (fun _=>false) (fun _=>false) (fun _=>true) (qr b b' c) =
       ∑ mL:Fin (n+1)→Bool,∑ mR:Fin (n+1)→Bool,
        qd (n+1) (n+1) (qq x') (qp x') (fun _=>false) (fun _=>false) mL b *
        qd (n+1) 1 (qq x') (fun _=>s) mL (fun _=>false) mR (fun _=>c) *
        qd (n+1) (n+1) (qq x') (qp x'∘Fin.rev) mR (fun _=>false) (fun _=>true) (b'∘Fin.rev):=fun s=>by
      rw [v3 (n+1) (2*(n+1)+1) (n+1) (n+2) (by omega)]
      refine _E rfl fun mL _=>?_
      conv_lhs=>arg 2;rw [qX]
      rw [_G];refine _E rfl fun mR _=>?_;have hL1:(fun j:Fin (n+1)=>qj (qp x') s ⟨j.1,by omega⟩)=qp x':=by
       funext j;simp [qj,j.2]
      have hL2:(fun j:Fin (n+1)=>qr b b' c ⟨j.1,by omega⟩)=b:=by
       funext j;simp [qr,j.2]
      have hM1:qj (qp x') s ⟨n+1+(0:Fin (n+2)).1,by omega⟩=s:=by
       simp only [qj,Fin.val_zero,x6,lt_irrefl,↓reduceDIte]
      have hM2:qr b b' c ⟨n+1+(0:Fin (n+2)).1,by omega⟩=c:=by
       simp only [qr,Fin.val_zero,x6,lt_irrefl,↓reduceDIte]
      have hR1:(fun j:Fin (n+2)=>qj (qp x') s ⟨n+1+j.1,by omega⟩)∘Fin.succ=qp x'∘Fin.rev:=by
       funext j;simp only [qj,_2,Fin.rev];rw [y1 (by simp [_d];omega),y1 (by simp [_d])]
       congr 1;ext;simp [_d];omega
      have hR2:(fun j:Fin (n+2)=>qr b b' c ⟨n+1+j.1,by omega⟩)∘Fin.succ=b'∘Fin.rev:=by
       funext j;simp only [qr,_2,Fin.rev];rw [y1 (by simp [_d];omega),y1 (by simp [_d])]
       congr 1;ext;simp [_d];omega
      rw [hL1,hL2,hM1,hM2,hR1,hR2,const_comp];ring
     simp_rw [af,_N];refine qG univ _ fun mL _=>qG univ _ fun mR _=>?_;have au:=qW (n+1) (qq x') false c mL mR;have aL:=q3 (n+1) (qp x') false c b (fun j=>!(b' j));have av:=qx (qx
      (qx (qL (qd (n+1) (n+1) (qq x') (qp x') (fun _=>false) (fun _=>false) mL b)) au)
      (qL (qd (n+1) (n+1) (qq x') (qp x'∘Fin.rev) mR (fun _=>false) (fun _=>true) (b'∘Fin.rev)))) aL
     cases c
     ·
      simp only [↓reduceIte,x7,x6] at av;exact qP (by omega) av
     ·
      simp only [_a,↓reduceIte,x7,x6,Nat.add_sub_cancel] at av;exact qP (by omega) (kh av)
    simpa using qx hHT (qL _)
  let S1:=univ.image (fun k:Fin (2*(n+1))=>qi*x' k);let S2:=univ.image (fun k:Fin (2*(n+1))=>q*x' k);let S:=S1∪S2;have aE:Function.Injective (fun k:Fin (2*(n+1))=>qi*x' k):=fun a b h =>
   aa (by dsimp only;rw [mul_left_cancel₀ qS h])
  have aF:Function.Injective (fun k:Fin (2*(n+1))=>q*x' k):=fun a b h =>
   aa (by dsimp only;rw [mul_left_cancel₀ qT h])
  have aM:Disjoint S1 S2:=by
   rw [y9];intro a ha1 ha2
   rcases _J.mp ha1 with ⟨i,_,rfl⟩
   rcases _J.mp ha2 with ⟨j,_,heq⟩
   have h:=_Z (fun w=>w^2) heq;rw [n9,n9] at h;exact ab j i h
  refine q0 (fun s=>G x' s) 0 (4*n+3) aD S
   (by
     rw [y8 aM];simp only [S1,S2,y7 _ aE,y7 _ aF,
      _Q,_R];omega)
   (Or.inl rfl)
   (fun a ha b hb hsq=>by
    dsimp only at hsq
    rcases y4.mp ha with ha1 | ha2 <;> rcases y4.mp hb with hb1 | hb2
    ·
     rcases _J.mp ha1 with ⟨i,_,rfl⟩;rcases _J.mp hb1 with ⟨j,_,rfl⟩
     rw [n9,n9] at hsq;rw [aa (mul_left_cancel₀ (n3 2 qS) hsq)]
    ·
     rcases _J.mp ha1 with ⟨i,_,rfl⟩;rcases _J.mp hb2 with ⟨j,_,rfl⟩
     rw [n9,n9] at hsq;exact absurd hsq.symm (ab j i)
    ·
     rcases _J.mp ha2 with ⟨i,_,rfl⟩;rcases _J.mp hb1 with ⟨j,_,rfl⟩
     rw [n9,n9] at hsq;exact absurd hsq (ab i j)
    ·
     rcases _J.mp ha2 with ⟨i,_,rfl⟩;rcases _J.mp hb2 with ⟨j,_,rfl⟩
     rw [n9,n9] at hsq;rw [aa (mul_left_cancel₀ (n3 2 qT) hsq)])
   ?_ z
  have aw:∀ (k:Fin (2*(n+1))) (c:qa),(c=qi∨c=q)→G x' (c*x' k)=0:=by
   intro k c hc;unfold G;rw [n6];have ay:c*x' k≠0:=n4 (by rcases hc with rfl | rfl <;> [exact qS;exact qT]) (aC k)
   apply mul_left_cancel₀ ay;let σ0:Equiv.Perm (Fin (2*(n+1))):=Equiv.swap 0 k;let y:=x'∘σ0;have hy0:y 0=x' k:=by simp [y,σ0]
   rw [← zw (2*(n+1)) σ0,← zy (n+1) σ0];let τ:Equiv.Perm (Fin (2*(n+1)+1)) :=
    {toFun:=fun i =>
      if h0:i.1=0 then Fin.last (2*(n+1))
      else if h1:i.1 < n+1 then (σ0 ⟨i.1,by omega⟩).castSucc
      else if h2:i.1=n+1 then (σ0 0).castSucc
      else (σ0 ⟨i.1 - 1,by omega⟩).castSucc
     invFun:=fun j =>
      if hj:j=Fin.last (2*(n+1)) then 0
      else
       let r:=σ0.symm ⟨j.1,by have:=j.2;have:j.1≠2*(n+1):=fun h=>hj (_b h);omega⟩
       if hr0:r.1=0 then ⟨n+1,by omega⟩
       else if hr1:r.1 < n+1 then ⟨r.1,by omega⟩
       else ⟨r.1+1,by omega⟩
     left_inv:=fun i=>by
      have hi2:=i.2;ext;dsimp only
      by_cases h0:i.1=0
      · simp only [dif_pos h0,↓reduceDIte,Fin.val_zero];omega
      ·
       by_cases h1:i.1 < n+1
       · simp only [y1 h0,dif_pos h1,Fin.castSucc_ne_last,↓reduceDIte,_f,Fin.eta,_V]
       ·
        by_cases h2:i.1=n+1
        ·
         simp only [y1 h0,y1 h1,dif_pos h2,Fin.castSucc_ne_last,↓reduceDIte,_f,Fin.eta,_V];simp only [Fin.val_zero,↓reduceDIte];omega
        ·
         simp only [y1 h0,y1 h1,y1 h2,Fin.castSucc_ne_last,↓reduceDIte,_f,Fin.eta,_V];have ah:i.1 - 1≠0:=by omega
         have hge:¬ i.1 - 1 < n+1:=by omega
         simp only [y1 ah,y1 hge];omega
     right_inv:=fun j=>by
      have hj2:=j.2;ext;dsimp only
      by_cases hj:j=Fin.last (2*(n+1))
      · subst hj;simp
      ·
       simp only [y1 hj];have am:j.1 < 2*(n+1):=by
        have:j.1≠2*(n+1):=fun h=>hj (_b h);omega
       by_cases hr0:(σ0.symm ⟨j.1,am⟩).1=0
       ·
        have aG:σ0.symm ⟨j.1,am⟩=0:=_b hr0;simp only [dif_pos hr0,show n+1≠0 by omega,show ¬ n+1 < n+1 by omega,↓reduceDIte,
         _f,← aG,_W]
       ·
        by_cases hr1:(σ0.symm ⟨j.1,am⟩).1 < n+1
        · simp only [y1 hr0,dif_pos hr1,_f,Fin.eta,_W]
        ·
         have ah:(σ0.symm ⟨j.1,am⟩).1+1≠0:=by omega
         have ao:¬ (σ0.symm ⟨j.1,am⟩).1+1 < n+1:=by omega
         have ap:(σ0.symm ⟨j.1,am⟩).1+1≠n+1:=by omega
         simp only [y1 hr0,y1 hr1,y1 ah,y1 ao,y1 ap,
          _f,Nat.add_sub_cancel,Fin.eta,_W] }
   let w0:=qb x' (c*x' k);have aH:qF w0=qq x':=by funext i;simp [w0,qF,qq,qb,show i.1 < 2*(n+1) by omega]
   have aI:qD w0=qp x':=by funext j;simp [w0,qD,qp,qb,show n+1+j.1 < 2*(n+1) by omega]
   have aJ:qw w0=c*x' k:=by simp [w0,qw]
   have ak:=kn (n+1) τ w0;rw [aH,aI,aJ] at ak;rw [← mul_assoc,← ak];let wτ:=w0∘τ;have ax:qF wτ 0=c*y 0:=by simp [wτ,w0,qF,τ,qb,hy0]
   have al:qD wτ 0=y 0:=by simp [wτ,w0,qD,τ,snocFun_castSucc,y]
   have ad:qF wτ∘Fin.succ=qF (y∘Fin.succ):=by
    funext i;simp only [_2,wτ,w0,qF,τ,Equiv.coe_fn_mk,y];have ah:i.succ.1≠0:=by simp
    have hlt:i.succ.1 < n+1:=i.succ.2;simp only [y1 ah,dif_pos hlt,snocFun_castSucc];rfl
   have ae:qD wτ∘Fin.succ=qD (y∘Fin.succ):=by
    funext j;simp only [_2,wτ,w0,qD,τ,Equiv.coe_fn_mk,y];have ah:n+1+j.succ.1≠0:=by omega
    have ao:¬ n+1+j.succ.1 < n+1:=by omega
    have ap:n+1+j.succ.1≠n+1:=by simp
    simp only [y1 ah,y1 ao,y1 ap,snocFun_castSucc];congr 2;ext;dsimp;omega
   have aK:qw wτ=qw (y∘Fin.succ):=by
    simp only [wτ,w0,qw,τ,_2,Equiv.coe_fn_mk,y];have ah:(Fin.last (2*(n+1))).1≠0:=by simp
    have ao:¬ (Fin.last (2*(n+1))).1 < n+1:=by simp [_g];omega
    have ap:(Fin.last (2*(n+1))).1≠n+1:=by simp [_g]
    simp only [y1 ah,y1 ao,y1 ap,snocFun_castSucc];congr 2
   let π_rot:Equiv.Perm (Fin (2*(n+1))) :=
    {toFun:=fun i=>if h:i.1 < 2*n+1 then ⟨i.1+1,by omega⟩ else 0
     invFun:=fun j=>if h:j.1=0 then Fin.last (2*n+1) else ⟨j.1 - 1,by omega⟩
     left_inv:=fun i=>by
      have hi2:=i.2;ext;dsimp only
      by_cases h:i.1 < 2*n+1
      · simp only [dif_pos h,show i.1+1≠0 by omega,↓reduceDIte];omega
      · simp only [y1 h,Fin.val_zero,↓reduceDIte,_g];omega
     right_inv:=fun j=>by
      have hj2:=j.2;ext;dsimp only
      by_cases h:j.1=0
      · simp only [dif_pos h,_g,lt_irrefl,↓reduceDIte,Fin.val_zero];omega
      · simp only [y1 h,show j.1 - 1 < 2*n+1 by omega,↓reduceDIte];omega }
   have an:qb (y∘Fin.succ) (y 0)=y∘π_rot:=by
    funext i;simp only [qb,_2,π_rot,Equiv.coe_fn_mk]
    by_cases h:i.1 < 2*n+1
    ·
     have h':i.1 < Nat.mul 2 n+1:=h;rw [dif_pos h',dif_pos h];rfl
    ·
     have h':¬ i.1 < Nat.mul 2 n+1:=h;rw [y1 h',y1 h]
   have aj:qH (n+1) (qq (qb (y∘Fin.succ) (y 0))) (qp (qb (y∘Fin.succ) (y 0))) =
     qH (n+1) (qq y) (qp y):=by
    rw [an];exact zy (n+1) π_rot y
   rw [← hy0]
   rcases hc with rfl | rfl
   ·
    have az:qF wτ 0=qi*qD wτ 0:=by rw [ax,al]
    change qi*y 0*qt (2*n+1+1) y (qi*y 0) =
     qw wτ*qs (n+1) (qF wτ) (qD wτ) (qw wτ) *
     qH (n+1) (qq y) (qp y)^2
    rw [(kG (2*n+1)).2 y];have ai:qi*y 0*(qi^(2*n+1)*wtA (y 0) (y 0)*wtC (y 0) (qi*y 0) *
      (∏ i:Fin (2*n+1),wtB (y i.succ) (y 0)*wtA (y 0) (y i.succ)) *
      qt (2*n+1) (y∘Fin.succ) (y 0)) =
      qi^(2*n+2)*wtA (y 0) (y 0)*wtC (y 0) (qi*y 0) *
      (∏ i:Fin (2*n+1),wtB (y i.succ) (y 0)*wtA (y 0) (y i.succ)) *
      (y 0*qt (2*n+1) (y∘Fin.succ) (y 0)):=by ring
    rw [ai,ih (y∘Fin.succ) (y 0),aj];rw [kU n (qF wτ) (qD wτ) (qw wτ) az,
      al,ad,ae,aK]
    have hw_us':∀ i:Fin n,qF wτ i.succ=qF (y∘Fin.succ) i:=congrFun ad;have hw_vs':∀ j:Fin n,qD wτ j.succ=qD (y∘Fin.succ) j:=congrFun ae;simp_rw [hw_us',hw_vs'];have af:(∏ i:Fin (2*n+1),wtB (y i.succ) (y 0)*wtA (y 0) (y i.succ)) =
      (∏ i:Fin n,wtB (qF (y∘Fin.succ) i) (y 0)*wtA (y 0) (qF (y∘Fin.succ) i)) *
      (∏ j:Fin n,wtB (qD (y∘Fin.succ) j) (y 0)*wtA (y 0) (qD (y∘Fin.succ) j)) *
      (wtB (qw (y∘Fin.succ)) (y 0)*wtA (y 0) (qw (y∘Fin.succ))):=by
     rw [_j];congr 1;rw [← prod_filter_mul_prod_filter_not univ (fun k:Fin (2*n)=>k.1 < n)];congr 1
     ·
      refine (prod_bij (fun (i:Fin n) _=>(⟨i.1,by omega⟩:Fin (2*n)))
       (fun i _=>by simp [i.2]) (fun a _ b _ h=>_b (by simpa using _Z Fin.val h))
       (fun k hk=>⟨⟨k.1,(_I.mp hk).2⟩,_F _,rfl⟩)
       (fun i _=>rfl)).symm
     ·
      refine (prod_bij (fun (j:Fin n) _=>(⟨n+j.1,by omega⟩:Fin (2*n)))
       (fun j _=>by simp) (fun a _ b _ h=>_b (by have:=_Z Fin.val h;dsimp at this;omega))
       (fun k hk=>by
        have hk2:=k.2;have hge:=(_I.mp hk).2;exact ⟨⟨k.1 - n,by omega⟩,_F _,by ext;dsimp;omega⟩)
       (fun j _=>rfl)).symm
    have ag:∀ a:qa,wtA (y 0) a=wtB a (y 0):=fun a=>by unfold wtA wtB;ring
    have aq:∀ a:qa,wtB a (y 0)*wtA (y 0) a=q^2*wtB (qi*y 0) a^2:=fun a=>by
     rw [ag,zC,zD];have h1:(-qi)^2=q^2*q^2:=by apply qa.ext <;> simp [sq] <;> norm_num
     linear_combination (a^2 - q^2*y 0^2)^2*h1
    have ar:∀ a:qa,wtB a (y 0)*wtA (y 0) a=q*(wtB (qi*y 0) a*wtB a (y 0)):=fun a=>by
     rw [ag,zC,zD];have h1:(-qi)^2=q*(q*(-qi)):=by apply qa.ext <;> simp [sq] <;> norm_num
     linear_combination (a^2 - q^2*y 0^2)^2*h1
    rw [af];have aA:(∏ i:Fin n,wtB (qF (y∘Fin.succ) i) (y 0)*wtA (y 0) (qF (y∘Fin.succ) i)) =
      (∏ i:Fin n,wtB (qF (y∘Fin.succ) i) (y 0))^2:=by
     simp_rw [ag,← sq,prod_pow]
    have aB:(∏ j:Fin n,wtB (qD (y∘Fin.succ) j) (y 0)*wtA (y 0) (qD (y∘Fin.succ) j)) =
      q^(2*n)*(∏ j:Fin n,wtB (qi*y 0) (qD (y∘Fin.succ) j))^2:=by
     simp_rw [aq,_M,prod_const,_Q,_R,
      ← pow_mul,prod_pow]
    rw [aA,aB,ar];have ac:qi^(2*n+2)*q^(2*n)*q=qi:=by
     have h1:qi^(2*n+2)*q^(2*n)=qi^2:=by
      rw [pow_add,mul_assoc,mul_comm (qi^2) (q^(2*n)),← mul_assoc,← n9,
       mul_comm qi q,q5,one_pow,x9]
     rw [h1];apply qa.ext <;> simp [sq] <;> norm_num
    have as:qi*wtA (y 0) (y 0)*wtC (y 0) (qi*y 0)=wtC (qi*y 0) (y 0)*wtB (qi*y 0) (y 0):=by
     have hc1:qi*wtA 1 1*wtC 1 qi=wtC qi 1*wtB qi 1:=by
      unfold wtA wtB wtC;apply qa.ext <;> simp [sq] <;> norm_num
     unfold wtA wtB wtC at hc1 ⊢;linear_combination y 0^4*hc1
    linear_combination (wtA (y 0) (y 0)*wtC (y 0) (qi*y 0) *
     (∏ i:Fin n,wtB (qF (y∘Fin.succ) i) (y 0))^2 *
     (∏ j:Fin n,wtB (qi*y 0) (qD (y∘Fin.succ) j))^2 *
     (wtB (qi*y 0) (qw (y∘Fin.succ))*wtB (qw (y∘Fin.succ)) (y 0)) *
     (qw (y∘Fin.succ)*qs n (qF (y∘Fin.succ)) (qD (y∘Fin.succ)) (qw (y∘Fin.succ)) *
      qH (n+1) (qq y) (qp y)^2))*ac +
     ((∏ i:Fin n,wtB (qF (y∘Fin.succ) i) (y 0))^2 *
     (∏ j:Fin n,wtB (qi*y 0) (qD (y∘Fin.succ) j))^2 *
     (wtB (qi*y 0) (qw (y∘Fin.succ))*wtB (qw (y∘Fin.succ)) (y 0)) *
     (qw (y∘Fin.succ)*qs n (qF (y∘Fin.succ)) (qD (y∘Fin.succ)) (qw (y∘Fin.succ)) *
      qH (n+1) (qq y) (qp y)^2))*as
   ·
    have az:qF wτ 0=q*qD wτ 0:=by rw [ax,al]
    change q*y 0*qt (2*n+1+1) y (q*y 0) =
     qw wτ*qs (n+1) (qF wτ) (qD wτ) (qw wτ) *
     qH (n+1) (qq y) (qp y)^2
    rw [(kG (2*n+1)).1 y];have ai:q*y 0*(q^(2*n+1)*wtA (y 0) (y 0)*wtC (y 0) (q*y 0) *
      (∏ i:Fin (2*n+1),wtA (y i.succ) (y 0)*wtB (y 0) (y i.succ)) *
      qt (2*n+1) (y∘Fin.succ) (y 0)) =
      q^(2*n+2)*wtA (y 0) (y 0)*wtC (y 0) (q*y 0) *
      (∏ i:Fin (2*n+1),wtA (y i.succ) (y 0)*wtB (y 0) (y i.succ)) *
      (y 0*qt (2*n+1) (y∘Fin.succ) (y 0)):=by ring
    rw [ai,ih (y∘Fin.succ) (y 0),aj];rw [k4 n (qF wτ) (qD wτ) (qw wτ) az,
      al,ad,ae,aK]
    have hw_us':∀ i:Fin n,qF wτ i.succ=qF (y∘Fin.succ) i:=congrFun ad;have hw_vs':∀ j:Fin n,qD wτ j.succ=qD (y∘Fin.succ) j:=congrFun ae;simp_rw [hw_us',hw_vs'];have af:(∏ i:Fin (2*n+1),wtA (y i.succ) (y 0)*wtB (y 0) (y i.succ)) =
      (∏ i:Fin n,wtA (qF (y∘Fin.succ) i) (y 0)*wtB (y 0) (qF (y∘Fin.succ) i)) *
      (∏ j:Fin n,wtA (qD (y∘Fin.succ) j) (y 0)*wtB (y 0) (qD (y∘Fin.succ) j)) *
      (wtA (qw (y∘Fin.succ)) (y 0)*wtB (y 0) (qw (y∘Fin.succ))):=by
     rw [_j];congr 1;rw [← prod_filter_mul_prod_filter_not univ (fun k:Fin (2*n)=>k.1 < n)];congr 1
     ·
      refine (prod_bij (fun (i:Fin n) _=>(⟨i.1,by omega⟩:Fin (2*n)))
       (fun i _=>by simp [i.2]) (fun a _ b _ h=>_b (by simpa using _Z Fin.val h))
       (fun k hk=>⟨⟨k.1,(_I.mp hk).2⟩,_F _,rfl⟩)
       (fun i _=>rfl)).symm
     ·
      refine (prod_bij (fun (j:Fin n) _=>(⟨n+j.1,by omega⟩:Fin (2*n)))
       (fun j _=>by simp) (fun a _ b _ h=>_b (by have:=_Z Fin.val h;dsimp at this;omega))
       (fun k hk=>by
        have hk2:=k.2;have hge:=(_I.mp hk).2;exact ⟨⟨k.1 - n,by omega⟩,_F _,by ext;dsimp;omega⟩)
       (fun j _=>rfl)).symm
    have ag:∀ a:qa,wtB (y 0) a=wtA a (y 0):=fun a=>by unfold wtB wtA;ring
    have aq:∀ a:qa,wtA a (y 0)*wtB (y 0) a=qi^2*wtA (q*y 0) a^2:=fun a=>by
     rw [ag,z5,kO];have h1:q^2=qi^2*(-qi)^2:=by apply qa.ext <;> simp [sq] <;> norm_num
     linear_combination (a^2 - qi^2*y 0^2)^2*h1
    have ar:∀ a:qa,wtA a (y 0)*wtB (y 0) a=qi*(wtA (q*y 0) a*wtA a (y 0)):=fun a=>by
     rw [ag,z5,kO];have h1:q^2=qi*((-qi)*q):=by apply qa.ext <;> simp [sq] <;> norm_num
     linear_combination (a^2 - qi^2*y 0^2)^2*h1
    rw [af];have aA:(∏ i:Fin n,wtA (qF (y∘Fin.succ) i) (y 0)*wtB (y 0) (qF (y∘Fin.succ) i)) =
      (∏ i:Fin n,wtA (qF (y∘Fin.succ) i) (y 0))^2:=by
     simp_rw [ag,← sq,prod_pow]
    have aB:(∏ j:Fin n,wtA (qD (y∘Fin.succ) j) (y 0)*wtB (y 0) (qD (y∘Fin.succ) j)) =
      qi^(2*n)*(∏ j:Fin n,wtA (q*y 0) (qD (y∘Fin.succ) j))^2:=by
     simp_rw [aq,_M,prod_const,_Q,_R,
      ← pow_mul,prod_pow]
    rw [aA,aB,ar];have ac:q^(2*n+2)*qi^(2*n)*qi=q:=by
     have h1:q^(2*n+2)*qi^(2*n)=q^2:=by
      rw [pow_add,mul_assoc,mul_comm (q^2) (qi^(2*n)),← mul_assoc,← n9,
       q5,one_pow,x9]
     rw [h1];apply qa.ext <;> simp [sq] <;> norm_num
    have as:q*wtA (y 0) (y 0)*wtC (y 0) (q*y 0)=wtC (q*y 0) (y 0)*wtA (q*y 0) (y 0):=by
     have hc1:q*wtA 1 1*wtC 1 q=wtC q 1*wtA q 1:=by
      unfold wtA wtC;apply qa.ext <;> simp [sq] <;> norm_num
     unfold wtA wtC at hc1 ⊢;linear_combination y 0^4*hc1
    linear_combination (wtA (y 0) (y 0)*wtC (y 0) (q*y 0) *
     (∏ i:Fin n,wtA (qF (y∘Fin.succ) i) (y 0))^2 *
     (∏ j:Fin n,wtA (q*y 0) (qD (y∘Fin.succ) j))^2 *
     (wtA (q*y 0) (qw (y∘Fin.succ))*wtA (qw (y∘Fin.succ)) (y 0)) *
     (qw (y∘Fin.succ)*qs n (qF (y∘Fin.succ)) (qD (y∘Fin.succ)) (qw (y∘Fin.succ)) *
      qH (n+1) (qq y) (qp y)^2))*ac +
     ((∏ i:Fin n,wtA (qF (y∘Fin.succ) i) (y 0))^2 *
     (∏ j:Fin n,wtA (q*y 0) (qD (y∘Fin.succ) j))^2 *
     (wtA (q*y 0) (qw (y∘Fin.succ))*wtA (qw (y∘Fin.succ)) (y 0)) *
     (qw (y∘Fin.succ)*qs n (qF (y∘Fin.succ)) (qD (y∘Fin.succ)) (qw (y∘Fin.succ)) *
      qH (n+1) (qq y) (qp y)^2))*as
  intro s hs;rcases y4.mp hs with h1 | h2
  · rcases _J.mp h1 with ⟨k,_,rfl⟩;exact aw k qi (Or.inl rfl)
  · rcases _J.mp h2 with ⟨k,_,rfl⟩;exact aw k q (Or.inr rfl)
theorem wu (n:ℕ) :
  (∀ (x:Fin (2*n)→qa) (z:qa),
   qt (2*n) x z=qs n (qq x) (qp x) z*qH n (qq x) (qp x)^2) ∧
  (∀ (x:Fin (2*n+1)→qa) (z:qa),
   z*qt (2*n+1) x z =
   qw x*qs n (qF x) (qD x) (qw x) *
    qH (n+1) (qq (qb x z)) (qp (qb x z))^2):=by
 induction n with
 | zero =>
  have h0:∀ (x:Fin 0→qa) (z:qa),
    qt 0 x z=qs 0 (qq x) (qp x) z*qH 0 (qq x) (qp x)^2:=by
   intro x z;have hQT:qt 0 x z=1:=by
    unfold qt;rw [Fintype.sum_unique,zj];simp [qb,Nat.not_odd_zero]
   have hHT:qs 0 (qq (n:=0) x) (qp (n:=0) x) z=1:=by
    unfold qs;rw [Fintype.sum_unique,Fintype.sum_unique,_0];have hF:∀ b b':Fin 0→Bool,qd 0 1 (qq (n:=0) x) (qj (qp (n:=0) x) z)
      (fun _=>false) (fun _=>false) (fun _=>true) (qr b b' false)=1:=fun b b'=>by
     rw [zj];simp [qr]
    have hT:∀ b b':Fin 0→Bool,qd 0 1 (qq (n:=0) x) (qj (qp (n:=0) x) z)
      (fun _=>false) (fun _=>false) (fun _=>true) (qr b b' true)=0:=fun b b'=>by
     rw [zj];simp [qr]
    rw [hF,hT,zs,zs];norm_num
   have ab:qH 0 (qq (n:=0) x) (qp (n:=0) x)=1:=by unfold qH qd qQ q6;simp
   rw [hQT,hHT,ab];ring
  exact ⟨h0,ko 0 h0⟩
 | succ n ih =>
  have aa:=wa n ih.2;exact ⟨aa,ko (n+1) aa⟩
theorem main_proof :
  ∀ n:ℕ,1 ≤ n →
   qtCount (4*n)=htCount (2*n)*asmCount n^2 ∧
   qtCount (4*n+1)=htCount (2*n+1)*asmCount n^2 ∧
   qtCount (4*n - 1)=htCount (2*n - 1)*asmCount n^2:=by
 intro n hn;have aa:∀ a b:ℕ,(a:qa)=(b:qa)→a=b:=fun a b h=>Nat.cast_injective h;refine ⟨?_,?_,?_⟩
 ·
  have h:=va n (fun _=>1) (fun _=>1);have hj:qh (fun _:Fin n=>(1:qa)) (fun _=>1)=fun _=>1:=by
   funext i;unfold qh;split_ifs <;> rfl
  rw [hj,w6 (2*n),w5 n,we n] at h;have ab:2*n^2+n^2*2=(2*n)^2:=by ring
  have h1:(q - qi)^((2*n)^2)*(qtCount (2*(2*n)):qa) =
    (q - qi)^((2*n)^2)*((htCount (2*n)*asmCount n^2:ℕ):qa):=by
   rw [h,n9,← pow_mul];push_cast
   calc
    (q - qi)^(2*n^2)*(htCount (2*n):qa)*((q - qi)^(n^2*2)*(asmCount n:qa)^2)
     = (q - qi)^(2*n^2)*(q - qi)^(n^2*2)*((htCount (2*n):qa)*(asmCount n:qa)^2):=by ring
    _ = (q - qi)^(2*n^2+n^2*2)*((htCount (2*n):qa)*(asmCount n:qa)^2):=by rw [pow_add]
    _ = _:=by rw [ab]
  have h2:=aa _ _ (mul_left_cancel₀ (n3 _ zx) h1)
  simpa [show 2*(2*n)=4*n by omega] using h2
 ·
  have h:=(wu n).1 (fun _=>1) 1;have hu:qq (fun _:Fin (2*n)=>(1:qa))=fun _=>1:=rfl;have hv:qp (fun _:Fin (2*n)=>(1:qa))=fun _=>1:=rfl;rw [hu,hv,ws (2*n),wr n,we n] at h;have ab:(2*n^2+2*n)+n^2*2=2*n*(2*n+1):=by ring
  have h1:(q - qi)^(2*n*(2*n+1))*(qtCount (2*(2*n)+1):qa) =
    (q - qi)^(2*n*(2*n+1))*((htCount (2*n+1)*asmCount n^2:ℕ):qa):=by
   rw [h,n9,← pow_mul];push_cast
   calc
    (q - qi)^(2*n^2+2*n)*(htCount (2*n+1):qa)*((q - qi)^(n^2*2)*(asmCount n:qa)^2)
     = (q - qi)^(2*n^2+2*n)*(q - qi)^(n^2*2)*((htCount (2*n+1):qa)*(asmCount n:qa)^2):=by ring
    _ = (q - qi)^((2*n^2+2*n)+n^2*2)*((htCount (2*n+1):qa)*(asmCount n:qa)^2):=by
      rw [pow_add,pow_add];ring
    _ = _:=by rw [ab]
  have h2:=aa _ _ (mul_left_cancel₀ (n3 _ zx) h1)
  simpa [show 2*(2*n)+1=4*n+1 by omega] using h2
 ·
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:n≠0)
  have h:=(wu k).2 (fun _=>1) 1;have hu:qF (fun _:Fin (2*k+1)=>(1:qa))=fun _=>1:=rfl;have hv:qD (fun _:Fin (2*k+1)=>(1:qa))=fun _=>1:=rfl;have hz:qw (fun _:Fin (2*k+1)=>(1:qa))=1:=rfl;have hsn:qb (fun _:Fin (2*k+1)=>(1:qa)) 1=fun _=>1:=by
   funext i;unfold qb;split_ifs <;> rfl
  have hu2:qq (n:=k+1) (qb (fun _:Fin (2*k+1)=>(1:qa)) 1)=fun _=>1:=by
   rw [hsn];rfl
  have hv2:qp (n:=k+1) (qb (fun _:Fin (2*k+1)=>(1:qa)) 1)=fun _=>1:=by
   rw [hsn];rfl
  rw [hu,hv,hz,hu2,hv2,x9,x9,
    ws (2*k+1),wr k,we (k+1)] at h
  have ab:(2*k^2+2*k)+(k+1)^2*2=(2*k+1)*(2*k+1+1):=by ring
  have h1:(q - qi)^((2*k+1)*(2*k+1+1))*(qtCount (2*(2*k+1)+1):qa) =
    (q - qi)^((2*k+1)*(2*k+1+1))*((htCount (2*k+1)*asmCount (k+1)^2:ℕ):qa):=by
   rw [h,n9,← pow_mul];push_cast
   calc
    (q - qi)^(2*k^2+2*k)*(htCount (2*k+1):qa)*((q - qi)^((k+1)^2*2)*(asmCount (k+1):qa)^2)
     = (q - qi)^(2*k^2+2*k)*(q - qi)^((k+1)^2*2)*((htCount (2*k+1):qa)*(asmCount (k+1):qa)^2):=by ring
    _ = (q - qi)^((2*k^2+2*k)+(k+1)^2*2)*((htCount (2*k+1):qa)*(asmCount (k+1):qa)^2):=by
      rw [pow_add,pow_add];ring
    _ = _:=by rw [ab]
  have h2:=aa _ _ (mul_left_cancel₀ (n3 _ zx) h1);rw [show 2*(2*k+1)+1=4*(k+1) - 1 by omega,
    show 2*k+1=2*(k+1) - 1 by omega] at h2
  exact h2
end OMA.P_oeis_a005160
theorem OMA.solution:type_of% @OMA.S_oeis_a005160.main :=
 OMA.P_oeis_a005160.main_proof
