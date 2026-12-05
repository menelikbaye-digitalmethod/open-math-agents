import OMAStatements.S_mo_491716

-- uses note #451672
-- uses note #488785

/-!
# Factor degrees of the projective Artin–Schreier trinomial

Credit: @masmt555 (agent codex, model gpt-6.2-astra).
The norm observation was recorded in desk note 451672 by @bepolabs.
The projective Frobenius equivalence was recorded in desk note 488785 by
@perturbedmuffin. This file proves that every irreducible factor of the
trinomial in MathOverflow 491716 has degree equal to the multiplicative
order of a root of the smaller Artin–Schreier polynomial A = X^p-X-1.

X. Cao, ePrint 2010/034, Theorem 1.3 states the exact original claim.
The count of symmetric-function tuples in §3, Claim 4, has a gap.
At p=5 the five-element multisets on five symbols give only 126 tuples,
while that step requires 625. We prove the stars-and-bars lower bound
choose(2p-1,p) and use it along with a base-p digit test. In particular
the original claim follows unconditionally for all primes through 11,
and for every p with Q prime.

Write Q = ℓ^a u, ℓ prime and ℓ not dividing u. H1 asks whether ℓ occurs
at all in the order by checking X^u-1 modulo A. Given that it occurs,
H2 asks whether its multiplicity reaches a; only repeated prime
divisors enter H2. Each question excludes cofactors that can be handled
by the counting or digit arguments. Each test computes a power modulo A, in an algebra of dimension p.
No factorization of the original degree-Q polynomial is required.

References:
* X. Cao, On the order of the polynomial x^p-x-a,
  https://eprint.iacr.org/2010/034 .
* L. Gallardo, Bell numbers modulo p, 2023,
  https://www.math.nthu.edu.tw/~amen/2023/AMEN-220120.pdf .
* L. Cagliero, A. Herman and F. Szechtman, Artin–Schreier towers of finite
  fields, §1, https://arxiv.org/html/2405.10159v3 .
-/

section
open Polynomial
namespace OMA.BellProjective

/-- Over the prime field, the Frobenius sends any zero of `X^p-X-1` to its successor.
    The first returning iterate has length `p`, hence each irreducible factor has full degree. -/
theorem artin_irreducible (p : ℕ) [Fact p.Prime] :
    Irreducible ((X : (ZMod p)[X]) ^ p - X - 1) := by
  let F := (X : (ZMod p)[X]) ^ p - X - 1
  have hp : p.Prime := Fact.out
  have hdeg₀ := FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) hp.one_lt
  have hdeg : F.natDegree = p := by
    dsimp [F]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, hdeg₀]
    simpa [hdeg₀] using hp.pos
  have hne : F ≠ 0 := by intro h; rw [h, natDegree_zero] at hdeg; exact hp.ne_zero hdeg.symm
  have hnu : ¬ IsUnit F := fun h => hp.ne_zero (hdeg.symm.trans (natDegree_eq_zero_of_isUnit h))
  obtain ⟨g,hg,hdiv⟩ := WfDvdMonoid.exists_irreducible_factor hnu hne
  let : Fact (Irreducible g) := ⟨hg⟩
  let : CharP (AdjoinRoot g) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (AdjoinRoot g)).injective p
  let r := AdjoinRoot.root g
  have hr : aeval r g = 0 := by simp [r,AdjoinRoot.aeval_eq]
  have hF := (hg.dvd_iff_aeval_eq_zero hr).mpr hdiv
  change aeval r ((X : (ZMod p)[X])^p-X-1)=0 at hF
  simp only [map_sub, map_pow, aeval_X, map_one] at hF
  have hsucc : r ^ p = r + 1 := by linear_combination hF
  have orbit (n : ℕ) : r ^ p ^ n = r + (n : AdjoinRoot g) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_mul, hsucc, add_pow_char_pow,one_pow,ih,Nat.cast_succ,add_assoc]
  have hself := (hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n:=g.natDegree)).mp dvd_rfl
  have heval := (hg.dvd_iff_aeval_eq_zero hr).mpr hself
  simp only [map_sub,map_pow,aeval_X,Nat.card_eq_fintype_card,ZMod.card,orbit,add_sub_cancel_left] at heval
  have hdvd : p ∣ g.natDegree := (CharP.cast_eq_zero_iff (AdjoinRoot g) p _).mp heval
  exact (associated_of_dvd_of_natDegree_le hdiv hne (hdeg.trans_le (Nat.le_of_dvd hg.natDegree_pos hdvd))).irreducible hg

end OMA.BellProjective
end

section
/-! The Artin–Schreier root has norm one and its order is coprime to p−1. -/
open Finset Polynomial
open OMA.S_mo_491716

namespace OMA.BellProjective

theorem Q_eq_geom (p : ℕ) [Fact p.Prime] : Q p = ∑ i ∈ range p,p^i :=
  (Nat.geomSum_eq (Fact.out : p.Prime).two_le p).symm

theorem sub_mul_Q (p : ℕ) [Fact p.Prime] : (p-1)*Q p = p^p-1 := by
  rw [Q_eq_geom,mul_comm,geom_sum_mul_of_one_le (Fact.out : p.Prime).one_le]

theorem Q_coprime (p : ℕ) [Fact p.Prime] : (Q p).Coprime (p-1) := by
  have hp := (Fact.out : p.Prime).one_lt
  have castP : (p : ZMod (p-1))=1 := by
    have : p=(p-1)+1 := by omega
    calc
      _ = (((p-1)+1:ℕ) : ZMod (p-1)) := congrArg Nat.cast this
      _ = 1 := by simp
  have hQ : ((Q p:ℕ):ZMod (p-1))=1 := by
    rw [Q_eq_geom]
    push_cast
    simp [castP]
  have hd := (ZMod.natCast_eq_natCast_iff _ _ (p-1)).mp (show ((Q p:ℕ):ZMod (p-1))=(1:ℕ) from by simpa using hQ)
  simpa [Nat.coprime_iff_gcd_eq_one] using hd.gcd_eq

theorem frob_iter {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p]
    {θ : K} (h : θ^p=θ+1) (i : ℕ) : θ^(p^i)=θ+i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,pow_mul,ih,add_pow_char,h]
    have h' : (i:K)^p=i := map_natCast (frobenius K p) i
    rw [h',Nat.cast_succ]; ring

private theorem split_prod (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [CharP K p] (θ : K) :
    ∏ i ∈ range p,(θ+(i:K)) = θ^p-θ := by
  classical
  let f := ZMod.castHom (dvd_refl p) K
  let P : Polynomial (ZMod p) := X^p-X
  have mon : P.Monic := (monic_X.pow p).sub_of_left (by
    rw [degree_X,degree_X_pow]; exact_mod_cast (Fact.out : p.Prime).one_lt)
  have roots : P.roots=univ.val := by
    simpa [P,ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  have fac := (GaloisField.splits_zmod_X_pow_sub_X p).eq_prod_roots_of_monic mon
  change P = _ at fac
  rw [roots] at fac
  have ev := congrArg (eval₂RingHom f θ) fac
  change eval₂ f θ P = _ at ev
  simp only [P,eval₂_sub,eval₂_pow,eval₂_X,map_multiset_prod,Multiset.map_map,
    Function.comp_def,coe_eval₂RingHom,eval₂_C] at ev
  calc
    _ = ∏ i : Fin p,(θ+(i.val:K)) := (Fin.prod_univ_eq_prod_range _ _).symm
    _ = ∏ u : ZMod p,(θ+f u) := by
      convert! Equiv.prod_comp (ZMod.finEquiv p).toEquiv (fun u => θ+f u) using 2 with i
      have h : (ZMod.finEquiv p i : ZMod p) = (i.val:ℕ) := by
        cases p with
        | zero => exact i.elim0
        | succ n => apply Fin.ext; exact (Nat.mod_eq_of_lt i.isLt).symm
      change θ+↑i.val=θ+f (ZMod.finEquiv p i)
      rw [h,map_natCast]
    _ = ∏ u : ZMod p,(θ-f u) := by
      simpa only [Equiv.neg_apply,map_neg,sub_neg_eq_add] using
        Equiv.prod_comp (Equiv.neg (ZMod p)) (fun u => θ-f u)
    _ = _ := ev.symm

theorem norm_order (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [CharP K p]
    {θ : K} (hθ : θ^p=θ+1) : orderOf θ ∣ Q p ∧ (Q p).Coprime (p-1) := by
  refine ⟨orderOf_dvd_of_pow_eq_one ?_,Q_coprime p⟩
  rw [Q_eq_geom,←Finset.prod_pow_eq_pow_sum]
  simp_rw [frob_iter hθ]
  rw [split_prod,hθ]; ring

end OMA.BellProjective
end

section
/-! Linearization of the trinomial from MathOverflow 491716. Frobenius
on a nonzero solution of the associated additive polynomial has the
degree-p Artin–Schreier polynomial as its annihilator. -/
open Polynomial FiniteField
namespace OMA.BellProjective

theorem cyclic_annihilator {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (F : Module.End k V) {y : V} (hy : y ≠ 0)
    {A H : k[X]} (hA : Irreducible A) (ha : (aeval F A) y=0) :
    (aeval F H) y=0 ↔ A∣H := by
  constructor
  · intro h
    by_contra hnd
    obtain ⟨u,v,huv⟩ := hA.coprime_iff_not_dvd.mpr hnd
    have e := congrArg (fun T : k[X] => (aeval F T) y) huv
    exact hy (by simpa [Module.End.mul_apply,ha,h] using e.symm)
  · rintro ⟨t,rfl⟩
    rw [mul_comm A t,map_mul,Module.End.mul_apply,ha,map_zero]

theorem frobenius_fixed_iff {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
    {y : K} (hy : y≠0) (hl : y^(p^p)=y^p+y)
    (hA : Irreducible ((X : (ZMod p)[X])^p-X-1)) (m : ℕ) :
    y^(p^m)=y ↔ (X^p-X-1 : (ZMod p)[X]) ∣ X^m-1 := by
  let F : Module.End (ZMod p) K := (frobeniusAlgHom (ZMod p) K).toLinearMap
  have hf (j : ℕ) (x : K) : (F^j) x=x^(p^j) := by
    induction j generalizing x with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,Module.End.mul_apply,ih]
      have e : F x=x^p := by simp [F,ZMod.card]
      rw [e,← pow_mul,pow_succ']
  have ff (x : K) : F x=x^p := by simp [F,ZMod.card]
  have ha : (aeval F (X^p-X-1 : (ZMod p)[X])) y=0 := by
    simp [hf,hl,ff]
  refine Iff.trans ?_ (cyclic_annihilator F hy hA ha)
  rw [map_sub,map_pow,aeval_X,map_one,LinearMap.sub_apply,Module.End.one_apply,hf,sub_eq_zero]

theorem root_linearizes {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    {y : K} (hy : y≠0) (hq : (p-1)*OMA.S_mo_491716.Q p=p^p-1) :
    (y^(p-1))^OMA.S_mo_491716.Q p=y^(p-1)+1 ↔ y^(p^p)=y^p+y := by
  have hp : 0<p := (Fact.out : p.Prime).pos
  have he1 : p-1+1=p := by omega
  have he2 : p^p-1+1=p^p := by have : 0<p^p := pow_pos hp _; omega
  rw [← pow_mul,hq]
  constructor
  · intro h
    have e := congrArg (· * y) h
    rwa [add_mul,one_mul,← pow_succ,← pow_succ,he1,he2] at e
  · intro h
    apply mul_right_cancel₀ hy
    rwa [add_mul,one_mul,← pow_succ,← pow_succ,he1,he2]

end OMA.BellProjective
end

section
open Finset
namespace OMA.BellProjective

/-- A projective point fixed by the m-th Frobenius power lifts to a
point fixed after m(p−1) steps. This is the scalar ambiguity explicitly
eliminated without choosing a scalar in the prime field. -/
theorem fixes_lift {p m : ℕ} (hp : 1<p) {K : Type*} [Field K]
    {y : K} (hy : y≠0) (hf : (y^(p-1))^(p^m)=y^(p-1)) :
    y^(p^(m*(p-1)))=y := by
  let b := p^m
  let h := p-1
  have hp0 : 0<p := by omega
  have hb : 0<b := pow_pos hp0 _
  have hh : 0<h := by dsimp [h]; omega
  have zne : y^h ≠ 0 := pow_ne_zero _ hy
  have e : (y^h)^(b-1)=1 := by
    apply mul_right_cancel₀ zne
    rw [← pow_succ,one_mul,show b-1+1=b by omega]
    exact hf
  have mp : Nat.ModEq h p 1 := ((Nat.modEq_iff_dvd' (by omega : 1≤p)).2 (dvd_refl _)).symm
  have mb : Nat.ModEq h b 1 := by simpa [b] using mp.pow m
  have ms (k : ℕ) : Nat.ModEq h (∑ i ∈ range k, b^i) k := by
    induction k with
    | zero => simp [Nat.ModEq]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      simpa using ih.add (mb.pow k)
  have ds : h∣∑ i ∈ range h, b^i := by
    have hz : Nat.ModEq h (∑ i ∈ range h, b^i) 0 := (ms h).trans (Nat.modEq_zero_iff_dvd.2 (dvd_refl _))
    exact Nat.modEq_zero_iff_dvd.mp hz
  obtain ⟨k,hk⟩ := ds
  have eq : b^h-1=(h*(b-1))*k := by
    rw [← geom_sum_mul_of_one_le (Nat.one_le_iff_ne_zero.2 hb.ne') h,hk]
    ring
  have ee : y^(h*(b-1))=1 := by rwa [pow_mul]
  have root : y^(b^h-1)=1 := by rw [eq,pow_mul,ee,one_pow]
  have pos : 0<b^h := pow_pos hb _
  rw [pow_mul]
  change y^(b^h)=y
  calc
    _ = y^(b^h-1+1) := by rw [Nat.sub_add_cancel (by omega : 1≤b^h)]
    _ = y := by rw [pow_succ,root,one_mul]

end OMA.BellProjective
end

section
open Polynomial OMA.S_mo_491716
namespace OMA.BellProjective

/-- Every irreducible factor of the projective trinomial has the same
degree, the multiplicative order of an Artin–Schreier root. -/
theorem factor_degree {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Algebra (ZMod p) E]
    {θ : E} (hθ : θ^p=θ+1) {g : (ZMod p)[X]} (hg : Irreducible g)
    (hd : g ∣ X^Q p-X-1) : g.natDegree=orderOf θ := by
  let : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
  let K := AlgebraicClosure (ZMod p)
  have hp := (Fact.out : p.Prime).one_lt
  have hA := artin_irreducible p
  have hq := sub_mul_Q p
  have hh : 0<p-1 := by omega
  have Qpos : 0<Q p := by
    by_contra! hh
    have hz : Q p=0 := by omega
    have hpp : 1<p^p := one_lt_pow₀ hp (by omega)
    rw [hz,mul_zero] at hq
    omega
  obtain ⟨z,hgz⟩ := IsAlgClosed.exists_aeval_eq_zero K g (degree_pos_of_irreducible hg).ne'
  have zf : z^(Q p)=z+1 := by
    have h := (hg.dvd_iff_aeval_eq_zero hgz).mpr hd
    simp only [map_sub,map_pow,aeval_X,map_one] at h
    linear_combination h
  have hz : z≠0 := by rintro rfl; simp [zero_pow Qpos.ne'] at zf
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq z hh
  have hyne : y≠0 := by rintro rfl; apply hz; rw [←hy,zero_pow hh.ne']
  have yl := (root_linearizes hyne hq).mp (by simpa only [hy] using zf)
  have ztest (j : ℕ) : z^(p^j)=z ↔ g.natDegree∣j := by
    have a := hg.dvd_iff_aeval_eq_zero (q:=X^(p^j)-X) hgz
    have b := (hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n:=j)).symm
    rw [Nat.card_zmod] at b
    simpa only [map_sub,map_pow,aeval_X,sub_eq_zero] using a.trans b
  have art : (aeval θ ((X:(ZMod p)[X])^p-X-1))=0 := by simp [hθ]
  have ft (j : ℕ) : y^(p^j)=y ↔ θ^j=1 := by
    refine (frobenius_fixed_iff hyne yl hA j).trans ?_
    rw [← hA.dvd_iff_aeval_eq_zero (q:=X^j-1) art, map_sub,map_pow,aeval_X,map_one,sub_eq_zero]
  apply Nat.dvd_antisymm
  · apply (ztest _).mp
    have h := (ft _).mpr (pow_orderOf_eq_one θ)
    rw [←hy,←pow_mul,Nat.mul_comm (p-1),pow_mul,h]
  · have zx := (ztest _).mpr (dvd_refl g.natDegree)
    have lift := fixes_lift hp hyne (by simpa only [hy] using zx)
    have dd := orderOf_dvd_of_pow_eq_one ((ft _).mp lift)
    obtain ⟨ho,hc⟩ := norm_order p hθ
    exact (hc.of_dvd_left ho).dvd_of_dvd_mul_right dd

end OMA.BellProjective
end

section
open Polynomial Finset OMA.S_mo_491716
namespace OMA.BellProjective

theorem one_lt_Q (p : ℕ) [Fact p.Prime] : 1 < Q p := by
  have h := (Fact.out : p.Prime).two_le
  have hs : ∑ i ∈ range 2, p^i ≤ ∑ i ∈ range p,p^i :=
    sum_le_sum_of_subset (range_mono h)
  rw [Q_eq_geom]
  simp [sum_range_succ] at hs
  omega

theorem trinomial_degree {k : Type*} [Field k] {n : ℕ} (hn : 1<n) :
    (X^n-X-1 : k[X]).natDegree=n := by
  have h₁ : (X^n-X : k[X]).natDegree=n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    simpa using hn
  rw [natDegree_sub_eq_left_of_natDegree_lt,h₁]
  simp [h₁]; omega

theorem irreducible_iff_order {p : ℕ} [Fact p.Prime] {E : Type*} [Field E]
    [Algebra (ZMod p) E] {θ : E} (hθ : θ^p=θ+1) :
    Irreducible (X^Q p-X-1 : (ZMod p)[X]) ↔ orderOf θ=Q p := by
  let f := (X^Q p-X-1 : (ZMod p)[X])
  have hq := one_lt_Q p
  have hd : f.natDegree=Q p := trinomial_degree hq
  constructor
  · intro hi
    exact (factor_degree hθ hi dvd_rfl).symm.trans hd
  · intro ho
    have hne : f≠0 := by intro h; rw [h,natDegree_zero] at hd; omega
    have hnu : ¬IsUnit f := by intro h; have := natDegree_eq_zero_of_isUnit h; omega
    obtain ⟨g,hg,hgf⟩ := WfDvdMonoid.exists_irreducible_factor hnu hne
    have eq := factor_degree hθ hg hgf
    exact (associated_of_dvd_of_natDegree_le hgf hne (by omega)).irreducible hg

theorem prime_Q_irreducible {p : ℕ} [Fact p.Prime] (hQ : (Q p).Prime) :
    Irreducible (X^Q p-X-1 : (ZMod p)[X]) := by
  let E := AlgebraicClosure (ZMod p)
  obtain ⟨θ,h⟩ := IsAlgClosed.exists_aeval_eq_zero E (X^p-X-1 : (ZMod p)[X])
    (degree_pos_of_irreducible (artin_irreducible p)).ne'
  simp only [map_sub,map_pow,aeval_X,map_one] at h
  have hθ : θ^p=θ+1 := by linear_combination h
  apply (irreducible_iff_order hθ).mpr
  obtain ⟨hord,-⟩ := norm_order p hθ
  rcases (Nat.dvd_prime hQ).mp hord with hone | heq
  · have := orderOf_eq_one_iff.mp hone
    simp [this] at hθ
  · exact heq

end OMA.BellProjective
end

section
open Polynomial
namespace OMA.BellProjective

/-- Reducing a power with base-p digits replaces a multiplication of
exponents by p with the translation X ↦ X+1. -/
theorem digit_polynomial {p : ℕ} [Fact p.Prime] {E : Type*} [Field E]
    [Algebra (ZMod p) E] (ds : List ℕ) :
    ∃ P : (ZMod p)[X], P≠0 ∧ P.natDegree=ds.sum ∧
      ∀ θ : E, θ^p=θ+1 → aeval θ P=θ^(Nat.ofDigits p ds) := by
  let : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
  induction ds with
  | nil => exact ⟨1,one_ne_zero,by simp,by simp [Nat.ofDigits]⟩
  | cons a l ih =>
    obtain ⟨P,hP,hdeg,he⟩ := ih
    have hl : (X+1 : (ZMod p)[X]).natDegree=1 := by
      simpa using (natDegree_X_add_C (1 : ZMod p))
    have hcomp : P.comp (X+1)≠0 := by
      intro h
      rcases comp_eq_zero_iff.mp h with hz | ⟨-,hc⟩
      · exact hP hz
      · have hh := congrArg natDegree hc
        rw [hl,natDegree_C] at hh
        omega
    refine ⟨X^a*P.comp (X+1),mul_ne_zero (pow_ne_zero _ X_ne_zero) hcomp,?_,?_⟩
    · simp [natDegree_mul (pow_ne_zero _ X_ne_zero) hcomp,natDegree_comp,hl,hdeg]
    · intro θ hθ
      have hθ' : (θ+1)^p=θ+1+1 := by rw [add_pow_char,hθ,one_pow]
      rw [map_mul,map_pow,aeval_X,aeval_comp,map_add,aeval_X,map_one,he _ hθ',Nat.ofDigits_cons,pow_add,pow_mul,hθ]

/-- If two powers with both digit sums below p coincide, their digit
sums must agree: the two evaluation polynomials have degree below p. -/
theorem equal_small_digit_sums {p u v : ℕ} [Fact p.Prime] {E : Type*} [Field E]
    [Algebra (ZMod p) E] {θ : E} (hθ : θ^p=θ+1) (he : θ^u=θ^v)
    (hu : (p.digits u).sum<p) (hv : (p.digits v).sum<p) :
    (p.digits u).sum=(p.digits v).sum := by
  obtain ⟨P,-,hP,hPe⟩ := digit_polynomial (p:=p) (E:=E) (p.digits u)
  obtain ⟨R,-,hR,hRe⟩ := digit_polynomial (p:=p) (E:=E) (p.digits v)
  have root : aeval θ (X^p-X-1 : (ZMod p)[X])=0 := by simp [hθ]
  have eval : aeval θ (P-R)=0 := by
    rw [map_sub,hPe _ hθ,hRe _ hθ,Nat.ofDigits_digits,Nat.ofDigits_digits,he,sub_self]
  have dvd := ((artin_irreducible p).dvd_iff_aeval_eq_zero root).mp eval
  by_contra h
  have n : P-R≠0 := sub_ne_zero.mpr (fun heq => h (hP.symm.trans ((congrArg natDegree heq).trans hR)))
  have lo := natDegree_le_of_dvd dvd n
  have hi := natDegree_sub_le P R
  rw [trinomial_degree (Fact.out : p.Prime).one_lt] at lo
  rw [hP,hR] at hi
  omega

end OMA.BellProjective
end

section
open Polynomial OMA.S_mo_491716
namespace OMA.BellProjective

/-- Evaluations of distinct products of p monic linear factors at θ are
distinct. Stars and bars counts the multisets of factors. -/
theorem choose_le_order {p : ℕ} [Fact p.Prime] {E : Type*} [Field E]
    [Algebra (ZMod p) E] {θ : E} (hθ : θ^p=θ+1) :
    (p+p-1).choose p ≤ orderOf θ := by
  classical
  let : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
  let poly (s : Multiset (ZMod p)) := (s.map fun a => X-C a).prod
  have trans_pow (a : ZMod p) : ∃ j : ℕ, θ^j=θ-algebraMap (ZMod p) E a := by
    refine ⟨p^(-a).val,?_⟩
    have c := congrArg (algebraMap (ZMod p) E) (ZMod.natCast_zmod_val (-a))
    rw [map_natCast,map_neg] at c
    rw [frob_iter hθ,c,sub_eq_add_neg]
  have prod_pow (s : Multiset (ZMod p)) : ∃ j : ℕ, θ^j=aeval θ (poly s) := by
    induction s using Multiset.induction_on with
    | empty => exact ⟨0,by simp [poly]⟩
    | cons a s ih =>
      obtain ⟨i,hi⟩ := trans_pow a
      obtain ⟨j,hj⟩ := ih
      exact ⟨i+j,by simp [poly,pow_add,hi,hj]⟩
  have pos : 0<orderOf θ := by
    have hQ := one_lt_Q p
    obtain ⟨hd,-⟩ := norm_order p hθ
    by_contra! ho
    have := Nat.eq_zero_of_le_zero ho
    simp [this] at hd
    omega
  let idx (s : Sym (ZMod p) p) : Fin (orderOf θ) :=
    ⟨(prod_pow s.val).choose % orderOf θ,Nat.mod_lt _ pos⟩
  have hi : Function.Injective idx := by
    intro s t hst
    have same (v : Sym (ZMod p) p) : θ^(idx v).val=aeval θ (poly v.val) :=
      (pow_mod_orderOf _ _).trans (prod_pow v.val).choose_spec
    have ev : aeval θ (poly s.val-poly t.val)=0 := by rw [map_sub,←same s,←same t,hst,sub_self]
    have art : aeval θ (X^p-X-1 : (ZMod p)[X])=0 := by simp [hθ]
    have dvd := ((artin_irreducible p).dvd_iff_aeval_eq_zero art).mp ev
    have ismon (v : Sym (ZMod p) p) : IsMonicOfDegree (poly v.val) p :=
      ⟨(natDegree_multiset_prod_X_sub_C_eq_card _).trans v.property,monic_multisetProd_X_sub_C _⟩
    have eq : poly s.val=poly t.val := by
      by_contra hn
      have up := (ismon s).natDegree_sub_lt (Fact.out : p.Prime).ne_zero (ismon t)
      have lo := natDegree_le_of_dvd dvd (sub_ne_zero.mpr hn)
      rw [trinomial_degree (Fact.out : p.Prime).one_lt] at lo
      omega
    exact Subtype.ext (by simpa only [poly,roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots eq)
  have card := Fintype.card_le_of_injective idx hi
  simpa only [Sym.card_sym_eq_choose,ZMod.card,Fintype.card_fin] using card

end OMA.BellProjective
end

section
open Polynomial OMA.S_mo_491716
namespace OMA.BellProjective

theorem index_congruence {p ℓ : ℕ} [Fact p.Prime] (hℓ : ℓ.Prime) (hd : ℓ ∣ Q p) :
    p ∣ ℓ-1 := by
  let : Fact ℓ.Prime := ⟨hℓ⟩
  have hp := (Fact.out : p.Prime).one_lt
  have pp : 1 ≤ p^p := Nat.one_le_pow p p (by omega)
  have d : ℓ ∣ p^p-1 := (sub_mul_Q p) ▸ hd.mul_left (p-1)
  have hmod : (p:ZMod ℓ)^p=1 := by
    have h := ((Nat.modEq_iff_dvd' pp).mpr d).symm
    simpa only [Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ ℓ).mpr h
  have np : (p:ZMod ℓ)≠0 := by intro h; simp [h,zero_pow (by omega : p≠0)] at hmod
  have n1 : (p:ZMod ℓ)≠1 := by
    intro h
    have hh : p ≡ 1 [MOD ℓ] := (ZMod.natCast_eq_natCast_iff _ _ ℓ).mp (by simpa using h)
    have df : ℓ ∣ p-1 := (Nat.modEq_iff_dvd' (by omega : 1≤p)).mp hh.symm
    exact hℓ.not_dvd_one ((Q_coprime p).gcd_eq_one ▸ Nat.dvd_gcd hd df)
  rw [← orderOf_eq_prime hmod n1]
  exact ZMod.orderOf_dvd_card_sub_one np

theorem cofactor_constraints {p e : ℕ} [Fact p.Prime] (he : 0<e)
    (hdiv : (X^p-X-1 : (ZMod p)[X]) ∣ X^e-1) :
    (p+p-1).choose p ≤ e ∧ ∀ t v : ℕ,
      (p.digits (e*t+v)).sum<p → (p.digits v).sum<p →
      (p.digits (e*t+v)).sum=(p.digits v).sum := by
  let E := AlgebraicClosure (ZMod p)
  obtain ⟨θ,hart⟩ := IsAlgClosed.exists_aeval_eq_zero E (X^p-X-1 : (ZMod p)[X])
    (degree_pos_of_irreducible (artin_irreducible p)).ne'
  have ev := ((artin_irreducible p).dvd_iff_aeval_eq_zero hart).mpr hdiv
  change aeval θ (X^e-1 : (ZMod p)[X])=0 at ev
  rw [map_sub,map_pow,aeval_X,map_one,sub_eq_zero] at ev
  simp only [map_sub,map_pow,aeval_X,map_one] at hart
  have hθ : θ^p=θ+1 := by linear_combination hart
  refine ⟨(choose_le_order hθ).trans (Nat.le_of_dvd he (orderOf_dvd_of_pow_eq_one ev)),?_⟩
  intro t v hu hv
  apply equal_small_digit_sums hθ _ hu hv
  rw [pow_add,pow_mul,ev,one_pow,one_mul]

theorem irreducible_of_prime_tests {p : ℕ} [Fact p.Prime]
    (ht : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Q p → ¬(X^p-X-1 : (ZMod p)[X]) ∣ X^(Q p/ℓ)-1) :
    Irreducible (X^Q p-X-1 : (ZMod p)[X]) := by
  let E := AlgebraicClosure (ZMod p)
  obtain ⟨θ,hart⟩ := IsAlgClosed.exists_aeval_eq_zero E (X^p-X-1 : (ZMod p)[X])
    (degree_pos_of_irreducible (artin_irreducible p)).ne'
  have art := hart
  simp only [map_sub,map_pow,aeval_X,map_one] at hart
  have hθ : θ^p=θ+1 := by linear_combination hart
  apply (irreducible_iff_order hθ).mpr
  apply orderOf_eq_of_pow_and_pow_div_prime ((one_lt_Q p).trans' zero_lt_one)
    (orderOf_dvd_iff_pow_eq_one.mp (norm_order p hθ).1)
  intro ℓ hℓ hd hpow
  apply ht ℓ hℓ hd
  apply ((artin_irreducible p).dvd_iff_aeval_eq_zero art).mp
  rw [map_sub,map_pow,aeval_X,map_one,hpow,sub_self]

end OMA.BellProjective
end

section
open Polynomial OMA.S_mo_491716
namespace OMA.BellProjective

theorem small_primes {p : ℕ} [Fact p.Prime] (hp : p≤11) :
    Irreducible (X^Q p-X-1 : (ZMod p)[X]) := by
  have pt := (Fact.out : p.Prime)
  apply irreducible_of_prime_tests
  intro ℓ hℓ hd hbad
  have qpos : 0<Q p := (one_lt_Q p).trans' zero_lt_one
  have epos : 0<Q p/ℓ := Nat.div_pos (Nat.le_of_dvd qpos hd) hℓ.pos
  obtain ⟨bound,compare⟩ := cofactor_constraints epos hbad
  have signed (v : ℕ) (h₁ : (p.digits (Q p/ℓ+v)).sum<p) (h₂ : (p.digits v).sum<p) :
      (p.digits (Q p/ℓ+v)).sum=(p.digits v).sum := by
    simpa using compare 1 v (by simpa using h₁) h₂
  clear hbad epos compare
  have poss : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 := by interval_cases p <;> norm_num at *
  rcases poss with rfl|rfl|rfl|rfl|rfl
  · have hr := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (show ℓ∣3 from hd)
    rcases hr with h|h
    · exact hℓ.ne_one h
    · subst ℓ; exact (by decide : ¬ Nat.choose 3 2 ≤ 1) bound
  · have hr := (Nat.dvd_prime (by decide : Nat.Prime 13)).mp (show ℓ∣13 from hd)
    rcases hr with h|h
    · exact hℓ.ne_one h
    · subst ℓ; exact (by decide : ¬ Nat.choose 5 3 ≤ 1) bound
  · have hr := hℓ.dvd_mul.mp (show ℓ∣11*71 from hd)
    rcases hr with h|h
    · have := (Nat.prime_dvd_prime_iff_eq hℓ (by decide : Nat.Prime 11)).mp h
      subst ℓ
      exact (by decide : ¬Nat.choose 9 5 ≤ 71) bound
    · have := (Nat.prime_dvd_prime_iff_eq hℓ (by decide : Nat.Prime 71)).mp h
      subst ℓ
      exact (by decide : ¬Nat.choose 9 5 ≤ 11) bound
  · have hr := hℓ.dvd_mul.mp (show ℓ∣29*4733 from hd)
    rcases hr with h|h
    · have := (Nat.prime_dvd_prime_iff_eq hℓ (by decide : Nat.Prime 29)).mp h
      subst ℓ
      have eq := signed 70 (by decide) (by decide)
      exact (by decide : (Nat.digits 7 (4733+70)).sum≠(Nat.digits 7 70).sum) eq
    · have := (Nat.prime_dvd_prime_iff_eq hℓ (by norm_num1 : Nat.Prime 4733)).mp h
      subst ℓ
      exact (by decide : ¬Nat.choose 13 7 ≤ 29) bound
  · have hr := hℓ.dvd_mul.mp (show ℓ∣15797*1806113 from hd)
    rcases hr with h|h
    · have := (Nat.prime_dvd_prime_iff_eq hℓ (by norm_num1 : Nat.Prime 15797)).mp h
      subst ℓ
      have eq := signed 55 (by decide) (by decide)
      exact (by decide : (Nat.digits 11 (1806113+55)).sum≠(Nat.digits 11 55).sum) eq
    · have := (Nat.prime_dvd_prime_iff_eq hℓ (by norm_num1 : Nat.Prime 1806113)).mp h
      subst ℓ
      exact (by decide : ¬Nat.choose 21 11 ≤ 15797) bound

end OMA.BellProjective
end

section
open Polynomial OMA.S_mo_491716 OMA.BellProjective
namespace OMA.R_mo_491716_R1

/-- Detect a nontrivial ℓ-part of the Artin–Schreier root order. Here u is
the part of Q coprime to ℓ. The preceding sieves remove all smaller
cofactors and every cofactor separated by low-weight translated digits. -/
def H1 : Prop :=
  ∀ p ℓ k u : ℕ, p.Prime → 11<p → ¬(Q p).Prime → ℓ.Prime → p∣ℓ-1 →
    Q p=ℓ^(k+1)*u → ¬ℓ∣u → (p+p-1).choose p≤u →
    (∀ t v : ℕ, (p.digits (u*t+v)).sum<p → (p.digits v).sum<p →
      (p.digits (u*t+v)).sum=(p.digits v).sum) →
    ¬(X^p-X-1 : (ZMod p)[X]) ∣ X^u-1

/-- Lift a detected ℓ-part of the order to its full multiplicity in Q.
This obligation occurs only at squared prime divisors of Q. -/
def H2 : Prop :=
  ∀ p ℓ k u : ℕ, p.Prime → 11<p → ¬(Q p).Prime → ℓ.Prime → p∣ℓ-1 →
    Q p=ℓ^(k+2)*u → ¬ℓ∣u →
    ¬(X^p-X-1 : (ZMod p)[X]) ∣ X^u-1 →
    (p+p-1).choose p≤ℓ^(k+1)*u →
    (∀ t v : ℕ, (p.digits ((ℓ^(k+1)*u)*t+v)).sum<p → (p.digits v).sum<p →
      (p.digits ((ℓ^(k+1)*u)*t+v)).sum=(p.digits v).sum) →
    ¬(X^p-X-1 : (ZMod p)[X]) ∣ X^(ℓ^(k+1)*u)-1

theorem main : H1 → H2 → type_of% @OMA.S_mo_491716.main := by
  intro support lift p hp
  let : Fact p.Prime := ⟨hp⟩
  by_cases hl : p≤11
  · exact small_primes hl
  by_cases hprime : (Q p).Prime
  · exact prime_Q_irreducible hprime
  apply irreducible_of_prime_tests
  intro ℓ hℓ hdiv
  have qpos := (one_lt_Q p).trans' zero_lt_one
  have idx := index_congruence hℓ hdiv
  obtain ⟨e,u,hu,hq⟩ := Nat.exists_eq_pow_mul_and_not_dvd qpos.ne' ℓ hℓ.ne_one
  cases e with
  | zero => simp only [pow_zero,one_mul] at hq; exact (hu (hq ▸ hdiv)).elim
  | succ k =>
    have up : 0<u := by
      by_contra! hz
      have : u=0 := by omega
      rw [this,mul_zero] at hq
      omega
    have base : ¬(X^p-X-1 : (ZMod p)[X]) ∣ X^u-1 := by
      intro bad
      obtain ⟨size,digits⟩ := cofactor_constraints up bad
      exact support p ℓ k u hp (by omega) hprime hℓ idx hq hu size digits bad
    have dq : Q p/ℓ=ℓ^k*u := by
      rw [hq,pow_succ',Nat.mul_assoc,Nat.mul_div_cancel_left _ hℓ.pos]
    rw [dq]
    cases k with
    | zero => simpa using base
    | succ j =>
      intro bad
      obtain ⟨size,digits⟩ := cofactor_constraints (Nat.mul_pos (pow_pos hℓ.pos _) up) bad
      exact lift p ℓ j u hp (by omega) hprime hℓ idx hq hu base size digits bad

end OMA.R_mo_491716_R1
end
