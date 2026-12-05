import OMAStatements.S_mo_58717
import Mathlib

open Polynomial
open scoped Polynomial
section
variable {K : Type*} [Field K] [CharZero K]
private lemma pencil_w (F G : K[X]) (a b : K) :
    wronskian (F+C a*G) (F+C b*G) = C (b-a)*wronskian F G := by
  simp [wronskian, derivative_mul, map_sub]; ring

private lemma four (a : Fin 4 → K) (ha : Function.Injective a) (F G : K[X]) (hG : G ≠ 0)
    (y : Fin 4 → K[X]) (h : ∀ i, y i ^ 2 = F + C (a i)*G) (z : K[X])
    (hz : z^2 = F + X*G) : False := by
  classical
  induction hn : G.natDegree using Nat.strong_induction_on generalizing F G y z with
  | h n ih =>
    have diff (i j : Fin 4) : y i^2-y j^2 = C (a i-a j)*G := by rw [h i,h j,map_sub];ring
    have unitdif (i j : Fin 4) (hij : i≠j) : IsUnit (C (a i-a j) : K[X]) := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (ha.ne hij))).map C
    by_cases hc : Pairwise (fun i j => IsCoprime (y i) (y j))
    · have hw : wronskian F G = 0 := by
        by_contra hw
        have hnz (i : Fin 4) : y i ≠ 0 := by
          intro hy
          have hzero := h i; rw [hy,zero_pow (by decide : 2≠0)] at hzero
          apply hw; simp [wronskian,show F = -(C (a i)*G) by linear_combination -hzero,derivative_mul];ring
        have hd (i : Fin 4) : y i ∣ wronskian F G := by
          refine ⟨y i * derivative G - 2 * derivative (y i) * G, ?_⟩
          have eqn : F = y i^2-C (a i)*G := by linear_combination -(h i)
          simp [wronskian,eqn,derivative_mul,derivative_pow,C_ofNat];ring
        have hh := natDegree_le_of_dvd (Fintype.prod_dvd_of_coprime hc hd) hw
        rw [Fin.prod_univ_four, natDegree_mul (by simp [hnz]) (hnz 3), natDegree_mul (by simp [hnz]) (hnz 2), natDegree_mul (hnz 0) (hnz 1)] at hh
        have bd (i j : Fin 4) (hne : i≠j) : (wronskian F G).natDegree < 2*(y i).natDegree + 2*(y j).natDegree := by
          have eqn := pencil_w F G (a i) (a j); rw [←h i,←h j] at eqn
          have nz : C (a j - a i) ≠ (0:K[X]) := (unitdif j i hne.symm).ne_zero
          have q := natDegree_wronskian_lt_add (show wronskian (y i^2) (y j^2) ≠ 0 by rw [eqn];exact mul_ne_zero nz hw)
          simpa only [eqn,natDegree_mul nz hw,natDegree_C,zero_add,natDegree_pow] using q
        have := bd 0 1 (by decide); have := bd 2 3 (by decide); omega
      have dy : derivative (y 0^2) = 0 ∧ derivative (y 1^2) = 0 := by
        apply ((hc (show (0:Fin 4) ≠ 1 by decide)).pow_left.pow_right).wronskian_eq_zero_iff.mp
        rw [h 0,h 1,pencil_w,hw,mul_zero]
      have dG : derivative G = 0 := by
        have hh := congrArg derivative (diff 0 1)
        apply (mul_eq_zero.mp (show C (a 0 - a 1)*derivative G = 0 by simpa only [map_sub,dy.1,dy.2,sub_zero,derivative_mul,derivative_sub,derivative_C,sub_self,zero_mul,zero_add] using hh.symm)).resolve_left (unitdif 0 1 (by decide)).ne_zero
      have dF : derivative F = 0 := by
        have hh := congrArg derivative (h 0); simpa [dy.1,derivative_mul,dG] using hh.symm
      have d := congrArg natDegree hz
      rw [eq_C_of_derivative_eq_zero dF, eq_C_of_derivative_eq_zero dG] at d
      have hne : G.coeff 0 ≠ 0 := by intro he;apply hG; rw [eq_C_of_derivative_eq_zero dG,he,map_zero]
      have e : (X*C (G.coeff 0)).natDegree = 1 := by rw [natDegree_mul_C hne,natDegree_X]
      rw [natDegree_pow,natDegree_add_eq_right_of_natDegree_lt (by rw [e,natDegree_C];decide),e] at d;omega
    · unfold Pairwise at hc; push_neg at hc
      obtain ⟨i,j,hij,hnc⟩ := hc
      rw [← isRelPrime_iff_isCoprime] at hnc; unfold IsRelPrime at hnc; push_neg at hnc
      obtain ⟨d,di,dj,du⟩ := hnc
      have d0 : d ≠ 0 := by
        intro he;rw [he,zero_dvd_iff] at di dj
        have hh := diff i j; rw [di,dj,sub_self] at hh
        exact (mul_ne_zero (unitdif i j hij).ne_zero hG) hh.symm
      obtain ⟨p,hp,pd⟩ := WfDvdMonoid.exists_irreducible_factor du d0
      have pg : p^2 ∣ G := by
        have he := dvd_sub (pow_dvd_pow_of_dvd (pd.trans di) 2) (pow_dvd_pow_of_dvd (pd.trans dj) 2)
        rw [diff] at he; exact ((unitdif i j hij).dvd_mul_left.mp he)
      have pf : p^2 ∣ F := by
        have he := dvd_sub (pow_dvd_pow_of_dvd (pd.trans di) 2) (pg.mul_left (C (a i)))
        simpa [h i] using he
      obtain ⟨B,hB⟩ := pg; obtain ⟨A,hA⟩ := pf
      have divroot (v T : K[X]) (hv : v^2=F+T*G) : p∣v := by
        apply hp.prime.dvd_of_dvd_pow (n:=2); rw [hv,hA,hB]; exact ⟨p*(A+T*B),by ring⟩
      choose Y hY using fun i => divroot (y i) _ (h i)
      obtain ⟨Z,hZ⟩ := divroot z _ hz
      have b0 : B≠0 := by intro e;exact hG (by simp [hB,e])
      have lt : B.natDegree < n := by rw [←hn,hB,natDegree_mul (pow_ne_zero _ hp.ne_zero) b0,natDegree_pow]; have := hp.natDegree_pos; omega
      apply ih B.natDegree lt A B b0 Y ?_ Z ?_ rfl
      · intro k; apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
        have eqn := (show (p * Y k)^2 = p^2*A+C (a k)*(p^2*B) by rw [←hY,←hA,←hB,h]); linear_combination eqn
      · apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
        have eqn := (show (p * Z)^2 = p^2*A+X*(p^2*B) by rw [←hZ,←hA,←hB,hz]); linear_combination eqn
end

theorem OMA.solution : type_of% @OMA.S_mo_58717.main := by
  classical
  intro n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rintro ⟨S,T,hS,hT,ht,y,hy⟩
  let A := MvPolynomial (Fin m) ℚ
  let K := FractionRing A
  let emb : A →+* K := algebraMap A K
  let ev := (Polynomial.mapRingHom emb).comp (MvPolynomial.finSuccEquiv ℚ m).toRingEquiv.toRingHom
  have ei : Function.Injective ev := (Polynomial.map_injective emb (IsFractionRing.injective A K)).comp (MvPolynomial.finSuccEquiv ℚ m).injective
  have sq (i : Fin (m+1)) : ∃ v : K[X], v^2 = ev S + ev (MvPolynomial.X i)*ev T := by
    let e := Equiv.swap (0:Fin (m+1)) i
    have he := congrArg (MvPolynomial.rename (R:=ℚ) e) hy
    simp [map_add,map_mul,MvPolynomial.rename_X,hS e,hT e,e] at he
    exact ⟨ev (MvPolynomial.rename e y),by simpa [pow_two] using (congrArg ev he.symm)⟩
  let ix (i : Fin 4) : Fin m := ⟨i.val,by have := i.isLt;omega⟩
  let a (i : Fin 4) : K := emb (MvPolynomial.X (ix i))
  have ai : Function.Injective a := by
    intro i j hh; have hx := (IsFractionRing.injective A K) hh
    have he := MvPolynomial.X_injective hx; exact Fin.ext (congrArg (fun k : Fin m => k.val) he)
  obtain ⟨z,hz⟩ := sq 0
  choose y hy using fun i => sq (ix i).succ
  apply four a ai (ev S) (ev T) (fun he => ht (ei (he.trans (map_zero ev).symm))) y ?_ z ?_
  · intro i;simpa [ev,a,MvPolynomial.finSuccEquiv_X_succ] using hy i
  · simpa [ev,MvPolynomial.finSuccEquiv_X_zero] using hz
