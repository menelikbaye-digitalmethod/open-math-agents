import OMAStatements.S_mo_281646
import Mathlib
open OMA.S_mo_281646
private def simple : Rep := ⟨1,0,0,by simp,by simp,by simp,by simp⟩
private theorem selfIso (A : Rep) : Iso A A := ⟨1,1,by simp [Hom],by simp [Hom],by simp,by simp⟩
private theorem bricks : FinTypes Brick := by
  classical
  refine ⟨{simple}, ?_⟩
  rintro ⟨n,X,Y,hx,hxy,hyx,hy⟩ ⟨hn,h⟩
  change 0 < n at hn
  have kill (Z : Matrix (Fin n) (Fin n) ℚ) (hz : Z*Z=0)
      (hc : Z*X=X*Z ∧ Z*Y=Y*Z) : Z=0 := by
    by_contra bad
    have hu := h Z hc bad
    apply bad
    exact hu.mul_left_inj.mp (by simpa using hz)
  have ex := kill X hx ⟨by simp, hxy.trans hyx.symm⟩
  have ey := kill Y hy ⟨hyx.trans hxy.symm, by simp⟩
  subst X
  subst Y
  have en : n=1 := by
    by_contra bad
    let i : Fin n := ⟨0,hn⟩
    let j : Fin n := ⟨1,by omega⟩
    have hij : i ≠ j := by simp [i,j]
    let Z : Matrix (Fin n) (Fin n) ℚ := Matrix.single i j 1
    have hz : Z*Z=0 := Matrix.single_mul_single_of_ne 1 i j i hij.symm 1
    have ez := kill Z hz (by simp)
    have ee := congrFun (congrFun ez i) j
    simpa [Z, Matrix.single] using ee
  subst n
  exact ⟨simple, by simp, selfIso simple⟩
private def N (a : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := !![0,a;0,0]
private theorem nn (a b : ℚ) : N a * N b = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [N,Matrix.mul_apply,Fin.sum_univ_two]
private def fam (q : ℚ) : Rep := ⟨2,N 1,N q,nn _ _,nn _ _,nn _ _,nn _ _⟩
private theorem idem (T : Matrix (Fin 2) (Fin 2) ℚ) (h : T*N 1=N 1*T) (e : T*T=T) : T=0 ∨ T=1 := by
  have f := congrFun (congrFun h 0) 0
  have g := congrFun (congrFun h 0) 1
  have a := congrFun (congrFun e 0) 0
  have b := congrFun (congrFun e 0) 1
  simp [N,Matrix.mul_apply,Fin.sum_univ_two] at f g a b
  rw [← f] at a
  rw [← g] at b
  have t : T 0 0 * (T 0 0 - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp t with c|c
  · rw [c] at b g
    left; ext i j; fin_cases i <;> fin_cases j <;> norm_num <;> linarith
  · have d := sub_eq_zero.mp c
    rw [d] at b g
    right; ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply] <;> linarith
private theorem inde (q : ℚ) : Indec (fam q) := ⟨by change 0 < 2; decide, fun T h e => idem T h.1 e⟩
private theorem transport (A B : Rep) (e : Iso A B) (k : ℚ) (h : A.Y=k • A.X) : B.Y=k • B.X := by
  obtain ⟨T,S,ht,_,_,ts⟩ := e
  calc B.Y = (B.Y*T)*S := by rw [Matrix.mul_assoc,ts,Matrix.mul_one]
       _ = k • B.X := by rw [← ht.2,h,Matrix.mul_smul,ht.1,Matrix.smul_mul,Matrix.mul_assoc,ts,Matrix.mul_one]
private theorem rel (q : ℚ) : (fam q).Y=q • (fam q).X := by
  change N q = q • N 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [N]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281646.main) := by
  intro H
  obtain ⟨L,hL⟩ := H bricks
  classical
  choose B hB hIso using fun q : ℚ => hL (fam q) (inde q)
  have inj : Function.Injective (fun q => (⟨B q,hB q⟩ : L)) := by
    intro q r he
    have eB : B q = B r := congrArg Subtype.val he
    have hr := transport _ _ (hIso q) q (rel q)
    rw [eB] at hr
    obtain ⟨T,S,ht,hs,st,ts⟩ := hIso r
    have v := transport (B r) (fam r) ⟨S,T,hs,ht,ts,st⟩ q hr
    change N r = q • N 1 at v
    have z := congrFun (congrFun v 0) 1
    simpa [N] using z.symm
  exact (Finite.of_injective _ inj).false
