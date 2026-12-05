import OMAStatements.S_mo_506004

private abbrev K := ZMod 2
private def R := Fin 8 → K

private def mult (a b : R) : R :=
  ![a 0*b 0,
    a 0*b 1+a 1*b 0,
    a 0*b 2+a 2*b 0,
    a 0*b 3+a 3*b 0,
    a 0*b 4+a 4*b 0,
    a 0*b 5+a 5*b 0,
    a 0*b 6+a 6*b 0+a 1*b 2+a 2*b 1+a 2*b 4+a 4*b 2+a 3*b 5+a 5*b 3,
    a 0*b 7+a 7*b 0+a 1*b 3+a 3*b 1]

private def scalarOne : R := ![1,0,0,0,0,0,0,0]

set_option maxHeartbeats 1200000 in
private instance : CommRing R where
  __ := (inferInstance : AddCommGroup (Fin 8 → K))
  one := scalarOne
  mul := mult
  one_mul a := by
    change mult scalarOne a = a
    funext i; fin_cases i <;> simp [mult, scalarOne]
  mul_one a := by
    change mult a scalarOne = a
    funext i; fin_cases i <;> simp [mult, scalarOne]
  zero_mul a := by
    change mult (fun _ => 0) a = fun _ => 0
    funext i; fin_cases i <;> simp [mult]
  mul_zero a := by
    change mult a (fun _ => 0) = fun _ => 0
    funext i; fin_cases i <;> simp [mult]
  mul_comm a b := by
    change mult a b = mult b a
    funext i; fin_cases i <;> simp [mult] <;> try ring
  mul_assoc a b c := by
    change mult (mult a b) c = mult a (mult b c)
    funext i; fin_cases i <;> simp [mult] <;> try ring
  left_distrib a b c := by
    change mult a (fun i => b i + c i) = fun i => mult a b i + mult a c i
    funext i; fin_cases i <;> simp [mult] <;> try ring
  right_distrib a b c := by
    change mult (fun i => a i+b i) c = fun i => mult a c i + mult b c i
    funext i; fin_cases i <;> simp [mult] <;> try ring

private def scalarMap : DualNumber K →+* R where
  toFun z := ![z.fst,z.snd,0,0,0,0,0,0]
  map_zero' := by funext i; fin_cases i <;> rfl
  map_one' := by funext i; fin_cases i <;> rfl
  map_add' a b := by funext i; fin_cases i <;> rfl
  map_mul' a b := by
    change _ = mult _ _
    funext i
    fin_cases i <;> simp [mult,DualNumber.snd_mul] <;> try ring

private instance : Algebra (DualNumber K) R := scalarMap.toAlgebra
private instance : Algebra K R := (scalarMap.comp (algebraMap K (DualNumber K))).toAlgebra
private instance : IsScalarTower K (DualNumber K) R :=
  IsScalarTower.of_algebraMap_eq' (R := K) (S := DualNumber K) (A := R) rfl
private instance : DecidableEq R := inferInstanceAs (DecidableEq (Fin 8 → K))
private instance : Finite R := inferInstanceAs (Finite (Fin 8 → K))

private def basisElt (j : Fin 8) : R := fun i => if i = j then 1 else 0

private theorem annSquare (a b : R)
    (ha : scalarMap DualNumber.eps * a = 0) (hb : scalarMap DualNumber.eps * b = 0) :
    a*b = 0 := by
  have vanish (z : R) (hz : scalarMap DualNumber.eps * z = 0) :
      z 0 = 0 ∧ z 2 = 0 ∧ z 3 = 0 := by
    have h (j : Fin 8) := congrFun hz j
    have h1 := h 1
    have h6 := h 6
    have h7 := h 7
    change mult ![0,1,0,0,0,0,0,0] z 1 = 0 at h1
    change mult ![0,1,0,0,0,0,0,0] z 6 = 0 at h6
    change mult ![0,1,0,0,0,0,0,0] z 7 = 0 at h7
    simpa [mult] using And.intro h1 (And.intro h6 h7)
  obtain ⟨a0,a2,a3⟩ := vanish a ha
  obtain ⟨b0,b2,b3⟩ := vanish b hb
  change mult a b = fun _ => 0
  funext i
  fin_cases i <;> simp [mult,a0,a2,a3,b0,b2,b3]

private theorem obstruction {B : Type*} [Ring B] {F : R →+* DualNumber B}
    (hE : F (basisElt 1) = DualNumber.eps) : ¬ Function.Injective F := by
  intro inj
  let e := basisElt 1
  let x := basisElt 2
  let y := basisElt 3
  let u := basisElt 4
  let v := basisElt 5
  have eu : e*u = 0 := by decide
  have ev : e*v = 0 := by decide
  have yu : y*u = 0 := by decide
  have xu : x*u = e*x := by decide
  have yv : y*v = e*x := by decide
  have ex : e*x ≠ 0 := by intro h; exact (by decide : (1:K) ≠ 0) (congrFun h 6)
  have mapSnd (a b : R) : (F (a*b)).snd = (F a).fst * (F b).snd + (F a).snd * (F b).fst := by
    rw [map_mul,DualNumber.snd_mul]
  have fe0 : (F e).fst = 0 := by rw [show F e = _ from hE]; rfl
  have fe1 : (F e).snd = 1 := by rw [show F e = _ from hE]; rfl
  have hu : (F u).fst = 0 := by simpa [eu,fe0,fe1] using (mapSnd e u).symm
  have hv : (F v).fst = 0 := by simpa [ev,fe0,fe1] using (mapSnd e v).symm
  have hyu : (F u).snd*(F y).fst = 0 := by
    have hz : u*y = 0 := (mul_comm _ _).trans yu
    simpa [hz,hu] using (mapSnd u y).symm
  have hux : (F u).snd*(F x).fst = (F x).fst := by
    have hz : u*x = e*x := (mul_comm _ _).trans xu
    simpa [hz,mapSnd e x,hu,fe0,fe1] using (mapSnd u x).symm
  have hyv : (F y).fst*(F v).snd = (F x).fst := by
    simpa [yv,mapSnd e x,hv,fe0,fe1] using (mapSnd y v).symm
  have hx0 : (F x).fst = 0 := by
    calc
      _ = (F u).snd*(F x).fst := hux.symm
      _ = (F u).snd*((F y).fst*(F v).snd) := by rw [hyv]
      _ = 0 := by rw [← mul_assoc,hyu,zero_mul]
  apply ex
  apply inj
  rw [map_zero,map_mul,show F e = _ from hE]
  apply TrivSqZeroExt.ext <;> simp [DualNumber.snd_mul,hx0]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506004.main) := by
  intro claim
  obtain ⟨n,f,hf⟩ := claim K R annSquare
  let E := Matrix.dualNumberEquiv (R := K) (n := Fin n)
  let F := E.toAlgHom.toRingHom.comp f.toRingHom
  have he : f (basisElt 1) = algebraMap (DualNumber K) _ DualNumber.eps := by
    have heq : basisElt 1 = algebraMap (DualNumber K) R DualNumber.eps := by decide
    rw [heq,f.commutes]
  have hfe : F (basisElt 1) = DualNumber.eps := by
    change E (f _) = _
    rw [he]
    apply TrivSqZeroExt.ext
    · ext i j
      change (algebraMap (DualNumber K) (Matrix (Fin n) (Fin n) (DualNumber K))
        DualNumber.eps i j).fst = 0
      rw [Matrix.algebraMap_matrix_apply]
      split <;> rfl
    · ext i j
      change (algebraMap (DualNumber K) (Matrix (Fin n) (Fin n) (DualNumber K))
        DualNumber.eps i j).snd = (1 : Matrix (Fin n) (Fin n) K) i j
      rw [Matrix.algebraMap_matrix_apply,Matrix.one_apply]
      split <;> rfl
  exact obstruction hfe (E.injective.comp hf)
