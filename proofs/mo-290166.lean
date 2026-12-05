import OMAStatements.S_mo_290166
import Mathlib
open OMA.S_mo_290166
private theorem core {A : Type*} [Ring A] (k : ℕ) (C : Cycle A (2*k+1)) (u : Aˣ) (hu : (u:A) ∈ C.G 0) (hv : (↑u⁻¹:A) ∈ C.G 0) (t : ℝ) : HasDerivAt (C.T (((↑u⁻¹:A)*C.d (u:A))^(2*k+1))) 0 t ∧ C.d (↑u⁻¹:A) = -((↑u⁻¹:A)*C.d (u:A))*(↑u⁻¹:A) := by
  let w := (↑u⁻¹:A)*C.d (u:A)
  let h := (↑u⁻¹:A)*C.D (u:A)
  have wg : w ∈ C.G 1 := C.mul_mem hv (C.dg hu)
  have hg : h ∈ C.G 0 := C.mul_mem hv (C.Dg hu)
  have pg (m : ℕ) : w^m ∈ C.G m := by
    induction m with
    | zero => simpa using C.one_mem
    | succ m ih => rw [pow_succ]; exact C.mul_mem ih wg
  have d1 : C.d 1 = 0 := by simpa using C.leib C.one_mem 1
  have D1 : C.D 1 = 0 := by simpa using C.prod 1 1
  have invd : C.d (↑u⁻¹:A) = -w*(↑u⁻¹:A) := by
    have e := C.leib hv (u:A)
    simp [d1] at e
    calc
      _ = (C.d (↑u⁻¹:A)*(u:A))*(↑u⁻¹:A) := by simp [mul_assoc]
      _ = _ := by rw [eq_neg_of_add_eq_zero_left e.symm]
  refine ⟨?_, invd⟩
  have invD : C.D (↑u⁻¹:A) = -h*(↑u⁻¹:A) := by
    have e := C.prod (↑u⁻¹:A) (u:A)
    simp [D1] at e
    calc
      _ = (C.D (↑u⁻¹:A)*(u:A))*(↑u⁻¹:A) := by simp [mul_assoc]
      _ = _ := by rw [eq_neg_of_add_eq_zero_left e.symm]
  have dw : C.d w = -w*w := by dsimp [w]; rw [C.leib hv, invd,C.square]; simp [w,mul_assoc]
  have Dh : C.D w = C.d h + w*h - h*w := by
    dsimp [w,h]; rw [C.prod, C.comm, C.leib hv, invd, invD]; simp [h,w,mul_assoc]; abel
  have evenD (m : ℕ) : C.d (w^(2*m)) = 0 := by
    induction m with
    | zero => simpa using d1
    | succ m ih => rw [Nat.mul_succ,pow_add,C.leib (pg _),ih]; simp [pow_two,C.leib wg,dw,mul_assoc]
  have rot {i j : ℕ} {x y : A} (e : i+j=2*k+1) (hx : x ∈ C.G i) (hy : y ∈ C.G j) : C.T (x*y)=C.T (y*x) := by
    rw [C.cyclic e hx hy]; have ev : Even (i*j) := by
      rcases Nat.even_or_odd i with hi|hi
      · exact hi.mul_right _
      · apply Even.mul_left; rcases hi with ⟨a,ha⟩; exact ⟨k-a,by omega⟩
    simp [ev.neg_one_pow]
  have term : C.T (C.D w*w^(2*k)) = 0 := by
    rw [Dh,sub_mul,add_mul,map_sub,map_add]
    have z := C.closed (x:=h*w^(2*k)) (by simpa using C.mul_mem hg (pg (2*k)))
    rw [C.leib hg,evenD] at z
    simp at z
    rw [z,zero_add, mul_assoc, rot (i:=1) (j:=2*k) (by omega) wg (by simpa using C.mul_mem hg (pg (2*k)))]; simp [mul_assoc,←pow_succ,←pow_succ']
  have dp (m r : ℕ) (e : m+r=2*k+1) : C.T (C.D (w^m)*w^r)=0 := by
    induction m generalizing r with
    | zero => simp [D1]
    | succ m ih =>
      rw [pow_succ,C.prod,add_mul,map_add,mul_assoc,←pow_succ',ih (r+1) (by omega),zero_add,mul_assoc,rot (i:=m) (j:=1+r) (by omega) (pg m) (C.mul_mem (C.Dg wg) (pg r)),mul_assoc,←pow_add,show r+m=2*k by omega,term]
  have z := dp (2*k+1) 0 (by omega)
  simpa [show C.T (C.D (w^(2*k+1))) = 0 by simpa using z] using C.coeff (pg (2*k+1)) t

theorem OMA.solution : type_of% @OMA.S_mo_290166.main := by
  intro B _ m k I d C hT hd u hu hv t
  obtain ⟨H, invd⟩ := core k C u hu hv t
  let w := (↑u⁻¹:Mat m B)*C.d (u:Mat m B)
  let xs := [(↑u⁻¹:Mat m B),(u:Mat m B)]
  let f := fun x : Mat m B => x.map d
  have pair : (xs.map f).prod = -(w^2) := by simp [xs,f,←hd,invd,w,pow_two,mul_assoc]
  have tail (j : ℕ) : (((List.replicate j xs).flatten).map f).prod = (-(w^2))^j := by
    induction j with
    | zero => simp
    | succ j ih => simp [List.replicate_succ,List.map_append,List.prod_append,pair,ih,pow_succ']
  unfold character
  rw [←hT]
  change HasDerivAt (C.T ((↑u⁻¹:Mat m B)*(f (u:Mat m B)*(((List.replicate k xs).flatten).map f).prod))) 0 t
  rw [tail,←mul_assoc,show f (u:Mat m B)=C.d (u:Mat m B) from (hd _).symm]
  change HasDerivAt (C.T (w*(-(w^2))^k)) 0 t
  rcases Nat.even_or_odd k with he|ho
  · rw [he.neg_pow,←pow_mul,←pow_succ']; exact H
  · rw [ho.neg_pow, mul_neg,map_neg,←pow_mul,←pow_succ']; simpa using H.neg
