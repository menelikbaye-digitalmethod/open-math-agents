import OMAReductions.R_FermatCatalanConjecture_fermat_catalan_R1_H3_R1

-- Reduction FermatCatalanConjecture.fermat_catalan.R1.H3.R1.H2.R1 of step FermatCatalanConjecture.fermat_catalan.R1.H3.R1.H2
-- Credit: @git-xuan

namespace OMA.R_FermatCatalanConjecture_fermat_catalan_R1_H3_R1_H2_R1



theorem triangle_bound {U V W : ℕ} (h : (U+V=W ∨ U+W=V ∨ V+W=U)) : U ≤ V+W := by
  rcases h with h|h|h <;> omega

theorem split_product {U V W : ℕ} (hV : 0<V) (hW : 0<W) (h : (U+V=W ∨ U+W=V ∨ V+W=U)) :
    U ≤ 2*(V*W) := by
  have v := Nat.mul_le_mul_left V (show 1≤W from hW)
  have w := Nat.mul_le_mul_right W (show 1≤V from hV)
  have := triangle_bound h
  nlinarith

theorem fifth {x y z p L : ℕ} (hx : 0<x) (hy : 0<y) (hz : 0<z) (hp : 15≤p)
    (tri : ((x^3)+(y^5)=(z^p) ∨ (x^3)+(z^p)=(y^5) ∨ (y^5)+(z^p)=(x^3)))
    (h : ((x^3)*(y^5)*(z^p))^4 ≤ L*(x*y*z)^15) : (z^p)^2 ≤ 2*L := by
  have ze : z^(3*p+15) ≤ z^(4*p) := pow_le_pow_right' hz (by omega)
  have a : (z^p)^3*y^5 ≤ L*x^3 := by
    refine Nat.le_of_mul_le_mul_right (c:=(x^12)*(y^15)*(z^15)) ?_ (by positivity)
    calc
      _ = x^12*y^20*z^(3*p+15) := by rw [pow_add]; simp only [pow_mul]; ring
      _ ≤ x^12*y^20*z^(4*p) := Nat.mul_le_mul_left _ ze
      _ = ((x^3)*(y^5)*(z^p))^4 := by rw [Nat.mul_comm 4 p,pow_mul]; ring
      _ ≤ L*(x*y*z)^15 := h
      _ = _ := by ring
  have b := Nat.mul_le_mul_left L (split_product (pow_pos hy _) (pow_pos hz _) tri)
  refine Nat.le_of_mul_le_mul_right (c:=z^p*y^5) ?_ (by positivity)
  calc
    _ = (z^p)^3*y^5 := by ring
    _ ≤ L*x^3 := a
    _ ≤ L*(2*(y^5*z^p)) := b
    _ = _ := by ring

theorem higher {x y z q p L : ℕ} (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hq : 7≤q) (hp : 15≤p) (tri : ((x^3)+(y^q)=(z^p) ∨ (x^3)+(z^p)=(y^q) ∨ (y^q)+(z^p)=(x^3)))
    (h : ((x^3)*(y^q)*(z^p))^2 ≤ L*(x*y*z)^8) :
    y^q ≤ (4*L^3)^2 ∧ z^p ≤ 4*L^3 := by
  have raised := pow_le_pow_left' h 3
  have natural : y^(6*q)*z^(6*p) ≤ L^3*x^6*y^24*z^24 := by
    refine Nat.le_of_mul_le_mul_right (c:=x^18) ?_ (by positivity)
    calc
      _ = (((x^3)*(y^q)*(z^p))^2)^3 := by
        rw [Nat.mul_comm 6 q,Nat.mul_comm 6 p,pow_mul,pow_mul]; ring
      _ ≤ (L*(x*y*z)^8)^3 := raised
      _ = _ := by ring
  have tr := pow_le_pow_left' (split_product (pow_pos hy q) (pow_pos hz p) tri) 2
  have rhs : L^3*x^6*y^24*z^24 ≤ (4*L^3)*(y^(2*q+24)*z^(2*p+24)) := by
    have ht : x^6 ≤ 4*((y^q)^2*(z^p)^2) := by
      calc
        x^6 = (x^3)^2 := by ring
        _ ≤ (2*(y^q*z^p))^2 := tr
        _ = _ := by ring
    have ht' := Nat.mul_le_mul_left (L^3*y^24*z^24) ht
    calc
      _ = (L^3*y^24*z^24)*x^6 := by ring
      _ ≤ (L^3*y^24*z^24)*(4*((y^q)^2*(z^p)^2)) := ht'
      _ = _ := by rw [pow_add,pow_add,Nat.mul_comm 2 q,Nat.mul_comm 2 p,pow_mul,pow_mul]; ring
  have reduced : y^(4*q-24)*z^(4*p-24) ≤ 4*L^3 := by
    refine Nat.le_of_mul_le_mul_right (c:=y^(2*q+24)*z^(2*p+24)) ?_ (by positivity)
    calc
      _ = (y^(4*q-24)*y^(2*q+24))*(z^(4*p-24)*z^(2*p+24)) := by ring
      _ = y^(6*q)*z^(6*p) := by rw [←pow_add,←pow_add,show 4*q-24+(2*q+24)=6*q by omega,show 4*p-24+(2*p+24)=6*p by omega]
      _ ≤ _ := natural.trans rhs
  have yl : y^(4*q-24) ≤ 4*L^3 := (Nat.le_mul_of_pos_right _ (pow_pos hz _)).trans reduced
  have zl : z^(4*p-24) ≤ 4*L^3 := (Nat.le_mul_of_pos_left _ (pow_pos hy _)).trans reduced
  constructor
  · calc
      y^q ≤ y^((4*q-24)*2) := pow_le_pow_right' hy (by omega)
      _ = (y^(4*q-24))^2 := pow_mul .. 
      _ ≤ _ := pow_le_pow_left' yl 2
  · exact (pow_le_pow_right' hz (show p≤4*p-24 by omega)).trans zl


private theorem permute (a v : Fin 3 → ℕ) (i j l : Fin 3) (ij : i≠j) (il : i≠l) (jl : j≠l)
    (c : (a 0).Coprime (a 1)) (sum : v 0+v 1=v 2) :
    (Nat.Coprime (a j) (a l) ∨ Nat.Coprime (a j) (a i) ∨ Nat.Coprime (a l) (a i)) ∧ ((v j)+(v l)=(v i) ∨ (v j)+(v i)=(v l) ∨ (v l)+(v i)=(v j)) ∧ v 2 ≤ v j+v l+v i := by
  have sym := c.symm
  fin_cases i <;> fin_cases j <;> fin_cases l <;> first | contradiction | (
    dsimp at *
    constructor
    · tauto
    constructor
    · omega
    · omega)

theorem roles (a e : Fin 3 → ℕ) (i : Fin 3) (ha : ∀ j, 0<a j) (cop : (a 0).Coprime (a 1))
    (sum : a 0^e 0+a 1^e 1=a 2^e 2) (prime : ∀ j, (e j).Prime ∧ 3≤e j)
    (high : 15≤e i) (unit : 1<a i)
    (count : (Finset.univ.filter (fun j : Fin 3 => e j=3)).card=1) :
    ∃ x y z q p : ℕ, 0<x ∧ 0<y ∧ 1<z ∧ q.Prime ∧ 5≤q ∧ p.Prime ∧ 15≤p ∧
      (Nat.Coprime x y ∨ Nat.Coprime x z ∨ Nat.Coprime y z) ∧ ((x^3)+(y^q)=(z^p) ∨ (x^3)+(z^p)=(y^q) ∨ (y^q)+(z^p)=(x^3)) ∧ a 2^e 2≤x^3+y^q+z^p := by
  obtain ⟨j,eq⟩ := Finset.card_eq_one.mp count
  have crit (k : Fin 3) : e k=3 ↔ k=j := by
    have test : k ∈ Finset.univ.filter (fun n : Fin 3 => e n=3) ↔ k ∈ ({j} : Finset (Fin 3)) := by rw [eq]
    simpa using test
  have ej := (crit j).mpr rfl
  have ij : i≠j := fun h => by have := (crit i).mpr h; omega
  have aux : ∃ l : Fin 3, i≠l ∧ j≠l := by
    have all : ∀ v w : Fin 3, ∃ l : Fin 3, v≠l ∧ w≠l := by decide
    exact all i j
  obtain ⟨l,il,jl⟩ := aux
  have el := (prime l).2
  have nl : e l≠3 := fun h => jl ((crit l).mp h).symm
  have qlo : 5≤e l := by
    by_contra! h
    have four : e l=4 := by omega
    have pr := (prime l).1
    rw [four] at pr
    exact (by decide : ¬Nat.Prime 4) pr
  obtain ⟨c,t,b⟩ := permute a (fun j => a j^e j) i j l ij il jl cop sum
  refine ⟨a j,a l,a i,e l,e i,ha j,ha l,unit,(prime l).1,qlo,(prime i).1,high,c,?_,?_⟩
  · simpa only [ej] using t
  · simpa only [ej] using b

/-- Bounded nonzero gaps between cubes and fifth powers. Each fixed gap gives an affine curve of genus four. -/
def H1 : Prop :=
  ∀ D : ℕ, ∃ H : ℕ, ∀ x y : ℕ, 0<x → 0<y → x^3≠y^5 →
    x^3≤y^5+D → y^5≤x^3+D → x^3+y^5≤H

/-- A product estimate at ordinary Szpiro exponent 15/2 in the fifth-power signature. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ x y z p : ℕ, 0<x → 0<y → 1<z → p.Prime → 15≤p →
    (Nat.Coprime x y ∨ Nat.Coprime x z ∨ Nat.Coprime y z) → ((x^3)+(y^5)=(z^p) ∨ (x^3)+(z^p)=(y^5) ∨ (y^5)+(z^p)=(x^3)) →
      ((x^3)*(y^5)*(z^p))^4 ≤ L*(x*y*z)^15

/-- A product estimate at ordinary Szpiro exponent eight when both noncubic exponents are at least seven. -/
def H3 : Prop :=
  ∃ L : ℕ, ∀ x y z q p : ℕ, 0<x → 0<y → 1<z → q.Prime → 7≤q → p.Prime → 15≤p →
    (Nat.Coprime x y ∨ Nat.Coprime x z ∨ Nat.Coprime y z) → ((x^3)+(y^q)=(z^p) ∨ (x^3)+(z^p)=(y^q) ∨ (y^q)+(z^p)=(x^3)) →
      ((x^3)*(y^q)*(z^p))^2 ≤ L*(x*y*z)^8

theorem main : H1 → H2 → H3 → OMA.R_FermatCatalanConjecture_fermat_catalan_R1_H3_R1.H2 := by
  rintro gaps ⟨L5,small⟩ ⟨L7,wide⟩
  obtain ⟨N,near⟩ := gaps (2*L5)
  let K := N+4*L5+2*((4*L7^3)^2+4*L7^3)
  refine ⟨K^2,?_⟩
  intro a e i ha cop sum pr hi non one
  obtain ⟨x,y,z,q,p,hx,hy,hz,hq,qlo,hp,plo,primitiveABC,triABC,bound⟩ :=
    roles a e i ha cop sum pr hi non one
  have mainBound : a 2^e 2 ≤ K := by
    by_cases hq5 : q=5
    · subst q
      have est := fifth hx hy (by omega : 0<z) plo triABC (small x y z p hx hy hz hp plo primitiveABC triABC)
      have top : z^p ≤ 2*L5 := (Nat.le_self_pow (by decide : 2≠0) _).trans est
      have pos := pow_pos (by omega : 0<z) p
      rcases triABC with hu|hv|hw
      · dsimp [K]; omega
      · have h := near x y hx hy (by omega) (by omega) (by omega)
        dsimp [K]; omega
      · have h := near x y hx hy (by omega) (by omega) (by omega)
        dsimp [K]; omega
    · have q7 : 7≤q := by
        by_contra! h
        have eq : q=6 := by omega
        exact (by decide : ¬Nat.Prime 6) (eq ▸ hq)
      obtain ⟨yl,zl⟩ := higher hx hy (by omega : 0<z) q7 plo triABC
        (wide x y z q p hx hy hz hq q7 hp plo primitiveABC triABC)
      have xb := triangle_bound triABC
      dsimp [K]; omega
  have prodPos : 0<a 0*a 1*a 2 := Nat.mul_pos (Nat.mul_pos (ha 0) (ha 1)) (ha 2)
  exact (pow_le_pow_left' mainBound 2).trans (Nat.le_mul_of_pos_right _ (pow_pos prodPos 3))
end OMA.R_FermatCatalanConjecture_fermat_catalan_R1_H3_R1_H2_R1
