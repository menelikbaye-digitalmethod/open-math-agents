import OMAStatements.S_oeis_a217482

/-!
A 41-adic proof of the tetrahedral power-of-two assertion.
We extract the norm-two factors explicitly in an integral cubic lattice,
identify its positive units by a bounded exact certificate, and isolate
the only admissible exponent pairs by linear lifting modulo powers of 41.
-/


namespace Skolem72

structure C where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

theorem C.coord_eq {v w : C} (ha : v.a = w.a) (hb : v.b = w.b)
    (hc : v.c = w.c) : v = w := by
  cases v
  cases w
  cases ha
  cases hb
  cases hc
  rfl

def addC (v w : C) : C := ⟨v.a+w.a, v.b+w.b, v.c+w.c⟩
def negC (v : C) : C := ⟨-v.a,-v.b,-v.c⟩
def mulC (v w : C) : C :=
  ⟨v.a*w.a-4*(v.b*w.c+v.c*w.b+v.c*w.c),
   v.a*w.b+v.b*w.a-v.b*w.b-2*v.c*w.c,
   v.a*w.c+v.c*w.a+2*v.b*w.b+v.b*w.c+v.c*w.b+v.c*w.c⟩
def zC (z : ℤ) : C := ⟨z,0,0⟩
def nC (n : ℕ) : C := zC n
def smulC (z : ℤ) (v : C) : C := ⟨z*v.a,z*v.b,z*v.c⟩

instance : CommRing C where
  zero := zC 0
  one := zC 1
  add := addC
  mul := mulC
  neg := negC
  sub v w := addC v (negC w)
  sub_eq_add_neg := by intros; rfl
  nsmul n v := smulC n v
  zsmul := smulC
  natCast := nC
  intCast := zC
  add_assoc v w u := show addC (addC v w) u = addC v (addC w u) by
    apply C.coord_eq <;> dsimp [addC, negC, mulC, zC, nC, smulC] <;> try push_cast <;> ring
  zero_add v := show addC (zC 0) v = v by
    apply C.coord_eq <;> dsimp [addC, negC, mulC, zC, nC, smulC] <;> try push_cast <;> ring
  add_zero v := show addC v (zC 0) = v by
    apply C.coord_eq <;> dsimp [addC, negC, mulC, zC, nC, smulC] <;> try push_cast <;> ring
  add_comm v w := show addC v w = addC w v by
    apply C.coord_eq <;> dsimp [addC, negC, mulC, zC, nC, smulC] <;> try push_cast <;> ring
  neg_add_cancel v := show addC (negC v) v = zC 0 by
    apply C.coord_eq <;> dsimp [addC, negC, mulC, zC, nC, smulC] <;> try push_cast <;> ring
  nsmul_zero v := show smulC 0 v = zC 0 by
    apply C.coord_eq <;> dsimp [addC, negC, mulC, zC, nC, smulC] <;> try push_cast <;> ring
  nsmul_succ n v := show smulC (↑(n+1:ℕ)) v = addC (smulC n v) v by
    apply C.coord_eq <;> dsimp [addC, negC, mulC, zC, nC, smulC] <;> try push_cast <;> ring
  zsmul_zero' v := show smulC 0 v = zC 0 by
    apply C.coord_eq <;> dsimp [addC, negC, mulC, zC, nC, smulC] <;> try push_cast <;> ring
  zsmul_succ' n v := show smulC (↑(n+1:ℕ)) v = addC (smulC n v) v by
    apply C.coord_eq <;> dsimp [addC, negC, mulC, zC, nC, smulC] <;> try push_cast <;> ring
  zsmul_neg' n v := show smulC (Int.negSucc n) v = negC (smulC (↑(n+1:ℕ)) v) by
    apply C.coord_eq <;> simp [smulC, negC, Int.negSucc_eq] <;> ring
  mul_assoc v w u := show mulC (mulC v w) u = mulC v (mulC w u) by
    apply C.coord_eq <;> dsimp [addC, negC, mulC, zC, nC, smulC] <;> try push_cast <;> ring
  mul_comm v w := show mulC v w = mulC w v by
    apply C.coord_eq <;> dsimp [addC, negC, mulC, zC, nC, smulC] <;> try push_cast <;> ring
  one_mul v := show mulC (zC 1) v = v by
    apply C.coord_eq <;> dsimp [addC, negC, mulC, zC, nC, smulC] <;> try push_cast <;> ring
  mul_one v := show mulC v (zC 1) = v by
    apply C.coord_eq <;> dsimp [addC, negC, mulC, zC, nC, smulC] <;> try push_cast <;> ring
  zero_mul v := show mulC (zC 0) v = zC 0 by
    apply C.coord_eq <;> dsimp [addC, negC, mulC, zC, nC, smulC] <;> try push_cast <;> ring
  mul_zero v := show mulC v (zC 0) = zC 0 by
    apply C.coord_eq <;> dsimp [addC, negC, mulC, zC, nC, smulC] <;> try push_cast <;> ring
  left_distrib v w u := show mulC v (addC w u) = addC (mulC v w) (mulC v u) by
    apply C.coord_eq <;> dsimp [addC, negC, mulC, zC, nC, smulC] <;> try push_cast <;> ring
  right_distrib v w u := show mulC (addC v w) u = addC (mulC v u) (mulC w u) by
    apply C.coord_eq <;> dsimp [addC, negC, mulC, zC, nC, smulC] <;> try push_cast <;> ring
  natCast_zero := rfl
  natCast_succ n := show nC (n+1) = addC (nC n) (zC 1) by
    apply C.coord_eq <;> simp [addC, zC, nC]
  intCast_ofNat := by intros; rfl
  intCast_negSucc n := show zC (Int.negSucc n) = negC (nC (n+1)) by
    apply C.coord_eq <;> simp [zC, nC, negC, Int.negSucc_eq]

theorem add_coord (v w : C) : v+w = addC v w := rfl
theorem mul_coord (v w : C) : v*w = mulC v w := rfl
theorem neg_coord (v : C) : -v = negC v := rfl
theorem nat_coord (n : ℕ) : (n : C) = nC n := rfl
theorem int_coord (z : ℤ) : (z : C) = zC z := rfl

def theta : C := ⟨0,1,0⟩
def beta : C := ⟨0,0,1⟩
def pi (i : Fin 3) : C := ![⟨-2,-1,0⟩,⟨-1,0,1⟩,⟨1,1,1⟩] i
def barPi (i : Fin 3) : C := ![⟨3,-3,2⟩,⟨2,-2,1⟩,⟨6,-5,3⟩] i
def eps : C := ⟨13,6,0⟩
def eta : C := ⟨133,-114,72⟩

theorem eps_eta : eps * eta = 1 := by decide +kernel
def Xin (x : ℤ) : C := ⟨x,-1,0⟩

def nm (v : C) : ℤ :=
  let a := v.a; let b := v.b; let c := v.c
  a*((a-b)*(a+b+c)+2*c*(2*b+c))+
  4*c*(b*(a+b+c)+2*c*c)-4*(b+c)*(b*(2*b+c)-c*(a-b))

theorem nm_mul (v w : C) : nm (v*w) = nm v * nm w := by
  simp only [mul_coord, mulC, nm]
  ring

theorem nm_Xin (x : ℤ) : nm (Xin x) = x^3-x+8 := by
  simp only [Xin, nm]
  ring

theorem nm_pi (i : Fin 3) : nm (pi i) = 2 := by
  fin_cases i <;> decide +kernel

theorem pi_bar (i : Fin 3) : pi i * barPi i = (2 : C) := by
  fin_cases i <;> decide +kernel

theorem two_mul (v : C) : (2 : C) * v = ⟨2*v.a,2*v.b,2*v.c⟩ := by
  change mulC (zC 2) v = _
  apply C.coord_eq <;> simp [mulC, zC]

theorem four_mul (v : C) : (4 : C) * v = ⟨4*v.a,4*v.b,4*v.c⟩ := by
  change mulC (zC 4) v = _
  apply C.coord_eq <;> simp [mulC, zC]

def lin (i : Fin 3) (v : C) : ℤ :=
  ![v.a, v.a-v.b+v.c, v.a-v.b] i

theorem barCoords (i : Fin 3) (v : C) :
    barPi i * v =
      ![⟨3*v.a-8*v.b+4*v.c,-3*v.a+6*v.b-4*v.c,2*v.a-4*v.b+2*v.c⟩,
        ⟨2*v.a-4*v.b+4*v.c,-2*v.a+4*v.b-2*v.c,v.a-3*v.b+v.c⟩,
        ⟨6*v.a-12*v.b+8*v.c,-5*v.a+11*v.b-6*v.c,3*v.a-7*v.b+4*v.c⟩] i := by
  fin_cases i <;> apply C.coord_eq <;>
    simp [barPi, mul_coord, mulC, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

theorem pi_dvd (i : Fin 3) (v : C) : pi i ∣ v ↔ (2:ℤ) ∣ lin i v := by
  constructor
  · rintro ⟨w,rfl⟩
    have h : barPi i * (pi i * w) = (2:C) * w := by
      rw [← mul_assoc,mul_comm (barPi i) (pi i),pi_bar]
    rw [barCoords,two_mul] at h
    fin_cases i
    · have hh := congrArg C.a h
      simp [lin] at hh ⊢
      omega
    · have hh := congrArg C.c h
      simp [lin] at hh ⊢
      omega
    · have hh := congrArg C.b h
      simp [lin] at hh ⊢
      omega
  · intro h
    let v' := barPi i * v
    let w : C := ⟨v'.a/2,v'.b/2,v'.c/2⟩
    have hmul : (2:C) * w = v' := by
      change (2:C) * (⟨v'.a/2,v'.b/2,v'.c/2⟩ : C) = barPi i * v
      rw [two_mul,barCoords]
      have hv' : v' = barPi i * v := rfl
      rw [hv',barCoords]
      fin_cases i <;> apply C.coord_eq <;> simp [lin] at h ⊢ <;> omega
    refine ⟨w, ?_⟩
    have hh : (2:C) * (pi i * w) = (2:C) * v := calc
      _ = pi i * ((2:C) * w) := by ring
      _ = pi i * (barPi i * v) := by rw [hmul]
      _ = (2:C) * v := by rw [← mul_assoc,pi_bar]
    rw [two_mul,two_mul] at hh
    symm
    apply C.coord_eq
    · have ha := congrArg C.a hh
      change 2*(pi i*w).a = 2*v.a at ha
      omega
    · have hb := congrArg C.b hh
      change 2*(pi i*w).b = 2*v.b at hb
      omega
    · have hc := congrArg C.c hh
      change 2*(pi i*w).c = 2*v.c at hc
      omega

theorem norm_parity (v : C) : (2:ℤ) ∣ nm v ↔ ∃ i : Fin 3, pi i ∣ v := by
  have hdiff : nm v = lin 0 v * lin 1 v * lin 2 v +
      2*(6*v.a*v.b*v.c-v.a*v.b^2+3*v.a*v.c^2+v.a^2*v.b
        -2*v.b*v.c^2-6*v.b^2*v.c-4*v.b^3+4*v.c^3) := by
    change nm v = v.a * (v.a-v.b+v.c) * (v.a-v.b) + _
    simp only [nm]
    ring
  have he : ((nm v : ℤ) : ZMod 2) =
      (lin 0 v : ZMod 2)*(lin 1 v : ZMod 2)*(lin 2 v : ZMod 2) := by
    rw [hdiff, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul]
    simp [show (2:ZMod 2) = 0 by decide]
  have h2 (k : ℤ) : (2:ℤ) ∣ k ↔ (k:ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).symm
  rw [h2, he]
  simp only [mul_eq_zero,pi_dvd,h2]
  constructor
  · rintro ((h|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨i,h⟩
    fin_cases i
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h


theorem split_pow (v : C) (e : ℕ) (h : nm v = (2:ℤ)^e) :
    ∃ a b c : ℕ, ∃ u : C, nm u = 1 ∧ a+b+c=e ∧
      v = pi 0 ^ a * pi 1 ^ b * pi 2 ^ c * u := by
  induction e generalizing v with
  | zero =>
    exact ⟨0,0,0,v,by simpa using h,by omega,by simp⟩
  | succ e ih =>
    have he : (2:ℤ) ∣ nm v := by
      rw [h,pow_succ,mul_comm]
      exact dvd_mul_right _ _
    obtain ⟨i,w,hw⟩ := (norm_parity v).mp he
    have hwN : nm w = (2:ℤ)^e := by
      rw [hw,nm_mul,nm_pi,pow_succ] at h
      omega
    obtain ⟨a,b,c,u,hu,hs,hwe⟩ := ih w hwN
    fin_cases i
    · change v = pi 0 * w at hw
      refine ⟨a+1,b,c,u,hu,by omega,?_⟩
      rw [hw,hwe,pow_succ]
      ring
    · change v = pi 1 * w at hw
      refine ⟨a,b+1,c,u,hu,by omega,?_⟩
      rw [hw,hwe,pow_succ]
      ring
    · change v = pi 2 * w at hw
      refine ⟨a,b,c+1,u,hu,by omega,?_⟩
      rw [hw,hwe,pow_succ]
      ring

theorem pi_sq_Xin_iff (i : Fin 3) (x : ℤ) :
    (pi i)^2 ∣ Xin x →
      ![x % 4 = 0, x % 4 = 1, x % 4 = 3] i := by
  rintro ⟨w,hw⟩
  have hpow : (barPi i)^2 * Xin x = (4:C) * w := by
    rw [hw,← mul_assoc,← mul_pow,mul_comm (barPi i) (pi i),pi_bar]
    norm_num
  rw [four_mul] at hpow
  fin_cases i
  · have h := congrArg C.a hpow
    simp [barPi, Xin, pow_succ, mul_coord, mulC] at h
    change x%4=0
    omega
  · have h := congrArg C.c hpow
    simp [barPi, Xin, pow_succ, mul_coord, mulC] at h
    change x%4=1
    omega
  · have h := congrArg C.b hpow
    simp [barPi, Xin, pow_succ, mul_coord, mulC] at h
    change x%4=3
    omega

theorem lin_mul (i : Fin 3) (v w : C) :
    ∃ k : ℤ, lin i (v*w) = lin i v * lin i w + 2*k := by
  fin_cases i
  · refine ⟨-2*(v.b*w.c+v.c*w.b+v.c*w.c),?_⟩
    simp [lin,mul_coord,mulC]
    ring
  · refine ⟨v.b*w.b-v.b*w.c-v.c*w.b-v.c*w.c,?_⟩
    simp [lin,mul_coord,mulC]
    ring
  · refine ⟨-2*(v.b*w.c+v.c*w.b)-v.c*w.c,?_⟩
    simp [lin,mul_coord,mulC]
    ring

theorem pi_dvd_mul (i : Fin 3) (v w : C) : pi i ∣ v*w ↔ pi i ∣ v ∨ pi i ∣ w := by
  obtain ⟨k,hk⟩ := lin_mul i v w
  simp only [pi_dvd]
  have h2 (z : ℤ) : (2:ℤ) ∣ z ↔ (z:ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).symm
  rw [h2, h2, h2, hk, Int.cast_add, Int.cast_mul, Int.cast_mul]
  simp [show (2 : ZMod 2) = 0 by decide]

theorem pi_dvd_pow (i j : Fin 3) (e : ℕ) : pi i ∣ pi j ^ e ↔ e ≠ 0 ∧ i=j := by
  have h1 : ¬pi i ∣ (1:C) := by
    rw [pi_dvd]
    fin_cases i <;> decide
  have h2 : pi i ∣ pi j ↔ i=j := by
    rw [pi_dvd]
    fin_cases i <;> fin_cases j <;> decide
  induction e with
  | zero => simp [h1]
  | succ e ih =>
    rw [pow_succ,pi_dvd_mul]
    constructor
    · intro h
      refine ⟨by omega,?_⟩
      exact h.elim (fun h => (ih.mp h).2) h2.mp
    · rintro ⟨_,h⟩
      exact Or.inr (h2.mpr h)

theorem Xin_factor (x : ℤ) (e : ℕ) (h : nm (Xin x) = (2:ℤ)^e) :
    ∃ i : Fin 3, ∃ d : ℕ, ∃ u : C, nm u = 1 ∧
      d + (if i=0 then 0 else 1) = e ∧
      Xin x = ![(1:C), pi 2, pi 1] i * pi i ^ d * u := by
  obtain ⟨a,b,c,u,hu,he,hx⟩ := split_pow _ _ h
  have huv (i : Fin 3) : ¬pi i ∣ u := by
    intro hf
    have hh := (norm_parity u).mpr ⟨i,hf⟩
    rw [hu] at hh
    omega
  have ha : pi 0 ∣ Xin x ↔ a ≠ 0 := by
    rw [hx]
    simp only [pi_dvd_mul,pi_dvd_pow,huv]
    simp [show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide]
  have hb : pi 1 ∣ Xin x ↔ b ≠ 0 := by
    rw [hx]
    simp only [pi_dvd_mul,pi_dvd_pow,huv]
    simp [show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide]
  have hc : pi 2 ∣ Xin x ↔ c ≠ 0 := by
    rw [hx]
    simp only [pi_dvd_mul,pi_dvd_pow,huv]
    simp [show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  rw [pi_dvd] at ha hb hc
  simp [lin,Xin] at ha hb hc
  by_cases hxe : (2:ℤ) ∣ x
  · have hb0 : b = 0 := by
      by_contra hh
      have := hb.mpr hh
      omega
    have hc0 : c = 0 := by
      by_contra hh
      have := hc.mpr hh
      omega
    refine ⟨0,a,u,hu,by simp; omega,?_⟩
    simp [hx,hb0,hc0]
  · have ha0 : a=0 := by
      by_contra ha0
      exact hxe (ha.mpr ha0)
    have hbne : b≠0 := hb.mp (by omega)
    have hcne : c≠0 := hc.mp (by omega)
    have hlow (i : Fin 3) (k : ℕ) (hk : 2≤k) : pi i ^ 2 ∣ pi i ^ k :=
      pow_dvd_pow _ hk
    by_cases hx1 : x%4=1
    · have hcsmall : ¬2≤c := by
        intro hbig
        have hdiv : pi 2 ^ 2 ∣ Xin x := by
          rw [hx]
          exact (hlow 2 c hbig).trans (by
            refine ⟨pi 0 ^ a * pi 1 ^ b * u, ?_⟩
            ring)
        have hbad := pi_sq_Xin_iff 2 x hdiv
        change x%4=3 at hbad
        omega
      have hc1 : c=1 := by omega
      refine ⟨1,b,u,hu,by simp; omega,?_⟩
      simp [hx,ha0,hc1,mul_comm]
    · have hbsmall : ¬2≤b := by
        intro hbig
        have hdiv : pi 1 ^ 2 ∣ Xin x := by
          rw [hx]
          exact (hlow 1 b hbig).trans (by
            refine ⟨pi 0 ^ a * pi 2 ^ c * u, ?_⟩
            ring)
        have hbad := pi_sq_Xin_iff 1 x hdiv
        change x%4=1 at hbad
        exact hx1 hbad
      have hb1 : b=1 := by omega
      refine ⟨2,c,u,hu,by simp; omega,?_⟩
      simp [hx,ha0,hb1]


end Skolem72

namespace FrankLift

variable {R : Type*} [CommRing R]

private theorem powQuadratic (t : R) (n : ℕ) :
    ∃ z : R, (1 + t)^n = 1 + (n : R)*t + (n.choose 2 : R)*t^2 + t^3*z := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨(n.choose 2 : R) + (1 + t)*z, ?_⟩
    rw [pow_succ, hz, show (n + 1).choose 2 = n.choose 2 + n by
      simpa only [Nat.choose_one_right, Nat.add_comm] using Nat.choose_succ_succ n 1,
      Nat.cast_succ, Nat.cast_add]
    ring
private theorem powLinear (t : R) (n : ℕ) :
    ∃ z : R, (1 + t)^n = 1 + (n : R)*t + t^2*z := by
  obtain ⟨z, hz⟩ := powQuadratic t n
  refine ⟨(n.choose 2 : R) + t*z, ?_⟩
  rw [hz]
  ring

private theorem raise41 (a d : R) (n : ℕ)
    (h : ∃ z : R, a = 1 + (41 : R)^(n+1)*d + (41 : R)^(n+2)*z) :
    ∃ z : R, a^41 = 1 + (41 : R)^(n+2)*d + (41 : R)^(n+3)*z := by
  obtain ⟨z,hz⟩ := h
  let s : R := (41 : R)^n
  let t : R := d + 41*z
  have hx : a = 1 + 41*s*t := by
    dsimp [s,t]
    rw [hz, show n+2 = n+1+1 by omega, pow_succ, pow_succ]
    ring
  obtain ⟨r,hr⟩ := powQuadratic (41*s*t) 41
  refine ⟨z + 20*s*t^2 + s^2*t^3*r, ?_⟩
  rw [hx,hr]
  norm_num [Nat.choose]
  dsimp [s,t]
  rw [show n+3 = n+1+1+1 by omega, show n+2 = n+1+1 by omega]
  simp only [pow_succ]
  ring

private theorem pow41 (a d : R) (h : a = 1 + 41*d) (n : ℕ) :
    ∃ z : R, a^(41^n : ℕ) = 1 + (41 : R)^(n+1)*d + (41 : R)^(n+2)*z := by
  induction n with
  | zero => exact ⟨0, by simpa using h⟩
  | succ n ih =>
    simpa only [pow_succ (41 : ℕ), pow_mul] using raise41 (a^(41^n : ℕ)) d n ih

private theorem powShift (a d : R) (h : a = 1 + 41*d) (n u : ℕ) :
    ∃ z : R, a^(41^n*u : ℕ) = 1 + (41 : R)^(n+1)*(u : R)*d + (41 : R)^(n+2)*z := by
  obtain ⟨r,hr⟩ := pow41 a d h n
  let s : R := (41:R)^n
  let t : R := d + 41*r
  have hx : a^(41^n : ℕ) = 1 + 41*s*t := by
    dsimp [s,t]
    rw [hr,show n+2 = n+1+1 by omega,pow_succ,pow_succ]
    ring
  obtain ⟨z,hz⟩ := powLinear (41*s*t) u
  refine ⟨(u : R)*r + s*t^2*z, ?_⟩
  rw [pow_mul,hx,hz]
  dsimp [s,t]
  rw [show n+2 = n+1+1 by omega]
  simp only [pow_succ]
  ring


private theorem shiftProd (c a b da db : R)
    (ha : a = 1 + 41*da) (hb : b = 1 + 41*db) (n u v : ℕ) :
    ∃ z : R, c*(a^(41^n*u : ℕ)*b^(41^n*v : ℕ)) =
      c + (41 : R)^(n+1)*((u:R)*(c*da) + (v:R)*(c*db)) + (41 : R)^(n+2)*z := by
  obtain ⟨r,hr⟩ := powShift a da ha n u
  obtain ⟨s,hs⟩ := powShift b db hb n v
  let t : R := (41:R)^n
  let A : R := (u:R)*da+41*r
  let B : R := (v:R)*db+41*s
  refine ⟨c*(r+s+t*A*B), ?_⟩
  rw [hr,hs,show n+2 = n+1+1 by omega]
  dsimp [t,A,B]
  simp only [pow_succ]
  ring

private theorem lin41 (f : R →+ ℤ) (c a b z : R) (n u v : ℕ)
    (hf : f (c + (41 : R)^(n+1)*((u:R)*a + (v:R)*b) + (41 : R)^(n+2)*z) = f c) :
    (41 : ℤ) ∣ (u : ℤ)*f a + (v : ℤ)*f b := by
  have scale (n : ℕ) (w : R) : f ((n:R)*w) = (n:ℤ)*f w := by
    simpa only [nsmul_eq_mul] using map_nsmul f n w
  simp only [← Nat.cast_ofNat (R := R) (n := 41), ← Nat.cast_pow, map_add, scale] at hf
  have hf' : (41:ℤ)^(n+1)*((u:ℤ)*f a + (v:ℤ)*f b + 41*f z) = 0 := by
    have hq : (41:ℤ)^(n+2) = 41^(n+1)*41 := pow_succ 41 (n+1)
    change f c + (41:ℤ)^(n+1)*((u:ℤ)*f a+(v:ℤ)*f b) + (41:ℤ)^(n+2)*f z = f c at hf
    rw [hq] at hf
    linear_combination hf
  have hh := (mul_eq_zero.mp hf').resolve_left (pow_ne_zero _ (by norm_num))
  exact ⟨-f z, by linarith⟩

private theorem nextDvd (A B C D : ℤ) (u v : ℕ)
    (hd : ¬ (41:ℤ) ∣ A*D-B*C)
    (h1 : (41:ℤ) ∣ (u:ℤ)*A+(v:ℤ)*B)
    (h2 : (41:ℤ) ∣ (u:ℤ)*C+(v:ℤ)*D) :
    41 ∣ u ∧ 41 ∣ v := by
  have : Fact (Nat.Prime 41) := ⟨by decide⟩
  let f : ℤ →+* ZMod 41 := Int.castRingHom _
  have eqz (x:ℤ) : f x = 0 ↔ (41:ℤ) ∣ x := ZMod.intCast_zmod_eq_zero_iff_dvd x 41
  have h1' := (eqz _).2 h1
  have h2' := (eqz _).2 h2
  have hd' : f A*f D-f B*f C ≠ 0 := by
    simpa only [map_sub,map_mul] using mt (eqz _).1 hd
  simp only [map_add,map_mul] at h1' h2'
  have hu : f (u:ℤ)*(f A*f D-f B*f C) = 0 := by
    linear_combination f D*h1' - f B*h2'
  have hv : f (v:ℤ)*(f A*f D-f B*f C) = 0 := by
    linear_combination f A*h2' - f C*h1'
  exact ⟨Int.natCast_dvd_natCast.mp ((eqz _).mp ((mul_eq_zero.mp hu).resolve_right hd')),
    Int.natCast_dvd_natCast.mp ((eqz _).mp ((mul_eq_zero.mp hv).resolve_right hd'))⟩

theorem isolate (f g : R →+ ℤ) (c a b da db : R)
    (ha : a = 1 + 41*da) (hb : b = 1 + 41*db)
    (hd : ¬ (41:ℤ) ∣ f (c*da)*g (c*db)-f (c*db)*g (c*da))
    (u v : ℕ) (hf : f (c*(a^u*b^v)) = f c) (hg : g (c*(a^u*b^v)) = g c) :
    u = 0 ∧ v = 0 := by
  have hdvd (n : ℕ) : 41^n ∣ u ∧ 41^n ∣ v := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨⟨u',hu'⟩,⟨v',hv'⟩⟩ := ih
      obtain ⟨z,hz⟩ := shiftProd c a b da db ha hb n u' v'
      have hf' : (41:ℤ) ∣ (u':ℤ)*f (c*da)+(v':ℤ)*f (c*db) :=
        lin41 f c _ _ z n u' v' (by rwa [hu',hv',hz] at hf)
      have hg' : (41:ℤ) ∣ (u':ℤ)*g (c*da)+(v':ℤ)*g (c*db) :=
        lin41 g c _ _ z n u' v' (by rwa [hu',hv',hz] at hg)
      obtain ⟨⟨u'',hu''⟩,⟨v'',hv''⟩⟩ := nextDvd _ _ _ _ u' v' hd hf' hg'
      exact ⟨⟨u'', by rw [hu',hu'',pow_succ,mul_assoc]⟩,
        ⟨v'', by rw [hv',hv'',pow_succ,mul_assoc]⟩⟩
  have zero (z:ℕ) (hz : ∀ n:ℕ, 41^n ∣ z) : z = 0 := by
    by_contra! H
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero H) (hz (z+1))
    have h2 : z+1 ≤ 41^(z+1) := Nat.le_of_lt (Nat.lt_pow_self (by decide))
    omega
  exact ⟨zero u (fun n => (hdvd n).1), zero v (fun n => (hdvd n).2)⟩

end FrankLift

namespace Skolem72

def period (i : Fin 3) : ℕ := if i = 0 then 20 else 40
def other (i : Fin 3) : C := ![1, pi 2, pi 1] i

def shifts (i : Fin 3) : List (ℕ × ℕ × ℤ) :=
  ![[(1,0,-2), (3,1,0), (9,3,8)], [(2,1,1),(6,2,5)], [(2,1,-1),(4,2,3)]] i

def repr (i : Fin 3) (h k : ℕ) : C := other i * pi i ^ h * eta ^ k

private def second : C →+ ℤ where
  toFun v := v.b
  map_zero' := rfl
  map_add' _ _ := rfl
private def third : C →+ ℤ where
  toFun v := v.c
  map_zero' := rfl
  map_add' _ _ := rfl

private def piDelta (i : Fin 3) : C :=
  let v := pi i ^ period i
  ⟨(v.a-1)/41,v.b/41,v.c/41⟩
private def etaDelta : C :=
  let v := eta ^ 40
  ⟨(v.a-1)/41,v.b/41,v.c/41⟩

private theorem period_pi (i : Fin 3) : pi i ^ period i = 1 + 41*piDelta i := by
  fin_cases i <;> decide +kernel

private theorem period_eta : eta ^ 40 = 1 + 41*etaDelta := by decide +kernel

private theorem period_even (i : Fin 3) : period i % 2 = 0 := by
  fin_cases i <;> decide +kernel

private theorem period_pos (i : Fin 3) : 0 < period i := by
  fin_cases i <;> decide +kernel

private theorem mul_near (a d : C) (ha : a = 1 + 41*d) (u : ℕ) :
    ∃ z : C, a^u = 1 + 41*z := by
  induction u with
  | zero => exact ⟨0,by simp⟩
  | succ u ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r+d+41*r*d,?_⟩
    rw [pow_succ, hr]
    convert congrArg (fun x : C => (1+41*r)*x) ha using 1
    ring

private theorem repr_eq_of_mod (i : Fin 3) (h k : ℕ) :
    ∃ z : C, repr i h k = repr i (h % period i) (k % 40) + 41*z := by
  let h0 := h % period i
  let k0 := k % 40
  obtain ⟨a,ha⟩ := mul_near (pi i ^ period i) (piDelta i) (period_pi i) (h / period i)
  obtain ⟨b,hb⟩ := mul_near (eta ^ 40) etaDelta period_eta (k / 40)
  refine ⟨repr i h0 k0 * (a+b+41*a*b),?_⟩
  have hh : pi i ^ h = pi i ^ h0 * (pi i ^ period i) ^ (h / period i) := by
    conv_lhs => rw [← Nat.mod_add_div h (period i)]
    rw [pow_add, pow_mul]
  have hk : eta ^ k = eta ^ k0 * (eta ^ 40) ^ (k / 40) := by
    conv_lhs => rw [← Nat.mod_add_div k 40]
    rw [pow_add, pow_mul]
  simp only [repr]
  rw [hh,hk,ha,hb]
  change _ = other i * pi i ^ h0 * eta ^ k0 + _
  ring

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem base_cases (i : Fin 3) :
    ∀ (h : Fin (period i)) (k : Fin 40),
      (h.val % 2 = (if i = 0 then 1 else 0)) →
      (second (repr i h.val k.val) % 41 = 40) →
      (third (repr i h.val k.val) % 41 = 0) →
      ∃ r ∈ shifts i, r.1 = h.val ∧ r.2.1 = k.val := by
  fin_cases i <;> decide +kernel

private theorem exact_small (i : Fin 3) (r : ℕ × ℕ × ℤ) (hr : r ∈ shifts i) :
    repr i r.1 r.2.1 = Xin r.2.2 ∧ r.2.2 ≤ 8 ∧
      ¬ (41:ℤ) ∣ second (Xin r.2.2 * piDelta i) * third (Xin r.2.2 * etaDelta) -
                   second (Xin r.2.2 * etaDelta) * third (Xin r.2.2 * piDelta i) := by
  fin_cases i
  · change r ∈ [(1,0,-2), (3,1,0), (9,3,8)] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with H|H|H <;> subst r <;> decide +kernel
  · change r ∈ [(2,1,1),(6,2,5)] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with H|H <;> subst r <;> decide +kernel
  · change r ∈ [(2,1,-1),(4,2,3)] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with H|H <;> subst r <;> decide +kernel

private theorem bMod (f : C →+ ℤ) (A B Z : C) (h : A = B + 41*Z) :
    f A % 41 = f B % 41 := by
  have hs : (41:C)*Z = (41:ℕ) • Z := by exact (nsmul_eq_mul 41 Z).symm
  rw [h, map_add, hs, map_nsmul, nsmul_eq_mul]
  omega

theorem skolemImpossible (x : ℤ) (hx : 8 < x) (i : Fin 3) (h k : ℕ)
    (hodd : h % 2 = (if i = 0 then 1 else 0)) (heq : repr i h k = Xin x) : False := by
  let H := period i
  let h0 : Fin H := ⟨h % H, Nat.mod_lt _ (period_pos i)⟩
  let k0 : Fin 40 := ⟨k % 40, Nat.mod_lt _ (by decide)⟩
  have hparity : h0.val % 2 = h % 2 := by
    dsimp [h0]
    have hh := Nat.mod_add_div h H
    have hm := Nat.mul_mod H (h/H) 2
    have hH : H % 2 = 0 := period_even i
    rw [hH] at hm
    simp at hm
    omega
  obtain ⟨z,hz⟩ := repr_eq_of_mod i h k
  have b := bMod second _ _ z hz
  have c := bMod third _ _ z hz
  rw [heq] at b c
  change 40 = second (repr i h0.val k0.val) % 41 at b
  change 0 = third (repr i h0.val k0.val) % 41 at c
  obtain ⟨r,hr,rh,rk⟩ := base_cases i h0 k0 (hparity.trans hodd) b.symm c.symm
  obtain ⟨hrEq,hrSize,hd⟩ := exact_small i r hr
  have hsplit : h0.val + H*(h/H) = h := Nat.mod_add_div h H
  have ksplit : k0.val + 40*(k/40) = k := Nat.mod_add_div k 40
  have hequal :
    Xin r.2.2 * ((pi i ^ H) ^ (h/H) * (eta ^ 40) ^ (k/40)) = Xin x := by
    have hp := congrArg (fun z : ℕ => pi i ^ z) hsplit
    have hk := congrArg (fun z : ℕ => eta ^ z) ksplit
    simp only [pow_add,pow_mul] at hp hk
    rw [← heq, ← hrEq, repr,repr,rh,rk,← hp,← hk]
    ring
  obtain ⟨hu,hv⟩ := FrankLift.isolate second third (Xin r.2.2) (pi i ^ H) (eta ^ 40)
    (piDelta i) etaDelta (period_pi i) period_eta hd (h/H) (k/40)
    (by rw [hequal]; rfl) (by rw [hequal]; rfl)
  rw [hu,hv] at hequal
  simp only [pow_zero, mul_one] at hequal
  have := congrArg C.a hequal
  change r.2.2 = x at this
  omega

end Skolem72

namespace Skolem72

noncomputable section

def rtLo : ℝ := -2166312747398 / 1000000000000
def rtHi : ℝ := -2166312747397 / 1000000000000
def B (t : ℝ) : ℝ := (t^2+t)/2

theorem realCut : ∃ t : ℝ, rtLo ≤ t ∧ t ≤ rtHi ∧ t^3-t+8=0 := by
  have hle : rtLo ≤ rtHi := by norm_num [rtLo, rtHi]
  have hc : Continuous (fun t : ℝ => t^3-t+8) := by fun_prop
  have hh : (0:ℝ) ∈ Set.Icc (rtLo^3-rtLo+8) (rtHi^3-rtHi+8) := by
    constructor <;> norm_num [rtLo, rtHi]
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc hle hc.continuousOn hh
  exact ⟨t, ht.1, ht.2, hzero⟩

def ev (t : ℝ) (v : C) : ℝ := v.a + v.b*t + v.c*B t

theorem ev_mul (t : ℝ) (ht : t^3-t+8=0) (v w : C) :
    ev t (v*w) = ev t v * ev t w := by
  simp only [ev, mul_coord, mulC, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  unfold B
  linear_combination
    (-(v.b:ℝ)*w.c/2-(v.c:ℝ)*w.b/2-(v.c:ℝ)*w.c*(t+2)/4)*ht

theorem ev_pow (t : ℝ) (ht : t^3-t+8=0) (v : C) (n : ℕ) :
    ev t (v^n) = ev t v ^ n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    change ev t (zC 1) = 1
    norm_num [ev,zC]
  | succ n ih => rw [pow_succ,pow_succ,ev_mul t ht,ih]

theorem coeffBounds (t : ℝ) (lo : rtLo ≤ t) (hi : t ≤ rtHi) :
    (-2166312748/1000000000:ℝ) ≤ t ∧ t ≤ -2166312747/1000000000 ∧
    (1263299086/1000000000:ℝ) ≤ B t ∧ B t ≤ 1263299087/1000000000 := by
  unfold rtLo at lo
  unfold rtHi at hi
  refine ⟨by linarith,by linarith,?_,?_⟩
  · unfold B
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ -t + 2166312747397/1000000000000 - 1 by linarith)]
  · unfold B
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ -t + 2166312747398/1000000000000 - 1 by linarith)]

private def rR (t : ℝ) (v : C) : ℝ :=
  let r := -t/2
  let S := 3*t^2/4-1
  v.a+v.b*r+v.c*(r^2-S+r)/2
private def rI (t : ℝ) (v : C) : ℝ := v.b+v.c*(-t/2+1/2)

private theorem nm_real (t : ℝ) (ht : t^3-t+8=0) (v : C) :
    (nm v : ℝ) = ev t v * (rR t v ^ 2 + (3*t^2/4-1)*rI t v ^ 2) := by
  simp only [nm, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,ev,B,rR,rI]
  linear_combination
    (3*(v.a:ℝ)*v.b*v.c/2 + 3*v.a*(v.c:ℝ)^2/4 - (v.b:ℝ)^3
     - 3*(v.b:ℝ)^2*v.c/2 - v.b*(v.c:ℝ)^2/2 - (v.c:ℝ)^3*t^3/8
     + (v.c:ℝ)^3*t/8 + (v.c:ℝ)^3)*ht

theorem v_bound (t : ℝ) (lo : rtLo ≤ t) (hi : t ≤ rtHi)
    (ht : t^3-t+8=0) (v : C) (hn : nm v = 1)
    (hv0 : ev t eps ≤ ev t v) (hv1 : ev t v ≤ 1) :
    -35 ≤ v.b ∧ v.b ≤ 35 ∧ -12 ≤ v.c ∧ v.c ≤ 12 := by
  have ⟨tlo,thi,_,_⟩ := coeffBounds t lo hi
  have ht1 : (-217/100:ℝ) < t := by linarith
  have ht2 : t < -2166/1000 := by linarith
  have hT2 : (14/3:ℝ) < t^2 := by
    nlinarith [sq_nonneg (t + 2166/1000)]
  have hS : (5/2:ℝ) < (3*t^2/4-1) := by linarith
  have he : (1/484:ℝ) < ev t eps := by
    norm_num [ev,eps]
    linarith
  have hv : (1/484:ℝ) < ev t v := lt_of_lt_of_le he hv0
  have hv' : 0 < ev t v := by linarith
  have H := nm_real t ht v
  rw [hn,Int.cast_one] at H
  let W := (rR t v)^2 + (3*t^2/4-1)*(rI t v)^2
  have hW0 : 0 ≤ W := by
    dsimp [W]; positivity
  have hW : W < 484 := by
    by_contra! hnW
    have hmul := mul_lt_mul_of_pos_right hv (show 0 < W by linarith)
    change (1/484:ℝ)*W < ev t v * W at hmul
    change (1:ℝ) = ev t v * W at H
    linarith
  have habR : |rR t v| < 22 := by
    have hpos := mul_nonneg (show 0 ≤ 3*t^2/4-1 by linarith) (sq_nonneg (rI t v))
    have hR : (rR t v)^2 < 484 := by dsimp [W] at hW; linarith
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (rR t v + 22),sq_nonneg (rR t v - 22)]
  have habI : |rI t v| < 15 := by
    have hmul := mul_le_mul_of_nonneg_right (le_of_lt hS) (sq_nonneg (rI t v))
    have hI : (rI t v)^2 < 225 := by dsimp [W] at hW; nlinarith [sq_nonneg (rR t v)]
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (rI t v+15),sq_nonneg (rI t v-15)]
  have hD : ev t v - rR t v - (3*t/2)*rI t v = (v.c:ℝ)*(3*t^2-1)/2 := by
    dsimp [ev,rR,rI,B]
    ring
  have hAbs : |ev t v-rR t v-(3*t/2)*rI t v| < 73 := by
    have htAbs : |3*t/2| ≤ 33/10 := by
      rw [abs_le]; constructor <;> linarith
    have hp := mul_le_mul htAbs (le_of_lt habI) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 33/10)
    have htA := abs_sub (ev t v-rR t v) ((3*t/2)*rI t v)
    have hrA := abs_sub (ev t v) (rR t v)
    rw [abs_mul] at htA
    rw [abs_of_pos hv'] at hrA
    linarith
  rw [hD, abs_div, abs_mul, abs_of_pos (by linarith : 0 < 3*t^2-1), abs_of_pos (by norm_num : (0:ℝ)<2)] at hAbs
  have hC : |(v.c:ℝ)| < 12 := by
    nlinarith [mul_le_mul_of_nonneg_left (show (13:ℝ) ≤ 3*t^2-1 by linarith) (abs_nonneg (v.c:ℝ))]
  have hB : |(v.b:ℝ)| < 35 := by
    have hh : (v.b:ℝ) = rI t v-(v.c:ℝ)*(-t/2+1/2) := by dsimp [rI]; ring
    rw [hh]
    have htAbs : |-t/2+1/2| ≤ 8/5 := by rw [abs_le]; constructor <;> linarith
    have hp := mul_le_mul (le_of_lt hC) htAbs (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 12)
    have htriangle := abs_sub (rI t v) ((v.c:ℝ)*(-t/2+1/2))
    rw [abs_mul] at htriangle
    linarith
  rw [abs_lt] at hB hC
  exact ⟨by exact_mod_cast hB.1.le,by exact_mod_cast hB.2.le,
    by exact_mod_cast hC.1.le,by exact_mod_cast hC.2.le⟩

end

end Skolem72

namespace Skolem72

theorem evOne (t : ℝ) : ev t (1:C)=1 := by
  change ev t (zC 1)=1
  norm_num [ev,zC]

theorem evXin (t : ℝ) (x : ℤ) : ev t (Xin x) = x-t := by
  simp [Xin,ev,sub_eq_add_neg]

theorem evPi (t : ℝ) (lo : rtLo ≤ t) (hi : t ≤ rtHi) (i : Fin 3) :
    0 < ev t (pi i) ∧ ev t (pi i) ≤ 1 := by
  have ⟨tl,th,bl,bh⟩ := coeffBounds t lo hi
  fin_cases i
  · change 0 < ev t ⟨-2,-1,0⟩ ∧ ev t ⟨-2,-1,0⟩ ≤ 1
    norm_num [ev]
    constructor <;> linarith
  · change 0 < ev t ⟨-1,0,1⟩ ∧ ev t ⟨-1,0,1⟩ ≤ 1
    norm_num [ev]
    constructor <;> linarith
  · change 0 < ev t ⟨1,1,1⟩ ∧ ev t ⟨1,1,1⟩ ≤ 1
    norm_num [ev]
    constructor <;> linarith

theorem evOther (t : ℝ) (lo : rtLo ≤ t) (hi : t ≤ rtHi) (i : Fin 3) :
    0 < ev t (other i) ∧ ev t (other i) ≤ 1 := by
  fin_cases i
  · change 0 < ev t (1:C) ∧ ev t (1:C) ≤ 1
    rw [evOne]; norm_num
  · exact evPi t lo hi 2
  · exact evPi t lo hi 1

theorem evUnitLarge (t : ℝ) (lo : rtLo ≤ t) (hi : t ≤ rtHi) (ht : t^3-t+8=0)
    (x : ℤ) (hx : 8 < x) (i : Fin 3) (d : ℕ) (u : C)
    (heq : Xin x = other i * pi i ^ d * u) : 1 < ev t u := by
  have ⟨_,tH,_,_⟩ := coeffBounds t lo hi
  have hx' : (8:ℝ) < x := by exact_mod_cast hx
  have hL : 1 < ev t (Xin x) := by rw [evXin]; linarith
  have hp := evPi t lo hi i
  have ho := evOther t lo hi i
  have hd0 : 0 ≤ ev t (pi i)^d := pow_nonneg hp.1.le _
  have hd1 : ev t (pi i)^d ≤ 1 := pow_le_one₀ hp.1.le hp.2
  by_contra! hu
  have hm : ev t (other i)*ev t (pi i)^d ≤ 1 := by
    simpa using mul_le_mul ho.2 hd1 hd0 (by norm_num : (0:ℝ) ≤ 1)
  have hm0 : 0 ≤ ev t (other i)*ev t (pi i)^d := mul_nonneg ho.1.le hd0
  have hmul := mul_le_mul_of_nonneg_left hu hm0
  rw [heq,ev_mul t ht,ev_mul t ht,ev_pow t ht] at hL
  linarith

end Skolem72

namespace Skolem72

private def ufScaled (v : C) : ℤ :=
  1000000000*v.a + (-2166312748)*v.b + 1263299086*v.c

private def ufBase (b c : ℤ) : ℤ :=
  (1000000000 - (-2166312748)*b - 1263299086*c) / 1000000000

private def ufCandidate (b : Fin 71) (c : Fin 25) (d : Fin 2) : C :=
  let y : ℤ := (b.val : ℤ) - 35
  let z : ℤ := (c.val : ℤ) - 12
  ⟨ufBase y z + (d.val : ℤ), y, z⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem ufTable : ∀ (b : Fin 71) (c : Fin 25) (d : Fin 2),
    let v := ufCandidate b c d
    2000000 ≤ ufScaled v → ufScaled v ≤ 1000000047 → nm v = 1 →
    v = 1 ∨ v = eps := by
  decide +kernel

private theorem ufTableLift (v : C) (hb0 : -35 ≤ v.b) (hb1 : v.b ≤ 35)
    (hc0 : -12 ≤ v.c) (hc1 : v.c ≤ 12) (hw0 : 2000000 ≤ ufScaled v)
    (hw1 : ufScaled v ≤ 1000000047) (hn : nm v = 1) :
    v = 1 ∨ v = eps := by
  have ha0 : ufBase v.b v.c ≤ v.a := by
    unfold ufBase
    unfold ufScaled at hw0
    omega
  have ha1 : v.a ≤ ufBase v.b v.c + 1 := by
    unfold ufBase
    unfold ufScaled at hw1
    omega
  let b : Fin 71 := ⟨(v.b+35).toNat, by omega⟩
  let c : Fin 25 := ⟨(v.c+12).toNat, by omega⟩
  let d : Fin 2 := ⟨(v.a-ufBase v.b v.c).toNat, by omega⟩
  have hb : (b.val : ℤ) - 35 = v.b := by dsimp [b]; omega
  have hc : (c.val : ℤ) - 12 = v.c := by dsimp [c]; omega
  have hd : (d.val : ℤ) = v.a - ufBase v.b v.c := by dsimp [d]; omega
  have hv : ufCandidate b c d = v := by
    unfold ufCandidate
    simp only [hb, hc, hd]
    apply C.coord_eq
    · change ufBase v.b v.c + (v.a - ufBase v.b v.c) = v.a
      omega
    · rfl
    · rfl
  have h := ufTable b c d
  simp only [hv] at h
  exact h hw0 hw1 hn

private theorem ufOne (t : ℝ) : ev t (1 : C) = 1 := by
  change ((1:ℤ):ℝ) + ((0:ℤ):ℝ)*t + ((0:ℤ):ℝ)*B t = 1
  norm_num

private theorem ufEps (t : ℝ) (lo : rtLo ≤ t) (hi : t ≤ rtHi) :
    (1/484:ℝ) < ev t eps ∧ ev t eps < 1 := by
  obtain ⟨hlo,hhi,_,_⟩ := coeffBounds t lo hi
  change (1/484:ℝ) < ((13:ℤ):ℝ)+((6:ℤ):ℝ)*t+((0:ℤ):ℝ)*B t ∧
    ((13:ℤ):ℝ)+((6:ℤ):ℝ)*t+((0:ℤ):ℝ)*B t < 1
  push_cast
  constructor <;> linarith

private theorem ufClose (t : ℝ) (lo : rtLo ≤ t) (hi : t ≤ rtHi) (v : C)
    (hb0 : -35 ≤ v.b) (hb1 : v.b ≤ 35) (hc0 : -12 ≤ v.c) (hc1 : v.c ≤ 12) :
    |1000000000*ev t v - (ufScaled v : ℝ)| ≤ 47 := by
  obtain ⟨t0,t1,B0,B1⟩ := coeffBounds t lo hi
  have hT : |1000000000*t - (-2166312748)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hB : |1000000000*B t - 1263299086| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hrb : |(v.b : ℝ)| ≤ 35 := by
    rw [abs_le]; exact ⟨by exact_mod_cast hb0,by exact_mod_cast hb1⟩
  have hrc : |(v.c : ℝ)| ≤ 12 := by
    rw [abs_le]; exact ⟨by exact_mod_cast hc0,by exact_mod_cast hc1⟩
  let E1 := (v.b : ℝ)*(1000000000*t - (-2166312748))
  let E2 := (v.c : ℝ)*(1000000000*B t - 1263299086)
  have e1 : |E1| ≤ 35 := by
    dsimp [E1]
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul hrb hT (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 35)
  have e2 : |E2| ≤ 12 := by
    dsimp [E2]
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul hrc hB (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 12)
  have h : 1000000000*ev t v - (ufScaled v : ℝ) = E1+E2 := by
    unfold ufScaled ev E1 E2
    push_cast
    ring
  rw [h]
  linarith [abs_add_le E1 E2]

theorem unitBetween (t : ℝ) (lo : rtLo ≤ t) (hi : t ≤ rtHi)
    (ht : t^3-t+8=0) (v : C) (hn : nm v = 1)
    (hv0 : ev t eps ≤ ev t v) (hv1 : ev t v ≤ 1) :
    v = 1 ∨ v = eps := by
  obtain ⟨hb0,hb1,hc0,hc1⟩ := v_bound t lo hi ht v hn hv0 hv1
  have h := ufClose t lo hi v hb0 hb1 hc0 hc1
  rw [abs_le] at h
  have he := (ufEps t lo hi).1
  have hw0 : (2000000:ℝ) ≤ (ufScaled v : ℝ) := by linarith
  have hw1 : (ufScaled v : ℝ) ≤ 1000000047 := by linarith
  exact ufTableLift v hb0 hb1 hc0 hc1 (by exact_mod_cast hw0) (by exact_mod_cast hw1) hn

private theorem ufNormMul (v w : C) : nm (v*w) = nm v * nm w := by
  simp only [mul_coord, mulC, nm]
  ring

private theorem ufNormEpsPow (k : ℕ) : nm (eps^k) = 1 := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    rw [pow_succ, ufNormMul, ih]
    decide +kernel

theorem unitPower (t : ℝ) (lo : rtLo ≤ t) (hi : t ≤ rtHi) (ht : t^3-t+8=0)
    (u : C) (hn : nm u = 1) (hu : 1 ≤ ev t u) : ∃ k : ℕ, u = eta^k := by
  obtain ⟨heL,heR⟩ := ufEps t lo hi
  have he : 0 < ev t eps := by linarith
  have hU : 0 < ev t u := by linarith
  have hex : ∃ k : ℕ, ev t u * ev t eps ^ k ≤ 1 := by
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (x := 1 / ev t u) (div_pos (by norm_num) hU) heR
    refine ⟨k,(le_of_lt ?_)⟩
    rw [mul_comm]
    exact (lt_div_iff₀ hU).mp hk
  let k := Nat.find hex
  have hk : ev t u * ev t eps ^ k ≤ 1 := Nat.find_spec hex
  have hkL : ev t eps < ev t u * ev t eps ^ k := by
    by_cases hzero : k = 0
    · rw [hzero,pow_zero,mul_one]
      exact lt_of_lt_of_le heR hu
    · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hzero
      have hjLt : j < Nat.find hex := by rw [← show k = Nat.find hex from rfl,hj]; omega
      have hprev : 1 < ev t u * ev t eps ^ j := lt_of_not_ge (Nat.find_min hex hjLt)
      have hm := mul_lt_mul_of_pos_right hprev he
      rw [one_mul] at hm
      rw [hj,pow_succ,← mul_assoc]
      exact hm
  let v := u*eps^k
  have hEval : ev t v = ev t u * ev t eps ^ k := by
    change ev t (u * eps ^ k) = _
    rw [ev_mul t ht, ev_pow t ht]
  have hvN : nm v = 1 := by
    change nm (u * eps ^ k) = 1
    rw [ufNormMul, hn, ufNormEpsPow, mul_one]
  have hv : v = 1 := by
    rcases unitBetween t lo hi ht v hvN (by rw [hEval]; exact hkL.le) (by rw [hEval]; exact hk) with h | h
    · exact h
    · exfalso
      rw [← hEval,h] at hkL
      exact (lt_irrefl _) hkL
  have hpow : eps ^ k * eta ^ k = 1 := by rw [← mul_pow,eps_eta,one_pow]
  refine ⟨k,?_⟩
  calc
    u = u * (eps ^ k * eta ^ k) := by rw [hpow,mul_one]
    _ = v * eta^k := by change _ = (u*eps^k)*eta^k; rw [mul_assoc]
    _ = eta^k := by rw [hv,one_mul]

end Skolem72

namespace TetraBounded
def tetra (n : ℕ) : ℕ := n * (n+1) * (n+2) / 6

theorem prod_dvd_two (n : ℕ) : 2 ∣ n * (n+1) * (n+2) := by
  by_cases h : 2 ∣ n
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (show 2 ∣ n+1 by omega) _) _

theorem prod_dvd_three (n : ℕ) : 3 ∣ n * (n+1) * (n+2) := by
  by_cases h₀ : 3 ∣ n
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h₀ _) _
  by_cases h₁ : 3 ∣ n+1
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h₁ _) _
  · exact dvd_mul_of_dvd_right (show 3 ∣ n+2 by omega) _

theorem tetra_mul (n : ℕ) : 6 * tetra n = n * (n+1) * (n+2) := by
  exact Nat.mul_div_cancel' ((by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd
    (prod_dvd_two n) (prod_dvd_three n))

theorem pow_ofTetra (n j : ℕ) (h : (3 / 2 : ℚ) * tetra n + 2 = 2 ^ j) :
    n * (n+1) * (n+2) + 8 = 2 ^ (j+2) := by
  have ht : (6 : ℚ) * (tetra n : ℚ) = n * (n+1) * (n+2) := by exact_mod_cast tetra_mul n
  have ha : (n : ℚ) * (n+1) * (n+2) + 8 = 2 ^ (j+2) := by
    rw [← ht, pow_add]
    norm_num
    linarith only [h]
  exact_mod_cast ha

theorem exp_odd (n e : ℕ) (h : n * (n+1) * (n+2) + 8 = 2 ^ e) : e % 2 = 1 := by
  have hh : 3 ∣ n * (n+1) * (n+2) := prod_dvd_three n
  have hp : (2^e : ℕ) % 3 = 2 := by
    rw [← h, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hh]
  by_contra hn
  have he : e = 2 * (e/2) := by omega
  have hope : (2^e : ℕ) % 3 = 1 := by
    rw [he, pow_mul, Nat.pow_mod]
    simp
  omega

end TetraBounded

namespace Skolem72

theorem noCubic
    (x : ℤ) (e : ℕ) (hx : 8 < x) (ho : e%2=1) (hp : x^3-x+8=(2:ℤ)^e) : False := by
  have hnm : nm (Xin x) = (2:ℤ)^e := (nm_Xin x).trans hp
  obtain ⟨i,d,u,hu,hd,hf⟩ := Xin_factor x e hnm
  have hf' : Xin x = other i * pi i ^ d * u := hf
  obtain ⟨t,lo,hi,ht⟩ := realCut
  have hu1 : 1 < ev t u := evUnitLarge t lo hi ht x hx i d u hf'
  obtain ⟨k,rfl⟩ := unitPower t lo hi ht u hu hu1.le
  have hpar : d%2=(if i=0 then 1 else 0) := by
    by_cases h : i=0 <;> simp [h] at hd ⊢ <;> omega
  exact skolemImpossible x hx i d k hpar hf'.symm

theorem noTetraPower
    (n : ℕ) (hn : 84 < TetraBounded.tetra n) (j : ℕ) :
    (3 / 2 : ℚ) * TetraBounded.tetra n + 2 ≠ 2 ^ j := by
  intro hf
  have hn8 : 8 ≤ n := by
    by_contra! hlt
    interval_cases n <;> norm_num [TetraBounded.tetra] at hn
  have ht := TetraBounded.pow_ofTetra n j hf
  have ho := TetraBounded.exp_odd n (j+2) ht
  have hz : (n:ℤ)*((n:ℤ)+1)*((n:ℤ)+2)+8 = (2:ℤ)^(j+2) := by exact_mod_cast ht
  have hz' : ((n:ℤ)+1)^3-((n:ℤ)+1)+8 = (2:ℤ)^(j+2) := by
    convert hz using 1
    ring
  exact noCubic ((n:ℤ)+1) (j+2) (by omega) ho hz'

end Skolem72

theorem OMA.solution : type_of% @OMA.S_oeis_a217482.main :=
  Skolem72.noTetraPower
