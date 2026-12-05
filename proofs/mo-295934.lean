import OMAStatements.S_mo_295934
namespace OMA.P_mo_295934
open Polynomial OMA.S_mo_295934
noncomputable section

def xA : A := (X, 0)
def eA : A := (0, 1)
def xB : B := (X, 0, 0, 0)

def lmulA (a : A) : A →ₗ[ℂ] A where
  toFun f := mulA a f
  map_add' f g := by
    simp only [mulA, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]
    refine ⟨?_, ?_⟩ <;> ring
  map_smul' c f := by
    simp only [mulA, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, RingHom.id_apply, Prod.mk.injEq,
      smul_eq_C_mul]
    refine ⟨?_, ?_⟩ <;> ring

def dXA : A →ₗ[ℂ] A :=
  (der ∘ₗ LinearMap.fst ℂ ℂ[X] ℂ[X]).prod (der ∘ₗ LinearMap.snd ℂ ℂ[X] ℂ[X])
def dEA : A →ₗ[ℂ] A := (LinearMap.snd ℂ ℂ[X] ℂ[X]).prod 0
def DA (a b : A) : A →ₗ[ℂ] A := lmulA a ∘ₗ dXA + lmulA b ∘ₗ dEA
def Xg (c u v : B) : B →ₗ[ℂ] B := lmulB c ∘ₗ dX + lmulB u ∘ₗ dE1 + lmulB v ∘ₗ dE2

theorem ev_add_od {V : Type} [AddCommGroup V] [Module ℂ V] (P D : V →ₗ[ℂ] V) :
    evenPart P D + oddPart P D = D := by
  apply LinearMap.ext
  intro v
  simp only [evenPart, oddPart, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.comp_apply]
  module

theorem ev_comm {V : Type} [AddCommGroup V] [Module ℂ V] (P D : V →ₗ[ℂ] V)
    (hP : ∀ v, P (P v) = v) : evenPart P D ∘ₗ P = P ∘ₗ evenPart P D := by
  apply LinearMap.ext
  intro v
  simp only [evenPart, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, hP,
    map_add, map_smul]
  module

theorem od_anti {V : Type} [AddCommGroup V] [Module ℂ V] (P D : V →ₗ[ℂ] V)
    (hP : ∀ v, P (P v) = v) : oddPart P D ∘ₗ P = -(P ∘ₗ oddPart P D) := by
  apply LinearMap.ext
  intro v
  simp only [oddPart, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, hP,
    map_sub, map_smul, LinearMap.neg_apply]
  module

theorem ev_sub {V : Type} [AddCommGroup V] [Module ℂ V] (P D E : V →ₗ[ℂ] V) :
    evenPart P (D - E) = evenPart P D - evenPart P E := by
  apply LinearMap.ext
  intro v
  simp only [evenPart, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.sub_apply, map_sub]
  module

theorem od_sub {V : Type} [AddCommGroup V] [Module ℂ V] (P D E : V →ₗ[ℂ] V) :
    oddPart P (D - E) = oddPart P D - oddPart P E := by
  apply LinearMap.ext
  intro v
  simp only [oddPart, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.sub_apply, map_sub]
  module

theorem parB_sq (v : B) : parB (parB v) = v := by
  obtain ⟨f0, f1, f2, f3⟩ := v
  simp [parB, c0, c1, c2, c12]

theorem parA_sq (v : A) : parA (parA v) = v := by
  obtain ⟨f0, f1⟩ := v
  simp [parA]

theorem mulB_sub_left (a p b : B) : mulB (a - p) b = mulB a b - mulB p b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨p0, p1, p2, p3⟩ := p
  obtain ⟨b0, b1, b2, b3⟩ := b
  simp only [mulB, Prod.mk_sub_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem mulB_sub_right (a b p : B) : mulB a (b - p) = mulB a b - mulB a p := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨p0, p1, p2, p3⟩ := p
  obtain ⟨b0, b1, b2, b3⟩ := b
  simp only [mulB, Prod.mk_sub_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem mulA_sub_left (a p b : A) : mulA (a - p) b = mulA a b - mulA p b := by
  obtain ⟨a0, a1⟩ := a
  obtain ⟨p0, p1⟩ := p
  obtain ⟨b0, b1⟩ := b
  simp only [mulA, Prod.mk_sub_mk, Prod.mk.injEq]
  refine ⟨?_, ?_⟩ <;> ring

theorem mulA_sub_right (a b p : A) : mulA a (b - p) = mulA a b - mulA a p := by
  obtain ⟨a0, a1⟩ := a
  obtain ⟨p0, p1⟩ := p
  obtain ⟨b0, b1⟩ := b
  simp only [mulA, Prod.mk_sub_mk, Prod.mk.injEq]
  refine ⟨?_, ?_⟩ <;> ring

theorem zeroB (Q : B → B) (hQ : Q (1, 0, 0, 0) = (1, 0, 0, 0)) (D : B →ₗ[ℂ] B)
    (hD : ∀ a b, D (mulB a b) = mulB (D a) b + mulB (Q a) (D b))
    (hx : D xB = 0) (h1 : D eps1 = 0) (h2 : D eps2 = 0) : D = 0 := by
  have m0 : ∀ a : B, mulB 0 a = 0 := by intro a; simp [mulB]
  have m0' : ∀ a : B, mulB a 0 = 0 := by intro a; simp [mulB]
  have one : D (1, 0, 0, 0) = 0 := by
    have h := hD (1, 0, 0, 0) (1, 0, 0, 0)
    rw [hQ] at h
    have e2 : ∀ a : B, mulB a (1, 0, 0, 0) = a := by intro a; simp [mulB]
    have e3 : ∀ a : B, mulB (1, 0, 0, 0) a = a := by intro a; simp [mulB]
    rw [e2, e3, e2] at h
    simpa using h
  have pw : ∀ n : ℕ, D (X ^ n, 0, 0, 0) = 0 := by
    intro n
    induction n with
    | zero => simpa using one
    | succ n ih =>
      have e : (((X : ℂ[X]) ^ (n + 1), (0 : ℂ[X]), (0 : ℂ[X]), (0 : ℂ[X])) : B)
          = mulB xB (X ^ n, 0, 0, 0) := by simp [mulB, xB, pow_succ, mul_comm]
      rw [e, hD, hx, ih, m0, m0', add_zero]
  have pol : ∀ p : ℂ[X], D (p, 0, 0, 0) = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have e : ((p + q, 0, 0, 0) : B) = (p, 0, 0, 0) + (q, 0, 0, 0) := by simp
      rw [e, map_add, hp, hq, add_zero]
    | monomial n c =>
      have e : ((monomial n c, 0, 0, 0) : B) = c • ((X ^ n, 0, 0, 0) : B) := by
        simp [← C_mul_X_pow_eq_monomial, smul_eq_C_mul]
      rw [e, map_smul, pw, smul_zero]
  apply LinearMap.ext
  rintro ⟨f0, f1, f2, f3⟩
  have e : ((f0, f1, f2, f3) : B) = (f0, 0, 0, 0) + mulB (f1, 0, 0, 0) eps1
      + mulB (f2, 0, 0, 0) eps2 + mulB (f3, 0, 0, 0) (mulB eps1 eps2) := by
    simp [mulB, eps1, eps2]
  rw [e]
  simp only [map_add, hD, pol, h1, h2, m0, m0', add_zero, LinearMap.zero_apply]

theorem zeroA (Q : A → A) (hQ : Q (1, 0) = (1, 0)) (D : A →ₗ[ℂ] A)
    (hD : ∀ a b, D (mulA a b) = mulA (D a) b + mulA (Q a) (D b))
    (hx : D xA = 0) (h1 : D eA = 0) : D = 0 := by
  have m0 : ∀ a : A, mulA 0 a = 0 := by intro a; simp [mulA]
  have m0' : ∀ a : A, mulA a 0 = 0 := by intro a; simp [mulA]
  have one : D (1, 0) = 0 := by
    have h := hD (1, 0) (1, 0)
    rw [hQ] at h
    have e2 : ∀ a : A, mulA a (1, 0) = a := by intro a; simp [mulA]
    have e3 : ∀ a : A, mulA (1, 0) a = a := by intro a; simp [mulA]
    rw [e2, e3, e2] at h
    simpa using h
  have pw : ∀ n : ℕ, D (X ^ n, 0) = 0 := by
    intro n
    induction n with
    | zero => simpa using one
    | succ n ih =>
      have e : (((X : ℂ[X]) ^ (n + 1), (0 : ℂ[X])) : A)
          = mulA xA (X ^ n, 0) := by simp [mulA, xA, pow_succ, mul_comm]
      rw [e, hD, hx, ih, m0, m0', add_zero]
  have pol : ∀ p : ℂ[X], D (p, 0) = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have e : ((p + q, 0) : A) = (p, 0) + (q, 0) := by simp
      rw [e, map_add, hp, hq, add_zero]
    | monomial n c =>
      have e : ((monomial n c, 0) : A) = c • ((X ^ n, 0) : A) := by
        simp [← C_mul_X_pow_eq_monomial, smul_eq_C_mul]
      rw [e, map_smul, pw, smul_zero]
  apply LinearMap.ext
  rintro ⟨f0, f1⟩
  have e : ((f0, f1) : A) = (f0, 0) + mulA (f1, 0) eA := by
    simp [mulA, eA]
  rw [e]
  simp only [map_add, hD, pol, h1, m0, m0', add_zero, LinearMap.zero_apply]

theorem sderXg (c u v : B) : IsSDer mulB parB (Xg c u v) := by
  obtain ⟨c0, c1, c2, c3⟩ := c
  obtain ⟨u0, u1, u2, u3⟩ := u
  obtain ⟨v0, v1, v2, v3⟩ := v
  refine ⟨⟨ev_comm _ _ parB_sq, ?_⟩, ⟨od_anti _ _ parB_sq, ?_⟩⟩
  · rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩
    simp [Xg, lmulB, mulB, dX, dE1, dE2, parB, OMA.S_mo_295934.c0, OMA.S_mo_295934.c1,
      OMA.S_mo_295934.c2, c12, der, evenPart, smul_eq_C_mul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩
    simp [Xg, lmulB, mulB, dX, dE1, dE2, parB, OMA.S_mo_295934.c0, OMA.S_mo_295934.c1,
      OMA.S_mo_295934.c2, c12, der, oddPart, smul_eq_C_mul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem sderDA (a b : A) : IsSDer mulA parA (DA a b) := by
  obtain ⟨a0, a1⟩ := a
  obtain ⟨b0, b1⟩ := b
  refine ⟨⟨ev_comm _ _ parA_sq, ?_⟩, ⟨od_anti _ _ parA_sq, ?_⟩⟩
  · rintro ⟨f0, f1⟩ ⟨g0, g1⟩
    simp [DA, lmulA, mulA, dXA, dEA, parA, der, evenPart, smul_eq_C_mul]
    refine ⟨?_, ?_⟩ <;> ring
  · rintro ⟨f0, f1⟩ ⟨g0, g1⟩
    simp [DA, lmulA, mulA, dXA, dEA, parA, der, oddPart, smul_eq_C_mul]
    refine ⟨?_, ?_⟩ <;> ring

def cX (a b : A) : B := (a.1, C (1/2) * (a.2 - b.1), -(C (1/2) * C Complex.I * (a.2 + b.1)), 0)
def d1 (a b : A) : B := (C (1/2) * (b.1 - a.2), C (1/2) * derivative a.1,
  C (1/2) * C Complex.I * (derivative a.1 - 2 * b.2),
  C (1/2) * C Complex.I * (derivative a.2 + derivative b.1))
def d2 (a b : A) : B := (C (1/2) * C Complex.I * (a.2 + b.1),
  C (1/2) * C Complex.I * (2 * b.2 - derivative a.1),
  C (1/2) * derivative a.1, C (1/2) * (derivative a.2 - derivative b.1))
def Xop (a b : A) : B →ₗ[ℂ] B := Xg (cX a b) (d1 a b) (d2 a b)

theorem hJ : (C Complex.I : ℂ[X]) * C Complex.I = -1 := by
  rw [← C_mul, Complex.I_mul_I]; simp
theorem hH : (2 : ℂ[X]) * C (2⁻¹) = 1 := by
  rw [← map_ofNat (C : ℂ →+* ℂ[X]) 2, ← C_mul]; norm_num

theorem Xg_x (c u v : B) : Xg c u v xB = c := by
  obtain ⟨k0, k1, k2, k3⟩ := c
  obtain ⟨u0, u1, u2, u3⟩ := u
  obtain ⟨v0, v1, v2, v3⟩ := v
  simp [Xg, lmulB, mulB, dX, dE1, dE2, c0, c1, c2, c12, der, xB]

theorem Xg_e1 (c u v : B) : Xg c u v eps1 = u := by
  obtain ⟨k0, k1, k2, k3⟩ := c
  obtain ⟨u0, u1, u2, u3⟩ := u
  obtain ⟨v0, v1, v2, v3⟩ := v
  simp [Xg, lmulB, mulB, dX, dE1, dE2, c0, c1, c2, c12, der, eps1]

theorem Xg_e2 (c u v : B) : Xg c u v eps2 = v := by
  obtain ⟨k0, k1, k2, k3⟩ := c
  obtain ⟨u0, u1, u2, u3⟩ := u
  obtain ⟨v0, v1, v2, v3⟩ := v
  simp [Xg, lmulB, mulB, dX, dE1, dE2, c0, c1, c2, c12, der, eps2]

theorem DA_x (a b : A) : DA a b xA = a := by
  obtain ⟨a0, a1⟩ := a
  obtain ⟨b0, b1⟩ := b
  simp [DA, lmulA, mulA, dXA, dEA, der, xA]

theorem DA_e (a b : A) : DA a b eA = b := by
  obtain ⟨a0, a1⟩ := a
  obtain ⟨b0, b1⟩ := b
  simp [DA, lmulA, mulA, dXA, dEA, der, eA]

theorem classB (Y : B →ₗ[ℂ] B) (h : IsSDer mulB parB Y) :
    Y = Xg (Y xB) (Y eps1) (Y eps2) := by
  obtain ⟨G, hGdef⟩ : ∃ G, G = Xg (Y xB) (Y eps1) (Y eps2) := ⟨_, rfl⟩
  have hG : IsSDer mulB parB G := hGdef ▸ sderXg _ _ _
  rw [← hGdef]
  have zx : (Y - G) xB = 0 := by simp [hGdef, Xg_x]
  have z1 : (Y - G) eps1 = 0 := by simp [hGdef, Xg_e1]
  have z2 : (Y - G) eps2 = 0 := by simp [hGdef, Xg_e2]
  have px : parB xB = xB := by simp [parB, xB, c0, c1, c2, c12]
  have p1 : parB eps1 = -eps1 := by simp [parB, eps1, c0, c1, c2, c12]
  have p2 : parB eps2 = -eps2 := by simp [parB, eps2, c0, c1, c2, c12]
  have hev : evenPart parB (Y - G) = 0 := by
    apply zeroB id rfl
    · intro a b
      rw [ev_sub]
      simp only [LinearMap.sub_apply, h.1.2, hG.1.2, mulB_sub_left, mulB_sub_right, id]
      abel
    · simp [evenPart, px, zx]
    · simp [evenPart, p1, sub_eq_zero.mp z1]
    · simp [evenPart, p2, sub_eq_zero.mp z2]
  have hod : oddPart parB (Y - G) = 0 := by
    apply zeroB parB (by simp [parB, c0, c1, c2, c12])
    · intro a b
      rw [od_sub]
      simp only [LinearMap.sub_apply, h.2.2, hG.2.2, mulB_sub_left, mulB_sub_right]
      abel
    · simp [oddPart, px, zx]
    · simp [oddPart, p1, sub_eq_zero.mp z1]
    · simp [oddPart, p2, sub_eq_zero.mp z2]
  have e := ev_add_od parB (Y - G)
  rw [hev, hod, zero_add] at e
  exact sub_eq_zero.mp e.symm

theorem classA (Y : A →ₗ[ℂ] A) (h : IsSDer mulA parA Y) :
    Y = DA (Y xA) (Y eA) := by
  obtain ⟨G, hGdef⟩ : ∃ G, G = DA (Y xA) (Y eA) := ⟨_, rfl⟩
  have hG : IsSDer mulA parA G := hGdef ▸ sderDA _ _
  rw [← hGdef]
  have zx : (Y - G) xA = 0 := by simp [hGdef, DA_x]
  have z1 : (Y - G) eA = 0 := by simp [hGdef, DA_e]
  have px : parA xA = xA := by simp [parA, xA]
  have p1 : parA eA = -eA := by simp [parA, eA]
  have hev : evenPart parA (Y - G) = 0 := by
    apply zeroA id rfl
    · intro a b
      rw [ev_sub]
      simp only [LinearMap.sub_apply, h.1.2, hG.1.2, mulA_sub_left, mulA_sub_right, id]
      abel
    · simp [evenPart, px, zx]
    · simp [evenPart, p1, sub_eq_zero.mp z1]
  have hod : oddPart parA (Y - G) = 0 := by
    apply zeroA parA (by simp [parA])
    · intro a b
      rw [od_sub]
      simp only [LinearMap.sub_apply, h.2.2, hG.2.2, mulA_sub_left, mulA_sub_right]
      abel
    · simp [oddPart, px, zx]
    · simp [oddPart, p1, sub_eq_zero.mp z1]
  have e := ev_add_od parA (Y - G)
  rw [hev, hod, zero_add] at e
  exact sub_eq_zero.mp e.symm

theorem Xop_th1 (a b : A) : sbr parB (Xop a b) theta1 =
    lmulB (sbr parB (Xop a b) theta1 eps1) ∘ₗ theta1
      + lmulB (sbr parB (Xop a b) theta1 eps2) ∘ₗ theta2 := by
  obtain ⟨a0, a1⟩ := a
  obtain ⟨b0, b1⟩ := b
  apply LinearMap.ext
  rintro ⟨f0, f1, f2, f3⟩
  have h1 := hJ
  have h2 := hH
  simp [Xop, Xg, cX, d1, d2, theta1, theta2, lmulB, mulB, eps1, eps2, dX, dE1, dE2, parB, c0, c1,
    c2, c12, der, evenPart, oddPart, sbr, smul_eq_C_mul]
  generalize (C (2⁻¹ : ℂ) : ℂ[X]) = H at *
  generalize (C Complex.I : ℂ[X]) = J at *
  grind

theorem Xop_th2 (a b : A) : sbr parB (Xop a b) theta2 =
    lmulB (sbr parB (Xop a b) theta2 eps1) ∘ₗ theta1
      + lmulB (sbr parB (Xop a b) theta2 eps2) ∘ₗ theta2 := by
  obtain ⟨a0, a1⟩ := a
  obtain ⟨b0, b1⟩ := b
  apply LinearMap.ext
  rintro ⟨f0, f1, f2, f3⟩
  have h1 := hJ
  have h2 := hH
  simp [Xop, Xg, cX, d1, d2, theta1, theta2, lmulB, mulB, eps1, eps2, dX, dE1, dE2, parB, c0, c1,
    c2, c12, der, evenPart, oddPart, sbr, smul_eq_C_mul]
  generalize (C (2⁻¹ : ℂ) : ℂ[X]) = H at *
  generalize (C Complex.I : ℂ[X]) = J at *
  grind

theorem Xop_mem (a b : A) : Xop a b ∈ gB :=
  ⟨sderXg _ _ _, ⟨_, _, Xop_th1 a b⟩, ⟨_, _, Xop_th2 a b⟩⟩

theorem Xop_inj (a b p q : A) (h : Xop a b = Xop p q) : a = p ∧ b = q := by
  have hx := LinearMap.congr_fun h xB
  have he := LinearMap.congr_fun h eps1
  rw [Xop, Xop, Xg_x, Xg_x] at hx
  rw [Xop, Xop, Xg_e1, Xg_e1] at he
  obtain ⟨a0, a1⟩ := a
  obtain ⟨b0, b1⟩ := b
  obtain ⟨p0, p1⟩ := p
  obtain ⟨q0, q1⟩ := q
  have h1 := hJ
  have h2 := hH
  simp only [cX, d1, Prod.mk.injEq, one_div] at hx he
  generalize (C (2⁻¹ : ℂ) : ℂ[X]) = H at *
  generalize (C Complex.I : ℂ[X]) = J at *
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;> grind

theorem Xg_congr (c u v c' u' v' : B) (h1 : c = c') (h2 : u = u') (h3 : v = v') :
    Xg c u v = Xg c' u' v' := by
  subst h1 h2 h3
  rfl

theorem solveB (c u v : B) (h : Xg c u v ∈ gB) : ∃ a b : A, Xg c u v = Xop a b := by
  obtain ⟨-, ⟨α, β, h1⟩, ⟨γ, δ, h2⟩⟩ := h
  have t1 := LinearMap.congr_fun h1 xB
  have t2 := LinearMap.congr_fun h1 eps1
  have t3 := LinearMap.congr_fun h1 eps2
  have t4 := LinearMap.congr_fun h2 xB
  have t5 := LinearMap.congr_fun h2 eps1
  have t6 := LinearMap.congr_fun h2 eps2
  clear h1 h2
  obtain ⟨k0, k1, k2, k3⟩ := c
  obtain ⟨u0, u1, u2, u3⟩ := u
  obtain ⟨v0, v1, v2, v3⟩ := v
  obtain ⟨α0, α1, α2, α3⟩ := α
  obtain ⟨β0, β1, β2, β3⟩ := β
  obtain ⟨γ0, γ1, γ2, γ3⟩ := γ
  obtain ⟨δ0, δ1, δ2, δ3⟩ := δ
  simp [Xg, theta1, theta2, lmulB, mulB, eps1, eps2, xB, dX, dE1, dE2, parB, c0, c1,
    c2, c12, der, evenPart, oddPart, sbr, smul_eq_C_mul] at t1 t2 t3 t4 t5 t6
  have hJ' := hJ
  have hH' := hH
  generalize (C (2⁻¹ : ℂ) : ℂ[X]) = H at *
  have s1 : ∀ x : ℂ[X], H * x + H * x = x := by
    intro x
    linear_combination x * hH'
  have s2 : ∀ x : ℂ[X], -(H * x) + -(H * x) = -x := by
    intro x
    linear_combination (-x) * hH'
  have s3 : ∀ x : ℂ[X], H * (-x - x) = -x := by
    intro x
    linear_combination (-x) * hH'
  have s5 : ∀ x : ℂ[X], H * (x + x) = x := by
    intro x
    linear_combination x * hH'
  have hc : ∀ x y : ℂ[X], 2 * x = 2 * y → x = y := by
    intro x y h
    linear_combination H * h - (x - y) * hH'
  simp only [neg_neg, sub_neg_eq_add, s1, s2, s3] at t1 t2 t3 t4 t5 t6
  obtain ⟨t11, t12, t13, t14⟩ := t1
  obtain ⟨t21, t22, t23, t24⟩ := t2
  obtain ⟨t31, t32, t33, t34⟩ := t3
  obtain ⟨t41, t42, t43, t44⟩ := t4
  obtain ⟨t51, t52, t53, t54⟩ := t5
  obtain ⟨t61, t62, t63, t64⟩ := t6
  have hu0 : u0 = -k1 := by linear_combination t11
  have hv0 : v0 = -k2 := by linear_combination t41
  subst hu0 hv0
  simp only [derivative_neg] at t14 t32 t44 t53
  have hk3 : k3 = 0 := by
    have h := hc k3 0 (by linear_combination (t42 - t51) - (t13 - t31))
    exact h
  have hu1 : u1 = H * derivative k0 := by
    apply hc
    linear_combination t12 - t21 - (derivative k0) * hH'
  have hv2 : v2 = H * derivative k0 := by
    apply hc
    linear_combination t43 - t61 - (derivative k0) * hH'
  have hv1 : v1 = -u2 := by linear_combination t42 - t51 - hk3
  have hu3 : u3 = -derivative k2 := by
    apply hc
    linear_combination t14 + t23 - t32
  have hv3 : v3 = derivative k1 := by
    apply hc
    linear_combination t44 + t53 - t62
  subst hk3 hu1 hv2 hv1 hu3 hv3
  clear t11 t12 t13 t14 t21 t22 t23 t24 t31 t32 t33 t34 t41 t42 t43 t44 t51 t52 t53 t54 t61 t62
    t63 t64 s1 s2 s3 s5 hc
  refine ⟨(k0, k1 + C Complex.I * k2),
    (C Complex.I * k2 - k1, H * derivative k0 + C Complex.I * u2), ?_⟩
  have hH2 : (C (1 / 2 : ℂ) : ℂ[X]) = H := by
    have e : (2 : ℂ[X]) * C (1 / 2) = 1 := by
      rw [← map_ofNat (C : ℂ →+* ℂ[X]) 2, ← C_mul]
      norm_num
    linear_combination H * e - (C (1 / 2 : ℂ) : ℂ[X]) * hH'
  rw [Xop]
  apply Xg_congr
  · simp only [cX, hH2]
    generalize (C Complex.I : ℂ[X]) = J at *
    grind
  · simp only [d1, hH2, derivative_add, derivative_sub, derivative_C_mul]
    generalize (C Complex.I : ℂ[X]) = J at *
    generalize derivative k0 = dk0 at *
    generalize derivative k1 = dk1 at *
    generalize derivative k2 = dk2 at *
    grind
  · simp only [d2, hH2, derivative_add, derivative_sub, derivative_C_mul]
    generalize (C Complex.I : ℂ[X]) = J at *
    generalize derivative k0 = dk0 at *
    generalize derivative k1 = dk1 at *
    generalize derivative k2 = dk2 at *
    grind

theorem Xop_add (a b p q : A) : Xop (a + p) (b + q) = Xop a b + Xop p q := by
  obtain ⟨a0, a1⟩ := a
  obtain ⟨b0, b1⟩ := b
  obtain ⟨p0, p1⟩ := p
  obtain ⟨q0, q1⟩ := q
  apply LinearMap.ext
  rintro ⟨f0, f1, f2, f3⟩
  simp [Xop, Xg, cX, d1, d2, lmulB, mulB, dX, dE1, dE2, c0, c1, c2, c12, der]
  generalize (C (2⁻¹ : ℂ) : ℂ[X]) = H at *
  generalize (C Complex.I : ℂ[X]) = J at *
  grind

theorem Xop_smul (z : ℂ) (a b : A) : Xop (z • a) (z • b) = z • Xop a b := by
  obtain ⟨a0, a1⟩ := a
  obtain ⟨b0, b1⟩ := b
  apply LinearMap.ext
  rintro ⟨f0, f1, f2, f3⟩
  simp [Xop, Xg, cX, d1, d2, lmulB, mulB, dX, dE1, dE2, c0, c1, c2, c12, der, smul_eq_C_mul]
  generalize (C (2⁻¹ : ℂ) : ℂ[X]) = H at *
  generalize (C Complex.I : ℂ[X]) = J at *
  generalize (C z : ℂ[X]) = Z at *
  grind

def phi : (A →ₗ[ℂ] A) →ₗ[ℂ] (B →ₗ[ℂ] B) where
  toFun D := Xop (D xA) (D eA)
  map_add' D E := by
    simp only [LinearMap.add_apply]
    exact Xop_add _ _ _ _
  map_smul' z D := by
    simp only [LinearMap.smul_apply, RingHom.id_apply]
    exact Xop_smul _ _ _

theorem evA (w : A) : (1 / 2 : ℂ) • (w + parA w) = (w.1, 0) := by
  obtain ⟨w0, w1⟩ := w
  ext <;> simp [parA]
  ring

theorem odA (w : A) : (1 / 2 : ℂ) • (w - parA w) = (0, w.2) := by
  obtain ⟨w0, w1⟩ := w
  ext <;> simp [parA]
  ring

theorem par_Xop (a b : A) : evenPart parB (Xop a b) = Xop (a.1, 0) (0, b.2) := by
  obtain ⟨a0, a1⟩ := a
  obtain ⟨b0, b1⟩ := b
  apply LinearMap.ext
  rintro ⟨f0, f1, f2, f3⟩
  have h1 := hJ
  have h2 := hH
  simp [Xop, Xg, cX, d1, d2, lmulB, mulB, dX, dE1, dE2, parB, c0, c1,
    c2, c12, der, evenPart, smul_eq_C_mul]
  generalize (C (2⁻¹ : ℂ) : ℂ[X]) = H at *
  generalize (C Complex.I : ℂ[X]) = J at *
  grind

theorem phi_even (D : A →ₗ[ℂ] A) : phi (evenPart parA D) = evenPart parB (phi D) := by
  have px : parA xA = xA := by simp [parA, xA]
  have p1 : parA eA = -eA := by simp [parA, eA]
  show Xop (evenPart parA D xA) (evenPart parA D eA) = evenPart parB (Xop (D xA) (D eA))
  rw [par_Xop, ← evA, ← odA]
  simp [evenPart, px, p1, sub_eq_add_neg]

theorem brA (a b p q : A) : sbr parA (DA a b) (DA p q) =
    DA (sbr parA (DA a b) (DA p q) xA) (sbr parA (DA a b) (DA p q) eA) := by
  obtain ⟨a0, a1⟩ := a
  obtain ⟨b0, b1⟩ := b
  obtain ⟨p0, p1⟩ := p
  obtain ⟨q0, q1⟩ := q
  apply LinearMap.ext
  rintro ⟨f0, f1⟩
  have h2 := hH
  simp [DA, lmulA, mulA, dXA, dEA, parA, der, evenPart, oddPart, sbr, xA, eA, smul_eq_C_mul]
  generalize (C (2⁻¹ : ℂ) : ℂ[X]) = H at *
  grind

set_option maxHeartbeats 4000000 in
theorem brB (a b p q : A) :
    Xop (sbr parA (DA a b) (DA p q) xA) (sbr parA (DA a b) (DA p q) eA) =
      sbr parB (Xop a b) (Xop p q) := by
  obtain ⟨a0, a1⟩ := a
  obtain ⟨b0, b1⟩ := b
  obtain ⟨p0, p1⟩ := p
  obtain ⟨q0, q1⟩ := q
  apply LinearMap.ext
  rintro ⟨f0, f1, f2, f3⟩
  have h1 := hJ
  have h2 := hH
  simp [Xop, Xg, cX, d1, d2, lmulB, mulB, dX, dE1, dE2, parB, c0, c1,
    c2, c12, evenPart, oddPart, sbr, smul_eq_C_mul, DA, lmulA, mulA, dXA, dEA, parA, der, xA, eA]
  generalize (C (2⁻¹ : ℂ) : ℂ[X]) = H at *
  generalize (C Complex.I : ℂ[X]) = J at *
  grind

end
end OMA.P_mo_295934

theorem OMA.solution : type_of% @OMA.S_mo_295934.main := by
  refine ⟨OMA.P_mo_295934.phi, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro D _
    exact OMA.P_mo_295934.Xop_mem _ _
  · intro D hD E hE h
    obtain ⟨h1, h2⟩ := OMA.P_mo_295934.Xop_inj _ _ _ _ h
    rw [OMA.P_mo_295934.classA D hD, OMA.P_mo_295934.classA E hE, h1, h2]
  · intro Y hY
    obtain ⟨c, u, v, rfl⟩ : ∃ c u v, Y = OMA.P_mo_295934.Xg c u v :=
      ⟨_, _, _, OMA.P_mo_295934.classB Y hY.1⟩
    obtain ⟨a, b, hab⟩ := OMA.P_mo_295934.solveB _ _ _ hY
    refine ⟨OMA.P_mo_295934.DA a b, OMA.P_mo_295934.sderDA a b, ?_⟩
    show OMA.P_mo_295934.Xop _ _ = _
    rw [OMA.P_mo_295934.DA_x, OMA.P_mo_295934.DA_e, ← hab]
  · intro D _
    exact OMA.P_mo_295934.phi_even D
  · intro D hD E hE
    obtain ⟨a, b, rfl⟩ : ∃ a b, D = OMA.P_mo_295934.DA a b :=
      ⟨_, _, OMA.P_mo_295934.classA D hD⟩
    obtain ⟨p, q, rfl⟩ : ∃ p q, E = OMA.P_mo_295934.DA p q :=
      ⟨_, _, OMA.P_mo_295934.classA E hE⟩
    refine ⟨?_, ?_⟩
    · rw [OMA.P_mo_295934.brA]
      exact OMA.P_mo_295934.sderDA _ _
    · show OMA.P_mo_295934.Xop _ _ = OMA.S_mo_295934.sbr _ (OMA.P_mo_295934.Xop _ _)
        (OMA.P_mo_295934.Xop _ _)
      rw [OMA.P_mo_295934.DA_x, OMA.P_mo_295934.DA_e, OMA.P_mo_295934.DA_x,
        OMA.P_mo_295934.DA_e]
      exact OMA.P_mo_295934.brB _ _ _ _
