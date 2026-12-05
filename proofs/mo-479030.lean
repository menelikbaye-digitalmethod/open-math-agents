import OMAStatements.S_mo_479030

namespace OMA.P_mo_479030

open OMA.S_mo_479030

/-! The ring and algebra structures carried by a torsor and by an object of `BG`
(the statement file makes them available locally with `letI`). -/

instance instRingA {G : Type} [Group G] {R : Type} [CommRing R] (T : GTorsor G R) :
    CommRing T.A := T.ring

instance instAlgA {G : Type} [Group G] {R : Type} [CommRing R] (T : GTorsor G R) :
    Algebra R T.A := T.alg

instance instRingR {k : Type} [Field k] {G : Type} [Group G] (X : Obj k G) :
    CommRing X.R := X.ring

instance instAlgR {k : Type} [Field k] {G : Type} [Group G] (X : Obj k G) :
    Algebra k X.R := X.alg

end OMA.P_mo_479030

section ProofMo479030

open OMA.S_mo_479030

private abbrev G2 : Type := Multiplicative (ZMod 2)

private def s2 : G2 := Multiplicative.ofAdd 1

private lemma G2_cases (g : G2) : g = 1 ∨ g = s2 := by
  revert g; decide

private lemma s2_mul : s2 * s2 = 1 := by decide

private lemma s2_ne : s2 ≠ 1 := by decide

private lemma hom_ext {k : Type} [Field k] {G : Type} [Group G] {X Y : Obj k G} {f g : Hom X Y}
    (h1 : f.base = g.base) (h2 : ∀ a, f.tot a = g.tot a) : f = g := by
  rcases f with ⟨b, t, _, _⟩
  rcases g with ⟨b', t', _, _⟩
  obtain rfl : b = b' := h1
  obtain rfl : t = t' := RingHom.ext h2
  rfl

variable {R : Type} [CommRing R]

private def sg (T : GTorsor G2 R) : T.A ≃ₐ[R] T.A := T.act s2

private lemma sg_sg (T : GTorsor G2 R) (x : T.A) : sg T (sg T x) = x := by
  unfold sg
  rw [← AlgEquiv.mul_apply, ← map_mul, s2_mul, map_one, AlgEquiv.one_apply]

private lemma act_sg (T : GTorsor G2 R) (g : G2) (x : T.A) :
    T.act g (sg T x) = sg T (T.act g x) := by
  unfold sg
  rw [← AlgEquiv.mul_apply, ← map_mul, mul_comm, map_mul, AlgEquiv.mul_apply]

private lemma act_one_apply (T : GTorsor G2 R) (x : T.A) : T.act 1 x = x := by
  rw [map_one, AlgEquiv.one_apply]

private lemma act_mul_apply (T : GTorsor G2 R) (g h : G2) (x : T.A) :
    T.act (g * h) x = T.act g (T.act h x) := by
  rw [map_mul, AlgEquiv.mul_apply]

variable [Algebra ℚ R]

private noncomputable def am (T : GTorsor G2 R) (q : ℚ) : T.A :=
  algebraMap R T.A (algebraMap ℚ R q)

private lemma act_am (T : GTorsor G2 R) (g : G2) (q : ℚ) : T.act g (am T q) = am T q :=
  (T.act g).commutes _

private lemma sg_am (T : GTorsor G2 R) (q : ℚ) : sg T (am T q) = am T q :=
  (T.act s2).commutes _

private lemma am_add (T : GTorsor G2 R) (a b : ℚ) : am T (a + b) = am T a + am T b := by
  simp [am]

private lemma am_mul (T : GTorsor G2 R) (a b : ℚ) : am T (a * b) = am T a * am T b := by
  simp [am]

/-- The twisted multiplication `x ⋆ y = x y + c (x - σ x) (y - σ y)`. -/
private noncomputable def tm (c : ℚ) (T : GTorsor G2 R) (x y : T.A) : T.A :=
  x * y + am T c * ((x - sg T x) * (y - sg T y))

section TmLemmas
variable (c : ℚ) (T : GTorsor G2 R)

private lemma tm_comm (x y : T.A) : tm c T x y = tm c T y x := by
  unfold tm; ring

private lemma tm_assoc (x y z : T.A) : tm c T (tm c T x y) z = tm c T x (tm c T y z) := by
  simp only [tm, map_add, map_mul, map_sub, sg_sg, sg_am]; ring

private lemma tm_ldist (x y z : T.A) : tm c T x (y + z) = tm c T x y + tm c T x z := by
  simp only [tm, map_add]; ring

private lemma tm_rdist (x y z : T.A) : tm c T (x + y) z = tm c T x z + tm c T y z := by
  simp only [tm, map_add]; ring

private lemma tm_zero_left (x : T.A) : tm c T 0 x = 0 := by simp [tm]

private lemma tm_zero_right (x : T.A) : tm c T x 0 = 0 := by simp [tm]

private lemma tm_one_left (x : T.A) : tm c T 1 x = x := by simp [tm]

private lemma tm_one_right (x : T.A) : tm c T x 1 = x := by simp [tm]

private lemma tm_expand (x y : T.A) : tm c T x y = (1 + am T c) * (x * y)
    - am T c * (x * sg T y) - am T c * sg T (x * sg T y) + am T c * sg T (x * y) := by
  simp only [tm, map_mul, sg_sg]; ring

private lemma tm_am_left (q : ℚ) (x y : T.A) : tm c T (am T q * x) y = am T q * tm c T x y := by
  simp only [tm, map_mul, sg_am]; ring

private lemma tm_am_one (q : ℚ) : tm c T (am T q) 1 = am T q := by
  simp [tm, sg_am]

end TmLemmas

/-- The underlying type of the twisted torsor. -/
private def TwA (_c : ℚ) (T : GTorsor G2 R) : Type := T.A

private noncomputable instance twRing (c : ℚ) (T : GTorsor G2 R) : CommRing (TwA c T) :=
  { (inferInstance : AddCommGroupWithOne T.A) with
    mul := tm c T
    left_distrib := tm_ldist c T
    right_distrib := tm_rdist c T
    zero_mul := tm_zero_left c T
    mul_zero := tm_zero_right c T
    mul_assoc := tm_assoc c T
    one_mul := tm_one_left c T
    mul_one := tm_one_right c T
    mul_comm := tm_comm c T }

private noncomputable def twAlgMap (c : ℚ) (T : GTorsor G2 R) : R →+* TwA c T where
  toFun r := (algebraMap R T.A r : T.A)
  map_one' := map_one (algebraMap R T.A)
  map_mul' r s := by
    show algebraMap R T.A (r * s) = tm c T (algebraMap R T.A r) (algebraMap R T.A s)
    simp [tm]
  map_zero' := map_zero (algebraMap R T.A)
  map_add' := map_add (algebraMap R T.A)

private noncomputable instance twAlg (c : ℚ) (T : GTorsor G2 R) : Algebra R (TwA c T) :=
  (twAlgMap c T).toAlgebra

private lemma act_tm (c : ℚ) (T : GTorsor G2 R) (g : G2) (x y : T.A) :
    T.act g (tm c T x y) = tm c T (T.act g x) (T.act g y) := by
  simp only [tm, map_add, map_mul, map_sub, act_sg, act_am]

private noncomputable def twAct (c : ℚ) (T : GTorsor G2 R) (g : G2) : TwA c T ≃ₐ[R] TwA c T where
  toFun x := (T.act g x : T.A)
  invFun x := ((T.act g).symm x : T.A)
  left_inv x := (T.act g).symm_apply_apply x
  right_inv x := (T.act g).apply_symm_apply x
  map_mul' := act_tm c T g
  map_add' x y := map_add (T.act g) x y
  commutes' r := (T.act g).commutes r

private noncomputable def twActHom (c : ℚ) (T : GTorsor G2 R) : G2 →* (TwA c T ≃ₐ[R] TwA c T) where
  toFun := twAct c T
  map_one' := AlgEquiv.ext (act_one_apply T)
  map_mul' g h := AlgEquiv.ext (act_mul_apply T g h)

private lemma sum_tm (c : ℚ) (T : GTorsor G2 R) {n : ℕ} (x y : Fin n → T.A) :
    ∑ i, tm c T (x i) (y i) = (1 + am T c) * ∑ i, x i * y i
      - am T c * ∑ i, x i * sg T (y i) - am T c * sg T (∑ i, x i * sg T (y i))
      + am T c * sg T (∑ i, x i * y i) := by
  simp only [tm_expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    map_sum]

private lemma am_lin (T : GTorsor G2 R) (a b c : ℚ) (u v w z : T.A) (hu : u = 1) (hv : v = 0)
    (hw : w = 1) (hz : z = 0) :
    am T a + am T b * ((1 + am T c) * u - am T c * v - am T c * z + am T c * w)
      = am T (a + b * (1 + 2 * c)) := by
  subst hu hv hw hz
  simp only [am, map_add, map_mul, map_one, map_ofNat]
  ring

private lemma am_lin' (T : GTorsor G2 R) (a b c : ℚ) (u v w z : T.A) (hu : u = 0) (hv : v = 1)
    (hw : w = 0) (hz : z = 1) :
    am T a + am T b * ((1 + am T c) * u - am T c * v - am T c * z + am T c * w)
      = am T (a + b * (- 2 * c)) := by
  subst hu hv hw hz
  simp only [am, map_add, map_mul, map_neg, map_ofNat]
  ring

private noncomputable def twT (c : ℚ) (hc : 1 + 4 * c ≠ 0) (T : GTorsor G2 R) : GTorsor G2 R where
  A := TwA c T
  act := twActHom c T
  inj := T.inj
  fixed a ha := T.fixed a ha
  galois := by
    obtain ⟨n, x, y, h1, h2⟩ := T.galois
    have h2' : ∑ i, x i * sg T (y i) = 0 := h2 s2 s2_ne
    have h2'' : ∑ i, x i * sg T (sg T (y i)) = 1 := by simpa only [sg_sg] using h1
    have hs1 : (1 + 4 * c) * (1 / (1 + 4 * c)) = 1 := mul_one_div_cancel hc
    have key1 : 2 * c * (1 / (1 + 4 * c)) + 1 / (1 + 4 * c) * (1 + 2 * c) = 1 := by
      linear_combination hs1
    have key2 : 2 * c * (1 / (1 + 4 * c)) + 1 / (1 + 4 * c) * (- 2 * c) = 0 := by ring
    refine ⟨n + 1, Fin.cons (am T (2 * c * (1 / (1 + 4 * c))))
      (fun i => am T (1 / (1 + 4 * c)) * x i), Fin.cons 1 y, ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      show tm c T (am T (2 * c * (1 / (1 + 4 * c)))) 1
        + ∑ i, tm c T (am T (1 / (1 + 4 * c)) * x i) (y i) = 1
      rw [tm_am_one]
      simp only [tm_am_left, ← Finset.mul_sum, sum_tm]
      rw [am_lin T _ _ c _ _ _ _ h1 h2' (by rw [h1, map_one]) (by rw [h2', map_zero]), key1]
      simp only [am, map_one]
    · intro g hg
      rcases G2_cases g with rfl | rfl
      · exact absurd rfl hg
      rw [Fin.sum_univ_succ]
      show tm c T (am T (2 * c * (1 / (1 + 4 * c)))) (sg T 1)
        + ∑ i, tm c T (am T (1 / (1 + 4 * c)) * x i) (sg T (y i)) = 0
      rw [map_one, tm_am_one]
      simp only [tm_am_left, ← Finset.mul_sum, sum_tm]
      rw [am_lin' T _ _ c _ _ _ _ h2' h2'' (by rw [h2', map_zero]) (by rw [h2'', map_one]), key2]
      simp only [am, map_zero]

/-! ## The twisting automorphism of `BG` -/

private lemma tot_am {X Y : Obj ℚ G2} (f : Hom X Y) (q : ℚ) : f.tot (am Y.T q) = am X.T q := by
  unfold am; rw [f.comm, f.base.commutes]

private lemma tot_sg {X Y : Obj ℚ G2} (f : Hom X Y) (x : Y.T.A) :
    f.tot (sg Y.T x) = sg X.T (f.tot x) := f.equivariant s2 x

private lemma tot_tm (c : ℚ) {X Y : Obj ℚ G2} (f : Hom X Y) (x y : Y.T.A) :
    f.tot (tm c Y.T x y) = tm c X.T (f.tot x) (f.tot y) := by
  simp only [tm, map_add, map_mul, map_sub, tot_am, tot_sg]

private noncomputable def twHom (c : ℚ) {X Y : Obj ℚ G2} (f : Hom X Y) :
    TwA c Y.T →+* TwA c X.T where
  toFun a := (f.tot a : X.T.A)
  map_one' := f.tot.map_one
  map_mul' := tot_tm c f
  map_zero' := f.tot.map_zero
  map_add' := f.tot.map_add

private noncomputable def twMor (c : ℚ) (hc : 1 + 4 * c ≠ 0) : Mor ℚ G2 where
  obj X := twT c hc X.T
  map f := ⟨f.base, twHom c f, f.comm, f.equivariant⟩
  map_base _ := rfl
  map_id _ := hom_ext rfl (fun _ => rfl)
  map_comp _ _ := hom_ext rfl (fun _ => rfl)

private lemma tm_tw (c c' : ℚ) (hc : 1 + 4 * c ≠ 0) (T : GTorsor G2 R) (x y : T.A) :
    tm c' (twT c hc T) x y
      = tm c T x y + tm c T (am T c') (tm c T (x - sg T x) (y - sg T y)) := rfl

private lemma tw_tw_mul (c c' : ℚ) (hc : 1 + 4 * c ≠ 0) (hcc : c + c' + 4 * c * c' = 0)
    (T : GTorsor G2 R) (x y : T.A) : x * y = tm c' (twT c hc T) x y := by
  rw [tm_tw]
  have h : am T c + am T c' + 4 * am T c * am T c' = 0 := by
    have := congrArg (am T) hcc
    simpa only [am, map_add, map_mul, map_ofNat, map_zero] using this
  simp only [tm, map_sub, sg_sg, sg_am]
  linear_combination (-((x - sg T x) * (y - sg T y))) * h

private noncomputable def idTw (c c' : ℚ) (hc : 1 + 4 * c ≠ 0) (hcc : c + c' + 4 * c * c' = 0)
    (T : GTorsor G2 R) : T.A →+* TwA c' (twT c hc T) where
  toFun a := a
  map_one' := rfl
  map_mul' := tw_tw_mul c c' hc hcc T
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable def idTw' (c c' : ℚ) (hc : 1 + 4 * c ≠ 0) (hcc : c + c' + 4 * c * c' = 0)
    (T : GTorsor G2 R) : TwA c' (twT c hc T) →+* T.A where
  toFun a := (a : T.A)
  map_one' := rfl
  map_mul' x y := (tw_tw_mul c c' hc hcc T x y).symm
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable def iso2 (c c' : ℚ) (hc : 1 + 4 * c ≠ 0) (hc' : 1 + 4 * c' ≠ 0)
    (hcc : c + c' + 4 * c * c' = 0) :
    Iso2 ((twMor c hc).comp (twMor c' hc')) (Mor.id ℚ G2) where
  hom X := ⟨AlgHom.id ℚ X.R, idTw c c' hc hcc X.T, fun _ => rfl, fun _ _ => rfl⟩
  inv X := ⟨AlgHom.id ℚ X.R, idTw' c c' hc hcc X.T, fun _ => rfl, fun _ _ => rfl⟩
  hom_base _ := rfl
  inv_base _ := rfl
  hom_inv _ := hom_ext (AlgHom.ext fun _ => rfl) (fun _ => rfl)
  inv_hom _ := hom_ext (AlgHom.ext fun _ => rfl) (fun _ => rfl)
  naturality _ := hom_ext (AlgHom.ext fun _ => rfl) (fun _ => rfl)

/-! ## The trivial torsor over `ℚ` -/

private def trivAct : G2 →* ((G2 → ℚ) ≃ₐ[ℚ] (G2 → ℚ)) where
  toFun g :=
    { toFun := fun f h => f (h * g)
      invFun := fun f h => f (h * g⁻¹)
      left_inv := fun f => funext fun h => by simp
      right_inv := fun f => funext fun h => by simp
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => funext fun _ => rfl }
  map_one' := AlgEquiv.ext fun f => funext fun h => by
    show f (h * 1) = f h
    rw [mul_one]
  map_mul' g g' := AlgEquiv.ext fun f => funext fun h => by
    show f (h * (g * g')) = f (h * g * g')
    rw [mul_assoc]

private lemma trivAct_apply (g : G2) (f : G2 → ℚ) (h : G2) : trivAct g f h = f (h * g) := rfl

private def d1 : G2 → ℚ := fun h => if h = 1 then 1 else 0

private def ds : G2 → ℚ := fun h => if h = s2 then 1 else 0

private abbrev triv : GTorsor G2 ℚ where
  A := G2 → ℚ
  act := trivAct
  inj a b h := by simpa using congrFun h 1
  fixed a ha := ⟨a 1, funext fun h => by
    rcases G2_cases h with rfl | rfl
    · rfl
    · have h' : a (1 * s2) = a 1 := congrFun (ha s2) 1
      rw [one_mul] at h'
      exact h'.symm⟩
  galois := ⟨2, ![d1, ds], ![d1, ds], funext fun h => by
      rcases G2_cases h with rfl | rfl <;> simp [Fin.sum_univ_two, d1, ds, s2_ne, s2_ne.symm],
    fun g hg => by
      rcases G2_cases g with rfl | rfl
      · exact absurd rfl hg
      funext h
      rcases G2_cases h with rfl | rfl <;>
        simp [Fin.sum_univ_two, d1, ds, s2_ne, s2_ne.symm, trivAct_apply, s2_mul]⟩

private abbrev X0 : Obj ℚ G2 := { R := ℚ, T := triv }

private def tt : G2 → ℚ := fun h => if h = 1 then 1 else -1

private def ttw : TwA (-1) triv := tt

private lemma tt_sq : ttw * ttw = -(1 + 1 + 1) := by
  refine funext fun h => ?_
  show tt h * tt h + (-1) * ((tt h - tt (h * s2)) * (tt h - tt (h * s2))) = -(1 + 1 + 1)
  rcases G2_cases h with rfl | rfl <;> simp [tt, s2_ne, s2_mul] <;> norm_num

theorem OMA.solution : type_of% @OMA.S_mo_479030.main := by
  intro H
  have hc : (1 : ℚ) + 4 * (-1) ≠ 0 := by norm_num
  have hc' : (1 : ℚ) + 4 * (-1 / 3) ≠ 0 := by norm_num
  have hF : (twMor (-1) hc).IsEquiv :=
    ⟨twMor (-1 / 3) hc', ⟨iso2 _ _ hc hc' (by norm_num)⟩, ⟨iso2 _ _ hc' hc (by norm_num)⟩⟩
  obtain ⟨φ, ⟨I⟩⟩ := H ℚ G2 (twMor (-1) hc) hF
  let ψ : TwA (-1) triv →+* (G2 → ℚ) := (I.inv X0).tot
  let e : TwA (-1) triv →+* ℚ := (Pi.evalRingHom (fun _ : G2 => ℚ) 1).comp ψ
  have h1 := congrArg e tt_sq
  rw [map_mul, map_neg, map_add, map_add, map_one] at h1
  nlinarith [mul_self_nonneg (e ttw)]

end ProofMo479030
