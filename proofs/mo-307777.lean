import OMAStatements.S_mo_307777
import Mathlib

open TensorProduct

namespace P_mo_307777

abbrev F := ZMod 2
abbrev V := ZMod 2 × ZMod 2

noncomputable def Lam : SymmetricPower F (Fin 2) F →+ F :=
  AddCon.lift _ (PiTensorProduct.constantBaseRingEquiv (Fin 2) F).toLinearMap.toAddMonoidHom
    (by
      refine AddCon.addConGen_le.mpr ?_
      intro x y h
      cases h with
      | perm e f =>
        show (PiTensorProduct.constantBaseRingEquiv (Fin 2) F) _ =
          (PiTensorProduct.constantBaseRingEquiv (Fin 2) F) _
        rw [PiTensorProduct.constantBaseRingEquiv_tprod,
          PiTensorProduct.constantBaseRingEquiv_tprod]
        exact (Equiv.prod_comp e f).symm)

lemma Lam_tprod (x : Fin 2 → F) : Lam (SymmetricPower.tprod F x) = ∏ i, x i := by
  show (PiTensorProduct.constantBaseRingEquiv (Fin 2) F) (PiTensorProduct.tprod F x) = _
  exact PiTensorProduct.constantBaseRingEquiv_tprod x

lemma two_add {M N : Type} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    (m : MultilinearMap F (fun _ : Fin 2 => M) N) (x x' y y' : M) :
    m ![x + x', y + y'] = m ![x, y] + m ![x, y'] + m ![x', y] + m ![x', y'] := by
  have h1 := m.map_update_add ![x, y + y'] 0 x x'
  have h2 := m.map_update_add ![x, y] 1 y y'
  have h3 := m.map_update_add ![x', y] 1 y y'
  have e1 : Function.update ![x, y + y'] 0 (x + x') = ![x + x', y + y'] := by
    funext i; fin_cases i <;> rfl
  have e2 : Function.update ![x, y + y'] 0 x = ![x, y + y'] := by
    funext i; fin_cases i <;> rfl
  have e3 : Function.update ![x, y + y'] 0 x' = ![x', y + y'] := by
    funext i; fin_cases i <;> rfl
  have e4 : Function.update ![x, y] 1 (y + y') = ![x, y + y'] := by
    funext i; fin_cases i <;> rfl
  have e5 : Function.update ![x, y] 1 y = ![x, y] := by
    funext i; fin_cases i <;> rfl
  have e6 : Function.update ![x, y] 1 y' = ![x, y'] := by
    funext i; fin_cases i <;> rfl
  have e7 : Function.update ![x', y] 1 (y + y') = ![x', y + y'] := by
    funext i; fin_cases i <;> rfl
  have e8 : Function.update ![x', y] 1 y = ![x', y] := by
    funext i; fin_cases i <;> rfl
  have e9 : Function.update ![x', y] 1 y' = ![x', y'] := by
    funext i; fin_cases i <;> rfl
  rw [e1, e2, e3] at h1
  rw [e4, e5, e6] at h2
  rw [e7, e8, e9] at h3
  rw [h1, h2, h3]
  abel

lemma hsum_aux : SymmetricPower.tprod F (fun _ : Fin 2 => ((1, 1) : V)) =
      SymmetricPower.tprod F (fun _ : Fin 2 => ((1, 0) : V)) +
      SymmetricPower.tprod F (fun _ : Fin 2 => ((0, 1) : V)) := by
  set a : V := (1, 0)
  set b : V := (0, 1)
  have hab : ((1, 1) : V) = a + b := by simp [a, b]
  have c1 : (fun _ : Fin 2 => a + b) = ![a + b, a + b] := by funext i; fin_cases i <;> rfl
  have c2 : (fun _ : Fin 2 => a) = ![a, a] := by funext i; fin_cases i <;> rfl
  have c3 : (fun _ : Fin 2 => b) = ![b, b] := by funext i; fin_cases i <;> rfl
  have sw : SymmetricPower.tprod F ![b, a] = SymmetricPower.tprod F ![a, b] := by
    have := SymmetricPower.tprod_equiv (R := F) (Equiv.swap (0 : Fin 2) 1) ![a, b]
    rw [← this]
    congr 1
    funext i; fin_cases i <;> rfl
  have two : ∀ z : SymmetricPower F (Fin 2) V, z + z = 0 := by
    intro z
    rw [← two_smul F z]
    have : (2 : F) = 0 := by decide
    rw [this, zero_smul]
  rw [hab, c1, c2, c3, two_add, sw, add_assoc (SymmetricPower.tprod F ![a, a]), two]
  simp





/-- Evaluation of the tensor algebra of the line at an element `u`. -/
noncomputable def ev {A : Type} [Ring A] [Algebra F A] (u : A) : TensorAlgebra F F →ₐ[F] A :=
  TensorAlgebra.lift F (LinearMap.toSpanSingleton F A u)

lemma ev_nat {A B : Type} [Ring A] [Algebra F A] [Ring B] [Algebra F B] (θ : A →ₐ[F] B) (u : A)
    (z : TensorAlgebra F F) : θ (ev u z) = ev (θ u) z := by
  have : θ.comp (ev u) = ev (θ u) := by
    apply TensorAlgebra.hom_ext
    apply LinearMap.ext_ring
    simp [ev]
  rw [← this]
  rfl

/-- The algebra map from the tensor algebra of the plane sending the basis to `p` and `q`. -/
noncomputable def Ψ {A : Type} [Ring A] [Algebra F A] (p q : A) : TensorAlgebra F V →ₐ[F] A :=
  TensorAlgebra.lift F (LinearMap.coprod (LinearMap.toSpanSingleton F A p)
    (LinearMap.toSpanSingleton F A q))

lemma Ψ_ι {A : Type} [Ring A] [Algebra F A] (p q : A) (y : V) :
    Ψ p q (TensorAlgebra.ι F y) = y.1 • p + y.2 • q := by
  simp [Ψ]

lemma Ψ_span {A : Type} [Ring A] [Algebra F A] (p q : A) (v : V) (z : TensorAlgebra F F) :
    Ψ p q (TensorAlgebra.lift F (TensorAlgebra.ι F ∘ₗ LinearMap.toSpanSingleton F V v) z) = ev (v.1 • p + v.2 • q) z := by
  have : (Ψ p q).comp (TensorAlgebra.lift F (TensorAlgebra.ι F ∘ₗ LinearMap.toSpanSingleton F V v)) =
      ev (v.1 • p + v.2 • q) := by
    apply TensorAlgebra.hom_ext
    apply LinearMap.ext_ring
    simp [ev, Ψ]
  rw [← this]
  rfl

lemma Ψ_map {A : Type} [Ring A] [Algebra F A] (p q : A) (g : V →ₗ[F] V) (z : TensorAlgebra F V) :
    Ψ p q (TensorAlgebra.lift F (TensorAlgebra.ι F ∘ₗ g) z) =
      Ψ ((g (1, 0)).1 • p + (g (1, 0)).2 • q) ((g (0, 1)).1 • p + (g (0, 1)).2 • q) z := by
  have : (Ψ p q).comp (TensorAlgebra.lift F (TensorAlgebra.ι F ∘ₗ g)) =
      Ψ ((g (1, 0)).1 • p + (g (1, 0)).2 • q) ((g (0, 1)).1 • p + (g (0, 1)).2 • q) := by
    apply TensorAlgebra.hom_ext
    apply LinearMap.prod_ext
    · apply LinearMap.ext_ring
      simp [Ψ]
    · apply LinearMap.ext_ring
      simp [Ψ]
  rw [← this]
  rfl

abbrev D := DualNumber F

lemma affine (z : TensorAlgebra F V) :
    (Ψ (DualNumber.eps : D) DualNumber.eps z).fst = (Ψ (DualNumber.eps : D) 0 z).fst ∧
    (Ψ (DualNumber.eps : D) 0 z).fst = (Ψ (0 : D) DualNumber.eps z).fst ∧
    (Ψ (DualNumber.eps : D) DualNumber.eps z).snd =
      (Ψ (DualNumber.eps : D) 0 z).snd + (Ψ (0 : D) DualNumber.eps z).snd := by
  induction z using TensorAlgebra.induction with
  | algebraMap r => simp [TrivSqZeroExt.algebraMap_eq_inl]
  | ι y => simp [Ψ_ι]
  | mul x y hx hy =>
    obtain ⟨h1, h2, h3⟩ := hx
    obtain ⟨k1, k2, k3⟩ := hy
    simp only [map_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    refine ⟨by rw [h1, k1], by rw [h2, k2], ?_⟩
    rw [h3, k3, h1, k1, ← h2, ← k2]
    ring
  | add x y hx hy =>
    obtain ⟨h1, h2, h3⟩ := hx
    obtain ⟨k1, k2, k3⟩ := hy
    simp only [map_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]
    refine ⟨by rw [h1, k1], by rw [h2, k2], ?_⟩
    rw [h3, k3]
    ring

lemma add_right {M N : Type} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    (m : MultilinearMap F (fun _ : Fin 2 => M) N) (x y y' : M) :
    m ![x, y + y'] = m ![x, y] + m ![x, y'] := by
  have h2 := m.map_update_add ![x, y] 1 y y'
  have e4 : Function.update ![x, y] 1 (y + y') = ![x, y + y'] := by
    funext i; fin_cases i <;> rfl
  have e5 : Function.update ![x, y] 1 y = ![x, y] := by
    funext i; fin_cases i <;> rfl
  have e6 : Function.update ![x, y] 1 y' = ![x, y'] := by
    funext i; fin_cases i <;> rfl
  rw [e4, e5, e6] at h2
  exact h2

abbrev Mt := Matrix (Fin 2) (Fin 2) (Polynomial F)

lemma two_zero : (2 : Polynomial F) = 0 := by
  have h : (2 : Polynomial F) = Polynomial.C (2 : F) := (map_ofNat Polynomial.C 2).symm
  rw [h, show (2 : F) = 0 from rfl, map_zero]

lemma xx (y : Polynomial F) : y + y = 0 := by
  rw [← two_mul, two_zero, zero_mul]

/-- The square-zero element of the matrix algebra used in the last step. -/
noncomputable def ν : Mt := !![Polynomial.X, Polynomial.X ^ 2; 1, Polynomial.X]

lemma ν_sq : ν * ν = 0 := by
  rw [ν, Matrix.mul_fin_two]
  have e1 : (Polynomial.X : Polynomial F) * Polynomial.X + Polynomial.X ^ 2 * 1 = 0 := by
    rw [mul_one, ← pow_two, xx]
  have e2 : (Polynomial.X : Polynomial F) * Polynomial.X ^ 2 + Polynomial.X ^ 2 * Polynomial.X
      = 0 := by
    rw [mul_comm, xx]
  have e3 : (1 : Polynomial F) * Polynomial.X + Polynomial.X * 1 = 0 := by
    rw [one_mul, mul_one, xx]
  have e4 : (1 : Polynomial F) * Polynomial.X ^ 2 + Polynomial.X * Polynomial.X = 0 := by
    rw [one_mul, ← pow_two, xx]
  rw [e1, e2, e3, e4]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The dual numbers over the polynomials, mapped to matrices with epsilon going to `ν`. -/
noncomputable def θ : DualNumber (Polynomial F) →ₐ[F] Mt :=
  DualNumber.lift ⟨(IsScalarTower.toAlgHom F (Polynomial F) Mt, ν),
    ν_sq, fun a => (Algebra.commutes a ν).symm⟩

/-- The square-zero elements of the plane sent to matrices. -/
noncomputable def sz (u : Mt) (hu : u * u = 0) : D →ₐ[F] Mt :=
  DualNumber.lift ⟨(Algebra.ofId F Mt, u), hu, fun a => (Algebra.commutes a u).symm⟩

noncomputable def uu : Mt := !![0, Polynomial.X ^ 2; 0, 0]
noncomputable def ww : Mt := !![0, 0; 1, 0]

lemma uu_sq : uu * uu = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [uu, Matrix.mul_apply, Fin.sum_univ_two]

lemma ww_sq : ww * ww = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ww, Matrix.mul_apply, Fin.sum_univ_two]

lemma θ_val : θ (DualNumber.eps + TrivSqZeroExt.inl Polynomial.X) = uu + ww := by
  rw [map_add]
  simp only [θ, DualNumber.lift_apply_eps, DualNumber.lift_apply_inl]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ν, uu, ww, Matrix.algebraMap_matrix_apply, xx]

lemma θ_apply (e : DualNumber (Polynomial F)) (i j : Fin 2) :
    θ e i j = (algebraMap (Polynomial F) Mt e.fst + algebraMap (Polynomial F) Mt e.snd * ν) i j := by
  rfl

lemma θ_inj (e : DualNumber (Polynomial F)) (h : θ e = 0) : e = 0 := by
  have h10 := congrFun (congrFun h 1) 0
  have h00 := congrFun (congrFun h 0) 0
  rw [θ_apply] at h10 h00
  simp [ν, Matrix.algebraMap_matrix_apply, Matrix.mul_apply] at h10 h00
  rw [h10] at h00
  simp at h00
  exact TrivSqZeroExt.ext (by simpa using h00) (by simpa using h10)

lemma ev_inj (t : TensorAlgebra F F) (h : ev (Polynomial.X : Polynomial F) t = 0) : t = 0 := by
  have : (Polynomial.aeval (TensorAlgebra.ι F (1 : F))).comp (ev (Polynomial.X : Polynomial F)) =
      AlgHom.id F _ := by
    apply TensorAlgebra.hom_ext
    apply LinearMap.ext_ring
    simp [ev]
  have h2 := congrArg (fun φ => φ t) this
  simp only [AlgHom.comp_apply, h, map_zero, AlgHom.id_apply] at h2
  exact h2.symm

end P_mo_307777

open P_mo_307777 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307777.main) := by
  intro h
  obtain ⟨φ, hinj, hnat⟩ := h F 2
  set t := φ F (SymmetricPower.tprod F (fun _ : Fin 2 => (1 : F))) with ht
  have sq : ∀ w : V, φ V (SymmetricPower.tprod F (fun _ : Fin 2 => w)) =
      TensorAlgebra.lift F (TensorAlgebra.ι F ∘ₗ LinearMap.toSpanSingleton F V w) t := by
    intro w
    have := hnat F V (LinearMap.toSpanSingleton F V w) (fun _ => 1)
    simpa only [LinearMap.toSpanSingleton_apply, one_smul] using this
  -- additivity of the evaluations of t
  have hadd : ∀ (A : Type) [Ring A] [Algebra F A] (p q : A), ev (p + q) t = ev p t + ev q t := by
    intro A _ _ p q
    have e := congrArg (Ψ p q) (congrArg (φ V) hsum_aux)
    rw [map_add, map_add, sq, sq, sq, Ψ_span, Ψ_span, Ψ_span] at e
    simpa using e
  -- the mixed square
  set a : V := (1, 0)
  set b : V := (0, 1)
  set W := φ V (SymmetricPower.tprod F ![a, b])
  have nat2 : ∀ g : V →ₗ[F] V, φ V (SymmetricPower.tprod F ![g a, g b]) =
      TensorAlgebra.lift F (TensorAlgebra.ι F ∘ₗ g) W := by
    intro g
    have := hnat V V g ![a, b]
    have e : (fun i => g (![a, b] i)) = ![g a, g b] := by
      funext i; fin_cases i <;> rfl
    rw [e] at this
    exact this
  have hW1 : ∀ p : D, Ψ p 0 W = 0 := by
    intro p
    have := nat2 (LinearMap.inl F F F ∘ₗ LinearMap.fst F F F)
    have z : SymmetricPower.tprod F
        ![(LinearMap.inl F F F ∘ₗ LinearMap.fst F F F) a,
          (LinearMap.inl F F F ∘ₗ LinearMap.fst F F F) b] = 0 := by
      have : (LinearMap.inl F F F ∘ₗ LinearMap.fst F F F) b = 0 := by simp [b]
      rw [this]
      exact (SymmetricPower.tprod F).map_coord_zero (1 : Fin 2) (by simp)
    rw [z, map_zero] at this
    have e := congrArg (Ψ p 0) this
    rw [map_zero, Ψ_map] at e
    simpa [a, b] using e.symm
  have hW2 : ∀ q : D, Ψ 0 q W = 0 := by
    intro q
    have := nat2 (LinearMap.inr F F F ∘ₗ LinearMap.snd F F F)
    have z : SymmetricPower.tprod F
        ![(LinearMap.inr F F F ∘ₗ LinearMap.snd F F F) a,
          (LinearMap.inr F F F ∘ₗ LinearMap.snd F F F) b] = 0 := by
      have : (LinearMap.inr F F F ∘ₗ LinearMap.snd F F F) a = 0 := by simp [a]
      rw [this]
      exact (SymmetricPower.tprod F).map_coord_zero (0 : Fin 2) (by simp)
    rw [z, map_zero] at this
    have e := congrArg (Ψ 0 q) this
    rw [map_zero, Ψ_map] at e
    simpa [a, b] using e.symm
  have hW3 : Ψ (DualNumber.eps : D) DualNumber.eps W = 0 := by
    obtain ⟨h1, h2, h3⟩ := affine W
    rw [hW1, hW2] at h3
    rw [hW1] at h1
    exact TrivSqZeroExt.ext (by simpa using h1) (by simpa using h3)
  have hev : ev (DualNumber.eps : D) t = 0 := by
    let g : V →ₗ[F] V := LinearMap.id + LinearMap.inl F F F ∘ₗ LinearMap.snd F F F
    have := nat2 g
    have ga : g a = a := by simp [g, a]
    have gb : g b = a + b := by simp [g, a, b]
    have caa : (![a, a] : Fin 2 → V) = fun _ => a := by funext i; fin_cases i <;> rfl
    rw [ga, gb, add_right, map_add, caa, sq] at this
    have e := congrArg (Ψ (DualNumber.eps : D) 0) this
    rw [map_add, Ψ_span, Ψ_map, hW1] at e
    have g10 : g (1, 0) = (1, 0) := by simp [g]
    have g01 : g (0, 1) = (1, 1) := by simp [g]
    rw [g10, g01] at e
    simp only [one_smul, zero_smul, add_zero, a] at e
    rw [hW3] at e
    exact e
  have hsz : ∀ (u : Mt) (hu : u * u = 0), ev u t = 0 := by
    intro u hu
    have := ev_nat (sz u hu) DualNumber.eps t
    rw [hev, map_zero] at this
    simpa [sz] using this.symm
  have hθ : θ (ev (DualNumber.eps + TrivSqZeroExt.inl Polynomial.X) t) = 0 := by
    rw [ev_nat, θ_val, hadd, hsz uu uu_sq, hsz ww ww_sq, add_zero]
  have hX : ev (Polynomial.X : Polynomial F) t = 0 := by
    have e0 := θ_inj _ hθ
    have := ev_nat (TrivSqZeroExt.fstHom F (Polynomial F) (Polynomial F))
      (DualNumber.eps + TrivSqZeroExt.inl Polynomial.X : DualNumber (Polynomial F)) t
    rw [e0, map_zero] at this
    simpa using this.symm
  have ht' : t = 0 := ev_inj t hX
  have hs : SymmetricPower.tprod F (fun _ : Fin 2 => (1 : F)) = 0 :=
    hinj F (by rw [← ht, ht', map_zero])
  have := Lam_tprod (fun _ : Fin 2 => (1 : F))
  rw [hs, map_zero] at this
  simp at this
