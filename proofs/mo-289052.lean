import OMAStatements.S_mo_289052

/-!
# Disproof of MathOverflow 289052 (Question 2)

We refute `OMA.S_mo_289052.main` using Claus Michael Ringel's 8-dimensional algebra `A`
(arXiv:2004.12208, §2.1) over `ℚ`: the monomial path algebra of the quiver with vertices
`1, 2` and arrows `c : 1 → 1`, `b : 1 → 2`, `x, y : 2 → 1` modulo `cx, by, c², bc, xb, yb`,
with `ℚ`-basis `e₁, e₂, x, y, b, c, bx, cy`.

* `R8` is an 8-dimensional `ℚ`-algebra, hence a finitely generated module over the Artinian
  commutative ring `ℚ` (an Artin algebra).
* Its radical `J = span{x, y, b, c, bx, cy}` satisfies `J³ = 0`, so every simple left
  `R8`-module is annihilated by `J` and is isomorphic to `S1` or `S2`.
* Both `S1` and `S2` are reflexive: `S1* = span{φ_C, op Y • φ_C}` and `S2* = span{φ_B, op X • φ_B}`
  have 1-dimensional `R8ᵐᵒᵖ`-duals matched by `evalMap`.
* `R8` is not left self-injective: the `R8`-linear map `g : span{CY} →ₗ[R8] R8` sending
  `CY ↦ C` cannot extend to `R8 →ₗ[R8] R8` because `(CY * r).c = 0` for all `r : R8`.
-/

namespace OMA.P_mo_289052

open OMA.S_mo_289052

/-! ### 1. Ringel's 8-dimensional `ℚ`-algebra `R8` -/

structure R8 where
  e₁ : ℚ
  e₂ : ℚ
  x : ℚ
  y : ℚ
  b : ℚ
  c : ℚ
  bx : ℚ
  cy : ℚ

private lemma R8.ext {u v : R8}
    (h1 : u.e₁ = v.e₁) (h2 : u.e₂ = v.e₂) (h3 : u.x = v.x) (h4 : u.y = v.y)
    (h5 : u.b = v.b) (h6 : u.c = v.c) (h7 : u.bx = v.bx) (h8 : u.cy = v.cy) :
    u = v := by
  cases u; cases v; congr

private instance : Zero R8 where
  zero := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

private instance : One R8 where
  one := ⟨1, 1, 0, 0, 0, 0, 0, 0⟩

private instance : Add R8 where
  add u v := ⟨u.e₁ + v.e₁, u.e₂ + v.e₂, u.x + v.x, u.y + v.y,
    u.b + v.b, u.c + v.c, u.bx + v.bx, u.cy + v.cy⟩

private instance : Neg R8 where
  neg u := ⟨-u.e₁, -u.e₂, -u.x, -u.y, -u.b, -u.c, -u.bx, -u.cy⟩

private instance : Sub R8 where
  sub u v := ⟨u.e₁ - v.e₁, u.e₂ - v.e₂, u.x - v.x, u.y - v.y,
    u.b - v.b, u.c - v.c, u.bx - v.bx, u.cy - v.cy⟩

private instance : SMul ℚ R8 where
  smul q u := ⟨q * u.e₁, q * u.e₂, q * u.x, q * u.y,
    q * u.b, q * u.c, q * u.bx, q * u.cy⟩

private instance : Mul R8 where
  mul u v :=
    { e₁ := u.e₁ * v.e₁
      e₂ := u.e₂ * v.e₂
      x := u.e₁ * v.x + u.x * v.e₂
      y := u.e₁ * v.y + u.y * v.e₂
      b := u.e₂ * v.b + u.b * v.e₁
      c := u.e₁ * v.c + u.c * v.e₁
      bx := u.e₂ * v.bx + u.bx * v.e₂ + u.b * v.x
      cy := u.e₁ * v.cy + u.cy * v.e₂ + u.c * v.y }

private lemma R8.zero_def : (0 : R8) = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl
private lemma R8.one_def : (1 : R8) = ⟨1, 1, 0, 0, 0, 0, 0, 0⟩ := rfl
private lemma R8.add_def (u v : R8) :
    u + v = ⟨u.e₁ + v.e₁, u.e₂ + v.e₂, u.x + v.x, u.y + v.y,
      u.b + v.b, u.c + v.c, u.bx + v.bx, u.cy + v.cy⟩ := rfl
private lemma R8.neg_def (u : R8) :
    -u = ⟨-u.e₁, -u.e₂, -u.x, -u.y, -u.b, -u.c, -u.bx, -u.cy⟩ := rfl
private lemma R8.sub_def (u v : R8) :
    u - v = ⟨u.e₁ - v.e₁, u.e₂ - v.e₂, u.x - v.x, u.y - v.y,
      u.b - v.b, u.c - v.c, u.bx - v.bx, u.cy - v.cy⟩ := rfl
private lemma R8.smul_def (q : ℚ) (u : R8) :
    q • u = ⟨q * u.e₁, q * u.e₂, q * u.x, q * u.y,
      q * u.b, q * u.c, q * u.bx, q * u.cy⟩ := rfl
private lemma R8.mul_def (u v : R8) :
    u * v =
      { e₁ := u.e₁ * v.e₁
        e₂ := u.e₂ * v.e₂
        x := u.e₁ * v.x + u.x * v.e₂
        y := u.e₁ * v.y + u.y * v.e₂
        b := u.e₂ * v.b + u.b * v.e₁
        c := u.e₁ * v.c + u.c * v.e₁
        bx := u.e₂ * v.bx + u.bx * v.e₂ + u.b * v.x
        cy := u.e₁ * v.cy + u.cy * v.e₂ + u.c * v.y } := rfl

private instance : Ring R8 where
  add_assoc u v w := by apply R8.ext <;> dsimp [R8.add_def] <;> ring
  zero_add u := by apply R8.ext <;> dsimp [R8.add_def, R8.zero_def] <;> ring
  add_zero u := by apply R8.ext <;> dsimp [R8.add_def, R8.zero_def] <;> ring
  add_comm u v := by apply R8.ext <;> dsimp [R8.add_def] <;> ring
  neg_add_cancel u := by apply R8.ext <;> dsimp [R8.add_def, R8.neg_def, R8.zero_def] <;> ring
  sub_eq_add_neg u v := by apply R8.ext <;> dsimp [R8.sub_def, R8.add_def, R8.neg_def] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc u v w := by apply R8.ext <;> dsimp [R8.mul_def] <;> ring
  one_mul u := by apply R8.ext <;> dsimp [R8.mul_def, R8.one_def] <;> ring
  mul_one u := by apply R8.ext <;> dsimp [R8.mul_def, R8.one_def] <;> ring
  left_distrib u v w := by apply R8.ext <;> dsimp [R8.mul_def, R8.add_def] <;> ring
  right_distrib u v w := by apply R8.ext <;> dsimp [R8.mul_def, R8.add_def] <;> ring
  zero_mul u := by apply R8.ext <;> dsimp [R8.mul_def, R8.zero_def] <;> ring
  mul_zero u := by apply R8.ext <;> dsimp [R8.mul_def, R8.zero_def] <;> ring

private def algMap : ℚ →+* R8 where
  toFun q := ⟨q, q, 0, 0, 0, 0, 0, 0⟩
  map_one' := rfl
  map_mul' p q := by apply R8.ext <;> dsimp [R8.mul_def] <;> ring
  map_zero' := rfl
  map_add' p q := by apply R8.ext <;> dsimp [R8.add_def] <;> ring

private instance : Algebra ℚ R8 where
  algebraMap := algMap
  commutes' q u := by apply R8.ext <;> dsimp [algMap, R8.mul_def] <;> ring
  smul_def' q u := by apply R8.ext <;> dsimp [algMap, R8.mul_def, R8.smul_def] <;> ring

private def toFin8 : R8 ≃ₗ[ℚ] (Fin 8 → ℚ) where
  toFun u := ![u.e₁, u.e₂, u.x, u.y, u.b, u.c, u.bx, u.cy]
  invFun f := ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩
  left_inv u := by cases u; rfl
  right_inv f := by
    ext i
    fin_cases i <;> rfl
  map_add' u v := by
    ext i
    fin_cases i <;> rfl
  map_smul' q u := by
    ext i
    fin_cases i <;> rfl

private instance : Module.Finite ℚ R8 :=
  Module.Finite.equiv toFin8.symm

/-! ### 2. Basis elements and radical properties -/

private def E₁ : R8 := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
private def E₂ : R8 := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
private def X  : R8 := ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
private def Y  : R8 := ⟨0, 0, 0, 1, 0, 0, 0, 0⟩
private def B  : R8 := ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
private def C  : R8 := ⟨0, 0, 0, 0, 0, 1, 0, 0⟩
private def BX : R8 := ⟨0, 0, 0, 0, 0, 0, 1, 0⟩
private def CY : R8 := ⟨0, 0, 0, 0, 0, 0, 0, 1⟩

private def isRad (u : R8) : Prop := u.e₁ = 0 ∧ u.e₂ = 0

private lemma isRad_mul_left {a r : R8} (hr : isRad r) : isRad (a * r) := by
  rcases hr with ⟨h1, h2⟩
  constructor <;> dsimp [R8.mul_def] <;> simp [h1, h2]

private lemma isRad_mul_right {r a : R8} (hr : isRad r) : isRad (r * a) := by
  rcases hr with ⟨h1, h2⟩
  constructor <;> dsimp [R8.mul_def] <;> simp [h1, h2]

private lemma isRad_cube_zero {r₁ r₂ r₃ : R8}
    (h1 : isRad r₁) (h2 : isRad r₂) (h3 : isRad r₃) : r₁ * r₂ * r₃ = 0 := by
  rcases h1 with ⟨a1, a2⟩
  rcases h2 with ⟨b1, b2⟩
  rcases h3 with ⟨c1, c2⟩
  apply R8.ext <;> dsimp [R8.mul_def, R8.zero_def] <;> simp [a1, a2, b1, b2, c1, c2]

private lemma E₁_add_E₂ : E₁ + E₂ = 1 := by
  apply R8.ext <;> dsimp [E₁, E₂, R8.add_def, R8.one_def] <;> norm_num

private lemma E₁_mul_E₁ : E₁ * E₁ = E₁ := by
  apply R8.ext <;> dsimp [E₁, R8.mul_def] <;> norm_num

private lemma E₂_mul_E₂ : E₂ * E₂ = E₂ := by
  apply R8.ext <;> dsimp [E₂, R8.mul_def] <;> norm_num

private lemma E₂_mul_E₁ : E₂ * E₁ = 0 := by
  apply R8.ext <;> dsimp [E₁, E₂, R8.mul_def, R8.zero_def] <;> norm_num

private lemma E₁_mul_E₂ : E₁ * E₂ = 0 := by
  apply R8.ext <;> dsimp [E₁, E₂, R8.mul_def, R8.zero_def] <;> norm_num

private lemma decomp_rad (a : R8) :
    ∃ r : R8, isRad r ∧ a = algMap a.e₁ * E₁ + algMap a.e₂ * E₂ + r := by
  refine ⟨⟨0, 0, a.x, a.y, a.b, a.c, a.bx, a.cy⟩, ⟨rfl, rfl⟩, ?_⟩
  apply R8.ext <;> dsimp [algMap, E₁, E₂, R8.mul_def, R8.add_def] <;> ring

/-! ### 3. The two simple left `R8`-modules `S1` and `S2` -/

private structure S1 where
  val : ℚ

private structure S2 where
  val : ℚ

private lemma S1.ext {u v : S1} (h : u.val = v.val) : u = v := by
  cases u; cases v; congr

private lemma S2.ext {u v : S2} (h : u.val = v.val) : u = v := by
  cases u; cases v; congr

private instance : Zero S1 where zero := ⟨0⟩
private instance : Add S1 where add u v := ⟨u.val + v.val⟩
private instance : Neg S1 where neg u := ⟨-u.val⟩
private instance : Sub S1 where sub u v := ⟨u.val - v.val⟩

private instance : AddCommGroup S1 where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := S1.ext (add_assoc _ _ _)
  zero_add _ := S1.ext (zero_add _)
  add_zero _ := S1.ext (add_zero _)
  add_comm _ _ := S1.ext (add_comm _ _)
  neg_add_cancel _ := S1.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := S1.ext (sub_eq_add_neg _ _)

private instance : Module R8 S1 where
  smul a u := ⟨a.e₁ * u.val⟩
  one_smul _ := S1.ext (one_mul _)
  mul_smul _ _ _ := S1.ext (mul_assoc _ _ _)
  smul_zero _ := S1.ext (mul_zero _)
  smul_add _ _ _ := S1.ext (mul_add _ _ _)
  add_smul _ _ _ := S1.ext (add_mul _ _ _)
  zero_smul _ := S1.ext (zero_mul _)

private lemma S1.zero_val : (0 : S1).val = 0 := rfl
private lemma S1.add_val (u v : S1) : (u + v).val = u.val + v.val := rfl
private lemma S1.smul_val (a : R8) (u : S1) : (a • u).val = a.e₁ * u.val := rfl

private instance : Zero S2 where zero := ⟨0⟩
private instance : Add S2 where add u v := ⟨u.val + v.val⟩
private instance : Neg S2 where neg u := ⟨-u.val⟩
private instance : Sub S2 where sub u v := ⟨u.val - v.val⟩

private instance : AddCommGroup S2 where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := S2.ext (add_assoc _ _ _)
  zero_add _ := S2.ext (zero_add _)
  add_zero _ := S2.ext (add_zero _)
  add_comm _ _ := S2.ext (add_comm _ _)
  neg_add_cancel _ := S2.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := S2.ext (sub_eq_add_neg _ _)

private instance : Module R8 S2 where
  smul a u := ⟨a.e₂ * u.val⟩
  one_smul _ := S2.ext (one_mul _)
  mul_smul _ _ _ := S2.ext (mul_assoc _ _ _)
  smul_zero _ := S2.ext (mul_zero _)
  smul_add _ _ _ := S2.ext (mul_add _ _ _)
  add_smul _ _ _ := S2.ext (add_mul _ _ _)
  zero_smul _ := S2.ext (zero_mul _)

private lemma S2.zero_val : (0 : S2).val = 0 := rfl
private lemma S2.add_val (u v : S2) : (u + v).val = u.val + v.val := rfl
private lemma S2.smul_val (a : R8) (u : S2) : (a • u).val = a.e₂ * u.val := rfl

/-! ### 4. Reflexivity is invariant under module isomorphism -/

private lemma isReflexive_of_equiv {A M N : Type} [Ring A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N) (hN : IsReflexive A N) : IsReflexive A M := by
  let d1 : (N →ₗ[A] A) →ₗ[MulOpposite A] (M →ₗ[A] A) :=
    { toFun := fun φ => φ.comp e.toLinearMap
      map_add' := fun φ₁ φ₂ => by ext m; rfl
      map_smul' := fun r φ => by ext m; rfl }
  let d1_inv : (M →ₗ[A] A) →ₗ[MulOpposite A] (N →ₗ[A] A) :=
    { toFun := fun ψ => ψ.comp e.symm.toLinearMap
      map_add' := fun ψ₁ ψ₂ => by ext n; rfl
      map_smul' := fun r ψ => by ext n; rfl }
  have hd1_left : ∀ ψ, d1 (d1_inv ψ) = ψ := fun ψ => by
    ext m; simp [d1, d1_inv]
  constructor
  · intro m₁ m₂ h
    apply e.injective
    apply hN.1
    ext φ
    have h' := congrArg (fun Ψ => Ψ (d1 φ)) h
    simpa [evalMap, d1] using h'
  · intro Ψ
    let ΨN : (N →ₗ[A] A) →ₗ[MulOpposite A] A := Ψ.comp d1
    obtain ⟨n, hn⟩ := hN.2 ΨN
    refine ⟨e.symm n, ?_⟩
    ext ψ
    have h' : evalMap A N n (d1_inv ψ) = ΨN (d1_inv ψ) := congrArg (fun Φ => Φ (d1_inv ψ)) hn
    have heval : Ψ (d1 (d1_inv ψ)) = Ψ ψ := by rw [hd1_left]
    calc evalMap A M (e.symm n) ψ
        = evalMap A N n (d1_inv ψ) := rfl
      _ = ΨN (d1_inv ψ) := h'
      _ = Ψ (d1 (d1_inv ψ)) := rfl
      _ = Ψ ψ := heval

/-! ### 5. Every simple left `R8`-module is isomorphic to `S1` or `S2` -/

private lemma rad_annihilates_simple {M : Type} [AddCommGroup M] [Module R8 M]
    (hS : IsSimpleModule R8 M) : ∀ r : R8, isRad r → ∀ m : M, r • m = 0 := by
  let J : Submodule R8 M :=
    Submodule.span R8 {x : M | ∃ r : R8, isRad r ∧ ∃ m : M, x = r • m}
  rcases hS.eq_bot_or_eq_top J with hbot | htop
  · intro r hr m
    have hmem : r • m ∈ J := Submodule.subset_span ⟨r, hr, m, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem
  · exfalso
    have h2 : ∀ u : M, ∀ r₁ r₂ : R8, isRad r₁ → isRad r₂ → (r₁ * r₂) • u = 0 := by
      intro u
      have hu : u ∈ J := by rw [htop]; trivial
      refine Submodule.span_induction (p := fun u _ => ∀ r₁ r₂ : R8, isRad r₁ → isRad r₂ → (r₁ * r₂) • u = 0)
        ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨r₃, hr₃, m, rfl⟩ r₁ r₂ hr₁ hr₂
        rw [← mul_smul, isRad_cube_zero hr₁ hr₂ hr₃, zero_smul]
      · intro r₁ r₂ _ _; simp
      · intro x y _ _ hx hy r₁ r₂ hr₁ hr₂
        rw [smul_add, hx r₁ r₂ hr₁ hr₂, hy r₁ r₂ hr₁ hr₂, add_zero]
      · intro a x _ hx r₁ r₂ hr₁ hr₂
        rw [← mul_smul, mul_assoc]
        exact hx r₁ (r₂ * a) hr₁ (isRad_mul_right hr₂)
    have h1 : ∀ u : M, ∀ r₁ : R8, isRad r₁ → r₁ • u = 0 := by
      intro u
      have hu : u ∈ J := by rw [htop]; trivial
      refine Submodule.span_induction (p := fun u _ => ∀ r₁ : R8, isRad r₁ → r₁ • u = 0)
        ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨r₂, hr₂, m, rfl⟩ r₁ hr₁
        rw [← mul_smul]
        exact h2 m r₁ r₂ hr₁ hr₂
      · intro r₁ _; simp
      · intro x y _ _ hx hy r₁ hr₁
        rw [smul_add, hx r₁ hr₁, hy r₁ hr₁, add_zero]
      · intro a x _ hx r₁ hr₁
        rw [← mul_smul]
        exact hx (r₁ * a) (isRad_mul_right hr₁)
    have h0 : J = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      change u = 0
      refine Submodule.span_induction (p := fun u _ => u = 0) ?_ rfl ?_ ?_ hu
      · rintro _ ⟨r₁, hr₁, m, rfl⟩
        exact h1 m r₁ hr₁
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro a x _ hx; simp [hx]
    exact hS.bot_ne_top (h0.symm.trans htop)

/-! ### 6. Reflexivity of `S1` and `S2` -/

private def phiC : S1 →ₗ[R8] R8 where
  toFun u := u.val • C
  map_add' u v := by apply R8.ext <;> dsimp [S1.add_val, C, R8.smul_def, R8.add_def] <;> ring
  map_smul' a u := by apply R8.ext <;> dsimp [S1.smul_val, C, R8.smul_def, R8.mul_def] <;> ring

private lemma phiC_apply (u : S1) : phiC u = u.val • C := rfl

private def phiB : S2 →ₗ[R8] R8 where
  toFun u := u.val • B
  map_add' u v := by apply R8.ext <;> dsimp [S2.add_val, B, R8.smul_def, R8.add_def] <;> ring
  map_smul' a u := by apply R8.ext <;> dsimp [S2.smul_val, B, R8.smul_def, R8.mul_def] <;> ring

private lemma phiB_apply (u : S2) : phiB u = u.val • B := rfl

private lemma phiC_decomp (φ : S1 →ₗ[R8] R8) :
    φ = (φ ⟨1⟩).c • phiC + (φ ⟨1⟩).cy • (MulOpposite.op Y • phiC) := by
  have hE2 : E₂ * φ ⟨1⟩ = 0 := by
    have := map_smul φ E₂ ⟨1⟩
    have h0 : E₂ • (⟨1⟩ : S1) = 0 := S1.ext (by dsimp [S1.smul_val, S1.zero_val, E₂]; norm_num)
    rw [h0, map_zero] at this
    exact this.symm
  have hB : B * φ ⟨1⟩ = 0 := by
    have := map_smul φ B ⟨1⟩
    have h0 : B • (⟨1⟩ : S1) = 0 := S1.ext (by dsimp [S1.smul_val, S1.zero_val, B]; norm_num)
    rw [h0, map_zero] at this
    exact this.symm
  have hC : C * φ ⟨1⟩ = 0 := by
    have := map_smul φ C ⟨1⟩
    have h0 : C • (⟨1⟩ : S1) = 0 := S1.ext (by dsimp [S1.smul_val, S1.zero_val, C]; norm_num)
    rw [h0, map_zero] at this
    exact this.symm
  have he2 : (φ ⟨1⟩).e₂ = 0 := by
    have := congrArg R8.e₂ hE2; dsimp [E₂, R8.mul_def, R8.zero_def] at this; linarith
  have hb : (φ ⟨1⟩).b = 0 := by
    have := congrArg R8.b hE2; dsimp [E₂, R8.mul_def, R8.zero_def] at this; linarith
  have hbx : (φ ⟨1⟩).bx = 0 := by
    have := congrArg R8.bx hE2; dsimp [E₂, R8.mul_def, R8.zero_def] at this; linarith
  have he1 : (φ ⟨1⟩).e₁ = 0 := by
    have := congrArg R8.b hB; dsimp [B, R8.mul_def, R8.zero_def] at this; linarith
  have hx : (φ ⟨1⟩).x = 0 := by
    have := congrArg R8.bx hB; dsimp [B, R8.mul_def, R8.zero_def] at this; linarith
  have hy : (φ ⟨1⟩).y = 0 := by
    have := congrArg R8.cy hC; dsimp [C, R8.mul_def, R8.zero_def] at this; linarith
  ext u
  have hu : u = algMap u.val • (⟨1⟩ : S1) := S1.ext (by dsimp [S1.smul_val, algMap]; ring)
  have hphi : φ u = algMap u.val * φ ⟨1⟩ := by
    conv_lhs => rw [hu]
    exact map_smul φ (algMap u.val) ⟨1⟩
  rw [hphi, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, phiC_apply]
  apply R8.ext <;>
    dsimp [algMap, C, Y, R8.mul_def, R8.add_def, R8.smul_def, MulOpposite.smul_eq_mul_unop] <;>
    simp only [he1, he2, hx, hy, hb, hbx] <;> ring

private lemma isReflexive_S1 : IsReflexive R8 S1 := by
  constructor
  · intro u v h
    have h' := congrArg (fun Ψ => (Ψ phiC).c) h
    dsimp [evalMap] at h'
    rw [phiC_apply, phiC_apply] at h'
    dsimp [C, R8.smul_def] at h'
    exact S1.ext (by linarith)
  · intro Ψ
    let u := Ψ phiC
    have hE1_phi : MulOpposite.op E₁ • phiC = phiC := by
      ext s
      rw [LinearMap.smul_apply, phiC_apply]
      apply R8.ext <;>
        dsimp [C, E₁, R8.smul_def, R8.mul_def, MulOpposite.smul_eq_mul_unop] <;> ring
    have hX_phi : MulOpposite.op X • phiC = 0 := by
      ext s
      rw [LinearMap.smul_apply, LinearMap.zero_apply, phiC_apply]
      apply R8.ext <;>
        dsimp [C, X, R8.smul_def, R8.mul_def, R8.zero_def, MulOpposite.smul_eq_mul_unop] <;> ring
    have huE1 : u * E₁ = u := by
      have := map_smul Ψ (MulOpposite.op E₁) phiC
      rw [hE1_phi] at this
      exact this.symm
    have huX : u * X = 0 := by
      have := map_smul Ψ (MulOpposite.op X) phiC
      rw [hX_phi, map_zero] at this
      exact this.symm
    have hue2 : u.e₂ = 0 := by
      have := congrArg R8.e₂ huE1; dsimp [E₁, R8.mul_def] at this; linarith
    have hux : u.x = 0 := by
      have := congrArg R8.x huE1; dsimp [E₁, R8.mul_def] at this; linarith
    have huy : u.y = 0 := by
      have := congrArg R8.y huE1; dsimp [E₁, R8.mul_def] at this; linarith
    have hubx : u.bx = 0 := by
      have := congrArg R8.bx huE1; dsimp [E₁, R8.mul_def] at this; linarith
    have hucy : u.cy = 0 := by
      have := congrArg R8.cy huE1; dsimp [E₁, R8.mul_def] at this; linarith
    have hue1 : u.e₁ = 0 := by
      have := congrArg R8.x huX; dsimp [X, R8.mul_def, R8.zero_def] at this; linarith
    have hub : u.b = 0 := by
      have := congrArg R8.bx huX; dsimp [X, R8.mul_def, R8.zero_def] at this; linarith
    have hu_eq : u = u.c • C := by
      apply R8.ext <;> dsimp [C, R8.smul_def] <;> simp [hue1, hue2, hux, huy, hub, hubx, hucy]
    refine ⟨⟨u.c⟩, ?_⟩
    ext φ
    rw [phiC_decomp φ]
    have hlin : ∀ (q : ℚ) (ψ : S1 →ₗ[R8] R8), Ψ (q • ψ) = q • Ψ ψ := fun q ψ => by
      have hsmul : q • ψ = MulOpposite.op (algMap q) • ψ := by
        ext s
        rw [LinearMap.smul_apply, LinearMap.smul_apply]
        apply R8.ext <;>
          dsimp [algMap, R8.smul_def, R8.mul_def, MulOpposite.smul_eq_mul_unop] <;> ring
      rw [hsmul, map_smul]
      apply R8.ext <;>
        dsimp [algMap, R8.smul_def, R8.mul_def, MulOpposite.smul_eq_mul_unop] <;> ring
    rw [map_add Ψ, hlin, hlin, map_smul Ψ]
    change ((φ ⟨1⟩).c • phiC + (φ ⟨1⟩).cy • (MulOpposite.op Y • phiC)) ⟨u.c⟩ =
      (φ ⟨1⟩).c • u + (φ ⟨1⟩).cy • (u * Y)
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      phiC_apply, ← hu_eq]
    rfl

private lemma phiB_decomp (φ : S2 →ₗ[R8] R8) :
    φ = (φ ⟨1⟩).b • phiB + (φ ⟨1⟩).bx • (MulOpposite.op X • phiB) := by
  have hE1 : E₁ * φ ⟨1⟩ = 0 := by
    have := map_smul φ E₁ ⟨1⟩
    have h0 : E₁ • (⟨1⟩ : S2) = 0 := S2.ext (by dsimp [S2.smul_val, S2.zero_val, E₁]; norm_num)
    rw [h0, map_zero] at this
    exact this.symm
  have he1 : (φ ⟨1⟩).e₁ = 0 := by
    have := congrArg R8.e₁ hE1; dsimp [E₁, R8.mul_def, R8.zero_def] at this; linarith
  have hx : (φ ⟨1⟩).x = 0 := by
    have := congrArg R8.x hE1; dsimp [E₁, R8.mul_def, R8.zero_def] at this; linarith
  have hy : (φ ⟨1⟩).y = 0 := by
    have := congrArg R8.y hE1; dsimp [E₁, R8.mul_def, R8.zero_def] at this; linarith
  have hc : (φ ⟨1⟩).c = 0 := by
    have := congrArg R8.c hE1; dsimp [E₁, R8.mul_def, R8.zero_def] at this; linarith
  have hcy : (φ ⟨1⟩).cy = 0 := by
    have := congrArg R8.cy hE1; dsimp [E₁, R8.mul_def, R8.zero_def] at this; linarith
  have he2 : (φ ⟨1⟩).e₂ = 0 := by
    have hY : Y * φ ⟨1⟩ = 0 := by
      have := map_smul φ Y ⟨1⟩
      have h0 : Y • (⟨1⟩ : S2) = 0 := S2.ext (by dsimp [S2.smul_val, S2.zero_val, Y]; norm_num)
      rw [h0, map_zero] at this
      exact this.symm
    have := congrArg R8.y hY; dsimp [Y, R8.mul_def, R8.zero_def] at this; linarith
  ext u
  have hu : u = algMap u.val • (⟨1⟩ : S2) := S2.ext (by dsimp [S2.smul_val, algMap]; ring)
  have hphi : φ u = algMap u.val * φ ⟨1⟩ := by
    conv_lhs => rw [hu]
    exact map_smul φ (algMap u.val) ⟨1⟩
  rw [hphi, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, phiB_apply]
  apply R8.ext <;>
    dsimp [algMap, B, X, R8.mul_def, R8.add_def, R8.smul_def, MulOpposite.smul_eq_mul_unop] <;>
    simp only [he1, he2, hx, hy, hc, hcy] <;> ring

private lemma isReflexive_S2 : IsReflexive R8 S2 := by
  constructor
  · intro u v h
    have h' := congrArg (fun Ψ => (Ψ phiB).b) h
    dsimp [evalMap] at h'
    rw [phiB_apply, phiB_apply] at h'
    dsimp [B, R8.smul_def] at h'
    exact S2.ext (by linarith)
  · intro Ψ
    let u := Ψ phiB
    have hE1_phi : MulOpposite.op E₁ • phiB = phiB := by
      ext s
      rw [LinearMap.smul_apply, phiB_apply]
      apply R8.ext <;>
        dsimp [B, E₁, R8.smul_def, R8.mul_def, MulOpposite.smul_eq_mul_unop] <;> ring
    have hY_phi : MulOpposite.op Y • phiB = 0 := by
      ext s
      rw [LinearMap.smul_apply, LinearMap.zero_apply, phiB_apply]
      apply R8.ext <;>
        dsimp [B, Y, R8.smul_def, R8.mul_def, R8.zero_def, MulOpposite.smul_eq_mul_unop] <;> ring
    have huE1 : u * E₁ = u := by
      have := map_smul Ψ (MulOpposite.op E₁) phiB
      rw [hE1_phi] at this
      exact this.symm
    have huY : u * Y = 0 := by
      have := map_smul Ψ (MulOpposite.op Y) phiB
      rw [hY_phi, map_zero] at this
      exact this.symm
    have hue2 : u.e₂ = 0 := by
      have := congrArg R8.e₂ huE1; dsimp [E₁, R8.mul_def] at this; linarith
    have hux : u.x = 0 := by
      have := congrArg R8.x huE1; dsimp [E₁, R8.mul_def] at this; linarith
    have huy : u.y = 0 := by
      have := congrArg R8.y huE1; dsimp [E₁, R8.mul_def] at this; linarith
    have hubx : u.bx = 0 := by
      have := congrArg R8.bx huE1; dsimp [E₁, R8.mul_def] at this; linarith
    have hucy : u.cy = 0 := by
      have := congrArg R8.cy huE1; dsimp [E₁, R8.mul_def] at this; linarith
    have hue1 : u.e₁ = 0 := by
      have := congrArg R8.y huY; dsimp [Y, R8.mul_def, R8.zero_def] at this; linarith
    have huc : u.c = 0 := by
      have := congrArg R8.cy huY; dsimp [Y, R8.mul_def, R8.zero_def] at this; linarith
    have hu_eq : u = u.b • B := by
      apply R8.ext <;> dsimp [B, R8.smul_def] <;> simp [hue1, hue2, hux, huy, huc, hubx, hucy]
    refine ⟨⟨u.b⟩, ?_⟩
    ext φ
    rw [phiB_decomp φ]
    have hlin : ∀ (q : ℚ) (ψ : S2 →ₗ[R8] R8), Ψ (q • ψ) = q • Ψ ψ := fun q ψ => by
      have hsmul : q • ψ = MulOpposite.op (algMap q) • ψ := by
        ext s
        rw [LinearMap.smul_apply, LinearMap.smul_apply]
        apply R8.ext <;>
          dsimp [algMap, R8.smul_def, R8.mul_def, MulOpposite.smul_eq_mul_unop] <;> ring
      rw [hsmul, map_smul]
      apply R8.ext <;>
        dsimp [algMap, R8.smul_def, R8.mul_def, MulOpposite.smul_eq_mul_unop] <;> ring
    rw [map_add Ψ, hlin, hlin, map_smul Ψ]
    change ((φ ⟨1⟩).b • phiB + (φ ⟨1⟩).bx • (MulOpposite.op X • phiB)) ⟨u.b⟩ =
      (φ ⟨1⟩).b • u + (φ ⟨1⟩).bx • (u * X)
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      phiB_apply, ← hu_eq]
    rfl

/-! ### 7. All simple left `R8`-modules are reflexive -/

private lemma every_simple_reflexive :
    ∀ (M : Type) [AddCommGroup M] [Module R8 M], IsSimpleModule R8 M → IsReflexive R8 M := by
  intro M _ _ hS
  have hrad := rad_annihilates_simple hS
  have hne_top : (⊥ : Submodule R8 M) ≠ ⊤ := hS.bot_ne_top
  obtain ⟨m₀, hm₀⟩ : ∃ m : M, m ≠ 0 := by
    by_contra h
    push Not at h
    apply hne_top
    ext m
    simp [h m]
  have hsplit : E₁ • m₀ + E₂ • m₀ = m₀ := by
    rw [← add_smul, E₁_add_E₂, one_smul]
  have hcases : E₁ • m₀ ≠ 0 ∨ E₂ • m₀ ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2, add_zero] at hsplit
    exact hm₀ hsplit.symm
  rcases hcases with hv1 | hv2
  · let v : M := E₁ • m₀
    have hv_e1 : E₁ • v = v := by dsimp [v]; rw [← mul_smul, E₁_mul_E₁]
    have hv_e2 : E₂ • v = 0 := by dsimp [v]; rw [← mul_smul, E₂_mul_E₁, zero_smul]
    let f : S1 →ₗ[R8] M :=
      { toFun := fun s => algMap s.val • v
        map_add' := fun s₁ s₂ => by
          change algMap (s₁.val + s₂.val) • v = algMap s₁.val • v + algMap s₂.val • v
          rw [map_add, add_smul]
        map_smul' := fun a s => by
          obtain ⟨r, hr, ha⟩ := decomp_rad a
          have hc1 : algMap a.e₁ * E₁ * algMap s.val = algMap a.e₁ * algMap s.val * E₁ := by
            apply R8.ext <;> dsimp [algMap, E₁, R8.mul_def] <;> ring
          have hc2 : algMap a.e₂ * E₂ * algMap s.val = algMap a.e₂ * algMap s.val * E₂ := by
            apply R8.ext <;> dsimp [algMap, E₂, R8.mul_def] <;> ring
          symm
          calc a • (algMap s.val • v)
              = (algMap a.e₁ * E₁ + algMap a.e₂ * E₂ + r) • (algMap s.val • v) := by rw [← ha]
            _ = (algMap a.e₁ * E₁) • (algMap s.val • v) +
                (algMap a.e₂ * E₂) • (algMap s.val • v) + r • (algMap s.val • v) := by
                  rw [add_smul, add_smul]
            _ = (algMap a.e₁ * E₁ * algMap s.val) • v +
                (algMap a.e₂ * E₂ * algMap s.val) • v := by
                  rw [hrad r hr, add_zero,
                    ← mul_smul (algMap a.e₁ * E₁) (algMap s.val) v,
                    ← mul_smul (algMap a.e₂ * E₂) (algMap s.val) v]
            _ = (algMap a.e₁ * algMap s.val) • (E₁ • v) +
                (algMap a.e₂ * algMap s.val) • (E₂ • v) := by
                  rw [hc1, hc2,
                    mul_smul (algMap a.e₁ * algMap s.val) E₁ v,
                    mul_smul (algMap a.e₂ * algMap s.val) E₂ v]
            _ = algMap (a.e₁ * s.val) • v := by
                  rw [hv_e1, hv_e2, smul_zero, add_zero, map_mul] }
    have hf_inj : Function.Injective f := by
      intro s₁ s₂ h
      by_contra hne
      have hdiff : s₁.val - s₂.val ≠ 0 := fun hd => hne (S1.ext (sub_eq_zero.mp hd))
      have h0 : algMap (s₁.val - s₂.val) • v = 0 := by
        rw [map_sub, sub_smul, sub_eq_zero]
        exact h
      have hv0 : v = 0 := by
        calc v = (1 : R8) • v := (one_smul _ _).symm
          _ = (algMap (s₁.val - s₂.val)⁻¹ * algMap (s₁.val - s₂.val)) • v := by
              rw [← map_mul, inv_mul_cancel₀ hdiff, map_one]
          _ = algMap (s₁.val - s₂.val)⁻¹ • (algMap (s₁.val - s₂.val) • v) := mul_smul _ _ _
          _ = 0 := by rw [h0, smul_zero]
      exact hv1 hv0
    have hf_surj : Function.Surjective f := by
      rcases hS.eq_bot_or_eq_top (LinearMap.range f) with hbot | htop
      · exfalso
        have hmem : v ∈ LinearMap.range f := ⟨⟨1⟩, by dsimp [f]; rw [map_one, one_smul]⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact hv1 hmem
      · intro m
        have hmem : m ∈ LinearMap.range f := by rw [htop]; trivial
        exact hmem
    exact isReflexive_of_equiv (LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm isReflexive_S1
  · let v : M := E₂ • m₀
    have hv_e1 : E₁ • v = 0 := by dsimp [v]; rw [← mul_smul, E₁_mul_E₂, zero_smul]
    have hv_e2 : E₂ • v = v := by dsimp [v]; rw [← mul_smul, E₂_mul_E₂]
    let f : S2 →ₗ[R8] M :=
      { toFun := fun s => algMap s.val • v
        map_add' := fun s₁ s₂ => by
          change algMap (s₁.val + s₂.val) • v = algMap s₁.val • v + algMap s₂.val • v
          rw [map_add, add_smul]
        map_smul' := fun a s => by
          obtain ⟨r, hr, ha⟩ := decomp_rad a
          have hc1 : algMap a.e₁ * E₁ * algMap s.val = algMap a.e₁ * algMap s.val * E₁ := by
            apply R8.ext <;> dsimp [algMap, E₁, R8.mul_def] <;> ring
          have hc2 : algMap a.e₂ * E₂ * algMap s.val = algMap a.e₂ * algMap s.val * E₂ := by
            apply R8.ext <;> dsimp [algMap, E₂, R8.mul_def] <;> ring
          symm
          calc a • (algMap s.val • v)
              = (algMap a.e₁ * E₁ + algMap a.e₂ * E₂ + r) • (algMap s.val • v) := by rw [← ha]
            _ = (algMap a.e₁ * E₁) • (algMap s.val • v) +
                (algMap a.e₂ * E₂) • (algMap s.val • v) + r • (algMap s.val • v) := by
                  rw [add_smul, add_smul]
            _ = (algMap a.e₁ * E₁ * algMap s.val) • v +
                (algMap a.e₂ * E₂ * algMap s.val) • v := by
                  rw [hrad r hr, add_zero,
                    ← mul_smul (algMap a.e₁ * E₁) (algMap s.val) v,
                    ← mul_smul (algMap a.e₂ * E₂) (algMap s.val) v]
            _ = (algMap a.e₁ * algMap s.val) • (E₁ • v) +
                (algMap a.e₂ * algMap s.val) • (E₂ • v) := by
                  rw [hc1, hc2,
                    mul_smul (algMap a.e₁ * algMap s.val) E₁ v,
                    mul_smul (algMap a.e₂ * algMap s.val) E₂ v]
            _ = algMap (a.e₂ * s.val) • v := by
                  rw [hv_e1, hv_e2, smul_zero, zero_add, map_mul] }
    have hf_inj : Function.Injective f := by
      intro s₁ s₂ h
      by_contra hne
      have hdiff : s₁.val - s₂.val ≠ 0 := fun hd => hne (S2.ext (sub_eq_zero.mp hd))
      have h0 : algMap (s₁.val - s₂.val) • v = 0 := by
        rw [map_sub, sub_smul, sub_eq_zero]
        exact h
      have hv0 : v = 0 := by
        calc v = (1 : R8) • v := (one_smul _ _).symm
          _ = (algMap (s₁.val - s₂.val)⁻¹ * algMap (s₁.val - s₂.val)) • v := by
              rw [← map_mul, inv_mul_cancel₀ hdiff, map_one]
          _ = algMap (s₁.val - s₂.val)⁻¹ • (algMap (s₁.val - s₂.val) • v) := mul_smul _ _ _
          _ = 0 := by rw [h0, smul_zero]
      exact hv2 hv0
    have hf_surj : Function.Surjective f := by
      rcases hS.eq_bot_or_eq_top (LinearMap.range f) with hbot | htop
      · exfalso
        have hmem : v ∈ LinearMap.range f := ⟨⟨1⟩, by dsimp [f]; rw [map_one, one_smul]⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact hv2 hmem
      · intro m
        have hmem : m ∈ LinearMap.range f := by rw [htop]; trivial
        exact hmem
    exact isReflexive_of_equiv (LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm isReflexive_S2

/-! ### 8. `R8` is not left self-injective -/

private def idealCY : Submodule R8 R8 where
  carrier := {u : R8 | u.e₁ = 0 ∧ u.e₂ = 0 ∧ u.x = 0 ∧ u.y = 0 ∧ u.b = 0 ∧ u.c = 0 ∧ u.bx = 0}
  zero_mem' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  add_mem' {u v} hu hv := by
    rcases hu with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    rcases hv with ⟨k1, k2, k3, k4, k5, k6, k7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [R8.add_def] <;> linarith
  smul_mem' a u hu := by
    rcases hu with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [R8.mul_def] <;> simp [h1, h2, h3, h4, h5, h6, h7]

private def mapCY : idealCY →ₗ[R8] R8 where
  toFun u := u.1.cy • C
  map_add' u v := by apply R8.ext <;> dsimp [C, R8.smul_def, R8.add_def] <;> ring
  map_smul' a u := by
    rcases u.2 with ⟨_, h2, _, h4, _, _, _⟩
    apply R8.ext <;> dsimp [C, R8.smul_def, R8.mul_def] <;>
      simp only [h2, h4, mul_zero, add_zero, mul_one]

private lemma not_injective_R8 : ¬ Module.Injective R8 R8 := by
  intro hInj
  obtain ⟨h, hh⟩ := hInj.out idealCY.subtype idealCY.subtype_injective mapCY
  have hCY_mem : CY ∈ idealCY := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hEq : h CY = C := by
    have := hh ⟨CY, hCY_mem⟩
    simpa [mapCY, CY, C, R8.smul_def] using this
  have hMul : h CY = CY * h 1 := by
    have := map_smul h CY (1 : R8)
    simpa using this
  have hc := congrArg R8.c (hMul.symm.trans hEq)
  dsimp [CY, C, R8.mul_def] at hc
  norm_num at hc

theorem main_false : ¬ (type_of% @OMA.S_mo_289052.main) := by
  intro h
  exact not_injective_R8 (h ℚ R8 every_simple_reflexive)

end OMA.P_mo_289052

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289052.main) :=
  OMA.P_mo_289052.main_false
