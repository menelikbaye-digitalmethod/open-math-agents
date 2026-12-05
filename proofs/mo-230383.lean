import OMAStatements.S_mo_230383

/-!
Proof of `OMA.S_mo_230383.main` (MathOverflow 230383):
1. Connectedness counterexample: `AddMonoidAlgebra k (ZMod 2)` is a 2-dimensional cocommutative
   Hopf algebra over any field `k` of characteristic `0` with trivial primitives (`Subsingleton`),
   so it cannot be isomorphic as a `k`-algebra to `UniversalEnvelopingAlgebra k (PrimitiveLie k H)`.
2. Non-connected graded tensor algebra primitives: over any field `k` of characteristic `0` and
   any `ℕ`-graded homogeneous basis `(I, d : I → ℕ)` (allowing `d a = 0`), the canonical evaluation
   map `ι : GradedFreeLieAlgebra k I d →ₗ[k] GradedPrimitives k I d` and normalized graded Dynkin
   projection `π : GradedPrimitives k I d →ₗ[k] GradedFreeLieAlgebra k I d` are mutually inverse
   `ℕ`-graded Lie algebra isomorphisms (proved via the graded Dynkin operator `μ ∘ (S ⊗ D) ∘ Δ`
   and the Specht-Wever right-adjoint identity `ρ(ι(z)) = len(z) • z`).
-/

namespace OMA.P_mo_230383

open TensorProduct OMA.S_mo_230383

/-! ### Part 1: Counterexample `AddMonoidAlgebra k (ZMod 2)` -/

private lemma q1_cocommutative (k : Type) [Field k] :
    IsCocommutative k (AddMonoidAlgebra k (ZMod 2)) := by
  unfold IsCocommutative
  apply LinearMap.ext
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
      simp only [LinearMap.comp_apply, map_add] at ha hb ⊢
      rw [ha, hb]
  | single g c =>
      simp [AddMonoidAlgebra.comul_single]

private lemma q1_finrank (k : Type) [Field k] :
    Module.finrank k (AddMonoidAlgebra k (ZMod 2)) = 2 := by
  let e : AddMonoidAlgebra k (ZMod 2) ≃ₗ[k] (ZMod 2 → k) :=
    (AddMonoidAlgebra.coeffLinearEquiv k).trans (Finsupp.linearEquivFunOnFinite k k (ZMod 2))
  rw [e.finrank_eq, Module.finrank_pi, ZMod.card]

private lemma q1_primitives_subsingleton (k : Type) [Field k] [CharZero k] :
    Subsingleton (PrimitiveLie k (AddMonoidAlgebra k (ZMod 2))) := by
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext ?_⟩
  suffices hzero : ∀ z : AddMonoidAlgebra k (ZMod 2),
      Coalgebra.comul (R := k) z = z ⊗ₜ[k] 1 + 1 ⊗ₜ[k] z → z = 0 by
    have hxy : Coalgebra.comul (R := k) (x - y) = (x - y) ⊗ₜ[k] 1 + 1 ⊗ₜ[k] (x - y) := by
      have hx' : Coalgebra.comul (R := k) x = x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x := hx
      have hy' : Coalgebra.comul (R := k) y = y ⊗ₜ[k] 1 + 1 ⊗ₜ[k] y := hy
      rw [map_sub, hx', hy', sub_tmul, tmul_sub]
      abel
    exact sub_eq_zero.mp (hzero (x - y) hxy)
  intro z hz
  let ev (g : ZMod 2) : AddMonoidAlgebra k (ZMod 2) →ₗ[k] k :=
    (Finsupp.lapply g).comp (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap
  have hev_single : ∀ g₁ g₂ : ZMod 2, ∀ c : k,
      ev g₁ (AddMonoidAlgebra.single g₂ c) = if g₂ = g₁ then c else 0 := by
    intro g₁ g₂ c
    simp [ev, Finsupp.single_apply]
  let pairEv (g₁ g₂ : ZMod 2) :
      (AddMonoidAlgebra k (ZMod 2) ⊗[k] AddMonoidAlgebra k (ZMod 2)) →ₗ[k] k :=
    TensorProduct.lift (LinearMap.compr₂ (LinearMap.mul k k) LinearMap.id |>.compl₁₂ (ev g₁) (ev g₂))
  have hpair_tmul : ∀ g₁ g₂ : ZMod 2, ∀ a b : AddMonoidAlgebra k (ZMod 2),
      pairEv g₁ g₂ (a ⊗ₜ[k] b) = ev g₁ a * ev g₂ b := by
    intro g₁ g₂ a b
    simp [pairEv]
  have hpair_comul : ∀ g₁ g₂ : ZMod 2, ∀ w : AddMonoidAlgebra k (ZMod 2),
      pairEv g₁ g₂ (Coalgebra.comul (R := k) w) = if g₁ = g₂ then ev g₁ w else 0 := by
    intro g₁ g₂ w
    induction w using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
        rw [map_add, map_add, ha, hb, map_add]
        split_ifs <;> ring
    | single g c =>
        rw [AddMonoidAlgebra.comul_single]
        change pairEv g₁ g₂ (AddMonoidAlgebra.single g (1 : k) ⊗ₜ[k] AddMonoidAlgebra.single g c) = _
        rw [hpair_tmul, hev_single, hev_single, hev_single]
        by_cases h12 : g₁ = g₂
        · subst h12
          by_cases h1 : g = g₁ <;> simp [h1]
        · by_cases h1 : g = g₁ <;> simp [h1, h12]
  have h00 := congrArg (pairEv 0 0) hz
  have h10 := congrArg (pairEv 1 0) hz
  rw [hpair_comul, map_add, hpair_tmul, hpair_tmul] at h00 h10
  have hev1 : ∀ g : ZMod 2, ev g (1 : AddMonoidAlgebra k (ZMod 2)) = if g = 0 then 1 else 0 := by
    intro g
    rw [AddMonoidAlgebra.one_def, hev_single]
    by_cases hg : g = 0 <;> simp [hg, eq_comm]
  simp only [↓reduceIte, hev1, mul_one, one_mul] at h00
  have h1ne0 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [h1ne0, ↓reduceIte, hev1, mul_one, zero_mul, add_zero] at h10
  have hz0 : z.coeff 0 = 0 := by
    change ev 0 z = 0
    have : ev 0 z + ev 0 z = ev 0 z := h00.symm
    have hadd : ev 0 z = 0 := by
      have := congrArg (fun t => t - ev 0 z) this
      simpa using this
    exact hadd
  have hz1 : z.coeff 1 = 0 := by
    change ev 1 z = 0
    exact h10.symm
  ext g
  fin_cases g
  · exact hz0
  · exact hz1

private lemma q1_not_iso_UEA (k : Type) [Field k] [CharZero k] :
    IsEmpty (AddMonoidAlgebra k (ZMod 2) ≃ₐ[k]
      UniversalEnvelopingAlgebra k (PrimitiveLie k (AddMonoidAlgebra k (ZMod 2)))) := by
  have : Subsingleton (PrimitiveLie k (AddMonoidAlgebra k (ZMod 2))) :=
    q1_primitives_subsingleton k
  let : LieRing k := LieRing.ofAssociativeRing
  let f : UniversalEnvelopingAlgebra k (PrimitiveLie k (AddMonoidAlgebra k (ZMod 2))) →ₐ[k] k :=
    UniversalEnvelopingAlgebra.lift k (0 : PrimitiveLie k (AddMonoidAlgebra k (ZMod 2)) →ₗ⁅k⁆ k)
  let g : k →ₐ[k] UniversalEnvelopingAlgebra k (PrimitiveLie k (AddMonoidAlgebra k (ZMod 2))) :=
    Algebra.ofId k _
  have hfg : f.comp g = AlgHom.id k k := by
    apply AlgHom.ext
    intro c
    simp [f, g]
  have hgf : g.comp f = AlgHom.id k _ := by
    let : LieRing (UniversalEnvelopingAlgebra k (PrimitiveLie k (AddMonoidAlgebra k (ZMod 2)))) :=
      LieRing.ofAssociativeRing
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    have hx : x = 0 := Subsingleton.elim x 0
    subst hx
    simp [f, g]
  let eUEA : UniversalEnvelopingAlgebra k (PrimitiveLie k (AddMonoidAlgebra k (ZMod 2))) ≃ₐ[k] k :=
    AlgEquiv.ofAlgHom f g hfg hgf
  have hfin_uea :
      Module.finrank k (UniversalEnvelopingAlgebra k (PrimitiveLie k (AddMonoidAlgebra k (ZMod 2)))) = 1 := by
    rw [eUEA.toLinearEquiv.finrank_eq, Module.finrank_self]
  refine ⟨fun e => ?_⟩
  have h2 := q1_finrank k
  rw [e.toLinearEquiv.finrank_eq, hfin_uea] at h2
  omega

/-! ### Part 2: Koszul signs, `tensorLift`, and graded Hopf structure on `T(V)` -/

section Part2

variable {k I : Type} [CommRing k]

private lemma tensorLift_single {M : Type} [AddCommGroup M] [Module k M]
    (f : FreeMonoid I → M) (w : FreeMonoid I) (c : k) :
    tensorLift f (MonoidAlgebra.single w c) = c • f w := by
  simp [tensorLift]

private lemma tensorLift_single_one {M : Type} [AddCommGroup M] [Module k M]
    (f : FreeMonoid I → M) (w : FreeMonoid I) :
    tensorLift f (MonoidAlgebra.single w (1 : k)) = f w := by
  simp [tensorLift_single]

private lemma wordDeg_one (d : I → ℕ) : wordDeg d (1 : FreeMonoid I) = 0 := by
  simp [wordDeg]

private lemma wordDeg_of (d : I → ℕ) (a : I) : wordDeg d (FreeMonoid.of a) = d a := by
  simp [wordDeg]

private lemma wordDeg_mul (d : I → ℕ) (u v : FreeMonoid I) :
    wordDeg d (u * v) = wordDeg d u + wordDeg d v := by
  simp [wordDeg, FreeMonoid.toList_mul]

private lemma koszulSign_symm (p q : ℕ) : koszulSign k p q = koszulSign k q p := by
  simp [koszulSign, mul_comm]

private lemma koszulSign_zero_left (q : ℕ) : koszulSign k 0 q = 1 := by
  simp [koszulSign]

private lemma koszulSign_zero_right (p : ℕ) : koszulSign k p 0 = 1 := by
  simp [koszulSign]

private lemma koszulSign_add_left (p₁ p₂ q : ℕ) :
    koszulSign k (p₁ + p₂) q = koszulSign k p₁ q * koszulSign k p₂ q := by
  simp [koszulSign, add_mul, pow_add]

private lemma koszulSign_add_right (p q₁ q₂ : ℕ) :
    koszulSign k p (q₁ + q₂) = koszulSign k p q₁ * koszulSign k p q₂ := by
  simp [koszulSign, mul_add, pow_add]

private lemma koszulSign_mul_self (p q : ℕ) :
    koszulSign k p q * koszulSign k p q = 1 := by
  unfold koszulSign
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma gradedTensorMul_tmul_single (d : I → ℕ) (u₁ v₁ u₂ v₂ : FreeMonoid I) :
    gradedTensorMul k I d
        (MonoidAlgebra.single u₁ (1 : k) ⊗ₜ[k] MonoidAlgebra.single v₁ (1 : k))
        (MonoidAlgebra.single u₂ (1 : k) ⊗ₜ[k] MonoidAlgebra.single v₂ (1 : k)) =
      koszulSign k (wordDeg d v₁) (wordDeg d u₂) •
        (MonoidAlgebra.single (u₁ * u₂) (1 : k) ⊗ₜ[k] MonoidAlgebra.single (v₁ * v₂) (1 : k)) := by
  simp [gradedTensorMul, tensorLift_single_one]

private lemma gradedTensorMul_assoc (d : I → ℕ)
    (x y z : GradedTensor k I ⊗[k] GradedTensor k I) :
    gradedTensorMul k I d (gradedTensorMul k I d x y) z =
      gradedTensorMul k I d x (gradedTensorMul k I d y z) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  | tmul a₁ b₁ =>
    induction a₁ using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp [add_tmul, map_add, hp, hq]
    | single u₁ c₁ =>
      induction b₁ using MonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq => simp [tmul_add, map_add, hp, hq]
      | single v₁ d₁ =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y₁ y₂ hy₁ hy₂ => simp [map_add, hy₁, hy₂]
        | tmul a₂ b₂ =>
          induction a₂ using MonoidAlgebra.induction_linear with
          | zero => simp
          | add p q hp hq => simp [add_tmul, map_add, hp, hq]
          | single u₂ c₂ =>
            induction b₂ using MonoidAlgebra.induction_linear with
            | zero => simp
            | add p q hp hq => simp [tmul_add, map_add, hp, hq]
            | single v₂ d₂ =>
              induction z using TensorProduct.induction_on with
              | zero => simp
              | add z₁ z₂ hz₁ hz₂ => simp [map_add, hz₁, hz₂]
              | tmul a₃ b₃ =>
                induction a₃ using MonoidAlgebra.induction_linear with
                | zero => simp
                | add p q hp hq => simp [add_tmul, map_add, hp, hq]
                | single u₃ c₃ =>
                  induction b₃ using MonoidAlgebra.induction_linear with
                  | zero => simp
                  | add p q hp hq => simp [tmul_add, map_add, hp, hq]
                  | single v₃ d₃ =>
                    have h1 : ∀ (w : FreeMonoid I) (c : k), MonoidAlgebra.single w c = c • MonoidAlgebra.single w (1 : k) := by
                      intro w c; simp [MonoidAlgebra.smul_single]
                    rw [h1 u₁ c₁, h1 v₁ d₁, h1 u₂ c₂, h1 v₂ d₂, h1 u₃ c₃, h1 v₃ d₃]
                    simp only [← smul_tmul', tmul_smul, map_smul, LinearMap.smul_apply,
                      gradedTensorMul_tmul_single, smul_smul, mul_assoc,
                      wordDeg_mul, koszulSign_add_left, koszulSign_add_right]
                    congr 1
                    ring

private lemma gradedTensorMul_one_left (d : I → ℕ)
    (x : GradedTensor k I ⊗[k] GradedTensor k I) :
    gradedTensorMul k I d ((1 : GradedTensor k I) ⊗ₜ[k] (1 : GradedTensor k I)) x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  | tmul a b =>
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp [add_tmul, map_add, hp, hq]
    | single u c =>
      induction b using MonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq => simp [tmul_add, map_add, hp, hq]
      | single v e =>
        have h1 : ∀ (w : FreeMonoid I) (r : k), MonoidAlgebra.single w r = r • MonoidAlgebra.single w (1 : k) := by
          intro w r; simp [MonoidAlgebra.smul_single]
        rw [MonoidAlgebra.one_def, h1 u c, h1 v e, ← smul_tmul', tmul_smul]
        simp [gradedTensorMul_tmul_single, wordDeg_one, koszulSign_zero_left]

private lemma gradedComulWord_append (d : I → ℕ) (u v : List I) :
    gradedComulWord k I d (u ++ v) =
      gradedTensorMul k I d (gradedComulWord k I d u) (gradedComulWord k I d v) := by
  induction u with
  | nil =>
      simp only [List.nil_append, gradedComulWord]
      exact (gradedTensorMul_one_left d _).symm
  | cons a u ih =>
      simp only [List.cons_append, gradedComulWord, ih, gradedTensorMul_assoc]

private lemma gradedComul_single (d : I → ℕ) (w : FreeMonoid I) :
    gradedComul k I d (MonoidAlgebra.single w (1 : k)) =
      gradedComulWord k I d (FreeMonoid.toList w) := by
  simp [gradedComul, tensorLift_single_one]

private lemma gradedComul_mul (d : I → ℕ) (x y : GradedTensor k I) :
    gradedComul k I d (x * y) =
      gradedTensorMul k I d (gradedComul k I d x) (gradedComul k I d y) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [add_mul, map_add, ha, hb]
  | single u c =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [mul_add, map_add, ha, hb]
    | single v e =>
      have h1 : ∀ (w : FreeMonoid I) (r : k), MonoidAlgebra.single w r = r • MonoidAlgebra.single w (1 : k) := by
        intro w r; simp [MonoidAlgebra.smul_single]
      rw [MonoidAlgebra.single_mul_single, h1 (u * v) (c * e), h1 u c, h1 v e]
      simp only [map_smul, LinearMap.smul_apply, gradedComul_single, FreeMonoid.toList_mul,
        gradedComulWord_append, smul_smul, mul_comm c e]

private lemma gradedComul_one (d : I → ℕ) :
    gradedComul k I d (1 : GradedTensor k I) = (1 : GradedTensor k I) ⊗ₜ[k] 1 := by
  conv_lhs => rw [MonoidAlgebra.one_def]
  rw [gradedComul_single]
  simp [gradedComulWord]

private lemma gradedComul_of (d : I → ℕ) (a : I) :
    gradedComul k I d (MonoidAlgebra.single (FreeMonoid.of a) (1 : k)) =
      MonoidAlgebra.single (FreeMonoid.of a) (1 : k) ⊗ₜ[k] 1 +
        1 ⊗ₜ[k] MonoidAlgebra.single (FreeMonoid.of a) (1 : k) := by
  rw [gradedComul_single]
  simp only [FreeMonoid.toList_of, gradedComulWord]
  rw [MonoidAlgebra.one_def]
  simp [map_add, gradedTensorMul_tmul_single, wordDeg_one, koszulSign_zero_right]

private lemma gradedBracket_single (d : I → ℕ) (u v : FreeMonoid I) :
    gradedBracket k I d (MonoidAlgebra.single u (1 : k)) (MonoidAlgebra.single v (1 : k)) =
      MonoidAlgebra.single (u * v) (1 : k) -
        koszulSign k (wordDeg d u) (wordDeg d v) • MonoidAlgebra.single (v * u) (1 : k) := by
  simp [gradedBracket, tensorLift_single_one]

private lemma gradedBracket_of_mem_degPiece (d : I → ℕ) {p q : ℕ} {x y : GradedTensor k I}
    (hx : x ∈ tensorDegPiece k I d p) (hy : y ∈ tensorDegPiece k I d q) :
    gradedBracket k I d x y = x * y - koszulSign k p q • (y * x) := by
  refine Submodule.span_induction (p := fun x _ =>
      gradedBracket k I d x y = x * y - koszulSign k p q • (y * x)) ?_ (by simp)
    (fun a b _ _ ha hb => by simp [map_add, add_mul, mul_add, ha, hb, smul_add]; abel)
    (fun c a _ ha => by
      simp only [map_smul, LinearMap.smul_apply, ha, smul_sub, smul_mul_assoc, mul_smul_comm]
      rw [smul_comm c (koszulSign k p q)]) hx
  rintro _ ⟨u, rfl, rfl⟩
  refine Submodule.span_induction (p := fun y _ =>
      gradedBracket k I d (MonoidAlgebra.single u (1 : k)) y =
        MonoidAlgebra.single u (1 : k) * y - koszulSign k (wordDeg d u) q • (y * MonoidAlgebra.single u (1 : k)))
    ?_ (by simp)
    (fun a b _ _ ha hb => by simp [map_add, mul_add, add_mul, ha, hb, smul_add]; abel)
    (fun c a _ ha => by
      simp only [map_smul, ha, smul_sub, smul_mul_assoc, mul_smul_comm]
      rw [smul_comm c (koszulSign k (wordDeg d u) q)]) hy
  rintro _ ⟨v, rfl, rfl⟩
  simp [gradedBracket_single, MonoidAlgebra.single_mul_single]

private lemma gradedTensorMul_of_mem_degPiece (d : I → ℕ) {p q : ℕ} {x y : GradedTensor k I}
    (hx : x ∈ tensorDegPiece k I d p) (hy : y ∈ tensorDegPiece k I d q) :
    gradedTensorMul k I d
      (x ⊗ₜ[k] (1 : GradedTensor k I) + (1 : GradedTensor k I) ⊗ₜ[k] x)
      (y ⊗ₜ[k] (1 : GradedTensor k I) + (1 : GradedTensor k I) ⊗ₜ[k] y) =
    (x * y) ⊗ₜ[k] 1 + x ⊗ₜ[k] y + koszulSign k p q • (y ⊗ₜ[k] x) + 1 ⊗ₜ[k] (x * y) := by
  refine Submodule.span_induction (p := fun x _ =>
      gradedTensorMul k I d (x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x) (y ⊗ₜ[k] 1 + 1 ⊗ₜ[k] y) =
        (x * y) ⊗ₜ[k] 1 + x ⊗ₜ[k] y + koszulSign k p q • (y ⊗ₜ[k] x) + 1 ⊗ₜ[k] (x * y))
    ?_ (by simp)
    (fun a b _ _ ha hb => by
      have h1 : (a + b) ⊗ₜ[k] (1 : GradedTensor k I) + 1 ⊗ₜ[k] (a + b) =
          (a ⊗ₜ[k] 1 + 1 ⊗ₜ[k] a) + (b ⊗ₜ[k] 1 + 1 ⊗ₜ[k] b) := by
        simp only [add_tmul, tmul_add]; abel
      rw [h1, map_add (gradedTensorMul k I d), LinearMap.add_apply, ha, hb]
      simp only [add_mul, add_tmul, tmul_add, smul_add]
      abel)
    (fun c a _ ha => by
      have h1 : (c • a) ⊗ₜ[k] (1 : GradedTensor k I) + 1 ⊗ₜ[k] (c • a) =
          c • (a ⊗ₜ[k] 1 + 1 ⊗ₜ[k] a) := by
        simp only [smul_add, smul_tmul', tmul_smul]
      rw [h1, map_smul, LinearMap.smul_apply, ha]
      simp only [smul_mul_assoc, smul_add, smul_tmul', tmul_smul]
      rw [smul_comm c (koszulSign k p q)]) hx
  rintro _ ⟨u, rfl, rfl⟩
  refine Submodule.span_induction (p := fun y _ =>
      gradedTensorMul k I d (MonoidAlgebra.single u (1 : k) ⊗ₜ[k] 1 + 1 ⊗ₜ[k] MonoidAlgebra.single u (1 : k))
        (y ⊗ₜ[k] 1 + 1 ⊗ₜ[k] y) =
        (MonoidAlgebra.single u (1 : k) * y) ⊗ₜ[k] 1 + MonoidAlgebra.single u (1 : k) ⊗ₜ[k] y +
          koszulSign k (wordDeg d u) q • (y ⊗ₜ[k] MonoidAlgebra.single u (1 : k)) +
          1 ⊗ₜ[k] (MonoidAlgebra.single u (1 : k) * y))
    ?_ (by simp)
    (fun a b _ _ ha hb => by
      have h1 : (a + b) ⊗ₜ[k] (1 : GradedTensor k I) + 1 ⊗ₜ[k] (a + b) =
          (a ⊗ₜ[k] 1 + 1 ⊗ₜ[k] a) + (b ⊗ₜ[k] 1 + 1 ⊗ₜ[k] b) := by
        simp only [add_tmul, tmul_add]; abel
      rw [h1, map_add, ha, hb]
      simp only [mul_add, add_tmul, tmul_add, smul_add]
      abel)
    (fun c a _ ha => by
      have h1 : (c • a) ⊗ₜ[k] (1 : GradedTensor k I) + 1 ⊗ₜ[k] (c • a) =
          c • (a ⊗ₜ[k] 1 + 1 ⊗ₜ[k] a) := by
        simp only [smul_add, smul_tmul', tmul_smul]
      rw [h1, map_smul, ha]
      simp only [mul_smul_comm, smul_add, smul_tmul', tmul_smul]
      rw [smul_comm c (koszulSign k (wordDeg d u) q)]) hy
  rintro _ ⟨v, rfl, rfl⟩
  rw [MonoidAlgebra.one_def]
  simp only [map_add, LinearMap.add_apply, gradedTensorMul_tmul_single, wordDeg_one,
    koszulSign_zero_left, koszulSign_zero_right, one_smul, mul_one, one_mul,
    MonoidAlgebra.single_mul_single]
  abel

private lemma mem_gradedPrimitives_iff (d : I → ℕ) (x : GradedTensor k I) :
    x ∈ GradedPrimitives k I d ↔
      gradedComul k I d x = x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x := by
  simp only [GradedPrimitives, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply]
  constructor
  · intro h
    have h1 : gradedComul k I d x - x ⊗ₜ[k] 1 = 1 ⊗ₜ[k] x := sub_eq_zero.mp h
    exact eq_add_of_sub_eq' h1
  · intro h
    rw [h]
    abel

private lemma gradedBracket_mem_primitives_of_homogeneous (d : I → ℕ) {p q : ℕ}
    {x y : GradedTensor k I}
    (hxp : x ∈ tensorDegPiece k I d p) (hyq : y ∈ tensorDegPiece k I d q)
    (hx : x ∈ GradedPrimitives k I d) (hy : y ∈ GradedPrimitives k I d) :
    gradedBracket k I d x y ∈ GradedPrimitives k I d := by
  rw [mem_gradedPrimitives_iff] at hx hy ⊢
  rw [gradedBracket_of_mem_degPiece d hxp hyq, map_sub, map_smul, gradedComul_mul,
    gradedComul_mul, hx, hy, gradedTensorMul_of_mem_degPiece d hxp hyq,
    gradedTensorMul_of_mem_degPiece d hyq hxp]
  simp only [smul_add, smul_smul, koszulSign_symm q p, koszulSign_mul_self, one_smul,
    sub_tmul, tmul_sub, smul_tmul', tmul_smul]
  abel

private lemma mul_mem_tensorDegPiece (d : I → ℕ) {p q : ℕ} {x y : GradedTensor k I}
    (hx : x ∈ tensorDegPiece k I d p) (hy : y ∈ tensorDegPiece k I d q) :
    x * y ∈ tensorDegPiece k I d (p + q) := by
  refine Submodule.span_induction (p := fun x _ => x * y ∈ tensorDegPiece k I d (p + q))
    ?_ (by simp)
    (fun a b _ _ ha hb => by rw [add_mul]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha) hx
  rintro _ ⟨u, rfl, rfl⟩
  refine Submodule.span_induction (p := fun y _ =>
      MonoidAlgebra.single u (1 : k) * y ∈ tensorDegPiece k I d (wordDeg d u + q))
    ?_ (by simp)
    (fun a b _ _ ha hb => by rw [mul_add]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) hy
  rintro _ ⟨v, rfl, rfl⟩
  rw [MonoidAlgebra.single_mul_single, mul_one]
  exact Submodule.subset_span ⟨u * v, wordDeg_mul d u v, rfl⟩

private lemma gradedBracket_mem_tensorDegPiece (d : I → ℕ) {p q : ℕ} {x y : GradedTensor k I}
    (hx : x ∈ tensorDegPiece k I d p) (hy : y ∈ tensorDegPiece k I d q) :
    gradedBracket k I d x y ∈ tensorDegPiece k I d (p + q) := by
  rw [gradedBracket_of_mem_degPiece d hx hy]
  refine Submodule.sub_mem _ (mul_mem_tensorDegPiece d hx hy) ?_
  have h1 := mul_mem_tensorDegPiece d hy hx
  rw [add_comm] at h1
  exact Submodule.smul_mem _ _ h1

/-! ### Graded antipode, word-length derivation, and graded Dynkin operator -/

private noncomputable def antipodeWord (d : I → ℕ) : List I → GradedTensor k I
  | [] => 1
  | a :: w =>
      -koszulSign k (d a) (wordDeg d (FreeMonoid.ofList w)) •
        (antipodeWord d w * MonoidAlgebra.single (FreeMonoid.of a) (1 : k))

private noncomputable def gradedAntipode (d : I → ℕ) :
    GradedTensor k I →ₗ[k] GradedTensor k I :=
  tensorLift fun w => antipodeWord (k := k) d (FreeMonoid.toList w)

private lemma gradedAntipode_single (d : I → ℕ) (w : FreeMonoid I) :
    gradedAntipode (k := k) d (MonoidAlgebra.single w (1 : k)) =
      antipodeWord (k := k) d (FreeMonoid.toList w) := by
  simp [gradedAntipode, tensorLift_single_one]

private lemma antipodeWord_append (d : I → ℕ) (u v : List I) :
    antipodeWord (k := k) d (u ++ v) =
      koszulSign k (wordDeg d (FreeMonoid.ofList u)) (wordDeg d (FreeMonoid.ofList v)) •
        (antipodeWord (k := k) d v * antipodeWord (k := k) d u) := by
  induction u with
  | nil =>
      simp [antipodeWord, wordDeg, koszulSign_zero_left]
  | cons a u ih =>
      simp only [List.cons_append, antipodeWord, ih, neg_smul, mul_neg, neg_mul, smul_neg,
        smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      have hdeg1 : wordDeg d (FreeMonoid.ofList (u ++ v)) =
          wordDeg d (FreeMonoid.ofList u) + wordDeg d (FreeMonoid.ofList v) := by
        simp [wordDeg]
      have hdeg2 : wordDeg d (FreeMonoid.ofList (a :: u)) =
          d a + wordDeg d (FreeMonoid.ofList u) := by
        simp [wordDeg]
      rw [hdeg1, hdeg2, koszulSign_add_right, koszulSign_add_left]
      congr 2
      ring

private lemma gradedAntipode_mul_single (d : I → ℕ) (u v : FreeMonoid I) :
    gradedAntipode (k := k) d (MonoidAlgebra.single (u * v) (1 : k)) =
      koszulSign k (wordDeg d u) (wordDeg d v) •
        (gradedAntipode (k := k) d (MonoidAlgebra.single v (1 : k)) *
          gradedAntipode (k := k) d (MonoidAlgebra.single u (1 : k))) := by
  simp only [gradedAntipode_single, FreeMonoid.toList_mul]
  have h := antipodeWord_append (k := k) d (FreeMonoid.toList u) (FreeMonoid.toList v)
  simpa using h

private noncomputable def lenDeriv : GradedTensor k I →ₗ[k] GradedTensor k I :=
  tensorLift fun w => ((FreeMonoid.toList w).length : k) • MonoidAlgebra.single w (1 : k)

private lemma lenDeriv_single (w : FreeMonoid I) :
    lenDeriv (k := k) (MonoidAlgebra.single w (1 : k)) =
      ((FreeMonoid.toList w).length : k) • MonoidAlgebra.single w (1 : k) := by
  simp [lenDeriv, tensorLift_single_one]

private lemma lenDeriv_one : lenDeriv (k := k) (1 : GradedTensor k I) = 0 := by
  rw [MonoidAlgebra.one_def, lenDeriv_single]
  simp

private noncomputable def mulTensor :
    (GradedTensor k I ⊗[k] GradedTensor k I) →ₗ[k] GradedTensor k I :=
  TensorProduct.lift (LinearMap.mul k (GradedTensor k I))

private lemma mulTensor_tmul (x y : GradedTensor k I) :
    mulTensor (k := k) (x ⊗ₜ[k] y) = x * y := by
  simp [mulTensor]

private noncomputable def dynkin (d : I → ℕ) : GradedTensor k I →ₗ[k] GradedTensor k I :=
  (mulTensor (k := k)).comp
    ((TensorProduct.map (gradedAntipode (k := k) d) (lenDeriv (k := k))).comp
      (gradedComul k I d))

private noncomputable def antipodeConv (d : I → ℕ) : GradedTensor k I →ₗ[k] GradedTensor k I :=
  (mulTensor (k := k)).comp
    ((TensorProduct.map (gradedAntipode (k := k) d) LinearMap.id).comp
      (gradedComul k I d))

private lemma antipodeConv_cons (d : I → ℕ) (a : I) (u : List I) :
    mulTensor (k := k)
      (TensorProduct.map (gradedAntipode (k := k) d) LinearMap.id
        (gradedComulWord k I d (a :: u))) = 0 := by
  simp only [gradedComulWord]
  generalize gradedComulWord k I d u = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, map_add, hz₁, hz₂, add_zero]
  | tmul p q =>
    induction p using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p₁ p₂ hp₁ hp₂ => rw [add_tmul, map_add, map_add, map_add, hp₁, hp₂, add_zero]
    | single w₁ c₁ =>
      induction q using MonoidAlgebra.induction_linear with
      | zero => simp
      | add q₁ q₂ hq₁ hq₂ => rw [tmul_add, map_add, map_add, map_add, hq₁, hq₂, add_zero]
      | single w₂ c₂ =>
        have h1 : ∀ (w : FreeMonoid I) (r : k), MonoidAlgebra.single w r = r • MonoidAlgebra.single w (1 : k) := by
          intro w r; simp [MonoidAlgebra.smul_single]
        rw [h1 w₁ c₁, h1 w₂ c₂, MonoidAlgebra.one_def, ← smul_tmul', tmul_smul]
        simp only [map_smul, map_add, LinearMap.add_apply,
          gradedTensorMul_tmul_single, wordDeg_one, wordDeg_of, koszulSign_zero_left,
          one_smul, one_mul, TensorProduct.map_tmul, LinearMap.id_apply,
          mulTensor_tmul, gradedAntipode_mul_single]
        have ha : gradedAntipode (k := k) d (MonoidAlgebra.single (FreeMonoid.of a) (1 : k)) =
            -MonoidAlgebra.single (FreeMonoid.of a) (1 : k) := by
          rw [gradedAntipode_single]
          simp [antipodeWord, wordDeg, koszulSign_zero_right]
        have hmul_aw : MonoidAlgebra.single (FreeMonoid.of a * w₂) (1 : k) =
            MonoidAlgebra.single (FreeMonoid.of a) (1 : k) * MonoidAlgebra.single w₂ (1 : k) := by
          rw [MonoidAlgebra.single_mul_single, mul_one]
        rw [ha, hmul_aw]
        simp only [mul_neg, smul_neg, neg_mul, smul_mul_assoc, mul_assoc]
        have hcancel :
            -(koszulSign k (d a) (wordDeg d w₁) •
              (gradedAntipode (k := k) d (MonoidAlgebra.single w₁ (1 : k)) *
                (MonoidAlgebra.single (FreeMonoid.of a) (1 : k) * MonoidAlgebra.single w₂ (1 : k)))) +
            koszulSign k (d a) (wordDeg d w₁) •
              (gradedAntipode (k := k) d (MonoidAlgebra.single w₁ (1 : k)) *
                (MonoidAlgebra.single (FreeMonoid.of a) (1 : k) * MonoidAlgebra.single w₂ (1 : k))) = 0 :=
          neg_add_cancel _
        rw [hcancel, smul_zero, smul_zero]

private lemma antipodeConv_ne_one (d : I → ℕ) {w : FreeMonoid I} (hw : w ≠ 1) :
    antipodeConv (k := k) d (MonoidAlgebra.single w (1 : k)) = 0 := by
  simp only [antipodeConv, LinearMap.comp_apply, gradedComul_single]
  cases h : FreeMonoid.toList w with
  | nil =>
      exfalso
      apply hw
      exact FreeMonoid.toList.injective (by simpa using h)
  | cons a u =>
      exact antipodeConv_cons d a u

/-- Submodule of `T ⊗ T` spanned by pairs `u ⊗ v` with `wordDeg d u + wordDeg d v = n`. -/
private noncomputable def tensorProdDegPiece (d : I → ℕ) (n : ℕ) :
    Submodule k (GradedTensor k I ⊗[k] GradedTensor k I) :=
  Submodule.span k {z | ∃ u v : FreeMonoid I,
    wordDeg d u + wordDeg d v = n ∧
      z = MonoidAlgebra.single u (1 : k) ⊗ₜ[k] MonoidAlgebra.single v (1 : k)}

private lemma gradedTensorMul_mem_tensorProdDegPiece (d : I → ℕ) {m n : ℕ}
    {x y : GradedTensor k I ⊗[k] GradedTensor k I}
    (hx : x ∈ tensorProdDegPiece (k := k) d m) (hy : y ∈ tensorProdDegPiece (k := k) d n) :
    gradedTensorMul k I d x y ∈ tensorProdDegPiece (k := k) d (m + n) := by
  refine Submodule.span_induction (p := fun x _ =>
      gradedTensorMul k I d x y ∈ tensorProdDegPiece (k := k) d (m + n)) ?_ (by simp)
    (fun a b _ _ ha hb => by rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha => by rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c ha) hx
  rintro _ ⟨u₁, v₁, h₁, rfl⟩
  refine Submodule.span_induction (p := fun y _ =>
      gradedTensorMul k I d (MonoidAlgebra.single u₁ (1 : k) ⊗ₜ[k] MonoidAlgebra.single v₁ (1 : k)) y ∈
        tensorProdDegPiece (k := k) d (m + n)) ?_ (by simp)
    (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hy
  rintro _ ⟨u₂, v₂, h₂, rfl⟩
  rw [gradedTensorMul_tmul_single]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨u₁ * u₂, v₁ * v₂, ?_, rfl⟩)
  rw [wordDeg_mul, wordDeg_mul]
  omega

private lemma gradedComulWord_mem_tensorProdDegPiece (d : I → ℕ) (w : List I) :
    gradedComulWord k I d w ∈
      tensorProdDegPiece (k := k) d (wordDeg d (FreeMonoid.ofList w)) := by
  induction w with
  | nil =>
      simp only [gradedComulWord, MonoidAlgebra.one_def]
      exact Submodule.subset_span ⟨1, 1, by simp [wordDeg], rfl⟩
  | cons a u ih =>
      simp only [gradedComulWord]
      have hgen : MonoidAlgebra.single (FreeMonoid.of a) (1 : k) ⊗ₜ[k] (1 : GradedTensor k I) +
          (1 : GradedTensor k I) ⊗ₜ[k] MonoidAlgebra.single (FreeMonoid.of a) (1 : k) ∈
            tensorProdDegPiece (k := k) d (d a) := by
        rw [MonoidAlgebra.one_def]
        refine Submodule.add_mem _
          (Submodule.subset_span ⟨FreeMonoid.of a, 1, by simp [wordDeg], rfl⟩)
          (Submodule.subset_span ⟨1, FreeMonoid.of a, by simp [wordDeg], rfl⟩)
      have hmul := gradedTensorMul_mem_tensorProdDegPiece d hgen ih
      have hdeg : wordDeg d (FreeMonoid.ofList (a :: u)) =
          d a + wordDeg d (FreeMonoid.ofList u) := by simp [wordDeg]
      rwa [hdeg]

private lemma antipodeWord_mem_tensorDegPiece (d : I → ℕ) (w : List I) :
    antipodeWord (k := k) d w ∈ tensorDegPiece k I d (wordDeg d (FreeMonoid.ofList w)) := by
  induction w with
  | nil =>
      simp only [antipodeWord, MonoidAlgebra.one_def]
      exact Submodule.subset_span ⟨1, by simp [wordDeg], rfl⟩
  | cons a u ih =>
      simp only [antipodeWord]
      have ha : MonoidAlgebra.single (FreeMonoid.of a) (1 : k) ∈ tensorDegPiece k I d (d a) :=
        Submodule.subset_span ⟨FreeMonoid.of a, wordDeg_of d a, rfl⟩
      have hmul := mul_mem_tensorDegPiece d ih ha
      have hdeg : wordDeg d (FreeMonoid.ofList (a :: u)) =
          wordDeg d (FreeMonoid.ofList u) + d a := by simp [wordDeg, add_comm]
      rw [hdeg]
      exact Submodule.smul_mem _ _ hmul

private lemma dynkin_single_mem_tensorDegPiece (d : I → ℕ) (w : FreeMonoid I) :
    dynkin (k := k) d (MonoidAlgebra.single w (1 : k)) ∈ tensorDegPiece k I d (wordDeg d w) := by
  simp only [dynkin, LinearMap.comp_apply, gradedComul_single]
  have hmem := gradedComulWord_mem_tensorProdDegPiece (k := k) d (FreeMonoid.toList w)
  have hdeg : wordDeg d (FreeMonoid.ofList (FreeMonoid.toList w)) = wordDeg d w := by simp
  rw [hdeg] at hmem
  refine Submodule.span_induction (p := fun z _ =>
      mulTensor (k := k) (TensorProduct.map (gradedAntipode (k := k) d) (lenDeriv (k := k)) z) ∈
        tensorDegPiece k I d (wordDeg d w)) ?_ (by simp)
    (fun a b _ _ ha hb => by simp only [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha => by simp only [map_smul]; exact Submodule.smul_mem _ c ha) hmem
  rintro _ ⟨u, v, huv, rfl⟩
  simp only [TensorProduct.map_tmul, mulTensor_tmul, gradedAntipode_single,
    lenDeriv_single, mul_smul_comm]
  rw [← huv]
  refine Submodule.smul_mem _ _ (mul_mem_tensorDegPiece d ?_ (Submodule.subset_span ⟨v, rfl, rfl⟩))
  simpa using antipodeWord_mem_tensorDegPiece (k := k) d (FreeMonoid.toList u)

private lemma dynkin_mul_of (d : I → ℕ) {y : FreeMonoid I} (hy : y ≠ 1) (a : I) :
    dynkin (k := k) d (MonoidAlgebra.single (y * FreeMonoid.of a) (1 : k)) =
      gradedBracket k I d (dynkin (k := k) d (MonoidAlgebra.single y (1 : k)))
        (MonoidAlgebra.single (FreeMonoid.of a) (1 : k)) := by
  have hdy_deg : dynkin (k := k) d (MonoidAlgebra.single y (1 : k)) ∈
      tensorDegPiece k I d (wordDeg d y) := dynkin_single_mem_tensorDegPiece d y
  have ha_deg : MonoidAlgebra.single (FreeMonoid.of a) (1 : k) ∈ tensorDegPiece k I d (d a) :=
    Submodule.subset_span ⟨FreeMonoid.of a, wordDeg_of d a, rfl⟩
  rw [gradedBracket_of_mem_degPiece d hdy_deg ha_deg]
  have hstep : ∀ z : GradedTensor k I ⊗[k] GradedTensor k I,
      z ∈ tensorProdDegPiece (k := k) d (wordDeg d y) →
      mulTensor (k := k) (TensorProduct.map (gradedAntipode (k := k) d) (lenDeriv (k := k))
        (gradedTensorMul k I d z
          (MonoidAlgebra.single (FreeMonoid.of a) (1 : k) ⊗ₜ[k] 1 +
            1 ⊗ₜ[k] MonoidAlgebra.single (FreeMonoid.of a) (1 : k)))) =
      mulTensor (k := k) (TensorProduct.map (gradedAntipode (k := k) d) (lenDeriv (k := k)) z) *
          MonoidAlgebra.single (FreeMonoid.of a) (1 : k) +
        mulTensor (k := k) (TensorProduct.map (gradedAntipode (k := k) d) LinearMap.id z) *
          MonoidAlgebra.single (FreeMonoid.of a) (1 : k) -
        koszulSign k (wordDeg d y) (d a) •
          (MonoidAlgebra.single (FreeMonoid.of a) (1 : k) *
            mulTensor (k := k) (TensorProduct.map (gradedAntipode (k := k) d) (lenDeriv (k := k)) z)) := by
    intro z hz
    refine Submodule.span_induction (p := fun z _ =>
        mulTensor (k := k) (TensorProduct.map (gradedAntipode (k := k) d) (lenDeriv (k := k))
          (gradedTensorMul k I d z
            (MonoidAlgebra.single (FreeMonoid.of a) (1 : k) ⊗ₜ[k] 1 +
              1 ⊗ₜ[k] MonoidAlgebra.single (FreeMonoid.of a) (1 : k)))) =
        mulTensor (k := k) (TensorProduct.map (gradedAntipode (k := k) d) (lenDeriv (k := k)) z) *
            MonoidAlgebra.single (FreeMonoid.of a) (1 : k) +
          mulTensor (k := k) (TensorProduct.map (gradedAntipode (k := k) d) LinearMap.id z) *
            MonoidAlgebra.single (FreeMonoid.of a) (1 : k) -
          koszulSign k (wordDeg d y) (d a) •
            (MonoidAlgebra.single (FreeMonoid.of a) (1 : k) *
              mulTensor (k := k) (TensorProduct.map (gradedAntipode (k := k) d) (lenDeriv (k := k)) z)))
      ?_ (by simp)
      (fun z₁ z₂ _ _ h₁ h₂ => by
        rw [map_add (gradedTensorMul k I d), LinearMap.add_apply, map_add, map_add, h₁, h₂,
          map_add, map_add, map_add, map_add]
        simp only [add_mul, mul_add, smul_add]
        abel)
      (fun c z₁ _ h₁ => by
        simp only [map_smul, LinearMap.smul_apply, h₁, smul_mul_assoc, mul_smul_comm,
          smul_add, smul_sub]
        rw [smul_comm c (koszulSign k (wordDeg d y) (d a))]) hz
    rintro _ ⟨u, v, huv, rfl⟩
    rw [MonoidAlgebra.one_def]
    simp only [map_add, map_smul, gradedTensorMul_tmul_single, wordDeg_one, wordDeg_of,
      koszulSign_zero_right, one_smul, mul_one, TensorProduct.map_tmul,
      LinearMap.id_apply, mulTensor_tmul, gradedAntipode_mul_single, lenDeriv_single,
      FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append, List.length_singleton,
      Nat.cast_add, Nat.cast_one]
    have ha : gradedAntipode (k := k) d (MonoidAlgebra.single (FreeMonoid.of a) (1 : k)) =
        -MonoidAlgebra.single (FreeMonoid.of a) (1 : k) := by
      rw [gradedAntipode_single]
      simp [antipodeWord, wordDeg, koszulSign_zero_right]
    rw [ha]
    have hks : koszulSign k (wordDeg d v) (d a) * koszulSign k (wordDeg d u) (d a) =
        koszulSign k (wordDeg d y) (d a) := by
      rw [← koszulSign_add_left, add_comm, huv]
    have hmul_va : MonoidAlgebra.single (v * FreeMonoid.of a) (1 : k) =
        MonoidAlgebra.single v (1 : k) * MonoidAlgebra.single (FreeMonoid.of a) (1 : k) := by
      rw [MonoidAlgebra.single_mul_single, mul_one]
    rw [hmul_va]
    simp only [neg_mul, smul_neg, mul_smul_comm, smul_mul_assoc,
      smul_smul, add_smul, one_smul, mul_add, mul_assoc]
    have hks' : koszulSign k (wordDeg d v) (d a) *
        (((FreeMonoid.toList v).length : k) * koszulSign k (wordDeg d u) (d a)) =
        koszulSign k (wordDeg d y) (d a) * ((FreeMonoid.toList v).length : k) := by
      rw [← hks]
      ring
    rw [hks']
    abel
  have hcomul : gradedComul k I d (MonoidAlgebra.single (y * FreeMonoid.of a) (1 : k)) =
      gradedTensorMul k I d (gradedComul k I d (MonoidAlgebra.single y (1 : k)))
        (MonoidAlgebra.single (FreeMonoid.of a) (1 : k) ⊗ₜ[k] 1 +
          1 ⊗ₜ[k] MonoidAlgebra.single (FreeMonoid.of a) (1 : k)) := by
    have h1 : MonoidAlgebra.single (y * FreeMonoid.of a) (1 : k) =
        MonoidAlgebra.single y (1 : k) * MonoidAlgebra.single (FreeMonoid.of a) (1 : k) := by
      rw [MonoidAlgebra.single_mul_single, mul_one]
    rw [h1, gradedComul_mul, gradedComul_of]
  have hmem : gradedComul k I d (MonoidAlgebra.single y (1 : k)) ∈
      tensorProdDegPiece (k := k) d (wordDeg d y) := by
    rw [gradedComul_single]
    simpa using gradedComulWord_mem_tensorProdDegPiece (k := k) d (FreeMonoid.toList y)
  have hmain := hstep _ hmem
  have hconv0 : mulTensor (k := k) (TensorProduct.map (gradedAntipode (k := k) d) LinearMap.id
      (gradedComul k I d (MonoidAlgebra.single y (1 : k)))) = 0 :=
    antipodeConv_ne_one d hy
  change mulTensor (k := k) (TensorProduct.map (gradedAntipode (k := k) d) (lenDeriv (k := k))
      (gradedComul k I d (MonoidAlgebra.single (y * FreeMonoid.of a) (1 : k)))) = _
  rw [hcomul, hmain, hconv0, zero_mul, add_zero]
  rfl

/-! ### Canonical evaluation `ι : L(V) → T(V)` and Specht-Wever inverse `π : T(V) → L(V)` -/

private def treeLen : LieTree I → ℕ
  | .of _ => 1
  | .br t₁ t₂ => treeLen t₁ + treeLen t₂

private lemma treeLen_pos (t : LieTree I) : 0 < treeLen t := by
  induction t with
  | of _ => simp [treeLen]
  | br t₁ t₂ ih₁ ih₂ => simp only [treeLen]; omega

/-- Submodule of `T(V)` spanned by words of exact word-length `n`. -/
private noncomputable def tensorLenPiece (n : ℕ) : Submodule k (GradedTensor k I) :=
  Submodule.span k {x : GradedTensor k I |
    ∃ w : FreeMonoid I, (FreeMonoid.toList w).length = n ∧ x = MonoidAlgebra.single w (1 : k)}

private lemma mul_mem_tensorLenPiece {m n : ℕ} {x y : GradedTensor k I}
    (hx : x ∈ tensorLenPiece (k := k) m) (hy : y ∈ tensorLenPiece (k := k) n) :
    x * y ∈ tensorLenPiece (k := k) (m + n) := by
  refine Submodule.span_induction (p := fun x _ => x * y ∈ tensorLenPiece (k := k) (m + n))
    ?_ (by simp)
    (fun a b _ _ ha hb => by rw [add_mul]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha) hx
  rintro _ ⟨u, rfl, rfl⟩
  refine Submodule.span_induction (p := fun y _ =>
      MonoidAlgebra.single u (1 : k) * y ∈ tensorLenPiece (k := k) ((FreeMonoid.toList u).length + n))
    ?_ (by simp)
    (fun a b _ _ ha hb => by rw [mul_add]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) hy
  rintro _ ⟨v, rfl, rfl⟩
  rw [MonoidAlgebra.single_mul_single, mul_one]
  exact Submodule.subset_span ⟨u * v, by simp [FreeMonoid.toList_mul], rfl⟩

private lemma gradedBracket_mem_tensorLenPiece (d : I → ℕ) {m n : ℕ} {x y : GradedTensor k I}
    (hx : x ∈ tensorLenPiece (k := k) m) (hy : y ∈ tensorLenPiece (k := k) n) :
    gradedBracket k I d x y ∈ tensorLenPiece (k := k) (m + n) := by
  refine Submodule.span_induction (p := fun x _ =>
      gradedBracket k I d x y ∈ tensorLenPiece (k := k) (m + n)) ?_ (by simp)
    (fun a b _ _ ha hb => by rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha => by rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c ha) hx
  rintro _ ⟨u, rfl, rfl⟩
  refine Submodule.span_induction (p := fun y _ =>
      gradedBracket k I d (MonoidAlgebra.single u (1 : k)) y ∈
        tensorLenPiece (k := k) ((FreeMonoid.toList u).length + n)) ?_ (by simp)
    (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hy
  rintro _ ⟨v, rfl, rfl⟩
  rw [gradedBracket_single]
  refine Submodule.sub_mem _
    (Submodule.subset_span ⟨u * v, by simp [FreeMonoid.toList_mul], rfl⟩)
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨v * u, by simp [FreeMonoid.toList_mul, add_comm], rfl⟩))

private noncomputable def treeEval (d : I → ℕ) : LieTree I → GradedTensor k I
  | .of a => MonoidAlgebra.single (FreeMonoid.of a) (1 : k)
  | .br t₁ t₂ => gradedBracket k I d (treeEval d t₁) (treeEval d t₂)

private lemma treeEval_mem_degPiece (d : I → ℕ) (t : LieTree I) :
    treeEval (k := k) d t ∈ tensorDegPiece k I d (t.deg d) := by
  induction t with
  | of a =>
      exact Submodule.subset_span ⟨FreeMonoid.of a, wordDeg_of d a, rfl⟩
  | br t₁ t₂ ih₁ ih₂ =>
      exact gradedBracket_mem_tensorDegPiece d ih₁ ih₂

private lemma treeEval_mem_lenPiece (d : I → ℕ) (t : LieTree I) :
    treeEval (k := k) d t ∈ tensorLenPiece (k := k) (treeLen t) := by
  induction t with
  | of a =>
      exact Submodule.subset_span ⟨FreeMonoid.of a, by simp [treeLen], rfl⟩
  | br t₁ t₂ ih₁ ih₂ =>
      exact gradedBracket_mem_tensorLenPiece d ih₁ ih₂

private lemma treeEval_mem_primitives (d : I → ℕ) (t : LieTree I) :
    treeEval (k := k) d t ∈ GradedPrimitives k I d := by
  induction t with
  | of a =>
      rw [mem_gradedPrimitives_iff]
      exact gradedComul_of d a
  | br t₁ t₂ ih₁ ih₂ =>
      exact gradedBracket_mem_primitives_of_homogeneous d
        (treeEval_mem_degPiece d t₁) (treeEval_mem_degPiece d t₂) ih₁ ih₂

private noncomputable def evalFree (d : I → ℕ) : (LieTree I →₀ k) →ₗ[k] GradedTensor k I :=
  Finsupp.lsum k fun t => LinearMap.smulRight LinearMap.id (treeEval (k := k) d t)

private lemma evalFree_single (d : I → ℕ) (t : LieTree I) (c : k) :
    evalFree (k := k) d (Finsupp.single t c) = c • treeEval (k := k) d t := by
  simp [evalFree, Finsupp.lsum_single]

private lemma evalFree_treeBracket (d : I → ℕ) (x y : LieTree I →₀ k) :
    evalFree (k := k) d (treeBracket k I x y) =
      gradedBracket k I d (evalFree (k := k) d x) (evalFree (k := k) d y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single t₁ c₁ =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single t₂ c₂ =>
      rw [← Finsupp.smul_single_one t₁ c₁, ← Finsupp.smul_single_one t₂ c₂]
      simp only [map_smul, LinearMap.smul_apply, treeBracket, Finsupp.lsum_single,
        LinearMap.smulRight_apply, LinearMap.id_apply, one_smul, evalFree_single, treeEval]

private lemma evalFree_mapDomain_brLeft (d : I → ℕ) (t : LieTree I) (x : LieTree I →₀ k) :
    evalFree (k := k) d (Finsupp.mapDomain (LieTree.br t) x) =
      gradedBracket k I d (treeEval (k := k) d t) (evalFree (k := k) d x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [Finsupp.mapDomain_add, map_add, ha, hb]
  | single s c => simp [Finsupp.mapDomain_single, evalFree_single, treeEval]

private lemma evalFree_mapDomain_brRight (d : I → ℕ) (t : LieTree I) (x : LieTree I →₀ k) :
    evalFree (k := k) d (Finsupp.mapDomain (fun s => LieTree.br s t) x) =
      gradedBracket k I d (evalFree (k := k) d x) (treeEval (k := k) d t) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [Finsupp.mapDomain_add, map_add, ha, hb]
  | single s c => simp [Finsupp.mapDomain_single, evalFree_single, treeEval]

private lemma evalFree_eq_zero_of_lieRelGen (d : I → ℕ) {x : LieTree I →₀ k}
    (hx : LieRelGen k I d x) : evalFree (k := k) d x = 0 := by
  induction hx with
  | skew t₁ t₂ =>
      simp only [map_add, map_smul, evalFree_single, one_smul, treeEval]
      rw [gradedBracket_of_mem_degPiece d (treeEval_mem_degPiece d t₁) (treeEval_mem_degPiece d t₂),
        gradedBracket_of_mem_degPiece d (treeEval_mem_degPiece d t₂) (treeEval_mem_degPiece d t₁)]
      simp only [smul_sub, smul_smul, koszulSign_symm (t₂.deg d) (t₁.deg d),
        koszulSign_mul_self, one_smul]
      abel
  | jacobi t₁ t₂ t₃ =>
      simp only [map_sub, map_smul, evalFree_single, one_smul, treeEval]
      have h1 := treeEval_mem_degPiece (k := k) d t₁
      have h2 := treeEval_mem_degPiece (k := k) d t₂
      have h3 := treeEval_mem_degPiece (k := k) d t₃
      have h23 := gradedBracket_mem_tensorDegPiece d h2 h3
      have h12 := gradedBracket_mem_tensorDegPiece d h1 h2
      have h13 := gradedBracket_mem_tensorDegPiece d h1 h3
      rw [gradedBracket_of_mem_degPiece d h1 h23, gradedBracket_of_mem_degPiece d h2 h3,
        gradedBracket_of_mem_degPiece d h12 h3, gradedBracket_of_mem_degPiece d h1 h2,
        gradedBracket_of_mem_degPiece d h2 h13, gradedBracket_of_mem_degPiece d h1 h3]
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul,
        mul_assoc, koszulSign_add_left, koszulSign_add_right]
      have hsymm : koszulSign k (t₂.deg d) (t₁.deg d) = koszulSign k (t₁.deg d) (t₂.deg d) :=
        koszulSign_symm _ _
      have hsq : koszulSign k (t₁.deg d) (t₂.deg d) * koszulSign k (t₁.deg d) (t₂.deg d) = 1 :=
        koszulSign_mul_self _ _
      have hcomm1 : koszulSign k (t₁.deg d) (t₂.deg d) *
            (koszulSign k (t₂.deg d) (t₁.deg d) * koszulSign k (t₂.deg d) (t₃.deg d)) =
          koszulSign k (t₂.deg d) (t₃.deg d) := by
        rw [hsymm, ← mul_assoc, hsq, one_mul]
      have hcomm2 : koszulSign k (t₁.deg d) (t₂.deg d) *
            (koszulSign k (t₂.deg d) (t₁.deg d) *
              (koszulSign k (t₂.deg d) (t₃.deg d) * koszulSign k (t₁.deg d) (t₃.deg d))) =
          koszulSign k (t₁.deg d) (t₃.deg d) * koszulSign k (t₂.deg d) (t₃.deg d) := by
        rw [hsymm, ← mul_assoc, hsq, one_mul, mul_comm]
      have hcomm3 : koszulSign k (t₁.deg d) (t₂.deg d) *
            (koszulSign k (t₁.deg d) (t₃.deg d) * koszulSign k (t₂.deg d) (t₃.deg d)) =
          koszulSign k (t₁.deg d) (t₃.deg d) *
            (koszulSign k (t₂.deg d) (t₃.deg d) * koszulSign k (t₁.deg d) (t₂.deg d)) := by ring
      rw [hcomm1, hcomm2, hcomm3]
      abel
  | brLeft t _ ih =>
      rw [evalFree_mapDomain_brLeft, ih, map_zero]
  | brRight t _ ih =>
      rw [evalFree_mapDomain_brRight, ih, map_zero, LinearMap.zero_apply]

private noncomputable def evalLie (d : I → ℕ) :
    GradedFreeLieAlgebra k I d →ₗ[k] GradedTensor k I :=
  Submodule.liftQ (LieIdeal k I d) (evalFree (k := k) d) (by
    intro x hx
    rw [LinearMap.mem_ker]
    refine Submodule.span_induction (p := fun z _ => evalFree (k := k) d z = 0)
      (fun z hz => evalFree_eq_zero_of_lieRelGen d hz) (by simp)
      (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun c a _ ha => by rw [map_smul, ha, smul_zero]) hx)

private lemma evalLie_mk (d : I → ℕ) (x : LieTree I →₀ k) :
    evalLie (k := k) d (Submodule.Quotient.mk x) = evalFree (k := k) d x := rfl

private lemma evalLie_of (d : I → ℕ) (a : I) :
    evalLie (k := k) d (freeLieOf k I d a) = MonoidAlgebra.single (FreeMonoid.of a) (1 : k) := by
  simp [freeLieOf, evalLie_mk, evalFree_single, treeEval]

private lemma evalLie_bracket (d : I → ℕ) (x y : GradedFreeLieAlgebra k I d) :
    evalLie (k := k) d (freeLieBracket k I d x y) =
      gradedBracket k I d (evalLie (k := k) d x) (evalLie (k := k) d y) := by
  refine Submodule.Quotient.induction_on (LieIdeal k I d) x fun a =>
    Submodule.Quotient.induction_on (LieIdeal k I d) y fun b => ?_
  change evalFree (k := k) d (treeBracket k I a b) = _
  exact evalFree_treeBracket d a b

private lemma evalLie_mem_primitives (d : I → ℕ) (x : GradedFreeLieAlgebra k I d) :
    evalLie (k := k) d x ∈ GradedPrimitives k I d := by
  refine Submodule.Quotient.induction_on (LieIdeal k I d) x fun a => ?_
  rw [evalLie_mk]
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | single t c =>
      rw [evalFree_single]
      exact Submodule.smul_mem _ c (treeEval_mem_primitives d t)

private lemma freeLieBracket_mk_single (d : I → ℕ) (t₁ t₂ : LieTree I) :
    freeLieBracket k I d (Submodule.Quotient.mk (Finsupp.single t₁ (1 : k)))
        (Submodule.Quotient.mk (Finsupp.single t₂ (1 : k))) =
      Submodule.Quotient.mk (Finsupp.single (LieTree.br t₁ t₂) (1 : k)) := by
  change Submodule.Quotient.mk (treeBracket k I (Finsupp.single t₁ 1) (Finsupp.single t₂ 1)) = _
  simp [treeBracket, Finsupp.lsum_single]

private lemma freeLieBracket_skew (d : I → ℕ) (t₁ t₂ : LieTree I) :
    freeLieBracket k I d (Submodule.Quotient.mk (Finsupp.single t₂ (1 : k)))
        (Submodule.Quotient.mk (Finsupp.single t₁ (1 : k))) =
      -koszulSign k (t₁.deg d) (t₂.deg d) •
        freeLieBracket k I d (Submodule.Quotient.mk (Finsupp.single t₁ (1 : k)))
          (Submodule.Quotient.mk (Finsupp.single t₂ (1 : k))) := by
  have hrel : Submodule.Quotient.mk (p := LieIdeal k I d)
      (Finsupp.single (LieTree.br t₁ t₂) (1 : k) +
        koszulSign k (t₁.deg d) (t₂.deg d) • Finsupp.single (LieTree.br t₂ t₁) (1 : k)) = 0 := by
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (LieRelGen.skew t₁ t₂)
  simp only [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul] at hrel
  rw [freeLieBracket_mk_single, freeLieBracket_mk_single]
  have h1 := congrArg (fun z => koszulSign k (t₁.deg d) (t₂.deg d) • z) hrel
  simp only [smul_add, smul_smul, koszulSign_mul_self, one_smul, smul_zero] at h1
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_right h1

private lemma freeLieBracket_jacobi_right (d : I → ℕ) (z t₁ t₂ : LieTree I) :
    freeLieBracket k I d (Submodule.Quotient.mk (Finsupp.single z (1 : k)))
        (freeLieBracket k I d (Submodule.Quotient.mk (Finsupp.single t₁ (1 : k)))
          (Submodule.Quotient.mk (Finsupp.single t₂ (1 : k)))) =
      freeLieBracket k I d
        (freeLieBracket k I d (Submodule.Quotient.mk (Finsupp.single z (1 : k)))
          (Submodule.Quotient.mk (Finsupp.single t₁ (1 : k))))
        (Submodule.Quotient.mk (Finsupp.single t₂ (1 : k))) -
      koszulSign k (t₁.deg d) (t₂.deg d) •
        freeLieBracket k I d
          (freeLieBracket k I d (Submodule.Quotient.mk (Finsupp.single z (1 : k)))
            (Submodule.Quotient.mk (Finsupp.single t₂ (1 : k))))
          (Submodule.Quotient.mk (Finsupp.single t₁ (1 : k))) := by
  have hrel : Submodule.Quotient.mk (p := LieIdeal k I d)
      (Finsupp.single (LieTree.br z (LieTree.br t₁ t₂)) (1 : k) -
        Finsupp.single (LieTree.br (LieTree.br z t₁) t₂) (1 : k) -
        koszulSign k (z.deg d) (t₁.deg d) •
          Finsupp.single (LieTree.br t₁ (LieTree.br z t₂)) (1 : k)) = 0 := by
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (LieRelGen.jacobi z t₁ t₂)
  simp only [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul] at hrel
  have hjac : Submodule.Quotient.mk (p := LieIdeal k I d) (Finsupp.single (LieTree.br z (LieTree.br t₁ t₂)) (1 : k)) =
      Submodule.Quotient.mk (Finsupp.single (LieTree.br (LieTree.br z t₁) t₂) (1 : k)) +
        koszulSign k (z.deg d) (t₁.deg d) •
          Submodule.Quotient.mk (Finsupp.single (LieTree.br t₁ (LieTree.br z t₂)) (1 : k)) := by
    have h1 := sub_eq_zero.mp hrel
    exact eq_add_of_sub_eq' h1
  have hsk := freeLieBracket_skew (k := k) d (LieTree.br z t₂) t₁
  simp only [freeLieBracket_mk_single] at hsk ⊢
  rw [hjac, hsk]
  simp only [LieTree.deg, neg_smul, smul_neg, smul_smul, koszulSign_add_left]
  have hsign : koszulSign k (z.deg d) (t₁.deg d) *
      (koszulSign k (z.deg d) (t₁.deg d) * koszulSign k (t₂.deg d) (t₁.deg d)) =
      koszulSign k (t₁.deg d) (t₂.deg d) := by
    rw [← mul_assoc, koszulSign_mul_self, one_mul, koszulSign_symm]
  rw [hsign, ← sub_eq_add_neg]

private noncomputable def adRWord (d : I → ℕ) :
    List I → GradedFreeLieAlgebra k I d →ₗ[k] GradedFreeLieAlgebra k I d
  | [] => LinearMap.id
  | a :: w => (adRWord d w).comp ((freeLieBracket k I d).flip (freeLieOf k I d a))

private lemma adRWord_append (d : I → ℕ) (u v : List I) (z : GradedFreeLieAlgebra k I d) :
    adRWord (k := k) d (u ++ v) z = adRWord (k := k) d v (adRWord (k := k) d u z) := by
  induction u generalizing z with
  | nil => simp [adRWord]
  | cons a u ih => simp [adRWord, ih]

private noncomputable def adR (d : I → ℕ) :
    GradedTensor k I →ₗ[k] (GradedFreeLieAlgebra k I d →ₗ[k] GradedFreeLieAlgebra k I d) :=
  tensorLift fun w => adRWord (k := k) d (FreeMonoid.toList w)

private lemma adR_single (d : I → ℕ) (w : FreeMonoid I) :
    adR (k := k) d (MonoidAlgebra.single w (1 : k)) = adRWord (k := k) d (FreeMonoid.toList w) := by
  simp [adR, tensorLift_single_one]

private lemma adR_mul (d : I → ℕ) (x y : GradedTensor k I) (z : GradedFreeLieAlgebra k I d) :
    adR (k := k) d (x * y) z = adR (k := k) d y (adR (k := k) d x z) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [add_mul, map_add, ha, hb]
  | single u c =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [mul_add, map_add, ha, hb]
    | single v e =>
      have h1 : ∀ (w : FreeMonoid I) (r : k), MonoidAlgebra.single w r = r • MonoidAlgebra.single w (1 : k) := by
        intro w r; simp [MonoidAlgebra.smul_single]
      rw [MonoidAlgebra.single_mul_single, h1 (u * v) (c * e), h1 u c, h1 v e]
      simp only [map_smul, LinearMap.smul_apply, adR_single, FreeMonoid.toList_mul,
        adRWord_append, smul_smul, mul_comm c e]

private lemma adR_treeEval (d : I → ℕ) (t : LieTree I) (z : GradedFreeLieAlgebra k I d) :
    adR (k := k) d (treeEval (k := k) d t) z =
      freeLieBracket k I d z (Submodule.Quotient.mk (Finsupp.single t (1 : k))) := by
  induction t generalizing z with
  | of a =>
      simp [treeEval, adR_single, adRWord, freeLieOf]
  | br t₁ t₂ ih₁ ih₂ =>
      simp only [treeEval]
      rw [gradedBracket_of_mem_degPiece d (treeEval_mem_degPiece d t₁) (treeEval_mem_degPiece d t₂)]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, adR_mul, ih₁, ih₂]
      refine Submodule.Quotient.induction_on (LieIdeal k I d) z fun u => ?_
      induction u using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb =>
          simp only [Submodule.Quotient.mk_add, map_add, LinearMap.add_apply, smul_add]
          rw [← ha, ← hb]
          abel
      | single s c =>
          rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul]
          simp only [map_smul, LinearMap.smul_apply]
          rw [smul_comm (koszulSign k (t₁.deg d) (t₂.deg d)) c, ← smul_sub]
          congr 1
          rw [← freeLieBracket_mk_single d t₁ t₂]
          exact (freeLieBracket_jacobi_right d s t₁ t₂).symm

private noncomputable def rhoWord (d : I → ℕ) : List I → GradedFreeLieAlgebra k I d
  | [] => 0
  | a :: w => adRWord (k := k) d w (freeLieOf k I d a)

private lemma rhoWord_append (d : I → ℕ) {u : List I} (hu : u ≠ []) (v : List I) :
    rhoWord (k := k) d (u ++ v) = adRWord (k := k) d v (rhoWord (k := k) d u) := by
  cases u with
  | nil => exact absurd rfl hu
  | cons a u =>
      simp [rhoWord, adRWord_append]

private lemma rhoWord_mem_degPiece (d : I → ℕ) (w : List I) :
    rhoWord (k := k) d w ∈ freeLieDegPiece k I d (wordDeg d (FreeMonoid.ofList w)) := by
  have hadR : ∀ (v : List I) (n : ℕ) (z : GradedFreeLieAlgebra k I d),
      z ∈ freeLieDegPiece k I d n →
      adRWord (k := k) d v z ∈
        freeLieDegPiece k I d (n + wordDeg d (FreeMonoid.ofList v)) := by
    intro v
    induction v with
    | nil =>
        intro n z hz
        simpa [adRWord, wordDeg] using hz
    | cons b v ih =>
        intro n z hz
        simp only [adRWord, LinearMap.comp_apply, LinearMap.flip_apply]
        have hstep : freeLieBracket k I d z (freeLieOf k I d b) ∈
            freeLieDegPiece k I d (n + d b) := by
          refine Submodule.span_induction (p := fun z _ =>
              freeLieBracket k I d z (freeLieOf k I d b) ∈ freeLieDegPiece k I d (n + d b))
            ?_ (by simp)
            (fun x y _ _ hx hy => by rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hx hy)
            (fun c x _ hx => by rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c hx) hz
          rintro _ ⟨t, rfl, rfl⟩
          rw [freeLieOf, freeLieBracket_mk_single]
          exact Submodule.subset_span ⟨LieTree.br t (LieTree.of b), rfl, rfl⟩
        have hres := ih (n + d b) _ hstep
        have hdeg : n + wordDeg d (FreeMonoid.ofList (b :: v)) =
            n + d b + wordDeg d (FreeMonoid.ofList v) := by
          simp [wordDeg, add_assoc]
        rwa [hdeg]
  cases w with
  | nil => simp [rhoWord]
  | cons a w =>
      simp only [rhoWord]
      have ha : freeLieOf k I d a ∈ freeLieDegPiece k I d (d a) :=
        Submodule.subset_span ⟨LieTree.of a, rfl, rfl⟩
      have hres := hadR w (d a) _ ha
      have hdeg : wordDeg d (FreeMonoid.ofList (a :: w)) =
          d a + wordDeg d (FreeMonoid.ofList w) := by simp [wordDeg]
      rwa [hdeg]

private noncomputable def rho (d : I → ℕ) :
    GradedTensor k I →ₗ[k] GradedFreeLieAlgebra k I d :=
  tensorLift fun w => rhoWord (k := k) d (FreeMonoid.toList w)

private lemma rho_single (d : I → ℕ) (w : FreeMonoid I) :
    rho (k := k) d (MonoidAlgebra.single w (1 : k)) =
      rhoWord (k := k) d (FreeMonoid.toList w) := by
  simp [rho, tensorLift_single_one]

private lemma rho_mul_of_mem_lenPiece_pos (d : I → ℕ) {n : ℕ} (hn : 0 < n)
    {x : GradedTensor k I} (hx : x ∈ tensorLenPiece (k := k) n) (y : GradedTensor k I) :
    rho (k := k) d (x * y) = adR (k := k) d y (rho (k := k) d x) := by
  refine Submodule.span_induction (p := fun x _ =>
      rho (k := k) d (x * y) = adR (k := k) d y (rho (k := k) d x)) ?_ (by simp)
    (fun a b _ _ ha hb => by simp [add_mul, map_add, ha, hb])
    (fun c a _ ha => by simp [map_smul, ha]) hx
  rintro _ ⟨u, hu_len, rfl⟩
  have hu_ne : FreeMonoid.toList u ≠ [] := by
    intro hnil
    rw [hnil] at hu_len
    simp at hu_len
    omega
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [mul_add, map_add, ha, hb]
  | single v c =>
    have h1 : ∀ (w : FreeMonoid I) (r : k), MonoidAlgebra.single w r = r • MonoidAlgebra.single w (1 : k) := by
      intro w r; simp [MonoidAlgebra.smul_single]
    rw [MonoidAlgebra.single_mul_single, one_mul, h1 (u * v) c, h1 v c]
    simp only [map_smul, LinearMap.smul_apply, rho_single, adR_single, FreeMonoid.toList_mul]
    rw [rhoWord_append d hu_ne]

private lemma rho_treeEval (d : I → ℕ) (t : LieTree I) :
    rho (k := k) d (treeEval (k := k) d t) =
      (treeLen t : k) • Submodule.Quotient.mk (Finsupp.single t (1 : k)) := by
  induction t with
  | of a =>
      simp [treeEval, rho_single, rhoWord, adRWord, freeLieOf, treeLen]
  | br t₁ t₂ ih₁ ih₂ =>
      simp only [treeEval]
      rw [gradedBracket_of_mem_degPiece d (treeEval_mem_degPiece d t₁) (treeEval_mem_degPiece d t₂)]
      rw [map_sub, map_smul,
        rho_mul_of_mem_lenPiece_pos d (treeLen_pos t₁) (treeEval_mem_lenPiece d t₁),
        rho_mul_of_mem_lenPiece_pos d (treeLen_pos t₂) (treeEval_mem_lenPiece d t₂),
        ih₁, ih₂, map_smul, map_smul, adR_treeEval, adR_treeEval,
        freeLieBracket_skew d t₁ t₂]
      simp only [smul_smul, freeLieBracket_mk_single, treeLen, Nat.cast_add]
      have hcoeff : koszulSign k (t₁.deg d) (t₂.deg d) *
          ((treeLen t₂ : k) * -koszulSign k (t₁.deg d) (t₂.deg d)) = -(treeLen t₂ : k) := by
        have hsq : koszulSign k (t₁.deg d) (t₂.deg d) * koszulSign k (t₁.deg d) (t₂.deg d) = 1 :=
          koszulSign_mul_self _ _
        calc
          koszulSign k (t₁.deg d) (t₂.deg d) * ((treeLen t₂ : k) * -koszulSign k (t₁.deg d) (t₂.deg d))
            = -(treeLen t₂ : k) *
                (koszulSign k (t₁.deg d) (t₂.deg d) * koszulSign k (t₁.deg d) (t₂.deg d)) := by ring
          _ = -(treeLen t₂ : k) := by rw [hsq, mul_one]
      rw [hcoeff, neg_smul, sub_neg_eq_add, ← add_smul]

private lemma evalLie_rho (d : I → ℕ) (x : GradedTensor k I) :
    evalLie (k := k) d (rho (k := k) d x) = dynkin (k := k) d x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single w c =>
    have h1 : MonoidAlgebra.single w c = c • MonoidAlgebra.single w (1 : k) := by
      simp [MonoidAlgebra.smul_single]
    rw [h1, map_smul, map_smul, map_smul]
    congr 1
    rw [rho_single]
    suffices hlist : ∀ l : List I,
        evalLie (k := k) d (rhoWord (k := k) d l) =
          dynkin (k := k) d (MonoidAlgebra.single (FreeMonoid.ofList l) (1 : k)) by
      simpa using hlist (FreeMonoid.toList w)
    intro l
    induction l using List.reverseRecOn with
    | nil =>
        simp only [rhoWord, map_zero, FreeMonoid.ofList_nil, ← MonoidAlgebra.one_def,
          dynkin, LinearMap.comp_apply, gradedComul_one, TensorProduct.map_tmul,
          lenDeriv_one, tmul_zero, map_zero]
    | append_singleton y a ih =>
        cases y with
        | nil =>
            simp only [List.nil_append, rhoWord, adRWord, LinearMap.id_apply, evalLie_of]
            change _ = mulTensor (k := k) (TensorProduct.map (gradedAntipode (k := k) d)
              (lenDeriv (k := k)) (gradedComul k I d (MonoidAlgebra.single (FreeMonoid.of a) (1 : k))))
            rw [gradedComul_of, map_add, TensorProduct.map_tmul,
              TensorProduct.map_tmul, lenDeriv_one, tmul_zero, map_add, map_zero,
              zero_add, mulTensor_tmul, lenDeriv_single]
            have hanti1 : gradedAntipode (k := k) d (1 : GradedTensor k I) = 1 := by
              conv_lhs => rw [MonoidAlgebra.one_def]
              rw [gradedAntipode_single]
              simp [antipodeWord]
            rw [hanti1, one_mul]
            simp
        | cons b y =>
            have hne : b :: y ≠ [] := List.cons_ne_nil b y
            have hneM : FreeMonoid.ofList (b :: y) ≠ 1 := by
              intro h
              have := congrArg FreeMonoid.toList h
              simp at this
            rw [rhoWord_append d hne [a]]
            simp only [adRWord, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.flip_apply,
              evalLie_bracket, ih, evalLie_of]
            have hmul : FreeMonoid.ofList ((b :: y) ++ [a]) =
                FreeMonoid.ofList (b :: y) * FreeMonoid.of a := by
              apply FreeMonoid.toList.injective
              simp [FreeMonoid.toList_mul]
            rw [hmul, dynkin_mul_of d hneM a]

/-! ### Word-length projection and primitive completeness (over a field of characteristic 0) -/

private noncomputable def projLen (n : ℕ) : GradedTensor k I →ₗ[k] GradedTensor k I :=
  tensorLift fun w =>
    if (FreeMonoid.toList w).length = n then MonoidAlgebra.single w (1 : k) else 0

private lemma projLen_single (n : ℕ) (w : FreeMonoid I) :
    projLen (k := k) n (MonoidAlgebra.single w (1 : k)) =
      if (FreeMonoid.toList w).length = n then MonoidAlgebra.single w (1 : k) else 0 := by
  simp [projLen, tensorLift_single_one]

private lemma projLen_mem_lenPiece (n : ℕ) (x : GradedTensor k I) :
    projLen (k := k) n x ∈ tensorLenPiece (k := k) n := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | single w c =>
    have h1 : MonoidAlgebra.single w c = c • MonoidAlgebra.single w (1 : k) := by
      simp [MonoidAlgebra.smul_single]
    rw [h1, map_smul, projLen_single]
    refine Submodule.smul_mem _ c ?_
    split_ifs with h
    · exact Submodule.subset_span ⟨w, h, rfl⟩
    · exact Submodule.zero_mem _

private lemma lenDeriv_of_mem_lenPiece {n : ℕ} {x : GradedTensor k I}
    (hx : x ∈ tensorLenPiece (k := k) n) :
    lenDeriv (k := k) x = (n : k) • x := by
  refine Submodule.span_induction (p := fun x _ => lenDeriv (k := k) x = (n : k) • x)
    ?_ (by simp)
    (fun a b _ _ ha hb => by simp [map_add, ha, hb, smul_add])
    (fun c a _ ha => by rw [map_smul, ha, smul_comm]) hx
  rintro _ ⟨w, rfl, rfl⟩
  exact lenDeriv_single w

private noncomputable def projTensorLen (n : ℕ) :
    (GradedTensor k I ⊗[k] GradedTensor k I) →ₗ[k]
    (GradedTensor k I ⊗[k] GradedTensor k I) :=
  TensorProduct.lift <|
    tensorLift fun u =>
      tensorLift fun v =>
        if (FreeMonoid.toList u).length + (FreeMonoid.toList v).length = n then
          MonoidAlgebra.single u (1 : k) ⊗ₜ[k] MonoidAlgebra.single v (1 : k)
        else 0

private lemma projTensorLen_tmul_single (n : ℕ) (u v : FreeMonoid I) :
    projTensorLen (k := k) n (MonoidAlgebra.single u (1 : k) ⊗ₜ[k] MonoidAlgebra.single v (1 : k)) =
      if (FreeMonoid.toList u).length + (FreeMonoid.toList v).length = n then
        MonoidAlgebra.single u (1 : k) ⊗ₜ[k] MonoidAlgebra.single v (1 : k)
      else 0 := by
  simp [projTensorLen, tensorLift_single_one]

private lemma projTensorLen_tmul_one (n : ℕ) (x : GradedTensor k I) :
    projTensorLen (k := k) n (x ⊗ₜ[k] (1 : GradedTensor k I)) =
      projLen (k := k) n x ⊗ₜ[k] 1 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [add_tmul, map_add, ha, hb]
  | single u c =>
    have h1 : MonoidAlgebra.single u c = c • MonoidAlgebra.single u (1 : k) := by
      simp [MonoidAlgebra.smul_single]
    rw [h1, MonoidAlgebra.one_def, ← smul_tmul', map_smul, map_smul, projTensorLen_tmul_single,
      projLen_single]
    simp only [FreeMonoid.toList_one, List.length_nil, add_zero]
    split_ifs <;> simp [smul_tmul', ← h1]

private lemma projTensorLen_one_tmul (n : ℕ) (x : GradedTensor k I) :
    projTensorLen (k := k) n ((1 : GradedTensor k I) ⊗ₜ[k] x) =
      1 ⊗ₜ[k] projLen (k := k) n x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [tmul_add, map_add, ha, hb]
  | single v c =>
    have h1 : MonoidAlgebra.single v c = c • MonoidAlgebra.single v (1 : k) := by
      simp [MonoidAlgebra.smul_single]
    rw [h1, MonoidAlgebra.one_def, tmul_smul, map_smul, map_smul, projTensorLen_tmul_single,
      projLen_single]
    simp only [FreeMonoid.toList_one, List.length_nil, zero_add]
    split_ifs <;> simp [← tmul_smul, ← h1]

private noncomputable def tensorProdLenPiece (n : ℕ) :
    Submodule k (GradedTensor k I ⊗[k] GradedTensor k I) :=
  Submodule.span k {z | ∃ u v : FreeMonoid I,
    (FreeMonoid.toList u).length + (FreeMonoid.toList v).length = n ∧
      z = MonoidAlgebra.single u (1 : k) ⊗ₜ[k] MonoidAlgebra.single v (1 : k)}

private lemma gradedTensorMul_mem_tensorProdLenPiece (d : I → ℕ) {m n : ℕ}
    {x y : GradedTensor k I ⊗[k] GradedTensor k I}
    (hx : x ∈ tensorProdLenPiece (k := k) m) (hy : y ∈ tensorProdLenPiece (k := k) n) :
    gradedTensorMul k I d x y ∈ tensorProdLenPiece (k := k) (m + n) := by
  refine Submodule.span_induction (p := fun x _ =>
      gradedTensorMul k I d x y ∈ tensorProdLenPiece (k := k) (m + n)) ?_ (by simp)
    (fun a b _ _ ha hb => by rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha => by rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c ha) hx
  rintro _ ⟨u₁, v₁, h₁, rfl⟩
  refine Submodule.span_induction (p := fun y _ =>
      gradedTensorMul k I d (MonoidAlgebra.single u₁ (1 : k) ⊗ₜ[k] MonoidAlgebra.single v₁ (1 : k)) y ∈
        tensorProdLenPiece (k := k) (m + n)) ?_ (by simp)
    (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hy
  rintro _ ⟨u₂, v₂, h₂, rfl⟩
  rw [gradedTensorMul_tmul_single]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨u₁ * u₂, v₁ * v₂, ?_, rfl⟩)
  simp only [FreeMonoid.toList_mul, List.length_append]
  omega

private lemma gradedComulWord_mem_tensorProdLenPiece (d : I → ℕ) (w : List I) :
    gradedComulWord k I d w ∈ tensorProdLenPiece (k := k) w.length := by
  induction w with
  | nil =>
      simp only [gradedComulWord, MonoidAlgebra.one_def, List.length_nil]
      exact Submodule.subset_span ⟨1, 1, by simp, rfl⟩
  | cons a u ih =>
      simp only [gradedComulWord, List.length_cons]
      have hgen : MonoidAlgebra.single (FreeMonoid.of a) (1 : k) ⊗ₜ[k] (1 : GradedTensor k I) +
          (1 : GradedTensor k I) ⊗ₜ[k] MonoidAlgebra.single (FreeMonoid.of a) (1 : k) ∈
            tensorProdLenPiece (k := k) 1 := by
        rw [MonoidAlgebra.one_def]
        refine Submodule.add_mem _
          (Submodule.subset_span ⟨FreeMonoid.of a, 1, by simp, rfl⟩)
          (Submodule.subset_span ⟨1, FreeMonoid.of a, by simp, rfl⟩)
      have hmul := gradedTensorMul_mem_tensorProdLenPiece d hgen ih
      rwa [add_comm] at hmul

private lemma projTensorLen_of_mem_tensorProdLenPiece {m n : ℕ}
    {z : GradedTensor k I ⊗[k] GradedTensor k I}
    (hz : z ∈ tensorProdLenPiece (k := k) m) :
    projTensorLen (k := k) n z = if m = n then z else 0 := by
  refine Submodule.span_induction (p := fun z _ => projTensorLen (k := k) n z = if m = n then z else 0)
    ?_ (by simp)
    (fun a b _ _ ha hb => by rw [map_add, ha, hb]; split_ifs <;> simp)
    (fun c a _ ha => by rw [map_smul, ha]; split_ifs <;> simp) hz
  rintro _ ⟨u, v, huv, rfl⟩
  rw [projTensorLen_tmul_single, huv]

private lemma projTensorLen_gradedComul (d : I → ℕ) (n : ℕ) (x : GradedTensor k I) :
    projTensorLen (k := k) n (gradedComul k I d x) =
      gradedComul k I d (projLen (k := k) n x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single w c =>
    have h1 : MonoidAlgebra.single w c = c • MonoidAlgebra.single w (1 : k) := by
      simp [MonoidAlgebra.smul_single]
    rw [h1, map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [gradedComul_single, projLen_single]
    have hmem := gradedComulWord_mem_tensorProdLenPiece (k := k) d (FreeMonoid.toList w)
    rw [projTensorLen_of_mem_tensorProdLenPiece hmem]
    split_ifs with h
    · rw [gradedComul_single]
    · simp

private lemma projLen_mem_primitives (d : I → ℕ) (n : ℕ) {x : GradedTensor k I}
    (hx : x ∈ GradedPrimitives k I d) :
    projLen (k := k) n x ∈ GradedPrimitives k I d := by
  rw [mem_gradedPrimitives_iff] at hx ⊢
  rw [← projTensorLen_gradedComul d n x, hx, map_add, projTensorLen_tmul_one,
    projTensorLen_one_tmul]

private lemma sum_projLen (x : GradedTensor k I) :
    ∃ N : ℕ, x = ∑ n ∈ Finset.range N, projLen (k := k) n x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
      rcases ha with ⟨N₁, hN₁⟩
      rcases hb with ⟨N₂, hN₂⟩
      refine ⟨max N₁ N₂, ?_⟩
      have hpad : ∀ (u : GradedTensor k I) (M₁ M₂ : ℕ), M₁ ≤ M₂ →
          u = ∑ n ∈ Finset.range M₁, projLen (k := k) n u →
          u = ∑ n ∈ Finset.range M₂, projLen (k := k) n u := by
        intro u M₁ M₂ hle hsum
        have hzero : ∀ n, M₁ ≤ n → projLen (k := k) n u = 0 := by
          intro n hn
          rw [hsum, map_sum]
          refine Finset.sum_eq_zero fun m hm => ?_
          have hmn : m ≠ n := by
            rw [Finset.mem_range] at hm
            omega
          have hm_mem := projLen_mem_lenPiece (k := k) m u
          refine Submodule.span_induction (p := fun z _ => projLen (k := k) n z = 0) ?_ (by simp)
            (fun p q _ _ hp hq => by rw [map_add, hp, hq, add_zero])
            (fun c p _ hp => by rw [map_smul, hp, smul_zero]) hm_mem
          rintro _ ⟨w, hw, rfl⟩
          rw [projLen_single, hw, if_neg hmn]
        conv_lhs => rw [hsum]
        refine Finset.sum_subset (Finset.range_mono hle) fun n _ hnot => ?_
        rw [Finset.mem_range, not_lt] at hnot
        exact hzero n hnot
      have h1 := hpad a N₁ (max N₁ N₂) (le_max_left _ _) hN₁
      have h2 := hpad b N₂ (max N₁ N₂) (le_max_right _ _) hN₂
      rw [Finset.sum_congr rfl fun n _ => map_add (projLen (k := k) n) a b,
        Finset.sum_add_distrib, ← h1, ← h2]
  | single w c =>
      refine ⟨(FreeMonoid.toList w).length + 1, ?_⟩
      have h1 : MonoidAlgebra.single w c = c • MonoidAlgebra.single w (1 : k) := by
        simp [MonoidAlgebra.smul_single]
      rw [h1]
      simp only [map_smul, projLen_single, smul_ite, smul_zero, Finset.sum_ite_eq,
        Finset.mem_range, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte]

end Part2

section FieldPart2

variable {k I : Type} [Field k]

private noncomputable def piMap (d : I → ℕ) :
    GradedTensor k I →ₗ[k] GradedFreeLieAlgebra k I d :=
  tensorLift fun w => ((FreeMonoid.toList w).length : k)⁻¹ • rhoWord (k := k) d (FreeMonoid.toList w)

private lemma piMap_single (d : I → ℕ) (w : FreeMonoid I) :
    piMap (k := k) d (MonoidAlgebra.single w (1 : k)) =
      ((FreeMonoid.toList w).length : k)⁻¹ • rhoWord (k := k) d (FreeMonoid.toList w) := by
  simp [piMap, tensorLift_single_one]

private lemma piMap_of_mem_lenPiece (d : I → ℕ) {n : ℕ} {x : GradedTensor k I}
    (hx : x ∈ tensorLenPiece (k := k) n) :
    piMap (k := k) d x = (n : k)⁻¹ • rho (k := k) d x := by
  refine Submodule.span_induction (p := fun x _ => piMap (k := k) d x = (n : k)⁻¹ • rho (k := k) d x)
    ?_ (by simp)
    (fun a b _ _ ha hb => by simp [map_add, ha, hb, smul_add])
    (fun c a _ ha => by rw [map_smul, map_smul, ha, smul_comm]) hx
  rintro _ ⟨w, rfl, rfl⟩
  rw [piMap_single, rho_single]

private lemma piMap_evalLie [CharZero k] (d : I → ℕ) (x : GradedFreeLieAlgebra k I d) :
    piMap (k := k) d (evalLie (k := k) d x) = x := by
  refine Submodule.Quotient.induction_on (LieIdeal k I d) x fun a => ?_
  rw [evalLie_mk]
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
      simp only [map_add, Submodule.Quotient.mk_add, hu, hv]
  | single t c =>
      have hne : (treeLen t : k) ≠ 0 := Nat.cast_ne_zero.mpr (treeLen_pos t).ne'
      rw [evalFree_single, map_smul, piMap_of_mem_lenPiece d (treeEval_mem_lenPiece d t),
        rho_treeEval d t, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hne,
        mul_one, ← Submodule.Quotient.mk_smul, Finsupp.smul_single_one]

private lemma projLen_zero_of_primitive (d : I → ℕ) {x : GradedTensor k I}
    (hx : x ∈ GradedPrimitives k I d) :
    projLen (k := k) 0 x = 0 := by
  have hx0 := projLen_mem_primitives d 0 hx
  have hmem := projLen_mem_lenPiece (k := k) 0 x
  have hscalar : ∃ c : k, projLen (k := k) 0 x = c • (1 : GradedTensor k I) := by
    refine Submodule.span_induction (p := fun z _ => ∃ c : k, z = c • (1 : GradedTensor k I))
      ?_ ⟨0, by simp⟩
      (fun a b _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₁ + c₂, by rw [h₁, h₂, add_smul]⟩)
      (fun r a _ ⟨c, h⟩ => ⟨r * c, by rw [h, smul_smul]⟩) hmem
    rintro _ ⟨w, hw, rfl⟩
    have hw1 : w = 1 := FreeMonoid.toList.injective (List.eq_nil_of_length_eq_zero hw)
    exact ⟨1, by rw [hw1, one_smul, MonoidAlgebra.one_def]⟩
  rcases hscalar with ⟨c, hc⟩
  rw [mem_gradedPrimitives_iff, hc, map_smul, gradedComul_one, smul_tmul', tmul_smul] at hx0
  have h2c : (c • ((1 : GradedTensor k I) ⊗ₜ[k] (1 : GradedTensor k I))) =
      ((2 * c) • ((1 : GradedTensor k I) ⊗ₜ[k] (1 : GradedTensor k I))) := by
    rw [← smul_tmul'] at hx0
    rw [two_mul, add_smul]
    exact hx0
  let ev1 : GradedTensor k I →ₗ[k] k :=
    tensorLift fun w => if (FreeMonoid.toList w).length = 0 then 1 else 0
  have hev1 : ev1 (1 : GradedTensor k I) = 1 := by
    rw [MonoidAlgebra.one_def]
    simp [ev1, tensorLift_single_one]
  let pair1 : (GradedTensor k I ⊗[k] GradedTensor k I) →ₗ[k] k :=
    TensorProduct.lift (LinearMap.compr₂ (LinearMap.mul k k) LinearMap.id |>.compl₁₂ ev1 ev1)
  have hc_eq := congrArg pair1 h2c
  simp only [map_smul, pair1, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
    LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.id_apply, hev1, mul_one,
    smul_eq_mul] at hc_eq
  have hc0 : c = 0 := by
    have : (2 : k) * c - c = 0 := sub_eq_zero.mpr hc_eq.symm
    calc
      c = (2 : k) * c - c := by ring
      _ = 0 := this
  rw [hc, hc0, zero_smul]

private lemma dynkin_of_primitive_len (d : I → ℕ) {n : ℕ} {x : GradedTensor k I}
    (hlen : x ∈ tensorLenPiece (k := k) n) (hprim : x ∈ GradedPrimitives k I d) :
    dynkin (k := k) d x = (n : k) • x := by
  rw [mem_gradedPrimitives_iff] at hprim
  simp only [dynkin, LinearMap.comp_apply, hprim, map_add, TensorProduct.map_tmul,
    lenDeriv_one, tmul_zero, zero_add, mulTensor_tmul, lenDeriv_of_mem_lenPiece hlen]
  have hanti1 : gradedAntipode (k := k) d (1 : GradedTensor k I) = 1 := by
    conv_lhs => rw [MonoidAlgebra.one_def]
    rw [gradedAntipode_single]
    simp [antipodeWord]
  rw [hanti1, one_mul]

private lemma evalLie_piMap_of_primitive [CharZero k] (d : I → ℕ) {x : GradedTensor k I}
    (hx : x ∈ GradedPrimitives k I d) :
    evalLie (k := k) d (piMap (k := k) d x) = x := by
  obtain ⟨N, hN⟩ := sum_projLen (k := k) x
  conv_lhs => rw [hN]
  conv_rhs => rw [hN]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : n = 0
  · subst hn
    rw [projLen_zero_of_primitive d hx, map_zero, map_zero]
  · have hlen := projLen_mem_lenPiece (k := k) n x
    have hprim := projLen_mem_primitives d n hx
    rw [piMap_of_mem_lenPiece d hlen, map_smul, evalLie_rho,
      dynkin_of_primitive_len d hlen hprim, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]

private lemma evalLie_mem_tensorDegPiece (d : I → ℕ) {n : ℕ} {x : GradedFreeLieAlgebra k I d}
    (hx : x ∈ freeLieDegPiece k I d n) :
    evalLie (k := k) d x ∈ tensorDegPiece k I d n := by
  refine Submodule.span_induction (p := fun x _ => evalLie (k := k) d x ∈ tensorDegPiece k I d n)
    ?_ (by simp)
    (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx
  rintro _ ⟨t, rfl, rfl⟩
  rw [evalLie_mk, evalFree_single, one_smul]
  exact treeEval_mem_degPiece d t

private lemma piMap_mem_freeLieDegPiece (d : I → ℕ) {n : ℕ} {x : GradedTensor k I}
    (hx : x ∈ tensorDegPiece k I d n) :
    piMap (k := k) d x ∈ freeLieDegPiece k I d n := by
  refine Submodule.span_induction (p := fun x _ => piMap (k := k) d x ∈ freeLieDegPiece k I d n)
    ?_ (by simp)
    (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx
  rintro _ ⟨w, rfl, rfl⟩
  rw [piMap_single]
  refine Submodule.smul_mem _ _ ?_
  simpa using rhoWord_mem_degPiece (k := k) d (FreeMonoid.toList w)

private noncomputable def q2_equiv [CharZero k] (d : I → ℕ) :
    GradedFreeLieAlgebra k I d ≃ₗ[k] GradedPrimitives k I d :=
  LinearEquiv.ofLinearMap
    ((evalLie (k := k) d).codRestrict (GradedPrimitives k I d) (evalLie_mem_primitives d))
    ((piMap (k := k) d).comp (GradedPrimitives k I d).subtype)
    (by
      apply LinearMap.ext
      intro ⟨x, hx⟩
      apply Subtype.ext
      exact evalLie_piMap_of_primitive d hx)
    (by
      apply LinearMap.ext
      intro x
      exact piMap_evalLie d x)

end FieldPart2

end OMA.P_mo_230383

theorem OMA.solution : type_of% @OMA.S_mo_230383.main := by
  refine ⟨?_, ?_⟩
  · intro k _ _
    exact ⟨OMA.P_mo_230383.q1_cocommutative k,
      OMA.P_mo_230383.q1_finrank k,
      OMA.P_mo_230383.q1_primitives_subsingleton k,
      OMA.P_mo_230383.q1_not_iso_UEA k⟩
  · intro k _ _ I d
    refine ⟨OMA.P_mo_230383.q2_equiv (k := k) d, ?_, ?_, ?_⟩
    · intro a
      exact OMA.P_mo_230383.evalLie_of (k := k) d a
    · intro x y
      exact OMA.P_mo_230383.evalLie_bracket (k := k) d x y
    · intro n x
      constructor
      · intro hx
        exact OMA.P_mo_230383.evalLie_mem_tensorDegPiece (k := k) d hx
      · intro hx
        have hpi := OMA.P_mo_230383.piMap_mem_freeLieDegPiece (k := k) d hx
        have hinv := OMA.P_mo_230383.piMap_evalLie (k := k) d x
        simpa [OMA.P_mo_230383.q2_equiv, hinv] using hpi
