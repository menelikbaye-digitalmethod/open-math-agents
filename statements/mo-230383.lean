import Mathlib

/-!
# Structure theorem for non-connected graded Hopf algebras

Source: https://mathoverflow.net/questions/230383

Over a field `k` of characteristic `0`, this formalizes both questions from MathOverflow 230383:

1. **Connectedness is necessary for the Milnor-Moore structure theorem `H ≃ U(P(H))`:**
   The group algebra `H := AddMonoidAlgebra k (ZMod 2)` (concentrated in internal degree `0`,
   hence non-connected since `dim_k H^0 = 2 ≠ 1`) is a cocommutative `k`-Hopf algebra whose
   Lie algebra of primitives `PrimitiveLie k H` is trivial (`Subsingleton`), so `H` is not
   isomorphic as a `k`-algebra to `UniversalEnvelopingAlgebra k (PrimitiveLie k H)` (which has
   dimension `1`).
2. **Primitives of the non-connected `ℕ`-graded tensor algebra `T(V)` equal the graded free Lie
   algebra `L(V)`:**
   For any `ℕ`-graded vector space `V = ⨁_{i ≥ 0} V^i` with homogeneous basis `(I, d : I → ℕ)`
   (allowing `d a = 0`, so `T(V)` is in general non-connected in internal degree), equipping
   `T(V) = MonoidAlgebra k (FreeMonoid I)` with the Koszul-signed comultiplication `Δ(a) = a ⊗ 1 + 1 ⊗ a`
   and graded commutator `[x, y]_gr = xy - (-1)^{|x||y|} yx`, the graded Lie algebra of primitives
   `P(T(V))` is isomorphic as an `ℕ`-graded Lie algebra to the graded free Lie algebra `L(V)`.
-/

namespace OMA.S_mo_230383

open TensorProduct

/-- Cocommutativity of a `k`-coalgebra. -/
def IsCocommutative (k H : Type) [CommRing k] [AddCommGroup H] [Module k H] [Coalgebra k H] :
    Prop :=
  (TensorProduct.comm k H H).toLinearMap.comp (Coalgebra.comul (R := k) (A := H)) =
    Coalgebra.comul (R := k) (A := H)

/-- The `k`-submodule of primitive elements `{x : H | Δ(x) = x ⊗ 1 + 1 ⊗ x}` of a Hopf algebra. -/
def primitiveSubmodule (k H : Type) [CommRing k] [Ring H] [HopfAlgebra k H] :
    Submodule k H where
  carrier := {x : H | Coalgebra.comul (R := k) x = x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    have hx' : Coalgebra.comul (R := k) x = x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x := hx
    have hy' : Coalgebra.comul (R := k) y = y ⊗ₜ[k] 1 + 1 ⊗ₜ[k] y := hy
    change Coalgebra.comul (R := k) (x + y) = (x + y) ⊗ₜ[k] 1 + 1 ⊗ₜ[k] (x + y)
    rw [map_add, hx', hy', add_tmul, tmul_add]
    abel
  smul_mem' c {x} hx := by
    have hx' : Coalgebra.comul (R := k) x = x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x := hx
    change Coalgebra.comul (R := k) (c • x) = (c • x) ⊗ₜ[k] 1 + 1 ⊗ₜ[k] (c • x)
    rw [map_smul, hx', smul_add, smul_tmul', tmul_smul]

/-- The Lie algebra of primitive elements of a `k`-Hopf algebra under the commutator bracket. -/
abbrev PrimitiveLie (k H : Type) [CommRing k] [Ring H] [HopfAlgebra k H] : Type :=
  primitiveSubmodule k H

instance instBracketPrimitiveLie (k H : Type) [CommRing k] [Ring H]
    [HopfAlgebra k H] : Bracket (PrimitiveLie k H) (PrimitiveLie k H) where
  bracket x y :=
    ⟨x.1 * y.1 - y.1 * x.1, by
      change Coalgebra.comul (R := k) (x.1 * y.1 - y.1 * x.1) =
        (x.1 * y.1 - y.1 * x.1) ⊗ₜ[k] 1 + 1 ⊗ₜ[k] (x.1 * y.1 - y.1 * x.1)
      have hx : Coalgebra.comul (R := k) x.1 = x.1 ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x.1 := x.2
      have hy : Coalgebra.comul (R := k) y.1 = y.1 ⊗ₜ[k] 1 + 1 ⊗ₜ[k] y.1 := y.2
      rw [map_sub, Bialgebra.comul_mul, Bialgebra.comul_mul, hx, hy]
      simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        sub_tmul, tmul_sub]
      abel⟩

instance instLieRingPrimitiveLie (k H : Type) [CommRing k] [Ring H]
    [HopfAlgebra k H] : LieRing (PrimitiveLie k H) where
  add_lie x y z := Subtype.ext (by
    change (x.1 + y.1) * z.1 - z.1 * (x.1 + y.1) =
      (x.1 * z.1 - z.1 * x.1) + (y.1 * z.1 - z.1 * y.1)
    noncomm_ring)
  lie_add x y z := Subtype.ext (by
    change x.1 * (y.1 + z.1) - (y.1 + z.1) * x.1 =
      (x.1 * y.1 - y.1 * x.1) + (x.1 * z.1 - z.1 * x.1)
    noncomm_ring)
  lie_self x := Subtype.ext (by change x.1 * x.1 - x.1 * x.1 = 0; exact sub_self _)
  leibniz_lie x y z := Subtype.ext (by
    change x.1 * (y.1 * z.1 - z.1 * y.1) - (y.1 * z.1 - z.1 * y.1) * x.1 =
      ((x.1 * y.1 - y.1 * x.1) * z.1 - z.1 * (x.1 * y.1 - y.1 * x.1)) +
      (y.1 * (x.1 * z.1 - z.1 * x.1) - (x.1 * z.1 - z.1 * x.1) * y.1)
    noncomm_ring)

instance instLieAlgebraPrimitiveLie (k H : Type) [CommRing k] [Ring H]
    [HopfAlgebra k H] : LieAlgebra k (PrimitiveLie k H) where
  lie_smul c x y := Subtype.ext (by
    change x.1 * (c • y.1) - (c • y.1) * x.1 = c • (x.1 * y.1 - y.1 * x.1)
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub])

/-- Tensor algebra on a homogeneous basis `I` over `k`. -/
abbrev GradedTensor (k I : Type) [CommRing k] := MonoidAlgebra k (FreeMonoid I)

/-- Linear extension of a map on words `FreeMonoid I → M` to `GradedTensor k I →ₗ[k] M`. -/
noncomputable def tensorLift {k I M : Type} [CommRing k] [AddCommGroup M] [Module k M]
    (f : FreeMonoid I → M) : GradedTensor k I →ₗ[k] M :=
  (Finsupp.lsum k fun w => LinearMap.smulRight LinearMap.id (f w)).comp
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

/-- Internal degree of a word in `FreeMonoid I` for generator degrees `d : I → ℕ`. -/
def wordDeg {I : Type} (d : I → ℕ) (w : FreeMonoid I) : ℕ :=
  ((FreeMonoid.toList w).map d).sum

/-- Koszul sign `(-1)^(p * q)` in `k`. -/
def koszulSign (k : Type) [CommRing k] (p q : ℕ) : k :=
  (-1 : k) ^ (p * q)

/-- Koszul-signed multiplication on `T(V) ⊗_k T(V)`:
`(u₁ ⊗ v₁) * (u₂ ⊗ v₂) = (-1)^{|v₁||u₂|} (u₁ u₂ ⊗ v₁ v₂)`. -/
noncomputable def gradedTensorMul (k I : Type) [CommRing k] (d : I → ℕ) :
    (GradedTensor k I ⊗[k] GradedTensor k I) →ₗ[k]
    (GradedTensor k I ⊗[k] GradedTensor k I) →ₗ[k]
    (GradedTensor k I ⊗[k] GradedTensor k I) :=
  TensorProduct.lift <|
    tensorLift fun u₁ =>
      tensorLift fun v₁ =>
        TensorProduct.lift <|
          tensorLift fun u₂ =>
            tensorLift fun v₂ =>
              koszulSign k (wordDeg d v₁) (wordDeg d u₂) •
                (MonoidAlgebra.single (u₁ * u₂) (1 : k) ⊗ₜ[k]
                  MonoidAlgebra.single (v₁ * v₂) (1 : k))

/-- Koszul-signed comultiplication on basis words `List I`. -/
noncomputable def gradedComulWord (k I : Type) [CommRing k] (d : I → ℕ) :
    List I → GradedTensor k I ⊗[k] GradedTensor k I
  | [] => (1 : GradedTensor k I) ⊗ₜ[k] (1 : GradedTensor k I)
  | a :: w =>
      gradedTensorMul k I d
        (MonoidAlgebra.single (FreeMonoid.of a) (1 : k) ⊗ₜ[k] (1 : GradedTensor k I) +
          (1 : GradedTensor k I) ⊗ₜ[k] MonoidAlgebra.single (FreeMonoid.of a) (1 : k))
        (gradedComulWord k I d w)

/-- Koszul-signed comultiplication `Δ : T(V) →ₗ[k] T(V) ⊗_k T(V)`. -/
noncomputable def gradedComul (k I : Type) [CommRing k] (d : I → ℕ) :
    GradedTensor k I →ₗ[k] GradedTensor k I ⊗[k] GradedTensor k I :=
  tensorLift fun w => gradedComulWord k I d (FreeMonoid.toList w)

/-- Graded commutator `[u, v]_gr = u * v - (-1)^{|u||v|} v * u` on `T(V)`. -/
noncomputable def gradedBracket (k I : Type) [CommRing k] (d : I → ℕ) :
    GradedTensor k I →ₗ[k] GradedTensor k I →ₗ[k] GradedTensor k I :=
  tensorLift fun u =>
    tensorLift fun v =>
      MonoidAlgebra.single (u * v) (1 : k) -
        koszulSign k (wordDeg d u) (wordDeg d v) • MonoidAlgebra.single (v * u) (1 : k)

/-- Submodule of primitive elements `P(T(V)) = {x : T(V) | Δ(x) = x ⊗ 1 + 1 ⊗ x}`. -/
noncomputable def GradedPrimitives (k I : Type) [CommRing k] (d : I → ℕ) :
    Submodule k (GradedTensor k I) :=
  LinearMap.ker
    (gradedComul k I d -
      (TensorProduct.mk k (GradedTensor k I) (GradedTensor k I)).flip 1 -
      TensorProduct.mk k (GradedTensor k I) (GradedTensor k I) 1)

/-- Internal-degree-`n` homogeneous component of `T(V)`. -/
noncomputable def tensorDegPiece (k I : Type) [CommRing k] (d : I → ℕ) (n : ℕ) :
    Submodule k (GradedTensor k I) :=
  Submodule.span k {x : GradedTensor k I |
    ∃ w : FreeMonoid I, wordDeg d w = n ∧ x = MonoidAlgebra.single w (1 : k)}

/-- Binary bracket trees on generators `I`. -/
inductive LieTree (I : Type) : Type
  | of : I → LieTree I
  | br : LieTree I → LieTree I → LieTree I

/-- Internal degree of a bracket tree. -/
def LieTree.deg {I : Type} (d : I → ℕ) : LieTree I → ℕ
  | .of a => d a
  | .br t₁ t₂ => t₁.deg d + t₂.deg d

/-- Generating relations for the graded free Lie algebra (graded skew-symmetry and graded Jacobi,
closed under left and right bracketing). -/
inductive LieRelGen (k I : Type) [CommRing k] (d : I → ℕ) : (LieTree I →₀ k) → Prop
  | skew (t₁ t₂ : LieTree I) :
      LieRelGen k I d
        (Finsupp.single (LieTree.br t₁ t₂) (1 : k) +
          koszulSign k (t₁.deg d) (t₂.deg d) • Finsupp.single (LieTree.br t₂ t₁) (1 : k))
  | jacobi (t₁ t₂ t₃ : LieTree I) :
      LieRelGen k I d
        (Finsupp.single (LieTree.br t₁ (LieTree.br t₂ t₃)) (1 : k) -
          Finsupp.single (LieTree.br (LieTree.br t₁ t₂) t₃) (1 : k) -
          koszulSign k (t₁.deg d) (t₂.deg d) •
            Finsupp.single (LieTree.br t₂ (LieTree.br t₁ t₃)) (1 : k))
  | brLeft (t : LieTree I) {x : LieTree I →₀ k} :
      LieRelGen k I d x → LieRelGen k I d (Finsupp.mapDomain (LieTree.br t) x)
  | brRight (t : LieTree I) {x : LieTree I →₀ k} :
      LieRelGen k I d x → LieRelGen k I d (Finsupp.mapDomain (fun s => LieTree.br s t) x)

/-- Ideal of graded Lie relations in the free magma vector space `LieTree I →₀ k`. -/
noncomputable def LieIdeal (k I : Type) [CommRing k] (d : I → ℕ) : Submodule k (LieTree I →₀ k) :=
  Submodule.span k {x : LieTree I →₀ k | LieRelGen k I d x}

/-- The `ℕ`-graded free Lie algebra `L(V)` on homogeneous generators `(I, d)`. -/
abbrev GradedFreeLieAlgebra (k I : Type) [CommRing k] (d : I → ℕ) : Type :=
  (LieTree I →₀ k) ⧸ LieIdeal k I d

/-- Canonical generator `of a` in `GradedFreeLieAlgebra k I d`. -/
noncomputable def freeLieOf (k I : Type) [CommRing k] (d : I → ℕ) (a : I) :
    GradedFreeLieAlgebra k I d :=
  Submodule.Quotient.mk (Finsupp.single (LieTree.of a) (1 : k))

/-- Bilinear bracket on `LieTree I →₀ k` extending `LieTree.br`. -/
noncomputable def treeBracket (k I : Type) [CommRing k] :
    (LieTree I →₀ k) →ₗ[k] (LieTree I →₀ k) →ₗ[k] (LieTree I →₀ k) :=
  Finsupp.lsum k fun t₁ => LinearMap.smulRight LinearMap.id <|
    Finsupp.lsum k fun t₂ => LinearMap.smulRight LinearMap.id <|
      Finsupp.single (LieTree.br t₁ t₂) (1 : k)

/-- Graded Lie bracket on `GradedFreeLieAlgebra k I d`. -/
noncomputable def freeLieBracket (k I : Type) [CommRing k] (d : I → ℕ) :
    GradedFreeLieAlgebra k I d →ₗ[k] GradedFreeLieAlgebra k I d →ₗ[k]
    GradedFreeLieAlgebra k I d :=
  Submodule.liftQ (LieIdeal k I d)
    (LinearMap.flip <|
      Submodule.liftQ (LieIdeal k I d)
        (LinearMap.flip <| LinearMap.compr₂ (treeBracket k I) (Submodule.mkQ (LieIdeal k I d)))
        (by
          intro y hy
          rw [LinearMap.mem_ker]
          apply Finsupp.lhom_ext'
          intro t
          apply LinearMap.ext_ring
          change Submodule.Quotient.mk (treeBracket k I (Finsupp.single t 1) y) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          have hmap : ∀ u : LieTree I →₀ k,
              treeBracket k I (Finsupp.single t 1) u =
                Finsupp.mapDomain (LieTree.br t) u := by
            intro u
            induction u using Finsupp.induction_linear with
            | zero => simp
            | add a b ha hb => simp [map_add, ha, hb, Finsupp.mapDomain_add]
            | single s c =>
                simp [treeBracket, Finsupp.lsum_single, Finsupp.mapDomain_single]
          rw [hmap y]
          refine Submodule.span_induction (p := fun z _ =>
            Finsupp.mapDomain (LieTree.br t) z ∈ LieIdeal k I d)
            (fun z hz => Submodule.subset_span (LieRelGen.brLeft t hz))
            (by simp)
            (fun a b _ _ ha hb => by rw [Finsupp.mapDomain_add]; exact Submodule.add_mem _ ha hb)
            (fun c a _ ha => by rw [Finsupp.mapDomain_smul]; exact Submodule.smul_mem _ c ha)
            hy))
    (by
      intro x hx
      rw [LinearMap.mem_ker]
      apply LinearMap.ext
      intro q
      refine Quotient.inductionOn' q fun y => ?_
      change Submodule.Quotient.mk (treeBracket k I x y) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb =>
          rw [map_add]
          exact Submodule.add_mem _ ha hb
      | single t c =>
          rw [← Finsupp.smul_single_one, map_smul]
          refine Submodule.smul_mem _ c ?_
          have hmap : ∀ u : LieTree I →₀ k,
              treeBracket k I u (Finsupp.single t 1) =
                Finsupp.mapDomain (fun s => LieTree.br s t) u := by
            intro u
            induction u using Finsupp.induction_linear with
            | zero => simp
            | add a b ha hb =>
                simp [LinearMap.add_apply, map_add, ha, hb, Finsupp.mapDomain_add]
            | single s r =>
                simp [treeBracket, Finsupp.lsum_single, Finsupp.mapDomain_single]
          rw [hmap x]
          refine Submodule.span_induction (p := fun z _ =>
            Finsupp.mapDomain (fun s => LieTree.br s t) z ∈ LieIdeal k I d)
            (fun z hz => Submodule.subset_span (LieRelGen.brRight t hz))
            (by simp)
            (fun a b _ _ ha hb => by rw [Finsupp.mapDomain_add]; exact Submodule.add_mem _ ha hb)
            (fun r a _ ha => by rw [Finsupp.mapDomain_smul]; exact Submodule.smul_mem _ r ha)
            hx)

/-- Internal-degree-`n` homogeneous component of `GradedFreeLieAlgebra k I d`. -/
noncomputable def freeLieDegPiece (k I : Type) [CommRing k] (d : I → ℕ) (n : ℕ) :
    Submodule k (GradedFreeLieAlgebra k I d) :=
  Submodule.span k {x : GradedFreeLieAlgebra k I d |
    ∃ t : LieTree I, t.deg d = n ∧ x = Submodule.Quotient.mk (Finsupp.single t (1 : k))}

theorem main :
    (∀ (k : Type) [Field k] [CharZero k],
      IsCocommutative k (AddMonoidAlgebra k (ZMod 2)) ∧
      Module.finrank k (AddMonoidAlgebra k (ZMod 2)) = 2 ∧
      Subsingleton (PrimitiveLie k (AddMonoidAlgebra k (ZMod 2))) ∧
      IsEmpty (AddMonoidAlgebra k (ZMod 2) ≃ₐ[k]
        UniversalEnvelopingAlgebra k (PrimitiveLie k (AddMonoidAlgebra k (ZMod 2))))) ∧
    (∀ (k : Type) [Field k] [CharZero k] (I : Type) (d : I → ℕ),
      ∃ e : GradedFreeLieAlgebra k I d ≃ₗ[k] GradedPrimitives k I d,
        (∀ a : I, (e (freeLieOf k I d a) : GradedTensor k I) =
          MonoidAlgebra.single (FreeMonoid.of a) (1 : k)) ∧
        (∀ x y : GradedFreeLieAlgebra k I d,
          (e (freeLieBracket k I d x y) : GradedTensor k I) =
            gradedBracket k I d (e x) (e y)) ∧
        (∀ (n : ℕ) (x : GradedFreeLieAlgebra k I d),
          x ∈ freeLieDegPiece k I d n ↔
            (e x : GradedTensor k I) ∈ tensorDegPiece k I d n)) := by
  sorry

end OMA.S_mo_230383
