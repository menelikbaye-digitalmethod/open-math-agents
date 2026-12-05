import Mathlib

/-!
# Functorial equivalence over F and isomorphism of block fusion systems

Open question from Boltje, Bouc, and Yilmaz, Functorial equivalence classes of 2-blocks
of tame representation type, Abstract and Section 1 (after Corollary 1.2):
https://arxiv.org/abs/2509.14682
Credit: @Andyi955

Question: Must two group-block pairs (G, b) and (H, c) (with arbitrary defect groups,
over an algebraically closed field k of characteristic p) that are functorially equivalent
over an algebraically closed field F of characteristic 0 have isomorphic fusion systems?

Definitions follow Boltje-Bouc-Yilmaz (arXiv:2509.14682, Section 2) and Bouc-Yilmaz
(Adv. Math. 411, 2022, Corollary 6.15 and Theorem 8.22(b)):
- Block idempotents are primitive central idempotents of the group algebra kG.
- Brauer pairs (P, e), normal inclusion, general inclusion (the reflexive-transitive
  closure of normal inclusion), maximal (G, b)-Brauer pairs (D, eD), and the block
  fusion system F_{(D, eD)}(G, b) follow Alperin-Broue and Aschbacher-Kessar-Oliver.
- D^Delta-pairs (L, u), Aut(L, u), Out(L, u), and the multiplicity of a simple diagonal
  p-permutation functor S_{L, u, V} in FT^Delta_{(G, b)} follow Section 2.1 and
  Theorem 2.2 of arXiv:2509.14682.
- Two group-block pairs are functorially equivalent over F iff all simple functor
  multiplicities agree (arXiv:2509.14682, Section 2.1(d)).
-/

namespace OMA.S_arxiv_2509_14682

/-- A central idempotent of the group algebra `kG`. -/
def IsCentralIdempotent {k G : Type} [Field k] [Group G]
    (b : MonoidAlgebra k G) : Prop :=
  b * b = b ∧ ∀ x : MonoidAlgebra k G, x * b = b * x

/-- A block idempotent (primitive central idempotent) of `kG`. -/
def IsBlockIdempotent {k G : Type} [Field k] [Group G]
    (b : MonoidAlgebra k G) : Prop :=
  IsCentralIdempotent b ∧ b ≠ 0 ∧
    ∀ e₁ e₂ : MonoidAlgebra k G,
      IsCentralIdempotent e₁ → IsCentralIdempotent e₂ →
      e₁ * e₂ = 0 → e₁ + e₂ = b → e₁ = 0 ∨ e₂ = 0

/-- Conjugation of a subgroup `P ≤ G` by `g : G`: `g P g⁻¹`. -/
def conjSubgroup {G : Type} [Group G] (g : G) (P : Subgroup G) : Subgroup G :=
  P.map (MulAut.conj g).toMonoidHom

/-- Conjugation of an element of `kG` by `g : G`. -/
noncomputable def conjAlg {k G : Type} [Field k] [Group G]
    (g : G) (a : MonoidAlgebra k G) : MonoidAlgebra k G :=
  MonoidAlgebra.mapDomainRingHom k (MulAut.conj g).toMonoidHom a

/-- The Brauer projection `kG → kC_G(P)` restricting support to `C_G(P)`. -/
noncomputable def brauerProj {k G : Type} [Field k] [Group G]
    (P : Subgroup G) (a : MonoidAlgebra k G) :
    MonoidAlgebra k (Subgroup.centralizer (P : Set G)) :=
  MonoidAlgebra.ofCoeff
    (Finsupp.comapDomain (Subgroup.centralizer (P : Set G)).subtype a.coeff
      Subtype.val_injective.injOn)

/-- A Brauer pair `(P, e)` on `G`: `P` is a `p`-subgroup of `G` and `e` is a block
idempotent of `kC_G(P)` (viewed as an element of `kG` supported on `C_G(P)`). -/
def IsBrauerPair (p : ℕ) {k G : Type} [Field k] [Group G]
    (P : Subgroup G) (e : MonoidAlgebra k G) : Prop :=
  IsPGroup p P ∧
  (∀ x ∈ e.coeff.support, x ∈ Subgroup.centralizer (P : Set G)) ∧
  IsBlockIdempotent (brauerProj P e)

/-- Normal inclusion `(Q, f) ⊴ (P, e)` of Brauer pairs. -/
def NormalBrauerInclusion (p : ℕ) (k G : Type) [Field k] [Group G]
    (q r : Subgroup G × MonoidAlgebra k G) : Prop :=
  IsBrauerPair p q.1 q.2 ∧ IsBrauerPair p r.1 r.2 ∧
  q.1 ≤ r.1 ∧
  (∀ x ∈ r.1, conjSubgroup x q.1 = q.1 ∧ conjAlg x q.2 = q.2) ∧
  brauerProj r.1 q.2 * brauerProj r.1 r.2 = brauerProj r.1 r.2

/-- Inclusion `(Q, f) ≤ (P, e)` of Brauer pairs: reflexive-transitive closure of normal
inclusion. -/
def BrauerPairLe (p : ℕ) (k G : Type) [Field k] [Group G]
    (q r : Subgroup G × MonoidAlgebra k G) : Prop :=
  Relation.ReflTransGen (NormalBrauerInclusion p k G) q r

/-- A `(G, b)`-Brauer pair: a Brauer pair `(P, e)` with `(1, b) ≤ (P, e)`. -/
def IsBlockBrauerPair (p : ℕ) {k G : Type} [Field k] [Group G]
    (b : MonoidAlgebra k G) (P : Subgroup G) (e : MonoidAlgebra k G) : Prop :=
  IsBrauerPair p P e ∧ BrauerPairLe p k G (⊥, b) (P, e)

/-- A maximal `(G, b)`-Brauer pair `(D, eD)`. -/
def IsMaximalBlockBrauerPair (p : ℕ) {k G : Type} [Field k] [Group G]
    (b : MonoidAlgebra k G) (D : Subgroup G) (eD : MonoidAlgebra k G) : Prop :=
  IsBlockBrauerPair p b D eD ∧
  ∀ (P : Subgroup G) (e : MonoidAlgebra k G),
    IsBlockBrauerPair p b P e → BrauerPairLe p k G (D, eD) (P, e) →
    P = D ∧ e = eD

/-- The unique block idempotent `e_P` of `kC_G(P)` with `(P, e_P) ≤ (D, eD)`
(for `P ≤ D`). -/
noncomputable def subpairBlock (p : ℕ) {k G : Type} [Field k] [Group G]
    (D : Subgroup G) (eD : MonoidAlgebra k G) (P : Subgroup D) : MonoidAlgebra k G :=
  letI := Classical.propDecidable
  if h : ∃ e : MonoidAlgebra k G, BrauerPairLe p k G (P.map D.subtype, e) (D, eD) then
    Classical.choose h
  else 0

/-- Morphisms `P → Q` in the block fusion system `F_{(D, eD)}(G, b)`. -/
def IsFusionHom (p : ℕ) {k G : Type} [Field k] [Group G]
    (D : Subgroup G) (eD : MonoidAlgebra k G)
    {P Q : Subgroup D} (φ : P →* Q) : Prop :=
  ∃ g : G,
    (∀ x : P, ((φ x : D) : G) = g * ((x : D) : G) * g⁻¹) ∧
    ∀ eP eQ : MonoidAlgebra k G,
      BrauerPairLe p k G (P.map D.subtype, eP) (D, eD) →
      BrauerPairLe p k G (Q.map D.subtype, eQ) (D, eD) →
      BrauerPairLe p k G
        (conjSubgroup g (P.map D.subtype), conjAlg g eP)
        (Q.map D.subtype, eQ)

/-- Transport a subgroup homomorphism `φ : P →* Q` along a group isomorphism `α : D ≃* E`. -/
def transportSubgroupHom {D E : Type} [Group D] [Group E]
    (α : D ≃* E) {P Q : Subgroup D} (φ : P →* Q) :
    (P.map α.toMonoidHom) →* (Q.map α.toMonoidHom) where
  toFun x :=
    ⟨α (φ ⟨α.symm x.1, by
      rcases x.2 with ⟨y, hy, hxy⟩
      have h' : α y = x.1 := hxy
      rw [← h', α.symm_apply_apply]
      exact hy⟩).1,
     ⟨(φ ⟨α.symm x.1, by
        rcases x.2 with ⟨y, hy, hxy⟩
        have h' : α y = x.1 := hxy
        rw [← h', α.symm_apply_apply]
        exact hy⟩).1,
      (φ _).2, rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    change α (φ ⟨α.symm 1, _⟩).1 = 1
    have h1 : (⟨α.symm 1, by
        rw [map_one]
        exact P.one_mem⟩ : P) = 1 := by
      apply Subtype.ext
      exact map_one α.symm
    rw [h1, map_one]
    exact map_one α
  map_mul' x y := by
    apply Subtype.ext
    change α (φ ⟨α.symm (x.1 * y.1), _⟩).1 =
      α (φ ⟨α.symm x.1, _⟩).1 * α (φ ⟨α.symm y.1, _⟩).1
    have hx : α.symm x.1 ∈ P := by
      rcases x.2 with ⟨z, hz, hxz⟩
      have h' : α z = x.1 := hxz
      rw [← h', α.symm_apply_apply]; exact hz
    have hy : α.symm y.1 ∈ P := by
      rcases y.2 with ⟨z, hz, hyz⟩
      have h' : α z = y.1 := hyz
      rw [← h', α.symm_apply_apply]; exact hz
    have hm : (⟨α.symm (x.1 * y.1), by rw [map_mul]; exact P.mul_mem hx hy⟩ : P) =
        ⟨α.symm x.1, hx⟩ * ⟨α.symm y.1, hy⟩ := by
      apply Subtype.ext
      exact map_mul α.symm x.1 y.1
    rw [hm, map_mul]
    exact map_mul α _ _

/-- Two block fusion systems `F_{(D, eD)}(G, b)` and `F_{(E, eE)}(H, c)` are isomorphic
if there is a group isomorphism `α : D ≃* E` preserving fusion-system morphisms. -/
def IsomorphicFusionSystems (p : ℕ) {k G H : Type} [Field k] [Group G] [Group H]
    (D : Subgroup G) (eD : MonoidAlgebra k G)
    (E : Subgroup H) (eE : MonoidAlgebra k H) : Prop :=
  ∃ α : D ≃* E, ∀ (P Q : Subgroup D) (φ : P →* Q),
    IsFusionHom p D eD φ ↔ IsFusionHom p E eE (transportSubgroupHom α φ)

/-- The semidirect product `L ⋊ ⟨u⟩` associated to a `D^Delta`-pair `(L, u)`. -/
abbrev DDeltaGroup (L : Type) [Group L] (u : MulAut L) : Type :=
  SemidirectProduct L (Subgroup.zpowers u) (Subgroup.zpowers u).subtype

/-- The canonical generator `u` inside `L ⋊ ⟨u⟩`. -/
def pairGen {L : Type} [Group L] (u : MulAut L) : DDeltaGroup L u :=
  SemidirectProduct.inr ⟨u, Subgroup.mem_zpowers u⟩

/-- `Aut(L, u)`: automorphisms of `L ⋊ ⟨u⟩` sending `u` to a conjugate of `u`. -/
def AutPair (L : Type) [Group L] (u : MulAut L) :
    Subgroup (MulAut (DDeltaGroup L u)) where
  carrier := { φ | ∃ x : DDeltaGroup L u, φ (pairGen u) = x * pairGen u * x⁻¹ }
  one_mem' := ⟨1, by simp⟩
  mul_mem' := fun {φ ψ} ⟨x, hx⟩ ⟨y, hy⟩ =>
    ⟨φ y * x, by
      change φ (ψ (pairGen u)) = _
      rw [hy, map_mul, map_mul, map_inv, hx]
      group⟩
  inv_mem' := fun {φ} ⟨x, hx⟩ =>
    ⟨φ.symm x⁻¹, by
      have h : φ (φ.symm x⁻¹ * pairGen u * (φ.symm x⁻¹)⁻¹) = pairGen u := by
        rw [map_mul, map_mul, map_inv, map_inv, φ.apply_symm_apply, hx]
        simp only [inv_inv, φ.apply_symm_apply]
        group
      exact φ.injective (by
        change φ (φ.symm (pairGen u)) = _
        rw [φ.apply_symm_apply, h])⟩

/-- `Inn(L ⋊ ⟨u⟩)` as a normal subgroup of `Aut(L, u)`. -/
def InnPair (L : Type) [Group L] (u : MulAut L) : Subgroup (AutPair L u) where
  carrier := { φ | ∃ x : DDeltaGroup L u, φ.1 = MulAut.conj x }
  one_mem' := ⟨1, MulEquiv.ext fun y => by simp⟩
  mul_mem' := fun {φ ψ} ⟨x, hx⟩ ⟨y, hy⟩ =>
    ⟨x * y, MulEquiv.ext fun z => by
      change φ.1 (ψ.1 z) = (MulAut.conj (x * y)) z
      rw [hx, hy]
      simp [MulAut.conj_apply, mul_assoc]⟩
  inv_mem' := fun {φ} ⟨x, hx⟩ =>
    ⟨x⁻¹, MulEquiv.ext fun z => by
      have h : φ.1 ((MulAut.conj x⁻¹) z) = z := by
        rw [hx]; simp [MulAut.conj_apply, mul_assoc]
      exact φ.1.injective (by
        change φ.1 (φ.1.symm z) = φ.1 ((MulAut.conj x⁻¹) z)
        rw [φ.1.apply_symm_apply, h])⟩

instance instNormalInnPair (L : Type) [Group L] (u : MulAut L) :
    (InnPair L u).Normal where
  conj_mem := fun φ ⟨x, hx⟩ ψ =>
    ⟨ψ.1 x, MulEquiv.ext fun z => by
      change ψ.1 (φ.1 (ψ.1.symm z)) = (MulAut.conj (ψ.1 x)) z
      rw [hx]
      simp [MulAut.conj_apply, map_mul, map_inv]⟩

/-- `Out(L, u) = Aut(L, u) / Inn(L ⋊ ⟨u⟩)`. -/
abbrev OutPair (L : Type) [Group L] (u : MulAut L) : Type :=
  AutPair L u ⧸ InnPair L u

/-- Restriction of `φ ∈ Aut(L, u)` to the normal `p`-subgroup `L` of `L ⋊ ⟨u⟩`. -/
def restrictToL {p : ℕ} {L : Type} [Group L] [Fintype L]
    (hL : IsPGroup p L) (u : MulAut L) (hu : Nat.Coprime (orderOf u) p)
    (φ : AutPair L u) : MulAut L :=
  let hright : ∀ (ψ : MulAut (DDeltaGroup L u)) (x : L),
      (ψ (SemidirectProduct.inl x)).right = 1 := fun ψ x => by
    obtain ⟨m, hm⟩ := hL x
    have hpow1 : (ψ (SemidirectProduct.inl x)).right ^ (p ^ m) = 1 := by
      have h1 : (SemidirectProduct.inl (G := Subgroup.zpowers u)
          (φ := (Subgroup.zpowers u).subtype) x) ^ (p ^ m) = 1 := by
        rw [← map_pow, hm, map_one]
      have h2 := congrArg (fun z => (SemidirectProduct.rightHom (ψ z))) h1
      simpa [map_pow, map_one] using h2
    have hpow2 : (ψ (SemidirectProduct.inl x)).right ^ (orderOf u) = 1 := by
      apply Subtype.ext
      rcases (ψ (SemidirectProduct.inl x)).right.2 with ⟨k, hk⟩
      simp only [Subgroup.coe_pow, Subgroup.coe_one, ← hk]
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one,
        one_zpow]
    have hcop : Nat.Coprime (orderOf u) (p ^ m) := hu.pow_right m
    have hd1 : orderOf (ψ (SemidirectProduct.inl x)).right ∣ p ^ m :=
      orderOf_dvd_of_pow_eq_one hpow1
    have hd2 : orderOf (ψ (SemidirectProduct.inl x)).right ∣ orderOf u :=
      orderOf_dvd_of_pow_eq_one hpow2
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop hd2 hd1)
  { toFun := fun x => (φ.1 (SemidirectProduct.inl x)).left
    invFun := fun x => (φ.1.symm (SemidirectProduct.inl x)).left
    left_inv := fun x => by
      have h1 : φ.1 (SemidirectProduct.inl x) =
          SemidirectProduct.inl (φ.1 (SemidirectProduct.inl x)).left :=
        SemidirectProduct.ext rfl (hright φ.1 x)
      have h2 := congrArg φ.1.symm h1
      rw [φ.1.symm_apply_apply] at h2
      exact (congrArg SemidirectProduct.left h2).symm
    right_inv := fun x => by
      have h1 : φ.1.symm (SemidirectProduct.inl x) =
          SemidirectProduct.inl (φ.1.symm (SemidirectProduct.inl x)).left :=
        SemidirectProduct.ext rfl (hright φ.1.symm x)
      have h2 := congrArg φ.1 h1
      rw [φ.1.apply_symm_apply] at h2
      exact (congrArg SemidirectProduct.left h2).symm
    map_mul' := fun x y => by
      have h1 : φ.1 (SemidirectProduct.inl x) =
          SemidirectProduct.inl (φ.1 (SemidirectProduct.inl x)).left :=
        SemidirectProduct.ext rfl (hright φ.1 x)
      have h2 : φ.1 (SemidirectProduct.inl y) =
          SemidirectProduct.inl (φ.1 (SemidirectProduct.inl y)).left :=
        SemidirectProduct.ext rfl (hright φ.1 y)
      have h3 : φ.1 (SemidirectProduct.inl (x * y)) =
          SemidirectProduct.inl
            ((φ.1 (SemidirectProduct.inl x)).left * (φ.1 (SemidirectProduct.inl y)).left) := by
        conv_lhs => rw [map_mul, map_mul, h1, h2, ← map_mul]
      exact congrArg SemidirectProduct.left h3 }

/-- Projective indecomposable left `A`-submodules of `A • e` (representing PIMs of `Ae`). -/
def IsPIM {A : Type} [Ring A] (e : A) (M : Submodule A A) : Prop :=
  (∃ N : Submodule A A, M ⊔ N = Submodule.span A {e} ∧ M ⊓ N = ⊥) ∧
  M ≠ ⊥ ∧
  ∀ M₁ M₂ : Submodule A A, M₁ ⊔ M₂ = M → M₁ ⊓ M₂ = ⊥ → M₁ = ⊥ ∨ M₂ = ⊥

/-- Isomorphism equivalence relation on PIMs of `Ae`. -/
def pimSetoid (A : Type) [Ring A] (e : A) :
    Setoid { M : Submodule A A // IsPIM e M } where
  r M₁ M₂ := Nonempty (M₁.1 ≃ₗ[A] M₂.1)
  iseqv :=
    ⟨fun M => ⟨LinearEquiv.refl A M.1⟩,
     fun ⟨f⟩ => ⟨f.symm⟩,
     fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

/-- Isomorphism classes of projective indecomposable `kC_G(P)e_P`-modules. -/
def PIMClass (k G : Type) [Field k] [Group G]
    (P : Subgroup G) (eP : MonoidAlgebra k G) : Type :=
  Quotient (pimSetoid (MonoidAlgebra k (Subgroup.centralizer (P : Set G))) (brauerProj P eP))

/-- Conjugation ring automorphism of `kC_G(P)` induced by `g ∈ N_G(P)`. -/
noncomputable def conjCentralizerAlg {k G : Type} [Field k] [Group G]
    {P : Subgroup G} (g : G) (hg : conjSubgroup g P = P) :
    MonoidAlgebra k (Subgroup.centralizer (P : Set G)) ≃+*
      MonoidAlgebra k (Subgroup.centralizer (P : Set G)) :=
  let eG : Subgroup.centralizer (P : Set G) ≃* Subgroup.centralizer (P : Set G) :=
    { toFun := fun x =>
        ⟨g * x.1 * g⁻¹, by
          intro y hy
          have hy' : g⁻¹ * y * g ∈ P := by
            have : y ∈ conjSubgroup g P := hg.symm ▸ hy
            rcases this with ⟨z, hz, hzy⟩
            have hzy' : g * z * g⁻¹ = y := hzy
            rw [← hzy']
            simpa [mul_assoc] using hz
          have hcomm := x.2 (g⁻¹ * y * g) hy'
          calc y * (g * x.1 * g⁻¹)
              = g * ((g⁻¹ * y * g) * x.1) * g⁻¹ := by group
            _ = g * (x.1 * (g⁻¹ * y * g)) * g⁻¹ := by rw [hcomm]
            _ = (g * x.1 * g⁻¹) * y := by group⟩
      invFun := fun x =>
        ⟨g⁻¹ * x.1 * g, by
          intro y hy
          have hy' : g * y * g⁻¹ ∈ P := by
            rw [← hg]
            exact ⟨y, hy, rfl⟩
          have hcomm := x.2 (g * y * g⁻¹) hy'
          calc y * (g⁻¹ * x.1 * g)
              = g⁻¹ * ((g * y * g⁻¹) * x.1) * g := by group
            _ = g⁻¹ * (x.1 * (g * y * g⁻¹)) * g := by rw [hcomm]
            _ = (g⁻¹ * x.1 * g) * y := by group⟩
      left_inv := fun x => by apply Subtype.ext; dsimp; group
      right_inv := fun x => by apply Subtype.ext; dsimp; group
      map_mul' := fun x y => by apply Subtype.ext; dsimp; group }
  { toFun := MonoidAlgebra.mapDomainRingHom k eG.toMonoidHom
    invFun := MonoidAlgebra.mapDomainRingHom k eG.symm.toMonoidHom
    left_inv := fun a => by
      have h : eG.symm.toMonoidHom.comp eG.toMonoidHom = MonoidHom.id _ := by ext x; simp
      change ((MonoidAlgebra.mapDomainRingHom k eG.symm.toMonoidHom).comp
        (MonoidAlgebra.mapDomainRingHom k eG.toMonoidHom)) a = a
      rw [← MonoidAlgebra.mapDomainRingHom_comp, h, MonoidAlgebra.mapDomainRingHom_id]
      rfl
    right_inv := fun a => by
      have h : eG.toMonoidHom.comp eG.symm.toMonoidHom = MonoidHom.id _ := by ext x; simp
      change ((MonoidAlgebra.mapDomainRingHom k eG.toMonoidHom).comp
        (MonoidAlgebra.mapDomainRingHom k eG.symm.toMonoidHom)) a = a
      rw [← MonoidAlgebra.mapDomainRingHom_comp, h, MonoidAlgebra.mapDomainRingHom_id]
      rfl
    map_mul' := (MonoidAlgebra.mapDomainRingHom k eG.toMonoidHom).map_mul
    map_add' := (MonoidAlgebra.mapDomainRingHom k eG.toMonoidHom).map_add }

/-- Image of a left ideal `M` of `A` under a ring automorphism `σ : A ≃+* A`. -/
def mapLeftIdeal {A : Type} [Ring A] (σ : A ≃+* A) (M : Submodule A A) : Submodule A A where
  carrier := σ '' (M : Set A)
  add_mem' := fun {_ _} ⟨a, ha, hx⟩ ⟨b, hb, hy⟩ =>
    ⟨a + b, M.add_mem ha hb, by rw [map_add, hx, hy]⟩
  zero_mem' := ⟨0, M.zero_mem, map_zero σ⟩
  smul_mem' := fun c {_} ⟨a, ha, hx⟩ =>
    ⟨σ.symm c * a, M.smul_mem (σ.symm c) ha, by rw [map_mul, σ.apply_symm_apply, hx, smul_eq_mul]⟩

/-- Action of `g ∈ N_G(P, eP)` on isomorphism classes of PIMs of `kC_G(P)eP`. -/
noncomputable def conjPIMClass {k G : Type} [Field k] [Group G]
    {P : Subgroup G} {eP : MonoidAlgebra k G}
    (g : G) (hg : conjSubgroup g P = P ∧ conjAlg g eP = eP) :
    PIMClass k G P eP → PIMClass k G P eP :=
  let σ := conjCentralizerAlg (k := k) g hg.1
  let hσe : σ (brauerProj P eP) = brauerProj P eP := by
    have hce : conjAlg g eP = eP := hg.2
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro x
    have hval := congrArg (fun f : MonoidAlgebra k G => f.coeff x.1) hce
    let eG : Subgroup.centralizer (P : Set G) ≃* Subgroup.centralizer (P : Set G) :=
      { toFun := fun y =>
          ⟨g * y.1 * g⁻¹, by
            intro z hz
            have hz' : g⁻¹ * z * g ∈ P := by
              have : z ∈ conjSubgroup g P := hg.1.symm ▸ hz
              rcases this with ⟨w, hw, hzw⟩
              have hzw' : g * w * g⁻¹ = z := hzw
              rw [← hzw']; simpa [mul_assoc] using hw
            have hc := y.2 (g⁻¹ * z * g) hz'
            calc z * (g * y.1 * g⁻¹) = g * ((g⁻¹ * z * g) * y.1) * g⁻¹ := by group
              _ = g * (y.1 * (g⁻¹ * z * g)) * g⁻¹ := by rw [hc]
              _ = (g * y.1 * g⁻¹) * z := by group⟩
        invFun := fun y =>
          ⟨g⁻¹ * y.1 * g, by
            intro z hz
            have hz' : g * z * g⁻¹ ∈ P := by rw [← hg.1]; exact ⟨z, hz, rfl⟩
            have hc := y.2 (g * z * g⁻¹) hz'
            calc z * (g⁻¹ * y.1 * g) = g⁻¹ * ((g * z * g⁻¹) * y.1) * g := by group
              _ = g⁻¹ * (y.1 * (g * z * g⁻¹)) * g := by rw [hc]
              _ = (g⁻¹ * y.1 * g) * z := by group⟩
        left_inv := fun y => by apply Subtype.ext; dsimp; group
        right_inv := fun y => by apply Subtype.ext; dsimp; group
        map_mul' := fun y₁ y₂ => by apply Subtype.ext; dsimp; group }
    have hσ_coeff : (σ (brauerProj P eP)).coeff x =
        Finsupp.mapDomain eG (brauerProj P eP).coeff x := rfl
    rw [hσ_coeff]
    have hpre : Finsupp.mapDomain eG (brauerProj P eP).coeff x =
        (brauerProj P eP).coeff (eG.symm x) := by
      conv_lhs => rw [← eG.apply_symm_apply x]
      exact Finsupp.mapDomain_apply eG.injective (brauerProj P eP).coeff (eG.symm x)
    rw [hpre]
    have hbr : ∀ y : Subgroup.centralizer (P : Set G), (brauerProj P eP).coeff y = eP.coeff y.1 :=
      fun y => Finsupp.comapDomain_apply _ eP.coeff _ y
    rw [hbr, hbr]
    have hval2 : (conjAlg g eP).coeff x.1 = eP.coeff (eG.symm x).1 := by
      change Finsupp.mapDomain (MulAut.conj g) eP.coeff x.1 = eP.coeff (g⁻¹ * x.1 * g)
      have hx : x.1 = (MulAut.conj g) (g⁻¹ * x.1 * g) := by
        change x.1 = g * (g⁻¹ * x.1 * g) * g⁻¹; group
      conv_lhs => rw [hx]
      exact Finsupp.mapDomain_apply (MulAut.conj g).injective eP.coeff (g⁻¹ * x.1 * g)
    rw [← hval2, hval]
  let mapPIM : { M : Submodule (MonoidAlgebra k (Subgroup.centralizer (P : Set G)))
      (MonoidAlgebra k (Subgroup.centralizer (P : Set G))) // IsPIM (brauerProj P eP) M } →
      { M : Submodule (MonoidAlgebra k (Subgroup.centralizer (P : Set G)))
      (MonoidAlgebra k (Subgroup.centralizer (P : Set G))) // IsPIM (brauerProj P eP) M } :=
    fun M => ⟨mapLeftIdeal σ M.1, by
      refine ⟨?_, ?_, ?_⟩
      · rcases M.2.1 with ⟨N, hsup, hinf⟩
        refine ⟨mapLeftIdeal σ N, ?_, ?_⟩
        · apply le_antisymm
          · rw [sup_le_iff]
            constructor
            · rintro _ ⟨a, ha, rfl⟩
              have ha' : a ∈ Submodule.span _ {brauerProj P eP} := hsup ▸ Submodule.mem_sup_left ha
              rw [Submodule.mem_span_singleton] at ha' ⊢
              rcases ha' with ⟨r, rfl⟩
              exact ⟨σ r, by simp [smul_eq_mul, map_mul, hσe]⟩
            · rintro _ ⟨a, ha, rfl⟩
              have ha' : a ∈ Submodule.span _ {brauerProj P eP} := hsup ▸ Submodule.mem_sup_right ha
              rw [Submodule.mem_span_singleton] at ha' ⊢
              rcases ha' with ⟨r, rfl⟩
              exact ⟨σ r, by simp [smul_eq_mul, map_mul, hσe]⟩
          · intro x hx
            rw [Submodule.mem_span_singleton] at hx
            rcases hx with ⟨r, rfl⟩
            have hpre : σ.symm r * brauerProj P eP ∈ M.1 ⊔ N := by
              rw [hsup, Submodule.mem_span_singleton]
              exact ⟨σ.symm r, rfl⟩
            rcases Submodule.mem_sup.mp hpre with ⟨a, ha, b, hb, hab⟩
            rw [Submodule.mem_sup]
            refine ⟨σ a, ⟨a, ha, rfl⟩, σ b, ⟨b, hb, rfl⟩, ?_⟩
            rw [← map_add, hab, map_mul, σ.apply_symm_apply, hσe, smul_eq_mul]
        · rw [eq_bot_iff]
          rintro x ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
          have heq : a = b := σ.injective hab.symm
          subst heq
          have ha0 : a = 0 := by
            have : a ∈ M.1 ⊓ N := ⟨ha, hb⟩
            rw [hinf] at this
            exact this
          simp [ha0]
      · intro hbot
        apply M.2.2.1
        rw [eq_bot_iff]
        intro a ha
        have : σ a ∈ mapLeftIdeal σ M.1 := ⟨a, ha, rfl⟩
        rw [hbot] at this
        exact σ.injective (by simpa using this)
      · intro M₁ M₂ hsup hinf
        have h1 : mapLeftIdeal σ.symm M₁ ⊔ mapLeftIdeal σ.symm M₂ = M.1 := by
          apply le_antisymm
          · rw [sup_le_iff]
            constructor
            · rintro _ ⟨a, ha, rfl⟩
              have : a ∈ mapLeftIdeal σ M.1 := hsup ▸ Submodule.mem_sup_left ha
              rcases this with ⟨b, hb, rfl⟩
              simpa using hb
            · rintro _ ⟨a, ha, rfl⟩
              have : a ∈ mapLeftIdeal σ M.1 := hsup ▸ Submodule.mem_sup_right ha
              rcases this with ⟨b, hb, rfl⟩
              simpa using hb
          · intro a ha
            have : σ a ∈ M₁ ⊔ M₂ := hsup.symm ▸ ⟨a, ha, rfl⟩
            rcases Submodule.mem_sup.mp this with ⟨x, hx, y, hy, hxy⟩
            rw [Submodule.mem_sup]
            refine ⟨σ.symm x, ⟨x, hx, rfl⟩, σ.symm y, ⟨y, hy, rfl⟩, ?_⟩
            rw [← map_add, hxy, σ.symm_apply_apply]
        have h2 : mapLeftIdeal σ.symm M₁ ⊓ mapLeftIdeal σ.symm M₂ = ⊥ := by
          rw [eq_bot_iff]
          rintro x ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
          have heq : a = b := σ.symm.injective hab.symm
          subst heq
          have : a ∈ M₁ ⊓ M₂ := ⟨ha, hb⟩
          rw [hinf] at this
          simp [show a = 0 from this]
        rcases M.2.2.2 _ _ h1 h2 with hb | hb
        · left
          rw [eq_bot_iff]
          intro a ha
          have : σ.symm a ∈ mapLeftIdeal σ.symm M₁ := ⟨a, ha, rfl⟩
          rw [hb] at this
          exact σ.symm.injective (by simpa using this)
        · right
          rw [eq_bot_iff]
          intro a ha
          have : σ.symm a ∈ mapLeftIdeal σ.symm M₂ := ⟨a, ha, rfl⟩
          rw [hb] at this
          exact σ.symm.injective (by simpa using this)⟩
  fun q => Quotient.liftOn q
    (fun M => Quotient.mk _ (mapPIM M))
    (fun M₁ M₂ ⟨f⟩ => Quotient.sound ⟨{
      toFun := fun x =>
        ⟨σ (f ⟨σ.symm x.1, by rcases x.2 with ⟨a, ha, hx⟩; rw [← hx, σ.symm_apply_apply]; exact ha⟩).1,
         ⟨(f _).1, (f _).2, rfl⟩⟩
      invFun := fun y =>
        ⟨σ (f.symm ⟨σ.symm y.1, by rcases y.2 with ⟨a, ha, hy⟩; rw [← hy, σ.symm_apply_apply]; exact ha⟩).1,
         ⟨(f.symm _).1, (f.symm _).2, rfl⟩⟩
      left_inv := fun x => by
        apply Subtype.ext
        change σ (f.symm ⟨σ.symm (σ (f _).1), _⟩).1 = x.1
        have h1 : (⟨σ.symm (σ (f ⟨σ.symm x.1, by
            rcases x.2 with ⟨a, ha, hx⟩; rw [← hx, σ.symm_apply_apply]; exact ha⟩).1), by
            rcases (⟨(f _).1, (f _).2, rfl⟩ : σ (f _).1 ∈ mapLeftIdeal σ M₂.1) with ⟨a, ha, h⟩
            rw [← h, σ.symm_apply_apply]; exact ha⟩ : M₂.1) =
            f ⟨σ.symm x.1, by rcases x.2 with ⟨a, ha, hx⟩; rw [← hx, σ.symm_apply_apply]; exact ha⟩ := by
          apply Subtype.ext; exact σ.symm_apply_apply _
        rw [h1, f.symm_apply_apply, σ.apply_symm_apply]
      right_inv := fun y => by
        apply Subtype.ext
        change σ (f ⟨σ.symm (σ (f.symm _).1), _⟩).1 = y.1
        have h1 : (⟨σ.symm (σ (f.symm ⟨σ.symm y.1, by
            rcases y.2 with ⟨a, ha, hy⟩; rw [← hy, σ.symm_apply_apply]; exact ha⟩).1), by
            rcases (⟨(f.symm _).1, (f.symm _).2, rfl⟩ : σ (f.symm _).1 ∈ mapLeftIdeal σ M₁.1) with ⟨a, ha, h⟩
            rw [← h, σ.symm_apply_apply]; exact ha⟩ : M₁.1) =
            f.symm ⟨σ.symm y.1, by rcases y.2 with ⟨a, ha, hy⟩; rw [← hy, σ.symm_apply_apply]; exact ha⟩ := by
          apply Subtype.ext; exact σ.symm_apply_apply _
        rw [h1, f.apply_symm_apply, σ.apply_symm_apply]
      map_add' := fun x y => by
        apply Subtype.ext
        change σ (f ⟨σ.symm (x.1 + y.1), _⟩).1 = σ (f _).1 + σ (f _).1
        have hx : σ.symm x.1 ∈ M₁.1 := by
          rcases x.2 with ⟨a, ha, h⟩; rw [← h, σ.symm_apply_apply]; exact ha
        have hy : σ.symm y.1 ∈ M₁.1 := by
          rcases y.2 with ⟨a, ha, h⟩; rw [← h, σ.symm_apply_apply]; exact ha
        have hadd : (⟨σ.symm (x.1 + y.1), by rw [map_add]; exact M₁.1.add_mem hx hy⟩ : M₁.1) =
            ⟨σ.symm x.1, hx⟩ + ⟨σ.symm y.1, hy⟩ := by
          apply Subtype.ext; exact map_add σ.symm x.1 y.1
        rw [hadd, map_add]
        exact map_add σ _ _
      map_smul' := fun r x => by
        apply Subtype.ext
        change σ (f ⟨σ.symm (r * x.1), _⟩).1 = r * σ (f _).1
        have hx : σ.symm x.1 ∈ M₁.1 := by
          rcases x.2 with ⟨a, ha, h⟩; rw [← h, σ.symm_apply_apply]; exact ha
        have hsm : (⟨σ.symm (r * x.1), by rw [map_mul]; exact M₁.1.smul_mem (σ.symm r) hx⟩ : M₁.1) =
            (σ.symm r) • ⟨σ.symm x.1, hx⟩ := by
          apply Subtype.ext; exact map_mul σ.symm r x.1
        rw [hsm, map_smul]
        change σ (σ.symm r * (f _).1) = r * σ (f _).1
        rw [map_mul, σ.apply_symm_apply] }⟩)

/-- Balanced tensor product `F[S] ⊗_{FΓ} V ≅ (S →₀ V) / ⟨(x·γ, v) - (x, γ·v)⟩` for a
`Γ`-stable subset `S ⊆ X` with right action `actX : X → Γ → X` and left `FΓ`-module `V`. -/
noncomputable abbrev BalancedTensorSub (F : Type) [Field F]
    {Γ : Type} [Group Γ] {X : Type} (S : Set X)
    (actX : X → Γ → X)
    (V : Type) [AddCommGroup V] [Module F V] (actV : Γ → V → V) : Type :=
  (S →₀ V) ⧸
    Submodule.span F
      { z : S →₀ V |
        ∃ (x y : S) (v : V) (γ : Γ),
          actX x.1 γ = y.1 ∧
          z = Finsupp.single y v - Finsupp.single x (actV γ v) }

/-- Equivalence relation of `F`-isomorphism on subgroups `P ≤ D`. -/
def fusionClassSetoid (p : ℕ) {k G : Type} [Field k] [Group G]
    (D : Subgroup G) (eD : MonoidAlgebra k G) : Setoid (Subgroup D) where
  r P Q := ∃ g : G,
    conjSubgroup g (P.map D.subtype) = Q.map D.subtype ∧
    conjAlg g (subpairBlock p D eD P) = subpairBlock p D eD Q
  iseqv :=
    ⟨fun P => ⟨1, by ext x; simp [conjSubgroup], by
        have h : (MulAut.conj (1 : G)).toMonoidHom = MonoidHom.id G := by ext x; simp
        rw [conjAlg, h, MonoidAlgebra.mapDomainRingHom_id]; rfl⟩,
     fun {P Q} ⟨g, h1, h2⟩ => ⟨g⁻¹, by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          have : y ∈ conjSubgroup g (P.map D.subtype) := h1.symm ▸ hy
          rcases this with ⟨z, hz, hzy⟩
          have hzy' : g * z * g⁻¹ = y := hzy
          rw [← hzy']
          simpa [mul_assoc] using hz
        · intro hx
          refine ⟨g * x * g⁻¹, ?_, by change g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ = x; group⟩
          rw [← h1]
          exact ⟨x, hx, rfl⟩,
        by
          have h := congrArg (conjAlg g⁻¹) h2
          have hcomp : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom =
              MonoidHom.id G := by ext x; change g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ = x; group
          have hcancel : conjAlg g⁻¹ (conjAlg g (subpairBlock p D eD P)) = subpairBlock p D eD P := by
            simp only [conjAlg, ← RingHom.comp_apply, ← MonoidAlgebra.mapDomainRingHom_comp,
              hcomp, MonoidAlgebra.mapDomainRingHom_id, RingHom.id_apply]
          rw [hcancel] at h
          exact h.symm⟩,
     fun {P Q R} ⟨g₁, h1, h2⟩ ⟨g₂, h3, h4⟩ => ⟨g₂ * g₁, by
        ext x
        simp only [conjSubgroup, Subgroup.mem_map]
        constructor
        · rintro ⟨a, ha, rfl⟩
          have ha1 : g₁ * a * g₁⁻¹ ∈ Q.map D.subtype := by rw [← h1]; exact ⟨a, ha, rfl⟩
          have ha2 : g₂ * (g₁ * a * g₁⁻¹) * g₂⁻¹ ∈ R.map D.subtype := by
            rw [← h3]; exact ⟨_, ha1, rfl⟩
          have hmul : (MulAut.conj (g₂ * g₁)).toMonoidHom a = g₂ * (g₁ * a * g₁⁻¹) * g₂⁻¹ := by
            change (g₂ * g₁) * a * (g₂ * g₁)⁻¹ = _; group
          rwa [hmul]
        · intro hx
          have hx1 : x ∈ conjSubgroup g₂ (Q.map D.subtype) := h3.symm ▸ hx
          rcases hx1 with ⟨b, hb, hbx⟩
          have hb1 : b ∈ conjSubgroup g₁ (P.map D.subtype) := h1.symm ▸ hb
          rcases hb1 with ⟨a, ha, hab⟩
          have hbx' : g₂ * b * g₂⁻¹ = x := hbx
          have hab' : g₁ * a * g₁⁻¹ = b := hab
          refine ⟨a, ha, ?_⟩
          change (g₂ * g₁) * a * (g₂ * g₁)⁻¹ = x
          rw [← hbx', ← hab']; group,
        by
          have hmul : (MulAut.conj (g₂ * g₁)).toMonoidHom =
              (MulAut.conj g₂).toMonoidHom.comp (MulAut.conj g₁).toMonoidHom := by
            ext x; change (g₂ * g₁) * x * (g₂ * g₁)⁻¹ = g₂ * (g₁ * x * g₁⁻¹) * g₂⁻¹; group
          rw [conjAlg, hmul, MonoidAlgebra.mapDomainRingHom_comp, RingHom.comp_apply]
          change conjAlg g₂ (conjAlg g₁ (subpairBlock p D eD P)) = subpairBlock p D eD R
          rw [h2, h4]⟩⟩

/-- The set `P_{(P, eP)}(L, u)` of group isomorphisms `π : L ≃* P` such that
`π ∘ u ∘ π⁻¹ ∈ Aut_F(P)`. -/
def PSet (p : ℕ) {k G : Type} [Field k] [Group G]
    (D : Subgroup G) (eD : MonoidAlgebra k G) (P : Subgroup D)
    {L : Type} [Group L] (u : MulAut L) : Type :=
  { π : L ≃* P //
    ∃ g : G,
      conjSubgroup g (P.map D.subtype) = P.map D.subtype ∧
      conjAlg g (subpairBlock p D eD P) = subpairBlock p D eD P ∧
      ∀ x : L, ((π (u x) : D) : G) = g * ((π x : D) : G) * g⁻¹ }

/-- The `(N_G(P, eP), Aut(L, u))`-double-orbit equivalence relation on `P_{(P, eP)}(L, u)`. -/
def pSetOrbitSetoid {p : ℕ} {k G : Type} [Field k] [Group G]
    (D : Subgroup G) (eD : MonoidAlgebra k G) (P : Subgroup D)
    {L : Type} [Group L] [Fintype L]
    (hL : IsPGroup p L) (u : MulAut L) (hu : Nat.Coprime (orderOf u) p) :
    Setoid (PSet p D eD P u) where
  r π₁ π₂ := ∃ (g : G) (φ : AutPair L u),
    conjSubgroup g (P.map D.subtype) = P.map D.subtype ∧
    conjAlg g (subpairBlock p D eD P) = subpairBlock p D eD P ∧
    ∀ x : L, ((π₂.1 x : D) : G) =
      g * ((π₁.1 (restrictToL hL u hu φ x) : D) : G) * g⁻¹
  iseqv :=
    ⟨fun π => ⟨1, 1, by ext x; simp [conjSubgroup],
        by
          have h : (MulAut.conj (1 : G)).toMonoidHom = MonoidHom.id G := by ext x; simp
          rw [conjAlg, h, MonoidAlgebra.mapDomainRingHom_id]; rfl,
        fun x => by simp [restrictToL]⟩,
     fun {π₁ π₂} ⟨g, φ, h1, h2, h3⟩ => ⟨g⁻¹, φ⁻¹, by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          have : y ∈ conjSubgroup g (P.map D.subtype) := h1.symm ▸ hy
          rcases this with ⟨z, hz, hzy⟩
          have hzy' : g * z * g⁻¹ = y := hzy
          rw [← hzy']
          simpa [mul_assoc] using hz
        · intro hx
          refine ⟨g * x * g⁻¹, ?_, by change g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ = x; group⟩
          rw [← h1]
          exact ⟨x, hx, rfl⟩,
        by
          have h := congrArg (conjAlg g⁻¹) h2
          have hcomp : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom =
              MonoidHom.id G := by ext x; change g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ = x; group
          have hcancel : conjAlg g⁻¹ (conjAlg g (subpairBlock p D eD P)) = subpairBlock p D eD P := by
            simp only [conjAlg, ← RingHom.comp_apply, ← MonoidAlgebra.mapDomainRingHom_comp,
              hcomp, MonoidAlgebra.mapDomainRingHom_id, RingHom.id_apply]
          rw [hcancel] at h
          exact h.symm,
        fun x => by
          have hx := h3 (restrictToL hL u hu φ⁻¹ x)
          have hinv : restrictToL hL u hu φ (restrictToL hL u hu φ⁻¹ x) = x := by
            change (φ.1 (SemidirectProduct.inl (φ.1.symm (SemidirectProduct.inl x)).left)).left = x
            have hr : (φ.1.symm (SemidirectProduct.inl x)).right = 1 := by
              obtain ⟨m, hm⟩ := hL x
              have hp1 : (φ.1.symm (SemidirectProduct.inl x)).right ^ (p ^ m) = 1 := by
                have h1' : (SemidirectProduct.inl (G := Subgroup.zpowers u)
                    (φ := (Subgroup.zpowers u).subtype) x) ^ (p ^ m) = 1 := by
                  rw [← map_pow, hm, map_one]
                simpa [map_pow, map_one] using
                  congrArg (fun z => SemidirectProduct.rightHom (φ.1.symm z)) h1'
              have hp2 : (φ.1.symm (SemidirectProduct.inl x)).right ^ (orderOf u) = 1 := by
                apply Subtype.ext
                rcases (φ.1.symm (SemidirectProduct.inl x)).right.2 with ⟨k, hk⟩
                simp only [Subgroup.coe_pow, Subgroup.coe_one, ← hk]
                rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
                  pow_orderOf_eq_one, one_zpow]
              exact orderOf_eq_one_iff.mp
                (Nat.eq_one_of_dvd_coprimes (hu.pow_right m)
                  (orderOf_dvd_of_pow_eq_one hp2) (orderOf_dvd_of_pow_eq_one hp1))
            have heq : SemidirectProduct.inl (φ.1.symm (SemidirectProduct.inl x)).left =
                φ.1.symm (SemidirectProduct.inl x) :=
              SemidirectProduct.ext rfl hr.symm
            rw [heq, φ.1.apply_symm_apply]
            rfl
          rw [hinv] at hx
          calc ((π₁.1 x : D) : G)
              = g⁻¹ * (g * ((π₁.1 x : D) : G) * g⁻¹) * (g⁻¹)⁻¹ := by group
            _ = g⁻¹ * ((π₂.1 (restrictToL hL u hu φ⁻¹ x) : D) : G) * (g⁻¹)⁻¹ := by rw [← hx]⟩,
     fun {π₁ π₂ π₃} ⟨g₁, φ₁, h1, h2, h3⟩ ⟨g₂, φ₂, h4, h5, h6⟩ => ⟨g₂ * g₁, φ₁ * φ₂, by
        ext x
        simp only [conjSubgroup, Subgroup.mem_map]
        constructor
        · rintro ⟨a, ha, rfl⟩
          have ha1 : g₁ * a * g₁⁻¹ ∈ P.map D.subtype := by rw [← h1]; exact ⟨a, ha, rfl⟩
          have ha2 : g₂ * (g₁ * a * g₁⁻¹) * g₂⁻¹ ∈ P.map D.subtype := by
            rw [← h4]; exact ⟨_, ha1, rfl⟩
          have hmul : (MulAut.conj (g₂ * g₁)).toMonoidHom a = g₂ * (g₁ * a * g₁⁻¹) * g₂⁻¹ := by
            change (g₂ * g₁) * a * (g₂ * g₁)⁻¹ = _; group
          rwa [hmul]
        · intro hx
          have hx1 : x ∈ conjSubgroup g₂ (P.map D.subtype) := h4.symm ▸ hx
          rcases hx1 with ⟨b, hb, hbx⟩
          have hb1 : b ∈ conjSubgroup g₁ (P.map D.subtype) := h1.symm ▸ hb
          rcases hb1 with ⟨a, ha, hab⟩
          have hbx' : g₂ * b * g₂⁻¹ = x := hbx
          have hab' : g₁ * a * g₁⁻¹ = b := hab
          refine ⟨a, ha, ?_⟩
          change (g₂ * g₁) * a * (g₂ * g₁)⁻¹ = x
          rw [← hbx', ← hab']; group,
        by
          have hmul : (MulAut.conj (g₂ * g₁)).toMonoidHom =
              (MulAut.conj g₂).toMonoidHom.comp (MulAut.conj g₁).toMonoidHom := by
            ext x; change (g₂ * g₁) * x * (g₂ * g₁)⁻¹ = g₂ * (g₁ * x * g₁⁻¹) * g₂⁻¹; group
          rw [conjAlg, hmul, MonoidAlgebra.mapDomainRingHom_comp, RingHom.comp_apply]
          change conjAlg g₂ (conjAlg g₁ (subpairBlock p D eD P)) = subpairBlock p D eD P
          rw [h2, h5],
        fun x => by
          have hcomp : restrictToL hL u hu (φ₁ * φ₂) x =
              restrictToL hL u hu φ₁ (restrictToL hL u hu φ₂ x) := by
            change (φ₁.1 (φ₂.1 (SemidirectProduct.inl x))).left =
              (φ₁.1 (SemidirectProduct.inl (φ₂.1 (SemidirectProduct.inl x)).left)).left
            have hr : (φ₂.1 (SemidirectProduct.inl x)).right = 1 := by
              obtain ⟨m, hm⟩ := hL x
              have hp1 : (φ₂.1 (SemidirectProduct.inl x)).right ^ (p ^ m) = 1 := by
                have h1' : (SemidirectProduct.inl (G := Subgroup.zpowers u)
                    (φ := (Subgroup.zpowers u).subtype) x) ^ (p ^ m) = 1 := by
                  rw [← map_pow, hm, map_one]
                simpa [map_pow, map_one] using
                  congrArg (fun z => SemidirectProduct.rightHom (φ₂.1 z)) h1'
              have hp2 : (φ₂.1 (SemidirectProduct.inl x)).right ^ (orderOf u) = 1 := by
                apply Subtype.ext
                rcases (φ₂.1 (SemidirectProduct.inl x)).right.2 with ⟨k, hk⟩
                simp only [Subgroup.coe_pow, Subgroup.coe_one, ← hk]
                rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
                  pow_orderOf_eq_one, one_zpow]
              exact orderOf_eq_one_iff.mp
                (Nat.eq_one_of_dvd_coprimes (hu.pow_right m)
                  (orderOf_dvd_of_pow_eq_one hp2) (orderOf_dvd_of_pow_eq_one hp1))
            have heq : φ₂.1 (SemidirectProduct.inl x) =
                SemidirectProduct.inl (φ₂.1 (SemidirectProduct.inl x)).left :=
              SemidirectProduct.ext rfl hr
            exact congrArg (fun z => (φ₁.1 z).left) heq
          rw [hcomp, h6, h3]
          group⟩⟩

/-- The stabilizer `Aut(L, u)_{\overline{(P, eP, π)}}`. -/
def StabAut {p : ℕ} {k G : Type} [Field k] [Group G]
    (D : Subgroup G) (eD : MonoidAlgebra k G) (P : Subgroup D)
    {L : Type} [Group L] [Fintype L]
    (hL : IsPGroup p L) (u : MulAut L) (hu : Nat.Coprime (orderOf u) p)
    (π : PSet p D eD P u) : Subgroup (AutPair L u) where
  carrier := { φ | ∃ g : G,
    conjSubgroup g (P.map D.subtype) = P.map D.subtype ∧
    conjAlg g (subpairBlock p D eD P) = subpairBlock p D eD P ∧
    ∀ x : L, g * ((π.1 (restrictToL hL u hu φ x) : D) : G) * g⁻¹ = ((π.1 x : D) : G) }
  one_mem' := ⟨1, by ext x; simp [conjSubgroup],
    by
      have h : (MulAut.conj (1 : G)).toMonoidHom = MonoidHom.id G := by ext x; simp
      rw [conjAlg, h, MonoidAlgebra.mapDomainRingHom_id]; rfl,
    fun x => by simp [restrictToL]⟩
  mul_mem' := fun {φ₁ φ₂} ⟨g₁, h1, h2, h3⟩ ⟨g₂, h4, h5, h6⟩ => ⟨g₂ * g₁, by
    ext x
    simp only [conjSubgroup, Subgroup.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha1 : g₁ * a * g₁⁻¹ ∈ P.map D.subtype := by rw [← h1]; exact ⟨a, ha, rfl⟩
      have ha2 : g₂ * (g₁ * a * g₁⁻¹) * g₂⁻¹ ∈ P.map D.subtype := by
        rw [← h4]; exact ⟨_, ha1, rfl⟩
      have hmul : (MulAut.conj (g₂ * g₁)).toMonoidHom a = g₂ * (g₁ * a * g₁⁻¹) * g₂⁻¹ := by
        change (g₂ * g₁) * a * (g₂ * g₁)⁻¹ = _; group
      rwa [hmul]
    · intro hx
      have hx1 : x ∈ conjSubgroup g₂ (P.map D.subtype) := h4.symm ▸ hx
      rcases hx1 with ⟨b, hb, hbx⟩
      have hb1 : b ∈ conjSubgroup g₁ (P.map D.subtype) := h1.symm ▸ hb
      rcases hb1 with ⟨a, ha, hab⟩
      have hbx' : g₂ * b * g₂⁻¹ = x := hbx
      have hab' : g₁ * a * g₁⁻¹ = b := hab
      refine ⟨a, ha, ?_⟩
      change (g₂ * g₁) * a * (g₂ * g₁)⁻¹ = x
      rw [← hbx', ← hab']; group,
    by
      have hmul : (MulAut.conj (g₂ * g₁)).toMonoidHom =
          (MulAut.conj g₂).toMonoidHom.comp (MulAut.conj g₁).toMonoidHom := by
        ext x; change (g₂ * g₁) * x * (g₂ * g₁)⁻¹ = g₂ * (g₁ * x * g₁⁻¹) * g₂⁻¹; group
      rw [conjAlg, hmul, MonoidAlgebra.mapDomainRingHom_comp, RingHom.comp_apply]
      change conjAlg g₂ (conjAlg g₁ (subpairBlock p D eD P)) = subpairBlock p D eD P
      rw [h2, h5],
    fun x => by
      have hcomp : restrictToL hL u hu (φ₁ * φ₂) x =
          restrictToL hL u hu φ₁ (restrictToL hL u hu φ₂ x) := by
        change (φ₁.1 (φ₂.1 (SemidirectProduct.inl x))).left =
          (φ₁.1 (SemidirectProduct.inl (φ₂.1 (SemidirectProduct.inl x)).left)).left
        have hr : (φ₂.1 (SemidirectProduct.inl x)).right = 1 := by
          obtain ⟨m, hm⟩ := hL x
          have hp1 : (φ₂.1 (SemidirectProduct.inl x)).right ^ (p ^ m) = 1 := by
            have h1' : (SemidirectProduct.inl (G := Subgroup.zpowers u)
                (φ := (Subgroup.zpowers u).subtype) x) ^ (p ^ m) = 1 := by
              rw [← map_pow, hm, map_one]
            simpa [map_pow, map_one] using
              congrArg (fun z => SemidirectProduct.rightHom (φ₂.1 z)) h1'
          have hp2 : (φ₂.1 (SemidirectProduct.inl x)).right ^ (orderOf u) = 1 := by
            apply Subtype.ext
            rcases (φ₂.1 (SemidirectProduct.inl x)).right.2 with ⟨k, hk⟩
            simp only [Subgroup.coe_pow, Subgroup.coe_one, ← hk]
            rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
              pow_orderOf_eq_one, one_zpow]
          exact orderOf_eq_one_iff.mp
            (Nat.eq_one_of_dvd_coprimes (hu.pow_right m)
              (orderOf_dvd_of_pow_eq_one hp2) (orderOf_dvd_of_pow_eq_one hp1))
        have heq : φ₂.1 (SemidirectProduct.inl x) =
            SemidirectProduct.inl (φ₂.1 (SemidirectProduct.inl x)).left :=
          SemidirectProduct.ext rfl hr
        exact congrArg (fun z => (φ₁.1 z).left) heq
      rw [hcomp]
      calc (g₂ * g₁) * ((π.1 (restrictToL hL u hu φ₁ (restrictToL hL u hu φ₂ x)) : D) : G) *
            (g₂ * g₁)⁻¹
          = g₂ * (g₁ * ((π.1 (restrictToL hL u hu φ₁ (restrictToL hL u hu φ₂ x)) : D) : G) *
              g₁⁻¹) * g₂⁻¹ := by group
        _ = g₂ * ((π.1 (restrictToL hL u hu φ₂ x) : D) : G) * g₂⁻¹ := by rw [h3]
        _ = ((π.1 x : D) : G) := h6 x⟩
  inv_mem' := fun {φ} ⟨g, h1, h2, h3⟩ => ⟨g⁻¹, by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have : y ∈ conjSubgroup g (P.map D.subtype) := h1.symm ▸ hy
      rcases this with ⟨z, hz, hzy⟩
      have hzy' : g * z * g⁻¹ = y := hzy
      rw [← hzy']
      simpa [mul_assoc] using hz
    · intro hx
      refine ⟨g * x * g⁻¹, ?_, by change g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ = x; group⟩
      rw [← h1]
      exact ⟨x, hx, rfl⟩,
    by
      have h := congrArg (conjAlg g⁻¹) h2
      have hcomp : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom =
          MonoidHom.id G := by ext x; change g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ = x; group
      have hcancel : conjAlg g⁻¹ (conjAlg g (subpairBlock p D eD P)) = subpairBlock p D eD P := by
        simp only [conjAlg, ← RingHom.comp_apply, ← MonoidAlgebra.mapDomainRingHom_comp,
          hcomp, MonoidAlgebra.mapDomainRingHom_id, RingHom.id_apply]
      rw [hcancel] at h
      exact h.symm,
    fun x => by
      have hx := h3 (restrictToL hL u hu φ⁻¹ x)
      have hinv : restrictToL hL u hu φ (restrictToL hL u hu φ⁻¹ x) = x := by
        change (φ.1 (SemidirectProduct.inl (φ.1.symm (SemidirectProduct.inl x)).left)).left = x
        have hr : (φ.1.symm (SemidirectProduct.inl x)).right = 1 := by
          obtain ⟨m, hm⟩ := hL x
          have hp1 : (φ.1.symm (SemidirectProduct.inl x)).right ^ (p ^ m) = 1 := by
            have h1' : (SemidirectProduct.inl (G := Subgroup.zpowers u)
                (φ := (Subgroup.zpowers u).subtype) x) ^ (p ^ m) = 1 := by
              rw [← map_pow, hm, map_one]
            simpa [map_pow, map_one] using
              congrArg (fun z => SemidirectProduct.rightHom (φ.1.symm z)) h1'
          have hp2 : (φ.1.symm (SemidirectProduct.inl x)).right ^ (orderOf u) = 1 := by
            apply Subtype.ext
            rcases (φ.1.symm (SemidirectProduct.inl x)).right.2 with ⟨k, hk⟩
            simp only [Subgroup.coe_pow, Subgroup.coe_one, ← hk]
            rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
              pow_orderOf_eq_one, one_zpow]
          exact orderOf_eq_one_iff.mp
            (Nat.eq_one_of_dvd_coprimes (hu.pow_right m)
              (orderOf_dvd_of_pow_eq_one hp2) (orderOf_dvd_of_pow_eq_one hp1))
        have heq : SemidirectProduct.inl (φ.1.symm (SemidirectProduct.inl x)).left =
            φ.1.symm (SemidirectProduct.inl x) :=
          SemidirectProduct.ext rfl hr.symm
        rw [heq, φ.1.apply_symm_apply]
        rfl
      rw [hinv] at hx
      calc g⁻¹ * ((π.1 (restrictToL hL u hu φ⁻¹ x) : D) : G) * (g⁻¹)⁻¹
          = g⁻¹ * (g * ((π.1 x : D) : G) * g⁻¹) * g := by rw [← hx]; group
        _ = ((π.1 x : D) : G) := by group⟩

/-- `PIM(kC_G(P)eP, u)`: isomorphism classes of PIMs of `kC_G(P)eP` fixed by `π ∘ u ∘ π⁻¹`. -/
def PIMFixedSet (p : ℕ) {k G : Type} [Field k] [Group G]
    (D : Subgroup G) (eD : MonoidAlgebra k G) (P : Subgroup D)
    {L : Type} [Group L] (u : MulAut L) (π : PSet p D eD P u) :
    Set (PIMClass k G (P.map D.subtype) (subpairBlock p D eD P)) :=
  { U | ∀ (g : G)
      (hg : conjSubgroup g (P.map D.subtype) = P.map D.subtype ∧
            conjAlg g (subpairBlock p D eD P) = subpairBlock p D eD P),
      (∀ x : L, ((π.1 (u x) : D) : G) = g * ((π.1 x : D) : G) * g⁻¹) →
      conjPIMClass g hg U = U }

/-- Right action of `Aut(L, u)_{\overline{(P, eP, π)}}` on `PIMClass k G P eP`. -/
noncomputable def pimStabAction {p : ℕ} {k G : Type} [Field k] [Group G]
    (D : Subgroup G) (eD : MonoidAlgebra k G) (P : Subgroup D)
    {L : Type} [Group L] [Fintype L]
    (hL : IsPGroup p L) (u : MulAut L) (hu : Nat.Coprime (orderOf u) p)
    (π : PSet p D eD P u)
    (U : PIMClass k G (P.map D.subtype) (subpairBlock p D eD P))
    (φ : StabAut D eD P hL u hu π) :
    PIMClass k G (P.map D.subtype) (subpairBlock p D eD P) :=
  let g := Classical.choose φ.2
  let hg := Classical.choose_spec φ.2
  conjPIMClass g ⟨hg.1, hg.2.1⟩ U

/-- Multiplicity `m(S_{L, u, V}, FT^Delta_{(G, b)})` via Theorem 2.2 of arXiv:2509.14682. -/
noncomputable def blockMultiplicity (p : ℕ) {k F G : Type} [Field k] [Field F]
    [Group G] [Fintype G]
    (D : Subgroup G) (eD : MonoidAlgebra k G)
    (L : Type) [Group L] [Fintype L] (hL : IsPGroup p L)
    (u : MulAut L) (hu : Nat.Coprime (orderOf u) p)
    (V : Type) [AddCommGroup V] [Module F V] [Module (MonoidAlgebra F (OutPair L u)) V] : ℕ :=
  letI := Classical.decEq G
  letI := Classical.decEq L
  letI : Fintype (Subgroup D) := Fintype.ofFinite (Subgroup D)
  letI := Classical.decRel (fusionClassSetoid p (k := k) D eD).r
  letI : Fintype (Quotient (fusionClassSetoid p (k := k) D eD)) :=
    Quotient.fintype (fusionClassSetoid p (k := k) D eD)
  ∑ q : Quotient (fusionClassSetoid p (k := k) D eD),
    let P := q.out
    letI : Finite (PSet p D eD P u) := by
      have : Finite (L ≃* P) := Finite.of_injective (fun f : L ≃* P => (f : L → P))
        (fun f g h => MulEquiv.ext (congrFun h))
      exact Subtype.finite
    letI : Fintype (PSet p D eD P u) := Fintype.ofFinite (PSet p D eD P u)
    letI := Classical.decRel (pSetOrbitSetoid (k := k) D eD P hL u hu).r
    letI : Fintype (Quotient (pSetOrbitSetoid (k := k) D eD P hL u hu)) :=
      Quotient.fintype (pSetOrbitSetoid (k := k) D eD P hL u hu)
    ∑ r : Quotient (pSetOrbitSetoid (k := k) D eD P hL u hu),
      let π := r.out
      Module.finrank F
        (BalancedTensorSub F (PIMFixedSet p D eD P u π)
          (pimStabAction D eD P hL u hu π)
          V (fun φ v => (MonoidAlgebra.single (QuotientGroup.mk φ.1 : OutPair L u) (1 : F)) • v))

/-- Two group-block pairs `(G, b)` and `(H, c)` with maximal Brauer pairs `(D, eD)` and
`(E, eE)` are functorially equivalent over `F` iff for every `D^Delta`-pair `(L, u)` and
every finite-dimensional simple `F Out(L, u)`-module `V`, the multiplicities of `S_{L, u, V}`
in `FT^Delta_{(G, b)}` and `FT^Delta_{(H, c)}` are equal (arXiv:2509.14682, Section 2.1(d)
and Theorem 2.2). -/
def FunctoriallyEquivalent (p : ℕ) (k F G H : Type) [Field k] [Field F]
    [Group G] [Fintype G] [Group H] [Fintype H]
    (D : Subgroup G) (eD : MonoidAlgebra k G)
    (E : Subgroup H) (eE : MonoidAlgebra k H) : Prop :=
  ∀ (L : Type) [Group L] [Fintype L] (hL : IsPGroup p L)
    (u : MulAut L) (hu : Nat.Coprime (orderOf u) p)
    (V : Type) [AddCommGroup V] [Module F V]
    [Module (MonoidAlgebra F (OutPair L u)) V]
    [IsScalarTower F (MonoidAlgebra F (OutPair L u)) V],
    FiniteDimensional F V →
    IsSimpleModule (MonoidAlgebra F (OutPair L u)) V →
    blockMultiplicity p (k := k) (F := F) D eD L hL u hu V =
    blockMultiplicity p (k := k) (F := F) E eE L hL u hu V

/-- Open question of Boltje, Bouc, and Yilmaz (arXiv:2509.14682):
Must two group-block pairs `(G, b)` and `(H, c)` (with arbitrary defect groups) that are
functorially equivalent over an algebraically closed field `F` of characteristic 0 have
isomorphic fusion systems? -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime]
      (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
      (F : Type) [Field F] [CharZero F] [IsAlgClosed F]
      (G H : Type) [Group G] [Fintype G] [Group H] [Fintype H]
      (b : MonoidAlgebra k G) (c : MonoidAlgebra k H)
      (D : Subgroup G) (eD : MonoidAlgebra k G)
      (E : Subgroup H) (eE : MonoidAlgebra k H),
      IsBlockIdempotent b →
      IsBlockIdempotent c →
      IsMaximalBlockBrauerPair p b D eD →
      IsMaximalBlockBrauerPair p c E eE →
      FunctoriallyEquivalent p k F G H D eD E eE →
      IsomorphicFusionSystems p D eD E eE := by
  sorry

end OMA.S_arxiv_2509_14682
