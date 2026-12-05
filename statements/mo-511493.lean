import Mathlib

/-!
# A combinatorial coincidence between modular representations and Sylow subgroups

Source: https://mathoverflow.net/questions/511493 (Kenta Suzuki, 21 May 2026).

Let $p$ be a prime and let $n = \sum_{i=0}^k a_i p^i$ ($0 \le a_i < p$) be its base-$p$ expansion.
1. **Steinberg's Tensor Product Theorem** decomposes the irreducible $\mathrm{SL}_2$-module of
   highest weight $n$ in characteristic $p$ as $\bigotimes_{i=0}^k L_{a_i}^{(i)}$, where
   $L_{a_i} = \operatorname{Sym}^{a_i}(K^2)$ and $(-)^{(i)}$ is the $i$-th Frobenius twist.
2. **Weir's Theorem (1955)** decomposes a Sylow $p$-subgroup of the symmetric group $S_n$ as
   $P_n \cong \prod_{i=0}^k P_i^{a_i}$, where $P_0 = \{1\} \le S_1$ and
   $P_{j+1} = P_j \wr C_p \le S_{p^{j+1}}$.

We formalize the Schur–Weyl tensor-space link connecting these two theorems:
1. **Weir's Sylow $p$-subgroups:** `weirSylow p j ≤ Equiv.Perm (Fin (p ^ j))` has order
   $p^{v_p((p^j)!)}$, acts transitively on `Fin (p ^ j)`, and every non-constant function on
   `Fin (p ^ j)` has orbit size divisible by $p$; moreover, the block-product subgroup
   `weirSylowN p k a ≤ Equiv.Perm (Fin n)` is isomorphic to $\prod_{i=0}^k P_i^{a_i}$ and has
   order $p^{v_p(n!)}$ (a Sylow $p$-subgroup of $S_n$).
2. **Frobenius twists from Sylow coinvariants:** On the tensor power $V^{\otimes p^i}$ of
   $V = K^2$ in characteristic $p$, the diagonal map $v \mapsto [v^{\otimes p^i}]$ into the
   $P_i$-coinvariants is additive, $p^i$-Frobenius-semilinear, and $\mathrm{SL}_2(K)$-equivariant.
3. **Steinberg tensor-product factorization:** The canonical $\mathrm{SL}_2(K)$-equivariant map
   from the Steinberg tensor product $\bigotimes_{i=0}^k \operatorname{Sym}^{a_i}(V^{(i)})$ into
   $\operatorname{Sym}^n(V) \subseteq K[X_0, X_1]$ factors through the $P_n$-coinvariants
   $(V^{\otimes n})_{P_n}$, is injective, has $\mathrm{SL}_2(K)$-invariant image, and has
   image dimension $\prod_{i=0}^k (a_i + 1)$.
-/

namespace OMA.S_mo_511493

/-- Canonical bijection `Fin p × Fin (p ^ j) ≃ Fin (p ^ (j + 1))`. -/
def finPowEquiv (p j : ℕ) : Fin p × Fin (p ^ j) ≃ Fin (p ^ (j + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ' p j).symm)

/-- Wreath-product permutation `(q, r) ↦ (q + c, σ q r)` transported to `Fin (p ^ (j + 1))`. -/
def wreathPerm (p j : ℕ) [NeZero p] (c : Fin p)
    (σ : Fin p → Equiv.Perm (Fin (p ^ j))) : Equiv.Perm (Fin (p ^ (j + 1))) :=
  (finPowEquiv p j).permCongr
    { toFun := fun qr => (qr.1 + c, σ qr.1 qr.2)
      invFun := fun qr => (qr.1 - c, (σ (qr.1 - c))⁻¹ qr.2)
      left_inv := fun ⟨q, r⟩ => by simp
      right_inv := fun ⟨q, r⟩ => by simp }

/-- Weir's iterated wreath product $P_j \le S_{p^j}$: $P_0 = \{1\}$ and $P_{j+1} = P_j \wr C_p$. -/
def weirSylow (p : ℕ) [NeZero p] : (j : ℕ) → Subgroup (Equiv.Perm (Fin (p ^ j)))
  | 0 => ⊥
  | j + 1 =>
    { carrier := {τ | ∃ (c : Fin p) (σ : Fin p → Equiv.Perm (Fin (p ^ j))),
        (∀ q, σ q ∈ weirSylow p j) ∧ τ = wreathPerm p j c σ}
      one_mem' := ⟨0, fun _ => 1, fun _ => (weirSylow p j).one_mem, by
        ext x
        obtain ⟨⟨q, r⟩, rfl⟩ := (finPowEquiv p j).surjective x
        simp [wreathPerm]⟩
      mul_mem' := by
        rintro _ _ ⟨c₁, σ₁, h₁, rfl⟩ ⟨c₂, σ₂, h₂, rfl⟩
        refine ⟨c₂ + c₁, fun q => σ₁ (q + c₂) * σ₂ q,
          fun q => (weirSylow p j).mul_mem (h₁ _) (h₂ _), ?_⟩
        ext x
        obtain ⟨⟨q, r⟩, rfl⟩ := (finPowEquiv p j).surjective x
        simp [wreathPerm, add_assoc]
      inv_mem' := by
        rintro _ ⟨c, σ, h, rfl⟩
        refine ⟨-c, fun q => (σ (q - c))⁻¹, fun q => (weirSylow p j).inv_mem (h _), ?_⟩
        ext x
        obtain ⟨⟨q, r⟩, rfl⟩ := (finPowEquiv p j).surjective x
        rw [Equiv.Perm.inv_def]
        congr 1
        rw [Equiv.symm_apply_eq]
        simp [wreathPerm, sub_eq_add_neg] }

/-- The integer $n = \sum_{i=0}^k a_i p^i$ represented by base-$p$ digits `a`. -/
def basePVal (p k : ℕ) (a : Fin (k + 1) → ℕ) : ℕ :=
  ∑ i : Fin (k + 1), a i * p ^ (i : ℕ)

/-- Block index set $\bigsqcup_{i=0}^k (\mathrm{Fin}(a_i) \times \mathrm{Fin}(p^i))$ of size `basePVal p k a`. -/
abbrev BlockIndex (p k : ℕ) (a : Fin (k + 1) → ℕ) : Type :=
  Σ i : Fin (k + 1), Fin (a i) × Fin (p ^ (i : ℕ))

/-- Canonical equivalence between `BlockIndex p k a` and `Fin (basePVal p k a)`. -/
noncomputable def blockEquiv (p k : ℕ) (a : Fin (k + 1) → ℕ) :
    BlockIndex p k a ≃ Fin (basePVal p k a) :=
  Fintype.equivFinOfCardEq (by simp [BlockIndex, basePVal])

/-- Block-diagonal permutation acting independently on each `(i, r)`-block of size $p^i$. -/
def blockPerm (p k : ℕ) (a : Fin (k + 1) → ℕ)
    (σ : (i : Fin (k + 1)) → Fin (a i) → Equiv.Perm (Fin (p ^ (i : ℕ)))) :
    Equiv.Perm (BlockIndex p k a) where
  toFun x := ⟨x.1, x.2.1, σ x.1 x.2.1 x.2.2⟩
  invFun x := ⟨x.1, x.2.1, (σ x.1 x.2.1)⁻¹ x.2.2⟩
  left_inv x := by simp
  right_inv x := by simp

/-- Weir's block-product Sylow $p$-subgroup $P_n \le S_n$ for $n = \sum_{i=0}^k a_i p^i$. -/
noncomputable def weirSylowN (p k : ℕ) [NeZero p] (a : Fin (k + 1) → ℕ) :
    Subgroup (Equiv.Perm (Fin (basePVal p k a))) where
  carrier := {τ | ∃ σ : (i : Fin (k + 1)) → Fin (a i) → Equiv.Perm (Fin (p ^ (i : ℕ))),
    (∀ (i : Fin (k + 1)) (r : Fin (a i)), σ i r ∈ weirSylow p (i : ℕ)) ∧
      τ = (blockEquiv p k a).permCongr (blockPerm p k a σ)}
  one_mem' := ⟨fun _ _ => 1, fun i _ => (weirSylow p (i : ℕ)).one_mem, by
    ext x
    obtain ⟨y, rfl⟩ := (blockEquiv p k a).surjective x
    simp [blockPerm]⟩
  mul_mem' := by
    rintro _ _ ⟨σ₁, h₁, rfl⟩ ⟨σ₂, h₂, rfl⟩
    refine ⟨fun i r => σ₁ i r * σ₂ i r, fun i r => (weirSylow p (i : ℕ)).mul_mem (h₁ i r) (h₂ i r), ?_⟩
    ext x
    obtain ⟨y, rfl⟩ := (blockEquiv p k a).surjective x
    simp [blockPerm]
  inv_mem' := by
    rintro _ ⟨σ, h, rfl⟩
    refine ⟨fun i r => (σ i r)⁻¹, fun i r => (weirSylow p (i : ℕ)).inv_mem (h i r), ?_⟩
    refine Equiv.ext fun x => ?_
    obtain ⟨y, rfl⟩ := (blockEquiv p k a).surjective x
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
    simp [blockPerm]

/-- Concrete model of the $m$-th tensor power $(K^2)^{\otimes m}$ as functions `(Fin m → Fin 2) → K`. -/
abbrev TensorPow (K : Type*) (m : ℕ) : Type _ := (Fin m → Fin 2) → K

/-- Pure tensor $v_0 \otimes \cdots \otimes v_{m-1} \in (K^2)^{\otimes m}$. -/
def pureTensor {K : Type*} [CommRing K] {m : ℕ} (v : Fin m → (Fin 2 → K)) : TensorPow K m :=
  fun w => ∏ r : Fin m, v r (w r)

/-- Place-permutation action of $S_m$ on $(K^2)^{\otimes m}$. -/
def permAct {K : Type*} {m : ℕ} (σ : Equiv.Perm (Fin m)) (f : TensorPow K m) : TensorPow K m :=
  fun w => f (w ∘ σ)

/-- Diagonal action of $\mathrm{SL}_2(K)$ on $(K^2)^{\otimes m}$. -/
def slAct {K : Type*} [CommRing K] {m : ℕ} (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    TensorPow K m →ₗ[K] TensorPow K m where
  toFun f w := ∑ u : Fin m → Fin 2, (∏ r : Fin m, g.1 (w r) (u r)) * f u
  map_add' f₁ f₂ := by
    ext w
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext w
    simp [Finset.mul_sum, mul_left_comm]

/-- Coinvariant relation submodule spanned by $\{\sigma \cdot f - f : \sigma \in H\}$. -/
def coinvRel (K : Type*) [CommRing K] (m : ℕ) (H : Subgroup (Equiv.Perm (Fin m))) :
    Submodule K (TensorPow K m) :=
  Submodule.span K {x | ∃ (σ : H) (f : TensorPow K m), x = permAct σ.1 f - f}

/-- The $H$-coinvariants $(K^2)^{\otimes m}_H$. -/
abbrev Coinv (K : Type*) [CommRing K] (m : ℕ) (H : Subgroup (Equiv.Perm (Fin m))) : Type _ :=
  TensorPow K m ⧸ coinvRel K m H

/-- Induced $\mathrm{SL}_2(K)$ action on the $H$-coinvariants $(K^2)^{\otimes m}_H$ (well-defined by
Schur–Weyl commutativity of the $\mathrm{SL}_2(K)$ and $S_m$ actions). -/
def coinvSlAct {K : Type*} [CommRing K] {m : ℕ} {H : Subgroup (Equiv.Perm (Fin m))}
    (g : Matrix.SpecialLinearGroup (Fin 2) K) : Coinv K m H →ₗ[K] Coinv K m H :=
  Submodule.mapQ (coinvRel K m H) (coinvRel K m H) (slAct g) (by
    rw [coinvRel, Submodule.span_le]
    rintro _ ⟨σ, f, rfl⟩
    change slAct g (permAct σ.1 f - f) ∈ coinvRel K m H
    rw [map_sub]
    have hcomm : slAct g (permAct σ.1 f) = permAct σ.1 (slAct g f) := by
      ext w
      dsimp only [slAct, LinearMap.coe_mk, AddHom.coe_mk, permAct, Function.comp_apply]
      refine Fintype.sum_equiv (Equiv.arrowCongr σ.1 (Equiv.refl (Fin 2))).symm _ _ fun u => ?_
      have hu : (Equiv.arrowCongr σ.1 (Equiv.refl (Fin 2))).symm u = u ∘ σ.1 := by
        ext r; simp [Equiv.arrowCongr]
      rw [hu]
      congr 1
      exact Fintype.prod_equiv σ.1.symm _ _ fun r => by simp
    rw [hcomm]
    exact Submodule.subset_span ⟨σ, slAct g f, rfl⟩)

/-- Diagonal embedding $v \mapsto [v^{\otimes p^i}]$ into the $P_i$-coinvariants. -/
def diagCoinv (K : Type*) [CommRing K] (p : ℕ) [NeZero p] (i : ℕ)
    (v : Fin 2 → K) : Coinv K (p ^ i) (weirSylow p i) :=
  Submodule.Quotient.mk (pureTensor (fun _ => v))

/-- Canonical $S_m$-invariant symmetrization map $(K^2)^{\otimes m} \to K[X_0, X_1]$. -/
noncomputable def symMap (K : Type*) [CommRing K] (m : ℕ) :
    TensorPow K m →ₗ[K] MvPolynomial (Fin 2) K where
  toFun f := ∑ w : Fin m → Fin 2, f w • ∏ r : Fin m, MvPolynomial.X (w r)
  map_add' f₁ f₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c f := by simp [mul_smul, Finset.smul_sum]

/-- Symmetrization factored through the $H$-coinvariants $(K^2)^{\otimes m}_H$. -/
noncomputable def coinvSymMap (K : Type*) [CommRing K] (m : ℕ) (H : Subgroup (Equiv.Perm (Fin m))) :
    Coinv K m H →ₗ[K] MvPolynomial (Fin 2) K :=
  Submodule.liftQ (coinvRel K m H) (symMap K m) (by
    rw [coinvRel, Submodule.span_le]
    rintro _ ⟨σ, f, rfl⟩
    have hinv : symMap K m (permAct σ.1 f) = symMap K m f := by
      dsimp only [symMap, LinearMap.coe_mk, AddHom.coe_mk, permAct]
      refine Fintype.sum_equiv (Equiv.arrowCongr σ.1 (Equiv.refl (Fin 2))).symm _ _ fun w => ?_
      have hw : (Equiv.arrowCongr σ.1 (Equiv.refl (Fin 2))).symm w = w ∘ σ.1 := by
        ext r; simp [Equiv.arrowCongr]
      rw [hw]
      congr 1
      exact Fintype.prod_equiv σ.1.symm _ _ fun r => by simp
    simp [LinearMap.mem_ker, hinv])

/-- Standard $\mathrm{SL}_2(K)$-action on $K[X_0, X_1]$ by algebra automorphisms. -/
noncomputable def slPolyAct {K : Type*} [CommRing K] (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  MvPolynomial.aeval (fun j : Fin 2 => ∑ i : Fin 2, g.1 i j • MvPolynomial.X i)

/-- Concrete model of the Steinberg tensor product $\bigotimes_{i=0}^k \operatorname{Sym}^{a_i}(V^{(i)})$. -/
abbrev SteinbergSpace (k : ℕ) (a : Fin (k + 1) → ℕ) (K : Type*) : Type _ :=
  ((i : Fin (k + 1)) → Fin (a i + 1)) → K

/-- The basis monomial $\prod_{i=0}^k (X_0^{p^i})^{e_i} (X_1^{p^i})^{a_i - e_i}$ in $K[X_0, X_1]$. -/
noncomputable def steinbergBasisPoly (p k : ℕ) (a : Fin (k + 1) → ℕ) (K : Type*) [CommRing K]
    (e : (i : Fin (k + 1)) → Fin (a i + 1)) : MvPolynomial (Fin 2) K :=
  ∏ i : Fin (k + 1),
    (MvPolynomial.X 0 ^ (p ^ (i : ℕ))) ^ (e i : ℕ) *
      (MvPolynomial.X 1 ^ (p ^ (i : ℕ))) ^ (a i - (e i : ℕ))

/-- Canonical $K$-linear map from the Steinberg tensor product into $\operatorname{Sym}^n(K^2) \subseteq K[X_0, X_1]$. -/
noncomputable def steinbergMap (p k : ℕ) (a : Fin (k + 1) → ℕ) (K : Type*) [CommRing K] :
    SteinbergSpace k a K →ₗ[K] MvPolynomial (Fin 2) K where
  toFun c := ∑ e : (i : Fin (k + 1)) → Fin (a i + 1), c e • steinbergBasisPoly p k a K e
  map_add' c₁ c₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r c := by simp [mul_smul, Finset.smul_sum]

/-- Main theorem for MathOverflow 511493 (Weir–Steinberg Schur–Weyl correspondence):
1. Weir's iterated wreath product $P_j \le S_{p^j}$ has Sylow order $p^{v_p((p^j)!)}$, acts
   transitively on `Fin (p ^ j)`, and every non-constant function on `Fin (p ^ j)` has
   $P_j$-orbit size divisible by $p$; moreover, for any base-$p$ expansion
   $n = \sum_{i=0}^k a_i p^i$ ($a_i < p$), $P_n \le S_n$ is isomorphic to
   $\prod_{i=0}^k P_i^{a_i}$ and has Sylow order $p^{v_p(n!)}$.
2. In characteristic $p$, the diagonal map $v \mapsto [v^{\otimes p^i}]$ into the
   $P_i$-coinvariants of $(K^2)^{\otimes p^i}$ is additive, $p^i$-Frobenius-semilinear,
   and $\mathrm{SL}_2(K)$-equivariant.
3. For any field $K$ of characteristic $p$, the Steinberg map into $K[X_0, X_1]$ factors
   through the $P_n$-coinvariants $(K^2)^{\otimes n}_{P_n}$, is injective, has
   $\mathrm{SL}_2(K)$-invariant image, and has image dimension $\prod_{i=0}^k (a_i + 1)$. -/
theorem main :
    (∀ (p : ℕ) [Fact p.Prime] [NeZero p] (j : ℕ),
      Nat.card (weirSylow p j) = p ^ padicValNat p (p ^ j).factorial ∧
      MulAction.IsPretransitive (weirSylow p j) (Fin (p ^ j)) ∧
      ∀ (α : Type) (w : Fin (p ^ j) → α), (∃ x y, w x ≠ w y) →
        p ∣ Nat.card {u : Fin (p ^ j) → α | ∃ σ : weirSylow p j, u = w ∘ σ.1}) ∧
    (∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k : ℕ) (a : Fin (k + 1) → ℕ),
      (∀ i, a i < p) →
      Nat.card (weirSylowN p k a) = p ^ padicValNat p (basePVal p k a).factorial ∧
      Nonempty (weirSylowN p k a ≃* ∀ i : Fin (k + 1), Fin (a i) → weirSylow p i)) ∧
    (∀ (p : ℕ) [Fact p.Prime] [NeZero p] (K : Type) [CommRing K] [CharP K p] (i : ℕ),
      (∀ v w : Fin 2 → K, diagCoinv K p i (v + w) = diagCoinv K p i v + diagCoinv K p i w) ∧
      (∀ (c : K) (v : Fin 2 → K), diagCoinv K p i (c • v) = (c ^ (p ^ i)) • diagCoinv K p i v) ∧
      (∀ (g : Matrix.SpecialLinearGroup (Fin 2) K) (v : Fin 2 → K),
        diagCoinv K p i (g.1.mulVec v) = coinvSlAct g (diagCoinv K p i v))) ∧
    (∀ (p : ℕ) [Fact p.Prime] [NeZero p] (K : Type) [Field K] [CharP K p]
      (k : ℕ) (a : Fin (k + 1) → ℕ), (∀ i, a i < p) →
      (∃ lift : SteinbergSpace k a K →ₗ[K] Coinv K (basePVal p k a) (weirSylowN p k a),
        (coinvSymMap K (basePVal p k a) (weirSylowN p k a)).comp lift = steinbergMap p k a K) ∧
      Function.Injective (steinbergMap p k a K) ∧
      (∀ (g : Matrix.SpecialLinearGroup (Fin 2) K) (x : MvPolynomial (Fin 2) K),
        x ∈ LinearMap.range (steinbergMap p k a K) →
        slPolyAct g x ∈ LinearMap.range (steinbergMap p k a K)) ∧
      Module.finrank K (LinearMap.range (steinbergMap p k a K)) =
        ∏ i : Fin (k + 1), (a i + 1)) := by
  sorry

end OMA.S_mo_511493
