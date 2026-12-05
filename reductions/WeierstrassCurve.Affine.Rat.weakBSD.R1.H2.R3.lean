import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1
import Mathlib

/-! A single-level Galois orbit criterion, using the affine orbit sum. The cocycle evaluations and finite-layer inductive argument build on the merged work of @carterleffen. @vavo independently proposed using necessary splitting-degree divisibility in board note 495028. -/

namespace BSDCompactH1Torsion

open scoped BigOperators
open CategoryTheory Limits ContinuousCohomology TopRep

/-- Summation over the affine orbit of the cocycle turns its image
cardinality multiple into a coboundary, with witness minus the orbit sum. -/
theorem principal_of_finite_range {G M : Type*} [Group G] [AddCommGroup M]
    (ρ : G → M →+ M) (z : G → M) (hz : ∀ g h, z (g * h) = z g + ρ g (z h))
    (hfin : (Set.range z).Finite) :
    ∃ a : M, ∀ g, Nat.card (Set.range z) • z g = ρ g a - a := by
  classical
  let S := Set.range z
  let : Fintype S := hfin.fintype
  refine ⟨-(∑ t : S, t.val), fun g ↦ ?_⟩
  let T (t : S) : S := ⟨z g + ρ g t.val, by
    obtain ⟨h, hh⟩ := t.property
    exact ⟨g * h, by rw [hz, hh]⟩⟩
  have sur : Function.Surjective T := by
    rintro ⟨x, h, rfl⟩
    refine ⟨⟨z (g⁻¹ * h), Set.mem_range_self _⟩, Subtype.ext ?_⟩
    change z g + ρ g (z (g⁻¹ * h)) = z h
    rw [← hz, mul_inv_cancel_left]
  have perm : (∑ t : S, (z g + ρ g t.val)) = ∑ t : S, t.val :=
    Fintype.sum_bijective T ⟨Finite.injective_iff_surjective.mpr sur, sur⟩ _ _ (fun _ ↦ rfl)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ← map_sum, ← Nat.card_eq_fintype_card] at perm
  rw [map_neg]
  linear_combination (norm := abel) perm

section Cohomology

variable {k G : Type*} [Ring k] [TopologicalSpace k] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (X : TopRep k G)

private theorem iCycles_inj : Function.Injective ((homogeneousCochains X).iCycles 1) := by
  let K := homogeneousCochains X
  let h₁ := K.cyclesIsKernel 1 2 (by simp)
  let h₂ := TopModuleCat.isLimitKer (K.d 1 2)
  let e := IsLimit.conePointUniqueUpToIso h₁ h₂
  have he : CategoryStruct.comp e.hom (TopModuleCat.kerι (K.d 1 2)) = K.iCycles 1 :=
    IsLimit.conePointUniqueUpToIso_hom_comp h₁ h₂ WalkingParallelPair.zero
  intro x y hxy
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  apply Subtype.ext
  exact (ConcreteCategory.congr_hom he x).trans (hxy.trans (ConcreteCategory.congr_hom he y).symm)

private theorem d_one (F : (homogeneousCochains X).X 1) (x y z : G) :
    (((homogeneousCochains X).d 1 2).hom F).1 x y z = F.1 y z - (F.1 x z - F.1 x y) := by
  rw [homogeneousCochains.d_apply]
  rfl

private theorem boundary_of_cycle (K : CochainComplex (TopModuleCat k) ℕ) (i : ℕ)
    (z : K.cycles i) : K.d i (i + 1) (K.iCycles i z) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d i (i + 1)) z

private theorem homogeneous_value (z : cocycles X 1) (x y : G) :
    ((homogeneousCochains X).iCycles 1 z).1 x y =
      (((homogeneousCochains X).iCycles 1 z).1 1) y - (((homogeneousCochains X).iCycles 1 z).1 1) x := by
  have h0 := boundary_of_cycle (homogeneousCochains X) 1 z
  have heval := d_one X ((homogeneousCochains X).iCycles 1 z) 1 x y
  have hzero : (((homogeneousCochains X).d 1 2).hom
      ((homogeneousCochains X).iCycles 1 z)).1 1 x y = 0 :=
    congrArg (fun c ↦ c.1 1 x y) h0
  rw [hzero] at heval
  change _ = ((homogeneousCochains X).iCycles 1 z).1 1 y -
    ((homogeneousCochains X).iCycles 1 z).1 1 x
  exact sub_eq_zero.mp heval.symm

theorem representative_mul (z : cocycles X 1) (g h : G) :
    (((homogeneousCochains X).iCycles 1 z).1 1) (g * h) = (((homogeneousCochains X).iCycles 1 z).1 1) g + X.ρ g ((((homogeneousCochains X).iCycles 1 z).1 1) h) := by
  let F := (homogeneousCochains X).iCycles 1 z
  have he : X.ρ g (F.1 (g⁻¹ * g) (g⁻¹ * (g * h))) = F.1 g (g * h) :=
    DFunLike.congr_fun (DFunLike.congr_fun (F.2 g) g) (g * h)
  rw [inv_mul_cancel, inv_mul_cancel_left] at he
  change X.ρ g ((((homogeneousCochains X).iCycles 1 z).1 1) h) = _ at he
  exact (eq_add_of_sub_eq' ((homogeneous_value X z g (g * h)).symm.trans he.symm))

private theorem killed_of_principal (z : cocycles X 1) (n : ℕ) (a : X)
    (hz : ∀ g, n • (((homogeneousCochains X).iCycles 1 z).1 1) g = X.ρ g a - a) : n • π X 1 z = 0 := by
  let K := homogeneousCochains X
  let f : C(G, X) := n • (((homogeneousCochains X).iCycles 1 z).1 1) + ContinuousMap.const G a
  have hf (g : G) : f g = X.ρ g a := by
    change n • (((homogeneousCochains X).iCycles 1 z).1 1) g + a = _
    rw [hz, sub_add_cancel]
  have hmem : f ∈ ((TopRep.resolution' X).X 0).ρ.invariants := by
    intro g
    ext x
    change X.ρ g (f (g⁻¹ * x)) = f x
    rw [hf, hf, ← show X.ρ (g * (g⁻¹ * x)) a = X.ρ g (X.ρ (g⁻¹ * x) a) by
      rw [map_mul]; rfl, mul_inv_cancel_left]
  let b : K.X 0 := ⟨f, hmem⟩
  have hb : K.toCycles 0 1 b = n • z := by
    apply iCycles_inj X
    rw [show K.iCycles 1 (K.toCycles 0 1 b) = K.d 0 1 b from
      ConcreteCategory.congr_hom (K.toCycles_i 0 1) b, map_nsmul]
    apply Subtype.ext
    ext x y
    have hd : (K.d 0 1 b).1 x y = f y - f x := by rw [homogeneousCochains.d_apply]; rfl
    change (K.d 0 1 b).1 x y = n • (K.iCycles 1 z).1 x y
    rw [hd, homogeneous_value X z x y, nsmul_sub]
    change (n • (((homogeneousCochains X).iCycles 1 z).1 1) y + a) - (n • (((homogeneousCochains X).iCycles 1 z).1 1) x + a) = _
    abel
  rw [← map_nsmul, ← hb]
  exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ 0 1) b

/-- The size of a representative's image annihilates its cohomology class. -/
theorem card_range_annihilates (z : cocycles X 1) (h : (Set.range ((((homogeneousCochains X).iCycles 1 z).1 1))).Finite) :
    Nat.card (Set.range ((((homogeneousCochains X).iCycles 1 z).1 1))) • π X 1 z = 0 := by
  obtain ⟨a, ha⟩ := principal_of_finite_range
    (fun g ↦ (X.ρ g).toLinearMap.toAddMonoidHom) _ (representative_mul X z) h
  exact killed_of_principal X z _ a ha

theorem same_of_values {z w : cocycles X 1}
    (h : ∀ g : G, ((homogeneousCochains X).iCycles 1 z).1 1 g = ((homogeneousCochains X).iCycles 1 w).1 1 g) : z = w := by
  apply iCycles_inj X
  apply Subtype.ext
  ext x y
  exact (homogeneous_value X z x y).trans ((congrArg₂ Sub.sub (h y) (h x)).trans
    (homogeneous_value X w x y).symm)

end Cohomology
end BSDCompactH1Torsion

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3

open CategoryTheory ContinuousCohomology TopRep

/-- Finite descent data at level two. On a single finite continuous partition of
the absolute Galois group, every locally trivial class killed by two has an
order-two-valued representative that is constant on each piece. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (b : ℕ) (c : Field.absoluteGaloisGroup ℚ → Fin b) (T : Finset E.galoisRepresentation),
      Continuous c ∧ (∀ a ∈ T, (2 : ℕ) • a = 0) ∧
      ∀ (x : E.tateShafarevich), (2 : ℕ) • x = 0 →
        ∃ (f : Fin b → T) (z : cocycles E.galoisRepresentation 1),
          π E.galoisRepresentation 1 z = x.val ∧
          ∀ g, ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 g = (f (c g)).val

/-- At one level a strict majority of the classes admit a representative
whose orbit cardinality is not divisible by the level modulus. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (n : ℕ) (S : Finset {x : E.tateShafarevich // (2 ^ (n + 1) : ℕ) • x = 0}),
      Nat.card {x : E.tateShafarevich // (2 ^ (n + 1) : ℕ) • x = 0} < 2 * S.card ∧
      ∀ x ∈ S, ∃ z : cocycles E.galoisRepresentation 1,
        π E.galoisRepresentation 1 z = x.val.val ∧
        ¬2 ^ (n + 1) ∣ Nat.card (Set.range (((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1))

theorem pow_smul_of_le {A : Type*} [AddCommGroup A] {m n : ℕ} (h : m ≤ n) (y : A) :
    2 ^ m • 2 ^ (n - m) • y = 2 ^ n • y := by
  rw [smul_smul, ← pow_add, Nat.add_sub_cancel' h]

/-- `A[2 ^ m] ⊆ A[2 ^ n]` for `m ≤ n`. -/
theorem pow_smul_eq_zero_of_le {A : Type*} [AddCommGroup A] {m n : ℕ} (h : m ≤ n) {a : A}
    (ha : 2 ^ m • a = 0) : 2 ^ n • a = 0 := by
  rw [← Nat.sub_add_cancel h, pow_add, mul_smul, ha, smul_zero]

/-- If `A[2]` is finite, every fibre of doubling is finite. -/
theorem fiber_finite {A : Type*} [AddCommGroup A] (hK : {a : A | 2 • a = 0}.Finite) (z : A) :
    {w : A | 2 • w = z}.Finite := by
  by_cases h : ∃ w₀ : A, 2 • w₀ = z
  · obtain ⟨w₀, h₀⟩ := h
    refine (hK.image (w₀ + ·)).subset fun w hw ↦ ⟨w - w₀, ?_, show w₀ + (w - w₀) = w by abel⟩
    change 2 • (w - w₀) = 0
    rw [nsmul_sub, show 2 • w = z from hw, h₀, sub_self]
  · exact Set.finite_empty.subset fun w hw ↦ absurd ⟨w, hw⟩ h

/-- If `A[2]` is finite, every layer `A[2 ^ n]` is finite. -/
theorem layer_finite {A : Type*} [AddCommGroup A] (hK : {a : A | 2 • a = 0}.Finite) (n : ℕ) :
    {a : A | 2 ^ n • a = 0}.Finite := by
  induction n with
  | zero => exact (Set.finite_singleton (0 : A)).subset fun a ha ↦ by simpa using ha
  | succ n ih =>
    refine (ih.preimage' (f := fun a : A ↦ 2 • a) fun b _ ↦ fiber_finite hK b).subset fun a ha ↦ ?_
    change 2 ^ n • 2 • a = 0
    rw [smul_smul, ← pow_succ]
    exact ha

/-- Pigeonhole: a finite set containing, for every `N`, an element divisible by `2 ^ N` contains
an element divisible by every power of `2`. -/
theorem exists_mem_divisible {A : Type*} [AddCommGroup A] {F : Set A} (hF : F.Finite)
    (h : ∀ N : ℕ, ∃ u ∈ F, ∃ y : A, 2 ^ N • y = u) :
    ∃ u ∈ F, ∀ n : ℕ, ∃ y : A, 2 ^ n • y = u := by
  by_contra hc
  have hc' : ∀ u ∈ F, ∃ n : ℕ, ∀ y : A, 2 ^ n • y ≠ u := by
    intro u hu
    by_contra hn
    refine hc ⟨u, hu, fun n ↦ ?_⟩
    by_contra hy
    exact hn ⟨n, fun y hyu ↦ hy ⟨y, hyu⟩⟩
  choose! m hm using hc'
  obtain ⟨M, hM⟩ := (hF.image m).bddAbove
  obtain ⟨u, hu, y, rfl⟩ := h M
  have hle : m (2 ^ M • y) ≤ M := hM ⟨_, hu, rfl⟩
  exact hm _ hu (2 ^ (M - m (2 ^ M • y)) • y) (pow_smul_of_le hle y)

/-- Finite branching: if `A[2]` is finite, every element divisible by all powers of `2` has a
half with the same property. -/
theorem exists_divisible_half {A : Type*} [AddCommGroup A] (hK : {a : A | 2 • a = 0}.Finite)
    {z : A} (hz : ∀ n : ℕ, ∃ y : A, 2 ^ n • y = z) :
    ∃ w : A, (∀ n : ℕ, ∃ y : A, 2 ^ n • y = w) ∧ 2 • w = z := by
  obtain ⟨w, hw, hd⟩ := exists_mem_divisible (fiber_finite hK z) fun N ↦ by
    obtain ⟨y, hy⟩ := hz (N + 1)
    refine ⟨2 ^ N • y, ?_, y, rfl⟩
    change 2 • 2 ^ N • y = z
    rw [smul_smul, ← pow_succ']
    exact hy
  exact ⟨w, hd, hw⟩

/-- If `A[2]` is finite, a nonzero element of `A[2]` divisible by every power of `2` starts a
compatible tower. -/
theorem tower_of_divisible {A : Type*} [AddCommGroup A] (hK : {a : A | 2 • a = 0}.Finite)
    {x : A} (hx0 : x ≠ 0) (hx2 : 2 • x = 0) (hx : ∀ n : ℕ, ∃ y : A, 2 ^ n • y = x) :
    ∃ t : ℕ → A, t 0 ≠ 0 ∧ 2 • t 0 = 0 ∧ ∀ n, 2 • t (n + 1) = t n := by
  choose half hhalf using fun z : {z : A // ∀ n : ℕ, ∃ y : A, 2 ^ n • y = z} ↦
    exists_divisible_half hK z.2
  let t : ℕ → {z : A // ∀ n : ℕ, ∃ y : A, 2 ^ n • y = z} :=
    fun n ↦ Nat.rec ⟨x, hx⟩ (fun _ z ↦ ⟨half z, (hhalf z).1⟩) n
  exact ⟨fun n ↦ (t n).1, hx0, hx2, fun n ↦ (hhalf (t n)).2⟩

/-- **Stationarity from finite `A[2]` and no tower.** For every abelian group `A`: if `A[2]` is
finite and `A` has no compatible `2`-division tower, the counts `#A[2 ^ n]` are eventually
nonzero and constant. -/
theorem stationary_of_finite_of_no_tower {A : Type*} [AddCommGroup A]
    (hK : {a : A | 2 • a = 0}.Finite)
    (hT : ¬ ∃ x : ℕ → A, x 0 ≠ 0 ∧ 2 • x 0 = 0 ∧ ∀ n, 2 • x (n + 1) = x n) :
    ∃ N : ℕ, ∀ n, N ≤ n → Nat.card {a : A // 2 ^ n • a = 0} ≠ 0 ∧
      Nat.card {a : A // 2 ^ (n + 1) • a = 0} = Nat.card {a : A // 2 ^ n • a = 0} := by
  have hstab : ∃ N : ℕ, ∀ n ≥ N, {a : A | 2 ^ (n + 1) • a = 0} ⊆ {a : A | 2 ^ n • a = 0} := by
    by_contra hc
    refine hT ?_
    have hc' : ∀ N : ℕ, ∃ n ≥ N,
        ¬ {a : A | 2 ^ (n + 1) • a = 0} ⊆ {a : A | 2 ^ n • a = 0} := by
      intro N
      by_contra hn
      exact hc ⟨N, fun n hn' ↦ by
        by_contra hs
        exact hn ⟨n, hn', hs⟩⟩
    obtain ⟨u, ⟨hu2, hu0⟩, hud⟩ := exists_mem_divisible
      (F := {a : A | 2 • a = 0} \ {0}) (hK.subset Set.sdiff_subset) fun N ↦ by
        obtain ⟨n, hn, hs⟩ := hc' N
        obtain ⟨y, hy1, hy0⟩ := Set.not_subset.mp hs
        refine ⟨2 ^ n • y, ⟨?_, hy0⟩, 2 ^ (n - N) • y, pow_smul_of_le hn y⟩
        change 2 • 2 ^ n • y = 0
        rw [smul_smul, ← pow_succ']
        exact hy1
    exact tower_of_divisible hK hu0 hu2 hud
  obtain ⟨N, hN⟩ := hstab
  refine ⟨N, fun n hn ↦ ⟨?_, ?_⟩⟩
  · have hfin : Finite {a : A // 2 ^ n • a = 0} := Set.finite_coe_iff.mpr (layer_finite hK n)
    have hne : Nonempty {a : A // 2 ^ n • a = 0} := ⟨⟨0, smul_zero _⟩⟩
    exact Nat.card_pos.ne'
  · have he : {a : A | 2 ^ (n + 1) • a = 0} = {a : A | 2 ^ n • a = 0} :=
      (hN n hn).antisymm fun a ha ↦ pow_smul_eq_zero_of_le n.le_succ ha
    change Nat.card {a : A | 2 ^ (n + 1) • a = 0} = Nat.card {a : A | 2 ^ n • a = 0}
    rw [he]

theorem finite_two_of_common_codes (hc : H1) (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    {x : E.tateShafarevich | (2 : ℕ) • x = 0}.Finite := by
  classical
  obtain ⟨b, c, T, _, _, h⟩ := hc E
  let A := {x : E.tateShafarevich // (2 : ℕ) • x = 0}
  let code (x : A) : Fin b → T := (h x.1 x.2).choose
  have hinj : Function.Injective code := by
    intro x y hxy
    obtain ⟨z, hz, hf⟩ := (h x.1 x.2).choose_spec
    obtain ⟨w, hw, hg⟩ := (h y.1 y.2).choose_spec
    have hzw : z = w := by
      apply BSDCompactH1Torsion.same_of_values
      intro g
      rw [hf, hg]
      exact congrArg Subtype.val (congrFun hxy (c g))
    exact Subtype.ext (Subtype.ext (hz.symm.trans ((congrArg _ hzw).trans hw)))
  exact Set.finite_coe_iff.mp (Finite.of_injective code hinj)

theorem smaller_exponent {A : Type*} [AddCommGroup A] {n d : ℕ} (x : A)
    (hn : (2 ^ (n + 1) : ℕ) • x = 0) (hd : d • x = 0) (hnd : ¬2 ^ (n + 1) ∣ d) :
    (2 ^ n : ℕ) • x = 0 := by
  obtain ⟨k, hkn, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn)
  have ho := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hd
  have hle : k ≤ n := by
    by_contra! hl
    have he : k = n + 1 := by omega
    exact hnd (by simpa only [hk, he] using ho)
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (hk ▸ pow_dvd_pow 2 hle)

theorem all_low_of_majority {A : Type*} [AddCommGroup A] {n : ℕ}
    (hfin : {x : A | (2 ^ (n + 1) : ℕ) • x = 0}.Finite)
    (S : Finset {x : A // (2 ^ (n + 1) : ℕ) • x = 0})
    (hs : Nat.card {x : A // (2 ^ (n + 1) : ℕ) • x = 0} < 2 * S.card)
    (hl : ∀ x ∈ S, (2 ^ n : ℕ) • x.val = 0) :
    ∀ x : A, (2 ^ (n + 1) : ℕ) • x = 0 → (2 ^ n : ℕ) • x = 0 := by
  let B := (nsmulAddMonoidHom (α := A) (2 ^ (n+1))).ker
  let T : AddSubgroup B := (nsmulAddMonoidHom (α := B) (2 ^ n)).ker
  let : Finite B := Set.finite_coe_iff.mpr hfin
  let emb (x : S) : T := ⟨x.1, Subtype.ext (hl _ x.2)⟩
  have hinj : Function.Injective emb := by
    intro x y he
    exact Subtype.ext (Subtype.ext (congrArg (fun t : T ↦ (t.val.val : A)) he))
  have hcard : S.card ≤ Nat.card T := by simpa using Nat.card_le_card_of_injective emb hinj
  have htot := T.index_mul_card
  change Nat.card B < 2 * S.card at hs
  have hlt : T.index < 2 := by
    by_contra! hge
    have hh := Nat.mul_le_mul_right (Nat.card T) hge
    omega
  have hne : T.index ≠ 0 := T.index_ne_zero_of_finite
  have htop : T = ⊤ := T.index_eq_one.mp (by omega)
  intro x hx
  have hm : (⟨x, hx⟩ : B) ∈ T := htop ▸ AddSubgroup.mem_top _
  exact congrArg Subtype.val (show (2 ^ n : ℕ) • (⟨x,hx⟩ : B) = 0 from hm)

-- uses note #495549
theorem level_order {A : Type*} [AddCommGroup A] (x : ℕ → A)
    (h0 : x 0 ≠ 0) (h2 : 2 • x 0 = 0)
    (step : ∀ n, 2 • x (n+1) = x n) (n : ℕ) :
    addOrderOf (x n) = 2 ^ (n+1) := by
  have down (k : ℕ) : (2 ^ k : ℕ) • x k = x 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, step, ih]
  apply addOrderOf_eq_prime_pow
  · rwa [down]
  · rw [pow_succ', mul_smul, down, h2]

private theorem compact_absG (K : Type*) [Field K] [NumberField K] :
    CompactSpace (Field.absoluteGaloisGroup K) := by
  change CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
  infer_instance

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.H2 := by
  intro hc hm E _
  let X := E.galoisRepresentation
  let : CompactSpace (Field.absoluteGaloisGroup ℚ) := compact_absG ℚ
  let : DiscreteTopology X.V := ⟨X.hV3.ext_iff.mpr fun _ ↦ Iff.rfl⟩
  obtain ⟨n, S, hsize, horbit⟩ := hm E
  have hfin := finite_two_of_common_codes hc E
  apply stationary_of_finite_of_no_tower hfin
  rintro ⟨t, h0, h2, ht⟩
  have hs := all_low_of_majority (layer_finite hfin (n+1)) S hsize (by
    intro x hx
    obtain ⟨z, hclass, hd⟩ := horbit x hx
    let f := (((homogeneousCochains X).iCycles 1 z).1 1)
    have hz := BSDCompactH1Torsion.card_range_annihilates X z
      ((isCompact_range f.continuous).finite_of_discrete)
    have hkill : Nat.card (Set.range f) • x.val = 0 := by
      apply Subtype.ext
      change Nat.card (Set.range f) • x.val.val = 0
      rw [← hclass]
      exact hz
    exact smaller_exponent x.val x.property hkill hd)
  have ho := level_order t h0 h2 ht n
  have hbad := addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    (hs (t n) (addOrderOf_dvd_iff_nsmul_eq_zero.mp (ho ▸ dvd_refl _)))
  rw [ho] at hbad
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self n)))
    (Nat.le_of_dvd (by positivity) hbad)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3
