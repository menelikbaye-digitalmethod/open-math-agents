import OMAStatements.S_mo_87509
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Group

/-!
Work in the quotient of rational homology by the span of primitive powers.
For each linear form on the deck group, transfer from the corresponding cyclic kernel
vanishes in this quotient. Summing these transfer identities across all linear forms
isolates the class at the identity of the deck group.
-/

open scoped BigOperators TensorProduct Matrix

namespace OMA.S_mo_87509

private theorem primitive_of {n : ℕ} (i : Fin n) : Primitive (FreeGroup.of i) :=
  ⟨Fin n, FreeGroupBasis.ofFreeGroup _, i, rfl⟩

private theorem primitive_map {n : ℕ} {x : FreeGroup (Fin n)}
    (e : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) (hx : Primitive x) :
    Primitive (e x) := by
  obtain ⟨ι, b, i, rfl⟩ := hx
  exact ⟨ι, b.map e, i, b.map_apply e i⟩

private theorem primitive_mul_pow {n : ℕ} {i j : Fin n} (h : j ≠ i) (k : ℕ) :
    Primitive (FreeGroup.of j * FreeGroup.of i ^ k) := by
  classical
  let f : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
    FreeGroup.lift fun l => if l = j then FreeGroup.of l * FreeGroup.of i ^ k else FreeGroup.of l
  let g : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
    FreeGroup.lift fun l => if l = j then FreeGroup.of l * (FreeGroup.of i ^ k)⁻¹ else FreeGroup.of l
  have hi : i ≠ j := h.symm
  have hfg : f.comp g = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro l
    by_cases hl : l = j
    · subst l
      simp [f, g, hi, mul_assoc]
    · simp [f, g, hl]
  have hgf : g.comp f = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro l
    by_cases hl : l = j
    · subst l
      simp [f, g, hi, mul_assoc]
    · simp [f, g, hl]
  let e := MonoidHom.toMulEquiv f g hgf hfg
  have he : e (FreeGroup.of j) = FreeGroup.of j * FreeGroup.of i ^ k := by
    change f (FreeGroup.of j) = _
    simp [f]
  rw [← he]
  exact primitive_map e (primitive_of j)

section CyclicKernel

variable {n p : ℕ} [Fact p.Prime]
variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- A homomorphism on the kernel of a cyclic quotient is zero if it kills all primitive
powers. The normal core of its kernel contains the other generators after a Nielsen move. -/
private theorem cyclicKernel_zero (ψ : FreeGroup (Fin n) →* Multiplicative (ZMod p))
    (T : ψ.ker →* Multiplicative W)
    (hT : ∀ (x : FreeGroup (Fin n)), Primitive x →
      ∀ hx : x ^ p ∈ ψ.ker, T ⟨x ^ p, hx⟩ = 1) :
    ∀ g, T g = 1 := by
  classical
  have hp : p ≠ 0 := (Fact.out : Nat.Prime p).ne_zero
  let : NeZero p := ⟨hp⟩
  have psmul : ∀ w : W, p • w = 0 → w = 0 := by
    intro w hw
    rw [← Nat.cast_smul_eq_nsmul ℚ] at hw
    exact (smul_eq_zero.mp hw).resolve_left (Nat.cast_ne_zero.mpr hp)
  have hpow (x : FreeGroup (Fin n)) : x ^ p ∈ ψ.ker := by
    rw [MonoidHom.mem_ker, map_pow]
    change p • (ψ x).toAdd = (0 : ZMod p)
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hprim (x : FreeGroup (Fin n)) (hx : x ∈ ψ.ker) (hpx : Primitive x) :
      T ⟨x, hx⟩ = 1 := by
    have h := hT x hpx (hpow x)
    change T ((⟨x, hx⟩ : ψ.ker) ^ p) = 1 at h
    rw [map_pow] at h
    exact psmul _ h
  let D := (T.ker.map ψ.ker.subtype).normalCore
  have memD {x : FreeGroup (Fin n)} (hx : x ∈ ψ.ker) (hpx : Primitive x) : x ∈ D := by
    intro g
    let y := MulAut.conj g x
    have hy : y ∈ ψ.ker := (inferInstance : ψ.ker.Normal).conj_mem x hx g
    exact ⟨⟨y, hy⟩, hprim y hy (primitive_map (MulAut.conj g) hpx), rfl⟩
  have powMemD {x : FreeGroup (Fin n)} (hpx : Primitive x) : x ^ p ∈ D := by
    intro g
    let y := MulAut.conj g x
    refine ⟨⟨y ^ p, hpow y⟩, hT y (primitive_map (MulAut.conj g) hpx) _, ?_⟩
    exact (map_pow (MulAut.conj g) x p).symm
  have Dle : D ≤ ψ.ker := fun _ hx => by
    obtain ⟨y, _, rfl⟩ := Subgroup.normalCore_le _ hx
    exact y.2
  suffices allMem : ψ.ker ≤ D by
    intro g
    obtain ⟨y, hy, he⟩ := Subgroup.normalCore_le _ (allMem g.2)
    exact (Subtype.ext he : y = g) ▸ hy
  by_cases h : ∃ i : Fin n, ψ (FreeGroup.of i) ≠ 1
  · obtain ⟨i, hi⟩ := h
    let t := FreeGroup.of i
    let c := (ψ t).toAdd
    have hc : c ≠ 0 := hi
    have hgen : D ⊔ Subgroup.zpowers t = ⊤ := by
      rw [eq_top_iff, ← FreeGroup.closure_range_of (Fin n), Subgroup.closure_le]
      rintro _ ⟨j, rfl⟩
      by_cases hji : j = i
      · subst j
        exact (show Subgroup.zpowers t ≤ D ⊔ Subgroup.zpowers t from le_sup_right)
          (Subgroup.mem_zpowers t)
      · let x := FreeGroup.of j
        let k := (- (ψ x).toAdd / c).val
        have hk : (k : ZMod p) * c = - (ψ x).toAdd := by
          rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hc]
        have hm : x * t ^ k ∈ ψ.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_pow]
          change (ψ x).toAdd + k • c = 0
          rw [nsmul_eq_mul, hk, add_neg_cancel]
        have hy : x * t ^ k ∈ D := memD hm (primitive_mul_pow hji k)
        have hz : (t ^ k)⁻¹ ∈ Subgroup.zpowers t :=
          (Subgroup.zpowers t).inv_mem (Subgroup.npow_mem_zpowers t k)
        have hxy := Subgroup.mul_mem_sup hy hz
        change x ∈ D ⊔ Subgroup.zpowers t
        simpa only [mul_inv_cancel_right] using hxy
    intro g hg
    have hg' : g ∈ D ⊔ Subgroup.zpowers t := hgen.symm ▸ Subgroup.mem_top g
    obtain ⟨u, hu, v, ⟨k, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hg'
    have hv : t ^ k ∈ ψ.ker := (ψ.ker.mul_mem_cancel_left (Dle hu)).mp hg
    have hk : (k : ZMod p) * c = 0 := by
      rw [MonoidHom.mem_ker, map_zpow] at hv
      change k • c = 0 at hv
      simpa only [zsmul_eq_mul] using hv
    obtain ⟨l, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp
      ((mul_eq_zero.mp hk).resolve_right hc)
    refine D.mul_mem hu ?_
    change t ^ ((p : ℤ) * l) ∈ D
    rw [zpow_mul, zpow_natCast]
    exact D.zpow_mem (powMemD (primitive_of i)) l
  · have hall : D = ⊤ := by
      rw [eq_top_iff, ← FreeGroup.closure_range_of (Fin n), Subgroup.closure_le]
      rintro _ ⟨j, rfl⟩
      exact memD (not_ne_iff.mp (fun hj => h ⟨j, hj⟩)) (primitive_of j)
    simp [hall]

end CyclicKernel

private abbrev Deck (n p : ℕ) := Fin n → ZMod p

private def deckElt {n p : ℕ} (x : FreeGroup (Fin n)) : Deck n p :=
  (modAb n p x).toAdd

private theorem deckElt_one (n p : ℕ) : deckElt (p := p) (1 : FreeGroup (Fin n)) = 0 :=
  congrArg Multiplicative.toAdd (map_one (modAb n p))

private theorem deckElt_mul {n p : ℕ} (x y : FreeGroup (Fin n)) :
    deckElt (p := p) (x * y) = deckElt (p := p) x + deckElt (p := p) y :=
  congrArg Multiplicative.toAdd (map_mul (modAb n p) x y)

private theorem deckElt_inv {n p : ℕ} (x : FreeGroup (Fin n)) :
    deckElt (p := p) x⁻¹ = -deckElt (p := p) x :=
  congrArg Multiplicative.toAdd (map_inv (modAb n p) x)

private theorem deckElt_pow {n p : ℕ} (x : FreeGroup (Fin n)) (k : ℕ) :
    deckElt (p := p) (x ^ k) = k • deckElt (p := p) x :=
  congrArg Multiplicative.toAdd (map_pow (modAb n p) x k)

private theorem deckElt_of {n p : ℕ} (i : Fin n) :
    deckElt (p := p) (FreeGroup.of i) = Pi.single i 1 :=
  congrArg Multiplicative.toAdd (FreeGroup.lift_apply_of (f := fun j => Multiplicative.ofAdd (Pi.single j 1)))

private theorem deckElt_surj (n p : ℕ) [NeZero p] :
    Function.Surjective (@deckElt n p) := by
  classical
  intro a
  let s (i : Fin n) : FreeGroup (Fin n) := FreeGroup.of i ^ (a i).val
  have hi (i : Fin n) : deckElt (p := p) (s i) = Pi.single i (a i) := by
    simp only [s, deckElt_pow, deckElt_of]
    ext j
    by_cases hij : i = j
    · subst j
      simp [nsmul_eq_mul]
    · have hji : j ≠ i := fun h => hij h.symm
      simp [Pi.single_eq_of_ne hji]
  have hprod (S : Finset (Fin n)) :
      ∃ x, deckElt (p := p) x = ∑ i ∈ S, Pi.single i (a i) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, by simp [deckElt_one]⟩
    | insert i S hiS ih =>
      obtain ⟨x, hx⟩ := ih
      exact ⟨s i * x, by rw [deckElt_mul, hi, hx, Finset.sum_insert hiS]⟩
  obtain ⟨x, hx⟩ := hprod Finset.univ
  refine ⟨x, hx.trans ?_⟩
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

private def dotHom {n p : ℕ} (b : Deck n p) : Deck n p →+ ZMod p where
  toFun a := b ⬝ᵥ a
  map_zero' := dotProduct_zero _
  map_add' x y := dotProduct_add b x y

private def cyclicHom {n p : ℕ} (b : Deck n p) : FreeGroup (Fin n) →* Multiplicative (ZMod p) where
  toFun x := Multiplicative.ofAdd (dotHom b (deckElt x))
  map_one' := by
    change dotHom b (deckElt 1) = 0
    rw [deckElt_one, map_zero]
  map_mul' x y := by
    change dotHom b (deckElt (x * y)) = dotHom b (deckElt x) + dotHom b (deckElt y)
    rw [deckElt_mul, map_add]

section Transfer

variable {n p : ℕ}
variable {W : Type*} [AddCommGroup W]
variable (r : Deck n p → FreeGroup (Fin n)) (hr : ∀ a, deckElt (p := p) (r a) = a)

private def factor (a : Deck n p) (g : FreeGroup (Fin n)) : K n p :=
  ⟨r a * g * (r (a + deckElt g))⁻¹, by
    change deckElt (p := p) (r a * g * (r (a + deckElt g))⁻¹) = 0
    rw [deckElt_mul, deckElt_inv, deckElt_mul, hr, hr, add_neg_cancel]⟩

private theorem factor_one (a : Deck n p) : factor r hr a 1 = 1 := by
  apply Subtype.ext
  change r a * 1 * (r (a + deckElt 1))⁻¹ = 1
  simp [deckElt_one]

private theorem factor_mul (a : Deck n p) (g h : FreeGroup (Fin n)) :
    factor r hr a (g * h) = factor r hr a g * factor r hr (a + deckElt g) h := by
  apply Subtype.ext
  change r a * (g * h) * (r (a + deckElt (g * h)))⁻¹ =
    r a * g * (r (a + deckElt g))⁻¹ *
      (r (a + deckElt g) * h * (r (a + deckElt g + deckElt h))⁻¹)
  rw [deckElt_mul, ← add_assoc]
  group

private def transferTerm (v : K n p →* Multiplicative W) (b a : Deck n p)
    (g : FreeGroup (Fin n)) : W :=
  if dotHom b a = 0 then (v (factor r hr a g)).toAdd else 0

variable [NeZero p]

set_option maxHeartbeats 800000 in
/-- Transfer to the homology quotient, written with coset representatives in the deck group. -/
private noncomputable def transfer
    (v : K n p →* Multiplicative W) (b : Deck n p) : (cyclicHom b).ker →* Multiplicative W where
  toFun g := Multiplicative.ofAdd (∑ a : Deck n p, transferTerm r hr v b a g)
  map_one' := by
    apply Multiplicative.toAdd.injective
    simp [transferTerm, factor_one]
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd, toAdd_mul, Subgroup.coe_mul]
    have hg : dotHom b (deckElt g) = 0 := g.2
    have hshift (a : Deck n p) : dotHom b (a + deckElt g) = dotHom b a := by
      rw [map_add, hg, add_zero]
    have heq (a : Deck n p) :
        transferTerm r hr v b a ((g : FreeGroup (Fin n)) * h) =
          transferTerm r hr v b a g + transferTerm r hr v b (a + deckElt g) h := by
      unfold transferTerm
      rw [hshift, factor_mul, map_mul]
      by_cases ha : dotHom b a = 0 <;> simp [ha]
    simp_rw [heq]
    rw [Finset.sum_add_distrib]
    congr 1
    exact Equiv.sum_comp (Equiv.addRight (deckElt g)) (fun a => transferTerm r hr v b a h)

end Transfer

section Detection

variable {n p : ℕ} [Fact p.Prime] [NeZero p]
variable {W : Type*} [AddCommGroup W]

private theorem sum_linear_forms (a : Deck n p) (ha : a ≠ 0) (w : W) :
    p • (∑ b : Deck n p, if b ⬝ᵥ a = 0 then w else 0) =
      Fintype.card (Deck n p) • w := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  let F (b : Deck n p) : W := if b ⬝ᵥ a = 0 then w else 0
  let u (t : ZMod p) : Deck n p := Pi.single i (t / a i)
  have hu (t : ZMod p) : u t ⬝ᵥ a = t := by
    simp only [u, single_dotProduct, div_mul_cancel₀ _ hi]
  change p • (∑ b, F b) = _
  calc
    p • (∑ b, F b) = ∑ _t : ZMod p, ∑ b, F b := by simp
    _ = ∑ t : ZMod p, ∑ b, F (b + u t) := by
      exact Finset.sum_congr rfl fun t _ => (Equiv.sum_comp (Equiv.addRight (u t)) F).symm
    _ = ∑ b : Deck n p, ∑ t : ZMod p, F (b + u t) := Finset.sum_comm
    _ = ∑ _b : Deck n p, w := by
      apply Finset.sum_congr rfl
      intro b _
      simp only [F, add_dotProduct, hu]
      rw [Fintype.sum_eq_single (-(b ⬝ᵥ a))]
      · simp
      · intro t ht
        exact if_neg (fun h => ht (add_left_cancel (h.trans (add_neg_cancel _).symm)))
    _ = Fintype.card (Deck n p) • w := by simp

variable [Module ℚ W]

/-- Summing over all linear forms counts each nonzero vector with the same multiplicity. -/
private theorem detect_zero (f : Deck n p → W)
    (h : ∀ b : Deck n p, ∑ a : Deck n p, (if b ⬝ᵥ a = 0 then f a else 0) = 0) :
    f 0 = 0 := by
  classical
  let m := Fintype.card (Deck n p)
  let E (b a : Deck n p) : W := if b ⬝ᵥ a = 0 then f a else 0
  have htotal : ∑ a, f a = 0 := by simpa using h 0
  have hsum : ∑ a, p • (∑ b, E b a) = 0 := by
    rw [← Finset.smul_sum, Finset.sum_comm]
    simp [E, h]
  have hexpand (a : Deck n p) :
      p • (∑ b, E b a) = m • f a + (if a = 0 then (p - 1) • (m • f 0) else 0) := by
    by_cases ha : a = 0
    · subst a
      have hp : 1 ≤ p := (Fact.out : Nat.Prime p).one_lt.le
      simp only [E, dotProduct_zero, if_pos, Finset.sum_const, Finset.card_univ]
      change p • (m • f 0) = m • f 0 + (p - 1) • (m • f 0)
      calc
        p • (m • f 0) = (1 + (p - 1)) • (m • f 0) := by rw [Nat.add_sub_of_le hp]
        _ = _ := by rw [add_nsmul, one_nsmul]
    · rw [if_neg ha, add_zero]
      exact sum_linear_forms a ha (f a)
  simp_rw [hexpand] at hsum
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, htotal, smul_zero, zero_add] at hsum
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_pos] at hsum
  rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ m, smul_smul] at hsum
  have hp : p - 1 ≠ 0 := by have := (Fact.out : Nat.Prime p).one_lt; omega
  have hm : m ≠ 0 := Fintype.card_ne_zero
  exact (smul_eq_zero.mp hsum).resolve_left
    (mul_ne_zero (Nat.cast_ne_zero.mpr hp) (Nat.cast_ne_zero.mpr hm))

end Detection

private theorem homologyClass_mul {n p : ℕ} (x y : K n p) :
    homologyClass (x * y) = homologyClass x + homologyClass y := by
  change (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of (x * y)) = _
  rw [map_mul]
  exact TensorProduct.tmul_add _ _ _

private theorem span_of_classes {n p : ℕ} (S : Submodule ℚ (V n p))
    (h : ∀ x : K n p, homologyClass x ∈ S) : S = ⊤ := by
  rw [eq_top_iff]
  intro z
  suffices hz : z ∈ S from fun _ => hz
  induction z using TensorProduct.induction_on with
  | zero => exact S.zero_mem
  | tmul q x =>
    obtain ⟨g, hg⟩ := (@QuotientGroup.mk_surjective _ _ (commutator (K n p))) x.toMul
    have hx : Additive.ofMul (Abelianization.of g) = x := congrArg Additive.ofMul hg
    rw [← hx]
    simpa [homologyClass, TensorProduct.smul_tmul'] using S.smul_mem q (h g)
  | add x y hx hy => exact S.add_mem hx hy

end OMA.S_mo_87509

open OMA.S_mo_87509

theorem OMA.solution : type_of% @OMA.S_mo_87509.main := by
  intro n p hp
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let S : Submodule ℚ (V n p) := Submodule.span ℚ {v | ∃ x : FreeGroup (Fin n),
    Primitive x ∧ homologyClass (powInK (p := p) x) = v}
  let v : K n p →* Multiplicative (V n p ⧸ S) :=
    { toFun := fun g => Multiplicative.ofAdd (S.mkQ (homologyClass g))
      map_one' := by
        change S.mkQ (homologyClass 1) = 0
        simp [homologyClass]
      map_mul' := fun x y => by
        change S.mkQ (homologyClass (x * y)) =
          S.mkQ (homologyClass x) + S.mkQ (homologyClass y)
        rw [homologyClass_mul, map_add] }
  have hkill (x : FreeGroup (Fin n)) (hx : Primitive x) : v (powInK (p := p) x) = 1 :=
    (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span ⟨x, hx, rfl⟩)
  let r₀ (a : Deck n p) := Classical.choose (deckElt_surj n p a)
  let r (a : Deck n p) := if a = 0 then 1 else r₀ a
  have hr (a : Deck n p) : deckElt (p := p) (r a) = a := by
    by_cases ha : a = 0
    · simp [r, ha, deckElt_one]
    · simp only [r, if_neg ha]
      exact Classical.choose_spec (deckElt_surj n p a)
  have hr0 : r 0 = 1 := if_pos rfl
  have deckZero (g : K n p) : deckElt (p := p) (g : FreeGroup (Fin n)) = 0 := g.2
  have factorConj (a : Deck n p) (g : K n p) :
      (factor r hr a (g : FreeGroup (Fin n)) : FreeGroup (Fin n)) = r a * g * (r a)⁻¹ := by
    change r a * g * (r (a + deckElt (g : FreeGroup (Fin n))))⁻¹ = _
    rw [deckZero, add_zero]
  have killTransfer (b : Deck n p) : ∀ g, transfer r hr v b g = 1 := by
    apply cyclicKernel_zero
    intro x hx hxψ
    apply Multiplicative.toAdd.injective
    change (∑ a : Deck n p, transferTerm r hr v b a (x ^ p)) = 0
    apply Finset.sum_eq_zero
    intro a _
    unfold transferTerm
    have he : factor r hr a (x ^ p) = powInK (p := p) (MulAut.conj (r a) x) := by
      apply Subtype.ext
      exact (factorConj a (powInK (p := p) x)).trans (map_pow (MulAut.conj (r a)) x p)
    rw [he, hkill _ (primitive_map (MulAut.conj (r a)) hx)]
    simp
  change S = ⊤
  apply span_of_classes
  intro g
  apply (Submodule.Quotient.mk_eq_zero S).mp
  let f (a : Deck n p) := (v (factor r hr a (g : FreeGroup (Fin n)))).toAdd
  have hf : f 0 = 0 := by
    apply detect_zero f
    intro b
    have hg : (g : FreeGroup (Fin n)) ∈ (cyclicHom b).ker := by
      change dotHom b (deckElt (g : FreeGroup (Fin n))) = 0
      rw [deckZero, map_zero]
    exact killTransfer b ⟨g, hg⟩
  have he : factor r hr 0 (g : FreeGroup (Fin n)) = g := by
    apply Subtype.ext
    rw [factorConj, hr0]
    simp
  change (v g).toAdd = 0
  simpa only [f, he] using hf
