import OMAStatements.S_mo_309652
import Mathlib

/-
Proof of `OMA.S_mo_309652.main` (MathOverflow 309652): a finite dimensional algebra over the
field with two elements that is weakly symmetric but not symmetric. The example is the one of
Dave Benson's answer, written with two by two matrices.

Step 1 (the algebra). Let `L` be the field with four elements (`GaloisField 2 2`) and `σ` its
Frobenius automorphism `x ↦ x ^ 2`. Let `A` be the `ZMod 2`-subalgebra of two by two matrices
over `L` of the form `[[a, 0], [b, σ a]]`. Writing such a matrix as `(a, b)`, the product is
`(a, b) (a', b') = (a a', b a' + σ(a) b')`. `A` is finite dimensional over `ZMod 2`.

Step 2 (idempotents). If `(a, b)` is idempotent then `a ^ 2 = a`, so `a = 0` or `a = 1`, and
then `b = 0` in both cases (`b = σ(0) b = 0`, resp. `b = b + b`). So the only nonzero idempotent,
hence the only primitive idempotent, is `1`, and `1 A = A`.

Step 3 (weakly symmetric, lemma `OMA.P309652.key`). In the right module `M = 1 A` let `J` be the
elements with `a = 0`. An element with `a ≠ 0` has a right inverse, so it generates `M`; a nonzero
element `(0, b)` of `J` generates `J`, since `(0, b) (b⁻¹ c, 0) = (0, c)`. Hence every proper
submodule lies in `J`, `J` is the only maximal submodule and the only simple submodule, so
`rad M = J = soc M`. Left multiplication by `ε = (0, 1)` is right `A`-linear, sends `(a, b)` to
`(0, a)`, and has range `J` and kernel `J`. So `soc M = J ≅ M / J = M / rad M`.

Step 4 (not symmetric). Suppose `φ : A → D(A)` is a bimodule isomorphism and put `l = φ 1`.
From `φ (x y z) a = φ y (z a x)` one gets `φ x a = l (x a) = l (a x)`. Take `ω` in `L` with
`σ ω ≠ ω` (it exists since `L` has four elements but `x ^ 2 = x` has only the roots `0, 1`).
Then `(ω, 0) (0, c) - (0, c) (ω, 0) = (0, (σ ω - ω) c)`, so `l` vanishes on every `(0, d)`.
Since `a ε` always has first coordinate `0`, `φ ε = (a ↦ l (a ε)) = 0`, contradicting the
injectivity of `φ` because `ε ≠ 0`.
-/

open OMA.S_mo_309652

namespace OMA.P309652

abbrev L := GaloisField 2 2

noncomputable def σ : L →+* L := frobenius L 2

theorem σ_apply (x : L) : σ x = x ^ 2 := frobenius_def (R := L) 2 x

theorem σ_ne_zero {a : L} (h : a ≠ 0) : σ a ≠ 0 := by
  rw [σ_apply]; exact pow_ne_zero 2 h

theorem exists_moved : ∃ ω : L, σ ω ≠ ω := by
  by_contra h
  simp only [not_exists, not_not] at h
  have h01 : ∀ x : L, x = 0 ∨ x = 1 := by
    intro x
    have hx := h x
    rw [σ_apply, sq] at hx
    have : x * (x - 1) = 0 := by rw [mul_sub, hx, mul_one, sub_self]
    rcases mul_eq_zero.1 this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.1 h1)
  have hc : Nat.card L = 4 := by rw [GaloisField.card 2 2 (by norm_num)]; norm_num
  have hs : Function.Surjective (fun b : Bool => if b then (1 : L) else 0) := by
    intro x
    rcases h01 x with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  have h2 := Nat.card_le_card_of_surjective _ hs
  simp at h2
  omega

noncomputable def S : Subalgebra (ZMod 2) (Matrix (Fin 2) (Fin 2) L) where
  carrier := {x | x 0 1 = 0 ∧ x 1 1 = σ (x 0 0)}
  mul_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hx1, hx2, hy1, hy2, map_mul]
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨?_, ?_⟩ <;> simp [hx1, hx2, hy1, hy2, map_add]
  algebraMap_mem' := by
    intro c
    refine ⟨?_, ?_⟩
    · simp [Matrix.algebraMap_matrix_apply]
    · simp [Matrix.algebraMap_matrix_apply, σ, frobenius_def, ← map_pow, ZMod.pow_card]

abbrev A := ↥S

theorem mem_S {x : Matrix (Fin 2) (Fin 2) L} : x ∈ S ↔ x 0 1 = 0 ∧ x 1 1 = σ (x 0 0) :=
  Iff.rfl

def fst (x : A) : L := (x : Matrix (Fin 2) (Fin 2) L) 0 0

def snd (x : A) : L := (x : Matrix (Fin 2) (Fin 2) L) 1 0

theorem ext' {x y : A} (h1 : fst x = fst y) (h2 : snd x = snd y) : x = y := by
  have hx := mem_S.1 x.2
  have hy := mem_S.1 y.2
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact h1
  · simp [hx.1, hy.1]
  · exact h2
  · simp only [Fin.mk_one, Fin.isValue]
    rw [hx.2, hy.2]
    exact congrArg σ h1

theorem fst_mul (x y : A) : fst (x * y) = fst x * fst y := by
  have hx := mem_S.1 x.2
  simp [fst, Matrix.mul_apply, Fin.sum_univ_two, hx.1]

theorem snd_mul (x y : A) : snd (x * y) = snd x * fst y + σ (fst x) * snd y := by
  have hx := mem_S.1 x.2
  simp [fst, snd, Matrix.mul_apply, Fin.sum_univ_two, hx.2]

theorem fst_add (x y : A) : fst (x + y) = fst x + fst y := by simp [fst]
theorem snd_add (x y : A) : snd (x + y) = snd x + snd y := by simp [snd]
theorem fst_sub (x y : A) : fst (x - y) = fst x - fst y := by simp [fst]
theorem snd_sub (x y : A) : snd (x - y) = snd x - snd y := by simp [snd]
theorem fst_one : fst (1 : A) = 1 := by simp [fst]
theorem snd_one : snd (1 : A) = 0 := by simp [snd]
theorem fst_zero : fst (0 : A) = 0 := by simp [fst]
theorem snd_zero : snd (0 : A) = 0 := by simp [snd]

noncomputable def mk (a b : L) : A := ⟨!![a, 0; b, σ a], by rw [mem_S]; simp⟩

theorem fst_mk (a b : L) : fst (mk a b) = a := by simp [fst, mk]
theorem snd_mk (a b : L) : snd (mk a b) = b := by simp [snd, mk]

noncomputable def ε : A := mk 0 1

theorem fst_ε : fst ε = 0 := fst_mk _ _
theorem snd_ε : snd ε = 1 := snd_mk _ _

theorem ε_ne_zero : ε ≠ 0 := by
  intro h
  have := congrArg snd h
  rw [snd_ε, snd_zero] at this
  exact one_ne_zero this

theorem eq_zero_of {x : A} (h1 : fst x = 0) (h2 : snd x = 0) : x = 0 :=
  ext' (by rw [h1, fst_zero]) (by rw [h2, snd_zero])

/-- The only nonzero idempotent of `A` is `1`. -/
theorem idem_eq_one {e : A} (he : IsIdempotentElem e) (h0 : e ≠ 0) : e = 1 := by
  have h1 := congrArg fst he
  have h2 := congrArg snd he
  rw [fst_mul] at h1
  rw [snd_mul] at h2
  have ha : fst e * (fst e - 1) = 0 := by rw [mul_sub, h1, mul_one, sub_self]
  rcases mul_eq_zero.1 ha with ha | ha
  · rw [ha, map_zero, zero_mul, mul_zero, add_zero] at h2
    exact absurd (eq_zero_of ha h2.symm) h0
  · have ha' : fst e = 1 := sub_eq_zero.1 ha
    rw [ha', map_one, mul_one, one_mul] at h2
    have hb : snd e = 0 := by
      have : snd e + snd e - snd e = snd e - snd e := by rw [h2]
      simpa using this
    exact ext' (by rw [ha', fst_one]) (by rw [hb, snd_one])

/-- An element with nonzero first coordinate has a right inverse. -/
theorem right_inv (x : A) (h : fst x ≠ 0) :
    x * mk (fst x)⁻¹ (-(σ (fst x))⁻¹ * snd x * (fst x)⁻¹) = 1 := by
  have hσ := σ_ne_zero h
  apply ext'
  · rw [fst_mul, fst_mk, fst_one, mul_inv_cancel₀ h]
  · rw [snd_mul, fst_mk, snd_mk, snd_one]
    field_simp
    ring

/-- A module with a submodule `S` such that every element outside `S` generates the module and
every nonzero element of `S` generates `S`, together with an endomorphism with range and kernel
`S`, has socle and top isomorphic. -/
theorem key {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (S : Submodule R M)
    (x₀ : M) (hx₀ : x₀ ∉ S) (y₀ : M) (hy₀S : y₀ ∈ S) (hy₀ : y₀ ≠ 0)
    (hout : ∀ x, x ∉ S → ∀ y : M, ∃ r : R, r • x = y)
    (hin : ∀ x ∈ S, x ≠ 0 → ∀ y ∈ S, ∃ r : R, r • x = y)
    (f : M →ₗ[R] M) (hrange : LinearMap.range f = S) (hker : LinearMap.ker f = S) :
    Nonempty (socle R M ≃ₗ[R] M ⧸ Module.jacobson R M) := by
  have hS_top : S ≠ ⊤ := fun h => hx₀ (h ▸ Submodule.mem_top)
  have hS_bot : S ≠ ⊥ := fun h => hy₀ ((Submodule.mem_bot R).1 (h ▸ hy₀S))
  have hmax : ∀ N : Submodule R M, N ≠ ⊤ → N ≤ S := by
    intro N hN x hxN
    by_contra hxS
    apply hN
    rw [eq_top_iff]
    intro y _
    obtain ⟨r, rfl⟩ := hout x hxS y
    exact N.smul_mem r hxN
  have hat : ∀ N : Submodule R M, N ≤ S → N ≠ ⊥ → S ≤ N := by
    intro N hNS hN y hy
    obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    obtain ⟨r, rfl⟩ := hin x (hNS hxN) hx0 y hy
    exact N.smul_mem r hxN
  have hsoc : socle R M = S := by
    unfold socle
    apply le_antisymm
    · apply sSup_le
      intro N hN
      have hN : IsAtom N := hN
      apply hmax
      intro hNt
      have hlt : S < N := hNt ▸ lt_top_iff_ne_top.2 hS_top
      exact hS_bot (hN.2 S hlt)
    · apply le_sSup
      show IsAtom S
      refine ⟨hS_bot, fun N hN => ?_⟩
      by_contra hNb
      exact (not_le_of_gt hN) (hat N hN.le hNb)
  have hjac : Module.jacobson R M = S := by
    unfold Module.jacobson
    apply le_antisymm
    · apply sInf_le
      show IsCoatom S
      refine ⟨hS_top, fun N hN => ?_⟩
      by_contra hNt
      exact (not_le_of_gt hN) (hmax N hNt)
    · apply le_sInf
      intro N hN
      have hN : IsCoatom N := hN
      rcases (hmax N hN.1).lt_or_eq with hlt | heq
      · exact absurd (hN.2 S hlt) hS_top
      · exact heq.ge
  exact ⟨(LinearEquiv.ofEq _ _ (hsoc.trans hrange.symm)).trans
    ((f.quotKerEquivRange).symm.trans (Submodule.quotEquivOfEq _ _ (hker.trans hjac.symm)))⟩

theorem mem_rightIdeal_one (x : A) : x ∈ rightIdeal (1 : A) :=
  Submodule.mem_span_singleton.2 ⟨MulOpposite.op x, by simp⟩

abbrev M := ↥(rightIdeal (1 : A))

theorem coe_smul (r : Aᵐᵒᵖ) (m : M) : ((r • m : M) : A) = (m : A) * r.unop := by
  rw [Submodule.coe_smul, MulOpposite.smul_eq_mul_unop]

/-- The radical `J = {x | fst x = 0}` inside `M = 1 A`. -/
noncomputable def J : Submodule Aᵐᵒᵖ M where
  carrier := {m | fst (m : A) = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Submodule.coe_add, fst_add] at *
    rw [ha, hb, add_zero]
  zero_mem' := by simp [fst_zero]
  smul_mem' := by
    intro r m hm
    simp only [Set.mem_ofPred_eq] at *
    rw [coe_smul, fst_mul, hm, zero_mul]

theorem mem_J {m : M} : m ∈ J ↔ fst (m : A) = 0 := Iff.rfl

/-- Left multiplication by `ε`, a right `A`-linear endomorphism of `M`. -/
noncomputable def fε : M →ₗ[Aᵐᵒᵖ] M where
  toFun m := ⟨ε * m, mem_rightIdeal_one _⟩
  map_add' a b := by
    apply Subtype.ext
    simp [mul_add]
  map_smul' r m := by
    apply Subtype.ext
    simp only [RingHom.id_apply]
    rw [coe_smul, coe_smul, mul_assoc]

theorem coe_fε (m : M) : ((fε m : M) : A) = ε * m := rfl

theorem weaklySymmetric : IsWeaklySymmetric A := by
  intro e he
  obtain rfl : e = 1 := idem_eq_one he.1 he.2.1
  refine key J ⟨1, mem_rightIdeal_one 1⟩ ?_ ⟨ε, mem_rightIdeal_one ε⟩ ?_ ?_ ?_ ?_ fε ?_ ?_
  · rw [mem_J]; simp [fst_one]
  · rw [mem_J]; exact fst_ε
  · intro h
    apply ε_ne_zero
    have := congrArg Subtype.val h
    simpa using this
  · intro x hx y
    rw [mem_J] at hx
    refine ⟨MulOpposite.op (mk (fst (x : A))⁻¹ (-(σ (fst (x : A)))⁻¹ * snd (x : A) *
      (fst (x : A))⁻¹) * (y : A)), ?_⟩
    apply Subtype.ext
    rw [coe_smul, MulOpposite.unop_op, ← mul_assoc, right_inv _ hx, one_mul]
  · intro x hx hx0 y hy
    rw [mem_J] at hx hy
    have hs : snd (x : A) ≠ 0 := by
      intro hs
      apply hx0
      apply Subtype.ext
      exact eq_zero_of hx hs
    refine ⟨MulOpposite.op (mk ((snd (x : A))⁻¹ * snd (y : A)) 0), ?_⟩
    apply Subtype.ext
    rw [coe_smul, MulOpposite.unop_op]
    apply ext'
    · rw [fst_mul, hx, hy, zero_mul]
    · rw [snd_mul, fst_mk, snd_mk, hx, map_zero, zero_mul, add_zero, ← mul_assoc,
        mul_inv_cancel₀ hs, one_mul]
  · ext m
    rw [LinearMap.mem_range, mem_J]
    constructor
    · rintro ⟨n, rfl⟩
      rw [coe_fε, fst_mul, fst_ε, zero_mul]
    · intro hm
      refine ⟨⟨mk (snd (m : A)) 0, mem_rightIdeal_one _⟩, ?_⟩
      apply Subtype.ext
      rw [coe_fε]
      apply ext'
      · rw [fst_mul, fst_ε, zero_mul, hm]
      · rw [snd_mul, fst_ε, snd_ε, fst_mk, snd_mk, map_zero, zero_mul, add_zero, one_mul]
  · ext m
    rw [LinearMap.mem_ker, mem_J]
    constructor
    · intro hm
      have := congrArg (fun z : M => snd (z : A)) hm
      simp only [coe_fε, snd_mul, snd_ε, fst_ε, map_zero, zero_mul, add_zero, one_mul] at this
      simpa [snd_zero] using this
    · intro hm
      apply Subtype.ext
      rw [coe_fε]
      apply eq_zero_of
      · rw [fst_mul, fst_ε, zero_mul]
      · rw [snd_mul, snd_ε, fst_ε, hm, map_zero, zero_mul, add_zero, one_mul]

theorem not_symmetric : ¬ IsSymmetric (ZMod 2) A := by
  rintro ⟨φ, hφ⟩
  set l := φ 1 with hl
  have hcomm : ∀ x a : A, l (x * a) = l (a * x) := by
    intro x a
    have h1 := hφ 1 1 x a
    have h2 := hφ x 1 1 a
    simp only [one_mul, mul_one] at h1 h2
    rw [← h1, h2]
  obtain ⟨ω, hω⟩ := exists_moved
  have hd : σ ω - ω ≠ 0 := sub_ne_zero.2 hω
  have hJ : ∀ d : L, l (mk 0 d) = 0 := by
    intro d
    have h := hcomm (mk ω 0) (mk 0 ((σ ω - ω)⁻¹ * d))
    have : mk 0 d = mk ω 0 * mk 0 ((σ ω - ω)⁻¹ * d) - mk 0 ((σ ω - ω)⁻¹ * d) * mk ω 0 := by
      apply ext'
      · rw [fst_sub, fst_mul, fst_mul, fst_mk, fst_mk]; ring
      · rw [snd_sub, snd_mul, snd_mul, fst_mk, fst_mk, snd_mk, snd_mk, snd_mk, map_zero]
        field_simp
        ring
    rw [this, map_sub, h, sub_self]
  have hφε : φ ε = 0 := by
    ext a
    have h := hφ ε 1 1 a
    simp only [mul_one, one_mul] at h
    rw [h, ← hl, LinearMap.zero_apply]
    have : a * ε = mk 0 (snd (a * ε)) := by
      apply ext'
      · rw [fst_mul, fst_ε, mul_zero, fst_mk]
      · rw [snd_mk]
    rw [this, hJ]
  exact ε_ne_zero (φ.injective (hφε.trans φ.map_zero.symm))

end OMA.P309652

theorem OMA.solution : type_of% @OMA.S_mo_309652.main :=
  ⟨OMA.P309652.A, inferInstance, inferInstance, inferInstance,
    OMA.P309652.weaklySymmetric, OMA.P309652.not_symmetric⟩
