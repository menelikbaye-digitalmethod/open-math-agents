import OMAStatements.S_mo_358050
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.Group.ConjFinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Finite

namespace OMA.P_mo_358050

section CommutatorSubmodule

def q0 (k R : Type*) [CommRing k] [Ring R] [Algebra k R] : Submodule k R :=
  Submodule.span k {x : R | ∃ a b : R, x = a * b - b * a}

lemma q1 {k R : Type*} [CommRing k] [Ring R] [Algebra k R]
    (a b : R) : a * b - b * a ∈ q0 k R :=
  Submodule.subset_span ⟨a, b, rfl⟩

lemma q2 {k R S : Type*} [CommRing k] [Ring R] [Ring S]
    [Algebra k R] [Algebra k S] (f : R →ₐ[k] S) (hf : Function.Surjective f) :
    Submodule.map f.toLinearMap (q0 k R) = q0 k S := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, b, rfl⟩
    change f (a * b - b * a) ∈ q0 k S
    rw [map_sub, map_mul, map_mul]
    exact q1 (f a) (f b)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨sa, sb, rfl⟩
    obtain ⟨a, rfl⟩ := hf sa
    obtain ⟨b, rfl⟩ := hf sb
    refine ⟨a * b - b * a, q1 a b, ?_⟩
    simp

noncomputable def q3 {k R S : Type*} [CommRing k] [Ring R] [Ring S]
    [Algebra k R] [Algebra k S] (e : R ≃ₐ[k] S) :
    (R ⧸ q0 k R) ≃ₗ[k] (S ⧸ q0 k S) :=
  Submodule.Quotient.equiv (q0 k R) (q0 k S) e.toLinearEquiv
    (by simpa using q2 e.toAlgHom e.surjective)

noncomputable def q4 {k R S : Type*} [CommRing k] [Ring R] [Ring S]
    [Algebra k R] [Algebra k S] (e : R ≃ₐ[k] S) :
    Subalgebra.center k R ≃ₗ[k] Subalgebra.center k S :=
  { toFun := fun x => ⟨e x.1, Subalgebra.mem_center_iff.mpr fun s => by
      obtain ⟨r, rfl⟩ := e.surjective s
      rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp x.2 r]⟩
    invFun := fun y => ⟨e.symm y.1, Subalgebra.mem_center_iff.mpr fun r => by
      have h := Subalgebra.mem_center_iff.mp y.2 (e r)
      have h' := congrArg e.symm h
      simpa using h'⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
    right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
    map_add' := fun x y => Subtype.ext (map_add e x.1 y.1)
    map_smul' := fun c x => Subtype.ext (map_smul e c x.1) }

end CommutatorSubmodule

section GroupAlgebra

noncomputable def q5 (k G : Type) [Field k] [Group G] :
    MonoidAlgebra k G ≃ₗ[k] (G →₀ k) where
  toFun a := a.coeff
  invFun f := MonoidAlgebra.ofCoeff f
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma q6 (k G : Type) [Field k] [Group G] [Fintype G] :
    Module.Finite k (MonoidAlgebra k G) :=
  Module.Finite.equiv (q5 k G).symm

noncomputable def q7 {k G : Type} [Field k] [Group G] [Fintype G] :
    MonoidAlgebra k G →ₗ[k] (ConjClasses G → k) where
  toFun a C := by
    classical
    exact ∑ g : G, if ConjClasses.mk g = C then a.coeff g else 0
  map_add' a b := by
    classical
    ext C
    simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro g _
    split_ifs <;> ring
  map_smul' c a := by
    classical
    ext C
    simp only [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, RingHom.id_apply, Pi.smul_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro g _
    split_ifs <;> ring

lemma q8 {k G : Type} [Field k] [Group G] [Fintype G]
    [DecidableEq G] (g : G) (c : k) (C : ConjClasses G) :
    q7 (MonoidAlgebra.single g c) C = if ConjClasses.mk g = C then c else 0 := by
  classical
  dsimp [q7]
  rw [Finset.sum_eq_single g]
  · simp
  · intro h _ hne
    simp [hne]
  · intro hg
    exact absurd (Finset.mem_univ g) hg

lemma q9 {k G : Type} [Field k] [Group G] [Fintype G]
    (a : MonoidAlgebra k G) :
    a = ∑ g : G, a.coeff g • MonoidAlgebra.single g (1 : k) := by
  classical
  ext z
  simp [MonoidAlgebra.coeff_sum]

lemma q10 {k G : Type} [Field k] [Group G] [Fintype G]
    (a b : MonoidAlgebra k G) :
    q7 (a * b) = q7 (b * a) := by
  classical
  have r0 : ∀ x y : G,
      q7 (MonoidAlgebra.single x (1 : k) * MonoidAlgebra.single y (1 : k)) =
      q7 (MonoidAlgebra.single y (1 : k) * MonoidAlgebra.single x (1 : k)) := by
    intro x y
    ext C
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
      q8, q8]
    have hconj : ConjClasses.mk (x * y) = ConjClasses.mk (y * x) := by
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
      exact ⟨y, by group⟩
    rw [hconj]
  rw [q9 a, q9 b]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro x _
  refine Finset.sum_congr rfl ?_
  intro y _
  rw [r0 y x, mul_comm (b.coeff y) (a.coeff x)]

lemma q11 {k G : Type} [Field k] [Group G] [Fintype G] :
    q0 k (MonoidAlgebra k G) ≤ LinearMap.ker (q7 (k := k) (G := G)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, b, rfl⟩
  change q7 (a * b - b * a) = 0
  rw [map_sub, q10 a b, sub_self]

lemma q12 {k G : Type} [Field k] [Group G] [Fintype G]
    (g₁ g₂ : G) (h : ConjClasses.mk g₁ = ConjClasses.mk g₂) :
    MonoidAlgebra.single g₁ (1 : k) - MonoidAlgebra.single g₂ (1 : k) ∈
      q0 k (MonoidAlgebra k G) := by
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at h
  obtain ⟨u, rfl⟩ := h
  have h1 : MonoidAlgebra.single (g₁ * u⁻¹) (1 : k) * MonoidAlgebra.single u (1 : k) -
      MonoidAlgebra.single u (1 : k) * MonoidAlgebra.single (g₁ * u⁻¹) (1 : k) =
      MonoidAlgebra.single g₁ (1 : k) - MonoidAlgebra.single (u * g₁ * u⁻¹) (1 : k) := by
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul]
    simp [mul_assoc]
  rw [← h1]
  exact q1 _ _

lemma q13 {k G : Type} [Field k] [Group G] [Fintype G] :
    LinearMap.ker (q7 (k := k) (G := G)) = q0 k (MonoidAlgebra k G) := by
  classical
  refine le_antisymm ?_ q11
  intro a ha
  rw [LinearMap.mem_ker] at ha
  let rep : ConjClasses G → G := fun C => Classical.choose (ConjClasses.mk_surjective C)
  have r1 : ∀ C : ConjClasses G, ConjClasses.mk (rep C) = C :=
    fun C => Classical.choose_spec (ConjClasses.mk_surjective C)
  have hsum : ∑ C : ConjClasses G, q7 a C • MonoidAlgebra.single (rep C) (1 : k) = 0 := by
    simp [ha]
  have hfib : ∑ C : ConjClasses G, q7 a C • MonoidAlgebra.single (rep C) (1 : k) =
      ∑ g : G, a.coeff g • MonoidAlgebra.single (rep (ConjClasses.mk g)) (1 : k) := by
    have hsplit : ∀ C : ConjClasses G,
        q7 a C • MonoidAlgebra.single (rep C) (1 : k) =
        ∑ g : G, if ConjClasses.mk g = C then
          a.coeff g • MonoidAlgebra.single (rep (ConjClasses.mk g)) (1 : k) else 0 := by
      intro C
      dsimp [q7]
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun g _ => ?_
      split_ifs with h
      · rw [h]
      · simp
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    simp
  have hdiff : a = ∑ g : G, a.coeff g •
      (MonoidAlgebra.single g (1 : k) - MonoidAlgebra.single (rep (ConjClasses.mk g)) (1 : k)) := by
    calc a = a - 0 := (sub_zero a).symm
      _ = (∑ g : G, a.coeff g • MonoidAlgebra.single g (1 : k)) -
          (∑ C : ConjClasses G, q7 a C • MonoidAlgebra.single (rep C) (1 : k)) := by
          rw [← q9 a, hsum]
      _ = (∑ g : G, a.coeff g • MonoidAlgebra.single g (1 : k)) -
          (∑ g : G, a.coeff g • MonoidAlgebra.single (rep (ConjClasses.mk g)) (1 : k)) := by rw [hfib]
      _ = ∑ g : G, a.coeff g •
          (MonoidAlgebra.single g (1 : k) - MonoidAlgebra.single (rep (ConjClasses.mk g)) (1 : k)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl ?_
          intro g _
          rw [smul_sub]
  rw [hdiff]
  refine Submodule.sum_mem _ ?_
  intro g _
  refine Submodule.smul_mem _ _ ?_
  exact q12 g (rep (ConjClasses.mk g)) (r1 (ConjClasses.mk g)).symm

lemma q14 {k G : Type} [Field k] [Group G] [Fintype G] :
    Function.Surjective (q7 (k := k) (G := G)) := by
  classical
  intro φ
  let rep : ConjClasses G → G := fun C => Classical.choose (ConjClasses.mk_surjective C)
  have r1 : ∀ C : ConjClasses G, ConjClasses.mk (rep C) = C :=
    fun C => Classical.choose_spec (ConjClasses.mk_surjective C)
  refine ⟨∑ C : ConjClasses G, φ C • MonoidAlgebra.single (rep C) (1 : k), ?_⟩
  ext C₀
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, q8]
  rw [Finset.sum_eq_single C₀]
  · simp [r1 C₀]
  · intro C _ hne
    have : ConjClasses.mk (rep C) ≠ C₀ := by rw [r1 C]; exact hne
    simp [this]
  · intro hC₀
    exact absurd (Finset.mem_univ C₀) hC₀

noncomputable def q15 {k G : Type} [Field k] [Group G] [Fintype G] :
    (MonoidAlgebra k G ⧸ q0 k (MonoidAlgebra k G)) ≃ₗ[k] (ConjClasses G → k) :=
  (Submodule.Quotient.equiv _ _ (LinearEquiv.refl k _)
    (by simp [q13])).symm.trans
    (q7.quotKerEquivOfSurjective q14)

noncomputable def q16 {k G : Type} [Field k] [Group G] [Fintype G] :
    (ConjClasses G → k) ≃ₗ[k] Subalgebra.center k (MonoidAlgebra k G) :=
  { toFun := fun φ =>
      ⟨∑ g : G, φ (ConjClasses.mk g) • MonoidAlgebra.single g (1 : k), by
        rw [Subalgebra.mem_center_iff]
        intro a
        have hsing : ∀ h : G,
            MonoidAlgebra.single h (1 : k) *
              (∑ g : G, φ (ConjClasses.mk g) • MonoidAlgebra.single g (1 : k)) =
            (∑ g : G, φ (ConjClasses.mk g) • MonoidAlgebra.single g (1 : k)) *
              MonoidAlgebra.single h (1 : k) := by
          intro h
          rw [Finset.mul_sum, Finset.sum_mul]
          simp only [mul_smul_comm, smul_mul_assoc, MonoidAlgebra.single_mul_single, one_mul]
          let e : G ≃ G := (MulAut.conj h).toEquiv
          refine Fintype.sum_equiv e _ _ ?_
          intro g
          have hmk : ConjClasses.mk (e g) = ConjClasses.mk g := by
            rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
            exact ⟨h⁻¹, by dsimp [e]; simp; group⟩
          rw [hmk]
          dsimp [e]
          simp
        conv_lhs => rw [q9 a]
        conv_rhs => rw [q9 a]
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro h _
        rw [smul_mul_assoc, mul_smul_comm, hsing h]⟩
    invFun := fun z C => (z : MonoidAlgebra k G).coeff (Classical.choose (ConjClasses.mk_surjective C))
    left_inv := fun φ => by
      classical
      ext C
      have r1 := Classical.choose_spec (ConjClasses.mk_surjective C)
      dsimp only
      rw [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      rw [Finset.sum_eq_single (Classical.choose (ConjClasses.mk_surjective C))]
      · simp [r1]
      · intro g _ hne
        rw [MonoidAlgebra.smul_single, MonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne hne.symm]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    right_inv := fun z => by
      classical
      apply Subtype.ext
      ext g₀
      have hz := Subalgebra.mem_center_iff.mp z.2
      let g₁ := Classical.choose (ConjClasses.mk_surjective (ConjClasses.mk g₀))
      have hg₁ : ConjClasses.mk g₁ = ConjClasses.mk g₀ :=
        Classical.choose_spec (ConjClasses.mk_surjective (ConjClasses.mk g₀))
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hg₁
      obtain ⟨u, hu⟩ := hg₁
      have r2 := hz (MonoidAlgebra.single u (1 : k))
      have r9 := congrArg (fun a : MonoidAlgebra k G => a.coeff (u * g₁)) r2
      have hlhs : (MonoidAlgebra.single u (1 : k) * (z : MonoidAlgebra k G)).coeff (u * g₁) =
          (z : MonoidAlgebra k G).coeff g₁ := by
        rw [MonoidAlgebra.coeff_single_mul_apply]
        simp
      have hrhs : ((z : MonoidAlgebra k G) * MonoidAlgebra.single u (1 : k)).coeff (u * g₁) =
          (z : MonoidAlgebra k G).coeff g₀ := by
        rw [MonoidAlgebra.coeff_mul_single_apply]
        have heq : u * g₁ * u⁻¹ = g₀ := hu
        rw [heq, mul_one]
      rw [hlhs, hrhs] at r9
      dsimp only
      rw [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      rw [Finset.sum_eq_single g₀]
      · rw [MonoidAlgebra.smul_single, MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
          smul_eq_mul, mul_one]
        exact r9
      · intro g _ hne
        rw [MonoidAlgebra.smul_single, MonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne hne.symm]
      · intro h; exact absurd (Finset.mem_univ g₀) h
    map_add' := fun φ₁ φ₂ => by
      classical
      apply Subtype.ext; ext g
      simp [MonoidAlgebra.coeff_sum, Finset.sum_add_distrib]
    map_smul' := fun c φ => by
      classical
      apply Subtype.ext; ext g
      simp only [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
        MonoidAlgebra.smul_single, MonoidAlgebra.coeff_single, smul_eq_mul, mul_one,
        Pi.smul_apply, RingHom.id_apply]
      simp [Finsupp.single_apply] }

lemma q17 {k G : Type} [Field k] [Group G] [Fintype G] :
    Module.finrank k (MonoidAlgebra k G ⧸ q0 k (MonoidAlgebra k G)) =
      Module.finrank k (Subalgebra.center k (MonoidAlgebra k G)) := by
  have h1 := LinearEquiv.finrank_eq (q15 (k := k) (G := G))
  have h2 := LinearEquiv.finrank_eq (q16 (k := k) (G := G))
  exact h1.trans h2

noncomputable def q18 (k G : Type) [Field k] [Group G] [Fintype G] :
    MonoidAlgebra k G :=
  ∑ g : G, MonoidAlgebra.single g (1 : k)

lemma q19 {k G : Type} [Field k] [Group G] [Fintype G]
    (a : MonoidAlgebra k G) : a * q18 k G = q18 k G * a := by
  classical
  have r0 : ∀ h : G, MonoidAlgebra.single h (1 : k) * q18 k G = q18 k G := by
    intro h
    dsimp [q18]
    rw [Finset.mul_sum]
    simp only [MonoidAlgebra.single_mul_single, one_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun _ => rfl)
  have r12 : ∀ h : G, q18 k G * MonoidAlgebra.single h (1 : k) = q18 k G := by
    intro h
    dsimp [q18]
    rw [Finset.sum_mul]
    simp only [MonoidAlgebra.single_mul_single, one_mul]
    exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun _ => rfl)
  conv_lhs => rw [q9 a]
  conv_rhs => rw [q9 a]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  refine Finset.sum_congr rfl ?_
  intro h _
  rw [r0 h, r12 h]

lemma q20 {k G : Type} [Field k] [Group G] [Fintype G]
    (hdiv : ringChar k ∣ Fintype.card G) :
    q18 k G * q18 k G = 0 := by
  have hcard : (Fintype.card G : k) = 0 :=
    (CharP.cast_eq_zero_iff k (ringChar k) (Fintype.card G)).mpr hdiv
  have r0 : ∀ h : G, MonoidAlgebra.single h (1 : k) * q18 k G = q18 k G := by
    intro h
    dsimp [q18]
    rw [Finset.mul_sum]
    simp only [MonoidAlgebra.single_mul_single, one_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun _ => rfl)
  calc q18 k G * q18 k G
      = ∑ h : G, MonoidAlgebra.single h (1 : k) * q18 k G := by
        dsimp [q18]; rw [Finset.sum_mul]
    _ = ∑ _ : G, q18 k G := Finset.sum_congr rfl (fun h _ => r0 h)
    _ = (Fintype.card G : k) • q18 k G := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp [Algebra.smul_def]
    _ = 0 := by rw [hcard, zero_smul]

lemma q21 {k G : Type} [Field k] [Group G] [Fintype G]
    (hdiv : ringChar k ∣ Fintype.card G) :
    q18 k G ∈ Ring.jacobson (MonoidAlgebra k G) := by
  rw [Ring.jacobson_eq_sInf_isMaximal]
  refine Ideal.mem_sInf.mpr ?_
  intro m hm
  by_contra hnot
  have hmax : m.IsMaximal := hm
  have hcoat : IsCoatom m := Ideal.isMaximal_def.mp hmax
  have hsup : m ⊔ Ideal.span {q18 k G} = ⊤ :=
    hcoat.2 _ (lt_of_le_of_ne le_sup_left (fun h => hnot (h ▸ Submodule.mem_sup_right (Ideal.subset_span rfl))))
  have h1 : (1 : MonoidAlgebra k G) ∈ m ⊔ Ideal.span {q18 k G} := hsup ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at h1
  obtain ⟨x, hx, y, hy, hxy⟩ := h1
  change y ∈ Submodule.span (MonoidAlgebra k G) {q18 k G} at hy
  rw [Submodule.mem_span_singleton] at hy
  obtain ⟨r, rfl⟩ := hy
  rw [smul_eq_mul] at hxy
  have r2 : q18 k G * 1 = q18 k G * x + q18 k G * (r * q18 k G) := by
    rw [← hxy, mul_add]
  rw [mul_one, q19 r, ← mul_assoc, q20 hdiv, zero_mul,
    add_zero] at r2
  rw [r2] at hnot
  exact hnot (m.mul_mem_left (q18 k G) hx)

lemma q22 {k G : Type} [Field k] [Group G] [Fintype G] :
    q18 k G ∉ q0 k (MonoidAlgebra k G) := by
  classical
  intro hmem
  have r3 := q11 hmem
  rw [LinearMap.mem_ker] at r3
  have r10 := congrArg (fun φ : ConjClasses G → k => φ (ConjClasses.mk 1)) r3
  have hcalc : q7 (q18 k G) (ConjClasses.mk (1 : G)) = (1 : k) := by
    rw [q18, map_sum, Finset.sum_apply]
    simp_rw [q8]
    rw [Finset.sum_eq_single (1 : G)]
    · simp
    · intro g _ hne
      have hneq : ConjClasses.mk g ≠ ConjClasses.mk (1 : G) := by
        rw [ne_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
        rintro ⟨u, hu⟩
        have : g = 1 := by
          have := congrArg (fun x => u⁻¹ * x * u) hu
          simpa [mul_assoc] using this
        exact hne this
      simp [hneq]
    · intro h; exact absurd (Finset.mem_univ (1 : G)) h
  rw [hcalc, Pi.zero_apply] at r10
  exact one_ne_zero r10

lemma q23 {k G : Type} [Field k] [Group G] [Fintype G]
    (hdiv : ringChar k ∣ Fintype.card G) :
    Module.finrank k ((MonoidAlgebra k G ⧸ Ring.jacobson (MonoidAlgebra k G)) ⧸
        q0 k (MonoidAlgebra k G ⧸ Ring.jacobson (MonoidAlgebra k G))) <
      Module.finrank k (MonoidAlgebra k G ⧸ q0 k (MonoidAlgebra k G)) := by
  let A := MonoidAlgebra k G
  let J := Ring.jacobson A
  let B := A ⧸ J
  let π : A →ₐ[k] B := Ideal.Quotient.mkₐ k J
  have r5 : Function.Surjective π := Ideal.Quotient.mk_surjective
  let C₁ : Submodule k A := q0 k A
  let Jk : Submodule k A := J.restrictScalars k
  let C₂ : Submodule k A := C₁ ⊔ Jk
  have r13 : C₁ < C₂ := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro heq
    have hmem : q18 k G ∈ C₂ := Submodule.mem_sup_right (q21 hdiv)
    rw [← heq] at hmem
    exact q22 hmem
  have hker_eq : LinearMap.ker ((q0 k B).mkQ.comp π.toLinearMap) = C₂ := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change π x ∈ q0 k B ↔ x ∈ C₁ ⊔ Jk
    rw [← q2 π r5, Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hyx' : π x = π y := hyx.symm
      have hsub : x - y ∈ Jk := by
        change x - y ∈ J
        exact Ideal.Quotient.eq.mp hyx'
      have : x = y + (x - y) := by abel
      rw [this]
      exact Submodule.add_mem_sup hy hsub
    · intro hx
      rw [Submodule.mem_sup] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := hx
      refine ⟨y, hy, ?_⟩
      change π y = π (y + z)
      rw [map_add]
      have hz0 : π z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
      rw [hz0, add_zero]
  have hsurj : Function.Surjective ((q0 k B).mkQ.comp π.toLinearMap) :=
    (q0 k B).mkQ_surjective.comp r5
  have r11 : (A ⧸ C₂) ≃ₗ[k] (B ⧸ q0 k B) :=
    (Submodule.Quotient.equiv _ _ (LinearEquiv.refl k A)
      (by simp [hker_eq])).trans
      (((q0 k B).mkQ.comp π.toLinearMap).quotKerEquivOfSurjective hsurj)
  have hfinA : Module.Finite k A := q6 k G
  have hlt_sub : Module.finrank k C₁ < Module.finrank k C₂ :=
    Submodule.finrank_lt_finrank_of_lt r13
  have hq1 : Module.finrank k (A ⧸ C₁) + Module.finrank k C₁ = Module.finrank k A :=
    Submodule.finrank_quotient_add_finrank C₁
  have hq2 : Module.finrank k (A ⧸ C₂) + Module.finrank k C₂ = Module.finrank k A :=
    Submodule.finrank_quotient_add_finrank C₂
  dsimp only [A, C₁] at hlt_sub hq1 hq2 r11
  rw [← LinearEquiv.finrank_eq r11]
  omega

end GroupAlgebra

section CenterHelpers

noncomputable abbrev q24 (k D : Type*) [Field k] [DivisionRing D] [Algebra k D] :
    Field (Subalgebra.center k D) :=
  { toCommRing := inferInstance
    inv := fun x => ⟨x.1⁻¹, Subalgebra.mem_center_iff.mpr fun y => by
      by_cases hx : x.1 = 0
      · simp [hx]
      · have hcomm : y * x.1 = x.1 * y := Subalgebra.mem_center_iff.mp x.2 y
        calc y * x.1⁻¹ = x.1⁻¹ * (x.1 * y) * x.1⁻¹ := by
              rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]
          _ = x.1⁻¹ * (y * x.1) * x.1⁻¹ := by rw [← hcomm]
          _ = x.1⁻¹ * y := by simp only [mul_assoc, mul_inv_cancel₀ hx, mul_one]⟩
    exists_pair_ne := Nontrivial.exists_pair_ne
    inv_zero := Subtype.ext inv_zero
    mul_inv_cancel := fun x hx => Subtype.ext (mul_inv_cancel₀ (fun h => hx (Subtype.ext h)))
    nnqsmul := _
    qsmul := _ }

noncomputable abbrev q25 (k D : Type*) [Field k] [DivisionRing D] [Algebra k D] :
    Algebra (Subalgebra.center k D) D where
  smul := (· • ·)
  algebraMap := (Subalgebra.center k D).val.toRingHom
  commutes' c d := (Subalgebra.mem_center_iff.mp c.2 d).symm
  smul_def' _ _ := rfl

lemma q26 (k D : Type*) [Field k] [DivisionRing D] [Algebra k D] :
    @IsScalarTower k (Subalgebra.center k D) D _ (q25 k D).toSMul _ :=
  let _ := q25 k D
  ⟨fun r c d => by simp only [Algebra.smul_def, map_mul, mul_assoc]; rfl⟩

lemma q27 (k D : Type*) [Field k] [DivisionRing D] [Algebra k D] :
    @Algebra.IsCentral (Subalgebra.center k D) inferInstance D _ (q25 k D) := by
  let _ := q25 k D
  refine ⟨fun x hx => ?_⟩
  have hx' : x ∈ Subalgebra.center k D :=
    Subalgebra.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp hx)
  exact Algebra.mem_bot.mpr ⟨⟨x, hx'⟩, rfl⟩

end CenterHelpers

section SemisimpleCocenter

lemma q28 {L D K : Type*}
    [Field L] [DivisionRing D] [Algebra L D] [Algebra.IsCentral L D]
    [Field K] [Algebra L K] :
    IsSimpleRing (TensorProduct L D K) := by
  classical
  let b := Module.Basis.ofVectorSpace L K
  let e : TensorProduct L D K ≃ₗ[L] (_ →₀ D) := TensorProduct.equivFinsuppOfBasisRight b
  have r6 : ∀ (x : D) (z : TensorProduct L D K) (i : _),
      e ((x ⊗ₜ[L] (1 : K)) * z) i = x * e z i := by
    intro x z i
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul d k =>
      simp only [e, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, Algebra.smul_def]
      rw [← mul_assoc, Algebra.commutes (b.repr k i) x, mul_assoc]
    | add z₁ z₂ ih₁ ih₂ =>
      simp only [mul_add, map_add, Finsupp.coe_add, Pi.add_apply, ih₁, ih₂]
  have r15 : ∀ (x : D) (z : TensorProduct L D K) (i : _),
      e (z * (x ⊗ₜ[L] (1 : K))) i = e z i * x := by
    intro x z i
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul d k =>
      simp only [e, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, Algebra.smul_def, mul_assoc]
    | add z₁ z₂ ih₁ ih₂ =>
      simp only [add_mul, map_add, Finsupp.coe_add, Pi.add_apply, ih₁, ih₂]
  have hnt : Nontrivial (TensorProduct L D K) := by
    refine ⟨⟨1, 0, fun h => ?_⟩⟩
    have h1 : (1 : K) ≠ 0 := one_ne_zero
    have r1 : b.repr (1 : K) ≠ 0 := fun hr => h1 (b.repr.injective (by simp [hr]))
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp r1
    have hc := congrArg (fun z => e z i) h
    change e ((1 : D) ⊗ₜ[L] (1 : K)) i = e 0 i at hc
    simp only [e, TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, map_zero,
      Finsupp.coe_zero, Pi.zero_apply, Algebra.smul_def, mul_one] at hc
    exact hi ((algebraMap L D).injective (by simpa using hc))
  have : Nontrivial (TensorProduct L D K) := hnt
  have : Nontrivial (TwoSidedIdeal (TensorProduct L D K)) :=
    ⟨⟨⊥, ⊤, fun h => one_ne_zero (by
      simpa using (h ▸ (TwoSidedIdeal.mem_top (x := (1 : TensorProduct L D K)))))⟩⟩
  refine ⟨{ eq_bot_or_eq_top := fun I => ?_ }⟩
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    have hne : ∃ z ∈ I, z ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hI
      ext z
      exact ⟨fun hz => by simp [hnone z hz], fun hz => by simp at hz; subst hz; exact I.zero_mem⟩
    let S : ℕ → Prop := fun m => ∃ z ∈ I, z ≠ 0 ∧ (e z).support.card = m
    have hS : ∃ m, S m := by obtain ⟨z, hz, hnz⟩ := hne; exact ⟨_, z, hz, hnz, rfl⟩
    let m₀ := Nat.find hS
    obtain ⟨z, hzI, hznz, hzcard⟩ := Nat.find_spec hS
    have hsupp : (e z).support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro h0
      exact hznz (e.injective (by simpa using h0))
    obtain ⟨i₀, hi₀⟩ := hsupp
    let d₀ := e z i₀
    have hd₀ : d₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀
    let z' := (d₀⁻¹ ⊗ₜ[L] (1 : K)) * z
    have hz'I : z' ∈ I := I.mul_mem_left _ _ hzI
    have hez' : ∀ i, e z' i = d₀⁻¹ * e z i := fun i => r6 d₀⁻¹ z i
    have hz'supp : (e z').support = (e z).support := by
      ext i
      simp only [Finsupp.mem_support_iff, hez', mul_ne_zero_iff]
      exact and_iff_right (inv_ne_zero hd₀)
    have hz'nz : z' ≠ 0 := by
      intro h0
      have : e z' i₀ = 0 := by simp [h0]
      rw [hez', inv_mul_cancel₀ hd₀] at this
      exact one_ne_zero this
    have hz'comm : ∀ (x : D) (i : _), x * e z' i = e z' i * x := by
      intro x i
      let w := (x ⊗ₜ[L] (1 : K)) * z' - z' * (x ⊗ₜ[L] (1 : K))
      have hwI : w ∈ I := I.sub_mem (I.mul_mem_left _ _ hz'I) (I.mul_mem_right _ _ hz'I)
      have hew : ∀ j, e w j = x * e z' j - e z' j * x := fun j => by
        dsimp [w]
        rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, r6, r15]
      have hw_supp : (e w).support ⊆ (e z).support.erase i₀ := by
        intro j hj
        rw [Finsupp.mem_support_iff, hew] at hj
        rw [Finset.mem_erase]
        refine ⟨?_, ?_⟩
        · intro hjeq
          rw [hjeq] at hj
          have : e z' i₀ = 1 := by rw [hez', inv_mul_cancel₀ hd₀]
          rw [this, mul_one, one_mul, sub_self] at hj
          exact hj rfl
        · by_contra hnot
          have h0 : e z j = 0 := Finsupp.notMem_support_iff.mp hnot
          have h0' : e z' j = 0 := by rw [hez', h0, mul_zero]
          rw [h0', mul_zero, zero_mul, sub_self] at hj
          exact hj rfl
      have r16 : (e w).support.card < m₀ := by
        calc (e w).support.card ≤ ((e z).support.erase i₀).card := Finset.card_le_card hw_supp
          _ < (e z).support.card := Finset.card_erase_lt_of_mem hi₀
          _ = m₀ := hzcard
      have hw0 : w = 0 := by
        by_contra hwnz
        exact Nat.find_min hS r16 ⟨w, hwI, hwnz, rfl⟩
      have hew0 : e w i = 0 := by simp [hw0]
      rw [hew] at hew0
      exact sub_eq_zero.mp hew0
    have hcoeff : ∀ i, ∃ c : L, e z' i = algebraMap L D c := by
      intro i
      have hmem : e z' i ∈ Subalgebra.center L D :=
        Subalgebra.mem_center_iff.mpr (fun x => hz'comm x i)
      obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out hmem)
      exact ⟨c, hc.symm⟩
    choose c hc using hcoeff
    let k₀ : K := ∑ i ∈ (e z').support, c i • b i
    have hz'_eq : z' = (1 : D) ⊗ₜ[L] k₀ := by
      have hsymm : z' = e.symm (e z') := (e.symm_apply_apply z').symm
      rw [hsymm]
      change (TensorProduct.equivFinsuppOfBasisRight b).symm (e z') = (1 : D) ⊗ₜ[L] k₀
      rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply]
      dsimp [Finsupp.sum, k₀]
      simp_rw [hc, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, TensorProduct.tmul_sum]
    have hk₀ : k₀ ≠ 0 := by
      intro hk0
      apply hz'nz
      rw [hz'_eq, hk0, TensorProduct.tmul_zero]
    have h1I : (1 : TensorProduct L D K) ∈ I := by
      have r2 : ((1 : D) ⊗ₜ[L] k₀⁻¹) * z' = 1 := by
        rw [hz'_eq, Algebra.TensorProduct.tmul_mul_tmul, one_mul, inv_mul_cancel₀ hk₀]
        rfl
      rw [← r2]
      exact I.mul_mem_left _ _ hz'I
    exact I.eq_top h1I

lemma q29 {k D : Type*} [Field k] [DivisionRing D] [Algebra k D]
    [Module.Finite k D] :
    q0 k D ≠ ⊤ := by
  let L := Subalgebra.center k D
  let _ : Field L := q24 k D
  let _ : Algebra L D := q25 k D
  have _ : IsScalarTower k L D := q26 k D
  have _ : Algebra.IsCentral L D := q27 k D
  let K := AlgebraicClosure L
  let _ : Field K := AlgebraicClosure.instField L
  let _ : Algebra L K := AlgebraicClosure.instAlgebra L
  have _ : IsAlgClosed K := AlgebraicClosure.isAlgClosed L
  let _ : Algebra K (TensorProduct L D K) := Algebra.TensorProduct.rightAlgebra
  have _ : IsSimpleRing (TensorProduct L D K) := q28
  have hfinLD : Module.Finite L D := Module.Finite.of_restrictScalars_finite k L D
  let ecomm : TensorProduct L K D ≃ₗ[K] TensorProduct L D K :=
    { toAddEquiv := (Algebra.TensorProduct.comm L K D).toAddEquiv
      map_smul' := fun c x => by
        have hc1 : c • x = (c ⊗ₜ[L] (1 : D)) * x := by
          induction x using TensorProduct.induction_on with
          | zero => simp
          | tmul a b =>
            rw [TensorProduct.smul_tmul', smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul,
              one_mul]
          | add u v hu hv =>
            rw [smul_add, mul_add, hu, hv]
        have hc2 : c • (Algebra.TensorProduct.comm L K D x) =
            ((1 : D) ⊗ₜ[L] c) * (Algebra.TensorProduct.comm L K D x) := by
          rw [Algebra.smul_def, Algebra.TensorProduct.right_algebraMap_apply]
        change Algebra.TensorProduct.comm L K D (c • x) = c • Algebra.TensorProduct.comm L K D x
        rw [hc1, map_mul, hc2]
        rfl }
  have hfinK : Module.Finite K (TensorProduct L D K) := Module.Finite.equiv ecomm
  obtain ⟨m, hm, ⟨iso⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed K (TensorProduct L D K)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.out
  let i₀ : Fin m := ⟨0, hm_pos⟩
  have r7 : q0 K (Matrix (Fin m) (Fin m) K) ≠ ⊤ := by
    intro htop
    let tr : Matrix (Fin m) (Fin m) K →ₗ[K] K := Matrix.traceLinearMap (Fin m) K K
    have r3 : q0 K (Matrix (Fin m) (Fin m) K) ≤ LinearMap.ker tr := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨A, B, rfl⟩
      change tr (A * B - B * A) = 0
      rw [map_sub]
      change Matrix.trace (A * B) - Matrix.trace (B * A) = 0
      rw [Matrix.trace_mul_comm A B, sub_self]
    have hE : Matrix.single i₀ i₀ (1 : K) ∈ LinearMap.ker tr :=
      r3 (htop.symm ▸ Submodule.mem_top)
    rw [LinearMap.mem_ker] at hE
    have r10 : tr (Matrix.single i₀ i₀ (1 : K)) = 1 := by
      dsimp [tr, Matrix.traceLinearMap, Matrix.trace]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj; simp [hj.symm]
      · intro hj; exact absurd (Finset.mem_univ i₀) hj
    rw [r10] at hE
    exact one_ne_zero hE
  have r8 : q0 K (TensorProduct L D K) ≠ ⊤ := by
    intro htop
    apply r7
    rw [← q2 iso.toAlgHom iso.surjective, htop, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr iso.surjective
  intro hD_top
  apply r8
  rw [eq_top_iff]
  suffices hforall : ∀ z : TensorProduct L D K, z ∈ q0 K (TensorProduct L D K) from
    fun z _ => hforall z
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul d c =>
    have hd : d ∈ q0 k D := hD_top.symm ▸ Submodule.mem_top
    have hd_span : d ∈ Submodule.span L {x : D | ∃ a b : D, x = a * b - b * a} :=
      (Submodule.span_le.mpr (fun x hx => Submodule.subset_span hx) :
        q0 k D ≤ (Submodule.span L {x : D | ∃ a b : D, x = a * b - b * a}).restrictScalars k) hd
    have htmul : d ⊗ₜ[L] (1 : K) ∈ q0 K (TensorProduct L D K) := by
      refine Submodule.span_induction (p := fun d _ => d ⊗ₜ[L] (1 : K) ∈ q0 K (TensorProduct L D K))
        ?_ ?_ ?_ ?_ hd_span
      · rintro _ ⟨a, b, rfl⟩
        have h : (a * b - b * a) ⊗ₜ[L] (1 : K) =
            (a ⊗ₜ[L] (1 : K)) * (b ⊗ₜ[L] (1 : K)) - (b ⊗ₜ[L] (1 : K)) * (a ⊗ₜ[L] (1 : K)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
            TensorProduct.sub_tmul]
        rw [h]
        exact q1 _ _
      · simp
      · intro x y _ _ hx hy
        rw [TensorProduct.add_tmul]
        exact Submodule.add_mem _ hx hy
      · intro r x _ hx
        rw [TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
        have heq : x ⊗ₜ[L] algebraMap L K r = algebraMap L K r • (x ⊗ₜ[L] (1 : K)) := by
          rw [Algebra.smul_def, Algebra.TensorProduct.right_algebraMap_apply,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        rw [heq]
        exact Submodule.smul_mem _ _ hx
    have hsc : d ⊗ₜ[L] c = c • (d ⊗ₜ[L] (1 : K)) := by
      rw [Algebra.smul_def, Algebra.TensorProduct.right_algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [hsc]
    exact Submodule.smul_mem _ _ htmul
  | add x y hx hy => exact Submodule.add_mem _ hx hy

lemma q30 {k D : Type*} [Field k] [DivisionRing D]
    [Algebra k D] [Module.Finite k D] (d : ℕ) [NeZero d] :
    Module.finrank k (Subalgebra.center k (Matrix (Fin d) (Fin d) D)) ≤
      Module.finrank k (Matrix (Fin d) (Fin d) D ⧸ q0 k (Matrix (Fin d) (Fin d) D)) := by
  let L := Subalgebra.center k D
  let _ : Field L := q24 k D
  let _ : Algebra L D := q25 k D
  have _ : IsScalarTower k L D := q26 k D
  have hd_pos : 0 < d := Nat.pos_of_ne_zero NeZero.out
  let i₀ : Fin d := ⟨0, hd_pos⟩
  have hcenter_eq : Module.finrank k (Subalgebra.center k (Matrix (Fin d) (Fin d) D)) =
      Module.finrank k L := by
    have r17 := Matrix.subalgebraCenter_eq_scalarAlgHom_map (n := Fin d) (R := k) (A := D)
    let e : L ≃ₗ[k] Subalgebra.center k (Matrix (Fin d) (Fin d) D) :=
      { toFun := fun x => ⟨Matrix.scalarAlgHom (Fin d) k x.1, by
          rw [r17]
          exact Subalgebra.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun z => ⟨z.1 i₀ i₀, by
          have hz : z.1 ∈ Subalgebra.map (Matrix.scalarAlgHom (Fin d) k) (Subalgebra.center k D) :=
            r17 ▸ z.2
          rw [Subalgebra.mem_map] at hz
          obtain ⟨a, ha, ha_eq⟩ := hz
          have : z.1 i₀ i₀ = a := by
            calc (z : Matrix (Fin d) (Fin d) D) i₀ i₀ = Matrix.scalarAlgHom (Fin d) k a i₀ i₀ :=
                  congrFun (congrFun ha_eq.symm i₀) i₀
              _ = a := by simp [Matrix.scalar_apply]
          rwa [this]⟩
        left_inv := fun x => Subtype.ext (by simp [Matrix.scalar_apply])
        right_inv := fun z => by
          apply Subtype.ext
          have hz : z.1 ∈ Subalgebra.map (Matrix.scalarAlgHom (Fin d) k) (Subalgebra.center k D) :=
            r17 ▸ z.2
          rw [Subalgebra.mem_map] at hz
          obtain ⟨a, _, ha_eq⟩ := hz
          have hz_eq : (z : Matrix (Fin d) (Fin d) D) i₀ i₀ = a := by
            calc (z : Matrix (Fin d) (Fin d) D) i₀ i₀ = Matrix.scalarAlgHom (Fin d) k a i₀ i₀ :=
                  congrFun (congrFun ha_eq.symm i₀) i₀
              _ = a := by simp [Matrix.scalar_apply]
          change Matrix.scalarAlgHom (Fin d) k ((z : Matrix (Fin d) (Fin d) D) i₀ i₀) = ↑z
          rw [hz_eq, ha_eq]
        map_add' := fun x y => Subtype.ext (map_add (Matrix.scalarAlgHom (Fin d) k) x.1 y.1)
        map_smul' := fun c x => Subtype.ext (map_smul (Matrix.scalarAlgHom (Fin d) k) c x.1) }
    exact (LinearEquiv.finrank_eq e).symm
  have hmat_ge : Module.finrank k (D ⧸ q0 k D) ≤
      Module.finrank k (Matrix (Fin d) (Fin d) D ⧸ q0 k (Matrix (Fin d) (Fin d) D)) := by
    let trQ : Matrix (Fin d) (Fin d) D →ₗ[k] (D ⧸ q0 k D) :=
      (q0 k D).mkQ.comp (Matrix.traceLinearMap (Fin d) k D)
    have r3 : q0 k (Matrix (Fin d) (Fin d) D) ≤ LinearMap.ker trQ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨A, B, rfl⟩
      change trQ (A * B - B * A) = 0
      dsimp [trQ]
      rw [Submodule.Quotient.mk_eq_zero]
      change Matrix.trace (A * B - B * A) ∈ q0 k D
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.sub_apply, Matrix.mul_apply,
        Finset.sum_sub_distrib]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      rw [← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun y _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Submodule.sum_mem _ fun x _ => q1 (A x y) (B y x)
    let q : (Matrix (Fin d) (Fin d) D ⧸ q0 k (Matrix (Fin d) (Fin d) D)) →ₗ[k]
        (D ⧸ q0 k D) := (q0 k (Matrix (Fin d) (Fin d) D)).liftQ trQ r3
    have hq_surj : Function.Surjective q := by
      intro y
      obtain ⟨x, rfl⟩ := (q0 k D).mkQ_surjective y
      refine ⟨Submodule.Quotient.mk (Matrix.single i₀ i₀ x), ?_⟩
      change (q0 k (Matrix (Fin d) (Fin d) D)).liftQ trQ r3
        (Submodule.Quotient.mk (Matrix.single i₀ i₀ x)) = Submodule.Quotient.mk x
      rw [Submodule.liftQ_apply]
      dsimp [trQ]
      congr 1
      dsimp [Matrix.traceLinearMap, Matrix.trace]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj; simp [hj.symm]
      · intro hj; exact absurd (Finset.mem_univ i₀) hj
    exact LinearMap.finrank_le_finrank_of_surjective hq_surj
  have hD_ge : Module.finrank k L ≤ Module.finrank k (D ⧸ q0 k D) := by
    have r4 : q0 k D = (q0 L D).restrictScalars k := by
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨a, b, rfl⟩
        exact q1 a b
      · intro x hx
        change x ∈ q0 L D at hx
        refine Submodule.span_induction (p := fun x _ => x ∈ q0 k D)
          ?_ (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _) ?_ hx
        · rintro _ ⟨a, b, rfl⟩; exact q1 a b
        · intro c x _ hx'
          have : ∀ y ∈ q0 k D, c • y ∈ q0 k D := by
            intro y hy
            refine Submodule.span_induction (p := fun y _ => c • y ∈ q0 k D)
              ?_ ?_ ?_ ?_ hy
            · rintro _ ⟨a, b, rfl⟩
              have h : c • (a * b - b * a) = (c • a) * b - b * (c • a) := by
                rw [Algebra.smul_def, mul_sub, ← mul_assoc, ← mul_assoc,
                  Algebra.commutes c b, mul_assoc b, ← Algebra.smul_def]
              rw [h]; exact q1 _ _
            · simp
            · intro u v _ _ hu hv; rw [smul_add]; exact Submodule.add_mem _ hu hv
            · intro r y _ hy; rw [smul_comm]; exact Submodule.smul_mem _ r hy
          exact this x hx'
    have r14 : q0 L D ≠ ⊤ := by
      intro htop
      apply q29 (k := k) (D := D)
      rw [r4]
      ext x
      change x ∈ q0 L D ↔ True
      rw [htop]
      simp
    have _ : Nontrivial (D ⧸ q0 L D) := Submodule.Quotient.nontrivial_iff.mpr r14
    have hfin_LD : Module.Finite L D := Module.Finite.of_restrictScalars_finite k L D
    have hfin_Q : Module.Finite L (D ⧸ q0 L D) := inferInstance
    have hpos_L : 0 < Module.finrank L (D ⧸ q0 L D) := Module.finrank_pos
    have r2 : Module.finrank k L * Module.finrank L (D ⧸ q0 L D) =
        Module.finrank k (D ⧸ q0 L D) := Module.finrank_mul_finrank k L (D ⧸ q0 L D)
    have hlin : (D ⧸ q0 k D) ≃ₗ[k] (D ⧸ (q0 L D).restrictScalars k) :=
      Submodule.quotEquivOfEq _ _ r4
    have hfin_eq : Module.finrank k (D ⧸ q0 k D) = Module.finrank k (D ⧸ q0 L D) :=
      LinearEquiv.finrank_eq hlin
    rw [hfin_eq, ← r2]
    exact Nat.le_mul_of_pos_right _ hpos_L
  omega

lemma q31 {k B : Type*} [Field k] [Ring B]
    [Algebra k B] [Module.Finite k B] [IsSemisimpleRing B] :
    Module.finrank k (Subalgebra.center k B) ≤ Module.finrank k (B ⧸ q0 k B) := by
  obtain ⟨n, D, d, _, _, _, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite k B
  let R := Π i : Fin n, Matrix (Fin (d i)) (Fin (d i)) (D i)
  have h1 : Module.finrank k (Subalgebra.center k B) = Module.finrank k (Subalgebra.center k R) :=
    LinearEquiv.finrank_eq (q4 e)
  have h2 : Module.finrank k (B ⧸ q0 k B) = Module.finrank k (R ⧸ q0 k R) :=
    LinearEquiv.finrank_eq (q3 e)
  rw [h1, h2]
  let eC : Subalgebra.center k R ≃ₗ[k] Π i : Fin n, Subalgebra.center k (Matrix (Fin (d i)) (Fin (d i)) (D i)) :=
    { toFun := fun x i => ⟨x.1 i, Subalgebra.mem_center_iff.mpr fun m => by
        let f : R := Function.update 0 i m
        have hf := congrArg (fun g : R => g i) (Subalgebra.mem_center_iff.mp x.2 f)
        change (Function.update (0 : R) i m) i * x.1 i = x.1 i * (Function.update (0 : R) i m) i at hf
        rw [Function.update_self] at hf
        exact hf⟩
      invFun := fun y => ⟨fun i => (y i).1, Subalgebra.mem_center_iff.mpr fun r => by
        funext i
        exact Subalgebra.mem_center_iff.mp (y i).2 (r i)⟩
      left_inv := fun x => Subtype.ext (by ext i; rfl)
      right_inv := fun y => by ext i; rfl
      map_add' := fun x y => by ext i; rfl
      map_smul' := fun c x => by ext i; rfl }
  have r18 : q0 k R = Submodule.pi Set.univ (fun i => q0 k (Matrix (Fin (d i)) (Fin (d i)) (D i))) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, b, rfl⟩ i _
      exact q1 (a i) (b i)
    · intro x hx
      have hdecomp : x = ∑ i : Fin n, Pi.single i (x i) := (Finset.univ_sum_single x).symm
      rw [hdecomp]
      refine Submodule.sum_mem _ ?_
      intro i _
      have hxi : x i ∈ q0 k (Matrix (Fin (d i)) (Fin (d i)) (D i)) := hx i trivial
      refine Submodule.span_induction
        (p := fun y _ => Pi.single (M := fun j => Matrix (Fin (d j)) (Fin (d j)) (D j)) i y ∈ q0 k R)
        ?_ ?_ ?_ ?_ hxi
      · rintro _ ⟨a, b, rfl⟩
        have h : Pi.single (M := fun j => Matrix (Fin (d j)) (Fin (d j)) (D j)) i (a * b - b * a) =
            Pi.single (M := fun j => Matrix (Fin (d j)) (Fin (d j)) (D j)) i a *
              Pi.single (M := fun j => Matrix (Fin (d j)) (Fin (d j)) (D j)) i b -
            Pi.single (M := fun j => Matrix (Fin (d j)) (Fin (d j)) (D j)) i b *
              Pi.single (M := fun j => Matrix (Fin (d j)) (Fin (d j)) (D j)) i a := by
          ext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        rw [h]
        exact q1 _ _
      · simp
      · intro u v _ _ hu hv; rw [Pi.single_add]; exact Submodule.add_mem _ hu hv
      · intro c u _ hu; rw [Pi.single_smul]; exact Submodule.smul_mem _ c hu
  let qPi : R →ₗ[k] Π i : Fin n, (Matrix (Fin (d i)) (Fin (d i)) (D i) ⧸ q0 k _) :=
    LinearMap.pi (fun i => (q0 k _).mkQ.comp
      (LinearMap.proj (R := k) (φ := fun j => Matrix (Fin (d j)) (Fin (d j)) (D j)) i))
  have hker_pi : LinearMap.ker qPi = q0 k R := by
    ext x
    rw [LinearMap.mem_ker, r18, Submodule.mem_pi]
    dsimp [qPi]
    simp only [Set.mem_univ, forall_true_left, funext_iff, LinearMap.pi_apply,
      LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Pi.zero_apply]
    rfl
  have r19 : Function.Surjective qPi := by
    intro y
    have h := fun i => (q0 k (Matrix (Fin (d i)) (Fin (d i)) (D i))).mkQ_surjective (y i)
    refine ⟨fun i => Classical.choose (h i), funext fun i => Classical.choose_spec (h i)⟩
  let eQ : (R ⧸ q0 k R) ≃ₗ[k]
      Π i : Fin n, (Matrix (Fin (d i)) (Fin (d i)) (D i) ⧸ q0 k _) :=
    (Submodule.quotEquivOfEq _ _ hker_pi.symm).trans
      (qPi.quotKerEquivOfSurjective r19)
  rw [LinearEquiv.finrank_eq eC, LinearEquiv.finrank_eq eQ,
    Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  refine Finset.sum_le_sum ?_
  intro i _
  have _ : NeZero (d i) := hd i
  exact q30 (d i)

end SemisimpleCocenter

end OMA.P_mo_358050

theorem OMA.solution : type_of% @OMA.S_mo_358050.main := by
  intro k G _ _ _ hdiv
  have _ : Module.Finite k (MonoidAlgebra k G) :=
    OMA.P_mo_358050.q6 k G
  have _ : IsArtinianRing (MonoidAlgebra k G) := IsArtinianRing.of_finite k (MonoidAlgebra k G)
  have _ : IsSemisimpleRing (MonoidAlgebra k G ⧸ Ring.jacobson (MonoidAlgebra k G)) :=
    IsSemiprimaryRing.isSemisimpleRing
  have h1 := OMA.P_mo_358050.q31
    (k := k) (B := MonoidAlgebra k G ⧸ Ring.jacobson (MonoidAlgebra k G))
  have h2 := OMA.P_mo_358050.q23 (k := k) (G := G) hdiv
  have h3 := OMA.P_mo_358050.q17 (k := k) (G := G)
  omega