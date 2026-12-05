import OMAStatements.S_mo_325927
import Mathlib

namespace P325927

open OMA.S_mo_325927 TensorProduct AlgebraicGeometry

variable {d : ℕ}

lemma incl_single (M : Submonoid (Lat d)) (m : M) (c : ℂ) :
    incl M (MonoidAlgebra.single m c) = MonoidAlgebra.single (m : Lat d) c := by
  simp [incl]

lemma incl_inj (M : Submonoid (Lat d)) : Function.Injective (incl M) :=
  MonoidAlgebra.mapDomain_injective Subtype.val_injective

/-- The coaction. -/
noncomputable def rho (M : Submonoid (Lat d)) :
    MonoidAlgebra ℂ M →ₐ[ℂ] MonoidAlgebra ℂ (Lat d) ⊗[ℂ] MonoidAlgebra ℂ M :=
  MonoidAlgebra.lift ℂ _ M
    { toFun := fun m => MonoidAlgebra.single (m : Lat d) 1 ⊗ₜ MonoidAlgebra.single m 1
      map_one' := by simp [MonoidAlgebra.one_def, Algebra.TensorProduct.one_def]
      map_mul' := by intro a b; simp [MonoidAlgebra.single_mul_single] }

lemma partc (M : Submonoid (Lat d)) :
      (Algebra.TensorProduct.map (Bialgebra.comulAlgHom ℂ (MonoidAlgebra ℂ (Lat d)))
          (AlgHom.id ℂ (MonoidAlgebra ℂ M))).comp (rho M) =
        ((Algebra.TensorProduct.assoc ℂ ℂ ℂ (MonoidAlgebra ℂ (Lat d)) (MonoidAlgebra ℂ (Lat d))
          (MonoidAlgebra ℂ M)).symm : _ →ₐ[ℂ] _).comp
          ((Algebra.TensorProduct.map (AlgHom.id ℂ (MonoidAlgebra ℂ (Lat d))) (rho M)).comp (rho M)) ∧
      ((Algebra.TensorProduct.lid ℂ (MonoidAlgebra ℂ M) : _ →ₐ[ℂ] _).comp
          (Algebra.TensorProduct.map (Bialgebra.counitAlgHom ℂ (MonoidAlgebra ℂ (Lat d)))
            (AlgHom.id ℂ (MonoidAlgebra ℂ M)))).comp (rho M) = AlgHom.id ℂ (MonoidAlgebra ℂ M) ∧
      (Algebra.TensorProduct.map (AlgHom.id ℂ (MonoidAlgebra ℂ (Lat d))) (incl M)).comp (rho M) =
        (Bialgebra.comulAlgHom ℂ (MonoidAlgebra ℂ (Lat d))).comp (incl M) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    refine MonoidAlgebra.algHom_ext (fun m => ?_) ?_
    · simp [rho, MonoidAlgebra.comul_single, MonoidAlgebra.counit_single]
    · apply Subsingleton.elim

lemma partb (M : Submonoid (Lat d)) :
    DenseRange (PrimeSpectrum.comap (incl M).toRingHom) := by
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
  have : RingHom.ker (incl M).toRingHom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp (incl_inj M)
  rw [this]; exact bot_le

lemma frac (M : Submonoid (Lat d)) (h : Subgroup.closure (M : Set (Lat d)) = ⊤) (g : Lat d) :
    ∃ a ∈ M, ∃ b ∈ M, g * b = a := by
  have hg : g ∈ Subgroup.closure (M : Set (Lat d)) := by rw [h]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 1, M.one_mem, by simp⟩
  | one => exact ⟨1, M.one_mem, 1, M.one_mem, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, e⟩ := hx
    obtain ⟨a', ha', b', hb', e'⟩ := hy
    refine ⟨a * a', M.mul_mem ha ha', b * b', M.mul_mem hb hb', ?_⟩
    rw [← e, ← e']; exact mul_mul_mul_comm _ _ _ _
  | inv x _ hx =>
    obtain ⟨a, ha, b, hb, e⟩ := hx
    refine ⟨b, hb, a, ha, ?_⟩
    rw [← e]; simp

lemma fin_m0 (M : Submonoid (Lat d)) (h : Subgroup.closure (M : Set (Lat d)) = ⊤)
    (S : Finset (Lat d)) : ∃ m0 ∈ M, ∀ s ∈ S, s * m0 ∈ M ∧ s⁻¹ * m0 ∈ M := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, M.one_mem, by simp⟩
  | insert s S _ ih =>
    obtain ⟨m0, hm0, H⟩ := ih
    obtain ⟨a, ha, b, hb, e⟩ := frac M h s
    refine ⟨m0 * a * b, M.mul_mem (M.mul_mem hm0 ha) hb, ?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · constructor
      · have : t * (m0 * a * b) = m0 * a * a := by rw [← e]; simp [mul_comm, mul_left_comm]
        rw [this]; exact M.mul_mem (M.mul_mem hm0 ha) ha
      · have : t⁻¹ * (m0 * a * b) = m0 * b * b := by
          rw [← e]
          calc t⁻¹ * (m0 * (t * b) * b) = t⁻¹ * (t * (m0 * b * b)) := by ac_rfl
            _ = _ := inv_mul_cancel_left _ _
        rw [this]; exact M.mul_mem (M.mul_mem hm0 hb) hb
    · obtain ⟨h1, h2⟩ := H t ht
      constructor
      · have : t * (m0 * a * b) = t * m0 * a * b := by simp [mul_assoc]
        rw [this]; exact M.mul_mem (M.mul_mem h1 ha) hb
      · have : t⁻¹ * (m0 * a * b) = t⁻¹ * m0 * a * b := by simp [mul_assoc]
        rw [this]; exact M.mul_mem (M.mul_mem h2 ha) hb

lemma exists_m0 (M : Submonoid (Lat d)) (h : Subgroup.closure (M : Set (Lat d)) = ⊤) :
    ∃ m0 ∈ M, ∀ g : Lat d, ∃ n : ℕ, g * m0 ^ n ∈ M := by
  have hfg : Group.FG (Lat d) := inferInstance
  obtain ⟨S, hS⟩ := Group.fg_def.mp hfg
  obtain ⟨m0, hm0, H⟩ := fin_m0 M h S
  refine ⟨m0, hm0, ?_⟩
  let K : Subgroup (Lat d) :=
    { carrier := {g | (∃ n : ℕ, g * m0 ^ n ∈ M) ∧ (∃ n : ℕ, g⁻¹ * m0 ^ n ∈ M)}
      one_mem' := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
      mul_mem' := by
        rintro x y ⟨⟨n, hn⟩, ⟨k, hk⟩⟩ ⟨⟨n', hn'⟩, ⟨k', hk'⟩⟩
        refine ⟨⟨n + n', ?_⟩, ⟨k + k', ?_⟩⟩
        · have : x * y * m0 ^ (n + n') = (x * m0 ^ n) * (y * m0 ^ n') := by
            rw [pow_add]; exact mul_mul_mul_comm _ _ _ _
          rw [this]; exact M.mul_mem hn hn'
        · have : (x * y)⁻¹ * m0 ^ (k + k') = (x⁻¹ * m0 ^ k) * (y⁻¹ * m0 ^ k') := by
            rw [pow_add, mul_inv]; exact mul_mul_mul_comm _ _ _ _
          rw [this]; exact M.mul_mem hk hk'
      inv_mem' := by
        rintro x ⟨h1, h2⟩
        exact ⟨h2, by simpa using h1⟩ }
  have hK : Subgroup.closure (S : Set (Lat d)) ≤ K := by
    rw [Subgroup.closure_le]
    intro s hs
    exact ⟨⟨1, by simpa using (H s hs).1⟩, ⟨1, by simpa using (H s hs).2⟩⟩
  intro g
  have : g ∈ K := hK (by rw [hS]; trivial)
  exact this.1

lemma surj (M : Submonoid (Lat d)) (m0 : M)
    (hm0 : ∀ g : Lat d, ∃ n : ℕ, g * (m0 : Lat d) ^ n ∈ M) (s : MonoidAlgebra ℂ (Lat d)) :
    ∃ (n : ℕ) (a : MonoidAlgebra ℂ M),
      s * (incl M (MonoidAlgebra.of ℂ M m0)) ^ n = incl M a := by
  have hx : incl M (MonoidAlgebra.of ℂ M m0) = MonoidAlgebra.of ℂ (Lat d) (m0 : Lat d) := by
    simp [incl]
  induction s using MonoidAlgebra.induction_on with
  | of g =>
    obtain ⟨n, hn⟩ := hm0 g
    refine ⟨n, MonoidAlgebra.of ℂ M ⟨_, hn⟩, ?_⟩
    rw [hx, ← map_pow, ← map_mul]
    simp [incl]
  | add s t hs ht =>
    obtain ⟨n, a, e⟩ := hs
    obtain ⟨n', a', e'⟩ := ht
    refine ⟨n + n', a * (MonoidAlgebra.of ℂ M m0) ^ n' + a' * (MonoidAlgebra.of ℂ M m0) ^ n, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← e, ← e']
    ring
  | smul r s hs =>
    obtain ⟨n, a, e⟩ := hs
    refine ⟨n, r • a, ?_⟩
    rw [map_smul, ← e, smul_mul_assoc]

lemma parta (M : Submonoid (Lat d)) (h : Subgroup.closure (M : Set (Lat d)) = ⊤) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (incl M).toRingHom)) := by
  obtain ⟨m0, hm0, H⟩ := exists_m0 M h
  letI : Algebra (MonoidAlgebra ℂ M) (MonoidAlgebra ℂ (Lat d)) := (incl M).toRingHom.toAlgebra
  have hloc : IsLocalization.Away (MonoidAlgebra.of ℂ M ⟨m0, hm0⟩) (MonoidAlgebra ℂ (Lat d)) := by
    apply IsLocalization.Away.mk
    · change IsUnit (incl M (MonoidAlgebra.of ℂ M ⟨m0, hm0⟩))
      have hx : incl M (MonoidAlgebra.of ℂ M ⟨m0, hm0⟩) = MonoidAlgebra.of ℂ (Lat d) m0 := by
        simp [incl]
      rw [hx]
      exact (Group.isUnit m0).map (MonoidAlgebra.of ℂ (Lat d))
    · intro s
      exact surj M ⟨m0, hm0⟩ H s
    · intro a b hab
      exact ⟨0, by simpa using incl_inj M hab⟩
  exact IsOpenImmersion.of_isLocalization (R := MonoidAlgebra ℂ M) (S := MonoidAlgebra ℂ (Lat d))
    (MonoidAlgebra.of ℂ M ⟨m0, hm0⟩)

end P325927

theorem OMA.solution : type_of% @OMA.S_mo_325927.main := by
  intro d M h
  exact ⟨P325927.parta M h, P325927.partb M, P325927.rho M, P325927.partc M⟩
