import OMAStatements.S_mo_353057
import Mathlib

namespace OMA.W250c

open MvPolynomial hiding R
open OMA.S_mo_353057

noncomputable def Z (k : Type) [Field k] (Bad : (Fin 2 →₀ ℕ) → Prop)
    (hB : ∀ p q, Bad (p + q) → Bad p ∨ Bad q) (h0 : ¬ Bad 0) :
    Subalgebra k (MvPolynomial (Fin 2) k) where
  carrier := {f | ∀ m, Bad m → coeff m f = 0}
  mul_mem' := by
    intro a b ha hb m hm
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx' : x.1 + x.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [← hx'] at hm
    rcases hB _ _ hm with h | h
    · simp [ha _ h]
    · simp [hb _ h]
  add_mem' := by
    intro a b ha hb m hm
    simp [coeff_add, ha m hm, hb m hm]
  algebraMap_mem' := by
    intro c m hm
    rw [MvPolynomial.algebraMap_eq, coeff_C]
    split_ifs with h
    · subst h; exact absurd hm h0
    · rfl

theorem hBR : ∀ p q : Fin 2 →₀ ℕ, (p + q) 0 = 1 → p 0 = 1 ∨ q 0 = 1 := by
  intro p q h; simp only [Finsupp.add_apply] at h; omega

theorem hBS : ∀ p q : Fin 2 →₀ ℕ, ((p + q) 0 = 1 ∧ (p + q) 1 = 0) →
    (p 0 = 1 ∧ p 1 = 0) ∨ (q 0 = 1 ∧ q 1 = 0) := by
  intro p q h; simp only [Finsupp.add_apply] at h; omega

theorem coeff_X0pow (k : Type) [Field k] (e : ℕ) (m : Fin 2 →₀ ℕ) (hm : m 0 ≠ e) :
    coeff m ((X 0 : MvPolynomial (Fin 2) k) ^ e) = 0 := by
  rw [coeff_X_pow]
  split_ifs with h
  · subst h; simp at hm
  · rfl

theorem coeff_X1 (k : Type) [Field k] (m : Fin 2 →₀ ℕ) (hm : m 1 = 0) :
    coeff m ((X 1 : MvPolynomial (Fin 2) k)) = 0 := by
  rw [coeff_X]
  split_ifs with h
  · subst h; simp at hm
  · rfl

theorem R_le (k : Type) [Field k] :
    R k ≤ Z k (fun m => m 0 = 1) hBR (by simp) := by
  unfold R
  rw [Algebra.adjoin_le_iff]
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl
  · intro m hm; exact coeff_X0pow k 2 m (by have h : m 0 = 1 := hm; omega)
  · intro m hm; exact coeff_X0pow k 3 m (by have h : m 0 = 1 := hm; omega)
  · intro m hm
    rw [coeff_X]
    split_ifs with h
    · subst h; simp at hm
    · rfl

theorem S_le (k : Type) [Field k] :
    S k ≤ Z k (fun m => m 0 = 1 ∧ m 1 = 0) hBS (by simp) := by
  unfold S
  rw [Algebra.adjoin_le_iff]
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · intro m hm; exact coeff_X0pow k 2 m (by have h : m 0 = 1 := hm.1; omega)
  · intro m hm; exact coeff_X0pow k 3 m (by have h : m 0 = 1 := hm.1; omega)
  · intro m hm; exact coeff_X1 k m hm.2
  · intro m hm
    show coeff m (X 0 * X 1) = 0
    rw [coeff_mul_X']
    have : (1 : Fin 2) ∉ m.support := by simp [hm.2]
    simp [this]

theorem X0_sq_mem (k : Type) [Field k] : (X 0 : MvPolynomial (Fin 2) k) ^ 2 ∈ R k :=
  Algebra.subset_adjoin (by simp)

theorem X0_cube_mem (k : Type) [Field k] : (X 0 : MvPolynomial (Fin 2) k) ^ 3 ∈ R k :=
  Algebra.subset_adjoin (by simp)

theorem X1_mem (k : Type) [Field k] : (X 1 : MvPolynomial (Fin 2) k) ∈ R k :=
  Algebra.subset_adjoin (by simp)

theorem X0pow_mem (k : Type) [Field k] (e : ℕ) (he : e ≠ 1) :
    (X 0 : MvPolynomial (Fin 2) k) ^ e ∈ R k := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    rcases (by omega : e = 0 ∨ e = 2 ∨ e = 3 ∨ 4 ≤ e) with h | h | h | h
    · subst h; simp
    · subst h; exact X0_sq_mem k
    · subst h; exact X0_cube_mem k
    · have : (X 0 : MvPolynomial (Fin 2) k) ^ e = X 0 ^ 2 * X 0 ^ (e - 2) := by
        rw [← pow_add]; congr 1; omega
      rw [this]
      exact Subalgebra.mul_mem _ (X0_sq_mem k) (ih _ (by omega) (by omega))

theorem monomial_mem (k : Type) [Field k] (m : Fin 2 →₀ ℕ) (hm : m 0 ≠ 1) (c : k) :
    monomial m c ∈ R k := by
  have : monomial m c = C c * ((X 0 : MvPolynomial (Fin 2) k) ^ m 0 * X 1 ^ m 1) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  rw [this]
  refine Subalgebra.mul_mem _ ?_ (Subalgebra.mul_mem _ (X0pow_mem k _ hm)
    (Subalgebra.pow_mem _ (X1_mem k) _))
  rw [← MvPolynomial.algebraMap_eq]
  exact Subalgebra.algebraMap_mem _ c

theorem mem_R_of (k : Type) [Field k] (f : MvPolynomial (Fin 2) k)
    (hf : ∀ m : Fin 2 →₀ ℕ, m 0 = 1 → coeff m f = 0) : f ∈ R k := by
  rw [f.as_sum]
  refine Subalgebra.sum_mem _ fun m hm => monomial_mem k m ?_ _
  intro h
  exact (mem_support_iff.1 hm) (hf m h)

theorem unit_iff (k : Type) [Field k] (A : Subalgebra k (MvPolynomial (Fin 2) k))
    (u : MvPolynomial (Fin 2) k) :
    (∃ h : u ∈ A, IsUnit (⟨u, h⟩ : A)) ↔ ∃ c : k, c ≠ 0 ∧ u = C c := by
  constructor
  · rintro ⟨h, hu⟩
    have : IsUnit u := hu.map A.val
    obtain ⟨r, hr, rfl⟩ := (isUnit_iff_eq_C_of_isReduced).1 this
    exact ⟨r, hr.ne_zero, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    have h : C c ∈ A := by
      rw [← MvPolynomial.algebraMap_eq]; exact A.algebraMap_mem c
    refine ⟨h, ?_⟩
    have : (⟨C c, h⟩ : A) = algebraMap k A c := by
      apply Subtype.ext; rfl
    rw [this]
    exact (isUnit_iff_ne_zero.mpr hc).map (algebraMap k A)

theorem intR (k : Type) [Field k] (g : MvPolynomial (Fin 2) k) (hg : g ∈ R k) :
    IsIntegral (R k) g :=
  isIntegral_algebraMap (R := R k) (x := (⟨g, hg⟩ : R k))

theorem dvd_iff (k : Type) [Field k] (a : R k) : yR k ∣ a ↔ (X 1 : MvPolynomial (Fin 2) k) ∣ a.1 := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t.1, by rw [ht]; rfl⟩
  · rintro ⟨g, hg⟩
    have hgR : g ∈ R k := by
      apply mem_R_of
      intro m hm
      rw [← coeff_X_mul m 1 g, ← hg]
      apply R_le k a.2
      simp only [Finsupp.add_apply]
      simp [hm]
    exact ⟨⟨g, hgR⟩, Subtype.ext hg⟩

theorem main_aux : ∀ (k : Type) [Field k],
      R k ≤ S k ∧
      (∀ s ∈ S k, IsIntegral (R k) s) ∧
      (∀ s ∈ S k, ∃ a ∈ R k, ∃ b ∈ R k, b ≠ 0 ∧ s * b = a) ∧
      (∀ u : MvPolynomial (Fin 2) k,
        (∃ h : u ∈ R k, IsUnit (⟨u, h⟩ : R k)) ↔ (∃ h : u ∈ S k, IsUnit (⟨u, h⟩ : S k))) ∧
      Prime (yR k) ∧ ¬ Prime (yS k) := by
  intro k _
  have hRS : R k ≤ S k := by
    unfold R S
    apply Algebra.adjoin_mono
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto
  have hXp : Prime (X 1 : MvPolynomial (Fin 2) k) := X_prime
  refine ⟨hRS, ?_, ?_, ?_, ?_, ?_⟩
  · have hle : S k ≤ (integralClosure (R k) (MvPolynomial (Fin 2) k)).restrictScalars k := by
      unfold S
      rw [Algebra.adjoin_le_iff]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      show IsIntegral (R k) g
      rcases hg with rfl | rfl | rfl | rfl
      · exact intR k _ (X0_sq_mem k)
      · exact intR k _ (X0_cube_mem k)
      · exact intR k _ (X1_mem k)
      · refine IsIntegral.of_pow (n := 2) (by norm_num) (intR k _ ?_)
        rw [mul_pow]
        exact Subalgebra.mul_mem _ (X0_sq_mem k) (Subalgebra.pow_mem _ (X1_mem k) _)
    intro s hs
    exact hle hs
  · intro s _
    refine ⟨s * X 0 ^ 2, ?_, X 0 ^ 2, X0_sq_mem k, pow_ne_zero _ (X_ne_zero _), rfl⟩
    apply mem_R_of
    intro m hm
    rw [X_pow_eq_monomial, coeff_mul_monomial']
    have : ¬ Finsupp.single (0 : Fin 2) 2 ≤ m := by
      intro h
      have := h 0
      simp at this
      omega
    simp [this]
  · intro u
    rw [unit_iff k (R k), unit_iff k (S k)]
  · refine ⟨?_, ?_, ?_⟩
    · intro h
      apply hXp.ne_zero
      have := congrArg Subtype.val h
      exact this
    · intro h
      exact hXp.not_isUnit (h.map (R k).val)
    · intro a b hab
      rw [dvd_iff] at hab
      rw [dvd_iff, dvd_iff]
      exact hXp.dvd_or_dvd hab
  · intro hp
    have hw : X 0 * X 1 ∈ S k := Algebra.subset_adjoin (by simp)
    have hv : X 0 ^ 2 * X 1 ∈ S k :=
      hRS (Subalgebra.mul_mem _ (X0_sq_mem k) (X1_mem k))
    let w : S k := ⟨X 0 * X 1, hw⟩
    have hd : yS k ∣ w * w := by
      refine ⟨⟨X 0 ^ 2 * X 1, hv⟩, ?_⟩
      apply Subtype.ext
      show (X 0 * X 1) * (X 0 * X 1) = X 1 * (X 0 ^ 2 * X 1)
      ring
    have hd' : yS k ∣ w := by
      rcases hp.dvd_or_dvd hd with h | h <;> exact h
    obtain ⟨t, ht⟩ := hd'
    have ht' : (X 1 : MvPolynomial (Fin 2) k) * X 0 = X 1 * t.1 := by
      have h2 : (X 0 * X 1 : MvPolynomial (Fin 2) k) = X 1 * t.1 := congrArg Subtype.val ht
      rw [mul_comm] at h2
      exact h2
    have h0 : (X 0 : MvPolynomial (Fin 2) k) = t.1 := mul_left_cancel₀ (X_ne_zero _) ht'
    have hz := S_le k t.2 (Finsupp.single 0 1) (by simp)
    rw [← h0] at hz
    simp at hz

end OMA.W250c

theorem OMA.solution : type_of% @OMA.S_mo_353057.main := OMA.W250c.main_aux
