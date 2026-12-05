import OMAStatements.S_mo_208316
import Mathlib

namespace OMA.P_mo_208316

open Module

/-- Euclidean induction: if dim W does not divide dim V, then for all P : V → V and Q : V → W
there is a nonzero pair (a1, a2) with Q a1 = 0 and [P, a1] = a2 Q. -/
lemma key : ∀ (d : ℕ) (V W : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W],
    finrank ℂ V = d → ¬ finrank ℂ W ∣ d →
    ∀ (P : V →ₗ[ℂ] V) (Q : V →ₗ[ℂ] W),
      ∃ (a1 : V →ₗ[ℂ] V) (a2 : W →ₗ[ℂ] V), ¬ (a1 = 0 ∧ a2 = 0) ∧ Q ∘ₗ a1 = 0 ∧
        P ∘ₗ a1 - a1 ∘ₗ P = a2 ∘ₗ Q := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro V W _ _ _ _ _ _ hd hdiv P Q
  have hd0 : d ≠ 0 := fun h => hdiv (h ▸ dvd_zero _)
  have hVpos : 0 < finrank ℂ V := by omega
  obtain ⟨x, hx⟩ : ∃ x : V, x ≠ 0 := by
    have := (Module.finrank_pos_iff (R := ℂ) (M := V)).1 hVpos
    exact exists_ne 0
  by_cases hsurj : LinearMap.range Q = ⊤
  swap
  · obtain ⟨y, hy0, hy⟩ :=
      Submodule.exists_le_ker_of_lt_top (LinearMap.range Q) (lt_top_iff_ne_top.2 hsurj)
    refine ⟨0, (LinearMap.toSpanSingleton ℂ V x) ∘ₗ y, ?_, by simp, ?_⟩
    · rintro ⟨-, h2⟩
      apply hy0
      ext w
      have := LinearMap.congr_fun h2 w
      simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, LinearMap.zero_apply,
        smul_eq_zero] at this
      rcases this with h | h
      · simpa using h
      · exact absurd h hx
    · ext v
      have : y (Q v) = 0 := LinearMap.mem_ker.1 (hy (LinearMap.mem_range_self Q v))
      simp [this]
  · by_cases hW : finrank ℂ W = 0
    · refine ⟨LinearMap.id, 0, ?_, ?_, by simp⟩
      · rintro ⟨h1, -⟩
        exact hx (by simpa using LinearMap.congr_fun h1 x)
      · have hsub : Subsingleton W := (finrank_zero_iff (R := ℂ) (M := W)).1 hW
        ext v
        exact Subsingleton.elim _ _
    · have hdim : finrank ℂ (LinearMap.ker Q) + finrank ℂ W = d := by
        have := LinearMap.finrank_range_add_finrank_ker Q
        rw [hsurj, finrank_top] at this
        omega
      obtain ⟨σ, hσ⟩ := Q.exists_rightInverse_of_surjective hsurj
      have hσ' : ∀ w, Q (σ w) = w := fun w => LinearMap.congr_fun hσ w
      let πK : V →ₗ[ℂ] LinearMap.ker Q :=
        LinearMap.codRestrict (LinearMap.ker Q) (LinearMap.id - σ ∘ₗ Q) (fun v => by
          simp [hσ'])
      have hπ : ∀ v, (πK v : V) = v - σ (Q v) := fun v => rfl
      have hdivK : ¬ finrank ℂ W ∣ finrank ℂ (LinearMap.ker Q) := fun h =>
        hdiv (by rw [← hdim]; exact dvd_add h dvd_rfl)
      obtain ⟨X, Y, hne, hQX, hcomm⟩ := ih (finrank ℂ (LinearMap.ker Q)) (by omega)
        (LinearMap.ker Q) W rfl hdivK (πK ∘ₗ P ∘ₗ (LinearMap.ker Q).subtype)
        (Q ∘ₗ P ∘ₗ (LinearMap.ker Q).subtype)
      have hQX' : ∀ k : LinearMap.ker Q, Q (P (X k)) = 0 := fun k => by
        simpa using LinearMap.congr_fun hQX k
      have hcomm' : ∀ k : LinearMap.ker Q,
          πK (P (X k)) - X (πK (P k)) = Y (Q (P k)) := fun k => by
        simpa using LinearMap.congr_fun hcomm k
      let a1 : V →ₗ[ℂ] V := (LinearMap.ker Q).subtype ∘ₗ (X ∘ₗ πK + Y ∘ₗ Q)
      have ha1 : ∀ v, a1 v = (X (πK v) : V) + (Y (Q v) : V) := fun v => by simp [a1]
      have hker : ∀ k : LinearMap.ker Q, Q (k : V) = 0 := fun k => LinearMap.mem_ker.1 k.2
      have hπK : ∀ k : LinearMap.ker Q, πK (k : V) = k := fun k => by
        apply Subtype.ext
        rw [hπ, hker]
        simp
      have ha1K : ∀ k : LinearMap.ker Q, a1 (k : V) = (X k : V) := fun k => by
        rw [ha1, hπK, hker]
        simp
      have hPX : ∀ k : LinearMap.ker Q, P (a1 (k : V)) = a1 (P (k : V)) := fun k => by
        rw [ha1K, ha1]
        have h1 := congrArg Subtype.val (hcomm' k)
        rw [Submodule.coe_sub, hπ (P (X k)), hQX' k, map_zero, sub_zero] at h1
        rw [← h1]
        abel
      refine ⟨a1, (P ∘ₗ a1 - a1 ∘ₗ P) ∘ₗ σ, ?_, ?_, ?_⟩
      · rintro ⟨h1, -⟩
        apply hne
        have hX : X = 0 := by
          apply LinearMap.ext
          intro k
          apply Subtype.ext
          have := ha1K k
          rw [h1] at this
          simpa using this.symm
        refine ⟨hX, ?_⟩
        apply LinearMap.ext
        intro w
        apply Subtype.ext
        have := ha1 (σ w)
        rw [h1, hX, hσ'] at this
        simpa using this.symm
      · ext v
        simp [a1]
      · ext v
        have hu : v - σ (Q v) ∈ LinearMap.ker Q := by simp [hσ']
        have := hPX ⟨v - σ (Q v), hu⟩
        simp only [map_sub] at this
        simp only [LinearMap.sub_apply, LinearMap.comp_apply]
        rw [sub_eq_sub_iff_add_eq_add] at this ⊢
        rw [this, add_comm]

end OMA.P_mo_208316

theorem OMA.solution : type_of% @OMA.S_mo_208316.main := by
  intro n k hkn hdiv A l
  have hdiv' : ¬ k ∣ (n - k) := fun h => hdiv (by
    have := dvd_add h (dvd_refl k)
    rwa [Nat.sub_add_cancel hkn] at this)
  let P : Matrix (Fin (n - k)) (Fin (n - k)) ℂ := fun j i => l (Matrix.single i j 1, 0)
  let Q : Matrix (Fin k) (Fin (n - k)) ℂ := fun j i => l (0, Matrix.single i j 1)
  let L1 : Matrix (Fin (n - k)) (Fin (n - k)) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun b => (P * b).trace
      map_add' := fun x y => by simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c x => by simp [Matrix.trace_smul] }
  let L2 : Matrix (Fin (n - k)) (Fin k) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun b => (Q * b).trace
      map_add' := fun x y => by simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c x => by simp [Matrix.trace_smul] }
  have h1 : l ∘ₗ LinearMap.inl ℂ _ _ = L1 := by
    apply Matrix.ext_linearMap
    intro i j
    apply LinearMap.ext_ring
    show l (Matrix.single i j (1 : ℂ), 0) = (P * Matrix.single i j (1 : ℂ)).trace
    rw [Matrix.trace_mul_single]
    simp [P]
  have h2 : l ∘ₗ LinearMap.inr ℂ _ _ = L2 := by
    apply Matrix.ext_linearMap
    intro i j
    apply LinearMap.ext_ring
    show l (0, Matrix.single i j (1 : ℂ)) = (Q * Matrix.single i j (1 : ℂ)).trace
    rw [Matrix.trace_mul_single]
    simp [Q]
  have hl : ∀ b : A, l b = (P * b.1).trace + (Q * b.2).trace := by
    intro b
    have e : b = (b.1, 0) + (0, b.2) := by rw [Prod.mk_add_mk, add_zero, zero_add]
    have e1 : l (b.1, 0) = (P * b.1).trace := LinearMap.congr_fun h1 b.1
    have e2 : l (0, b.2) = (Q * b.2).trace := LinearMap.congr_fun h2 b.2
    rw [← e1, ← e2, ← map_add, ← e]
  obtain ⟨a1l, a2l, hne, hQa, hc⟩ := OMA.P_mo_208316.key (n - k) (Fin (n - k) → ℂ) (Fin k → ℂ)
    (by simp) (by simpa using hdiv') (Matrix.toLin' P) (Matrix.toLin' Q)
  have hQM : Q * LinearMap.toMatrix' a1l = 0 := by
    have := congrArg LinearMap.toMatrix' hQa
    simpa [LinearMap.toMatrix'_comp] using this
  have hcM : P * LinearMap.toMatrix' a1l - LinearMap.toMatrix' a1l * P
      = LinearMap.toMatrix' a2l * Q := by
    have := congrArg LinearMap.toMatrix' hc
    simpa [LinearMap.toMatrix'_comp] using this
  refine ⟨(LinearMap.toMatrix' a1l, LinearMap.toMatrix' a2l), ?_, ?_⟩
  · intro h0
    apply hne
    have h01 : LinearMap.toMatrix' a1l = 0 := congrArg Prod.fst h0
    have h02 : LinearMap.toMatrix' a2l = 0 := congrArg Prod.snd h0
    exact ⟨by simpa using h01, by simpa using h02⟩
  · intro b
    rw [hl]
    have e1 : (P * (LinearMap.toMatrix' a1l * b.1 - b.1 * LinearMap.toMatrix' a1l)).trace
        = (LinearMap.toMatrix' a2l * Q * b.1).trace := by
      rw [← hcM, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm (P * b.1) (LinearMap.toMatrix' a1l), ← Matrix.mul_assoc]
    have e2 : (Q * (LinearMap.toMatrix' a1l * b.2 - b.1 * LinearMap.toMatrix' a2l)).trace
        = -(LinearMap.toMatrix' a2l * Q * b.1).trace := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hQM, Matrix.zero_mul, zero_sub, Matrix.trace_neg,
        ← Matrix.mul_assoc, Matrix.trace_mul_comm (Q * b.1) (LinearMap.toMatrix' a2l),
        ← Matrix.mul_assoc]
    show (P * (LinearMap.toMatrix' a1l * b.1 - b.1 * LinearMap.toMatrix' a1l)).trace
      + (Q * (LinearMap.toMatrix' a1l * b.2 - b.1 * LinearMap.toMatrix' a2l)).trace = 0
    rw [e1, e2]
    ring
