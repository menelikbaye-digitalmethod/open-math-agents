import OMAStatements.S_mo_105906
import Mathlib

open OMA.S_mo_105906

/-- The unit vector at index `j`. -/
def ev (j : ℤ) : V := ⟨Pi.single j 1, by
  change (Function.support _).Finite
  exact (Set.finite_singleton j).subset (Pi.support_single_subset)⟩

theorem ev_apply (j i : ℤ) : (ev j : ℤ → ℂ) i = if i = j then 1 else 0 := by
  simp [ev, Pi.single_apply]

theorem lc : LocallyConvexSpace ℝ V :=
  Topology.IsInducing.locallyConvexSpace (f := (sequenceSpace.subtype.restrictScalars ℝ))
    Topology.IsInducing.subtypeVal

theorem notfin : ¬ Module.Finite ℂ V := by
  intro hf
  have hli : LinearIndependent ℂ ev := by
    have : LinearIndependent ℂ (fun j : ℤ => (Pi.single j (1 : ℂ) : ℤ → ℂ)) :=
      Pi.linearIndependent_single_one ℤ ℂ
    exact LinearIndependent.of_comp sequenceSpace.subtype this
  exact Module.Finite.not_linearIndependent_of_infinite ev hli

theorem nonorm : ¬ ∃ F : V → ℝ, Continuous F ∧
      (∀ v : V, v ≠ 0 → 0 < F v) ∧
      ∀ (c : ℂ) (v : V), F (c • v) = ‖c‖ * F v := by
  rintro ⟨F, hF, hpos, hhom⟩
  have h0 : F 0 = 0 := by
    have := hhom 0 0
    simpa using this
  have hne : ∀ j : ℤ, ev j ≠ 0 := by
    intro j h
    have := congrArg (fun v : V => (v : ℤ → ℂ) j) h
    simp [ev_apply] at this
  let w : ℕ → V := fun k => ((F (ev k))⁻¹ : ℂ) • ev k
  have hw1 : ∀ k, F (w k) = 1 := by
    intro k
    simp only [w, hhom]
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos _ (hne k))]
    exact inv_mul_cancel₀ (hpos _ (hne k)).ne'
  have hw0 : Filter.Tendsto w Filter.atTop (nhds 0) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro i
    apply tendsto_const_nhds.congr'
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨i.toNat + 1, fun k hk => ?_⟩
    have hik : i ≠ (k : ℤ) := by omega
    simp [w, ev_apply, hik]
  have := (hF.tendsto 0).comp hw0
  rw [h0] at this
  have h1 : Filter.Tendsto (F ∘ w) Filter.atTop (nhds 1) := by
    have : F ∘ w = fun _ => 1 := funext hw1
    rw [this]; exact tendsto_const_nhds
  have := tendsto_nhds_unique this h1
  norm_num at this

theorem fin_shift (v : V) : (Function.support (fun i => (v : ℤ → ℂ) (i - 1))).Finite := by
  have hv : (Function.support (v : ℤ → ℂ)).Finite := v.2
  have : Function.support (fun i => (v : ℤ → ℂ) (i - 1)) = (fun i => i + 1) '' Function.support (v : ℤ → ℂ) := by
    ext i
    simp only [Function.mem_support, Set.mem_image]
    constructor
    · intro h; exact ⟨i - 1, h, by ring⟩
    · rintro ⟨j, hj, rfl⟩; simpa using hj
  rw [this]; exact hv.image _

theorem fin_shift' (v : V) : (Function.support (fun i => (v : ℤ → ℂ) (i + 1))).Finite := by
  have hv : (Function.support (v : ℤ → ℂ)).Finite := v.2
  have : Function.support (fun i => (v : ℤ → ℂ) (i + 1)) = (fun i => i - 1) '' Function.support (v : ℤ → ℂ) := by
    ext i
    simp only [Function.mem_support, Set.mem_image]
    constructor
    · intro h; exact ⟨i + 1, h, by ring⟩
    · rintro ⟨j, hj, rfl⟩; simpa using hj
  rw [this]; exact hv.image _

def shiftL : V ≃ₗ[ℂ] V where
  toFun v := ⟨fun i => (v : ℤ → ℂ) (i - 1), fin_shift v⟩
  map_add' v w := by apply Subtype.ext; funext i; simp
  map_smul' c v := by apply Subtype.ext; funext i; simp
  invFun v := ⟨fun i => (v : ℤ → ℂ) (i + 1), fin_shift' v⟩
  left_inv v := by apply Subtype.ext; funext i; simp
  right_inv v := by apply Subtype.ext; funext i; simp

def shiftC : V ≃L[ℂ] V where
  toLinearEquiv := shiftL
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (continuous_apply (i - 1)).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (continuous_apply (i + 1)).comp continuous_subtype_val

theorem noeig (z : ℂ) (v : V) (h : shiftC v = z • v) : v = 0 := by
  by_contra hv
  have hfin : (Function.support (v : ℤ → ℂ)).Finite := v.2
  have hne : (Function.support (v : ℤ → ℂ)).Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty, Function.support_eq_empty_iff] at he
    exact hv (Subtype.ext he)
  set S := hfin.toFinset
  have hS : S.Nonempty := by simpa [S] using hne
  set M := S.max' hS
  have hM : M ∈ S := S.max'_mem hS
  have hM1 : (M + 1) ∉ S := fun h1 => by
    have := S.le_max' _ h1
    omega
  simp only [S, Set.Finite.mem_toFinset, Function.mem_support, not_not] at hM hM1
  have := congrArg (fun u : V => (u : ℤ → ℂ) (M + 1)) h
  simp only [shiftC, shiftL] at this
  change (v : ℤ → ℂ) (M + 1 - 1) = z * (v : ℤ → ℂ) (M + 1) at this
  rw [hM1, mul_zero, show M + 1 - 1 = M by ring] at this
  exact hM this

theorem OMA.solution : type_of% @OMA.S_mo_105906.main :=
  ⟨lc, notfin, nonorm, shiftC, noeig⟩
