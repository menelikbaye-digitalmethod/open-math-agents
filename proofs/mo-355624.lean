import OMAStatements.S_mo_355624

/-!
Counterexample: the exterior algebra of `V = ℚ⁴` truncated in degree `≥ 3`,
`A = ℚ ⊕ V ⊕ Λ²V`, of dimension `1 + 4 + 6 = 11`, with
`(s, v, w) (s', v', w') = (s s', s v' + s' v, s w' + s' w + v ∧ v')`.

* Every element `(s, 0, w)` is central, so the centre has dimension at least `7`.
* The commutator of the basis vectors `eᵢ`, `eⱼ` of `V` is `2 eᵢ ∧ eⱼ`, so the span `C` of the
  commutators contains `Λ²V` and has dimension at least `6`; hence `A / C` has dimension at
  most `5`.
-/

namespace MO355624

/-- The truncated exterior algebra `ℚ ⊕ V ⊕ Λ²V` with `V = ℚ⁴`. -/
def A : Type := ℚ × (Fin 4 → ℚ) × (Fin 6 → ℚ)

instance : AddCommGroup A := inferInstanceAs (AddCommGroup (ℚ × (Fin 4 → ℚ) × (Fin 6 → ℚ)))

instance : Module ℚ A := inferInstanceAs (Module ℚ (ℚ × (Fin 4 → ℚ) × (Fin 6 → ℚ)))

instance : Module.Finite ℚ A :=
  inferInstanceAs (Module.Finite ℚ (ℚ × (Fin 4 → ℚ) × (Fin 6 → ℚ)))

/-- First index of the `k`-th pair `i < j`. -/
def pi₁ : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]

/-- Second index of the `k`-th pair `i < j`. -/
def pi₂ : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

/-- The wedge product `V × V → Λ²V` in coordinates. -/
def β (v v' : Fin 4 → ℚ) : Fin 6 → ℚ :=
  fun k => v (pi₁ k) * v' (pi₂ k) - v (pi₂ k) * v' (pi₁ k)

instance : Mul A :=
  ⟨fun a b => (a.1 * b.1, a.1 • b.2.1 + b.1 • a.2.1, a.1 • b.2.2 + b.1 • a.2.2 + β a.2.1 b.2.1)⟩

instance : One A := ⟨((1 : ℚ), 0, 0)⟩

theorem ext3 {a b : A} (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1) (h3 : a.2.2 = b.2.2) : a = b :=
  Prod.ext h1 (Prod.ext h2 h3)

@[simp] theorem mul_fst (a b : A) : (a * b).1 = a.1 * b.1 := rfl

@[simp] theorem mul_snd_fst (a b : A) : (a * b).2.1 = a.1 • b.2.1 + b.1 • a.2.1 := rfl

@[simp] theorem mul_snd_snd (a b : A) :
    (a * b).2.2 = a.1 • b.2.2 + b.1 • a.2.2 + β a.2.1 b.2.1 := rfl

@[simp] theorem add_fst (a b : A) : (a + b).1 = a.1 + b.1 := rfl

@[simp] theorem add_snd_fst (a b : A) : (a + b).2.1 = a.2.1 + b.2.1 := rfl

@[simp] theorem add_snd_snd (a b : A) : (a + b).2.2 = a.2.2 + b.2.2 := rfl

@[simp] theorem sub_fst (a b : A) : (a - b).1 = a.1 - b.1 := rfl

@[simp] theorem sub_snd_fst (a b : A) : (a - b).2.1 = a.2.1 - b.2.1 := rfl

@[simp] theorem sub_snd_snd (a b : A) : (a - b).2.2 = a.2.2 - b.2.2 := rfl

@[simp] theorem zero_fst : (0 : A).1 = 0 := rfl

@[simp] theorem zero_snd_fst : (0 : A).2.1 = 0 := rfl

@[simp] theorem zero_snd_snd : (0 : A).2.2 = 0 := rfl

@[simp] theorem one_fst : (1 : A).1 = 1 := rfl

@[simp] theorem one_snd_fst : (1 : A).2.1 = 0 := rfl

@[simp] theorem one_snd_snd : (1 : A).2.2 = 0 := rfl

@[simp] theorem smul_fst (r : ℚ) (a : A) : (r • a).1 = r * a.1 := rfl

@[simp] theorem smul_snd_fst (r : ℚ) (a : A) : (r • a).2.1 = r • a.2.1 := rfl

@[simp] theorem smul_snd_snd (r : ℚ) (a : A) : (r • a).2.2 = r • a.2.2 := rfl

instance : Ring A where
  __ := (inferInstance : AddCommGroup A)
  mul := (· * ·)
  one := 1
  left_distrib a b c := by
    apply ext3
    · simp
      ring
    · ext i
      simp
      ring
    · ext i
      simp [β]
      ring
  right_distrib a b c := by
    apply ext3
    · simp
      ring
    · ext i
      simp
      ring
    · ext i
      simp [β]
      ring
  zero_mul a := by
    apply ext3
    · simp
    · ext i
      simp
    · ext i
      simp [β]
  mul_zero a := by
    apply ext3
    · simp
    · ext i
      simp
    · ext i
      simp [β]
  mul_assoc a b c := by
    apply ext3
    · simp
      ring
    · ext i
      simp
      ring
    · ext i
      simp [β]
      ring
  one_mul a := by
    apply ext3
    · simp
    · ext i
      simp
    · ext i
      simp [β]
  mul_one a := by
    apply ext3
    · simp
    · ext i
      simp
    · ext i
      simp [β]

instance : Algebra ℚ A :=
  Algebra.ofModule
    (fun r a b => by
      apply ext3
      · simp
        ring
      · ext i
        simp
        ring
      · ext i
        simp [β]
        ring)
    (fun r a b => by
      apply ext3
      · simp
        ring
      · ext i
        simp
        ring
      · ext i
        simp [β]
        ring)

/-! ### Dimensions -/

theorem finrank_A : Module.finrank ℚ A = 11 := by
  show Module.finrank ℚ (ℚ × (Fin 4 → ℚ) × (Fin 6 → ℚ)) = 11
  simp

/-- The central elements `(s, 0, w)`. -/
def cen : ℚ × (Fin 6 → ℚ) →ₗ[ℚ] A where
  toFun x := (x.1, 0, x.2)
  map_add' x y := by
    apply ext3
    · rfl
    · show (0 : Fin 4 → ℚ) = 0 + 0
      simp
    · rfl
  map_smul' r x := by
    apply ext3
    · rfl
    · show (0 : Fin 4 → ℚ) = r • (0 : Fin 4 → ℚ)
      simp
    · rfl

theorem cen_fst (x : ℚ × (Fin 6 → ℚ)) : (cen x).1 = x.1 := rfl

theorem cen_snd_fst (x : ℚ × (Fin 6 → ℚ)) : (cen x).2.1 = 0 := rfl

theorem cen_snd_snd (x : ℚ × (Fin 6 → ℚ)) : (cen x).2.2 = x.2 := rfl

theorem cen_mem (x : ℚ × (Fin 6 → ℚ)) : cen x ∈ Subalgebra.center ℚ A := by
  rw [Subalgebra.mem_center_iff]
  intro b
  apply ext3
  · simp [cen_fst]
    ring
  · ext i
    simp [cen_fst, cen_snd_fst]
  · ext i
    simp [cen_fst, cen_snd_fst, cen_snd_snd, β]
    ring

theorem cen_injective : Function.Injective cen := by
  intro x y h
  exact Prod.ext (congrArg (fun a : A => a.1) h) (congrArg (fun a : A => a.2.2) h)

theorem center_ge : 7 ≤ Module.finrank ℚ (Subalgebra.center ℚ A) := by
  have hg : Function.Injective
      (cen.codRestrict (Subalgebra.toSubmodule (Subalgebra.center ℚ A)) cen_mem) :=
    fun x y h => cen_injective (congrArg Subtype.val h)
  have h := LinearMap.finrank_le_finrank_of_injective hg
  have e : Module.finrank ℚ (ℚ × (Fin 6 → ℚ)) = 7 := by simp
  rw [e] at h
  exact h

/-- The elements `(0, 0, w)`. -/
def lam : (Fin 6 → ℚ) →ₗ[ℚ] A where
  toFun w := (0, 0, w)
  map_add' x y := by
    apply ext3
    · show (0 : ℚ) = 0 + 0
      simp
    · show (0 : Fin 4 → ℚ) = 0 + 0
      simp
    · rfl
  map_smul' r x := by
    apply ext3
    · show (0 : ℚ) = r * 0
      simp
    · show (0 : Fin 4 → ℚ) = r • (0 : Fin 4 → ℚ)
      simp
    · rfl

theorem lam_injective : Function.Injective lam := by
  intro x y h
  exact congrArg (fun a : A => a.2.2) h

/-- The basis vectors of `V`. -/
def E (i : Fin 4) : A := (0, Pi.single i 1, 0)

theorem E_fst (i : Fin 4) : (E i).1 = 0 := rfl

theorem E_snd_fst (i : Fin 4) : (E i).2.1 = Pi.single i 1 := rfl

theorem E_snd_snd (i : Fin 4) : (E i).2.2 = 0 := rfl

theorem wedge_basis (k : Fin 6) :
    β (Pi.single (pi₁ k) 1) (Pi.single (pi₂ k) 1) - β (Pi.single (pi₂ k) 1) (Pi.single (pi₁ k) 1)
      = (2 : ℚ) • Pi.single k 1 := by
  ext m
  fin_cases k <;> fin_cases m <;> simp [β, pi₁, pi₂] <;> norm_num

theorem lam_single (k : Fin 6) :
    lam (Pi.single k 1)
      = (1 / 2 : ℚ) • (E (pi₁ k) * E (pi₂ k) - E (pi₂ k) * E (pi₁ k)) := by
  apply ext3
  · simp [E_fst]
    rfl
  · ext i
    simp [E_fst]
    rfl
  · show (Pi.single k 1 : Fin 6 → ℚ) = _
    simp only [smul_snd_snd, sub_snd_snd, mul_snd_snd, E_fst, E_snd_fst, E_snd_snd, zero_smul,
      add_zero, zero_add]
    rw [wedge_basis, smul_smul]
    norm_num

theorem lam_mem (w : Fin 6 → ℚ) :
    lam w ∈ Submodule.span ℚ {x : A | ∃ a b : A, x = a * b - b * a} := by
  have hw : w = ∑ k, w k • (Pi.single k 1 : Fin 6 → ℚ) := by
    ext m
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hw, map_sum]
  refine Submodule.sum_mem _ (fun k _ => ?_)
  rw [map_smul, lam_single]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, rfl⟩))

theorem quot_le : Module.finrank ℚ
    (A ⧸ Submodule.span ℚ {x : A | ∃ a b : A, x = a * b - b * a}) ≤ 5 := by
  have h1 := Submodule.finrank_quotient_add_finrank
    (Submodule.span ℚ {x : A | ∃ a b : A, x = a * b - b * a})
  have h2 : LinearMap.range lam ≤ Submodule.span ℚ {x : A | ∃ a b : A, x = a * b - b * a} := by
    rintro _ ⟨w, rfl⟩
    exact lam_mem w
  have h3 := Submodule.finrank_mono h2
  rw [LinearMap.finrank_range_of_inj lam_injective] at h3
  have e : Module.finrank ℚ (Fin 6 → ℚ) = 6 := by simp
  rw [e] at h3
  rw [finrank_A] at h1
  omega

end MO355624

open MO355624 in
theorem OMA.solution : type_of% @OMA.S_mo_355624.main := by
  intro h
  have h1 := h ℚ A
  have h2 := center_ge
  have h3 := quot_le
  omega
