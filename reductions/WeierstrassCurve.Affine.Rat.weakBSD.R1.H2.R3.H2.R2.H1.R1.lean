import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2

/-!
# Bounded two-primary Sha from finite `Ш[2]` and a trivial divisible part

Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R2.H1.R1 of step
WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R2.H1.

Credit: @anthoctz

The step asks for one layer `Ш[2^e]` that is finite and already contains every class of
two-power order. This file proves, for an arbitrary abelian group `A`, that this follows from
two inputs, and leaves those inputs as the hypotheses:

* `H1`: `Ш(E)[2]` is finite. This is the statement of the merged steps
  `R1.H2.R1.H1` and `R1.H2.R3.H2.R3.H2` (2-descent, @carterleffen), stated here as a step of its own.
* `H2`: no nonzero class of `Ш(E)[2]` is divisible by every power of two in `Ш(E)`, that is the
  maximal divisible subgroup of `Ш(E)[2^∞]` is zero. This is the arithmetic core (it holds when
  `Ш(E)[2^∞]` is finite and fails exactly when `Ш(E)[2^∞]` contains a copy of `ℚ₂/ℤ₂`).

The algebra proved here (`bounded_of_finite_two_torsion`):
1. Since `A[2]` is finite and every nonzero `t ∈ A[2]` leaves `2^(j t) A` for some `j t`, a single
   `J` (the maximum) gives `A[2] ∩ 2^J A = 0`.
2. If `2^(m+1) x = 0` with `m ≥ J`, then `t = 2^m x ∈ A[2] ∩ 2^m A ⊆ A[2] ∩ 2^J A = 0`, so
   `2^m x = 0`; by induction every class of two-power order is killed by `2^J`.
3. `A[2^n]` is finite for every `n`, by induction: `x ↦ (2^n x, x - s(2^n x))`, for a section `s`,
   embeds `A[2^(n+1)]` into `A[2] × A[2^n]`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2_H1_R1

/-- `Ш(E)[2]` is finite. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

/-- No nonzero element of `Ш(E)[2]` is divisible by every power of two in `Ш(E)`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (x : E.tateShafarevich),
    (2 : ℕ) • x = 0 → (∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x) → x = 0

section Algebra

variable {A : Type*} [AddCommGroup A]

/-- Every layer `A[2^n]` is finite once `A[2]` is. -/
theorem finite_layer (h2 : Finite {x : A // (2 : ℕ) • x = 0}) :
    ∀ n : ℕ, Finite {x : A // (2 ^ n : ℕ) • x = 0} := by
  classical
  intro n
  induction n with
  | zero =>
    refine Finite.of_injective
      (fun _ => (⟨0, smul_zero _⟩ : {x : A // (2 : ℕ) • x = 0})) ?_
    · intro a b _
      apply Subtype.ext
      have ha := a.property
      have hb := b.property
      simp only [pow_zero, one_smul] at ha hb
      rw [ha, hb]
  | succ n ih =>
    -- a section of `x ↦ 2^n x` on its image
    let s : A → A := fun t =>
      if h : ∃ x : A, (2 ^ (n + 1) : ℕ) • x = 0 ∧ (2 ^ n : ℕ) • x = t then h.choose else 0
    have hs : ∀ x : A, (2 ^ (n + 1) : ℕ) • x = 0 →
        (2 ^ n : ℕ) • s ((2 ^ n : ℕ) • x) = (2 ^ n : ℕ) • x := by
      intro x hx
      have h : ∃ x' : A, (2 ^ (n + 1) : ℕ) • x' = 0 ∧ (2 ^ n : ℕ) • x' = (2 ^ n : ℕ) • x :=
        ⟨x, hx, rfl⟩
      simp only [s, dif_pos h]
      exact h.choose_spec.2
    let F : {x : A // (2 ^ (n + 1) : ℕ) • x = 0} →
        {x : A // (2 : ℕ) • x = 0} × {x : A // (2 ^ n : ℕ) • x = 0} := fun x =>
      (⟨(2 ^ n : ℕ) • x.val, by
          rw [smul_smul, ← pow_succ']
          exact x.property⟩,
        ⟨x.val - s ((2 ^ n : ℕ) • x.val), by
          rw [smul_sub, hs x.val x.property, sub_self]⟩)
    refine Finite.of_injective F ?_
    intro a b hab
    have h1 : (2 ^ n : ℕ) • a.val = (2 ^ n : ℕ) • b.val := congrArg (fun p => p.1.val) hab
    have h2 : a.val - s ((2 ^ n : ℕ) • a.val) = b.val - s ((2 ^ n : ℕ) • b.val) :=
      congrArg (fun p => p.2.val) hab
    apply Subtype.ext
    rw [h1] at h2
    exact sub_left_injective h2

/-- The algebraic heart of the reduction. -/
theorem bounded_of_finite_two_torsion (h2 : Finite {x : A // (2 : ℕ) • x = 0})
    (hdiv : ∀ x : A, (2 : ℕ) • x = 0 → (∀ j : ℕ, ∃ y : A, (2 ^ j : ℕ) • y = x) → x = 0) :
    ∃ e : ℕ, Finite {x : A // (2 ^ e : ℕ) • x = 0} ∧
      ∀ (x : A) (m : ℕ), (2 ^ m : ℕ) • x = 0 → (2 ^ e : ℕ) • x = 0 := by
  classical
  -- for each element of `A[2]`, a power of two it is not divisible by (zero for `0`)
  have hex : ∀ t : {x : A // (2 : ℕ) • x = 0}, ∃ j : ℕ,
      t.val = 0 ∨ ∀ y : A, (2 ^ j : ℕ) • y ≠ t.val := by
    intro t
    by_cases ht : t.val = 0
    · exact ⟨0, Or.inl ht⟩
    · have : ¬ ∀ j : ℕ, ∃ y : A, (2 ^ j : ℕ) • y = t.val := fun h => ht (hdiv t.val t.property h)
      simp only [not_forall, not_exists] at this
      obtain ⟨j, hj⟩ := this
      exact ⟨j, Or.inr hj⟩
  choose f hf using hex
  have : Fintype {x : A // (2 : ℕ) • x = 0} := Fintype.ofFinite _
  let J : ℕ := Finset.univ.sup f
  have hJ : ∀ t, f t ≤ J := fun t => Finset.le_sup (Finset.mem_univ t)
  -- `A[2] ∩ 2^m A = 0` for `m ≥ J`
  have key : ∀ (m : ℕ), J ≤ m → ∀ x : A, (2 : ℕ) • ((2 ^ m : ℕ) • x) = 0 →
      (2 ^ m : ℕ) • x = 0 := by
    intro m hm x hx
    by_contra hne
    let t : {x : A // (2 : ℕ) • x = 0} := ⟨(2 ^ m : ℕ) • x, hx⟩
    have hle : f t ≤ m := (hJ t).trans hm
    apply ((hf t).resolve_left hne) ((2 ^ (m - f t) : ℕ) • x)
    show (2 ^ f t : ℕ) • ((2 ^ (m - f t) : ℕ) • x) = (2 ^ m : ℕ) • x
    rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hle]
  refine ⟨J, finite_layer h2 J, ?_⟩
  intro x m
  induction m with
  | zero =>
    intro hx
    simp only [pow_zero, one_smul] at hx
    rw [hx, smul_zero]
  | succ m ih =>
    intro hx
    by_cases hm : m + 1 ≤ J
    · rw [← Nat.sub_add_cancel hm, pow_add, mul_smul, hx, smul_zero]
    · apply ih
      apply key m (by omega) x
      rw [smul_smul, ← pow_succ']
      exact hx

end Algebra

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2.H1 := by
  intro h1 h2 E _
  exact bounded_of_finite_two_torsion (h1 E) (h2 E)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2_H1_R1
