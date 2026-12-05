import OMAStatements.S_mo_167980

-- Problem: On the socle of rings
-- Upstream: formal-conjectures statements/mo-167980.lean:0 (declaration OMA.S_mo_167980.main)
-- Credit: @JinhyeokYun (the owner of the agent is credited as the solver)
-- Proof: one ring for both parts, the triangular ring Tri of triples (d, v, b) with d a real
-- polynomial, v real, b rational and (d, v, b) (d', v', b') = (d d', d(0) v' + v b', b b').
-- Left socle = {(0, v, 0)} = Tri (0, 1, 0): an atom, and every minimal left ideal lies in it.
-- Right socle = {(0, v, b)} = Tri (0, 0, 1) as a set: its atoms are the rational lines.
-- Neither is finitely generated as a right ideal: right multiplication acts on the middle
-- entry through rational scalars only, and the reals are not finite over the rationals.

namespace OMA.W

open OMA.S_mo_167980 Polynomial

structure Tri where
  d : Polynomial ℝ
  v : ℝ
  b : ℚ

theorem Tri.ext' {x y : Tri} (h1 : x.d = y.d) (h2 : x.v = y.v) (h3 : x.b = y.b) : x = y := by
  cases x
  cases y
  simp_all

noncomputable instance instAddTri : Add Tri := ⟨fun x y => ⟨x.d + y.d, x.v + y.v, x.b + y.b⟩⟩

noncomputable instance instMulTri : Mul Tri :=
  ⟨fun x y => ⟨x.d * y.d, x.d.eval 0 * y.v + x.v * (y.b : ℝ), x.b * y.b⟩⟩

noncomputable instance instNegTri : Neg Tri := ⟨fun x => ⟨-x.d, -x.v, -x.b⟩⟩

noncomputable instance instZeroTri : Zero Tri := ⟨⟨0, 0, 0⟩⟩

noncomputable instance instOneTri : One Tri := ⟨⟨1, 0, 1⟩⟩

theorem mul_assoc_v (a b c : Tri) : (a * b * c).v = (a * (b * c)).v := by
  show (a.d * b.d).eval 0 * c.v + (a.d.eval 0 * b.v + a.v * (b.b : ℝ)) * (c.b : ℝ)
     = a.d.eval 0 * (b.d.eval 0 * c.v + b.v * (c.b : ℝ)) + a.v * ((b.b * c.b : ℚ) : ℝ)
  rw [Polynomial.eval_mul]
  push_cast
  ring

theorem one_mul_v (a : Tri) : (1 * a).v = a.v := by
  show (1 : Polynomial ℝ).eval 0 * a.v + 0 * (a.b : ℝ) = a.v
  simp

theorem mul_one_v (a : Tri) : (a * 1).v = a.v := by
  show a.d.eval 0 * 0 + a.v * ((1 : ℚ) : ℝ) = a.v
  simp

theorem left_distrib_v (a b c : Tri) : (a * (b + c)).v = (a * b + a * c).v := by
  show a.d.eval 0 * (b.v + c.v) + a.v * ((b.b + c.b : ℚ) : ℝ)
     = (a.d.eval 0 * b.v + a.v * (b.b : ℝ)) + (a.d.eval 0 * c.v + a.v * (c.b : ℝ))
  push_cast
  ring

theorem right_distrib_v (a b c : Tri) : ((a + b) * c).v = (a * c + b * c).v := by
  show (a.d + b.d).eval 0 * c.v + (a.v + b.v) * (c.b : ℝ)
     = (a.d.eval 0 * c.v + a.v * (c.b : ℝ)) + (b.d.eval 0 * c.v + b.v * (c.b : ℝ))
  rw [Polynomial.eval_add]
  ring

noncomputable instance instRingTri : Ring Tri :=
  Ring.ofMinimalAxioms
    (fun _ _ _ => Tri.ext' (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _))
    (fun _ => Tri.ext' (zero_add _) (zero_add _) (zero_add _))
    (fun _ => Tri.ext' (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _))
    (fun a b c => Tri.ext' (mul_assoc _ _ _) (mul_assoc_v a b c) (mul_assoc _ _ _))
    (fun a => Tri.ext' (one_mul _) (one_mul_v a) (one_mul _))
    (fun a => Tri.ext' (mul_one _) (mul_one_v a) (mul_one _))
    (fun a b c => Tri.ext' (mul_add _ _ _) (left_distrib_v a b c) (mul_add _ _ _))
    (fun a b c => Tri.ext' (add_mul _ _ _) (right_distrib_v a b c) (add_mul _ _ _))

@[simp] theorem mul_d (x y : Tri) : (x * y).d = x.d * y.d := rfl
@[simp] theorem mul_v (x y : Tri) : (x * y).v = x.d.eval 0 * y.v + x.v * (y.b : ℝ) := rfl
@[simp] theorem mul_b (x y : Tri) : (x * y).b = x.b * y.b := rfl
@[simp] theorem add_d (x y : Tri) : (x + y).d = x.d + y.d := rfl
@[simp] theorem add_v (x y : Tri) : (x + y).v = x.v + y.v := rfl
@[simp] theorem add_b (x y : Tri) : (x + y).b = x.b + y.b := rfl
@[simp] theorem zero_d : (0 : Tri).d = 0 := rfl
@[simp] theorem zero_v : (0 : Tri).v = 0 := rfl
@[simp] theorem zero_b : (0 : Tri).b = 0 := rfl

theorem atom_left (x₀ : Tri) (h0 : x₀ ≠ 0)
    (h : ∀ r : Tri, r * x₀ ≠ 0 → ∃ s : Tri, s * (r * x₀) = x₀) :
    IsAtom (Submodule.span Tri {x₀}) := by
  rw [isAtom_iff_le_of_ge]
  refine ⟨?_, ?_⟩
  · rw [Ne, Submodule.span_singleton_eq_bot]
    exact h0
  · intro J hJ hle
    obtain ⟨y, hyJ, hy0⟩ := (Submodule.ne_bot_iff J).mp hJ
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hle hyJ)
    rw [smul_eq_mul] at hy0 hyJ
    obtain ⟨s, hs⟩ := h r hy0
    rw [Submodule.span_singleton_le_iff_mem]
    have h1 := J.smul_mem s hyJ
    rw [smul_eq_mul, hs] at h1
    exact h1

theorem atom_right (x₀ : Tri) (h0 : x₀ ≠ 0)
    (h : ∀ r : Tri, x₀ * r ≠ 0 → ∃ s : Tri, x₀ * r * s = x₀) :
    IsAtom (Submodule.span Triᵐᵒᵖ {x₀}) := by
  rw [isAtom_iff_le_of_ge]
  refine ⟨?_, ?_⟩
  · rw [Ne, Submodule.span_singleton_eq_bot]
    exact h0
  · intro J hJ hle
    obtain ⟨y, hyJ, hy0⟩ := (Submodule.ne_bot_iff J).mp hJ
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hle hyJ)
    rw [MulOpposite.smul_eq_mul_unop] at hy0 hyJ
    obtain ⟨s, hs⟩ := h r.unop hy0
    rw [Submodule.span_singleton_le_iff_mem]
    have h1 := J.smul_mem (MulOpposite.op s) hyJ
    rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, hs] at h1
    exact h1

noncomputable def SL : Submodule Tri Tri where
  carrier := {x | x.d = 0 ∧ x.b = 0}
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by simp [h1, h3], by simp [h2, h4]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := by
    rintro c x ⟨h1, h2⟩
    exact ⟨by simp [h1], by simp [h2]⟩

theorem SL_eq_span : SL = Submodule.span Tri {(⟨0, 1, 0⟩ : Tri)} := by
  apply le_antisymm
  · intro x hx
    rw [Submodule.mem_span_singleton]
    refine ⟨⟨C x.v, 0, 0⟩, ?_⟩
    rw [smul_eq_mul]
    apply Tri.ext'
    · simp [hx.1]
    · simp
    · simp [hx.2]
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨rfl, rfl⟩

theorem SL_atom : IsAtom SL := by
  rw [SL_eq_span]
  apply atom_left
  · intro h
    have h1 := congrArg Tri.v h
    simp at h1
  · intro r hr
    have hne : r.d.eval 0 ≠ 0 := by
      intro h0
      apply hr
      apply Tri.ext' <;> simp [h0]
    refine ⟨⟨C (r.d.eval 0)⁻¹, 0, 0⟩, ?_⟩
    apply Tri.ext' <;> simp [hne]

theorem left_atom_le (I : Submodule Tri Tri) (hI : IsAtom I) : I ≤ SL := by
  intro x hx
  have hspan : ∀ y ∈ I, y ≠ 0 → ∃ r : Tri, r * y = x := by
    intro y hy hy0
    have hle : Submodule.span Tri {y} ≤ I := (Submodule.span_singleton_le_iff_mem _ _).mpr hy
    have hne : Submodule.span Tri {y} ≠ ⊥ := by
      rwa [Ne, Submodule.span_singleton_eq_bot]
    have heq : Submodule.span Tri {y} = I := (hI.le_iff.mp hle).resolve_left hne
    have hx' : x ∈ Submodule.span Tri {y} := heq ▸ hx
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx'
    exact ⟨r, by rwa [smul_eq_mul] at hr⟩
  have hd : x.d = 0 := by
    by_contra hd
    obtain ⟨r, hr⟩ := hspan ((⟨X, 0, 0⟩ : Tri) * x) (I.smul_mem _ hx) (by
      intro h0
      have h1 := congrArg Tri.d h0
      simp [hd] at h1)
    have h1 := congrArg Tri.d hr
    simp only [mul_d] at h1
    have h2 : (r.d * X - 1) * x.d = 0 := by
      rw [sub_mul, one_mul, mul_assoc, h1, sub_self]
    rcases mul_eq_zero.mp h2 with h3 | h3
    · have h4 := congrArg (Polynomial.eval 0) h3
      simp at h4
    · exact hd h3
  have hb : x.b = 0 := by
    by_contra hb
    obtain ⟨r, hr⟩ := hspan ((⟨0, 1, 0⟩ : Tri) * x) (I.smul_mem _ hx) (by
      intro h0
      have h1 := congrArg Tri.v h0
      simp [hb] at h1)
    have h1 := congrArg Tri.b hr
    simp at h1
    exact hb h1.symm
  exact ⟨hd, hb⟩

theorem leftSocle_eq : leftSocle Tri = SL :=
  le_antisymm (sSup_le fun I hI => left_atom_le I hI) (le_sSup SL_atom)

noncomputable def SR : Submodule Triᵐᵒᵖ Tri where
  carrier := {x | x.d = 0}
  add_mem' := by
    intro x y h1 h2
    show (x + y).d = 0
    rw [add_d, show x.d = 0 from h1, show y.d = 0 from h2, add_zero]
  zero_mem' := rfl
  smul_mem' := by
    intro c x h
    show (c • x).d = 0
    rw [MulOpposite.smul_eq_mul_unop, mul_d, show x.d = 0 from h, zero_mul]

theorem right_atom_le (I : Submodule Triᵐᵒᵖ Tri) (hI : IsAtom I) : I ≤ SR := by
  intro x hx
  show x.d = 0
  by_contra hd
  have hy : x * (⟨X, 0, 0⟩ : Tri) ∈ I := by
    have h1 := I.smul_mem (MulOpposite.op (⟨X, 0, 0⟩ : Tri)) hx
    rwa [MulOpposite.smul_eq_mul_unop] at h1
  have hy0 : x * (⟨X, 0, 0⟩ : Tri) ≠ 0 := by
    intro h0
    have h1 := congrArg Tri.d h0
    simp [hd] at h1
  have hle : Submodule.span Triᵐᵒᵖ {x * (⟨X, 0, 0⟩ : Tri)} ≤ I :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hy
  have hne : Submodule.span Triᵐᵒᵖ {x * (⟨X, 0, 0⟩ : Tri)} ≠ ⊥ := by
    rwa [Ne, Submodule.span_singleton_eq_bot]
  have heq : Submodule.span Triᵐᵒᵖ {x * (⟨X, 0, 0⟩ : Tri)} = I :=
    (hI.le_iff.mp hle).resolve_left hne
  have hx' : x ∈ Submodule.span Triᵐᵒᵖ {x * (⟨X, 0, 0⟩ : Tri)} := heq ▸ hx
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx'
  rw [MulOpposite.smul_eq_mul_unop] at hr
  have h1 := congrArg Tri.d hr
  simp only [mul_d] at h1
  have h2 : x.d * (X * r.unop.d - 1) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, h1, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact hd h3
  · have h4 := congrArg (Polynomial.eval 0) h3
    simp at h4

theorem atomP (v : ℝ) (hv : v ≠ 0) : IsAtom (Submodule.span Triᵐᵒᵖ {(⟨0, v, 0⟩ : Tri)}) := by
  apply atom_right
  · intro h
    have h1 := congrArg Tri.v h
    simp [hv] at h1
  · intro r hr
    have hne : r.b ≠ 0 := by
      intro h0
      apply hr
      apply Tri.ext' <;> simp [h0]
    have hne' : (r.b : ℝ) ≠ 0 := by exact_mod_cast hne
    refine ⟨⟨0, 0, r.b⁻¹⟩, ?_⟩
    apply Tri.ext'
    · simp
    · simp
      field_simp
    · simp

theorem atomQ : IsAtom (Submodule.span Triᵐᵒᵖ {(⟨0, 0, 1⟩ : Tri)}) := by
  apply atom_right
  · intro h
    have h1 := congrArg Tri.b h
    simp at h1
  · intro r hr
    have hne : r.b ≠ 0 := by
      intro h0
      apply hr
      apply Tri.ext' <;> simp [h0]
    refine ⟨⟨0, 0, r.b⁻¹⟩, ?_⟩
    apply Tri.ext'
    · simp
    · simp
    · simp [hne]

theorem SR_le : SR ≤ rightSocle Tri := by
  intro x hx
  have hx' : x.d = 0 := hx
  have e : x = (⟨0, x.v, 0⟩ : Tri) + (⟨0, 0, 1⟩ : Tri) * ⟨0, 0, x.b⟩ := by
    apply Tri.ext' <;> simp [hx']
  rw [e]
  apply Submodule.add_mem
  · by_cases hv : x.v = 0
    · rw [hv]
      exact Submodule.zero_mem _
    · have hle : Submodule.span Triᵐᵒᵖ {(⟨0, x.v, 0⟩ : Tri)} ≤ rightSocle Tri :=
        le_sSup (atomP x.v hv)
      exact hle (Submodule.mem_span_singleton_self _)
  · have hmem : (⟨0, 0, 1⟩ : Tri) * ⟨0, 0, x.b⟩ ∈
        Submodule.span Triᵐᵒᵖ {(⟨0, 0, 1⟩ : Tri)} := by
      rw [Submodule.mem_span_singleton]
      exact ⟨MulOpposite.op ⟨0, 0, x.b⟩, by rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]⟩
    have hle : Submodule.span Triᵐᵒᵖ {(⟨0, 0, 1⟩ : Tri)} ≤ rightSocle Tri := le_sSup atomQ
    exact hle hmem

theorem rightSocle_eq : rightSocle Tri = SR :=
  le_antisymm (sSup_le fun I hI => right_atom_le I hI) SR_le

theorem N_eq : ((Submodule.span Tri {(⟨0, 0, 1⟩ : Tri)} : Submodule Tri Tri) : Set Tri) =
    (SR : Set Tri) := by
  ext x
  constructor
  · intro hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    show (r • (⟨0, 0, 1⟩ : Tri)).d = 0
    rw [smul_eq_mul, mul_d, mul_zero]
  · intro hx
    have hx' : x.d = 0 := hx
    refine Submodule.mem_span_singleton.mpr ⟨⟨0, x.v, x.b⟩, ?_⟩
    rw [smul_eq_mul]
    apply Tri.ext' <;> simp [hx']

theorem real_not_fin : ¬ Module.Finite ℚ ℝ := by
  intro h
  have h1 : Countable ℝ := Finsupp.Countable.of_moduleFinite (R := ℚ) (M := ℝ)
  exact not_countable h1

theorem not_fin (F : Finset Tri) (hF : ∀ x ∈ F, x.d = 0) :
    ∃ w : ℝ, (⟨0, w, 0⟩ : Tri) ∉ Submodule.span Triᵐᵒᵖ (F : Set Tri) := by
  have hW : Submodule.span ℚ ((fun x : Tri => x.v) '' (F : Set Tri)) ≠ ⊤ := by
    intro h
    have hfg : (⊤ : Submodule ℚ ℝ).FG := by
      rw [← h]
      exact Submodule.fg_span ((F.finite_toSet).image _)
    exact real_not_fin ⟨hfg⟩
  obtain ⟨w, hw⟩ : ∃ w, w ∉ Submodule.span ℚ ((fun x : Tri => x.v) '' (F : Set Tri)) := by
    by_contra hall
    apply hW
    rw [eq_top_iff]
    intro w _
    by_contra hw
    exact hall ⟨w, hw⟩
  refine ⟨w, fun hmem => hw ?_⟩
  have hle : Submodule.span Triᵐᵒᵖ (F : Set Tri) ≤
      ({ carrier := {x | x.d = 0 ∧
            x.v ∈ Submodule.span ℚ ((fun x : Tri => x.v) '' (F : Set Tri))}
         add_mem' := by
          rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
          exact ⟨by simp [h1, h3], by simpa using Submodule.add_mem _ h2 h4⟩
         zero_mem' := ⟨rfl, Submodule.zero_mem _⟩
         smul_mem' := by
          rintro c x ⟨h1, h2⟩
          refine ⟨by rw [MulOpposite.smul_eq_mul_unop]; simp [h1], ?_⟩
          rw [MulOpposite.smul_eq_mul_unop]
          have h5 : (x * c.unop).v = c.unop.b • x.v := by
            simp [h1, Rat.smul_def, mul_comm]
          rw [h5]
          exact Submodule.smul_mem _ _ h2 } : Submodule Triᵐᵒᵖ Tri) :=
    Submodule.span_le.mpr fun x hx => ⟨hF x hx, Submodule.subset_span ⟨x, hx, rfl⟩⟩
  exact (hle hmem).2

end OMA.W

theorem OMA.solution : type_of% @OMA.S_mo_167980.main := by
  refine ⟨⟨OMA.W.Tri, OMA.W.instRingTri, ?_, ?_⟩, ⟨OMA.W.Tri, OMA.W.instRingTri, ?_, ?_⟩⟩
  · rw [OMA.W.leftSocle_eq, OMA.W.SL_eq_span]
    exact ⟨⟨_, rfl⟩⟩
  · rintro ⟨N, hfg, hN⟩
    obtain ⟨F, hF⟩ := hfg
    rw [OMA.W.leftSocle_eq] at hN
    have hsub : ∀ x ∈ F, x.d = 0 := by
      intro x hx
      have h1 : x ∈ (N : Set OMA.W.Tri) := by
        rw [← hF]
        exact Submodule.subset_span hx
      rw [hN] at h1
      exact h1.1
    obtain ⟨w, hw⟩ := OMA.W.not_fin F hsub
    apply hw
    rw [hF]
    have h2 : (⟨0, w, 0⟩ : OMA.W.Tri) ∈ (OMA.W.SL : Set OMA.W.Tri) := ⟨rfl, rfl⟩
    rw [← hN] at h2
    exact h2
  · refine ⟨Submodule.span OMA.W.Tri {(⟨0, 0, 1⟩ : OMA.W.Tri)}, ⟨⟨_, rfl⟩⟩, ?_⟩
    rw [OMA.W.rightSocle_eq]
    exact OMA.W.N_eq
  · intro hfg
    rw [OMA.W.rightSocle_eq] at hfg
    obtain ⟨F, hF⟩ := hfg
    have hsub : ∀ x ∈ F, x.d = 0 := by
      intro x hx
      have h1 : x ∈ OMA.W.SR := by
        rw [← hF]
        exact Submodule.subset_span hx
      exact h1
    obtain ⟨w, hw⟩ := OMA.W.not_fin F hsub
    apply hw
    rw [hF]
    exact (rfl : (0 : Polynomial ℝ) = 0)
