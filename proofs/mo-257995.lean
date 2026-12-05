import OMAStatements.S_mo_257995

open Set Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace OMA.S_mo_257995

private abbrev X := lp (fun _ : ℕ => ℝ) 2

private theorem reflexive : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) := by
  let R := InnerProductSpace.toDual ℝ X
  intro f
  let f' : StrongDual ℝ X := f.comp R.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨u, hu⟩ := R.surjective f'
  refine ⟨u, ?_⟩
  ext g
  obtain ⟨v, rfl⟩ := R.surjective g
  have hh := congrArg (fun k : StrongDual ℝ X => k v) hu
  change inner ℝ u v = f (R v) at hh
  change inner ℝ v u = f (R v)
  rwa [real_inner_comm]

private noncomputable def D : Submodule ℝ X :=
  Submodule.span ℝ (Set.range fun n : ℕ => lp.single 2 n (1 : ℝ))

private theorem single_mem (n : ℕ) (r : ℝ) : lp.single 2 n r ∈ D := by
  have h := D.smul_mem r (Submodule.subset_span (Set.mem_range_self n))
  simpa [D, ← lp.single_smul] using h

private theorem denseD : Dense (D : Set X) := by
  intro x
  refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x) ?_
  exact Eventually.of_forall fun s => D.sum_mem fun n _ => single_mem n (x n)

private theorem finite_support_of_mem {x : X} (hx : x ∈ D) :
    (Function.support (x : ℕ → ℝ)).Finite := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨n, rfl⟩ := hz
      refine (Set.finite_singleton n).subset ?_
      intro i hi
      by_contra h
      exact hi (lp.single_apply_ne 2 n 1 h)
  | zero =>
      change (Function.support (fun _ : ℕ => (0 : ℝ))).Finite
      simp
  | add x y hx hy hxf hyf =>
      exact (hxf.union hyf).subset (Function.support_add x y)
  | smul r x hx hxf =>
      rw [lp.coeFn_smul]
      refine hxf.subset ?_
      intro n hn
      simp only [Function.mem_support] at hn ⊢
      contrapose! hn
      simp [Pi.smul_apply, hn]

private noncomputable def testPoint : X :=
  ⟨fun n => (1 / 2 : ℝ) ^ n, by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, abs_pow,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hs : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ 2) ^ n) :=
      summable_geometric_of_norm_lt_one (by norm_num)
    convert hs using 1
    ext n
    rw [← pow_mul, ← pow_mul, Nat.mul_comm n 2]⟩

private theorem testPoint_not_mem : testPoint ∉ D := by
  intro hu
  have h := finite_support_of_mem hu
  have he : Function.support (testPoint : ℕ → ℝ) = Set.univ := by
    ext n
    simp [testPoint, Function.mem_support]
  rw [he] at h
  exact Set.infinite_univ h

private noncomputable def ψ (x : X) : EReal := by
  classical
  exact if x ∈ D then 0 else ⊤

private theorem ψ_mem {x : X} (hx : x ∈ D) : ψ x = 0 := by simp [ψ, hx]

private theorem ψ_nonneg (x : X) : 0 ≤ ψ x := by
  unfold ψ
  split <;> simp

private theorem ψ_convex : Convex ℝ {p : X × ℝ | ψ p.1 ≤ (p.2 : EReal)} := by
  have h : {p : X × ℝ | ψ p.1 ≤ (p.2 : EReal)} = (D : Set X) ×ˢ Set.Ici (0 : ℝ) := by
    ext p
    by_cases hp : p.1 ∈ D <;> simp [ψ, hp, ← EReal.coe_zero]
  rw [h]
  exact D.convex.prod (convex_Ici _)

private theorem only_subgradient (v : D) (a : StrongDual ℝ X) :
    IsSubgradient ψ (D.subtype v) a ↔ a = 0 := by
  constructor
  · rintro ⟨r, hr, h⟩
    change ψ v.val = _ at hr
    rw [ψ_mem v.property, ← EReal.coe_zero] at hr
    have hr0 : r = 0 := EReal.coe_injective hr.symm
    subst r
    have hz : ∀ z : D, a z.val = 0 := by
      intro z
      have h₁ := h (v.val + z.val)
      have h₂ := h (v.val - z.val)
      change ((0 + a (v.val + z.val - v.val) : ℝ) : EReal) ≤ _ at h₁
      change ((0 + a (v.val - z.val - v.val) : ℝ) : EReal) ≤ _ at h₂
      simp only [add_sub_cancel_left, zero_add, ψ_mem (D.add_mem v.property z.property),
        ← EReal.coe_zero, EReal.coe_le_coe_iff] at h₁
      rw [show v.val - z.val - v.val = -z.val by abel] at h₂
      simp only [map_neg, zero_add, ψ_mem (D.sub_mem v.property z.property),
        ← EReal.coe_zero, EReal.coe_le_coe_iff] at h₂
      linarith
    have hEq : Set.EqOn a (fun _ => (0 : ℝ)) (D : Set X) := fun x hx => hz ⟨x, hx⟩
    ext x
    exact hEq.closure a.continuous continuous_const (denseD x)
  · rintro rfl
    exact ⟨0, ψ_mem v.property, fun y => by simpa using ψ_nonneg y⟩

end OMA.S_mo_257995

open OMA.S_mo_257995

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257995.main) := by
  intro h
  have hD : DenseRange D.subtype := by
    simpa [DenseRange, D.range_subtype] using denseD
  have hCont : Continuous (ψ ∘ D.subtype) := by
    have he : ψ ∘ D.subtype = fun _ : D => (0 : EReal) :=
      funext fun v => ψ_mem v.property
    rw [he]
    exact continuous_const
  have hInf : (⨅ v : D, ψ (D.subtype v)) = ⨅ x, ψ x := by
    have hf : (⨅ x, ψ x) = 0 :=
      le_antisymm ((iInf_le ψ 0).trans_eq (ψ_mem D.zero_mem)) (le_iInf ψ_nonneg)
    simp [hf, fun v : D => ψ_mem v.property]
  have hh := h X D D.subtype ψ (fun _ => 0) testPoint reflexive
    Subtype.val_injective hD (fun x => ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (ψ_nonneg x)))
    ψ_convex hCont continuous_const only_subgradient hInf (by simp) 0
  have hu : ψ testPoint = ⊤ := by simp [ψ, testPoint_not_mem]
  simp [hu, ψ_mem D.zero_mem] at hh
