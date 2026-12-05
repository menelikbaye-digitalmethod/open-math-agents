import OMAStatements.S_mo_374339
import Mathlib

open MeasureTheory OMA.S_mo_374339

private theorem strict_map {Ω E F : Type} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace F] {μ : Measure Ω}
    {X : ℤ → Ω → E} (hX : ∀ t, Measurable (X t)) (hs : Strict μ X)
    {f : E → F} (hf : Measurable f) : Strict μ (fun t ω => f (X t ω)) := by
  intro m t h
  let g : (Fin m → E) → (Fin m → F) := fun x i => f (x i)
  have hg : Measurable g := measurable_pi_lambda _ fun i => hf.comp (measurable_pi_apply i)
  have h₁ : Measurable (fun ω i => X (t i + h) ω) := measurable_pi_lambda _ fun i => hX _
  have h₂ : Measurable (fun ω i => X (t i) ω) := measurable_pi_lambda _ fun i => hX _
  change μ.map (g ∘ (fun ω i => X (t i + h) ω)) = μ.map (g ∘ (fun ω i => X (t i) ω))
  rw [← Measure.map_map hg h₁, ← Measure.map_map hg h₂, hs m t h]

private theorem strict_scale {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℤ → Ω → ℝ} (hX : ∀ t, Measurable (X t)) (hs : Strict μ X) (c : ℝ) :
    Strict μ (fun t ω => c * X t ω) :=
  strict_map hX hs (measurable_const.mul measurable_id)

private theorem pair_nonzero {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℤ → Ω → ℝ} (hX : IOne μ X) (hY : IOne μ Y) (a b : ℝ)
    (hn : a ≠ 0 ∨ b ≠ 0) (hs : Cointegrates μ X Y a b) :
    a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · intro ha
    subst a
    have hb : b ≠ 0 := hn.resolve_left (by simp)
    have hy : Strict μ (fun t ω => b * Y t ω) := by simpa [Cointegrates] using hs
    have eq : (fun t ω => b⁻¹ * (b * Y t ω)) = Y := by
      funext t ω
      rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
    exact hY.2.1 (eq ▸ strict_scale (fun t => measurable_const.mul (hY.1 t)) hy b⁻¹)
  · intro hb
    subst b
    have ha : a ≠ 0 := hn.resolve_right (by simp)
    have hx : Strict μ (fun t ω => a * X t ω) := by simpa [Cointegrates] using hs
    have eq : (fun t ω => a⁻¹ * (a * X t ω)) = X := by
      funext t ω
      rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    exact hX.2.1 (eq ▸ strict_scale (fun t => measurable_const.mul (hX.1 t)) hx a⁻¹)

private theorem normalized {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℤ → Ω → ℝ} (hX : IOne μ X) (hY : IOne μ Y) {a b : ℝ}
    (hn : a ≠ 0 ∨ b ≠ 0) (hs : Cointegrates μ X Y a b) :
    ∃ q : ℝ, q ≠ 0 ∧ Cointegrates μ X Y q 1 := by
  have ⟨ha, hb⟩ := pair_nonzero hX hY a b hn hs
  refine ⟨a / b, div_ne_zero ha hb, ?_⟩
  have hm : ∀ t, Measurable (fun ω => a * X t ω + b * Y t ω) :=
    fun t => (measurable_const.mul (hX.1 t)).add (measurable_const.mul (hY.1 t))
  have hh := strict_scale hm hs b⁻¹
  unfold Cointegrates
  convert hh using 1
  funext t ω
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_374339.main := by
  intro Ω _ μ _
  refine ⟨?_, ?_, ?_⟩
  · intro X Y hX hY a b hn hs
    have ⟨ha, hb⟩ := pair_nonzero hX hY a b hn hs
    have hm : ∀ t, Measurable (fun ω => a * X t ω + b * Y t ω) :=
      fun t => (measurable_const.mul (hX.1 t)).add (measurable_const.mul (hY.1 t))
    refine ⟨?_, normalized hX hY hn hs⟩
    refine ⟨2*a, 2*b, Or.inl (mul_ne_zero (by norm_num) ha), ?_, ?_⟩
    · intro he
      have he' : 2*a = a := congrArg Prod.fst he
      exact ha (by linarith)
    · have hh := strict_scale hm hs 2
      unfold Cointegrates
      convert hh using 1
      funext t ω
      ring
  · intro X Y hX hY a a' hs
    by_contra hn
    have hd : a - a' ≠ 0 := sub_ne_zero.mpr hn
    have hm : ∀ t, Measurable (fun ω => (a * X t ω + Y t ω, a' * X t ω + Y t ω)) :=
      fun t => ((measurable_const.mul (hX.1 t)).add (hY.1 t)).prodMk
        ((measurable_const.mul (hX.1 t)).add (hY.1 t))
    have hh := strict_map hm hs (f := fun p : ℝ × ℝ => (a - a')⁻¹ * (p.1 - p.2))
      (measurable_const.mul (measurable_fst.sub measurable_snd))
    apply hX.2.1
    convert hh using 1
    funext t ω
    field_simp
    <;> nlinarith
  · intro n T hT hp hj
    have hx (i : Fin (n + 1)) : ∃ r : ℝ, r ≠ 0 ∧ Strict μ (fun t ω => T i.succ t ω - r * T 0 t ω) := by
      obtain ⟨a,b,hn,hs⟩ := hp 0 i.succ (Fin.succ_ne_zero i).symm
      obtain ⟨q,hq,hqs⟩ := normalized (hT 0) (hT i.succ) hn hs
      refine ⟨-q, neg_ne_zero.mpr hq, ?_⟩
      simpa [Cointegrates, neg_mul, add_comm] using hqs
    choose r hr hstat using hx
    have hrs := hj r hstat
    let c : Fin (n + 2) → ℝ := Fin.cases (-(n + 1 : ℕ) : ℝ) (fun i => (r i)⁻¹)
    refine ⟨c, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      · exact inv_ne_zero (hr j)
    let f : (Fin (n + 1) → ℝ) → ℝ := fun x => ∑ i, (r i)⁻¹ * x i
    have hf : Measurable f := Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
    have hh := strict_map (fun t => measurable_pi_lambda _ fun i =>
      ((hT i.succ).1 t).sub (measurable_const.mul ((hT 0).1 t))) hrs hf
    convert hh using 1
    funext t ω
    rw [Fin.sum_univ_succ]
    change -(↑(n + 1) : ℝ) * T 0 t ω + (∑ i, (r i)⁻¹ * T i.succ t ω) =
      ∑ i, (r i)⁻¹ * (T i.succ t ω - r i * T 0 t ω)
    simp_rw [mul_sub, ← mul_assoc _ (r _), inv_mul_cancel₀ (hr _), one_mul]
    rw [Finset.sum_sub_distrib]
    simp
    ring
