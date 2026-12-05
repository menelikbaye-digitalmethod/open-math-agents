import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R3

-- The stronger popular-graph estimate is from the accepted step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H1.R1.H2.R1.H2.

namespace E142P52189H2
open Finset

variable {p : ℕ} [NeZero p]

lemma e_eq (a : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) =
      (ZMod.stdAddChar a : ℂ) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

lemma sq_norm_eq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma norm_stdAddChar (a : ZMod p) : ‖(ZMod.stdAddChar a : ℂ)‖ = 1 := by
  have h1 : ((‖(ZMod.stdAddChar a : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [sq_norm_eq, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one]
  have h2 : ‖(ZMod.stdAddChar a : ℂ)‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using h1)
  nlinarith [norm_nonneg (ZMod.stdAddChar a : ℂ)]

lemma parseval (u : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ t : ZMod p, (u t : ℂ) * ZMod.stdAddChar (t * ξ)‖ ^ 2 =
      (p : ℝ) * ∑ t : ZMod p, (u t) ^ 2 := by
  classical
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [sq_norm_eq]
  push_cast
  simp_rw [map_sum, map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj,
    Finset.sum_mul_sum]
  have key : ∀ x i j : ZMod p, (u i : ℂ) * ZMod.stdAddChar (i * x) *
      ((u j : ℂ) * ZMod.stdAddChar (-(j * x))) =
      (u i : ℂ) * (u j : ℂ) * ZMod.stdAddChar (x * (i - j)) := by
    intro x i j
    rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [key]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun i _ => (Finset.sum_comm)).trans ?_
  have h2 : ∀ i y : ZMod p, ∑ x : ZMod p, (u i : ℂ) * (u y : ℂ) * ZMod.stdAddChar (x * (i - y))
      = if i = y then (u i : ℂ) * (u y : ℂ) * p else 0 := by
    intro i y
    rw [← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
    by_cases h : i = y
    · simp [h]
    · simp [h, sub_eq_zero]
  simp_rw [h2, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

noncomputable def G (g : ZMod p → ℝ) (ξ : ZMod p) : ℂ :=
  ∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * ξ)

lemma norm_G_le (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) (ξ : ZMod p) : ‖G g ξ‖ ≤ (p : ℝ) := by
  calc ‖G g ξ‖
      ≤ ∑ x : ZMod p, ‖(g x : ℂ) * ZMod.stdAddChar (x * ξ)‖ := norm_sum_le _ _
    _ ≤ ∑ _x : ZMod p, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_stdAddChar, mul_one]
        exact hg x
    _ = (p : ℝ) := by simp [ZMod.card]

lemma sum_sq_G_le (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∑ ξ : ZMod p, ‖G g ξ‖ ^ 2 ≤ (p : ℝ) ^ 2 := by
  unfold G
  rw [parseval]
  have hsq : ∑ x : ZMod p, g x ^ 2 ≤ (p : ℝ) := by
    calc ∑ x : ZMod p, g x ^ 2
        ≤ ∑ _x : ZMod p, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (hg x)
      _ = (p : ℝ) := by simp [ZMod.card]
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  nlinarith

noncomputable def Fhat (f : ZMod p → ℝ) (u : ZMod p × ZMod p) : ℂ :=
  G (fun x => f x * f (x + u.1)) u.2

noncomputable def unitPhase (z : ℂ) : ℂ :=
  if z = 0 then 0 else (starRingEnd ℂ z) / (‖z‖ : ℂ)

lemma unitPhase_mul (z : ℂ) : unitPhase z * z = (‖z‖ : ℂ) := by
  unfold unitPhase
  by_cases hz : z = 0
  · simp [hz]
  · rw [if_neg hz]
    have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    rw [div_mul_eq_mul_div, mul_comm, ← sq_norm_eq]
    push_cast
    rw [sq, mul_div_cancel_right₀ _ hn]

lemma norm_unitPhase_le (z : ℂ) : ‖unitPhase z‖ ≤ 1 := by
  unfold unitPhase
  by_cases hz : z = 0
  · simp [hz]
  · rw [if_neg hz, norm_div, RingHomIsometric.norm_map, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz)]

lemma cross_sum_eq (f : ZMod p → ℝ) (u v : ZMod p × ZMod p) :
    ∑ x : ZMod p, (f (x + u.1) : ℂ) * ZMod.stdAddChar (x * u.2) *
        ((f (x + v.1) : ℂ) * (starRingEnd ℂ) (ZMod.stdAddChar (x * v.2))) =
      ZMod.stdAddChar (-(u.1 * (u.2 - v.2))) * (starRingEnd ℂ) (Fhat f (v - u)) := by
  rw [Fhat, G, map_sum, Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.addLeft (-u.1))]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Equiv.coe_addLeft, Prod.fst_sub, Prod.snd_sub, Complex.ofReal_mul, map_mul,
    Complex.conj_ofReal, ← AddChar.map_neg_eq_conj]
  have h1 : -u.1 + z + u.1 = z := by abel
  have h2 : -u.1 + z + v.1 = z + (v.1 - u.1) := by abel
  rw [h1, h2]
  have hchar : ZMod.stdAddChar ((-u.1 + z) * u.2) * ZMod.stdAddChar (-((-u.1 + z) * v.2)) =
      ZMod.stdAddChar (-(u.1 * (u.2 - v.2))) * ZMod.stdAddChar (-(z * (v.2 - u.2))) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  calc (f z : ℂ) * ZMod.stdAddChar ((-u.1 + z) * u.2) *
        ((f (z + (v.1 - u.1)) : ℂ) * ZMod.stdAddChar (-((-u.1 + z) * v.2)))
      = (f z : ℂ) * (f (z + (v.1 - u.1)) : ℂ) *
          (ZMod.stdAddChar ((-u.1 + z) * u.2) * ZMod.stdAddChar (-((-u.1 + z) * v.2))) := by ring
    _ = (f z : ℂ) * (f (z + (v.1 - u.1)) : ℂ) *
          (ZMod.stdAddChar (-(u.1 * (u.2 - v.2))) * ZMod.stdAddChar (-(z * (v.2 - u.2)))) := by
        rw [hchar]
    _ = ZMod.stdAddChar (-(u.1 * (u.2 - v.2))) *
          ((f z : ℂ) * (f (z + (v.1 - u.1)) : ℂ) * ZMod.stdAddChar (-(z * (v.2 - u.2)))) := by
        ring

lemma energy_eq_sum_r_sq {G₀ : Type*} [AddCommGroup G₀] [Fintype G₀] [DecidableEq G₀]
    (Γ : Finset G₀) :
    ∑ d : G₀, (((Γ ×ˢ Γ).filter (fun uv => uv.2 - uv.1 = d)).card : ℝ) ^ 2 =
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
  let D_diff := ((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.2 - q.1.1 = q.2.2 - q.2.1)
  have hbij : D_diff.card =
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2))).card := by
    refine Finset.card_bij (fun q _ => ((q.1.1, q.2.2), (q.2.1, q.1.2))) ?_ ?_ ?_
    · intro q hq
      simp only [D_diff, Finset.mem_filter, Finset.mem_product] at hq ⊢
      refine ⟨⟨⟨hq.1.1.1, hq.1.2.2⟩, ⟨hq.1.2.1, hq.1.1.2⟩⟩, ?_⟩
      have heq := sub_eq_sub_iff_add_eq_add.mp hq.2
      calc q.1.1 + q.2.2 = q.2.2 + q.1.1 := add_comm _ _
        _ = q.1.2 + q.2.1 := heq.symm
        _ = q.2.1 + q.1.2 := add_comm _ _
    · intro q₁ _ q₂ _ heq
      rcases q₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩
      rcases q₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      rfl
    · intro q hq
      refine ⟨((q.1.1, q.2.2), (q.2.1, q.1.2)), ?_, ?_⟩
      · simp only [D_diff, Finset.mem_filter, Finset.mem_product] at hq ⊢
        refine ⟨⟨⟨hq.1.1.1, hq.1.2.2⟩, ⟨hq.1.2.1, hq.1.1.2⟩⟩, ?_⟩
        have heq := hq.2
        exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm, add_left_comm, add_assoc] using heq.symm)
      · rcases q with ⟨⟨a, b⟩, ⟨c, d⟩⟩
        rfl
  norm_cast
  rw [← hbij]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun q => q.1.2 - q.1.1) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hfib : D_diff.filter (fun q => q.1.2 - q.1.1 = d) =
      ((Γ ×ˢ Γ).filter (fun uv => uv.2 - uv.1 = d)) ×ˢ
        ((Γ ×ˢ Γ).filter (fun uv => uv.2 - uv.1 = d)) := by
    ext ⟨uv₁, uv₂⟩
    simp only [D_diff, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, heq⟩, hd⟩
      exact ⟨⟨h1, hd⟩, ⟨h2, heq.symm.trans hd⟩⟩
    · rintro ⟨⟨h1, hd1⟩, ⟨h2, hd2⟩⟩
      exact ⟨⟨⟨h1, h2⟩, hd1.trans hd2.symm⟩, hd1⟩
  rw [hfib, Finset.card_product, sq]

lemma graph_energy_eq (H₀ : Finset (ZMod p)) (ξ : ZMod p → ZMod p) :
    (((H₀ ×ˢ H₀) ×ˢ (H₀ ×ˢ H₀)).filter
      (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧
        ξ q.1.1 + ξ q.1.2 = ξ q.2.1 + ξ q.2.2)).card =
    ((((H₀.image (fun h => (h, ξ h))) ×ˢ (H₀.image (fun h => (h, ξ h)))) ×ˢ
      ((H₀.image (fun h => (h, ξ h))) ×ˢ (H₀.image (fun h => (h, ξ h))))).filter
      (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
  classical
  refine Finset.card_bij
    (fun q _ => (((q.1.1, ξ q.1.1), (q.1.2, ξ q.1.2)), ((q.2.1, ξ q.2.1), (q.2.2, ξ q.2.2))))
    ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
    rcases hq with ⟨⟨⟨h11, h12⟩, ⟨h21, h22⟩⟩, hadd, hξadd⟩
    refine ⟨⟨⟨Finset.mem_image_of_mem _ h11, Finset.mem_image_of_mem _ h12⟩,
      ⟨Finset.mem_image_of_mem _ h21, Finset.mem_image_of_mem _ h22⟩⟩, ?_⟩
    exact Prod.ext hadd hξadd
  · intro q₁ _ q₂ _ heq
    rcases q₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩
    rcases q₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩, ⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩⟩
    rfl
  · intro ⟨⟨u1, u2⟩, ⟨v1, v2⟩⟩ hr
    simp only [Finset.mem_filter, Finset.mem_product] at hr
    rcases hr with ⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, hadd⟩
    rcases Finset.mem_image.mp hu1 with ⟨h1, hh1, rfl⟩
    rcases Finset.mem_image.mp hu2 with ⟨h2, hh2, rfl⟩
    rcases Finset.mem_image.mp hv1 with ⟨h3, hh3, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨h4, hh4, rfl⟩
    refine ⟨((h1, h2), (h3, h4)), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨⟨hh1, hh2⟩, ⟨hh3, hh4⟩⟩, congrArg Prod.fst hadd, congrArg Prod.snd hadd⟩

end E142P52189H2

private theorem popularGraph :
  ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) (η : ℝ),
    (∀ x, |f x| ≤ 1) → 0 < η →
    η * (p : ℝ) ^ 3 ≤
      ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 →
    ∃ H₀ : Finset (ZMod p),
      (∀ h ∈ H₀, (η / 2) * (p : ℝ) ^ 2 ≤
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ∧
      (η / 2) * (p : ℝ) ≤ (H₀.card : ℝ) ∧
      (η ^ 4 / 16) * (p : ℝ) ^ 3 ≤
        ((((H₀ ×ˢ H₀) ×ˢ (H₀ ×ˢ H₀)).filter
          (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧
            ξ q.1.1 + ξ q.1.2 = ξ q.2.1 + ξ q.2.2)).card : ℝ) := by
  classical
  intro p _ f ξ η hf hη hsum
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hb : ∀ h x : ZMod p, |f x * f (x + h)| ≤ 1 := fun h x => by
    rw [abs_mul]
    exact mul_le_one₀ (hf x) (abs_nonneg _) (hf _)
  have hF_le : ∀ u : ZMod p × ZMod p, ‖E142P52189H2.Fhat f u‖ ≤ (p : ℝ) :=
    fun u => E142P52189H2.norm_G_le _ (hb u.1) u.2
  have hsum' : η * (p : ℝ) ^ 3 ≤ ∑ h : ZMod p, ‖E142P52189H2.Fhat f (h, ξ h)‖ ^ 2 := by
    simpa only [E142P52189H2.e_eq, E142P52189H2.Fhat, E142P52189H2.G, Complex.ofReal_mul] using hsum
  let H₀ : Finset (ZMod p) :=
    Finset.univ.filter (fun h => (η / 2) * (p : ℝ) ^ 2 ≤ ‖E142P52189H2.Fhat f (h, ξ h)‖ ^ 2)
  have hL2_comp : ∑ h ∈ Finset.univ.filter
      (fun h => ¬ (η / 2) * (p : ℝ) ^ 2 ≤ ‖E142P52189H2.Fhat f (h, ξ h)‖ ^ 2),
      ‖E142P52189H2.Fhat f (h, ξ h)‖ ^ 2 ≤ (η / 2) * (p : ℝ) ^ 3 := by
    calc _ ≤ ∑ h ∈ Finset.univ.filter
              (fun h => ¬ (η / 2) * (p : ℝ) ^ 2 ≤ ‖E142P52189H2.Fhat f (h, ξ h)‖ ^ 2),
              (η / 2) * (p : ℝ) ^ 2 :=
            Finset.sum_le_sum fun h hh => (not_le.mp (Finset.mem_filter.mp hh).2).le
      _ ≤ ∑ _h : ZMod p, (η / 2) * (p : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = (η / 2) * (p : ℝ) ^ 3 := by
          simp [ZMod.card]
          ring
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod p))
    (fun h => (η / 2) * (p : ℝ) ^ 2 ≤ ‖E142P52189H2.Fhat f (h, ξ h)‖ ^ 2)
    (fun h => ‖E142P52189H2.Fhat f (h, ξ h)‖ ^ 2)
  have hL2_H₀ : (η / 2) * (p : ℝ) ^ 3 ≤ ∑ h ∈ H₀, ‖E142P52189H2.Fhat f (h, ξ h)‖ ^ 2 := by
    dsimp only [H₀]
    linarith
  refine ⟨H₀, ?_, ?_, ?_⟩
  · intro h hh
    simp_rw [E142P52189H2.e_eq]
    exact (Finset.mem_filter.mp hh).2
  · have hup : ∑ h ∈ H₀, ‖E142P52189H2.Fhat f (h, ξ h)‖ ^ 2 ≤ (H₀.card : ℝ) * (p : ℝ) ^ 2 := by
      calc ∑ h ∈ H₀, ‖E142P52189H2.Fhat f (h, ξ h)‖ ^ 2
          ≤ ∑ _h ∈ H₀, (p : ℝ) ^ 2 := Finset.sum_le_sum fun h _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hF_le (h, ξ h)) 2
        _ = (H₀.card : ℝ) * (p : ℝ) ^ 2 := by simp
    have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
    have hmul : ((η / 2) * (p : ℝ)) * (p : ℝ) ^ 2 ≤ (H₀.card : ℝ) * (p : ℝ) ^ 2 := by
      calc ((η / 2) * (p : ℝ)) * (p : ℝ) ^ 2 = (η / 2) * (p : ℝ) ^ 3 := by ring
        _ ≤ _ := hL2_H₀.trans hup
    exact le_of_mul_le_mul_right hmul hp2
  · let Γ : Finset (ZMod p × ZMod p) := H₀.image (fun h => (h, ξ h))
    have hφ_inj : Function.Injective (fun h : ZMod p => (h, ξ h)) := fun _ _ h => (Prod.mk.inj h).1
    have hL2_univ : ∑ u : ZMod p × ZMod p, ‖E142P52189H2.Fhat f u‖ ^ 2 ≤ (p : ℝ) ^ 3 := by
      rw [Fintype.sum_prod_type]
      calc ∑ h : ZMod p, ∑ ζ : ZMod p, ‖E142P52189H2.G (fun x => f x * f (x + h)) ζ‖ ^ 2
          ≤ ∑ _h : ZMod p, (p : ℝ) ^ 2 :=
            Finset.sum_le_sum fun h _ => E142P52189H2.sum_sq_G_le _ (hb h)
        _ = (p : ℝ) ^ 3 := by
            simp [ZMod.card]
            ring
    have hL1_Γ : (η / 2) * (p : ℝ) ^ 2 ≤ ∑ u ∈ Γ, ‖E142P52189H2.Fhat f u‖ := by
      have himg : ∑ u ∈ Γ, ‖E142P52189H2.Fhat f u‖ = ∑ h ∈ H₀, ‖E142P52189H2.Fhat f (h, ξ h)‖ :=
        Finset.sum_image (fun _ _ _ _ h => hφ_inj h)
      rw [himg]
      have hle : ∑ h ∈ H₀, ‖E142P52189H2.Fhat f (h, ξ h)‖ ^ 2 ≤
          (p : ℝ) * ∑ h ∈ H₀, ‖E142P52189H2.Fhat f (h, ξ h)‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun h _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hF_le (h, ξ h)) (norm_nonneg _)
      have hmul : (p : ℝ) * ((η / 2) * (p : ℝ) ^ 2) ≤
          (p : ℝ) * ∑ h ∈ H₀, ‖E142P52189H2.Fhat f (h, ξ h)‖ := by
        calc (p : ℝ) * ((η / 2) * (p : ℝ) ^ 2) = (η / 2) * (p : ℝ) ^ 3 := by ring
          _ ≤ _ := hL2_H₀.trans hle
      exact le_of_mul_le_mul_left hmul hp
    let w : ZMod p × ZMod p → ℂ := fun u => E142P52189H2.unitPhase (E142P52189H2.Fhat f u)
    let Sx : ZMod p → ℂ := fun x =>
      ∑ u ∈ Γ, w u * ((f (x + u.1) : ℂ) * ZMod.stdAddChar (x * u.2))
    have hL1_le_Sx : ∑ u ∈ Γ, ‖E142P52189H2.Fhat f u‖ ≤ ∑ x : ZMod p, ‖Sx x‖ := by
      have hid : ((∑ u ∈ Γ, ‖E142P52189H2.Fhat f u‖ : ℝ) : ℂ) = ∑ x : ZMod p, (f x : ℂ) * Sx x := by
        rw [Complex.ofReal_sum]
        simp_rw [← E142P52189H2.unitPhase_mul, E142P52189H2.Fhat, E142P52189H2.G,
          Complex.ofReal_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [Sx, w, E142P52189H2.Fhat, E142P52189H2.G]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [Complex.ofReal_mul]
        ring
      have hnorm : ∑ u ∈ Γ, ‖E142P52189H2.Fhat f u‖ = ‖∑ x : ZMod p, (f x : ℂ) * Sx x‖ := by
        have hnn : 0 ≤ ∑ u ∈ Γ, ‖E142P52189H2.Fhat f u‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        calc ∑ u ∈ Γ, ‖E142P52189H2.Fhat f u‖
            = ‖((∑ u ∈ Γ, ‖E142P52189H2.Fhat f u‖ : ℝ) : ℂ)‖ :=
              (Complex.norm_of_nonneg hnn).symm
          _ = ‖∑ x : ZMod p, (f x : ℂ) * Sx x‖ := by rw [hid]
      rw [hnorm]
      calc ‖∑ x : ZMod p, (f x : ℂ) * Sx x‖
          ≤ ∑ x : ZMod p, ‖(f x : ℂ) * Sx x‖ := norm_sum_le _ _
        _ ≤ ∑ x : ZMod p, ‖Sx x‖ := Finset.sum_le_sum fun x _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_of_le_one_left (norm_nonneg _) (hf x)
    have hcs1 : (∑ x : ZMod p, ‖Sx x‖) ^ 2 ≤ (p : ℝ) * ∑ x : ZMod p, ‖Sx x‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p))
        (fun _ => (1 : ℝ)) (fun x => ‖Sx x‖)
      simpa [ZMod.card] using h
    have hSx_sq_le : ∑ x : ZMod p, ‖Sx x‖ ^ 2 ≤ ∑ u ∈ Γ, ∑ v ∈ Γ, ‖E142P52189H2.Fhat f (v - u)‖ := by
      have hid2 : ((∑ x : ZMod p, ‖Sx x‖ ^ 2 : ℝ) : ℂ) =
          ∑ u ∈ Γ, ∑ v ∈ Γ, w u * (starRingEnd ℂ (w v)) *
            (ZMod.stdAddChar (-(u.1 * (u.2 - v.2))) *
              (starRingEnd ℂ) (E142P52189H2.Fhat f (v - u))) := by
        rw [Complex.ofReal_sum]
        simp_rw [E142P52189H2.sq_norm_eq, Sx, map_sum, Finset.sum_mul_sum, map_mul,
          Complex.conj_ofReal]
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun u _ => Finset.sum_comm).trans ?_
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        have hpull : ∑ x : ZMod p, w u * ((f (x + u.1) : ℂ) * ZMod.stdAddChar (x * u.2)) *
            ((starRingEnd ℂ) (w v) * ((f (x + v.1) : ℂ) * (starRingEnd ℂ) (ZMod.stdAddChar (x * v.2)))) =
            w u * (starRingEnd ℂ (w v)) * ∑ x : ZMod p,
              (f (x + u.1) : ℂ) * ZMod.stdAddChar (x * u.2) *
                ((f (x + v.1) : ℂ) * (starRingEnd ℂ) (ZMod.stdAddChar (x * v.2))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [hpull, E142P52189H2.cross_sum_eq]
      have hnn2 : 0 ≤ ∑ x : ZMod p, ‖Sx x‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
      calc ∑ x : ZMod p, ‖Sx x‖ ^ 2
          = ‖((∑ x : ZMod p, ‖Sx x‖ ^ 2 : ℝ) : ℂ)‖ := (Complex.norm_of_nonneg hnn2).symm
        _ = ‖∑ u ∈ Γ, ∑ v ∈ Γ, w u * (starRingEnd ℂ (w v)) *
              (ZMod.stdAddChar (-(u.1 * (u.2 - v.2))) *
                (starRingEnd ℂ) (E142P52189H2.Fhat f (v - u)))‖ := by rw [hid2]
        _ ≤ ∑ u ∈ Γ, ‖∑ v ∈ Γ, w u * (starRingEnd ℂ (w v)) *
              (ZMod.stdAddChar (-(u.1 * (u.2 - v.2))) *
                (starRingEnd ℂ) (E142P52189H2.Fhat f (v - u)))‖ := norm_sum_le _ _
        _ ≤ ∑ u ∈ Γ, ∑ v ∈ Γ, ‖w u * (starRingEnd ℂ (w v)) *
              (ZMod.stdAddChar (-(u.1 * (u.2 - v.2))) *
                (starRingEnd ℂ) (E142P52189H2.Fhat f (v - u)))‖ :=
            Finset.sum_le_sum fun u _ => norm_sum_le _ _
        _ ≤ ∑ u ∈ Γ, ∑ v ∈ Γ, ‖E142P52189H2.Fhat f (v - u)‖ := by
            refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
            rw [norm_mul, norm_mul, norm_mul, RingHomIsometric.norm_map,
              E142P52189H2.norm_stdAddChar, one_mul, RingHomIsometric.norm_map]
            have hw1 : ‖w u‖ * ‖w v‖ ≤ 1 :=
              mul_le_one₀ (E142P52189H2.norm_unitPhase_le _) (norm_nonneg _)
                (E142P52189H2.norm_unitPhase_le _)
            exact mul_le_of_le_one_left (norm_nonneg _) hw1
    let rΓ : ZMod p × ZMod p → ℝ := fun d =>
      (((Γ ×ˢ Γ).filter (fun uv => uv.2 - uv.1 = d)).card : ℝ)
    have hfib_sum : ∑ u ∈ Γ, ∑ v ∈ Γ, ‖E142P52189H2.Fhat f (v - u)‖ =
        ∑ d : ZMod p × ZMod p, rΓ d * ‖E142P52189H2.Fhat f d‖ := by
      rw [← Finset.sum_product']
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun uv : (ZMod p × ZMod p) × (ZMod p × ZMod p) => uv.2 - uv.1)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hcongr : ∑ uv ∈ (Γ ×ˢ Γ).filter (fun uv => uv.2 - uv.1 = d),
          ‖E142P52189H2.Fhat f (uv.2 - uv.1)‖ =
          ∑ _uv ∈ (Γ ×ˢ Γ).filter (fun uv => uv.2 - uv.1 = d), ‖E142P52189H2.Fhat f d‖ :=
        Finset.sum_congr rfl fun uv huv => by rw [(Finset.mem_filter.mp huv).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hstep1 : (η ^ 2 / 4) * (p : ℝ) ^ 3 ≤ ∑ d : ZMod p × ZMod p, rΓ d * ‖E142P52189H2.Fhat f d‖ := by
      have hsq1 : ((η / 2) * (p : ℝ) ^ 2) ^ 2 ≤
          (p : ℝ) * ∑ d : ZMod p × ZMod p, rΓ d * ‖E142P52189H2.Fhat f d‖ := by
        have h0 : 0 ≤ (η / 2) * (p : ℝ) ^ 2 := by positivity
        calc ((η / 2) * (p : ℝ) ^ 2) ^ 2
            ≤ (∑ x : ZMod p, ‖Sx x‖) ^ 2 :=
              pow_le_pow_left₀ h0 (hL1_Γ.trans hL1_le_Sx) 2
          _ ≤ (p : ℝ) * ∑ x : ZMod p, ‖Sx x‖ ^ 2 := hcs1
          _ ≤ (p : ℝ) * ∑ u ∈ Γ, ∑ v ∈ Γ, ‖E142P52189H2.Fhat f (v - u)‖ :=
              mul_le_mul_of_nonneg_left hSx_sq_le hp.le
          _ = (p : ℝ) * ∑ d : ZMod p × ZMod p, rΓ d * ‖E142P52189H2.Fhat f d‖ := by rw [hfib_sum]
      have hmul : (p : ℝ) * ((η ^ 2 / 4) * (p : ℝ) ^ 3) ≤
          (p : ℝ) * ∑ d : ZMod p × ZMod p, rΓ d * ‖E142P52189H2.Fhat f d‖ := by
        calc (p : ℝ) * ((η ^ 2 / 4) * (p : ℝ) ^ 3) = ((η / 2) * (p : ℝ) ^ 2) ^ 2 := by ring
          _ ≤ _ := hsq1
      exact le_of_mul_le_mul_left hmul hp
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p × ZMod p))
      rΓ (fun d => ‖E142P52189H2.Fhat f d‖)
    have hE_eq : ∑ d : ZMod p × ZMod p, rΓ d ^ 2 =
        ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) :=
      E142P52189H2.energy_eq_sum_r_sq Γ
    have hstep2 : ((η ^ 2 / 4) * (p : ℝ) ^ 3) ^ 2 ≤
        ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) *
          (p : ℝ) ^ 3 := by
      have h0 : 0 ≤ (η ^ 2 / 4) * (p : ℝ) ^ 3 := by positivity
      have hE_nn : 0 ≤ ∑ d : ZMod p × ZMod p, rΓ d ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
      calc ((η ^ 2 / 4) * (p : ℝ) ^ 3) ^ 2
          ≤ (∑ d : ZMod p × ZMod p, rΓ d * ‖E142P52189H2.Fhat f d‖) ^ 2 :=
            pow_le_pow_left₀ h0 hstep1 2
        _ ≤ (∑ d : ZMod p × ZMod p, rΓ d ^ 2) *
              (∑ d : ZMod p × ZMod p, ‖E142P52189H2.Fhat f d‖ ^ 2) := hcs2
        _ ≤ (∑ d : ZMod p × ZMod p, rΓ d ^ 2) * (p : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left hL2_univ hE_nn
        _ = _ := by rw [hE_eq]
    have hp3 : (0 : ℝ) < (p : ℝ) ^ 3 := by positivity
    have hfin : ((η ^ 4 / 16) * (p : ℝ) ^ 3) * (p : ℝ) ^ 3 ≤
        ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) *
          (p : ℝ) ^ 3 := by
      calc ((η ^ 4 / 16) * (p : ℝ) ^ 3) * (p : ℝ) ^ 3
          = ((η ^ 2 / 4) * (p : ℝ) ^ 3) ^ 2 := by ring
        _ ≤ _ := hstep2
    have hΓ_en := le_of_mul_le_mul_right hfin hp3
    have hcard_eq : ((((H₀ ×ˢ H₀) ×ˢ (H₀ ×ˢ H₀)).filter
        (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧
          ξ q.1.1 + ξ q.1.2 = ξ q.2.1 + ξ q.2.2)).card : ℝ) =
        ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
      exact_mod_cast E142P52189H2.graph_energy_eq H₀ ξ
    rwa [hcard_eq]

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R3.H3 := by
  intro p _ f hf g1 ξ η hη hsum
  obtain ⟨U, hU, _, henergy⟩ := popularGraph p f ξ η hf hη hsum
  exact ⟨U, hU, henergy⟩
