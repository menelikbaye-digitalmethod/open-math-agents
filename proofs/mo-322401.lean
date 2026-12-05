import OMAStatements.S_mo_322401
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Moreau's Characterization of the Image of the Proximal Operator (MO 322401)

Proves:
1. Existence and uniqueness of the proximal operator `prox_f` for every `f ∈ Γ₀(H)` (using
   Hahn–Banach separation on the closed convex epigraph for an affine minorant, plus completeness
   and the parallelogram identity on a minimizing sequence).
2. Moreau's 3-way equivalence: `∃ f ∈ Γ₀(H), IsProxOf f P` ↔ `IsFirmlyNonexpansive P ∧ IsConvexGrad P`
   ↔ `IsFirmlyNonexpansive P ∧ IsCyclicallyMonotone P` (via Rockafellar's potential and Moreau's
   Fenchel conjugate construction).
3. Strict necessity of cyclical monotonicity: `rotHalf(x₀, x₁) = ((x₀ - x₁)/2, (x₀ + x₁)/2)` is
   firmly nonexpansive yet fails 5-cyclical monotonicity, hence is not the prox of any `f ∈ Γ₀(ℝ²)`.
-/

namespace OMA.P_mo_322401

open Filter Topology OMA.S_mo_322401

section Helpers

private lemma epi_isClosed {H : Type*} [TopologicalSpace H] {f : H → EReal}
    (hlsc : LowerSemicontinuous f) :
    IsClosed {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, r⟩ hxr
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hxr
  obtain ⟨s, hrs, hsf⟩ := EReal.exists_between_coe_real hxr
  have h1 : {y : H | (s : EReal) < f y} ∈ 𝓝 x := hlsc x (s : EReal) hsf
  have h2 : Set.Iio s ∈ 𝓝 r := Iio_mem_nhds (EReal.coe_lt_coe_iff.mp hrs)
  filter_upwards [prod_mem_nhds h1 h2] with p hp
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  exact (EReal.coe_lt_coe_iff.mpr hp.2).trans hp.1

private lemma ereal_ne_top_of_le_coe {a : EReal} {r : ℝ} (h : a ≤ (r : EReal)) : a ≠ ⊤ :=
  fun htop => not_lt_of_ge (htop ▸ h) (EReal.coe_lt_top r)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma sq_norm_convex_comb (u v : H) {a b : ℝ} (hab : a + b = 1) :
    ‖a • u + b • v‖ ^ 2 + a * b * ‖u - v‖ ^ 2 = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  linear_combination (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) * hab

private lemma isNonexpansive_of_firm {P : H → H} (hF : IsFirmlyNonexpansive P) (x y : H) :
    ‖P x - P y‖ ≤ ‖x - y‖ := by
  have h1 : ‖P x - P y‖ ^ 2 ≤ ‖x - y‖ * ‖P x - P y‖ :=
    (hF x y).trans (real_inner_le_norm (x - y) (P x - P y))
  by_cases h0 : ‖P x - P y‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖P x - P y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

private lemma affine_minorant {f : H → EReal} (hf : IsProperLscConvex f) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ x : H, f x ≠ ⊤ → C₀ - C₁ * ‖x‖ ≤ (f x).toReal := by
  rcases hf with ⟨hnb, ⟨x₀, hx₀⟩, hlsc, hconv⟩
  set E : Set (H × ℝ) := {p : H × ℝ | f p.1 ≤ (p.2 : EReal)}
  have hclosed : IsClosed E := epi_isClosed hlsc
  set r₀ : ℝ := (f x₀).toReal
  have hfx₀ : f x₀ = (r₀ : EReal) := (EReal.coe_toReal hx₀ (hnb x₀)).symm
  have hnot : (x₀, r₀ - 1) ∉ E := by
    simp only [E, Set.mem_ofPred_eq, hfx₀, EReal.coe_le_coe_iff]
    linarith
  obtain ⟨L, c, hL1, hL2⟩ := geometric_hahn_banach_point_closed hconv hclosed hnot
  have hmem0 : (x₀, r₀) ∈ E := by
    show f x₀ ≤ (r₀ : EReal)
    rw [hfx₀]
  have hL0 := hL2 (x₀, r₀) hmem0
  have hdecomp : ∀ (x : H) (r : ℝ), L (x, r) = L (x, 0) + r * L (0, 1) := by
    intro x r
    have hsplit : (x, r) = (x, (0 : ℝ)) + r • ((0 : H), (1 : ℝ)) := by ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul]
  let α : ℝ := L (0, 1)
  have hα : 0 < α := by
    have hlt : L (x₀, r₀ - 1) < L (x₀, r₀) := hL1.trans hL0
    rw [hdecomp x₀ (r₀ - 1), hdecomp x₀ r₀] at hlt
    dsimp only [α]
    linarith
  let L₁ : H →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inl ℝ H ℝ)
  refine ⟨c / α, ‖L₁‖ / α, by positivity, fun x hx => ?_⟩
  have hmem : (x, (f x).toReal) ∈ E := by
    show f x ≤ ((f x).toReal : EReal)
    exact (EReal.coe_toReal hx (hnb x)).symm.le
  have hLx : c < L (x, 0) + (f x).toReal * α := by
    have h := hL2 (x, (f x).toReal) hmem
    rw [hdecomp] at h
    exact h
  have hbound : L (x, 0) ≤ ‖L₁‖ * ‖x‖ := by
    have h1 : L (x, 0) = L₁ x := rfl
    rw [h1]
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using L₁.le_opNorm x)
  have heq : c / α - ‖L₁‖ / α * ‖x‖ = (c - ‖L₁‖ * ‖x‖) / α := by ring
  rw [heq, div_le_iff₀ hα]
  linarith

end Helpers

section Part1_ExistenceUniqueness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma prox_unique {f : H → EReal} (hf : IsProperLscConvex f) {P Q : H → H}
    (hP : IsProxOf f P) (hQ : IsProxOf f Q) : P = Q := by
  rcases hf with ⟨hnb, -, -, hconv⟩
  funext x
  set u := P x
  set v := Q x
  have hu : f u ≠ ⊤ := (hP x).1
  have hv : f v ≠ ⊤ := (hQ x).1
  set a := (f u).toReal
  set b := (f v).toReal
  have hfu : f u = (a : EReal) := (EReal.coe_toReal hu (hnb u)).symm
  have hfv : f v = (b : EReal) := (EReal.coe_toReal hv (hnb v)).symm
  have hle1 : a + (1 / 2 : ℝ) * ‖x - u‖ ^ 2 ≤ b + (1 / 2 : ℝ) * ‖x - v‖ ^ 2 := by
    have h := (hP x).2 v
    rw [hfu, hfv, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    exact h
  have hle2 : b + (1 / 2 : ℝ) * ‖x - v‖ ^ 2 ≤ a + (1 / 2 : ℝ) * ‖x - u‖ ^ 2 := by
    have h := (hQ x).2 u
    rw [hfu, hfv, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    exact h
  set m : H := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
  have hmid_mem : (m, (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ∈ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    have h := hconv (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (show (u, a) ∈ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} by show f u ≤ (a : EReal); rw [hfu])
      (show (v, b) ∈ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} by show f v ≤ (b : EReal); rw [hfv])
      (by norm_num) (by norm_num) (by norm_num)
    simpa [m, smul_eq_mul] using h
  have hfm : f m ≤ (((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b : ℝ) : EReal) := hmid_mem
  have hpar : ‖x - m‖ ^ 2 + (1 / 4 : ℝ) * ‖u - v‖ ^ 2 =
      (1 / 2 : ℝ) * ‖x - u‖ ^ 2 + (1 / 2 : ℝ) * ‖x - v‖ ^ 2 := by
    have hxm : x - m = (1 / 2 : ℝ) • (x - u) + (1 / 2 : ℝ) • (x - v) := by
      simp only [m, smul_sub]
      module
    have huv : (x - u) - (x - v) = -(u - v) := by abel
    have h := sq_norm_convex_comb (x - u) (x - v) (a := 1 / 2) (b := 1 / 2) (by norm_num)
    rw [← hxm, huv, norm_neg] at h
    linarith
  have hopt := (hP x).2 m
  have hbound : f m + (((1 / 2 : ℝ) * ‖x - m‖ ^ 2 : ℝ) : EReal) ≤
      ((((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) + (1 / 2 : ℝ) * ‖x - m‖ ^ 2 : ℝ) : EReal) := by
    rw [EReal.coe_add]
    exact add_le_add hfm le_rfl
  have hcomb := hopt.trans hbound
  rw [hfu, ← EReal.coe_add, EReal.coe_le_coe_iff] at hcomb
  have hnorm0 : ‖u - v‖ ^ 2 ≤ 0 := by linarith
  have hnorm_eq : ‖u - v‖ = 0 := by nlinarith [norm_nonneg (u - v)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_eq)

private lemma prox_exists [CompleteSpace H] {f : H → EReal} (hf : IsProperLscConvex f) :
    ∃ P : H → H, IsProxOf f P := by
  obtain ⟨C₀, C₁, hC₁, hmin⟩ := affine_minorant hf
  rcases hf with ⟨hnb, ⟨x₀, hx₀⟩, hlsc, hconv⟩
  have hclosed : IsClosed {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} := epi_isClosed hlsc
  have hex : ∀ x : H, ∃ p : H, f p ≠ ⊤ ∧
      ∀ h : H, f p + (((1 / 2 : ℝ) * ‖x - p‖ ^ 2 : ℝ) : EReal) ≤
        f h + (((1 / 2 : ℝ) * ‖x - h‖ ^ 2 : ℝ) : EReal) := by
    intro x
    set S : Set ℝ := {v : ℝ | ∃ h : H, f h ≠ ⊤ ∧ v = (f h).toReal + (1 / 2 : ℝ) * ‖x - h‖ ^ 2}
    have hSne : S.Nonempty := ⟨(f x₀).toReal + (1 / 2 : ℝ) * ‖x - x₀‖ ^ 2, x₀, hx₀, rfl⟩
    have hSbdd : BddBelow S := by
      refine ⟨C₀ - C₁ * ‖x‖ - C₁ ^ 2, ?_⟩
      rintro v ⟨h, hh, rfl⟩
      have h1 := hmin h hh
      have h2 : ‖h‖ ≤ ‖x‖ + ‖x - h‖ := by
        calc ‖h‖ = ‖x - (x - h)‖ := by abel_nf
          _ ≤ ‖x‖ + ‖x - h‖ := norm_sub_le x (x - h)
      have h3 : 0 ≤ (1 / 2 * ‖x - h‖ - C₁) ^ 2 := sq_nonneg _
      nlinarith
    set m : ℝ := sInf S
    have hseq_ex : ∀ n : ℕ, ∃ h : H, f h ≠ ⊤ ∧
        (f h).toReal + (1 / 2 : ℝ) * ‖x - h‖ ^ 2 < m + 1 / ((n : ℝ) + 1) := by
      intro n
      have hlt : m < m + 1 / ((n : ℝ) + 1) := by
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      obtain ⟨v, ⟨h, hh, rfl⟩, hv⟩ := exists_lt_of_csInf_lt hSne hlt
      exact ⟨h, hh, hv⟩
    choose u hu_fin hu_lt using hseq_ex
    have hu_ge : ∀ n : ℕ, m ≤ (f (u n)).toReal + (1 / 2 : ℝ) * ‖x - u n‖ ^ 2 := fun n =>
      csInf_le hSbdd ⟨u n, hu_fin n, rfl⟩
    have hcauchy : CauchySeq u := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (8 / ε ^ 2)
      refine ⟨N, fun n hn k hk => ?_⟩
      set mid : H := (1 / 2 : ℝ) • u n + (1 / 2 : ℝ) • u k
      have hmid_le_ereal :
          f mid ≤ (((1 / 2 : ℝ) * (f (u n)).toReal + (1 / 2 : ℝ) * (f (u k)).toReal : ℝ) : EReal) := by
        have h := hconv (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
          (show (u n, (f (u n)).toReal) ∈ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} from
            (EReal.coe_toReal (hu_fin n) (hnb _)).symm.le)
          (show (u k, (f (u k)).toReal) ∈ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} from
            (EReal.coe_toReal (hu_fin k) (hnb _)).symm.le)
          (by norm_num) (by norm_num) (by norm_num)
        simpa [mid, smul_eq_mul] using h
      have hmid_fin : f mid ≠ ⊤ := ereal_ne_top_of_le_coe hmid_le_ereal
      have hmid_le :
          (f mid).toReal ≤ (1 / 2 : ℝ) * (f (u n)).toReal + (1 / 2 : ℝ) * (f (u k)).toReal := by
        have h := hmid_le_ereal
        rw [← EReal.coe_toReal hmid_fin (hnb mid), EReal.coe_le_coe_iff] at h
        exact h
      have hmid_ge : m ≤ (f mid).toReal + (1 / 2 : ℝ) * ‖x - mid‖ ^ 2 :=
        csInf_le hSbdd ⟨mid, hmid_fin, rfl⟩
      have hpar : ‖x - mid‖ ^ 2 + (1 / 4 : ℝ) * ‖u n - u k‖ ^ 2 =
          (1 / 2 : ℝ) * ‖x - u n‖ ^ 2 + (1 / 2 : ℝ) * ‖x - u k‖ ^ 2 := by
        have hxm : x - mid = (1 / 2 : ℝ) • (x - u n) + (1 / 2 : ℝ) • (x - u k) := by
          simp only [mid, smul_sub]; module
        have huv : (x - u n) - (x - u k) = -(u n - u k) := by abel
        have h := sq_norm_convex_comb (x - u n) (x - u k) (a := 1 / 2) (b := 1 / 2) (by norm_num)
        rw [← hxm, huv, norm_neg] at h
        linarith
      have hsq : ‖u n - u k‖ ^ 2 < 4 * (1 / ((n : ℝ) + 1) + 1 / ((k : ℝ) + 1)) := by
        linarith [hu_lt n, hu_lt k]
      have hn1 : 1 / ((n : ℝ) + 1) < ε ^ 2 / 8 := by
        have h1 : (8 / ε ^ 2 : ℝ) < (n : ℝ) + 1 := by
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have h2 : 8 < ((n : ℝ) + 1) * ε ^ 2 := by
          rwa [div_lt_iff₀ (by positivity)] at h1
        linarith
      have hk1 : 1 / ((k : ℝ) + 1) < ε ^ 2 / 8 := by
        have h1 : (8 / ε ^ 2 : ℝ) < (k : ℝ) + 1 := by
          have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
          linarith
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have h2 : 8 < ((k : ℝ) + 1) * ε ^ 2 := by
          rwa [div_lt_iff₀ (by positivity)] at h1
        linarith
      have hdist_sq : dist (u n) (u k) ^ 2 < ε ^ 2 := by
        rw [dist_eq_norm]
        linarith
      nlinarith [dist_nonneg (x := u n) (y := u k)]
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hv_tend : Tendsto (fun n => (f (u n)).toReal + (1 / 2 : ℝ) * ‖x - u n‖ ^ 2) atTop (𝓝 m) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hu_ge
        (fun n => (hu_lt n).le)
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hnorm_tend :
        Tendsto (fun n => (1 / 2 : ℝ) * ‖x - u n‖ ^ 2) atTop (𝓝 ((1 / 2 : ℝ) * ‖x - p‖ ^ 2)) := by
      have h1 : Tendsto (fun n => x - u n) atTop (𝓝 (x - p)) := tendsto_const_nhds.sub hp
      exact tendsto_const_nhds.mul ((h1.norm).pow 2)
    have hr_tend :
        Tendsto (fun n => (f (u n)).toReal) atTop (𝓝 (m - (1 / 2 : ℝ) * ‖x - p‖ ^ 2)) := by
      have := hv_tend.sub hnorm_tend
      simpa using this
    have hpair_tend :
        Tendsto (fun n => (u n, (f (u n)).toReal)) atTop (𝓝 (p, m - (1 / 2 : ℝ) * ‖x - p‖ ^ 2)) :=
      hp.prodMk_nhds hr_tend
    have hp_mem : (p, m - (1 / 2 : ℝ) * ‖x - p‖ ^ 2) ∈ {q : H × ℝ | f q.1 ≤ (q.2 : EReal)} :=
      hclosed.mem_of_tendsto hpair_tend (Eventually.of_forall fun n => by
        show f (u n) ≤ ((f (u n)).toReal : EReal)
        rw [EReal.coe_toReal (hu_fin n) (hnb _)])
    have hfp_le : f p ≤ ((m - (1 / 2 : ℝ) * ‖x - p‖ ^ 2 : ℝ) : EReal) := hp_mem
    have hfp_fin : f p ≠ ⊤ := ereal_ne_top_of_le_coe hfp_le
    refine ⟨p, hfp_fin, fun h => ?_⟩
    by_cases hh : f h = ⊤
    · rw [hh, EReal.top_add_coe]
      exact le_top
    · have hm_le : m ≤ (f h).toReal + (1 / 2 : ℝ) * ‖x - h‖ ^ 2 :=
        csInf_le hSbdd ⟨h, hh, rfl⟩
      calc f p + (((1 / 2 : ℝ) * ‖x - p‖ ^ 2 : ℝ) : EReal)
          ≤ ((m - (1 / 2 : ℝ) * ‖x - p‖ ^ 2 : ℝ) : EReal) +
              (((1 / 2 : ℝ) * ‖x - p‖ ^ 2 : ℝ) : EReal) := add_le_add hfp_le le_rfl
        _ = (m : EReal) := by rw [← EReal.coe_add]; congr 1; ring
        _ ≤ (((f h).toReal + (1 / 2 : ℝ) * ‖x - h‖ ^ 2 : ℝ) : EReal) :=
            EReal.coe_le_coe_iff.mpr hm_le
        _ = f h + (((1 / 2 : ℝ) * ‖x - h‖ ^ 2 : ℝ) : EReal) := by
            rw [EReal.coe_add, EReal.coe_toReal hh (hnb h)]
  choose P hP using hex
  exact ⟨P, hP⟩

private theorem part1 [CompleteSpace H] (f : H → EReal) (hf : IsProperLscConvex f) :
    ∃! P : H → H, IsProxOf f P := by
  obtain ⟨P, hP⟩ := prox_exists hf
  exact ⟨P, hP, fun Q hQ => prox_unique hf hQ hP⟩

end Part1_ExistenceUniqueness

section Part2_Equivalences

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Shared bridge used for both `(A) ⇒ (B)` and `(C) ⇒ (B)`:
a real-valued function admitting a firmly nonexpansive subgradient everywhere is convex and
Fréchet differentiable with that gradient. -/
private lemma isConvexGrad_of_subgrad_and_firm {P : H → H} {ψ : H → ℝ}
    (hF : IsFirmlyNonexpansive P)
    (hsub : ∀ x y : H, ψ x + @inner ℝ H _ (P x) (y - x) ≤ ψ y) :
    IsConvexGrad P := by
  refine ⟨ψ, ⟨convex_univ, ?_⟩, ?_⟩
  · intro x _ y _ a b ha hb hab
    set z := a • x + b • y
    have h1 := hsub z x
    have h2 := hsub z y
    have hcomb : a • (x - z) + b • (y - z) = 0 := by
      simp only [z, smul_sub, smul_add, smul_smul]
      have hax : a • x - (a * a) • x - (b * a) • x = 0 := by
        rw [← sub_smul, ← sub_smul]
        have : a - a * a - b * a = 0 := by linear_combination -a * hab
        rw [this, zero_smul]
      have hby : b • y - (a * b) • y - (b * b) • y = 0 := by
        rw [← sub_smul, ← sub_smul]
        have : b - a * b - b * b = 0 := by linear_combination -b * hab
        rw [this, zero_smul]
      have : a • x - ((a * a) • x + (a * b) • y) + (b • y - ((b * a) • x + (b * b) • y)) =
          (a • x - (a * a) • x - (b * a) • x) + (b • y - (a * b) • y - (b * b) • y) := by abel
      rw [this, hax, hby, add_zero]
    have hlin : a * @inner ℝ H _ (P z) (x - z) + b * @inner ℝ H _ (P z) (y - z) = 0 := by
      rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right, hcomb, inner_zero_right]
    have hmul := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    have hψz : a * ψ z + b * ψ z = ψ z := by linear_combination ψ z * hab
    simp only [smul_eq_mul]
    linarith
  · intro x
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hmem : {h : H | ‖h‖ ≤ c} ∈ 𝓝 (0 : H) := by
      have : Metric.closedBall (0 : H) c ∈ 𝓝 (0 : H) := Metric.closedBall_mem_nhds 0 hc
      simpa [Metric.closedBall, dist_eq_norm] using this
    filter_upwards [hmem] with h hh
    have hlow : 0 ≤ ψ (x + h) - ψ x - @inner ℝ H _ (P x) h := by
      have := hsub x (x + h)
      simp only [add_sub_cancel_left] at this
      linarith
    have hup : ψ (x + h) - ψ x - @inner ℝ H _ (P x) h ≤ ‖h‖ ^ 2 := by
      have h1 := hsub (x + h) x
      have h2 : ψ (x + h) - ψ x ≤ @inner ℝ H _ (P (x + h)) h := by
        have hsub' : x - (x + h) = -h := by abel
        rw [hsub', inner_neg_right] at h1
        linarith
      have h3 : @inner ℝ H _ (P (x + h)) h - @inner ℝ H _ (P x) h =
          @inner ℝ H _ (P (x + h) - P x) h := (inner_sub_left _ _ _).symm
      have h4 : @inner ℝ H _ (P (x + h) - P x) h ≤ ‖P (x + h) - P x‖ * ‖h‖ :=
        real_inner_le_norm _ _
      have h5 : ‖P (x + h) - P x‖ ≤ ‖(x + h) - x‖ := isNonexpansive_of_firm hF (x + h) x
      simp only [add_sub_cancel_left] at h5
      nlinarith [norm_nonneg h]
    rw [innerSL_apply_apply, Real.norm_eq_abs, abs_of_nonneg hlow]
    nlinarith [norm_nonneg h]

/-- Subgradient inequality for a Fréchet differentiable convex function. -/
private lemma subgrad_of_convexGrad {P : H → H} {ψ : H → ℝ}
    (hconv : ConvexOn ℝ Set.univ ψ)
    (hderiv : ∀ x : H, HasFDerivAt ψ (innerSL ℝ (P x)) x) (x y : H) :
    ψ x + @inner ℝ H _ (P x) (y - x) ≤ ψ y := by
  let g : ℝ → ℝ := fun t => ψ (x + t • (y - x))
  have hg_line : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hψ0 : HasFDerivAt ψ (innerSL ℝ (P x)) (x + (0 : ℝ) • (y - x)) := by
    simpa using hderiv x
  have hg : HasDerivAt g (@inner ℝ H _ (P x) (y - x)) 0 := by
    simpa [g, Function.comp_def, innerSL_apply_apply] using hψ0.comp_hasDerivAt 0 hg_line
  have htend : Tendsto (fun t : ℝ => t⁻¹ * (g t - g 0)) (𝓝[>] (0 : ℝ))
      (𝓝 (@inner ℝ H _ (P x) (y - x))) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hg).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi (0 : ℝ)) (fun t ht => ne_of_gt ht))
    simpa [smul_eq_mul, zero_add] using h
  have hle : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t⁻¹ * (g t - g 0) ≤ ψ y - ψ x := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hmem] with t ht
    have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hcv := hconv.2 (Set.mem_univ x) (Set.mem_univ y)
      (show (0 : ℝ) ≤ 1 - t by linarith [ht.2]) (le_of_lt ht.1) (by ring)
    simp only [smul_eq_mul] at hcv
    have hgt : g t ≤ (1 - t) * ψ x + t * ψ y := by
      dsimp only [g]
      rw [hcomb]
      exact hcv
    have hg0 : g 0 = ψ x := by simp [g]
    rw [hg0, inv_mul_le_iff₀ ht.1]
    linarith
  have hlim := le_of_tendsto htend hle
  linarith

/-- `(A) ⇒ (B)`: Every proximal operator of `f ∈ Γ₀(H)` is firmly nonexpansive and the gradient of
a convex potential. -/
private lemma A_imp_B {P : H → H} (hA : ∃ f : H → EReal, IsProperLscConvex f ∧ IsProxOf f P) :
    IsFirmlyNonexpansive P ∧ IsConvexGrad P := by
  obtain ⟨f, hf, hP⟩ := hA
  rcases hf with ⟨hnb, -, -, hconv⟩
  -- Variational inequality: `f(P x) + ⟨x - P x, z - P x⟩ ≤ f(z)` for `f z ≠ ⊤`.
  have hvar : ∀ x z : H, f z ≠ ⊤ →
      (f (P x)).toReal + @inner ℝ H _ (x - P x) (z - P x) ≤ (f z).toReal := by
    intro x z hz
    set u := P x
    have hu : f u ≠ ⊤ := (hP x).1
    set a := (f u).toReal
    set b := (f z).toReal
    have hfu : f u = (a : EReal) := (EReal.coe_toReal hu (hnb u)).symm
    have hfz : f z = (b : EReal) := (EReal.coe_toReal hz (hnb z)).symm
    have ht_ineq : ∀ t : ℝ, 0 < t → t ≤ 1 →
        a + @inner ℝ H _ (x - u) (z - u) ≤ b + (t / 2) * ‖z - u‖ ^ 2 := by
      intro t ht0 ht1
      set ht : H := (1 - t) • u + t • z
      have hmem : f ht ≤ (((1 - t) * a + t * b : ℝ) : EReal) := by
        have h := hconv (a := 1 - t) (b := t)
          (show (u, a) ∈ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} by show f u ≤ (a : EReal); rw [hfu])
          (show (z, b) ∈ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} by show f z ≤ (b : EReal); rw [hfz])
          (by linarith) (le_of_lt ht0) (by ring)
        simpa [ht, smul_eq_mul] using h
      have hopt := (hP x).2 ht
      have hbound : f ht + (((1 / 2 : ℝ) * ‖x - ht‖ ^ 2 : ℝ) : EReal) ≤
          ((((1 - t) * a + t * b) + (1 / 2 : ℝ) * ‖x - ht‖ ^ 2 : ℝ) : EReal) := by
        rw [EReal.coe_add]
        exact add_le_add hmem le_rfl
      have hcomb := hopt.trans hbound
      rw [hfu, ← EReal.coe_add, EReal.coe_le_coe_iff] at hcomb
      have hxht : x - ht = (x - u) - t • (z - u) := by
        simp only [ht, sub_smul, one_smul, smul_sub]
        abel
      have hnorm : ‖x - ht‖ ^ 2 =
          ‖x - u‖ ^ 2 - 2 * t * @inner ℝ H _ (x - u) (z - u) + t ^ 2 * ‖z - u‖ ^ 2 := by
        rw [hxht, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      rw [hnorm] at hcomb
      have hmul : t * (a + @inner ℝ H _ (x - u) (z - u)) ≤ t * (b + (t / 2) * ‖z - u‖ ^ 2) := by
        linarith
      exact le_of_mul_le_mul_left hmul ht0
    by_contra hlt
    push Not at hlt
    set δ := a + @inner ℝ H _ (x - u) (z - u) - b
    have hδ : 0 < δ := by linarith
    set t : ℝ := min 1 (δ / (‖z - u‖ ^ 2 + 1))
    have ht0 : 0 < t := lt_min zero_lt_one (by positivity)
    have ht1 : t ≤ 1 := min_le_left _ _
    have ht2 : t ≤ δ / (‖z - u‖ ^ 2 + 1) := min_le_right _ _
    have hstep := ht_ineq t ht0 ht1
    have hbound : (t / 2) * ‖z - u‖ ^ 2 < δ := by
      have h1 : t * (‖z - u‖ ^ 2 + 1) ≤ δ := (le_div_iff₀ (by positivity)).mp ht2
      nlinarith [sq_nonneg ‖z - u‖]
    linarith
  -- Firm nonexpansiveness
  have hF : IsFirmlyNonexpansive P := by
    intro x y
    have h1 := hvar x (P y) (hP y).1
    have h2 := hvar y (P x) (hP x).1
    have hsum : @inner ℝ H _ (x - P x) (P y - P x) + @inner ℝ H _ (y - P y) (P x - P y) ≤ 0 := by
      linarith
    have hid : @inner ℝ H _ (x - P x) (P y - P x) + @inner ℝ H _ (y - P y) (P x - P y) =
        ‖P x - P y‖ ^ 2 - @inner ℝ H _ (x - y) (P x - P y) := by
      have hneg : P y - P x = -(P x - P y) := by abel
      rw [hneg, inner_neg_right, ← inner_neg_left, ← inner_add_left]
      have hvec : -(x - P x) + (y - P y) = (P x - P y) - (x - y) := by abel
      rw [hvec, inner_sub_left, real_inner_self_eq_norm_sq]
    linarith
  -- Convex potential `ψ x = ⟨x, P x⟩ - (1/2) ‖P x‖² - (f (P x)).toReal`
  let ψ : H → ℝ := fun x => @inner ℝ H _ x (P x) - (1 / 2 : ℝ) * ‖P x‖ ^ 2 - (f (P x)).toReal
  have hsub : ∀ x y : H, ψ x + @inner ℝ H _ (P x) (y - x) ≤ ψ y := by
    intro x y
    have hopt := (hP y).2 (P x)
    rw [← EReal.coe_toReal (hP y).1 (hnb _), ← EReal.coe_toReal (hP x).1 (hnb _),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hopt
    have hny1 : ‖y - P y‖ ^ 2 = ‖y‖ ^ 2 - 2 * @inner ℝ H _ y (P y) + ‖P y‖ ^ 2 :=
      norm_sub_sq_real y (P y)
    have hny2 : ‖y - P x‖ ^ 2 = ‖y‖ ^ 2 - 2 * @inner ℝ H _ y (P x) + ‖P x‖ ^ 2 :=
      norm_sub_sq_real y (P x)
    have hlin : @inner ℝ H _ (P x) (y - x) = @inner ℝ H _ y (P x) - @inner ℝ H _ x (P x) := by
      rw [inner_sub_right, real_inner_comm (P x) y, real_inner_comm (P x) x]
    simp only [ψ]
    linarith
  exact ⟨hF, isConvexGrad_of_subgrad_and_firm hF hsub⟩

/-- `(B) ⇒ (C)`: Every convex gradient is cyclically monotone. -/
private lemma B_imp_C {P : H → H} (hB : IsFirmlyNonexpansive P ∧ IsConvexGrad P) :
    IsFirmlyNonexpansive P ∧ IsCyclicallyMonotone P := by
  refine ⟨hB.1, ?_⟩
  obtain ⟨ψ, hconv, hderiv⟩ := hB.2
  intro m x
  let nxt : Fin (m + 1) → Fin (m + 1) :=
    fun i => ⟨(i.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
  let prv : Fin (m + 1) → Fin (m + 1) :=
    fun i => ⟨(i.1 + m) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
  let e : Fin (m + 1) ≃ Fin (m + 1) :=
    { toFun := nxt
      invFun := prv
      left_inv := fun i => by
        ext
        simp only [nxt, prv]
        have hi : i.1 < m + 1 := i.2
        have h : ((i.1 + 1) % (m + 1) + m) % (m + 1) = (i.1 + 1 + m) % (m + 1) := by
          rw [Nat.mod_add_mod]
        rw [h, show i.1 + 1 + m = i.1 + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      right_inv := fun i => by
        ext
        simp only [nxt, prv]
        have hi : i.1 < m + 1 := i.2
        have h : ((i.1 + m) % (m + 1) + 1) % (m + 1) = (i.1 + m + 1) % (m + 1) := by
          rw [Nat.mod_add_mod]
        rw [h, show i.1 + m + 1 = i.1 + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi] }
  have hterm : ∀ i : Fin (m + 1),
      ψ (x i) - ψ (x (nxt i)) ≤ @inner ℝ H _ (P (x i)) (x i - x (nxt i)) := by
    intro i
    have h := subgrad_of_convexGrad hconv hderiv (x i) (x (nxt i))
    have hneg : @inner ℝ H _ (P (x i)) (x (nxt i) - x i) =
        -@inner ℝ H _ (P (x i)) (x i - x (nxt i)) := by
      rw [← inner_neg_right]; congr 1; abel
    linarith
  have hsum_zero : ∑ i : Fin (m + 1), (ψ (x i) - ψ (x (nxt i))) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hcomp : ∑ i : Fin (m + 1), ψ (x (nxt i)) = ∑ i : Fin (m + 1), ψ (x i) :=
      Equiv.sum_comp e (fun i => ψ (x i))
    linarith
  calc (0 : ℝ) = ∑ i : Fin (m + 1), (ψ (x i) - ψ (x (nxt i))) := hsum_zero.symm
    _ ≤ ∑ i : Fin (m + 1), @inner ℝ H _ (P (x i)) (x i - x (nxt i)) :=
        Finset.sum_le_sum fun i _ => hterm i

/-- Helper for Rockafellar's potential in `(C) ⇒ (B)`. -/
private noncomputable def chainSum (P : H → H) : ∀ m : ℕ, (Fin (m + 1) → H) → H → ℝ
  | m, y, x =>
    (∑ i : Fin m, @inner ℝ H _ (P (y i.castSucc)) (y i.succ - y i.castSucc)) +
      @inner ℝ H _ (P (y (Fin.last m))) (x - y (Fin.last m))

/-- `(C) ⇒ (B)`: Rockafellar's potential construction for a firmly nonexpansive cyclically monotone
operator. -/
private lemma C_imp_B {P : H → H} (hC : IsFirmlyNonexpansive P ∧ IsCyclicallyMonotone P) :
    IsFirmlyNonexpansive P ∧ IsConvexGrad P := by
  rcases hC with ⟨hF, hCM⟩
  refine ⟨hF, ?_⟩
  let S : H → Set ℝ := fun x =>
    {r : ℝ | ∃ (m : ℕ) (y : Fin (m + 1) → H), y 0 = 0 ∧ r = chainSum P m y x}
  let ψ : H → ℝ := fun x => sSup (S x)
  have hne : ∀ x : H, (S x).Nonempty := fun x =>
    ⟨@inner ℝ H _ (P 0) (x - 0), 0, fun _ => 0, rfl, by simp [chainSum]⟩
  have hbdd : ∀ x : H, BddAbove (S x) := by
    intro x
    refine ⟨@inner ℝ H _ (P x) x, ?_⟩
    rintro r ⟨m, y, hy0, rfl⟩
    let z : Fin (m + 2) → H := Fin.snoc y x
    have hcycle := hCM (m + 1) z
    rw [Fin.sum_univ_castSucc] at hcycle
    have hlast_idx : (⟨((Fin.last (m + 1)).1 + 1) % (m + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩ :
        Fin (m + 2)) = 0 := by
      ext; simp
    have hz_last : z (Fin.last (m + 1)) = x := by simp [z]
    have hz_cast : ∀ i : Fin (m + 1), z i.castSucc = y i := fun i => by simp [z]
    have hz_zero : z 0 = 0 := by
      have : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
      rw [this, hz_cast 0, hy0]
    have hterm_last : @inner ℝ H _ (P (z (Fin.last (m + 1))))
        (z (Fin.last (m + 1)) -
          z ⟨((Fin.last (m + 1)).1 + 1) % (m + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩) =
        @inner ℝ H _ (P x) x := by
      rw [hlast_idx, hz_last, hz_zero, sub_zero]
    rw [Fin.sum_univ_castSucc] at hcycle
    have hmid_idx : (⟨(((Fin.last m).castSucc : Fin (m + 2)).1 + 1) % (m + 2),
        Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (m + 2)) = Fin.last (m + 1) := by
      ext
      simp only [Fin.val_castSucc, Fin.val_last]
      exact Nat.mod_eq_of_lt (by omega)
    have hterm_mid : @inner ℝ H _ (P (z (Fin.last m).castSucc))
        (z (Fin.last m).castSucc -
          z ⟨(((Fin.last m).castSucc : Fin (m + 2)).1 + 1) % (m + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩) =
        -@inner ℝ H _ (P (y (Fin.last m))) (x - y (Fin.last m)) := by
      rw [hmid_idx, hz_last, hz_cast (Fin.last m), ← inner_neg_right]
      congr 1; abel
    have hterm_init : ∑ i : Fin m, @inner ℝ H _ (P (z i.castSucc.castSucc))
        (z i.castSucc.castSucc -
          z ⟨((i.castSucc.castSucc : Fin (m + 2)).1 + 1) % (m + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩) =
        -∑ i : Fin m, @inner ℝ H _ (P (y i.castSucc)) (y i.succ - y i.castSucc) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hidx : (⟨((i.castSucc.castSucc : Fin (m + 2)).1 + 1) % (m + 2),
          Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (m + 2)) = i.succ.castSucc := by
        ext
        simp only [Fin.val_castSucc, Fin.val_succ]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hidx, hz_cast i.castSucc, hz_cast i.succ, ← inner_neg_right]
      congr 1; abel
    rw [hterm_last, hterm_mid, hterm_init] at hcycle
    simp only [chainSum]
    linarith
  have hsub : ∀ x z : H, ψ x + @inner ℝ H _ (P x) (z - x) ≤ ψ z := by
    intro x z
    have hle : ψ x ≤ ψ z - @inner ℝ H _ (P x) (z - x) := by
      refine csSup_le (hne x) ?_
      rintro r ⟨m, y, hy0, rfl⟩
      let y' : Fin (m + 2) → H := Fin.snoc y x
      have hy'_cast : ∀ i : Fin (m + 1), y' i.castSucc = y i := fun i => by simp [y']
      have hy'_last : y' (Fin.last (m + 1)) = x := by simp [y']
      have hy'0 : y' 0 = 0 := by
        have : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
        rw [this, hy'_cast 0, hy0]
      have hchain : chainSum P (m + 1) y' z = chainSum P m y x + @inner ℝ H _ (P x) (z - x) := by
        simp only [chainSum, Fin.sum_univ_castSucc]
        have h1 : ∑ i : Fin m, @inner ℝ H _ (P (y' i.castSucc.castSucc))
            (y' i.castSucc.succ - y' i.castSucc.castSucc) =
            ∑ i : Fin m, @inner ℝ H _ (P (y i.castSucc)) (y i.succ - y i.castSucc) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsucc : (i.castSucc : Fin (m + 1)).succ = i.succ.castSucc := by
            ext; simp
          rw [hsucc, hy'_cast i.castSucc, hy'_cast i.succ]
        have h2 : y' (Fin.last m).castSucc = y (Fin.last m) := hy'_cast (Fin.last m)
        have h3 : y' (Fin.last m).succ = x := by
          have : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
          rw [this, hy'_last]
        rw [h1, h2, h3, hy'_last]
      have hmem : chainSum P m y x + @inner ℝ H _ (P x) (z - x) ∈ S z :=
        ⟨m + 1, y', hy'0, hchain.symm⟩
      have hsup : chainSum P m y x + @inner ℝ H _ (P x) (z - x) ≤ ψ z := le_csSup (hbdd z) hmem
      linarith
    linarith
  exact isConvexGrad_of_subgrad_and_firm hF hsub

/-- 1-smoothness (descent lemma) for a potential `ψ` whose gradient `P` is firmly nonexpansive:
`ψ y ≤ ψ x + ⟨P x, y - x⟩ + (1 / 2) * ‖y - x‖ ^ 2`. -/
private lemma descent_lemma {P : H → H} {ψ : H → ℝ}
    (hF : IsFirmlyNonexpansive P)
    (hderiv : ∀ x : H, HasFDerivAt ψ (innerSL ℝ (P x)) x) (x y : H) :
    ψ y - ψ x - @inner ℝ H _ (P x) (y - x) ≤ (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
  let h : ℝ → ℝ := fun t =>
    ψ (x + t • (y - x)) - ψ x - t * @inner ℝ H _ (P x) (y - x) - (t ^ 2 / 2) * ‖y - x‖ ^ 2
  have hh_deriv : ∀ t : ℝ, HasDerivAt h
      (@inner ℝ H _ (P (x + t • (y - x)) - P x) (y - x) - t * ‖y - x‖ ^ 2) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hcomp : HasDerivAt (fun s : ℝ => ψ (x + s • (y - x)))
        (@inner ℝ H _ (P (x + t • (y - x))) (y - x)) t := by
      simpa [Function.comp_def, innerSL_apply_apply] using
        (hderiv (x + t • (y - x))).comp_hasDerivAt t hline
    have hlin : HasDerivAt (fun s : ℝ => s * @inner ℝ H _ (P x) (y - x))
        (@inner ℝ H _ (P x) (y - x)) t := by
      simpa using (hasDerivAt_id t).mul_const (@inner ℝ H _ (P x) (y - x))
    have hquad : HasDerivAt (fun s : ℝ => (s ^ 2 / 2) * ‖y - x‖ ^ 2) (t * ‖y - x‖ ^ 2) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hdiv : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        have := hp.div_const (2 : ℝ)
        simpa [mul_div_cancel_left₀] using this
      exact hdiv.mul_const (‖y - x‖ ^ 2)
    have hsub := ((hcomp.sub_const (ψ x)).sub hlin).sub hquad
    have hd : @inner ℝ H _ (P (x + t • (y - x))) (y - x) - @inner ℝ H _ (P x) (y - x) -
        t * ‖y - x‖ ^ 2 =
        @inner ℝ H _ (P (x + t • (y - x)) - P x) (y - x) - t * ‖y - x‖ ^ 2 := by
      rw [inner_sub_left]
    exact hd ▸ hsub
  have hanti : AntitoneOn h (Set.Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ => (hh_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hh_deriv t).deriv]
    have h1 : @inner ℝ H _ (P (x + t • (y - x)) - P x) (y - x) ≤
        ‖P (x + t • (y - x)) - P x‖ * ‖y - x‖ := real_inner_le_norm _ _
    have h2 : ‖P (x + t • (y - x)) - P x‖ ≤ ‖(x + t • (y - x)) - x‖ :=
      isNonexpansive_of_firm hF _ _
    have h3 : ‖(x + t • (y - x)) - x‖ = t * ‖y - x‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    nlinarith [norm_nonneg (y - x)]
  have h10 : h 1 ≤ h 0 := hanti ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩ zero_le_one
  simp only [h, one_smul, add_sub_cancel, one_mul, one_pow, zero_smul, add_zero, zero_mul,
    sub_self] at h10
  linarith

/-- `(B) ⇒ (A)`: Moreau's Fenchel conjugate construction recovers `f ∈ Γ₀(H)` with `IsProxOf f P`. -/
private lemma B_imp_A {P : H → H} (hB : IsFirmlyNonexpansive P ∧ IsConvexGrad P) :
    ∃ f : H → EReal, IsProperLscConvex f ∧ IsProxOf f P := by
  rcases hB with ⟨hF, ψ, hconv, hderiv⟩
  let f : H → EReal := fun h =>
    ⨆ x : H, (((@inner ℝ H _ x h - (1 / 2 : ℝ) * ‖h‖ ^ 2 - ψ x : ℝ) : EReal))
  have hsub : ∀ x y : H, ψ x + @inner ℝ H _ (P x) (y - x) ≤ ψ y :=
    subgrad_of_convexGrad hconv hderiv
  have hf_ne_bot : ∀ h : H, f h ≠ ⊥ := by
    intro h
    have hle : (((@inner ℝ H _ (0 : H) h - (1 / 2 : ℝ) * ‖h‖ ^ 2 - ψ 0 : ℝ) : EReal)) ≤ f h :=
      le_iSup (fun x : H => (((@inner ℝ H _ x h - (1 / 2 : ℝ) * ‖h‖ ^ 2 - ψ x : ℝ) : EReal))) 0
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle
  have hf_lsc : LowerSemicontinuous f := by
    refine lowerSemicontinuous_iSup fun x => ?_
    have hcont : Continuous (fun h : H => @inner ℝ H _ x h - (1 / 2 : ℝ) * ‖h‖ ^ 2 - ψ x) :=
      ((continuous_const.inner continuous_id).sub (continuous_const.mul (continuous_norm.pow 2))).sub
        continuous_const
    exact (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  have hf_at_P : ∀ x : H,
      f (P x) ≤ (((@inner ℝ H _ x (P x) - (1 / 2 : ℝ) * ‖P x‖ ^ 2 - ψ x : ℝ) : EReal)) := by
    intro x
    refine iSup_le fun y => EReal.coe_le_coe_iff.mpr ?_
    have h := hsub x y
    rw [inner_sub_right] at h
    rw [real_inner_comm (P x) y, real_inner_comm (P x) x]
    linarith
  have hf_proper : ∃ x₀ : H, f x₀ ≠ ⊤ :=
    ⟨P 0, ereal_ne_top_of_le_coe (hf_at_P 0)⟩
  have hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    rintro ⟨h₁, r₁⟩ hr₁ ⟨h₂, r₂⟩ hr₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hr₁ hr₂ ⊢
    set h : H := a • h₁ + b • h₂
    set v : H := h₂ - h₁
    refine iSup_le fun x => EReal.coe_le_coe_iff.mpr ?_
    set x₁ : H := x - b • v
    set x₂ : H := x + a • v
    have hle1 : @inner ℝ H _ x₁ h₁ - (1 / 2 : ℝ) * ‖h₁‖ ^ 2 - ψ x₁ ≤ r₁ :=
      EReal.coe_le_coe_iff.mp ((le_iSup
        (fun y : H => (((@inner ℝ H _ y h₁ - (1 / 2 : ℝ) * ‖h₁‖ ^ 2 - ψ y : ℝ) : EReal))) x₁).trans
        hr₁)
    have hle2 : @inner ℝ H _ x₂ h₂ - (1 / 2 : ℝ) * ‖h₂‖ ^ 2 - ψ x₂ ≤ r₂ :=
      EReal.coe_le_coe_iff.mp ((le_iSup
        (fun y : H => (((@inner ℝ H _ y h₂ - (1 / 2 : ℝ) * ‖h₂‖ ^ 2 - ψ y : ℝ) : EReal))) x₂).trans
        hr₂)
    have hd1 : ψ x₁ - ψ x - @inner ℝ H _ (P x) (-b • v) ≤ (1 / 2 : ℝ) * ‖-b • v‖ ^ 2 := by
      have hdiff : x₁ - x = -b • v := by simp only [x₁, neg_smul]; abel
      simpa only [hdiff] using descent_lemma hF hderiv x x₁
    have hd2 : ψ x₂ - ψ x - @inner ℝ H _ (P x) (a • v) ≤ (1 / 2 : ℝ) * ‖a • v‖ ^ 2 := by
      have hdiff : x₂ - x = a • v := by simp only [x₂]; abel
      simpa only [hdiff] using descent_lemma hF hderiv x x₂
    have hn1 : ‖-b • v‖ ^ 2 = b ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
    have hn2 : ‖a • v‖ ^ 2 = a ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hn1, inner_smul_right] at hd1
    rw [hn2, inner_smul_right] at hd2
    have hψ_comb : a * ψ x₁ + b * ψ x₂ ≤ ψ x + (1 / 2 : ℝ) * a * b * ‖v‖ ^ 2 := by
      have hcomb := add_le_add (mul_le_mul_of_nonneg_left hd1 ha) (mul_le_mul_of_nonneg_left hd2 hb)
      have hab1 : a * b ^ 2 + b * a ^ 2 = a * b := by linear_combination a * b * hab
      have hab2 : a * ψ x + b * ψ x = ψ x := by linear_combination ψ x * hab
      nlinarith
    have hinner_comb : a * @inner ℝ H _ x₁ h₁ + b * @inner ℝ H _ x₂ h₂ =
        @inner ℝ H _ x h + a * b * ‖v‖ ^ 2 := by
      simp only [x₁, x₂, h, inner_sub_left, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, conj_trivial]
      have hvv : @inner ℝ H _ v h₂ - @inner ℝ H _ v h₁ = ‖v‖ ^ 2 := by
        rw [← inner_sub_right, real_inner_self_eq_norm_sq]
      linear_combination a * b * hvv
    have hnorm_comb : a * ‖h₁‖ ^ 2 + b * ‖h₂‖ ^ 2 = ‖h‖ ^ 2 + a * b * ‖v‖ ^ 2 := by
      have h1 := sq_norm_convex_comb h₁ h₂ hab
      have hv_norm : ‖h₁ - h₂‖ = ‖v‖ := by
        have : h₁ - h₂ = -v := by simp only [v]; abel
        rw [this, norm_neg]
      rw [hv_norm] at h1
      linarith
    have hmul := add_le_add (mul_le_mul_of_nonneg_left hle1 ha) (mul_le_mul_of_nonneg_left hle2 hb)
    linarith
  refine ⟨f, ⟨hf_ne_bot, hf_proper, hf_lsc, hf_conv⟩, ?_⟩
  intro x
  refine ⟨ereal_ne_top_of_le_coe (hf_at_P x), fun h => ?_⟩
  have h1 : f (P x) + (((1 / 2 : ℝ) * ‖x - P x‖ ^ 2 : ℝ) : EReal) ≤
      ((((1 / 2 : ℝ) * ‖x‖ ^ 2 - ψ x : ℝ) : EReal)) := by
    calc f (P x) + (((1 / 2 : ℝ) * ‖x - P x‖ ^ 2 : ℝ) : EReal)
        ≤ (((@inner ℝ H _ x (P x) - (1 / 2 : ℝ) * ‖P x‖ ^ 2 - ψ x : ℝ) : EReal)) +
            (((1 / 2 : ℝ) * ‖x - P x‖ ^ 2 : ℝ) : EReal) := add_le_add (hf_at_P x) le_rfl
      _ = ((((1 / 2 : ℝ) * ‖x‖ ^ 2 - ψ x : ℝ) : EReal)) := by
          rw [← EReal.coe_add]
          congr 1
          rw [norm_sub_sq_real]
          ring
  have h2 : ((((1 / 2 : ℝ) * ‖x‖ ^ 2 - ψ x : ℝ) : EReal)) ≤
      f h + (((1 / 2 : ℝ) * ‖x - h‖ ^ 2 : ℝ) : EReal) := by
    have hsup : (((@inner ℝ H _ x h - (1 / 2 : ℝ) * ‖h‖ ^ 2 - ψ x : ℝ) : EReal)) ≤ f h :=
      le_iSup (fun y : H => (((@inner ℝ H _ y h - (1 / 2 : ℝ) * ‖h‖ ^ 2 - ψ y : ℝ) : EReal))) x
    calc ((((1 / 2 : ℝ) * ‖x‖ ^ 2 - ψ x : ℝ) : EReal))
        = (((@inner ℝ H _ x h - (1 / 2 : ℝ) * ‖h‖ ^ 2 - ψ x : ℝ) : EReal)) +
            (((1 / 2 : ℝ) * ‖x - h‖ ^ 2 : ℝ) : EReal) := by
          rw [← EReal.coe_add]
          congr 1
          rw [norm_sub_sq_real]
          ring
      _ ≤ f h + (((1 / 2 : ℝ) * ‖x - h‖ ^ 2 : ℝ) : EReal) := add_le_add hsup le_rfl
  exact h1.trans h2

private theorem part2 (P : H → H) :
    ((∃ f : H → EReal, IsProperLscConvex f ∧ IsProxOf f P) ↔
      (IsFirmlyNonexpansive P ∧ IsConvexGrad P)) ∧
    ((IsFirmlyNonexpansive P ∧ IsConvexGrad P) ↔
      (IsFirmlyNonexpansive P ∧ IsCyclicallyMonotone P)) :=
  ⟨⟨A_imp_B, B_imp_A⟩, ⟨B_imp_C, C_imp_B⟩⟩

end Part2_Equivalences

section Part3_Counterexample

private lemma inner_euc2 (x y : EuclideanSpace ℝ (Fin 2)) :
    @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_euc2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euc2]
  ring

private lemma rotHalf_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    rotHalf x 0 = (x 0 - x 1) / 2 := rfl

private lemma rotHalf_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    rotHalf x 1 = (x 0 + x 1) / 2 := rfl

private lemma rotHalf_firm : IsFirmlyNonexpansive rotHalf := by
  intro x y
  rw [norm_sq_euc2, inner_euc2]
  have hsub0 : (rotHalf x - rotHalf y) 0 = ((x 0 - y 0) - (x 1 - y 1)) / 2 := by
    show rotHalf x 0 - rotHalf y 0 = _
    rw [rotHalf_apply_zero, rotHalf_apply_zero]
    ring
  have hsub1 : (rotHalf x - rotHalf y) 1 = ((x 0 - y 0) + (x 1 - y 1)) / 2 := by
    show rotHalf x 1 - rotHalf y 1 = _
    rw [rotHalf_apply_one, rotHalf_apply_one]
    ring
  have hx0 : (x - y) 0 = x 0 - y 0 := rfl
  have hx1 : (x - y) 1 = x 1 - y 1 := rfl
  rw [hsub0, hsub1, hx0, hx1]
  linarith

private lemma rotHalf_not_cyclically_monotone : ¬ IsCyclicallyMonotone rotHalf := by
  intro hCM
  let y : Fin 5 → EuclideanSpace ℝ (Fin 2)
    | 0 => WithLp.toLp 2 ![0, 0]
    | 1 => WithLp.toLp 2 ![1, 0]
    | 2 => WithLp.toLp 2 ![2, 1]
    | 3 => WithLp.toLp 2 ![1, 2]
    | 4 => WithLp.toLp 2 ![0, 1]
  have h := hCM 4 y
  rw [Fin.sum_univ_five] at h
  simp only [inner_euc2, PiLp.sub_apply, rotHalf_apply_zero, rotHalf_apply_one] at h
  have hy00 : y 0 0 = 0 := rfl
  have hy01 : y 0 1 = 0 := rfl
  have hy10 : y 1 0 = 1 := rfl
  have hy11 : y 1 1 = 0 := rfl
  have hy20 : y 2 0 = 2 := rfl
  have hy21 : y 2 1 = 1 := rfl
  have hy30 : y 3 0 = 1 := rfl
  have hy31 : y 3 1 = 2 := rfl
  have hy40 : y 4 0 = 0 := rfl
  have hy41 : y 4 1 = 1 := rfl
  have hi0 : (⟨((0 : Fin 5).1 + 1) % 5, Nat.mod_lt _ (Nat.succ_pos 4)⟩ : Fin 5) = 1 := rfl
  have hi1 : (⟨((1 : Fin 5).1 + 1) % 5, Nat.mod_lt _ (Nat.succ_pos 4)⟩ : Fin 5) = 2 := rfl
  have hi2 : (⟨((2 : Fin 5).1 + 1) % 5, Nat.mod_lt _ (Nat.succ_pos 4)⟩ : Fin 5) = 3 := rfl
  have hi3 : (⟨((3 : Fin 5).1 + 1) % 5, Nat.mod_lt _ (Nat.succ_pos 4)⟩ : Fin 5) = 4 := rfl
  have hi4 : (⟨((4 : Fin 5).1 + 1) % 5, Nat.mod_lt _ (Nat.succ_pos 4)⟩ : Fin 5) = 0 := rfl
  rw [hi0, hi1, hi2, hi3, hi4, hy00, hy01, hy10, hy11, hy20, hy21, hy30, hy31, hy40, hy41] at h
  norm_num at h

private theorem part3 :
    IsFirmlyNonexpansive rotHalf ∧ ¬ IsCyclicallyMonotone rotHalf ∧
      ¬ ∃ f : EuclideanSpace ℝ (Fin 2) → EReal, IsProperLscConvex f ∧ IsProxOf f rotHalf := by
  refine ⟨rotHalf_firm, rotHalf_not_cyclically_monotone, fun hA => ?_⟩
  have hC := (part2 rotHalf).2.mp ((part2 rotHalf).1.mp hA)
  exact rotHalf_not_cyclically_monotone hC.2

end Part3_Counterexample

theorem solution_main :
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (f : H → EReal), IsProperLscConvex f → ∃! P : H → H, IsProxOf f P) ∧
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (P : H → H),
      ((∃ f : H → EReal, IsProperLscConvex f ∧ IsProxOf f P) ↔
        (IsFirmlyNonexpansive P ∧ IsConvexGrad P)) ∧
      ((IsFirmlyNonexpansive P ∧ IsConvexGrad P) ↔
        (IsFirmlyNonexpansive P ∧ IsCyclicallyMonotone P))) ∧
    (IsFirmlyNonexpansive rotHalf ∧ ¬ IsCyclicallyMonotone rotHalf ∧
      ¬ ∃ f : EuclideanSpace ℝ (Fin 2) → EReal, IsProperLscConvex f ∧ IsProxOf f rotHalf) :=
  ⟨fun _ _ _ _ f hf => part1 f hf, fun _ _ _ _ P => part2 P, part3⟩

end OMA.P_mo_322401

theorem OMA.solution : type_of% @OMA.S_mo_322401.main := OMA.P_mo_322401.solution_main
