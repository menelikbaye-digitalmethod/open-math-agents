import FormalConjectures.Wikipedia.EllipticCurveRank

/-!
# Frontier-reducer split of EllipticCurveRank.RatEllipticCurve.rank_height_count_asymptotic (template e)

H1 is the upper family q(n) ≤ n^(a+ε) for every ε > 0; H2 is the lower family n^(a-ε) ≤ q(n). Upper and lower bounds are independent (either can hold while the other fails); together f(n) = log q(n) / log n - a tends to 0 and q(n) = n^(a + f(n)) eventually.
-/
namespace OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1

open Filter Asymptotics EllipticCurveRank EllipticCurveRank.RatEllipticCurve Pointwise

lemma fr_two_sided (q : ℕ → ℝ) (a : ℝ)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, q n ≤ (n : ℝ) ^ (a + ε))
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (a - ε) ≤ q n) :
    ∃ f : ℕ → ℝ, Tendsto f atTop (nhds 0) ∧ ∀ᶠ n : ℕ in atTop, q n = (n : ℝ) ^ (a + f n) := by
  have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, 0 < q n ∧ (1 : ℝ) < n ∧ 0 < Real.log n ∧
      (a - ε) * Real.log n ≤ Real.log (q n) ∧ Real.log (q n) ≤ (a + ε) * Real.log n := by
    intro ε hε
    filter_upwards [hu ε hε, hl ε hε, eventually_ge_atTop 2] with n h1 h2 h3
    have hn : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hn0 : (0 : ℝ) < n := by linarith
    have hq : 0 < q n := lt_of_lt_of_le (Real.rpow_pos_of_pos hn0 _) h2
    refine ⟨hq, hn, Real.log_pos hn, ?_, ?_⟩
    · have := Real.log_le_log (Real.rpow_pos_of_pos hn0 _) h2
      rwa [Real.log_rpow hn0] at this
    · have := Real.log_le_log hq h1
      rwa [Real.log_rpow hn0] at this
  refine ⟨fun n => Real.log (q n) / Real.log n - a, ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [key (ε / 2) (by positivity)] with n hk
    obtain ⟨_, _, hlog, h1, h2⟩ := hk
    rw [Real.dist_eq, sub_zero, abs_lt]
    have e1 : a - ε / 2 ≤ Real.log (q n) / Real.log n := (le_div_iff₀ hlog).mpr h1
    have e2 : Real.log (q n) / Real.log n ≤ a + ε / 2 := (div_le_iff₀ hlog).mpr h2
    constructor <;> linarith
  · filter_upwards [key 1 one_pos] with n hk
    obtain ⟨hq, hn, hlog, _, _⟩ := hk
    show q n = (n : ℝ) ^ (a + (Real.log (q n) / Real.log n - a))
    have hc : Real.log n * (Real.log (q n) / Real.log n) = Real.log (q n) := by field_simp
    rw [show a + (Real.log (q n) / Real.log n - a) = Real.log (q n) / Real.log n by ring,
      Real.rpow_def_of_pos (by linarith), hc, Real.exp_log hq]

def H1 : Prop :=
  ∀ (r : ℕ) (h₁ : 1 ≤ r) (h₂ : r ≤ 20), ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop, ({E ∈ heightLE H | r ≤ E.rank}.ncard : ℝ) ≤ (H : ℝ) ^ ((21 - r) / 24 + ε)

def H2 : Prop :=
  ∀ (r : ℕ) (h₁ : 1 ≤ r) (h₂ : r ≤ 20), ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop, (H : ℝ) ^ ((21 - r) / 24 - ε) ≤ ({E ∈ heightLE H | r ≤ E.rank}.ncard : ℝ)

theorem main : H1 → H2 → type_of% @EllipticCurveRank.RatEllipticCurve.rank_height_count_asymptotic := by
  intro h1 h2 r h₁ h₂
  simpa using fr_two_sided (fun H : ℕ => ({E ∈ heightLE H | r ≤ E.rank}.ncard : ℝ)) ((21 - r) / 24) (h1 r h₁ h₂) (h2 r h₁ h₂)

end OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1
