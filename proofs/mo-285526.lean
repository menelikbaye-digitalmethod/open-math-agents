import OMAStatements.S_mo_285526
import Mathlib

namespace MO285526
open MvPolynomial

noncomputable abbrev q1 : MvPolynomial (Option (Fin 1)) ℝ :=
  C (1/100) - (X (some 0) - X none + C (1/2)) ^ 2
noncomputable abbrev q2 : MvPolynomial (Option (Fin 1)) ℝ := X none * (1 - X none)

def M0 : Set (ℝ × EuclideanSpace ℝ (Fin 1)) :=
  {p | (∀ q ∈ (∅ : Finset (MvPolynomial (Option (Fin 1)) ℝ)),
      eval (fun i => Option.elim i p.1 p.2) q = 0) ∧
    (∀ q ∈ ({q1, q2} : Finset (MvPolynomial (Option (Fin 1)) ℝ)),
      0 ≤ eval (fun i => Option.elim i p.1 p.2) q) ∧
    (∀ q ∈ (∅ : Finset (MvPolynomial (Option (Fin 1)) ℝ)),
      0 < eval (fun i => Option.elim i p.1 p.2) q)}

lemma mem_M0 (p : ℝ × EuclideanSpace ℝ (Fin 1)) :
    p ∈ M0 ↔ (0 ≤ 1/100 - (p.2 0 - p.1 + 1/2) ^ 2 ∧ 0 ≤ p.1 * (1 - p.1)) := by
  simp [M0, q1, q2]

lemma norm1 (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

lemma sub_M0 : ∀ p ∈ M0, p.1 ∈ Set.Icc (0 : ℝ) 1 := by
  intro p hp
  rw [mem_M0] at hp
  obtain ⟨h1, h2⟩ := hp
  constructor <;> nlinarith

lemma closed_M0 : IsClosed M0 := by
  have : M0 = {p : ℝ × EuclideanSpace ℝ (Fin 1) | 0 ≤ 1/100 - (p.2 0 - p.1 + 1/2) ^ 2} ∩
      {p | 0 ≤ p.1 * (1 - p.1)} := by
    ext p; rw [mem_M0]; rfl
  rw [this]
  apply IsClosed.inter
  · exact isClosed_le continuous_const (by fun_prop)
  · exact isClosed_le continuous_const (by fun_prop)

lemma cpt_M0 : IsCompact M0 := by
  apply (isCompact_Icc.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)).of_isClosed_subset
    closed_M0
  intro p hp
  have h01 := sub_M0 p hp
  rw [mem_M0] at hp
  refine ⟨h01, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm1, abs_le]
  obtain ⟨h1, h2⟩ := hp
  obtain ⟨ha, hb⟩ := h01
  constructor <;> nlinarith

lemma fin_M0 (T : Finset ℝ) (hT : (↑T : Set ℝ) ⊆ Set.Icc 0 1) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 1), ContinuousOn x (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (t, x t) ∈ M0) ∧ ∀ t ∈ T, (1/10 : ℝ) ≤ ‖x t‖ := by
  classical
  set S := insert (0 : ℝ) (T.filter (· < 1/2)) with hS
  have hne : S.Nonempty := Finset.insert_nonempty _ _
  set a := S.max' hne with ha
  have ha_lt : a < 1/2 := by
    rw [Finset.max'_lt_iff]
    intro y hy
    rw [hS, Finset.mem_insert, Finset.mem_filter] at hy
    rcases hy with rfl | ⟨_, hy⟩
    · norm_num
    · exact hy
  set c := (a + 1/2) / 2
  set ε := (1/2 - a) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  let g : ℝ → ℝ := fun t => max (-1) (min 1 ((t - c) / ε))
  let f : ℝ → ℝ := fun t => t - 1/2 + g t / 10
  have hg1 : ∀ t, -1 ≤ g t ∧ g t ≤ 1 := fun t =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  refine ⟨fun t => (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => f t), ?_, ?_, ?_⟩
  · apply Continuous.continuousOn
    apply (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
    apply continuous_pi
    intro _
    simp only [f, g]
    fun_prop
  · intro t ht
    rw [mem_M0]
    obtain ⟨h0, h1⟩ := ht
    obtain ⟨hl, hu⟩ := hg1 t
    simp only [EuclideanSpace.equiv, f]
    constructor
    · simp
      nlinarith
    · nlinarith
  · intro t htT
    rw [norm1]
    simp only [EuclideanSpace.equiv]
    simp only [f]
    have ht := hT htT
    obtain ⟨h0, h1⟩ := ht
    by_cases hlt : t < 1/2
    · have hta : t ≤ a := by
        apply Finset.le_max'
        rw [hS, Finset.mem_insert, Finset.mem_filter]
        exact Or.inr ⟨htT, hlt⟩
      have : g t = -1 := by
        simp only [g]
        apply max_eq_left
        apply min_le_of_right_le
        rw [div_le_iff₀ hε]
        simp only [c, ε]; linarith
      simp [this]
      rw [abs_of_neg (by linarith)]
      linarith
    · push_neg at hlt
      have : g t = 1 := by
        simp only [g]
        rw [min_eq_left]
        · norm_num
        rw [le_div_iff₀ hε]
        simp only [c, ε]; linarith
      simp [this]
      rw [abs_of_pos (by linarith)]
      linarith

lemma no_M0 (x : ℝ → EuclideanSpace ℝ (Fin 1)) (hc : ContinuousOn x (Set.Icc 0 1))
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t, x t) ∈ M0)
    (hn : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1/10 : ℝ) ≤ ‖x t‖) : False := by
  have hc0 : ContinuousOn (fun t => x t 0) (Set.Icc 0 1) := by
    have : Continuous fun v : EuclideanSpace ℝ (Fin 1) => v 0 := by fun_prop
    exact this.comp_continuousOn hc
  have e0 := (mem_M0 _).1 (hM 0 ⟨le_refl _, zero_le_one⟩)
  have e1 := (mem_M0 _).1 (hM 1 ⟨zero_le_one, le_refl _⟩)
  simp only at e0 e1
  have l0 : x 0 0 ≤ 0 := by nlinarith [e0.1]
  have l1 : 0 ≤ x 1 0 := by nlinarith [e1.1]
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc zero_le_one hc0 ⟨l0, l1⟩
  have := hn t ht
  rw [norm1] at this
  simp only at hzero
  rw [hzero] at this
  norm_num at this


theorem disproof : ¬ (type_of% @OMA.S_mo_285526.main) := by
  intro h
  obtain ⟨x, hc, hM, hn⟩ := h 1 ∅ {q1, q2} ∅ (1/10) sub_M0 cpt_M0 (by norm_num) fin_M0
  exact no_M0 x hc hM hn

end MO285526

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_285526.main) := MO285526.disproof
