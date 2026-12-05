import OMAStatements.S_mo_333932
import Mathlib
open OMA.S_mo_333932

lemma relu_clip (A B w : ℝ) (h : A ≤ B) :
    relu (clip A B w) = clip (relu A) (relu B) w := by
  simp only [clip, relu, max_def, min_def]
  split_ifs <;> linarith

lemma affine_clip (a b lo hi z : ℝ) (h : lo ≤ hi) :
    ∃ A B : ℝ, A ≤ B ∧ a * clip lo hi z + b = clip A B (a * z + b) ∧
      min (relu (a * lo + b)) (relu (a * hi + b)) = relu A ∧
      max (relu (a * lo + b)) (relu (a * hi + b)) = relu B := by
  rcases le_total 0 a with ha | ha
  · have hm : a * lo + b ≤ a * hi + b := by nlinarith
    refine ⟨a * lo + b, a * hi + b, hm, ?_, ?_, ?_⟩
    · simp only [clip]
      rcases le_total z lo with h1 | h1 <;> rcases le_total z hi with h2 | h2 <;>
        simp only [max_def, min_def] <;> split_ifs <;> nlinarith
    · exact min_eq_left (max_le_max le_rfl hm)
    · exact max_eq_right (max_le_max le_rfl hm)
  · have hm : a * hi + b ≤ a * lo + b := by nlinarith
    refine ⟨a * hi + b, a * lo + b, hm, ?_, ?_, ?_⟩
    · simp only [clip]
      rcases le_total z lo with h1 | h1 <;> rcases le_total z hi with h2 | h2 <;>
        simp only [max_def, min_def] <;> split_ifs <;> nlinarith
    · exact min_eq_right (max_le_max le_rfl hm)
    · exact max_eq_left (max_le_max le_rfl hm)

lemma step_value (s : State) (p : ℝ × ℝ) (x : ℝ) (h : s.lo ≤ s.hi) :
    relu (p.1 * s.value x + p.2) = (s.step p).value x := by
  obtain ⟨A, B, hAB, e1, e2, e3⟩ := affine_clip p.1 p.2 s.lo s.hi (s.slope * x + s.bias) h
  simp only [State.value, State.step]
  rw [e1, relu_clip A B _ hAB, e2, e3]
  congr 1; ring

lemma gen (x : ℝ) : ∀ (layers : List (ℝ × ℝ)) (s : State) (y : ℝ), s.lo ≤ s.hi → y = s.value x →
    layers.foldl (fun y p => relu (p.1 * y + p.2)) y = (layers.foldl State.step s).value x := by
  intro layers
  induction layers with
  | nil => intro s y _ hy; simpa using hy
  | cons p rest ih =>
    intro s y hs hy
    simp only [List.foldl_cons]
    apply ih
    · simp only [State.step]; exact min_le_max
    · rw [hy]; exact step_value s p x hs

lemma arctan_two (t : ℝ) (ht : 0 < t) : Real.arctan (2 * t) < 2 * Real.arctan t := by
  rcases lt_or_ge t 1 with h1 | h1
  · have hlt : t * t < 1 := by nlinarith
    have e := Real.arctan_add hlt
    have : 2 * t < (t + t) / (1 - t * t) := by
      have h3 : 0 < t * t * t := by positivity
      rw [lt_div_iff₀ (by linarith)]; nlinarith
    calc Real.arctan (2 * t) < Real.arctan ((t + t) / (1 - t * t)) := Real.arctan_strictMono this
      _ = 2 * Real.arctan t := by rw [← e]; ring
  · have h2 : Real.pi / 4 ≤ Real.arctan t := by
      rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone h1
    have h3 := Real.arctan_lt_pi_div_two (2 * t)
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_333932.main := by
  refine ⟨?_, ?_⟩
  · intro l r x layers hl hr
    apply gen x layers (initial l r) x (by simp only [initial]; linarith)
    simp only [State.value, initial, clip]
    rw [one_mul, add_zero, min_eq_right hr, max_eq_right hl]
  · intro s hs
    unfold oneLayerMean
    have ht : 0 < 1 / s := by positivity
    have key := arctan_two (1 / s) ht
    have e : 2 / s = 2 * (1 / s) := by ring
    rw [e, zero_div, Real.arctan_zero, sub_zero]
    have hpi := Real.pi_pos
    have : (Real.arctan (2 * (1 / s)) - Real.arctan (1 / s)) < Real.arctan (1 / s) := by linarith
    have := div_lt_div_of_pos_right this hpi
    linarith
