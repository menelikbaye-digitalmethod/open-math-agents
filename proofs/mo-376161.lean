import OMAStatements.S_mo_376161

-- Problem: mo-376161 (statement written in this run, statements/mo-376161.lean)
-- Credit: @julianibarz

open Complex

lemma mo376161_exp_const {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f : X → ℂ} (hf : Continuous f) (h : ∀ x y, exp (f x) = exp (f y))
    (x y : X) : f x = f y :=
  isCoveringMap_exp.const_of_comp hf (fun x y => Subtype.ext (h x y)) x y

lemma mo376161_log_difference {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    {a b : ℂ} (ha : a ≠ 0) (h : ∀ t, a * exp (f t) = b * exp (g t))
    (x y : ℝ) : f x - g x = f y - g y := by
  apply mo376161_exp_const (f := fun t => f t - g t) (hf.sub hg) _ x y
  intro s t
  simp only [exp_sub]
  apply (div_eq_div_iff (exp_ne_zero _) (exp_ne_zero _)).2
  apply mul_left_cancel₀ ha
  calc
    a * (exp (f s) * exp (g t)) = (a * exp (f s)) * exp (g t) := by ring
    _ = (b * exp (g s)) * exp (g t) := by rw [h s]
    _ = (b * exp (g t)) * exp (g s) := by ring
    _ = a * (exp (f t) * exp (g s)) := by rw [← h t, mul_assoc]

lemma mo376161_normalized_log {γ : ℝ → ℂ} (hγ : Continuous γ)
    {w : ℂ} (hw : w ≠ 0) (h : ∀ s t, γ s - γ t ≠ w) :
    ∃ L : C(ℝ × ℝ, ℂ), (∀ t, L (t, t) = 0) ∧
      ∀ s t, w * exp (L (s, t)) = w - (γ s - γ t) := by
  let f : C(ℝ × ℝ, ℂ) := ⟨fun z => (w - (γ z.1 - γ z.2)) / w, by fun_prop⟩
  have fdiag (t : ℝ) : f (t, t) = 1 := by
    change (w - (γ t - γ t)) / w = 1
    simp [hw]
  have fne (z : ℝ × ℝ) : f z ∈ ({0}ᶜ : Set ℂ) := by
    change (w - (γ z.1 - γ z.2)) / w ≠ 0
    exact div_ne_zero (sub_ne_zero.mpr (h z.1 z.2).symm) hw
  obtain ⟨L, ⟨hL₀, hL⟩, _⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    f (a₀ := (0, 0)) (e₀ := 0) (by rw [exp_zero, fdiag]) fne
  have hLf (z : ℝ × ℝ) : exp (L z) = f z := congrFun hL z
  refine ⟨L, fun t => ?_, fun s t => ?_⟩
  -- The lift is zero along the whole diagonal because its exponential is constant there.
  · rw [← hL₀]
    exact mo376161_exp_const (f := fun t : ℝ => L (t, t)) (by fun_prop)
      (fun s t => by simp only [hLf, fdiag]) t 0
  · rw [hLf]
    change w * ((w - (γ s - γ t)) / w) = _
    rw [mul_comm w, div_mul_cancel₀ _ hw]

lemma mo376161_path_obstruction {γ : ℝ → ℂ} (hγ : Continuous γ)
    (h1 : ∀ s t, γ s - γ t ≠ 1) (hI : ∀ s t, γ s - γ t ≠ I)
    (p₀ p₁ q₀ q₁ : ℝ) (hp : γ p₁ = γ p₀ + (1 + I)) (hq : γ q₁ = γ q₀ + (1 - I)) :
    False := by
  obtain ⟨u, hud, hu⟩ := mo376161_normalized_log hγ one_ne_zero h1
  obtain ⟨v, hvd, hv⟩ := mo376161_normalized_log hγ I_ne_zero hI
  -- Moving either argument by a diagonal displacement identifies two exponentials
  -- up to a fixed factor, so the differences of the corresponding lifts are constant.
  have hD₁ : ∀ s t, u (p₁, s) - v (s, p₀) = u (p₁, t) - v (t, p₀) := by
    apply mo376161_log_difference (a := 1) (b := -I) (by fun_prop) (by fun_prop) one_ne_zero
    intro t
    linear_combination hu p₁ t + hv t p₀ - hp
  have hD₂ : ∀ s t, v (p₁, s) - u (s, p₀) = v (p₁, t) - u (t, p₀) := by
    apply mo376161_log_difference (a := I) (b := -1) (by fun_prop) (by fun_prop) I_ne_zero
    intro t
    linear_combination hv p₁ t + hu t p₀ - hp
  have hE₁ : ∀ s t, u (q₁, s) - v (q₀, s) = u (q₁, t) - v (q₀, t) := by
    apply mo376161_log_difference (a := 1) (b := I) (by fun_prop) (by fun_prop) one_ne_zero
    intro t
    linear_combination hu q₁ t - hv q₀ t - hq
  have hE₂ : ∀ s t, v (s, q₁) - u (s, q₀) = v (t, q₁) - u (t, q₀) := by
    apply mo376161_log_difference (a := I) (b := 1) (by fun_prop) (by fun_prop) I_ne_zero
    intro t
    linear_combination hv t q₁ - hu t q₀ + hq
  have hd₁ (t : ℝ) : u (p₁, t) - v (t, p₀) = u (p₁, p₀) := by
    simpa [hvd] using hD₁ t p₀
  have hd₂ (t : ℝ) : v (p₁, t) - u (t, p₀) = -u (p₁, p₀) := by
    have h := hd₁ p₁
    rw [hud] at h
    have h' := hD₂ t p₀
    rw [hud] at h'
    linear_combination h' - h
  have he₁ (t : ℝ) : u (q₁, t) - v (q₀, t) = u (q₁, q₀) := by
    simpa [hvd] using hE₁ t q₀
  have he₂ (t : ℝ) : v (t, q₁) - u (t, q₀) = -u (q₁, q₀) := by
    simpa [hvd] using hE₂ t q₁
  -- Evaluate v at (p₁, q₁) by moving the two arguments in either order.
  have h2 : 2 * u (p₁, p₀) = 2 * u (q₁, q₀) := by
    linear_combination hd₂ q₁ + he₁ p₀ - he₂ p₁ - hd₁ q₀
  have heq := mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
  have hexp := congrArg exp heq
  have him : I = -I := by
    linear_combination -hexp + hu p₁ p₀ - hu q₁ q₀ - hp + hq
  have := congrArg im him
  norm_num at this

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_376161.main) := by
  rintro ⟨A, _, hA, h1, hI, ⟨p', hp', p, hp, hpp⟩, ⟨q', hq', q, hq, hqq⟩⟩
  let points : Fin 4 → ℂ := ![p, p', q, q']
  have hpoints (i : Fin 4) : points i ∈ A := by
    fin_cases i <;> first | exact hp | exact hp' | exact hq | exact hq'
  obtain ⟨γ, t, hγ, ht⟩ := hA.exists_path_through_family' points hpoints
  have hval (i : Fin 4) : γ.extend (t i) = points i :=
    (γ.extend_extends' (t i)).trans (ht i)
  have hmem (x : ℝ) : γ.extend x ∈ A := by
    have hx : γ.extend x ∈ Set.range γ.extend := ⟨x, rfl⟩
    rw [Path.extend_range] at hx
    obtain ⟨t, ht⟩ := hx
    rw [← ht]
    exact hγ t
  have havoid {w : ℂ} (hw : A ∩ OMA.S_mo_376161.translateSet A w = ∅) (s t : ℝ) :
      γ.extend s - γ.extend t ≠ w := by
    intro he
    have hs : γ.extend s ∈ A ∩ OMA.S_mo_376161.translateSet A w :=
      ⟨hmem s, γ.extend t, hmem t, (add_comm _ _).trans (sub_eq_iff_eq_add.mp he).symm⟩
    simp [hw] at hs
  apply mo376161_path_obstruction γ.continuous_extend (havoid h1) (havoid hI)
    (t 0) (t 1) (t 2) (t 3)
  · rw [hval, hval]
    exact hpp.symm
  · rw [hval, hval]
    exact hqq.symm
