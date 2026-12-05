import OMAStatements.S_mo_407582
import Mathlib
open OMA.S_mo_407582

theorem OMA.solution : type_of% @OMA.S_mo_407582.main := by
  intro A V _ _ D δ M G terms m hm N χ s₀ k hG hterms hχ leib mul nn zero tri lower diff bounded inside elliptic
  have wordBound (i : ℕ) (w : List ℕ) : ∀ t : ℤ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u,
      N i t (word D w u) ≤ C * N i (t + w.length) u := by
    induction w with
    | nil => intro t; exact ⟨1, by norm_num, by simp [word]⟩
    | cons d w ih =>
      intro t
      obtain ⟨a, ha, hab⟩ := diff i t d
      obtain ⟨b, hb, hbb⟩ := ih (t+1)
      refine ⟨a*b, mul_nonneg ha hb, fun u => ?_⟩
      have ht : t + 1 + (w.length : ℤ) = t + ((d::w).length : ℤ) := by simp <;> omega
      calc
        _ ≤ a * N i (t+1) (word D w u) := hab _
        _ ≤ a * (b * N i (t+1+w.length) u) := mul_le_mul_of_nonneg_left (hbb u) ha
        _ = _ := by rw [ht, mul_assoc]
  have comm (i : ℕ) (w : List ℕ) : ∀ t : ℤ, ∀ a ∈ G, ∃ E : V → V, ∃ C : ℝ, 0 ≤ C ∧
      (∀ u, word D w (M a u) = M a (word D w u) + E u) ∧
      (∀ u, N i t (E u) ≤ C * N i (t + ((w.length : ℤ)-1)) u) := by
    induction w with
    | nil =>
      intro t a ha
      refine ⟨fun _ => 0, 0, le_rfl, ?_, ?_⟩
      · simp [word]
      · simp [zero]
    | cons d w ih =>
      intro t a ha
      obtain ⟨E, b, hb, he, hbe⟩ := ih (t+1) a ha
      obtain ⟨c, hc, hcb⟩ := bounded i t (δ d a) (hG d a ha)
      obtain ⟨f, hf, hfb⟩ := wordBound i w t
      obtain ⟨g, hg, hgb⟩ := diff i t d
      refine ⟨fun u => M (δ d a) (word D w u) + D d (E u), c*f+g*b,
        add_nonneg (mul_nonneg hc hf) (mul_nonneg hg hb), ?_, ?_⟩
      · intro u
        simp only [word, he, map_add, leib, add_assoc]
      · intro u
        have heq : t + (((d :: w).length : ℤ)-1) = t + w.length := by simp <;> omega
        have heq' : t+1 + ((w.length : ℤ)-1) = t+w.length := by omega
        rw [heq, add_mul]
        apply (tri _ _ _ _).trans
        apply add_le_add
        · exact (hcb _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hfb _) hc)
        · exact (hgb _).trans (by rw [mul_assoc, ← heq']; exact mul_le_mul_of_nonneg_left (hbe _) hg)
  have op (i : ℕ) (t : ℤ) (a : A) (ha : a ∈ G) (l : List (A × List ℕ))
      (hl : ∀ p ∈ l, p.1 ∈ G ∧ p.2.length ≤ m) : ∃ E : V → V, ∃ C : ℝ, 0 ≤ C ∧
      (∀ u, operator D M l (M a u) = M a (operator D M l u) + E u) ∧
      (∀ u, N i t (E u) ≤ C * N i (t + (m : ℤ)-1) u) := by
    induction l with
    | nil =>
      exact ⟨fun _ => 0, 0, le_rfl, by simp [operator], by simp [zero]⟩
    | cons p l ih =>
      obtain ⟨hp, hw⟩ := hl p (by simp)
      obtain ⟨E, b, hb, he, hbe⟩ := ih (fun q hq => hl q (by simp [hq]))
      obtain ⟨F, c, hc, he', hcf⟩ := comm i p.2 t a ha
      obtain ⟨f, hf, hfb⟩ := bounded i t p.1 hp
      obtain ⟨g, hg, hgb⟩ := lower i (t + ((p.2.length : ℤ)-1)) (t + (m : ℤ)-1) (by omega)
      refine ⟨fun u => M p.1 (F u) + E u, f*(c*g)+b,
        add_nonneg (mul_nonneg hf (mul_nonneg hc hg)) hb, ?_, ?_⟩
      · intro u
        have hswap (v : V) : M p.1 (M a v) = M a (M p.1 v) := by
          rw [← mul, ← mul, mul_comm p.1 a]
        change M p.1 (word D p.2 (M a u)) + operator D M l (M a u) =
          M a (M p.1 (word D p.2 u) + operator D M l u) + (M p.1 (F u) + E u)
        rw [he, he', map_add (M p.1), hswap, map_add (M a)]
        abel
      · intro u
        rw [add_mul]
        apply (tri _ _ _ _).trans
        refine add_le_add ((hfb _).trans ?_) (hbe u)
        rw [mul_assoc, mul_assoc c]
        exact mul_le_mul_of_nonneg_left ((hcf u).trans (mul_le_mul_of_nonneg_left (hgb u) hc)) hf
  have step : ∀ i < k, ∀ s : ℤ, ∀ C : ℝ, 0 ≤ C → ∃ C' : ℝ, 0 ≤ C' ∧ ∀ u,
      C * (N i (s-m) (M (χ i) u) + N i (s-m) (operator D M terms (M (χ i) u))) ≤
        C' * (N i (s-1) u + N i (s-m) (operator D M terms u)) := by
    intro i hi s C hC
    let t : ℤ := s-m
    obtain ⟨E, b, hb, he, hbe⟩ := op i t (χ i) (hχ i hi) terms hterms
    obtain ⟨a, ha, hab⟩ := bounded i t (χ i) (hχ i hi)
    obtain ⟨c, hc, hcb⟩ := lower i t (s-1) (by dsimp [t]; omega)
    have ht : t + (m : ℤ)-1 = s-1 := by dsimp [t]; omega
    refine ⟨C*(a*c+b+a), mul_nonneg hC (by positivity), fun u => ?_⟩
    change C * (N i t (M (χ i) u) + N i t (operator D M terms (M (χ i) u))) ≤ _
    rw [he, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    have h1 := (hab u).trans (mul_le_mul_of_nonneg_left (hcb u) ha)
    have h2 := (tri i t _ _).trans (add_le_add (hab (operator D M terms u)) (hbe u))
    rw [ht] at h2
    have h3 := add_le_add h1 h2
    have h4 := mul_nonneg (by positivity : 0 ≤ a*c+b) (nn i t (operator D M terms u))
    have h5 := mul_nonneg ha (nn i (s-1) u)
    change _ ≤ (a*c+b+a) * (N i (s-1) u + N i t (operator D M terms u))
    nlinarith only [h3, h4, h5]
  refine ⟨step, ?_⟩
  have iter : ∀ j ≤ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ u, operator D M terms u = 0 →
      N j (s₀+j) u ≤ C * N 0 s₀ u := by
    intro j
    induction j with
    | zero => intro _; exact ⟨1, by norm_num, by simp⟩
    | succ j ih =>
      intro hj
      have hj' : j < k := by omega
      obtain ⟨a, ha, hab⟩ := ih (by omega)
      obtain ⟨b, hb, hbb⟩ := elliptic j hj' (s₀+(j+1 : ℕ))
      obtain ⟨c, hc, hcb⟩ := step j hj' (s₀+(j+1 : ℕ)) b hb
      refine ⟨c*a, mul_nonneg hc ha, fun u hu => ?_⟩
      have h := (inside j hj' _ u).trans ((hbb u).trans (hcb u))
      simp only [hu, zero, add_zero] at h
      have hs : s₀ + ((j+1 : ℕ) : ℤ) - 1 = s₀ + (j : ℤ) := by omega
      rw [hs] at h
      exact h.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hab u hu) hc)
  exact iter k le_rfl
