import OMAStatements.S_wp_strong_papadimitriou_ratajczak_conjecture
import Mathlib

namespace OMA.PRDisproof

open OMA.S_wp_strong_papadimitriou_ratajczak_conjecture
/-- The complete graph on four vertices. -/
abbrev K : SimpleGraph (Fin 4) := ⊤

lemma val12 (n : ℕ) (hn : 3 ≤ n) :
    ((0 : ZMod n) + 1).val = 1 ∧ ((0 : ZMod n) + 2).val = 2 := by
  constructor
  · rw [zero_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  · rw [zero_add, ZMod.val_two_eq_two_mod, Nat.mod_eq_of_lt (by omega)]

lemma turn0 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (p : V → ℂ)
    (d : Dart G) (h : faceConvex G p d) :
    0 ≤ turn (p d.1.1) (p d.1.2) (p (nextNbhd G p d.1.1 d.1.2)) := by
  obtain ⟨h3, -, ht⟩ := h
  have key := ht 0
  obtain ⟨hv1, hv2⟩ := val12 _ h3
  have e0 : faceVertex G p d 0 = d.1.1 := by
    unfold faceVertex; rw [ZMod.val_zero]; rfl
  have e1 : faceVertex G p d (0 + 1) = d.1.2 := by
    unfold faceVertex; rw [hv1]; rfl
  have e2 : faceVertex G p d (0 + 2) = nextNbhd G p d.1.1 d.1.2 := by
    unfold faceVertex; rw [hv2]; rfl
  rw [e0, e1, e2] at key
  exact key

lemma next_spec {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (p : V → ℂ)
    (u v : V) (h : (nbhd G v \ {u}).Nonempty) :
    nextNbhd G p u v ∈ nbhd G v \ {u} ∧
      ∀ w' ∈ nbhd G v \ {u}, cwDist p v u (nextNbhd G p u v) ≤ cwDist p v u w' := by
  unfold nextNbhd
  rw [dif_pos h]
  exact Classical.choose_spec
    (Finset.exists_min_image (nbhd G v \ {u}) (fun w => cwDist p v u w) h)

lemma mem_nb (u v x : Fin 4) : x ∈ nbhd K v \ {u} ↔ x ≠ v ∧ x ≠ u := by
  unfold nbhd
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_singleton, Finset.mem_univ,
    true_and, SimpleGraph.top_adj]
  exact ⟨fun h => ⟨fun e => h.1 e.symm, h.2⟩, fun h => ⟨fun e => h.1 e.symm, h.2⟩⟩

lemma cw_arith (α β ε : ℝ) (hne : α ≠ β)
    (ha : -Real.pi < α) (hb : -Real.pi < β) (he : ε ≤ Real.pi)
    (h1 : (if ε < α then α - ε else α - ε + 2 * Real.pi)
      ≤ (if β < α then α - β else α - β + 2 * Real.pi))
    (h2 : (if ε < β then β - ε else β - ε + 2 * Real.pi)
      ≤ (if α < β then β - α else β - α + 2 * Real.pi)) : False := by
  have hpi := Real.pi_pos
  rcases lt_or_gt_of_ne hne with h | h
  · split_ifs at h1 h2 <;> linarith
  · split_ifs at h1 h2 <;> linarith

lemma fin4 : ∀ a b c w w' : Fin 4, a ≠ c → b ≠ c → a ≠ b → w ≠ c → w ≠ a → w ≠ b →
    w' ≠ c → w' ≠ b → w' ≠ a → w = w' := by
  decide

lemma corner (p : Fin 4 → ℂ) (hc : ∀ d : Dart K, faceConvex K p d) (c a b : Fin 4)
    (hac : a ≠ c) (hbc : b ≠ c) (hab : a ≠ b)
    (harg : Complex.arg (p a - p c) ≠ Complex.arg (p b - p c)) :
    ((p a - p c) * (p b - p c)).im ≤ 0 := by
  have hma : b ∈ nbhd K c \ {a} := (mem_nb a c b).2 ⟨hbc, hab.symm⟩
  have hmb : a ∈ nbhd K c \ {b} := (mem_nb b c a).2 ⟨hac, hab⟩
  obtain ⟨hw, hwmin⟩ := next_spec K p a c ⟨b, hma⟩
  obtain ⟨hw', hwmin'⟩ := next_spec K p b c ⟨a, hmb⟩
  rw [mem_nb] at hw hw'
  have t1 : 0 ≤ turn (p a) (p c) (p (nextNbhd K p a c)) :=
    turn0 K p ⟨(a, c), (SimpleGraph.top_adj a c).2 hac⟩ (hc _)
  have t2 : 0 ≤ turn (p b) (p c) (p (nextNbhd K p b c)) :=
    turn0 K p ⟨(b, c), (SimpleGraph.top_adj b c).2 hbc⟩ (hc _)
  by_cases e1 : nextNbhd K p a c = b
  · rw [e1] at t1
    unfold turn at t1
    have e : (p c - p a) * (p b - p c) = -((p a - p c) * (p b - p c)) := by ring
    rw [e, Complex.neg_im] at t1
    linarith
  by_cases e2 : nextNbhd K p b c = a
  · rw [e2] at t2
    unfold turn at t2
    have e : (p c - p b) * (p a - p c) = -((p a - p c) * (p b - p c)) := by ring
    rw [e, Complex.neg_im] at t2
    linarith
  exfalso
  have heq : nextNbhd K p a c = nextNbhd K p b c :=
    fin4 a b c _ _ hac hbc hab hw.1 hw.2 e1 hw'.1 hw'.2 e2
  have m1 := hwmin b hma
  have m2 := hwmin' a hmb
  rw [← heq] at m2
  unfold cwDist angAt at m1 m2
  exact cw_arith _ _ _ harg (Complex.neg_pi_lt_arg _) (Complex.neg_pi_lt_arg _)
    (Complex.arg_le_pi _) m1 m2

lemma arg_cross (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) (h : Complex.arg x = Complex.arg y) :
    x.re * y.im - x.im * y.re = 0 := by
  have h1 := (Complex.arg_eq_arg_iff hx hy).1 h
  have h2 : ((‖y‖ / ‖x‖ : ℝ) : ℂ) * x = y := by
    push_cast
    exact h1
  rw [← h2]
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

lemma seg_left (a b : ℂ) : a ∈ seg a b :=
  ⟨0, ⟨le_refl _, zero_le_one⟩, by simp⟩

lemma col (a b c : ℂ) (hab : a ≠ b)
    (h : (b - a).re * (c - a).im - (b - a).im * (c - a).re = 0) :
    a ∈ seg b c ∨ c ∈ seg a b ∨ b ∈ seg a c := by
  have hX0 : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have hn0 : (b - a).re ^ 2 + (b - a).im ^ 2 ≠ 0 := by
    intro h0
    apply hX0
    apply Complex.ext
    · rw [Complex.zero_re]; nlinarith [sq_nonneg (b - a).re, sq_nonneg (b - a).im]
    · rw [Complex.zero_im]; nlinarith [sq_nonneg (b - a).re, sq_nonneg (b - a).im]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ((b - a).re * (c - a).re + (b - a).im * (c - a).im) /
      ((b - a).re ^ 2 + (b - a).im ^ 2) := ⟨_, rfl⟩
  rw [eq_div_iff hn0] at ht
  have hY : c - a = (t : ℂ) * (b - a) := by
    apply Complex.ext
    · rw [Complex.re_ofReal_mul]
      apply mul_right_cancel₀ hn0
      linear_combination (-(b - a).im) * h - (b - a).re * ht
    · rw [Complex.im_ofReal_mul]
      apply mul_right_cancel₀ hn0
      linear_combination (b - a).re * h - (b - a).im * ht
  rcases lt_or_ge t 0 with ht0 | ht0
  · left
    have hpos : 0 < 1 - t := by linarith
    refine ⟨1 / (1 - t), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_le_one hpos]; linarith
    · have hs : (1 / (1 - t)) * (1 - t) = 1 := by field_simp
      have hsC : ((1 / (1 - t) : ℝ) : ℂ) * (1 - (t : ℂ)) = 1 := by exact_mod_cast hs
      simp only [Complex.real_smul]
      push_cast at hsC ⊢
      linear_combination (b - a) * hsC - (1 / (1 - (t : ℂ))) * hY
  rcases le_or_gt t 1 with ht1 | ht1
  · right; left
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    simp only [Complex.real_smul]
    push_cast
    linear_combination hY
  · right; right
    have hpos : 0 < t := by linarith
    refine ⟨1 / t, ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_le_one hpos]; linarith
    · have hs : (1 / t) * t = 1 := by field_simp
      have hsC : ((1 / t : ℝ) : ℂ) * (t : ℂ) = 1 := by exact_mod_cast hs
      simp only [Complex.real_smul]
      push_cast at hsC ⊢
      linear_combination -(b - a) * hsC - (1 / (t : ℂ)) * hY

lemma tri_real (a b c d : ℝ) (h1 : 0 ≤ a * d + b * c)
    (h0 : 2 * a * b + (a * d + b * c) ≤ 0) (h2 : 2 * c * d + (a * d + b * c) ≤ 0) :
    a * d - b * c = 0 := by
  have k1 := mul_nonneg (by linarith : 0 ≤ -(2 * a * b) - (a * d + b * c))
    (by linarith : (0 : ℝ) ≤ -(2 * c * d))
  have k2 := mul_nonneg h1 (by linarith : 0 ≤ -(2 * c * d) - (a * d + b * c))
  have sq : (a * d - b * c) ^ 2 ≤ 0 := by nlinarith [k1, k2]
  exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm sq (sq_nonneg _))

lemma tri (u v w : ℂ)
    (h1 : ((u - v) * (w - v)).im ≤ 0) (h0 : ((v - u) * (w - u)).im ≤ 0)
    (h2 : ((u - w) * (v - w)).im ≤ 0) :
    (v - u).re * (w - u).im - (v - u).im * (w - u).re = 0 := by
  simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im] at h1 h0 h2 ⊢
  have := tri_real (v.re - u.re) (v.im - u.im) (w.re - v.re) (w.im - v.im)
    (by nlinarith) (by nlinarith) (by nlinarith)
  nlinarith

/-- A crossing-free drawing of the complete graph on four vertices. -/
noncomputable def P : Fin 4 → ℂ := ![0, 4, 4 * Complex.I, 1 + Complex.I]

lemma sep (a b c d : ℂ) (α β γ : ℝ)
    (ha : α * a.re + β * a.im ≤ γ) (hb : α * b.re + β * b.im ≤ γ)
    (hc : γ < α * c.re + β * c.im) (hd : γ < α * d.re + β * d.im) :
    Disjoint (seg a b) (seg c d) := by
  rw [Set.disjoint_left]
  rintro z ⟨t, ⟨ht0, ht1⟩, hz⟩ ⟨s, ⟨hs0, hs1⟩, hz'⟩
  have e1 : α * z.re + β * z.im
      = (1 - t) * (α * a.re + β * a.im) + t * (α * b.re + β * b.im) := by
    rw [hz]
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul]
    ring
  have e2 : α * z.re + β * z.im
      = (1 - s) * (α * c.re + β * c.im) + s * (α * d.re + β * d.im) := by
    rw [hz']
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul]
    ring
  have k1 := mul_le_mul_of_nonneg_left ha (sub_nonneg.2 ht1)
  have k2 := mul_le_mul_of_nonneg_left hb ht0
  have hm : γ < min (α * c.re + β * c.im) (α * d.re + β * d.im) := lt_min hc hd
  have k3 := mul_le_mul_of_nonneg_left
    (min_le_left (α * c.re + β * c.im) (α * d.re + β * d.im)) (sub_nonneg.2 hs1)
  have k4 := mul_le_mul_of_nonneg_left
    (min_le_right (α * c.re + β * c.im) (α * d.re + β * d.im)) hs0
  nlinarith

lemma planarK : planar K := by
  refine ⟨P, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [P, Complex.ext_iff] at h ⊢
  · intro a b c d hab hcd hac had hbc hbd
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first
      | (exfalso; simp at hab hcd hac had hbc hbd; done)
      | (refine sep _ _ _ _ 0 1 (1 / 2) ?_ ?_ ?_ ?_ <;> simp [P] <;> norm_num; done)
      | (refine sep _ _ _ _ 0 (-1) (-1 / 2) ?_ ?_ ?_ ?_ <;> simp [P] <;> norm_num; done)
      | (refine sep _ _ _ _ 1 0 (1 / 2) ?_ ?_ ?_ ?_ <;> simp [P] <;> norm_num; done)
      | (refine sep _ _ _ _ (-1) 0 (-1 / 2) ?_ ?_ ?_ ?_ <;> simp [P] <;> norm_num; done)
      | (refine sep _ _ _ _ 1 1 3 ?_ ?_ ?_ ?_ <;> simp [P] <;> norm_num; done)
      | (refine sep _ _ _ _ (-1) (-1) (-3) ?_ ?_ ?_ ?_ <;> simp [P] <;> norm_num; done)
  · intro a b c _ hca _ hnac _
    exact absurd ((SimpleGraph.top_adj a c).2 hca.symm) hnac

lemma kconn : kVertexConnected 3 K := by
  refine ⟨by simp, ?_⟩
  intro s hs
  obtain ⟨x, hx⟩ : ∃ x, x ∉ s := by
    by_contra h
    have h' : ∀ x, x ∈ s := fun x => by
      by_contra hx
      exact h ⟨x, hx⟩
    have e : s = Finset.univ := Finset.eq_univ_iff_forall.2 h'
    rw [e] at hs
    simp at hs
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, ⟨⟨x, by simp [hx]⟩⟩⟩
  intro u v
  by_cases huv : u = v
  · subst huv
    exact SimpleGraph.Reachable.refl _
  · apply SimpleGraph.Adj.reachable
    simpa using huv

end OMA.PRDisproof

open OMA.S_wp_strong_papadimitriou_ratajczak_conjecture OMA.PRDisproof in
theorem OMA.disproof :
    ¬ (type_of% @OMA.S_wp_strong_papadimitriou_ratajczak_conjecture.main) := by
  intro h
  obtain ⟨p, hpl, -, hc⟩ := h (Fin 4) K ⟨kconn, planarK⟩
  obtain ⟨hinj, hdisj, -⟩ := hpl
  have ns : ∀ a b c d : Fin 4, a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      p c ∉ seg (p a) (p b) := by
    intro a b c d hab hcd hac had hbc hbd hm
    exact Set.disjoint_left.1 (hdisj a b c d ((SimpleGraph.top_adj a b).2 hab)
      ((SimpleGraph.top_adj c d).2 hcd) hac had hbc hbd) hm (seg_left _ _)
  have n2 : p 2 ∉ seg (p 0) (p 1) :=
    ns 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have n0 : p 0 ∉ seg (p 1) (p 2) :=
    ns 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have n1 : p 1 ∉ seg (p 0) (p 2) :=
    ns 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hne : ∀ i j : Fin 4, i ≠ j → p i - p j ≠ 0 :=
    fun i j hij e => hij (hinj (sub_eq_zero.1 e))
  have hcross : (p 1 - p 0).re * (p 2 - p 0).im - (p 1 - p 0).im * (p 2 - p 0).re ≠ 0 := by
    intro h0
    rcases col (p 0) (p 1) (p 2) (fun e => (by decide : (0 : Fin 4) ≠ 1) (hinj e)) h0
      with h | h | h
    · exact n0 h
    · exact n2 h
    · exact n1 h
  apply hcross
  apply tri
  · apply corner p hc 1 0 2 (by decide) (by decide) (by decide)
    intro harg
    apply hcross
    have e := arg_cross _ _ (hne 0 1 (by decide)) (hne 2 1 (by decide)) harg
    simp only [Complex.sub_re, Complex.sub_im] at e ⊢
    nlinarith
  · apply corner p hc 0 1 2 (by decide) (by decide) (by decide)
    intro harg
    exact hcross (arg_cross _ _ (hne 1 0 (by decide)) (hne 2 0 (by decide)) harg)
  · apply corner p hc 2 0 1 (by decide) (by decide) (by decide)
    intro harg
    apply hcross
    have e := arg_cross _ _ (hne 0 2 (by decide)) (hne 1 2 (by decide)) harg
    simp only [Complex.sub_re, Complex.sub_im] at e ⊢
    nlinarith
