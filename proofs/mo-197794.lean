import OMAStatements.S_mo_197794
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_197794.main := by
  intro R hR
  let b : ℝ := 2 * R + 3
  let m : ℝ := R + 2
  let f : ℝ → ℝ := fun x => ((x - 1) * (x - b)) ^ 2
  let D := Set.Ioi (0 : ℝ)
  have h1 : (1 : ℝ) ∈ D := by norm_num [D]
  have hb : b ∈ D := by change 0 < b; dsimp [b]; linarith
  have hm : m ∈ D := by change 0 < m; dsimp [m]; linarith
  have hmid : (1/2 : ℝ) • (1 : ℝ) + (1/2 : ℝ) • b = m := by
    simp only [smul_eq_mul, b, m]; ring
  have f1 : f 1 = 0 := by simp [f]
  have fb : f b = 0 := by simp [f]
  have fn (x : ℝ) : 0 ≤ f x := sq_nonneg _
  have mins (x : ℝ) : IsMinOn f D x ↔ x = 1 ∨ x = b := by
    constructor
    · intro h
      have hh : f x ≤ f 1 := h h1
      have hz : f x = 0 := le_antisymm (f1 ▸ hh) (fn x)
      change ((x - 1) * (x - b)) ^ 2 = 0 at hz
      rw [pow_two, mul_eq_zero, or_self] at hz
      rcases mul_eq_zero.mp hz with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (sub_eq_zero.mp h)
    · rintro (rfl | rfl) y hy
      · change f 1 ≤ f y
        simpa only [f1] using fn y
      · change f b ≤ f y
        simpa only [fb] using fn y
  have far (y : ℝ) (hy : IsMinOn f D y) : R < |m - y| := by
    rcases (mins y).mp hy with h | h
    · rw [h, abs_of_pos (by dsimp [m]; linarith)]; dsimp [m]; linarith
    · rw [h, abs_of_neg (by dsimp [m, b]; linarith)]; dsimp [m, b]; linarith
  have midpoint (g : ℝ → ℝ) (hg : ConvexOn ℝ D g) :
      g m ≤ (1/2 : ℝ) * g 1 + (1/2 : ℝ) * g b := by
    have hc : g ((1/2 : ℝ) • (1 : ℝ) + (1/2 : ℝ) • b) ≤ (1/2 : ℝ) • g 1 + (1/2 : ℝ) • g b :=
      hg.2 h1 hb (by norm_num) (by norm_num) (by norm_num)
    rw [hmid] at hc
    exact hc
  refine ⟨fun x => Real.exp (-f x), ?_, fun x => Real.exp_pos _, ?_⟩
  · dsimp [f]; fun_prop
  simp only [Real.log_exp, neg_neg]
  refine ⟨⟨1, (mins 1).2 (Or.inl rfl), h1⟩, ?_, ?_⟩
  · rintro ⟨g, hg, he⟩
    have hg1 := (he 1 h1).2 ((mins 1).2 (Or.inl rfl))
    have hgb := (he b hb).2 ((mins b).2 (Or.inr rfl))
    have heq : g b = g 1 := le_antisymm (hgb h1) (hg1 hb)
    have hc := midpoint g hg
    rw [heq] at hc
    have hle : g m ≤ g 1 := by linarith
    have hgm : IsMinOn g D m := fun _ hy => hle.trans (hg1 hy)
    have hf := far m ((he m hm).1 hgm)
    exact (not_lt_of_ge hR.le) (by simpa only [sub_self, abs_zero] using hf)
  · let P := fun h : ℝ → ℝ => ConvexOn ℝ D h ∧ ∀ x ∈ D, h x ≤ f x
    let S := fun x : ℝ => {v : ℝ | ∃ h, P h ∧ v = h x}
    let g := fun x => sSup (S x)
    have h0 : P (fun _ => 0) := ⟨convexOn_const _ (convex_Ioi _), fun x _ => fn x⟩
    have ne (x) : (S x).Nonempty := ⟨0, _, h0, rfl⟩
    have ub (x) (hx : x ∈ D) : ∀ v ∈ S x, v ≤ f x := by
      rintro _ ⟨h, hp, rfl⟩; exact hp.2 x hx
    have dom (h) (hp : P h) (x) (hx : x ∈ D) : h x ≤ g x := le_csSup ⟨f x, ub x hx⟩ (show h x ∈ S x from ⟨h, hp, rfl⟩)
    have minor (x) (hx : x ∈ D) : g x ≤ f x := csSup_le (ne x) (ub x hx)
    have hg : ConvexOn ℝ D g := by
      refine ⟨convex_Ioi _, ?_⟩
      intro x hx y hy a c ha hc hs
      apply csSup_le (ne _)
      rintro _ ⟨h, hp, rfl⟩
      exact (hp.1.2 hx hy ha hc hs).trans (add_le_add (mul_le_mul_of_nonneg_left (dom h hp x hx) ha) (mul_le_mul_of_nonneg_left (dom h hp y hy) hc))
    refine ⟨g, hg, minor, fun h hh hl => dom h ⟨hh, hl⟩, m, hm, ?_, fun y _ => far y⟩
    have hc := midpoint g hg
    have hl := minor 1 h1
    have hr := minor b hb
    rw [f1] at hl
    rw [fb] at hr
    intro y hy
    have hn := dom _ h0 y hy
    change 0 ≤ g y at hn
    change g m ≤ g y
    linarith
