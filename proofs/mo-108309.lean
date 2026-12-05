import OMAStatements.S_mo_108309
import Mathlib

open OMA.S_mo_108309

namespace OMA.P_mo_108309

lemma increment_le {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hb : 0 < b) :
    f (t + b + a) - f (t + b) ≤ f (t + a) - f t := by
  let p := a / (a + b)
  let q := b / (a + b)
  have hpos : 0 < a + b := by positivity
  have hp : 0 ≤ p := div_nonneg ha.le hpos.le
  have hq : 0 ≤ q := div_nonneg hb.le hpos.le
  have hsum : p + q = 1 := by
    dsimp [p, q]
    rw [← add_div, div_self hpos.ne']
  have hleft : p * t + q * (t + b + a) = t + b := by
    dsimp [p, q]
    field_simp
    ring
  have hright : q * t + p * (t + b + a) = t + a := by
    dsimp [p, q]
    field_simp
    ring
  have ht' : t ∈ Set.Ici (0 : ℝ) := ht
  have hend : t + b + a ∈ Set.Ici (0 : ℝ) := by
    change 0 ≤ t + b + a
    positivity
  have h₁ := hf.2 ht' hend hp hq hsum
  have h₂ := hf.2 ht' hend hq hp (by linarith)
  simp only [smul_eq_mul, hleft, hright] at h₁ h₂
  have heq : (p * f t + q * f (t + b + a)) + (q * f t + p * f (t + b + a)) =
      f t + f (t + b + a) := by
    calc
      _ = (p + q) * (f t + f (t + b + a)) := by ring
      _ = _ := by rw [hsum, one_mul]
  linarith [add_le_add h₁ h₂]

lemma weighted {f : ℝ → ℝ} (h₀ : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hm : MonotoneOn f (Set.Ici 0)) (hc : ConcaveOn ℝ (Set.Ici 0) f)
    {m : ℕ} {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (w : ℕ × ℕ → ℝ)
    (hw : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m, 0 ≤ w p)
    (hs : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m, w p.swap = w p) :
    0 ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, w p * summand f x a b p := by
  let inc (t : ℝ) := f (t + a) - f t
  have hswap :
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, w p * (inc (x + p.1) * f (x + p.2 + b))) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, w p * (inc (x + p.2) * f (x + p.1 + b)) := by
    calc
      _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, w p.swap * (inc (x + p.2) * f (x + p.1 + b)) :=
        Finset.Nat.sum_antidiagonal_swap.symm
      _ = _ := Finset.sum_congr rfl fun p hp => by rw [hs p hp]
  calc
    0 ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        w p * (inc (x + p.2) * f (x + p.1 + b) - f (x + p.1) * inc (x + p.2 + b)) := by
      apply Finset.sum_nonneg
      intro p hp
      apply mul_nonneg (hw p hp)
      apply sub_nonneg.mpr
      have hfirst : 0 ≤ x + (p.1 : ℝ) := by positivity
      have hsecond : 0 ≤ x + (p.2 : ℝ) := by positivity
      have hi : 0 ≤ inc (x + p.2) := by
        apply sub_nonneg.mpr
        exact hm hsecond (by change 0 ≤ x + (p.2 : ℝ) + a; positivity) (by linarith)
      have hfb : f (x + p.1) ≤ f (x + p.1 + b) :=
        hm hfirst (by change 0 ≤ x + (p.1 : ℝ) + b; positivity) (by linarith)
      calc
        _ ≤ f (x + p.1) * inc (x + p.2) :=
          mul_le_mul_of_nonneg_left (increment_le hc hsecond ha hb) (h₀ _ hfirst)
        _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hfb hi
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, w p * summand f x a b p := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← hswap, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro p _
      simp only [inc, summand]
      ring

end OMA.P_mo_108309

open OMA.P_mo_108309

theorem OMA.solution : type_of% @OMA.S_mo_108309.main := by
  intro f _ h₀ hm hc m x a b _ hx ha hb
  constructor
  · simpa only [one_mul] using weighted h₀ hm hc (m := m) hx ha hb (fun _ => 1)
      (fun _ _ => zero_le_one) (fun _ _ => rfl)
  · apply weighted h₀ hm hc hx ha hb
    · intro p _
      positivity
    · intro p hp
      have h : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      change (m.choose p.2 : ℝ) = (m.choose p.1 : ℝ)
      rw [show p.2 = m - p.1 by omega, Nat.choose_symm (by omega)]
