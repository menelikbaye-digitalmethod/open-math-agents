import FormalConjectures.Wikipedia.CohenLenstraHeuristics
import Mathlib.Algebra.Group.Shrink
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Recombination of the odd and even discriminant asymptotics. -/

namespace OMA.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R1

open Filter CohenLenstraHeuristics
open scoped Classical


/-- The density of positive fundamental discriminants. -/
def H1 : Prop :=
  Tendsto (fun X : ℕ => ((realQuadRadicandsUpTo X).card : ℝ) / (X : ℝ)) atTop
    (nhds (3 / Real.pi ^ 2))

/-- The normalized count for odd fundamental discriminants. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ (G : Type) [CommGroup G] [Fintype G], IsPGroup p G →
      Tendsto (fun X : ℕ =>
        (((realQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G)).filter
          (fun d => d % 4 = 1)).card / (X : ℝ)) atTop
        (nhds ((2 / Real.pi ^ 2) * cohenLenstraWeight p 1 G))

/-- The normalized count for even fundamental discriminants. -/
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ (G : Type) [CommGroup G] [Fintype G], IsPGroup p G →
      Tendsto (fun X : ℕ =>
        (((realQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G)).filter
          (fun d => ¬ d % 4 = 1)).card / (X : ℝ)) atTop
        (nhds ((1 / Real.pi ^ 2) * cohenLenstraWeight p 1 G))

lemma combine : H1 → H2 → H3 →
    (type_of% @CohenLenstraHeuristics.cohen_lenstra_real_quadratic_p_sylow_conjecture.{0}) := by
  intro h1 h2 h3 p hpPrime hp G group finite hG
  have hc : (3 / Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  have hratio := ((h2 p hp G hG).add (h3 p hp G hG)).div h1 hc
  have hlimit :
      ((2 / Real.pi ^ 2) * cohenLenstraWeight p 1 G +
        (1 / Real.pi ^ 2) * cohenLenstraWeight p 1 G) / (3 / Real.pi ^ 2) =
        cohenLenstraWeight p 1 G := by
    have hsum : (2 / Real.pi ^ 2 : ℝ) + 1 / Real.pi ^ 2 = 3 / Real.pi ^ 2 := by ring
    rw [← add_mul, hsum, mul_comm, mul_div_cancel_right₀ _ hc]
  rw [hlimit] at hratio
  refine Filter.Tendsto.congr' ?_ hratio
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with X hX
  have hX' : (X : ℝ) ≠ 0 := by
    exact_mod_cast (show X ≠ 0 by omega)
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (realQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G))
    (fun d => d % 4 = 1)
  simp only [Pi.div_apply]
  rw [← add_div, div_div_div_cancel_right₀ hX', ← Nat.cast_add, hcard]

lemma transIso {p : ℕ} {A B : Type*} [CommGroup A] [CommGroup B] (f : A ≃* B)
      (d : ℤ) (h : HasQuadPSylowIso p A d) : HasQuadPSylowIso p B d := by
    obtain ⟨hs, hn, P, ⟨i⟩⟩ := h
    exact ⟨hs, hn, P, ⟨i.trans f⟩⟩

theorem main : H1 → H2 → H3 → type_of% @CohenLenstraHeuristics.cohen_lenstra_real_quadratic_p_sylow_conjecture :=
by
  intro h1 h2 h3 p hpPrime hp G instG instFin hG
  classical
  let T := Shrink.{0} G
  let e : T ≃* G := Shrink.mulEquiv
  let _ : Fintype T := Fintype.ofEquiv G e.symm.toEquiv
  have hm := combine h1 h2 h3 p hp T (hG.of_equiv e.symm)
  have he : HasQuadPSylowIso p T = HasQuadPSylowIso p G := by
    funext d
    exact propext ⟨transIso e d, transIso e.symm d⟩
  let ae : (T ≃* T) ≃ (G ≃* G) :=
    { toFun := fun f => (e.symm.trans f).trans e
      invFun := fun f => (e.trans f).trans e.symm
      left_inv := by intro f; ext x; simp
      right_inv := by intro f; ext x; simp }
  simpa only [he, cohenLenstraWeight, Nat.card_congr e.toEquiv, Nat.card_congr ae] using hm

end OMA.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R1
