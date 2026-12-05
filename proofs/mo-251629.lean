import OMAStatements.S_mo_251629
import Mathlib

open OMA.S_mo_251629 Set

private noncomputable def phi (a b c d : ℝ) : ℝ :=
  -(4*a*b+4*c*d+(a+b)*(c+d))/(a+b+c+d) - (a+b+c+d)

private lemma lineProps (b c d : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ConvexOn ℝ (Ici 0) (fun x => phi x b c d) ∧
    StrictAntiOn (fun x => phi x b c d) (Ici 0) ∧
    ∀ t ∈ Ici 0, ContDiffWithinAt ℝ 2 (fun x => phi x b c d) (Ici 0) t := by
  let C := b+c+d
  let K := 4*b+c+d
  let D := 4*b^2+4*b*(c+d)+(c-d)^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  by_cases hzero : C = 0
  · dsimp [C] at hzero
    obtain rfl : b = 0 := by linarith
    obtain rfl : c = 0 := by linarith
    obtain rfl : d = 0 := by linarith
    simp only [phi, mul_zero, add_zero, neg_zero, zero_div, zero_sub]
    exact ⟨(concaveOn_id (𝕜 := ℝ) (convex_Ici 0)).neg,
      fun _ _ _ _ h => neg_lt_neg h, fun _ _ => by fun_prop⟩
  have hC : 0 < C := lt_of_le_of_ne (by dsimp [C]; positivity) (Ne.symm hzero)
  have rep (x : ℝ) (hx : 0 ≤ x) : phi x b c d = -K + D/(x+C) - (x+C) := by
    have hxC : x+C ≠ 0 := by linarith
    unfold phi
    rw [show x+b+c+d = x+C by dsimp [C]; ring]
    field_simp
    dsimp [D,K,C]
    ring
  refine ⟨⟨convex_Ici 0, ?_⟩, ?_, ?_⟩
  · intro x hx y hy a e ha he hae
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    change phi (a*x+e*y) b c d ≤ a*phi x b c d+e*phi y b c d
    have hz : 0 ≤ a*x+e*y := by positivity
    rw [rep _ hz, rep _ hx, rep _ hy]
    have h1 : 0 < x+C := by linarith
    have h2 : 0 < y+C := by linarith
    have h3 : 0 < a*x+e*y+C := by linarith
    have E : a*(-K+D/(x+C)-(x+C)) + e*(-K+D/(y+C)-(y+C)) -
        (-K+D/(a*x+e*y+C)-(a*x+e*y+C)) =
        D*a*e*(x-y)^2/((x+C)*(y+C)*(a*x+e*y+C)) := by
      field_simp
      have he' : e = 1-a := by linarith
      rw [he']
      ring
    have hh : 0 ≤ D*a*e*(x-y)^2/((x+C)*(y+C)*(a*x+e*y+C)) := by positivity
    linarith
  · intro x hx y hy hxy
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    change phi y b c d < phi x b c d
    rw [rep _ hx, rep _ hy]
    have hh := div_le_div_of_nonneg_left hD (by linarith : 0 < x+C)
      (by linarith : x+C ≤ y+C)
    linarith
  · intro t ht
    change 0 ≤ t at ht
    have hn : t+b+c+d ≠ 0 := by dsimp [C] at hC; linarith
    unfold phi
    fun_prop (disch := assumption)

private noncomputable def F (x : Fin 4 → ℝ) := phi (x 0) (x 1) (x 2) (x 3)

theorem OMA.solution : type_of% @OMA.S_mo_251629.main := by
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x hx t ht
    dsimp [F, phi]
    by_cases ht0 : t = 0
    · simp [ht0]
    rw [show t*x 0+t*x 1+t*x 2+t*x 3 = t*(x 0+x 1+x 2+x 3) by ring]
    rw [show 4*(t*x 0)*(t*x 1)+4*(t*x 2)*(t*x 3)+(t*x 0+t*x 1)*(t*x 2+t*x 3) =
      t^2*(4*x 0*x 1+4*x 2*x 3+(x 0+x 1)*(x 2+x 3)) by ring]
    simp [div_eq_mul_inv, mul_inv_rev, pow_two, ht0, mul_assoc, mul_left_comm, mul_comm]
    ring
  · intro x hx i
    have line : ∃ b c d : ℝ, 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
        (fun t => F (Function.update x i t)) = fun t => phi t b c d := by
      fin_cases i
      · exact ⟨x 1,x 2,x 3,hx 1,hx 2,hx 3,by funext t; simp [F, Function.update]⟩
      · refine ⟨x 0,x 2,x 3,hx 0,hx 2,hx 3,?_⟩
        funext t; simp [F, Function.update, phi]; ring
      · refine ⟨x 3,x 0,x 1,hx 3,hx 0,hx 1,?_⟩
        funext t; simp [F, Function.update, phi]; ring
      · refine ⟨x 2,x 0,x 1,hx 2,hx 0,hx 1,?_⟩
        funext t; simp [F, Function.update, phi]; ring
    obtain ⟨b,c,d,hb,hc,hd,he⟩ := line
    dsimp only
    rw [he]
    exact lineProps b c d hb hc hd
  · intro h
    let x : Fin 4 → ℝ := ![2,2,0,0]
    let y : Fin 4 → ℝ := ![0,0,2,2]
    have hx : x ∈ orthant := by intro i; fin_cases i <;> norm_num [x]
    have hy : y ∈ orthant := by intro i; fin_cases i <;> norm_num [y]
    have hmid := (quasiconvexOn_iff_le_max.mp h).2
    have hh := @hmid _ hx _ hy (1/2:ℝ) (1/2:ℝ) (by norm_num) (by norm_num) (by norm_num)
    change phi (1/2*2+1/2*0) (1/2*2+1/2*0) (1/2*0+1/2*2) (1/2*0+1/2*2) ≤
      max (phi 2 2 0 0) (phi 0 0 2 2) at hh
    norm_num [phi] at hh
