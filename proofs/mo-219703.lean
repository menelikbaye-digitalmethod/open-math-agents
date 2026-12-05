import OMAStatements.S_mo_219703

open Finset
open scoped BigOperators

namespace LiftedBoxOptimization

noncomputable section

theorem energy_nonnegative {V E : Type*} (G : EdgeData V E) (x : V → ℝ) :
    0 ≤ energy G x := sum_nonneg fun e he => mul_nonneg (G.nonnegative e he) (sq_nonneg _)

theorem energy_convex_segment {V E : Type*} (G : EdgeData V E) (x y : V → ℝ) (a : ℝ)
    (a0 : 0 ≤ a) (a1 : a ≤ 1) :
    energy G (fun i => a*x i+(1-a)*y i) ≤ a*energy G x+(1-a)*energy G y := by
  unfold energy
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro e he
  let d := x (G.leftEndpoint e)-x (G.rightEndpoint e)
  let f := y (G.leftEndpoint e)-y (G.rightEndpoint e)
  have expr :
      (a*x (G.leftEndpoint e)+(1-a)*y (G.leftEndpoint e)-(a*x (G.rightEndpoint e)+(1-a)*y (G.rightEndpoint e))) =
        a*d+(1-a)*f := by dsimp [d,f]; ring
  rw [expr]
  change G.weight e * (a*d+(1-a)*f)^2 ≤
    a*(G.weight e*d^2)+(1-a)*(G.weight e*f^2)
  have eq :
      a*(G.weight e*d^2)+(1-a)*(G.weight e*f^2) -
        G.weight e * (a*d+(1-a)*f)^2 =
      G.weight e * (a*(1-a)*(d-f)^2) := by ring
  linarith [eq, mul_nonneg (G.nonnegative e he)
    (mul_nonneg (mul_nonneg a0 (sub_nonneg.mpr a1)) (sq_nonneg (d-f)))]

theorem rounding_one {V E : Type*} [DecidableEq V] (G : EdgeData V E)
    (x : V → ℝ) (hx : inBox x) (v : V) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ inBox (Function.update x v s) ∧
      energy G x ≤ energy G (Function.update x v s) := by
  let a := (1+x v)/2
  have bounds := abs_le.mp (hx v)
  have a0 : 0 ≤ a := by dsimp [a]; linarith [bounds.1]
  have a1 : a ≤ 1 := by dsimp [a]; linarith [bounds.2]
  let plus := Function.update x v 1
  let minus := Function.update x v (-1)
  have split : (fun i => a*plus i+(1-a)*minus i) = x := by
    funext i
    by_cases hi : i=v
    · subst i
      simp [plus, minus, a]
      ring
    · simp [plus, minus, Function.update_of_ne hi]
      ring
  have h := energy_convex_segment G plus minus a a0 a1
  rw [split] at h
  have feasible (s : ℝ) (hs : |s| ≤ 1) : inBox (Function.update x v s) := by
    intro i
    by_cases hi : i=v
    · simpa [hi] using hs
    · simpa [Function.update_of_ne hi] using hx i
  if cmp : energy G minus ≤ energy G plus then
    refine ⟨1, Or.inl rfl, feasible 1 (by simp), h.trans ?_⟩
    linarith [mul_le_mul_of_nonneg_left cmp (sub_nonneg.mpr a1)]
  else
    refine ⟨-1, Or.inr rfl, feasible (-1) (by simp), h.trans ?_⟩
    linarith [mul_le_mul_of_nonneg_left (le_of_not_ge cmp) a0]

theorem round_box {V E : Type*} [DecidableEq V] [Fintype V] (G : EdgeData V E)
    (x : V → ℝ) (hx : inBox x) :
    ∃ b : V → Bool, energy G x ≤ energy G (sign b) := by
  have roundSet : ∀ A : Finset V, ∀ (x : V → ℝ), inBox x →
      ∃ y : V → ℝ, inBox y ∧ energy G x ≤ energy G y ∧
        ∀ i ∈ A, y i = 1 ∨ y i = -1 := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      exact fun x box => ⟨x, box, le_rfl, by simp⟩
    | @insert v A hv ih =>
      intro x box
      obtain ⟨y, hy, e, old⟩ := ih x box
      obtain ⟨s, hs, feas, improve⟩ := rounding_one G y hy v
      refine ⟨Function.update y v s, feas, e.trans improve, ?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simpa using hs
      · have hiv : i ≠ v := fun eq => hv (eq ▸ hi)
        rw [Function.update_of_ne hiv]
        exact old i hi
  obtain ⟨y, _, le, signs⟩ := roundSet univ x hx
  let b := fun i => decide (y i = 1)
  have id : sign b = y := by
    funext i
    obtain pos | neg := signs i (mem_univ i)
    · simp [sign,b,pos]
    · norm_num [sign,b,neg]
  exact ⟨b, by simpa only [id] using le⟩

theorem sign_energy {V E : Type*} (G : EdgeData V E) (b : V → Bool) :
    energy G (sign b) = 4 * cut G b := by
  unfold energy cut
  rw [mul_sum]
  apply sum_congr rfl
  intro e he
  cases ha : b (G.leftEndpoint e) <;> cases hb : b (G.rightEndpoint e) <;>
    norm_num [sign, ha, hb] <;> ring

theorem log_threshold {V E : Type*} [DecidableEq V] [Fintype V]
    (G : EdgeData V E) (k : ℝ) (hk : 0 ≤ k) :
    (∃ x, inBox x ∧ Real.log (1+4*k) ≤ objective G x) ↔ ∃ b, k ≤ cut G b := by
  have positive : 0 < 1 + 4*k := by positivity
  constructor
  · rintro ⟨x,hx,threshold⟩
    obtain ⟨b,hb⟩ := round_box G x hx
    rw [objective, Real.log_le_log_iff positive (by linarith [energy_nonnegative G x])] at threshold
    rw [sign_energy] at hb
    exact ⟨b, by linarith⟩
  · rintro ⟨b,hb⟩
    refine ⟨sign b, fun i => by cases hi : b i <;> simp [sign, hi], ?_⟩
    unfold objective
    rw [sign_energy]
    exact Real.log_le_log positive (by linarith)


end

end LiftedBoxOptimization

open Finset Matrix
open scoped BigOperators

namespace LiftedBoxOptimization

noncomputable section

theorem incidence_sum {V E : Type*} [DecidableEq V] [Fintype V] (G : EdgeData V E)
    (x : V → ℝ) (e : E) :
    (∑ i, x i * incidence G e i) = x (G.leftEndpoint e) - x (G.rightEndpoint e) := by
  simp [incidence, mul_sub, mul_ite, Finset.sum_sub_distrib]

theorem laplacian_quadratic {V E : Type*} [DecidableEq V] [Fintype V]
    (G : EdgeData V E) (x : V → ℝ) :
    quadratic (laplacian G) x = energy G x := by
  let term (i j : V) (e : E) := x i * (G.weight e * incidence G e i * incidence G e j) * x j
  calc
    _ = ∑ i, ∑ j, ∑ e ∈ G.edges, term i j e := by
      simp [quadratic, laplacian, term, mul_sum, sum_mul]
    _ = ∑ i, ∑ e ∈ G.edges, ∑ j, term i j e := by
      exact sum_congr rfl fun i _ => sum_comm
    _ = ∑ e ∈ G.edges, ∑ i, ∑ j, term i j e := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro e _
      have expand :
          (∑ i, ∑ j, term i j e) =
          (G.weight e * (∑ i, x i*incidence G e i)) * (∑ j, x j*incidence G e j) := by
        calc
          _ = ∑ i, (G.weight e * (x i*incidence G e i)) * (∑ j, x j*incidence G e j) := by
            apply sum_congr rfl
            intro i _
            rw [mul_sum]
            apply sum_congr rfl
            intro j _
            dsimp [term]
            ring
          _ = _ := by rw [← sum_mul, ← mul_sum]
      rw [expand, incidence_sum, pow_two]
      ring

theorem laplacian_psd {V E : Type*} [DecidableEq V] [Fintype V] (G : EdgeData V E) :
    (laplacian G).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, laplacian]
    apply sum_congr rfl
    intro e _
    ring
  · intro x
    simpa [dotProduct, Matrix.mulVec, quadratic, Finset.mul_sum, mul_assoc] using
      show 0 ≤ quadratic (laplacian G) x from (laplacian_quadratic G x).symm ▸ energy_nonnegative G x

theorem rank_one_energy {V E : Type*} (G : EdgeData V E) (x : V → ℝ) :
    liftedEnergy G (fun i j => x i * x j) = energy G x := by
  apply sum_congr rfl
  intro e _
  ring

theorem triangle_certificate :
    triangleCertificate.PosSemidef ∧ (∀ i, triangleCertificate i i = 1) ∧
    liftedEnergy triangle triangleCertificate = 9 := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_, fun i => by simp [triangleCertificate], ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, triangleCertificate, eq_comm]
  · intro x
    have eq : (star x ⬝ᵥ (triangleCertificate *ᵥ x)) =
      ((x 0-x 1)^2+(x 0-x 2)^2+(x 1-x 2)^2)/2 := by
      norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_three, triangleCertificate,
        h02, h12, Ne.symm h02, Ne.symm h12]
      ring
    rw [eq]
    positivity
  · norm_num [liftedEnergy, triangle, triangleCertificate, Fin.sum_univ_three, Fin.add_def,
      h02, Ne.symm h02]

theorem triangle_cut_bound (b : Fin 3 → Bool) : cut triangle b ≤ 2 := by
  have h0 : (0:Fin 3)+1 = 1 := by decide
  have h1 : (1:Fin 3)+1 = 2 := by decide
  have h2 : (2:Fin 3)+1 = 0 := by decide
  simp only [cut, triangle, Fin.sum_univ_three, id_eq, h0, h1, h2]
  cases a : b 0 <;> cases e : b 1 <;> cases f : b 2 <;> norm_num [a,e,f]

theorem triangle_box_gap :
    (∀ x, inBox x → energy triangle x ≤ 8) ∧
    (∃ x, inBox x ∧ energy triangle x = 8) := by
  constructor
  · intro x h
    obtain ⟨b,hb⟩ := round_box triangle x h
    rw [sign_energy] at hb
    linarith [triangle_cut_bound b]
  · let b : Fin 3 → Bool := fun i => decide (i=0)
    refine ⟨sign b, fun i => by cases hi : b i <;> simp [sign, hi], ?_⟩
    rw [sign_energy]
    have h : (2 : Fin 3) ≠ 0 := by decide
    norm_num [cut, triangle, b, Fin.sum_univ_three, Fin.add_def, h]


end

end LiftedBoxOptimization

open Finset Matrix

namespace LiftedBoxOptimization

noncomputable section

theorem coordinate_value {V : Type*} [DecidableEq V] [Fintype V] (i : V) (x : V → ℝ) :
    quadratic (coordinateMatrix i) x = (x i)^2 := by
  unfold quadratic
  have row (j : V) :
      (∑ k, x j * coordinateMatrix i j k * x k) = if j=i then (x i)^2 else 0 := by
    by_cases hj : j=i
    · subst j
      simp [coordinateMatrix, mul_ite, ite_mul]
      ring
    · simp [coordinateMatrix, hj]
  simp_rw [row]
  simp

theorem coordinate_psd {V : Type*} [DecidableEq V] [Fintype V] (i : V) :
    (coordinateMatrix i).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext j k
    simp only [Matrix.conjTranspose_apply, star_trivial, coordinateMatrix, and_comm]
  · intro x
    have h : 0 ≤ quadratic (coordinateMatrix i) x := by rw [coordinate_value]; positivity
    simpa [dotProduct, Matrix.mulVec, quadratic, Finset.mul_sum, mul_assoc] using h

theorem source_reduction {V E : Type*} [DecidableEq V] [Fintype V] (G : EdgeData V E) (k : ℝ)
    (hk : 0 ≤ k) :
    (laplacian G).PosSemidef ∧
    (∀ i : V, (coordinateMatrix i).PosSemidef) ∧
    ((∃ x : V → ℝ, (∀ i, quadratic (coordinateMatrix i) x ≤ 1) ∧
        Real.log (1+4*k) ≤ oneTerm (0 : Matrix V V ℝ) x - oneTerm (laplacian G) x) ↔
      ∃ b, k ≤ cut G b) := by
  refine ⟨laplacian_psd G, coordinate_psd, ?_⟩
  have zero (x : V → ℝ) : quadratic (0 : Matrix V V ℝ) x = 0 := by simp [quadratic]
  simp_rw [coordinate_value, sq_le_one_iff_abs_le_one, oneTerm, Real.log_exp, zero,
    add_zero, Real.log_one, neg_zero, laplacian_quadratic, zero_sub, neg_neg]
  exact log_threshold G k hk


end

end LiftedBoxOptimization

open LiftedBoxOptimization in
theorem OMA.solution : type_of% @OMA.S_mo_219703.main :=
  ⟨fun _ _ _ _ => source_reduction, fun _ _ => rank_one_energy,
    triangle_certificate, triangle_box_gap⟩
