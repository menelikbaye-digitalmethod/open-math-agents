import OMAStatements.S_mo_76711

open OMA.S_mo_76711
open scoped BigOperators

theorem pushSum {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (q : X → Y) (v : X → ℝ) (g : Y → ℝ) :
    (∑ a, (∑ x, if q x = a then v x else 0) * g a) = ∑ x, v x * g (q x) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [ite_mul, Finset.sum_ite_eq]

theorem pushDoubleSum {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (q : X → Y) (w : X → X → ℝ) (g : Y → Y → ℝ) :
    (∑ a, ∑ b, contraction q w a b * g a b) =
      ∑ x, ∑ y, w x y * g (q x) (q y) := by
  rw [Finset.sum_comm]
  calc
    (∑ b, ∑ a, contraction q w a b * g a b) =
        ∑ b, ∑ x, (∑ y, if q y = b then w x y else 0) * g (q x) b := by
      apply Finset.sum_congr rfl
      intro b _
      exact pushSum q (fun x => ∑ y, if q y = b then w x y else 0) (fun a => g a b)
    _ = ∑ x, ∑ b, (∑ y, if q y = b then w x y else 0) * g (q x) b := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      exact pushSum q (w x) (g (q x))

theorem OMA.solution : type_of% @OMA.S_mo_76711.main := by
  intro X Y instX instY instEq q w hw _ hdeg hne
  have hforms (f : Y → ℝ) :
      energy (contraction q w) f = energy w (f ∘ q) ∧
      mass (contraction q w) f = mass w (f ∘ q) ∧
      meanNumerator (contraction q w) f = meanNumerator w (f ∘ q) := by
    constructor
    · exact pushDoubleSum q w (fun a b => (f a - f b)^2 / 2)
    constructor
    · simpa only [mass, degree, Finset.sum_mul, Function.comp_apply] using
        pushDoubleSum q w (fun a _ => f a ^ 2)
    · simpa only [meanNumerator, degree, Finset.sum_mul, Function.comp_apply] using
        pushDoubleSum q w (fun a _ => f a)
  refine ⟨hforms, ?_⟩
  have hlow : BddBelow (quotientValues w) := by
    refine ⟨0, ?_⟩
    rintro r ⟨f, _, hmass, rfl⟩
    apply div_nonneg _ hmass.le
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (hw a b) (by positivity)
  obtain ⟨a,b,hab⟩ := hne
  let D := degree (contraction q w)
  let f : Y → ℝ := fun y =>
    (if y = a then 1 else 0) - (if y = b then D a / D b else 0)
  have hDa : 0 < D a := hdeg a
  have hDb : 0 < D b := hdeg b
  have hmean : meanNumerator (contraction q w) f = 0 := by
    change (∑ y, D y * f y) = 0
    simp only [f, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
    field_simp <;> ring
  have hmass : 0 < mass (contraction q w) f := by
    change 0 < ∑ y, D y * f y ^ 2
    have ha : 0 < D a * f a ^ 2 := by simpa [f, hab] using hDa
    exact ha.trans_le (Finset.single_le_sum (fun y _ =>
      mul_nonneg (hdeg y).le (sq_nonneg _)) (Finset.mem_univ a))
  unfold algebraicConnectivity
  apply le_csInf
  · exact ⟨_, f, hmean, hmass, rfl⟩
  · rintro r ⟨u, hmu, hmas, rfl⟩
    obtain ⟨hE,hM,hC⟩ := hforms u
    rw [hE, hM]
    exact csInf_le hlow ⟨u ∘ q, hC ▸ hmu, hM ▸ hmas, rfl⟩
