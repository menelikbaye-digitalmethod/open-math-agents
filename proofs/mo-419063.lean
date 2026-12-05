import OMAStatements.S_mo_419063

-- Problem: Linear combinations of geometric series
-- Upstream: formal-conjectures statements/mo-419063.lean:0 (declaration OMA.S_mo_419063.main)
-- Credit: @jonradoff (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_419063

open OMA.S_mo_419063

/-- `a` has a rational generating function `P / Q` with `Q(1) ≠ 0`. -/
def Rat1 (a : ℕ → ℂ) : Prop :=
  ∃ Q P : Polynomial ℂ, Q.eval 1 ≠ 0 ∧ (Q : PowerSeries ℂ) * PowerSeries.mk a = (P : PowerSeries ℂ)

theorem mk_add (a b : ℕ → ℂ) : PowerSeries.mk (a + b) = PowerSeries.mk a + PowerSeries.mk b := by
  ext n; simp

theorem mk_smul (c : ℂ) (a : ℕ → ℂ) :
    PowerSeries.mk (c • a) = PowerSeries.C c * PowerSeries.mk a := by
  ext n; simp

theorem mk_conv (a b : ℕ → ℂ) :
    PowerSeries.mk (conv a b) = PowerSeries.mk a * PowerSeries.mk b := by
  ext n; simp [conv, PowerSeries.coeff_mul]

theorem mk_geom (z : ℂ) :
    ((1 - Polynomial.C z * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) *
      PowerSeries.mk (fun n => z ^ n) = ((1 : Polynomial ℂ) : PowerSeries ℂ) := by
  ext n
  rcases n with _ | n
  · simp [sub_mul]
  · simp [sub_mul, mul_assoc, PowerSeries.coeff_succ_X_mul, pow_succ]
    ring

/-- Two representations give the same value at `1`. -/
theorem indep {a : ℕ → ℂ} {Q P Q' P' : Polynomial ℂ}
    (h : (Q : PowerSeries ℂ) * PowerSeries.mk a = P)
    (h' : (Q' : PowerSeries ℂ) * PowerSeries.mk a = P') (hQ : Q.eval 1 ≠ 0)
    (hQ' : Q'.eval 1 ≠ 0) : P.eval 1 / Q.eval 1 = P'.eval 1 / Q'.eval 1 := by
  have e : Q' * P = Q * P' := by
    apply Polynomial.coe_injective
    rw [Polynomial.coe_mul, Polynomial.coe_mul, ← h, ← h']
    ring
  have e1 := congrArg (Polynomial.eval 1) e
  simp only [Polynomial.eval_mul] at e1
  rw [div_eq_div_iff hQ hQ']
  linear_combination e1

open Classical in
noncomputable def sval (a : ℕ → ℂ) : ℂ :=
  if h : Rat1 a then (Classical.choose (Classical.choose_spec h)).eval 1 /
    (Classical.choose h).eval 1 else 0

theorem sval_eq {a : ℕ → ℂ} {Q P : Polynomial ℂ} (hQ : Q.eval 1 ≠ 0)
    (h : (Q : PowerSeries ℂ) * PowerSeries.mk a = P) : sval a = P.eval 1 / Q.eval 1 := by
  have hr : Rat1 a := ⟨Q, P, hQ, h⟩
  rw [sval, dif_pos hr]
  obtain ⟨h1, h2⟩ := Classical.choose_spec (Classical.choose_spec hr)
  exact indep h2 h h1 hQ

section reps
variable {a b : ℕ → ℂ} {Q1 P1 Q2 P2 : Polynomial ℂ}
  (e1 : (Q1 : PowerSeries ℂ) * PowerSeries.mk a = P1)
  (e2 : (Q2 : PowerSeries ℂ) * PowerSeries.mk b = P2)
include e1 e2

theorem rep_add : ((Q1 * Q2 : Polynomial ℂ) : PowerSeries ℂ) * PowerSeries.mk (a + b) =
    ((Q2 * P1 + Q1 * P2 : Polynomial ℂ) : PowerSeries ℂ) := by
  rw [mk_add, Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul,
    ← e1, ← e2]
  ring

theorem rep_conv : ((Q1 * Q2 : Polynomial ℂ) : PowerSeries ℂ) * PowerSeries.mk (conv a b) =
    ((P1 * P2 : Polynomial ℂ) : PowerSeries ℂ) := by
  rw [mk_conv, Polynomial.coe_mul, Polynomial.coe_mul, ← e1, ← e2]
  ring

end reps

theorem rep_smul (c : ℂ) {a : ℕ → ℂ} {Q P : Polynomial ℂ}
    (e : (Q : PowerSeries ℂ) * PowerSeries.mk a = P) :
    (Q : PowerSeries ℂ) * PowerSeries.mk (c • a) = ((Polynomial.C c * P : Polynomial ℂ) :
      PowerSeries ℂ) := by
  rw [mk_smul, Polynomial.coe_mul, Polynomial.coe_C, ← e]
  ring

theorem eval_mul_ne {Q1 Q2 : Polynomial ℂ} (h1 : Q1.eval 1 ≠ 0) (h2 : Q2.eval 1 ≠ 0) :
    (Q1 * Q2).eval 1 ≠ 0 := by
  simp [h1, h2]

theorem rat1_add {a b : ℕ → ℂ} (ha : Rat1 a) (hb : Rat1 b) : Rat1 (a + b) := by
  obtain ⟨Q1, P1, h1, e1⟩ := ha
  obtain ⟨Q2, P2, h2, e2⟩ := hb
  exact ⟨_, _, eval_mul_ne h1 h2, rep_add e1 e2⟩

theorem rat1_smul (c : ℂ) {a : ℕ → ℂ} (ha : Rat1 a) : Rat1 (c • a) := by
  obtain ⟨Q, P, h, e⟩ := ha
  exact ⟨_, _, h, rep_smul c e⟩

theorem rat1_conv {a b : ℕ → ℂ} (ha : Rat1 a) (hb : Rat1 b) : Rat1 (conv a b) := by
  obtain ⟨Q1, P1, h1, e1⟩ := ha
  obtain ⟨Q2, P2, h2, e2⟩ := hb
  exact ⟨_, _, eval_mul_ne h1 h2, rep_conv e1 e2⟩

def V : Submodule ℂ (ℕ → ℂ) where
  carrier := {a | Rat1 a}
  add_mem' := rat1_add
  zero_mem' := ⟨1, 0, by simp, by ext n; simp⟩
  smul_mem' := fun c _ ha => rat1_smul c ha

noncomputable def sig : V →ₗ[ℂ] ℂ where
  toFun a := sval a.1
  map_add' := by
    rintro ⟨a, ⟨Q1, P1, h1, e1⟩⟩ ⟨b, ⟨Q2, P2, h2, e2⟩⟩
    show sval (a + b) = sval a + sval b
    rw [sval_eq (eval_mul_ne h1 h2) (rep_add e1 e2), sval_eq h1 e1, sval_eq h2 e2]
    simp only [Polynomial.eval_mul, Polynomial.eval_add]
    field_simp
  map_smul' := by
    rintro c ⟨a, ⟨Q, P, h, e⟩⟩
    show sval (c • a) = c • sval a
    rw [sval_eq h (rep_smul c e), sval_eq h e]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, smul_eq_mul]
    ring

end OMA.P_mo_419063

open OMA.P_mo_419063 in
theorem OMA.solution : type_of% @OMA.S_mo_419063.main := by
  refine ⟨V, sig, ?_, ?_, ?_⟩
  · intro z hz
    have hQ : (1 - Polynomial.C z * Polynomial.X : Polynomial ℂ).eval 1 ≠ 0 := by
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, mul_one]
      exact sub_ne_zero.mpr (Ne.symm hz)
    refine ⟨⟨_, _, hQ, mk_geom z⟩, ?_⟩
    show sval _ = _
    rw [sval_eq hQ (mk_geom z)]
    simp
  · intro a ha b hb
    exact rat1_conv ha hb
  · rintro ⟨a, ⟨Q1, P1, h1, e1⟩⟩ ⟨b, ⟨Q2, P2, h2, e2⟩⟩ _
    show sval (OMA.S_mo_419063.conv a b) = sval a * sval b
    rw [sval_eq (eval_mul_ne h1 h2) (rep_conv e1 e2), sval_eq h1 e1, sval_eq h2 e2]
    simp only [Polynomial.eval_mul]
    field_simp
