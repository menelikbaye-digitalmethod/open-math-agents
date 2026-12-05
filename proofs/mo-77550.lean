import OMAStatements.S_mo_77550
import Mathlib
open OMA.S_mo_77550
private noncomputable def pre {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (T : E n → V →ₗ[ℂ] V) : W n → V →ₗ[ℂ] V
| [] => LinearMap.id
| a :: t => (T a).comp (pre T t)
private theorem appAct {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (T : E n → V →ₗ[ℂ] V) (v : V) (u t : W n) : act T v (u ++ t) = pre T u (act T v t) := by
  induction u with
  | nil => rfl
  | cons a u ih => simpa [act, pre] using congrArg (T a) ih

theorem OMA.solution : type_of% @OMA.S_mo_77550.main := by
  intro n hn V _ _ T w v f rel norm hi lo diag r Q P hP
  have calcWord : ∀ k (u : W n), u.length = k → hc w k u = f (act T v u) := by
    intro k
    induction k with
    | zero => intro u h; have := List.length_eq_zero_iff.mp h; subst u; exact norm.symm
    | succ k ih =>
      intro u h
      cases u with
      | nil => simp at h
      | cons a s =>
        have hs : s.length = k := by simpa using h
        rcases a with ⟨i,j⟩
        by_cases he : i = j
        · subst j; simp [hc, act, ih s hs, diag]
        by_cases hl : j < i
        · simp [hc, act, he, hl, lo (i,j) hl]
        have hr : i < j := lt_of_le_of_ne (le_of_not_gt hl) he
        let a : E n := (i,j)
        have aux : ∀ (t p : W n), p.length + t.length = k → contractions (hc w k) a p t = f (pre T p (T a (act T v t))) := by
          intro t
          induction t with
          | nil => intro p hp; simp [contractions, act, hi a hr]
          | cons b t rec =>
            intro p hp
            have rec' := rec (p ++ [b]) (by simp_all; omega)
            have ap (c : E n) : hc w k (p ++ c :: t) = f (pre T p (T c (act T v t))) := by
              rw [ih _ (by simp_all <;> omega), appAct]; rfl
            have pp (x : V) : pre T (p ++ [b]) x = pre T p (T b x) := by
              clear hp rec' ap
              induction p with
              | nil => rfl
              | cons z p q => simpa [pre] using congrArg (T z) q
            rw [contractions, rec', pp]
            simp only [ap, act]
            have q := congrArg (fun x => f (pre T p x)) (rel a b (act T v t))
            split_ifs at q ⊢ <;> simp only [map_sub, map_zero] at q <;> linear_combination -q
        simpa [hc, he, hl, pre, act, a] using aux s [] (by simpa using hs)
  constructor
  · intro l
    simpa [eig, invariant, Matrix.diagonal_apply] using hP l
  · simp only [map_sum, map_smul, smul_eq_mul, ← calcWord _ _ List.length_ofFn]
