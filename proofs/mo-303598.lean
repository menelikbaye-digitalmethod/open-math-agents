import OMAStatements.S_mo_303598
import Mathlib

open Polynomial OMA.S_mo_303598

private lemma root_lt_bound {q : ℝ[X]} (hq : q ≠ 0) {x : ℝ} (hx : 0 ≤ x)
    (hr : q.IsRoot x) : x < (q.cauchyBound : ℝ) := by
  have h := hr.norm_lt_cauchyBound hq
  have h' : (‖x‖₊ : ℝ) < (q.cauchyBound : ℝ) := by exact_mod_cast h
  simpa [Real.norm_eq_abs, abs_of_nonneg hx] using h'

theorem OMA.solution : type_of% @OMA.S_mo_303598.main := by
  intro p hp B hB
  let q := p.map (Int.castRingHom ℝ)
  let A := ⌈(q.derivative.cauchyBound : ℝ)⌉₊
  let U := (Finset.Icc 1 A).sup fun i =>
    ⌈((q - C (q.eval (i : ℝ))).cauchyBound : ℝ)⌉₊
  have hCut : cutoff p = max A U := rfl
  have hA : A ≤ cutoff p := hCut ▸ le_max_left A U
  have hU : U ≤ cutoff p := hCut ▸ le_max_right A U
  have hq : 0 < q.natDegree := by
    simpa [q, natDegree_map_eq_of_injective (f := Int.castRingHom ℝ) (Int.cast_injective (α := ℝ))] using hp
  have hqd : q.derivative ≠ 0 := derivative_ne_zero.mpr (Nat.ne_of_gt hq)
  have castEval (g : ℤ[X]) (x : ℕ) :
      (g.map (Int.castRingHom ℝ)).eval (x : ℝ) = Int.cast (g.eval (x : ℤ)) := by
    exact_mod_cast (eval_map (p := g) (Int.castRingHom ℝ) (Int.cast (x : ℤ))).trans
      (eval₂_at_apply (p := g) (Int.castRingHom ℝ) (x : ℤ))
  have hqEval (x : ℕ) : q.eval (x : ℝ) = Int.cast (p.eval (x : ℤ)) := castEval p x
  have hqDeriv (x : ℕ) : q.derivative.eval (x : ℝ) = Int.cast (p.derivative.eval (x : ℤ)) := by
    rw [show q.derivative = p.derivative.map (Int.castRingHom ℝ) from
      derivative_map p (Int.castRingHom ℝ)]
    exact castEval p.derivative x
  have hclose {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y)
      (heq : q.eval (x : ℝ) = q.eval (y : ℝ)) : y ≤ cutoff p := by
    have hxA : x ≤ A := by
      by_contra! hAx
      have hxy' : (x : ℝ) < (y : ℝ) := by exact_mod_cast hxy
      obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope q.eval hxy'
        q.continuous.continuousOn q.differentiable.differentiableOn
      have hcroot : q.derivative.IsRoot c := by
        simpa [Polynomial.IsRoot, Polynomial.deriv, heq] using hcd
      have hxc : (x : ℝ) < c := hc.1
      have hcn : 0 ≤ c := (Nat.cast_nonneg x).trans hxc.le
      have hcr := root_lt_bound hqd hcn hcroot
      have hceil : (q.derivative.cauchyBound : ℝ) ≤ (A : ℝ) := Nat.le_ceil _
      have hAx' : (A : ℝ) < (x : ℝ) := by exact_mod_cast hAx
      linarith
    have hne : q - C (q.eval (x : ℝ)) ≠ 0 := by
      intro hz
      have hconst := sub_eq_zero.mp hz
      rw [hconst, natDegree_C] at hq
      omega
    have hyroot : (q - C (q.eval (x : ℝ))).IsRoot (y : ℝ) := by
      simp [Polynomial.IsRoot, heq]
    have hyb := root_lt_bound hne (Nat.cast_nonneg y) hyroot
    have hyceil : y ≤ ⌈((q - C (q.eval (x : ℝ))).cauchyBound : ℝ)⌉₊ := by
      exact_mod_cast hyb.le.trans (Nat.le_ceil _)
    exact hyceil.trans ((Finset.le_sup (f := fun i : ℕ =>
      ⌈((q - C (q.eval (i : ℝ))).cauchyBound : ℝ)⌉₊)
      (Finset.mem_Icc.mpr ⟨hx, hxA⟩)).trans hU)
  unfold countZeros
  congr 1
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hx, _⟩, ⟨hy, _⟩⟩, hpairs⟩
    refine ⟨?_, hpairs⟩
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · have h := hclose hx hxy (by simpa [hxy.ne, hqEval] using hpairs)
      exact ⟨⟨hx, hxy.le.trans h⟩, hy, h⟩
    · have hroot : q.derivative.IsRoot (x : ℝ) := by
        simpa [Polynomial.IsRoot, hqDeriv] using hpairs
      have hbound := root_lt_bound hqd (Nat.cast_nonneg x) hroot
      have hxA : x ≤ A := by exact_mod_cast hbound.le.trans (Nat.le_ceil _)
      exact ⟨⟨hx, hxA.trans hA⟩, hx, hxA.trans hA⟩
    · have h := hclose hy hyx (by simpa [hyx.ne', hqEval, eq_comm] using hpairs)
      exact ⟨⟨hx, h⟩, hy, hyx.le.trans h⟩
  · rintro ⟨⟨⟨hx, hx'⟩, hy, hy'⟩, h⟩
    exact ⟨⟨⟨hx, hx'.trans hB⟩, hy, hy'.trans hB⟩, h⟩
