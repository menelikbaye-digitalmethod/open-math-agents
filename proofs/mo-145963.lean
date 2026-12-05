import OMAStatements.S_mo_145963
import Mathlib

open Filter
open OMA.S_mo_145963

namespace OMA.P_mo_145963

/-- The squared norm of a lattice point is the integer `a ^ 2 + b ^ 2`. -/
lemma norm_sq_latticePt (q : ℤ × ℤ) : ‖latticePt q‖ ^ 2 = ((q.1 ^ 2 + q.2 ^ 2 : ℤ) : ℝ) := by
  unfold latticePt
  rw [Complex.sq_norm]
  have h := Complex.normSq_add_mul_I (q.1 : ℝ) (q.2 : ℝ)
  push_cast at h ⊢
  rw [h]

/-- For large radius there is a lattice point in the open annulus of width `ε` just outside the circle. -/
lemma exists_lattice (ε : ℝ) (hε : 0 < ε) (r : ℝ) (h1 : 1 ≤ r) (h2 : 5 / ε ^ 2 ≤ r) :
    ∃ q : ℤ × ℤ, r < ‖latticePt q‖ ∧ ‖latticePt q‖ < r + ε := by
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hre : 5 ≤ r * ε ^ 2 := by
    have : 0 < ε ^ 2 := by positivity
    rw [div_le_iff₀ this] at h2
    exact h2
  set a : ℕ := ⌊r⌋₊ with ha
  have ha1 : (a : ℝ) ≤ r := Nat.floor_le hr0
  have ha2 : r < (a : ℝ) + 1 := Nat.lt_floor_add_one r
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  set s : ℝ := r ^ 2 - (a : ℝ) ^ 2 with hs
  have hs0 : 0 ≤ s := by rw [hs]; nlinarith
  have hs2 : s < 2 * r := by rw [hs]; nlinarith
  set t : ℝ := Real.sqrt s with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg s
  have htt : t ^ 2 = s := Real.sq_sqrt hs0
  set b : ℕ := ⌊t⌋₊ + 1 with hb
  have hb1 : t < (b : ℝ) := by
    rw [hb]; push_cast; exact Nat.lt_floor_add_one t
  have hb2 : (b : ℝ) ≤ t + 1 := by
    rw [hb]; push_cast; linarith [Nat.floor_le ht0]
  have key : 2 * t + 1 < 2 * r * ε := by
    have hpos : 0 ≤ 2 * r * ε := by positivity
    have hsq : (2 * t + 1) ^ 2 < (2 * r * ε) ^ 2 := by
      have e1 : (2 * r * ε) ^ 2 = 4 * r * (r * ε ^ 2) := by ring
      have e2 : 20 * r ≤ 4 * r * (r * ε ^ 2) := by nlinarith
      nlinarith [sq_nonneg (t - 1)]
    exact lt_of_pow_lt_pow_left₀ 2 hpos hsq
  refine ⟨((a : ℤ), (b : ℤ)), ?_, ?_⟩
  · have hn : ‖latticePt ((a : ℤ), (b : ℤ))‖ ^ 2 = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
      rw [norm_sq_latticePt]; push_cast; ring
    have hlt : r ^ 2 < ‖latticePt ((a : ℤ), (b : ℤ))‖ ^ 2 := by
      rw [hn]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hlt
  · have hn : ‖latticePt ((a : ℤ), (b : ℤ))‖ ^ 2 = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
      rw [norm_sq_latticePt]; push_cast; ring
    have hlt : ‖latticePt ((a : ℤ), (b : ℤ))‖ ^ 2 < (r + ε) ^ 2 := by
      rw [hn]
      have hbb : (b : ℝ) ^ 2 ≤ (t + 1) ^ 2 := by nlinarith
      nlinarith [sq_nonneg ε]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hlt

/-- The set of jump targets from a given point is finite. -/
lemma finite_canJump (ε : ℝ) (p : ℂ) : {q : ℤ × ℤ | CanJump ε p q}.Finite := by
  set N : ℤ := ⌈‖p‖ + ε⌉ with hN
  apply Set.Finite.subset ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N))
  rintro ⟨x, y⟩ ⟨_, hq⟩
  have hb : ‖latticePt (x, y)‖ ≤ (N : ℝ) := by
    have := Int.le_ceil (‖p‖ + ε)
    rw [hN]; linarith
  have hre : |(x : ℝ)| ≤ ‖latticePt (x, y)‖ := by
    have := Complex.abs_re_le_norm (latticePt (x, y))
    simpa [latticePt] using this
  have him : |(y : ℝ)| ≤ ‖latticePt (x, y)‖ := by
    have := Complex.abs_im_le_norm (latticePt (x, y))
    simpa [latticePt] using this
  have hx := abs_le.mp (hre.trans hb)
  have hy := abs_le.mp (him.trans hb)
  simp only [Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have : ((-N : ℤ) : ℝ) ≤ (x : ℝ) := by push_cast; exact hx.1
    exact_mod_cast this
  · exact_mod_cast hx.2
  · have : ((-N : ℤ) : ℝ) ≤ (y : ℝ) := by push_cast; exact hy.1
    exact_mod_cast this
  · exact_mod_cast hy.2

/-- If some jump target exists then a next jump target exists. -/
lemma exists_next (ε : ℝ) (p : ℂ) (h : ∃ q, CanJump ε p q) : ∃ q, IsNextJump ε p q := by
  obtain ⟨q, hq, hmin⟩ := Set.exists_min_image {q : ℤ × ℤ | CanJump ε p q}
    (fun q => toLex (ccwAngle p (latticePt q), ‖latticePt q‖)) (finite_canJump ε p) h
  refine ⟨q, hq, fun q' hq' => ?_⟩
  have := hmin q' hq'
  rw [Prod.Lex.toLex_le_toLex] at this
  exact this

/-- Main construction. -/
lemma spiral (ε : ℝ) (hε : 0 < ε) (r0 : ℝ) (h1 : 1 ≤ r0) (h2 : 5 / ε ^ 2 ≤ r0) :
    SpiralsToInfinity r0 ε := by
  have step : ∀ p : ℂ, r0 ≤ ‖p‖ → ∃ q : ℤ × ℤ, IsNextJump ε p q := by
    intro p hp
    apply exists_next
    obtain ⟨q, hq1, hq2⟩ := exists_lattice ε hε ‖p‖ (h1.trans hp) (h2.trans hp)
    exact ⟨q, hq1, by linarith⟩
  have step' : ∀ x : {p : ℂ // r0 ≤ ‖p‖}, ∃ y : {p : ℂ // r0 ≤ ‖p‖},
      ∃ q : ℤ × ℤ, IsNextJump ε x.1 q ∧ y.1 = latticePt q := by
    intro x
    obtain ⟨q, hq⟩ := step x.1 x.2
    exact ⟨⟨latticePt q, x.2.trans hq.1.1.le⟩, q, hq, rfl⟩
  choose f hf using step'
  have hr0 : r0 ≤ ‖(r0 : ℂ)‖ := by
    rw [Complex.norm_real]; exact le_abs_self r0
  let P : ℕ → {p : ℂ // r0 ≤ ‖p‖} := fun n => Nat.rec ⟨(r0 : ℂ), hr0⟩ (fun _ x => f x) n
  have hP : ∀ i, P (i + 1) = f (P i) := fun i => rfl
  have hstep : ∀ i : ℕ, ∃ q : ℤ × ℤ, IsNextJump ε (P i).1 q ∧ (P (i + 1)).1 = latticePt q := by
    intro i
    rw [hP]
    exact hf (P i)
  have hgrow : ∀ i : ℕ, (i : ℝ) ≤ ‖(P (i + 1)).1‖ ^ 2 := by
    intro i
    induction i with
    | zero => simp
    | succ n ih =>
      obtain ⟨q, _, hq⟩ := hstep n
      obtain ⟨q', hq'j, hq'⟩ := hstep (n + 1)
      have hlt : ‖(P (n + 1)).1‖ ^ 2 < ‖(P (n + 1 + 1)).1‖ ^ 2 := by
        have := hq'j.1.1
        rw [← hq'] at this
        have h0 := norm_nonneg (P (n + 1)).1
        nlinarith
      rw [hq, norm_sq_latticePt] at ih hlt
      rw [hq', norm_sq_latticePt] at hlt ⊢
      have ih' : (n : ℤ) ≤ q.1 ^ 2 + q.2 ^ 2 := by exact_mod_cast ih
      have hlt' : q.1 ^ 2 + q.2 ^ 2 < q'.1 ^ 2 + q'.2 ^ 2 := by exact_mod_cast hlt
      have : ((n : ℤ) + 1 : ℤ) ≤ q'.1 ^ 2 + q'.2 ^ 2 := by omega
      have h3 : (((n : ℤ) + 1 : ℤ) : ℝ) ≤ ((q'.1 ^ 2 + q'.2 ^ 2 : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at h3 ⊢
      exact h3
  refine ⟨fun i => (P i).1, rfl, hstep, ?_⟩
  rw [tendsto_atTop]
  intro b
  rw [eventually_atTop]
  refine ⟨⌈b ^ 2⌉₊ + 1, fun i hi => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hj : ⌈b ^ 2⌉₊ ≤ j := by omega
  have h3 : b ^ 2 ≤ ‖(P (j + 1)).1‖ ^ 2 :=
    (Nat.le_ceil (b ^ 2)).trans ((Nat.cast_le.mpr hj).trans (hgrow j))
  exact le_of_sq_le_sq h3 (norm_nonneg _)

end OMA.P_mo_145963

theorem OMA.solution : type_of% @OMA.S_mo_145963.main := by
  intro ε hε
  refine ⟨max 1 (5 / ε ^ 2), fun r0 hR _ => ?_⟩
  exact OMA.P_mo_145963.spiral ε hε r0 ((le_max_left _ _).trans hR) ((le_max_right _ _).trans hR)
