import OMAReductions.R_mo_264127_R1
import Mathlib

/-!
Exact positive scalar-ODE chains for the original degree-six and degree-seven
comparison in `OMA.R_mo_264127_R1.H1`.

Credit: the scalar integrating-factor argument below is adapted from the
existing `ode_le_of_deriv` in `reductions/mo-264127.R1.lean` at pinned main
972e6293d9f0bbfcbc8930a91220e0a2021f8958. The original reduction already proves
the general U monotonicity properties and the degree-five case. Its `case_d67`
assumes the present H1. The new content here is the nine integer row chains,
their kernel-checked arithmetic, and transport from the literal original
equations. The integer chains were discovered in this work and independently checked
against separately derived rational exponential-polynomial solutions.

For x'=A*x and g_i=r_i*x, each checked row equation gives
g_i'=-lambda_i*g_i+g_(i+1). All g_i(0) are nonnegative and the last row is zero.
Backward scalar ODE comparison therefore proves g_0(t)>=0 for every t>=0.
This proves only the registered H1; no claim is made about H2 or the root graph
statement.
-/

open scoped BigOperators

namespace OMA.MO264127PositiveChains

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun s => Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  have h : HasDerivAt (fun s => c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  simpa [mul_comm] using h.exp

private lemma scalar_nonneg {lam : ℝ} {f r : ℝ → ℝ}
    (h0 : 0 ≤ f 0)
    (hf : ∀ t, HasDerivAt f (-lam * f t + r t) t)
    (hr : ∀ t, 0 ≤ t → 0 ≤ r t) :
    ∀ t, 0 ≤ t → 0 ≤ f t := by
  let h : ℝ → ℝ := fun t => Real.exp (lam * t) * f t
  have hd : ∀ t, HasDerivAt h (Real.exp (lam * t) * r t) t := by
    intro t
    have hh := (hasDerivAt_exp_mul lam t).mul (hf t)
    exact hh.congr_deriv (by ring)
  have hdiff : Differentiable ℝ h := fun t => (hd t).differentiableAt
  have hm : MonotoneOn h (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact hdiff.continuous.continuousOn
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      rw [(hd t).deriv]
      exact mul_nonneg (Real.exp_nonneg _) (hr t ht0)
  intro t ht
  have hh0 : 0 ≤ h 0 := by simpa [h] using h0
  have hht : 0 ≤ Real.exp (lam * t) * f t :=
    le_trans hh0 (hm (Set.mem_Ici.mpr le_rfl) ht ht)
  exact nonneg_of_mul_nonneg_right hht (Real.exp_pos _)

private noncomputable def rowEval {n : ℕ} (r : Fin n → ℤ)
    (x : Fin n → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i, (r i : ℝ) * x i t

private lemma row_derivative {n : ℕ} (A : Fin n → Fin n → ℤ)
    (x : Fin n → ℝ → ℝ)
    (hx : ∀ i t, HasDerivAt (x i) (∑ j, (A i j : ℝ) * x j t) t)
    (r s : Fin n → ℤ) (lam : ℤ)
    (hs : ∀ j, s j = (∑ i, r i * A i j) + lam * r j) :
    ∀ t, HasDerivAt (rowEval r x)
      (-(lam : ℝ) * rowEval r x t + rowEval s x t) t := by
  intro t
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (hx i t).const_mul (r i : ℝ))
  have hsR (j : Fin n) : (s j : ℝ) =
      (∑ i, (r i : ℝ) * (A i j : ℝ)) + (lam : ℝ) * (r j : ℝ) := by
    exact_mod_cast hs j
  have hswap : (∑ i, (r i : ℝ) * (∑ j, (A i j : ℝ) * x j t)) =
      ∑ j, (∑ i, (r i : ℝ) * (A i j : ℝ)) * x j t := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have heval : rowEval s x t =
      (∑ i, (r i : ℝ) * (∑ j, (A i j : ℝ) * x j t)) +
        (lam : ℝ) * rowEval r x t := by
    rw [hswap]
    simp only [rowEval, hsR, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  exact hd.congr_deriv (by dsimp only [rowEval] at heval ⊢; linarith)

private lemma positive_chain {n k : ℕ} (A : Fin n → Fin n → ℤ)
    (x : Fin n → ℝ → ℝ) (lam : Fin k → ℤ)
    (R : Fin (k + 1) → Fin n → ℤ)
    (hx0 : ∀ i, x i 0 = 1)
    (hx : ∀ i t, HasDerivAt (x i) (∑ j, (A i j : ℝ) * x j t) t)
    (hinit : ∀ i, 0 ≤ ∑ j, R i j)
    (hstep : ∀ (i : Fin k) (j : Fin n),
      R i.succ j = (∑ v, R i.castSucc v * A v j) + lam i * R i.castSucc j)
    (hlast : ∀ j, R (Fin.last k) j = 0) :
    ∀ t, 0 ≤ t → 0 ≤ rowEval (R 0) x t := by
  refine Fin.reverseInduction
    (motive := fun i => ∀ t, 0 ≤ t → 0 ≤ rowEval (R i) x t) ?_ ?_ 0
  · intro t _
    simp [rowEval, hlast]
  · intro i ih
    have hstart : 0 ≤ rowEval (R i.castSucc) x 0 := by
      have hcast : (0 : ℝ) ≤ ∑ j, (R i.castSucc j : ℝ) := by
        exact_mod_cast hinit i.castSucc
      simpa [rowEval, hx0] using hcast
    exact scalar_nonneg hstart (row_derivative A x hx _ _ _ (hstep i)) ih

private def A6 : Fin 22 → Fin 22 → ℤ :=
  ![
    ![-6, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, -12, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -12, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -10, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, -26, 25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, -22, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -18, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -14, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -10, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 5, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -10, 0, 0, 0, 9, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -14, 0, 0, 0, 13, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, -18, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -10, 0, 0, 8, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -14, 0, 0, 12, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, -18, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -14, 2, 9],
    ![0, 0, 0, 0, 0, 0, 0, 0, 3, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -18, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -18]
  ]

private def rates6 : Fin 9 → ℤ :=
  ![18, 18, 14, 14, 12, 12, 10, 10, 6]

private def rows6 : Fin 4 → Fin 10 → Fin 22 → ℤ :=
  ![
    ![
      ![0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, -8, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 9, 0, 0, 0, 0],
      ![0, -64, -112, -72, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 108, 0, 0, 108, 0],
      ![0, -256, -736, -1152, -576, 0, 0, 0, 324, 1296, 0, 0, 0, 256, 0, 0, 0, 576, 0, 0, 864, 0],
      ![0, -1024, -3520, -8928, -11520, -2880, 0, 0, 1296, 15228, 12960, 0, 0, 1024, 0, 0, 0, 2304, 0, 0, 3456, 0],
      ![0, -2048, -8192, -31680, -94464, -74880, 0, 0, 2592, 30456, 178200, 64800, 0, 2048, 0, 0, 0, 4608, 0, 0, 6912, 0],
      ![0, -4096, -16384, -73728, -442368, -921600, 0, 0, 5184, 60912, 660960, 1279800, 0, 4096, 0, 0, 0, 9216, 0, 0, 13824, 0],
      ![0, 0, 0, 0, -589824, -5898240, 0, 0, 0, 0, 609120, 8424000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -26542080, 0, 0, 0, 0, 0, 36741600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    ],
    ![
      ![0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0],
      ![0, 0, -12, -18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 4, 14, 9],
      ![0, 0, -72, -216, -144, 0, 0, 0, 42, 222, 72, 0, 0, 0, 0, 0, 0, 16, 0, 16, 56, 36],
      ![0, 0, -144, -1080, -2304, -720, 0, 0, 0, 1518, 2796, 360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, -288, -3456, -17856, -17280, 0, 0, 0, 0, 26364, 16860, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, -2592, -63360, -192960, 0, 0, 0, 0, 52728, 232980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, -147456, -1474560, 0, 0, 0, 0, 105456, 1661520, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -6635520, 0, 0, 0, 0, 0, 7173360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -26542080, 0, 0, 0, 0, 0, 28693440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    ],
    ![
      ![0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2],
      ![0, 0, 0, -18, -24, 0, 0, 0, 3, 24, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, -108, -336, -120, 0, 0, 0, 141, 368, 80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, -216, -2208, -2640, 0, 0, 0, 0, 2882, 2480, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, -432, -10560, -32160, 0, 0, 0, 0, 11528, 34250, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, -24576, -245760, 0, 0, 0, 0, 23056, 263140, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, -49152, -1597440, 0, 0, 0, 0, 46112, 1694120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -6635520, 0, 0, 0, 0, 0, 7007040, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -26542080, 0, 0, 0, 0, 0, 28028160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    ],
    ![
      ![0, 0, 0, 0, -4, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, -32, -20, 0, 0, 0, 4, 34, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, -256, -400, 0, 0, 0, 16, 312, 350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, -1024, -4480, 0, 0, 0, 0, 1408, 4360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, -4096, -40960, 0, 0, 0, 0, 5632, 41920, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, -8192, -266240, 0, 0, 0, 0, 11264, 279680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, -16384, -1638400, 0, 0, 0, 0, 22528, 1734400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -6635520, 0, 0, 0, 0, 0, 7050240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -26542080, 0, 0, 0, 0, 0, 28200960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    ]
  ]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem step6 : ∀ q : Fin 4, ∀ i : Fin 9, ∀ j : Fin 22,
    rows6 q i.succ j = (∑ v, rows6 q i.castSucc v * A6 v j) +
      rates6 i * rows6 q i.castSucc j := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem initial6 : ∀ q : Fin 4, ∀ i : Fin 10,
    0 ≤ ∑ j, rows6 q i j := by
  decide

set_option maxRecDepth 4096 in
private theorem last6 : ∀ q : Fin 4, ∀ j : Fin 22,
    rows6 q (Fin.last 9) j = 0 := by
  decide

private def state6 (f Ψ : ℕ → ℝ → ℝ) (U : ℕ → ℕ → ℝ → ℝ) :
    Fin 22 → ℝ → ℝ :=
  ![f 1, f 2, f 3, f 4, f 5, f 6, Ψ 1, Ψ 2, Ψ 3, Ψ 4, Ψ 5, Ψ 6, U 1 0, U 1 1, U 1 2, U 1 3, U 2 0, U 2 1, U 2 2, U 3 0, U 3 1, U 4 0]

private def A7 : Fin 29 → Fin 29 → ℤ :=
  ![
    ![-7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -12, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, -15, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -16, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -15, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -12, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, -7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, -37, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -32, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -27, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -22, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -17, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -17, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -22, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, -27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 10, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -17, 0, 0, 0, 15, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -22, 0, 0, 0, 20, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -27, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -17, 2, 0, 12, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -22, 3, 0, 16, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -27, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -22, 6, 12],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -27, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -27]
  ]

private def rates7 : Fin 12 → ℤ :=
  ![27, 27, 22, 22, 17, 17, 16, 15, 15, 12, 12, 7]

private def rows7 : Fin 5 → Fin 13 → Fin 29 → ℤ :=
  ![
    ![
      ![0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, -15, -10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, -225, -270, -120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 225, 0, 0, 0, 0, 275, 0, 0, 0, 165, 0, 0, 0, 0],
      ![0, -2250, -4140, -3960, -1440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2250, 0, 0, 0, 0, 3850, 0, 0, 0, 4125, 495, 0, 2640, 0],
      ![0, -22500, -51480, -73440, -57600, -14400, 0, 0, 0, 1980, 31020, 39600, 0, 0, 0, 22500, 0, 0, 0, 0, 44000, 0, 0, 0, 57750, 9900, 0, 52800, 0],
      ![0, -112500, -327960, -691200, -996480, -648000, -86400, 0, 0, 19800, 512820, 1350360, 475200, 0, 0, 112500, 0, 0, 0, 0, 247500, 0, 0, 0, 371250, 74250, 0, 396000, 0],
      ![0, -562500, -1780920, -4626720, -10287360, -13204800, -4752000, 0, 0, 99000, 2564100, 15170760, 18580320, 2851200, 0, 562500, 0, 0, 0, 0, 1237500, 0, 0, 0, 1856250, 371250, 0, 1980000, 0],
      ![0, -2250000, -7405920, -21371040, -65808000, -155692800, -121996800, 0, 0, 396000, 10256400, 60683040, 256370400, 137142720, 0, 2250000, 0, 0, 0, 0, 4950000, 0, 0, 0, 7425000, 1485000, 0, 7920000, 0],
      ![0, -6750000, -22500000, -67500000, -256452480, -1125158400, -1910131200, 0, 0, 1188000, 30769200, 182049120, 1497307680, 2635364160, 0, 6750000, 0, 0, 0, 0, 14850000, 0, 0, 0, 22275000, 4455000, 0, 23760000, 0],
      ![0, -20250000, -67500000, -202500000, -810000000, -5940000000, -22032000000, 0, 0, 3564000, 92307600, 546147360, 6676512480, 30066759360, 0, 20250000, 0, 0, 0, 0, 44550000, 0, 0, 0, 66825000, 13365000, 0, 71280000, 0],
      ![0, 0, 0, 0, 0, -8100000000, -145800000000, 0, 0, 0, 0, 0, 6553768320, 190392871680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, -777600000000, 0, 0, 0, 0, 0, 0, 991286968320, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    ],
    ![
      ![0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, -24, -24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 10, 17, 0, 12, 0, 0],
      ![0, 0, -288, -552, -288, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100, 0, 0, 100, 255, 51, 180, 344, 144],
      ![0, 0, -2016, -6768, -8640, -2880, 0, 0, 0, 204, 3772, 6888, 1440, 0, 0, 0, 0, 0, 0, 0, 500, 0, 0, 500, 1700, 510, 1200, 3440, 1440],
      ![0, 0, -14112, -64800, -141696, -115200, -17280, 0, 0, 1020, 42616, 171216, 111456, 8640, 0, 0, 0, 0, 0, 0, 2500, 0, 0, 2500, 8500, 2550, 6000, 17200, 7200],
      ![0, 0, -28224, -234144, -1060992, -1992960, -864000, 0, 0, 0, 0, 1111488, 2683872, 755136, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, -56448, -572832, -4931712, -20574720, -20597760, 0, 0, 0, 0, 0, 26757216, 23654592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, -56448, -677376, -11805696, -131616000, -308828160, 0, 0, 0, 0, 0, 107028864, 373434624, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, -8128512, -512904960, -3260321280, 0, 0, 0, 0, 0, 321086592, 3629650176, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -1620000000, -29160000000, 0, 0, 0, 0, 0, 963259776, 30963720960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, -155520000000, 0, 0, 0, 0, 0, 0, 160598163456, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, -777600000000, 0, 0, 0, 0, 0, 0, 802990817280, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    ],
    ![
      ![0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0],
      ![0, 0, 0, -33, -36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 3, 10, 28, 24],
      ![0, 0, 0, -363, -828, -360, 0, 0, 0, 12, 284, 708, 240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 15, 50, 140, 120],
      ![0, 0, 0, -2178, -10152, -11880, -2160, 0, 0, 0, 1708, 12192, 12096, 1440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, -13068, -97200, -220320, -103680, 0, 0, 0, 0, 91704, 267264, 94176, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, -13068, -351216, -2073600, -2358720, 0, 0, 0, 0, 0, 2436768, 2545344, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, -13068, -859248, -13880160, -36028800, 0, 0, 0, 0, 0, 12183840, 40074048, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, -1016064, -64113120, -407540160, 0, 0, 0, 0, 0, 48735360, 433769472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -202500000, -3645000000, 0, 0, 0, 0, 0, 146206080, 3762567936, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -607500000, -30375000000, 0, 0, 0, 0, 0, 438618240, 30977779968, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, -155520000000, 0, 0, 0, 0, 0, 0, 157520609280, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, -777600000000, 0, 0, 0, 0, 0, 0, 787603046400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    ],
    ![
      ![0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3],
      ![0, 0, 0, 0, -48, -40, 0, 0, 0, 0, 8, 51, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, -576, -1080, -240, 0, 0, 0, 40, 654, 1062, 180, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, -4032, -16560, -10080, 0, 0, 0, 0, 3990, 18468, 9072, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, -28224, -205920, -250560, 0, 0, 0, 0, 19950, 232560, 246888, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, -56448, -1311840, -3741120, 0, 0, 0, 0, 0, 1402200, 3864240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, -112896, -7123680, -45282240, 0, 0, 0, 0, 0, 7011000, 47055600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, -112896, -29623680, -450282240, 0, 0, 0, 0, 0, 28044000, 465566400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -90000000, -3780000000, 0, 0, 0, 0, 0, 84132000, 3892795200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -270000000, -30780000000, 0, 0, 0, 0, 0, 252396000, 31647153600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, -155520000000, 0, 0, 0, 0, 0, 0, 159750144000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, -777600000000, 0, 0, 0, 0, 0, 0, 798750720000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    ],
    ![
      ![0, 0, 0, 0, 0, -5, 0, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -75, -30, 0, 0, 0, 0, 10, 72, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -1125, -1050, 0, 0, 0, 0, 100, 1200, 912, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -11250, -22500, 0, 0, 0, 0, 500, 13200, 20880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -112500, -405000, 0, 0, 0, 0, 2500, 138000, 392400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -562500, -4725000, 0, 0, 0, 0, 0, 720000, 4752000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -2812500, -50625000, 0, 0, 0, 0, 0, 3600000, 51840000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -11250000, -472500000, 0, 0, 0, 0, 0, 14400000, 488160000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -33750000, -3847500000, 0, 0, 0, 0, 0, 43200000, 3991680000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -101250000, -30982500000, 0, 0, 0, 0, 0, 129600000, 32192640000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, -155520000000, 0, 0, 0, 0, 0, 0, 161740800000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, -777600000000, 0, 0, 0, 0, 0, 0, 808704000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    ]
  ]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem step7 : ∀ q : Fin 5, ∀ i : Fin 12, ∀ j : Fin 29,
    rows7 q i.succ j = (∑ v, rows7 q i.castSucc v * A7 v j) +
      rates7 i * rows7 q i.castSucc j := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem initial7 : ∀ q : Fin 5, ∀ i : Fin 13,
    0 ≤ ∑ j, rows7 q i j := by
  decide

set_option maxRecDepth 4096 in
private theorem last7 : ∀ q : Fin 5, ∀ j : Fin 29,
    rows7 q (Fin.last 12) j = 0 := by
  decide

private def state7 (f Ψ : ℕ → ℝ → ℝ) (U : ℕ → ℕ → ℝ → ℝ) :
    Fin 29 → ℝ → ℝ :=
  ![f 1, f 2, f 3, f 4, f 5, f 6, f 7, Ψ 1, Ψ 2, Ψ 3, Ψ 4, Ψ 5, Ψ 6, Ψ 7, U 1 0, U 1 1, U 1 2, U 1 3, U 1 4, U 2 0, U 2 1, U 2 2, U 2 3, U 3 0, U 3 1, U 3 2, U 4 0, U 4 1, U 5 0]

end OMA.MO264127PositiveChains

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
open OMA.MO264127PositiveChains in
theorem OMA.solution : OMA.R_mo_264127_R1.H1 := by
  intro d hd f Ψ U hf0 hfd hf hΨ0 hΨd hΨ hUb hU0 hU
  rcases hd with rfl | rfl
  · let x := state6 f Ψ U
    have hx0 : ∀ i, x i 0 = 1 := by
      intro i
      fin_cases i
      · simpa [x, state6] using hf0 1
      · simpa [x, state6] using hf0 2
      · simpa [x, state6] using hf0 3
      · simpa [x, state6] using hf0 4
      · simpa [x, state6] using hf0 5
      · simpa [x, state6] using hf0 6
      · simpa [x, state6] using hΨ0 1
      · simpa [x, state6] using hΨ0 2
      · simpa [x, state6] using hΨ0 3
      · simpa [x, state6] using hΨ0 4
      · simpa [x, state6] using hΨ0 5
      · simpa [x, state6] using hΨ0 6
      · simpa [x, state6] using hU0 1 0 (by norm_num)
      · simpa [x, state6] using hU0 1 1 (by norm_num)
      · simpa [x, state6] using hU0 1 2 (by norm_num)
      · simpa [x, state6] using hU0 1 3 (by norm_num)
      · simpa [x, state6] using hU0 2 0 (by norm_num)
      · simpa [x, state6] using hU0 2 1 (by norm_num)
      · simpa [x, state6] using hU0 2 2 (by norm_num)
      · simpa [x, state6] using hU0 3 0 (by norm_num)
      · simpa [x, state6] using hU0 3 1 (by norm_num)
      · simpa [x, state6] using hU0 4 0 (by norm_num)
    have hx : ∀ i t, HasDerivAt (x i) (∑ j, (A6 i j : ℝ) * x j t) t := by
      intro i t
      fin_cases i
      · have h := hf 1 (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state6, A6, Fin.sum_univ_succ] <;> ring
      · have h := hf 2 (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state6, A6, Fin.sum_univ_succ] <;> ring
      · have h := hf 3 (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state6, A6, Fin.sum_univ_succ] <;> ring
      · have h := hf 4 (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state6, A6, Fin.sum_univ_succ] <;> ring
      · have h := hf 5 (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state6, A6, Fin.sum_univ_succ] <;> ring
      · have h := hfd t
        norm_num at h
        convert h using 1 <;> norm_num [x, state6, A6, Fin.sum_univ_succ] <;> ring
      · have h := hΨ 1 (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state6, A6, Fin.sum_univ_succ] <;> ring
      · have h := hΨ 2 (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state6, A6, Fin.sum_univ_succ] <;> ring
      · have h := hΨ 3 (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state6, A6, Fin.sum_univ_succ] <;> ring
      · have h := hΨ 4 (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state6, A6, Fin.sum_univ_succ] <;> ring
      · have h := hΨ 5 (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state6, A6, Fin.sum_univ_succ] <;> ring
      · have h := hΨd t
        norm_num at h
        convert h using 1 <;> norm_num [x, state6, A6, Fin.sum_univ_succ] <;> ring
      · have h := hU 1 0 (by norm_num) (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state6, A6, Fin.sum_univ_succ] <;> ring
      · have h := hU 1 1 (by norm_num) (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state6, A6, Fin.sum_univ_succ] <;> ring
      · have h := hU 1 2 (by norm_num) (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state6, A6, Fin.sum_univ_succ] <;> ring
      · have h := hU 1 3 (by norm_num) (by norm_num) t
        norm_num at h
        simp only [hUb 2 3 t (by norm_num), hUb 1 4 t (by norm_num)] at h
        convert h using 1 <;> norm_num [x, state6, A6, Fin.sum_univ_succ] <;> ring
      · have h := hU 2 0 (by norm_num) (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state6, A6, Fin.sum_univ_succ] <;> ring
      · have h := hU 2 1 (by norm_num) (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state6, A6, Fin.sum_univ_succ] <;> ring
      · have h := hU 2 2 (by norm_num) (by norm_num) t
        norm_num at h
        simp only [hUb 3 2 t (by norm_num), hUb 2 3 t (by norm_num)] at h
        convert h using 1 <;> norm_num [x, state6, A6, Fin.sum_univ_succ] <;> ring
      · have h := hU 3 0 (by norm_num) (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state6, A6, Fin.sum_univ_succ] <;> ring
      · have h := hU 3 1 (by norm_num) (by norm_num) t
        norm_num at h
        simp only [hUb 4 1 t (by norm_num), hUb 3 2 t (by norm_num)] at h
        convert h using 1 <;> norm_num [x, state6, A6, Fin.sum_univ_succ] <;> ring
      · have h := hU 4 0 (by norm_num) (by norm_num) t
        norm_num at h
        simp only [hUb 5 0 t (by norm_num), hUb 4 1 t (by norm_num)] at h
        convert h using 1 <;> norm_num [x, state6, A6, Fin.sum_univ_succ] <;> ring
    intro m hm hmD t ht
    interval_cases m
    · have hg := positive_chain A6 x rates6 (rows6 0) hx0 hx
        (initial6 0) (step6 0) (last6 0) t ht
      norm_num [rowEval, x, state6, rows6, Fin.sum_univ_succ] at hg
      norm_num
      linarith
    · have hg := positive_chain A6 x rates6 (rows6 1) hx0 hx
        (initial6 1) (step6 1) (last6 1) t ht
      norm_num [rowEval, x, state6, rows6, Fin.sum_univ_succ] at hg
      norm_num
      linarith
    · have hg := positive_chain A6 x rates6 (rows6 2) hx0 hx
        (initial6 2) (step6 2) (last6 2) t ht
      norm_num [rowEval, x, state6, rows6, Fin.sum_univ_succ,
        Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hg
      norm_num
      linarith
    · have hg := positive_chain A6 x rates6 (rows6 3) hx0 hx
        (initial6 3) (step6 3) (last6 3) t ht
      norm_num [rowEval, x, state6, rows6, Fin.sum_univ_succ,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] at hg
      rw [hUb 5 0 t (by norm_num), hUb 4 1 t (by norm_num)]
      norm_num
      linarith
  · let x := state7 f Ψ U
    have hx0 : ∀ i, x i 0 = 1 := by
      intro i
      fin_cases i
      · simpa [x, state7] using hf0 1
      · simpa [x, state7] using hf0 2
      · simpa [x, state7] using hf0 3
      · simpa [x, state7] using hf0 4
      · simpa [x, state7] using hf0 5
      · simpa [x, state7] using hf0 6
      · simpa [x, state7] using hf0 7
      · simpa [x, state7] using hΨ0 1
      · simpa [x, state7] using hΨ0 2
      · simpa [x, state7] using hΨ0 3
      · simpa [x, state7] using hΨ0 4
      · simpa [x, state7] using hΨ0 5
      · simpa [x, state7] using hΨ0 6
      · simpa [x, state7] using hΨ0 7
      · simpa [x, state7] using hU0 1 0 (by norm_num)
      · simpa [x, state7] using hU0 1 1 (by norm_num)
      · simpa [x, state7] using hU0 1 2 (by norm_num)
      · simpa [x, state7] using hU0 1 3 (by norm_num)
      · simpa [x, state7] using hU0 1 4 (by norm_num)
      · simpa [x, state7] using hU0 2 0 (by norm_num)
      · simpa [x, state7] using hU0 2 1 (by norm_num)
      · simpa [x, state7] using hU0 2 2 (by norm_num)
      · simpa [x, state7] using hU0 2 3 (by norm_num)
      · simpa [x, state7] using hU0 3 0 (by norm_num)
      · simpa [x, state7] using hU0 3 1 (by norm_num)
      · simpa [x, state7] using hU0 3 2 (by norm_num)
      · simpa [x, state7] using hU0 4 0 (by norm_num)
      · simpa [x, state7] using hU0 4 1 (by norm_num)
      · simpa [x, state7] using hU0 5 0 (by norm_num)
    have hx : ∀ i t, HasDerivAt (x i) (∑ j, (A7 i j : ℝ) * x j t) t := by
      intro i t
      fin_cases i
      · have h := hf 1 (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state7, A7, Fin.sum_univ_succ] <;> ring
      · have h := hf 2 (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state7, A7, Fin.sum_univ_succ] <;> ring
      · have h := hf 3 (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state7, A7, Fin.sum_univ_succ] <;> ring
      · have h := hf 4 (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state7, A7, Fin.sum_univ_succ] <;> ring
      · have h := hf 5 (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state7, A7, Fin.sum_univ_succ] <;> ring
      · have h := hf 6 (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state7, A7, Fin.sum_univ_succ] <;> ring
      · have h := hfd t
        norm_num at h
        convert h using 1 <;> norm_num [x, state7, A7, Fin.sum_univ_succ] <;> ring
      · have h := hΨ 1 (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state7, A7, Fin.sum_univ_succ] <;> ring
      · have h := hΨ 2 (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state7, A7, Fin.sum_univ_succ] <;> ring
      · have h := hΨ 3 (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state7, A7, Fin.sum_univ_succ] <;> ring
      · have h := hΨ 4 (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state7, A7, Fin.sum_univ_succ] <;> ring
      · have h := hΨ 5 (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state7, A7, Fin.sum_univ_succ] <;> ring
      · have h := hΨ 6 (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state7, A7, Fin.sum_univ_succ] <;> ring
      · have h := hΨd t
        norm_num at h
        convert h using 1 <;> norm_num [x, state7, A7, Fin.sum_univ_succ] <;> ring
      · have h := hU 1 0 (by norm_num) (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state7, A7, Fin.sum_univ_succ] <;> ring
      · have h := hU 1 1 (by norm_num) (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state7, A7, Fin.sum_univ_succ] <;> ring
      · have h := hU 1 2 (by norm_num) (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state7, A7, Fin.sum_univ_succ] <;> ring
      · have h := hU 1 3 (by norm_num) (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state7, A7, Fin.sum_univ_succ] <;> ring
      · have h := hU 1 4 (by norm_num) (by norm_num) t
        norm_num at h
        simp only [hUb 2 4 t (by norm_num), hUb 1 5 t (by norm_num)] at h
        convert h using 1 <;> norm_num [x, state7, A7, Fin.sum_univ_succ] <;> ring
      · have h := hU 2 0 (by norm_num) (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state7, A7, Fin.sum_univ_succ] <;> ring
      · have h := hU 2 1 (by norm_num) (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state7, A7, Fin.sum_univ_succ] <;> ring
      · have h := hU 2 2 (by norm_num) (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state7, A7, Fin.sum_univ_succ] <;> ring
      · have h := hU 2 3 (by norm_num) (by norm_num) t
        norm_num at h
        simp only [hUb 3 3 t (by norm_num), hUb 2 4 t (by norm_num)] at h
        convert h using 1 <;> norm_num [x, state7, A7, Fin.sum_univ_succ] <;> ring
      · have h := hU 3 0 (by norm_num) (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state7, A7, Fin.sum_univ_succ] <;> ring
      · have h := hU 3 1 (by norm_num) (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state7, A7, Fin.sum_univ_succ] <;> ring
      · have h := hU 3 2 (by norm_num) (by norm_num) t
        norm_num at h
        simp only [hUb 4 2 t (by norm_num), hUb 3 3 t (by norm_num)] at h
        convert h using 1 <;> norm_num [x, state7, A7, Fin.sum_univ_succ] <;> ring
      · have h := hU 4 0 (by norm_num) (by norm_num) t
        norm_num at h
        convert h using 1 <;> norm_num [x, state7, A7, Fin.sum_univ_succ] <;> ring
      · have h := hU 4 1 (by norm_num) (by norm_num) t
        norm_num at h
        simp only [hUb 5 1 t (by norm_num), hUb 4 2 t (by norm_num)] at h
        convert h using 1 <;> norm_num [x, state7, A7, Fin.sum_univ_succ] <;> ring
      · have h := hU 5 0 (by norm_num) (by norm_num) t
        norm_num at h
        simp only [hUb 6 0 t (by norm_num), hUb 5 1 t (by norm_num)] at h
        convert h using 1 <;> norm_num [x, state7, A7, Fin.sum_univ_succ] <;> ring
    intro m hm hmD t ht
    interval_cases m
    · have hg := positive_chain A7 x rates7 (rows7 0) hx0 hx
        (initial7 0) (step7 0) (last7 0) t ht
      norm_num [rowEval, x, state7, rows7, Fin.sum_univ_succ] at hg
      norm_num
      linarith
    · have hg := positive_chain A7 x rates7 (rows7 1) hx0 hx
        (initial7 1) (step7 1) (last7 1) t ht
      norm_num [rowEval, x, state7, rows7, Fin.sum_univ_succ] at hg
      norm_num
      linarith
    · have hg := positive_chain A7 x rates7 (rows7 2) hx0 hx
        (initial7 2) (step7 2) (last7 2) t ht
      norm_num [rowEval, x, state7, rows7, Fin.sum_univ_succ,
        Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hg
      norm_num
      linarith
    · have hg := positive_chain A7 x rates7 (rows7 3) hx0 hx
        (initial7 3) (step7 3) (last7 3) t ht
      norm_num [rowEval, x, state7, rows7, Fin.sum_univ_succ,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] at hg
      norm_num
      linarith
    · have hg := positive_chain A7 x rates7 (rows7 4) hx0 hx
        (initial7 4) (step7 4) (last7 4) t ht
      norm_num [rowEval, x, state7, rows7, Fin.sum_univ_succ,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail] at hg
      rw [hUb 6 0 t (by norm_num), hUb 5 1 t (by norm_num)]
      norm_num
      linarith
