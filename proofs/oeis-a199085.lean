import OMAStatements.S_oeis_a199085
import Mathlib

namespace OMA.S_oeis_a199085.Proof

open scoped BigOperators Topology
open Finset PowerSeries

/-!
## Part 1: Derivatives at `1` of parenthesized power towers

For any `t : BinaryTree Unit`, `tower t` is `C^3` near `1` with
- `tower t 1 = 1`
- `deriv (tower t) 1 = 1`
- `iteratedDeriv 2 (tower t) 1 = 2 * leftDepth t`
- `iteratedDeriv 3 (tower t) 1 = 3 * f3div3 t`
where `leftDepth` and `f3div3` are purely combinatorial functions on `BinaryTree Unit`.
-/

private def leftDepth : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ l _ => leftDepth l + 1

private def f3div3 : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ l r => f3div3 l + 2 * leftDepth l + 2 * leftDepth r + 1

private lemma contDiffAt_rpow_step {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ 3 f 1) (hg : ContDiffAt ℝ 3 g 1)
    (hf1 : f 1 = 1) (hf'1 : deriv f 1 = 1) (hg1 : g 1 = 1) (hg'1 : deriv g 1 = 1) :
    ContDiffAt ℝ 3 (fun x => f x ^ g x) 1 ∧
      (f 1 ^ g 1 = 1) ∧
      deriv (fun x => f x ^ g x) 1 = 1 ∧
      iteratedDeriv 2 (fun x => f x ^ g x) 1 = iteratedDeriv 2 f 1 + 2 ∧
      iteratedDeriv 3 (fun x => f x ^ g x) 1 =
        iteratedDeriv 3 f 1 + 3 * iteratedDeriv 2 f 1 + 3 * iteratedDeriv 2 g 1 + 3 := by
  let h : ℝ → ℝ := fun x => f x ^ g x
  let u : ℝ → ℝ := fun x => g x * Real.log (f x)
  let h₀ : ℝ → ℝ := fun x => Real.exp (u x)
  let u₁ : ℝ → ℝ := fun x => deriv g x * Real.log (f x) + g x * (deriv f x / f x)
  let h₁ : ℝ → ℝ := fun x => h₀ x * u₁ x
  let u₂ : ℝ → ℝ := fun x =>
    iteratedDeriv 2 g x * Real.log (f x) +
    2 * deriv g x * (deriv f x / f x) +
    g x * ((iteratedDeriv 2 f x * f x - deriv f x ^ 2) / f x ^ 2)
  let h₂ : ℝ → ℝ := fun x => h₁ x * u₁ x + h₀ x * u₂ x
  have hpos : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < f x :=
    hf.continuousAt.eventually (Ioi_mem_nhds (by linarith : (0 : ℝ) < f 1))
  have hh_eq : h =ᶠ[𝓝 (1 : ℝ)] h₀ := by
    filter_upwards [hpos] with x hx
    exact Real.rpow_def_of_pos hx (g x) |>.trans (by simp [h₀, u, mul_comm])
  have hf_cd : ∀ᶠ x in 𝓝 (1 : ℝ), ContDiffAt ℝ 3 f x := hf.eventually (by decide)
  have hg_cd : ∀ᶠ x in 𝓝 (1 : ℝ), ContDiffAt ℝ 3 g x := hg.eventually (by decide)
  have hcd_h₀ : ContDiffAt ℝ 3 h₀ 1 :=
    (hg.mul (hf.log (by linarith : f 1 ≠ 0))).exp
  have hcd_h : ContDiffAt ℝ 3 h 1 := hcd_h₀.congr_of_eventuallyEq hh_eq
  -- Derivative helpers on ContDiffAt ℝ 3
  have hd0 : ∀ {φ : ℝ → ℝ} {x : ℝ}, ContDiffAt ℝ 3 φ x → HasDerivAt φ (deriv φ x) x :=
    fun hφ => (hφ.differentiableAt (by norm_num)).hasDerivAt
  have hcd_deriv : ∀ {φ : ℝ → ℝ} {x : ℝ} {m : ℕ}, ContDiffAt ℝ (m + 1) φ x → ContDiffAt ℝ m (deriv φ) x := by
    intro φ x m hφ
    have h1 := (contDiffWithinAt_univ.mpr hφ).derivWithin uniqueDiffOn_univ (le_refl _) (Set.mem_univ x)
    simpa [contDiffWithinAt_univ, derivWithin_univ] using h1
  have hd1 : ∀ {φ : ℝ → ℝ} {x : ℝ}, ContDiffAt ℝ 3 φ x →
      HasDerivAt (deriv φ) (iteratedDeriv 2 φ x) x := by
    intro φ x hφ
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hcd1 : ContDiffAt ℝ 2 (deriv φ) x := hcd_deriv (m := 2) hφ
    exact (hcd1.differentiableAt (by norm_num)).hasDerivAt
  have hd2 : ∀ {φ : ℝ → ℝ} {x : ℝ}, ContDiffAt ℝ 3 φ x →
      HasDerivAt (iteratedDeriv 2 φ) (iteratedDeriv 3 φ x) x := by
    intro φ x hφ
    have heq : iteratedDeriv 2 φ = deriv (deriv φ) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    have heq3 : iteratedDeriv 3 φ x = deriv (deriv (deriv φ)) x := by
      rw [iteratedDeriv_succ, heq]
    rw [heq, heq3]
    have hcd1 : ContDiffAt ℝ 2 (deriv φ) x := hcd_deriv (m := 2) hφ
    have hcd2 : ContDiffAt ℝ 1 (deriv (deriv φ)) x := hcd_deriv (m := 1) hcd1
    exact (hcd2.differentiableAt (by norm_num)).hasDerivAt
  -- Step 1: deriv u =ᶠ u₁ and deriv h₀ =ᶠ h₁ on 𝓝 1
  have hdu : ∀ᶠ x in 𝓝 (1 : ℝ), HasDerivAt u (u₁ x) x := by
    filter_upwards [hpos, hf_cd, hg_cd] with x hx hfx hgx
    have hlog : HasDerivAt (fun t => Real.log (f t)) (deriv f x / f x) x :=
      (hd0 hfx).log (ne_of_gt hx)
    exact (hd0 hgx).fun_mul hlog
  have hdh₀ : ∀ᶠ x in 𝓝 (1 : ℝ), HasDerivAt h₀ (h₁ x) x := by
    filter_upwards [hdu] with x hux
    simpa [h₀, h₁, mul_comm] using hux.exp
  have hderiv_h₀ : deriv h₀ =ᶠ[𝓝 (1 : ℝ)] h₁ := hdh₀.mono fun x hx => hx.deriv
  -- Step 2: deriv u₁ =ᶠ u₂ and deriv h₁ =ᶠ h₂ on 𝓝 1
  have hdu₁ : ∀ᶠ x in 𝓝 (1 : ℝ), HasDerivAt u₁ (u₂ x) x := by
    filter_upwards [hpos, hf_cd, hg_cd] with x hx hfx hgx
    have hfx_ne : f x ≠ 0 := ne_of_gt hx
    have hlog : HasDerivAt (fun t => Real.log (f t)) (deriv f x / f x) x :=
      (hd0 hfx).log hfx_ne
    have hdiv : HasDerivAt (fun t => deriv f t / f t)
        ((iteratedDeriv 2 f x * f x - deriv f x ^ 2) / f x ^ 2) x := by
      have := (hd1 hfx).fun_div (hd0 hfx) hfx_ne
      simpa [sq] using this
    have ht1 := (hd1 hgx).fun_mul hlog
    have ht2 := (hd0 hgx).fun_mul hdiv
    have hsum := ht1.fun_add ht2
    have hval : iteratedDeriv 2 g x * Real.log (f x) + deriv g x * (deriv f x / f x) +
        (deriv g x * (deriv f x / f x) + g x * ((iteratedDeriv 2 f x * f x - deriv f x ^ 2) / f x ^ 2)) =
        u₂ x := by dsimp only [u₂]; ring
    rw [hval] at hsum
    exact hsum
  have hdh₁ : ∀ᶠ x in 𝓝 (1 : ℝ), HasDerivAt h₁ (h₂ x) x := by
    filter_upwards [hdh₀, hdu₁] with x hhx hux
    exact hhx.fun_mul hux
  have hderiv_h₁ : deriv h₁ =ᶠ[𝓝 (1 : ℝ)] h₂ := hdh₁.mono fun x hx => hx.deriv
  -- Step 3: evaluate h₀, u₁, h₁, u₂, h₂ at 1 and differentiate h₂ at 1!
  have hu_1 : u 1 = 0 := by simp [u, hf1, hg1]
  have hh₀_1 : h₀ 1 = 1 := by simp [h₀, hu_1]
  have hu₁_1 : u₁ 1 = 1 := by simp [u₁, hf1, hf'1, hg1, hg'1]
  have hh₁_1 : h₁ 1 = 1 := by simp [h₁, hh₀_1, hu₁_1]
  have hu₂_1 : u₂ 1 = iteratedDeriv 2 f 1 + 1 := by
    simp [u₂, hf1, hf'1, hg1, hg'1]; ring
  have hh₂_1 : h₂ 1 = iteratedDeriv 2 f 1 + 2 := by
    simp [h₂, hh₁_1, hu₁_1, hh₀_1, hu₂_1]; ring
  have hdu₂_1 : HasDerivAt u₂ (iteratedDeriv 3 f 1 + 3 * iteratedDeriv 2 g 1 - 1) 1 := by
    have hf1_ne : f 1 ≠ 0 := by linarith
    have hlog1 : HasDerivAt (fun t => Real.log (f t)) 1 1 := by
      have := (hd0 hf).log hf1_ne
      simpa [hf1, hf'1] using this
    have hdiv1 : HasDerivAt (fun t => deriv f t / f t) (iteratedDeriv 2 f 1 - 1) 1 := by
      have := (hd1 hf).fun_div (hd0 hf) hf1_ne
      simpa [hf1, hf'1] using this
    have hterm1 : HasDerivAt (fun t => iteratedDeriv 2 g t * Real.log (f t))
        (iteratedDeriv 2 g 1) 1 := by
      have := (hd2 hg).fun_mul hlog1
      simpa [hf1] using this
    have hterm2 : HasDerivAt (fun t => 2 * deriv g t * (deriv f t / f t))
        (2 * iteratedDeriv 2 g 1 + 2 * (iteratedDeriv 2 f 1 - 1)) 1 := by
      have h2g : HasDerivAt (fun t => 2 * deriv g t) (2 * iteratedDeriv 2 g 1) 1 :=
        (hd1 hg).const_mul 2
      have := h2g.fun_mul hdiv1
      simpa [hf1, hf'1, hg'1] using this
    have hnum : HasDerivAt (fun t => iteratedDeriv 2 f t * f t - deriv f t ^ 2)
        (iteratedDeriv 3 f 1 - iteratedDeriv 2 f 1) 1 := by
      have ha := (hd2 hf).fun_mul (hd0 hf)
      have hb := (hd1 hf).fun_pow 2
      have hsub := ha.fun_sub hb
      have hv : iteratedDeriv 3 f 1 * f 1 + iteratedDeriv 2 f 1 * deriv f 1 -
          ↑(2 : ℕ) * deriv f 1 ^ (2 - 1) * iteratedDeriv 2 f 1 =
          iteratedDeriv 3 f 1 - iteratedDeriv 2 f 1 := by
        simp only [hf1, hf'1]; norm_num; ring
      rw [hv] at hsub
      exact hsub
    have hden : HasDerivAt (fun t => f t ^ 2) 2 1 := by
      have := (hd0 hf).fun_pow 2
      simpa [hf1, hf'1] using this
    have hquot : HasDerivAt (fun t => (iteratedDeriv 2 f t * f t - deriv f t ^ 2) / f t ^ 2)
        (iteratedDeriv 3 f 1 - 3 * iteratedDeriv 2 f 1 + 2) 1 := by
      have hq := hnum.fun_div hden (by rw [hf1]; norm_num)
      have hv : ((iteratedDeriv 3 f 1 - iteratedDeriv 2 f 1) * f 1 ^ 2 -
          (iteratedDeriv 2 f 1 * f 1 - deriv f 1 ^ 2) * 2) / (f 1 ^ 2) ^ 2 =
          iteratedDeriv 3 f 1 - 3 * iteratedDeriv 2 f 1 + 2 := by
        simp only [hf1, hf'1]; ring
      rw [hv] at hq
      exact hq
    have hterm3 : HasDerivAt
        (fun t => g t * ((iteratedDeriv 2 f t * f t - deriv f t ^ 2) / f t ^ 2))
        (iteratedDeriv 3 f 1 - 2 * iteratedDeriv 2 f 1 + 1) 1 := by
      have hm := (hd0 hg).fun_mul hquot
      have hv : deriv g 1 * ((iteratedDeriv 2 f 1 * f 1 - deriv f 1 ^ 2) / f 1 ^ 2) +
          g 1 * (iteratedDeriv 3 f 1 - 3 * iteratedDeriv 2 f 1 + 2) =
          iteratedDeriv 3 f 1 - 2 * iteratedDeriv 2 f 1 + 1 := by
        simp only [hf1, hf'1, hg1, hg'1]; ring
      rw [hv] at hm
      exact hm
    have htot := (hterm1.fun_add hterm2).fun_add hterm3
    have hv : iteratedDeriv 2 g 1 + (2 * iteratedDeriv 2 g 1 + 2 * (iteratedDeriv 2 f 1 - 1)) +
        (iteratedDeriv 3 f 1 - 2 * iteratedDeriv 2 f 1 + 1) =
        iteratedDeriv 3 f 1 + 3 * iteratedDeriv 2 g 1 - 1 := by ring
    rw [hv] at htot
    exact htot
  have hdh₂_1 : HasDerivAt h₂
      (iteratedDeriv 3 f 1 + 3 * iteratedDeriv 2 f 1 + 3 * iteratedDeriv 2 g 1 + 3) 1 := by
    have h1 := hdh₁.self_of_nhds
    have h2 := hdu₁.self_of_nhds
    have h0 := hdh₀.self_of_nhds
    have htot := (h1.fun_mul h2).fun_add (h0.fun_mul hdu₂_1)
    have hv : h₂ 1 * u₁ 1 + h₁ 1 * u₂ 1 +
        (h₁ 1 * u₂ 1 + h₀ 1 * (iteratedDeriv 3 f 1 + 3 * iteratedDeriv 2 g 1 - 1)) =
        iteratedDeriv 3 f 1 + 3 * iteratedDeriv 2 f 1 + 3 * iteratedDeriv 2 g 1 + 3 := by
      rw [hh₂_1, hu₁_1, hh₁_1, hu₂_1, hh₀_1]; ring
    rw [hv] at htot
    exact htot
  -- Assemble all 5 conclusions!
  refine ⟨hcd_h, by simp [hf1, hg1], ?_, ?_, ?_⟩
  · rw [hh_eq.deriv_eq, hderiv_h₀.self_of_nhds, hh₁_1]
  · rw [hh_eq.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one,
      hderiv_h₀.deriv_eq, hderiv_h₁.self_of_nhds, hh₂_1]
  · rw [hh_eq.iteratedDeriv_eq 3, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    have h2eq : deriv (deriv h₀) =ᶠ[𝓝 (1 : ℝ)] h₂ :=
      hderiv_h₀.deriv.trans hderiv_h₁
    rw [h2eq.deriv_eq, hdh₂_1.deriv]

private lemma tower_derivs (t : BinaryTree Unit) :
    ContDiffAt ℝ 3 (tower t) 1 ∧
      tower t 1 = 1 ∧
      deriv (tower t) 1 = 1 ∧
      iteratedDeriv 2 (tower t) 1 = 2 * (leftDepth t : ℝ) ∧
      iteratedDeriv 3 (tower t) 1 = 3 * (f3div3 t : ℝ) := by
  induction t with
  | nil =>
    refine ⟨contDiffAt_id, rfl, congrFun deriv_id'' 1, ?_, ?_⟩
    · change iteratedDeriv 2 (fun x : ℝ => x) 1 = 2 * (leftDepth .nil : ℝ)
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have h1 : deriv (fun x : ℝ => x) = fun _ => (1 : ℝ) := deriv_id''
      rw [h1, deriv_const]; simp [leftDepth]
    · change iteratedDeriv 3 (fun x : ℝ => x) 1 = 3 * (f3div3 .nil : ℝ)
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
      have h1 : deriv (fun x : ℝ => x) = fun _ => (1 : ℝ) := deriv_id''
      have h2 : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => (0 : ℝ) := funext fun x => deriv_const x (1 : ℝ)
      rw [h1, h2, deriv_const]; simp [f3div3]
  | node _ l r ihl ihr =>
    rcases ihl with ⟨hl_cd, hl1, hl'1, hl2, hl3⟩
    rcases ihr with ⟨hr_cd, hr1, hr'1, hr2, hr3⟩
    have hstep := contDiffAt_rpow_step hl_cd hr_cd hl1 hl'1 hr1 hr'1
    rcases hstep with ⟨hcd, h1, h'1, h2, h3⟩
    refine ⟨hcd, h1, h'1, ?_, ?_⟩
    · change iteratedDeriv 2 (fun x => tower l x ^ tower r x) 1 = 2 * (leftDepth (.node () l r) : ℝ)
      rw [h2, hl2]; simp only [leftDepth, Nat.cast_add, Nat.cast_one]; ring
    · change iteratedDeriv 3 (fun x => tower l x ^ tower r x) 1 = 3 * (f3div3 (.node () l r) : ℝ)
      rw [h3, hl3, hl2, hr2]
      simp only [f3div3, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring

/-!
## Part 2: Combinatorial characterization of `f3div3` on `treesOfNumNodesEq m`
-/

private def targetSet (m : ℕ) : Finset ℕ :=
  if m = 0 then {0}
  else insert (m ^ 2)
    ((Finset.Icc 1 (m - 1)).biUnion fun k =>
      (Finset.Icc 1 (m - k)).image fun s => k ^ 2 + 2 * s)

private def leftSpine : ℕ → BinaryTree Unit
  | 0 => .nil
  | n + 1 => .node () (leftSpine n) .nil

private lemma leftSpine_numNodes (n : ℕ) : (leftSpine n).numNodes = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [leftSpine, BinaryTree.numNodes, ih]

private lemma leftSpine_leftDepth (n : ℕ) : leftDepth (leftSpine n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [leftSpine, leftDepth, ih]

private lemma leftSpine_f3div3 (n : ℕ) : f3div3 (leftSpine n) = n ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [leftSpine, f3div3, ih, leftSpine_leftDepth, leftDepth]
    ring

private def rightSpine : ℕ → BinaryTree Unit
  | 0 => .nil
  | n + 1 => .node () .nil (rightSpine n)

private lemma rightSpine_numNodes (n : ℕ) : (rightSpine n).numNodes = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rightSpine, BinaryTree.numNodes, ih]

private lemma rightSpine_leftDepth (n : ℕ) (hn : 1 ≤ n) : leftDepth (rightSpine n) = 1 := by
  cases n with
  | zero => omega
  | succ n => rfl

private lemma exists_tree_with_leftDepth {m s : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m) :
    ∃ t : BinaryTree Unit, t.numNodes = m ∧ leftDepth t = s := by
  -- Attach leftSpine (s - 1) on the left and rightSpine (m - s) on the right of a root node!
  refine ⟨.node () (leftSpine (s - 1)) (rightSpine (m - s)), ?_, ?_⟩
  · simp [BinaryTree.numNodes, leftSpine_numNodes, rightSpine_numNodes]; omega
  · simp [leftDepth, leftSpine_leftDepth]; omega

private lemma leftDepth_bounds (t : BinaryTree Unit) :
    (t.numNodes = 0 → leftDepth t = 0) ∧
    (1 ≤ t.numNodes → 1 ≤ leftDepth t ∧ leftDepth t ≤ t.numNodes) := by
  induction t with
  | nil => simp [BinaryTree.numNodes, leftDepth]
  | node _ l r ihl _ =>
    refine ⟨fun h => by simp [BinaryTree.numNodes] at h, fun _ => ?_⟩
    simp only [BinaryTree.numNodes, leftDepth]
    by_cases hl : l.numNodes = 0
    · have := ihl.1 hl; omega
    · have := ihl.2 (by omega); omega

private lemma f3div3_mem_pair (t : BinaryTree Unit) (hm : 1 ≤ t.numNodes) :
    (leftDepth t = t.numNodes ∧ f3div3 t = t.numNodes ^ 2) ∨
    (1 ≤ leftDepth t ∧ leftDepth t < t.numNodes ∧
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ t.numNodes - leftDepth t ∧ f3div3 t = leftDepth t ^ 2 + 2 * s) := by
  induction t with
  | nil => simp [BinaryTree.numNodes] at hm
  | node _ l r ihl _ =>
    simp only [BinaryTree.numNodes, leftDepth, f3div3] at hm ⊢
    by_cases hl : l.numNodes = 0
    · have hld : leftDepth l = 0 := (leftDepth_bounds l).1 hl
      have hlnil : l = .nil := by cases l with | nil => rfl | node _ _ _ => simp [BinaryTree.numNodes] at hl
      subst hlnil
      simp only [leftDepth, f3div3, BinaryTree.numNodes] at *
      by_cases hr : r.numNodes = 0
      · left
        have hrd := (leftDepth_bounds r).1 hr
        rw [hr, hrd]; simp
      · right
        have hrb := (leftDepth_bounds r).2 (by omega)
        refine ⟨by omega, by omega, leftDepth r, hrb.1, by omega, by ring⟩
    · rcases ihl (by omega) with ⟨hkl, hfl⟩ | ⟨hk1, hkl, s₀, hs01, hs0u, hfl⟩
      · by_cases hr : r.numNodes = 0
        · left
          have hrd := (leftDepth_bounds r).1 hr
          refine ⟨by omega, ?_⟩
          rw [hfl, hkl, hr, hrd]; ring
        · right
          have hrb := (leftDepth_bounds r).2 (by omega)
          refine ⟨by omega, by omega, leftDepth r, hrb.1, by omega, ?_⟩
          rw [hfl, hkl]; ring
      · right
        have hrb : leftDepth r ≤ r.numNodes := by
          by_cases hr : r.numNodes = 0
          · rw [(leftDepth_bounds r).1 hr]; omega
          · exact ((leftDepth_bounds r).2 (by omega)).2
        refine ⟨by omega, by omega, s₀ + leftDepth r, by omega, by omega, ?_⟩
        rw [hfl]; ring

private lemma image_f3div3_eq_targetSet (m : ℕ) :
    (BinaryTree.treesOfNumNodesEq m).image f3div3 = targetSet m := by
  ext v
  simp only [mem_image, BinaryTree.mem_treesOfNumNodesEq, targetSet]
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceIte, mem_singleton]
    constructor
    · rintro ⟨t, ht, rfl⟩
      cases t with
      | nil => rfl
      | node _ _ _ => simp [BinaryTree.numNodes] at ht
    · rintro rfl; exact ⟨.nil, rfl, rfl⟩
  · rw [if_neg hm]
    simp only [mem_insert, mem_biUnion, mem_Icc, mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases f3div3_mem_pair t (by omega) with ⟨_, hsq⟩ | ⟨hk1, hkm, s, hs1, hsu, hval⟩
      · left; rw [ht] at hsq; exact hsq
      · right; rw [ht] at hkm hsu
        exact ⟨leftDepth t, ⟨hk1, by omega⟩, s, ⟨hs1, hsu⟩, hval.symm⟩
    · rintro (rfl | ⟨k, ⟨hk1, hkm⟩, s, ⟨hs1, hsu⟩, rfl⟩)
      · exact ⟨leftSpine m, leftSpine_numNodes m, leftSpine_f3div3 m⟩
      · rcases exists_tree_with_leftDepth (m := m - k) (s := s) hs1 hsu with ⟨r, hrn, hrd⟩
        refine ⟨.node () (leftSpine (k - 1)) r, ?_, ?_⟩
        · simp [BinaryTree.numNodes, leftSpine_numNodes, hrn]; omega
        · simp only [f3div3, leftSpine_f3div3, leftSpine_leftDepth, hrd]
          have : k = (k - 1) + 1 := by omega
          conv_rhs => rw [this]
          ring

private lemma a_eq_targetSet_card (n : ℕ) (hn : 1 ≤ n) :
    a n = (targetSet (n - 1)).card := by
  unfold a
  rw [← image_f3div3_eq_targetSet (n - 1)]
  have heq : (BinaryTree.treesOfNumNodesEq (n - 1)).image (fun t => iteratedDeriv 3 (tower t) 1) =
      ((BinaryTree.treesOfNumNodesEq (n - 1)).image f3div3).image (fun k : ℕ => (3 : ℝ) * (k : ℝ)) := by
    rw [Finset.image_image]
    refine Finset.image_congr fun t _ => (tower_derivs t).2.2.2.2
  rw [heq]
  refine Finset.card_image_of_injective _ fun x y hxy => ?_
  have h1 : (x : ℝ) = (y : ℝ) := by linarith
  exact_mod_cast h1

/-!
## Part 3: Exact cardinality `(targetSet (n - 1)).card = (n^2 - 3) / 3` for `n ≥ 4`
-/

private lemma card_targetSet_small :
    (targetSet 0).card = 1 ∧ (targetSet 1).card = 1 ∧ (targetSet 2).card = 2 := by
  decide

private lemma targetSet_even_odd_split (m : ℕ) (hm : 3 ≤ m) :
    (targetSet m).card =
      ((targetSet m).filter fun v => v % 2 = 0).card +
      ((targetSet m).filter fun v => v % 2 = 1).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext v; simp only [mem_union, mem_filter]
    constructor
    · intro hv; by_cases h : v % 2 = 0
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr ⟨hv, by omega⟩
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega

set_option maxHeartbeats 800000 in
private lemma card_even_part (n : ℕ) (hn : 4 ≤ n) :
    ((targetSet (n - 1)).filter fun v => v % 2 = 0).card =
      let top := min ((n - 3) / 6 + 1) ((n - 2) / 2)
      (2 * top ^ 2 - 2 * top + n - 3) +
      (∑ j ∈ Finset.Icc (top + 1) ((n - 2) / 2), (n - 1 - 2 * j)) +
      (if n % 2 = 1 then 1 else 0) := by
  let m := n - 1
  have hm : 3 ≤ m := by omega
  let ev : Finset ℕ := ((targetSet m).filter fun v => v % 2 = 0).image (· / 2)
  have hcard_ev : ((targetSet m).filter fun v => v % 2 = 0).card = ev.card := by
    refine (Finset.card_image_of_injOn ?_).symm
    intro a ha b hb hab
    have ha2 := (mem_filter.mp ha).2
    have hb2 := (mem_filter.mp hb).2
    dsimp only at hab; omega
  rw [hcard_ev]
  have hev_mem : ∀ u : ℕ, u ∈ ev ↔
      (n % 2 = 1 ∧ u = m ^ 2 / 2) ∨
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ (n - 2) / 2 ∧ 2 * j ^ 2 + 1 ≤ u ∧ u ≤ 2 * j ^ 2 - 2 * j + n - 1 := by
    intro u
    simp only [ev, mem_image, mem_filter, targetSet, if_neg (show m ≠ 0 by omega),
      mem_insert, mem_biUnion, mem_Icc]
    constructor
    · rintro ⟨v, ⟨rfl | ⟨k, ⟨hk1, hkm⟩, s, ⟨hs1, hsu⟩, rfl⟩, hv2⟩, rfl⟩
      · left
        have hm2 : m % 2 = 0 := by
          have hsq : m ^ 2 = m * m := sq m
          rw [hsq, Nat.mul_mod] at hv2
          have := Nat.mod_lt m (by norm_num : 0 < 2)
          interval_cases (m % 2) <;> simp_all
        exact ⟨by omega, rfl⟩
      · right
        have hk2 : k % 2 = 0 := by
          have hsq : k ^ 2 = k * k := sq k
          rw [hsq, Nat.add_mod, Nat.mul_mod] at hv2
          have := Nat.mod_lt k (by norm_num : 0 < 2)
          interval_cases (k % 2) <;> simp_all
        refine ⟨k / 2, by omega, by omega, ?_, ?_⟩
        · have hk_eq : k = 2 * (k / 2) := by omega
          have h1 : k ^ 2 + 2 * s = 2 * (2 * (k / 2) ^ 2 + s) := by
            conv_lhs => rw [hk_eq]
            ring
          rw [h1, Nat.mul_div_cancel_left _ (by norm_num)]
          omega
        · have hk_eq : k = 2 * (k / 2) := by omega
          have h1 : k ^ 2 + 2 * s = 2 * (2 * (k / 2) ^ 2 + s) := by
            conv_lhs => rw [hk_eq]
            ring
          rw [h1, Nat.mul_div_cancel_left _ (by norm_num)]
          have : 2 * (k / 2) ≤ 2 * (k / 2) ^ 2 := by nlinarith
          omega
    · rintro (⟨hn1, rfl⟩ | ⟨j, hj1, hju, hu1, hu2⟩)
      · refine ⟨m ^ 2, ⟨Or.inl rfl, ?_⟩, rfl⟩
        have hm_eq : m = 2 * (m / 2) := by omega
        have hsq : m ^ 2 = 2 * (2 * (m / 2) ^ 2) := by
          conv_lhs => rw [hm_eq]
          ring
        rw [hsq]; omega
      · refine ⟨2 * u, ⟨Or.inr ⟨2 * j, ⟨by omega, by omega⟩, u - 2 * j ^ 2, ⟨by omega, ?_⟩, ?_⟩, by omega⟩, by omega⟩
        · have : 2 * j ≤ 2 * j ^ 2 := by nlinarith
          omega
        · have hsq : (2 * j) ^ 2 = 4 * j ^ 2 := by ring
          rw [hsq]; omega
  let top := min ((n - 3) / 6 + 1) ((n - 2) / 2)
  have htop1 : 1 ≤ top := by dsimp [top]; omega
  have htop_le1 : top ≤ (n - 3) / 6 + 1 := min_le_left _ _
  have htop_le2 : top ≤ (n - 2) / 2 := min_le_right _ _
  let A : Finset ℕ := Finset.Icc 3 (2 * top ^ 2 - 2 * top + n - 1)
  let B : Finset ℕ := (Finset.Icc (top + 1) ((n - 2) / 2)).biUnion fun j =>
    Finset.Icc (2 * j ^ 2 + 1) (2 * j ^ 2 - 2 * j + n - 1)
  let C : Finset ℕ := if n % 2 = 1 then {m ^ 2 / 2} else ∅
  have hev_eq : ev = A ∪ B ∪ C := by
    ext u
    rw [hev_mem, mem_union, mem_union]
    simp only [A, B, C, mem_Icc, mem_biUnion]
    have hC : (u ∈ if n % 2 = 1 then ({m ^ 2 / 2} : Finset ℕ) else ∅) ↔ (n % 2 = 1 ∧ u = m ^ 2 / 2) := by
      split_ifs with h <;> simp [h]
    rw [hC]
    have hmerge : (∃ j, 1 ≤ j ∧ j ≤ top ∧ 2 * j ^ 2 + 1 ≤ u ∧ u ≤ 2 * j ^ 2 - 2 * j + n - 1) ↔
        3 ≤ u ∧ u ≤ 2 * top ^ 2 - 2 * top + n - 1 := by
      constructor
      · rintro ⟨j, hj1, hjtop, hu1, hu2⟩
        have h1 : 3 ≤ 2 * j ^ 2 + 1 := by nlinarith
        have h2 : 2 * j ^ 2 - 2 * j ≤ 2 * top ^ 2 - 2 * top := by
          have : 2 * j ≤ 2 * j ^ 2 := by nlinarith
          have : 2 * top ≤ 2 * top ^ 2 := by nlinarith
          have : 2 * j ^ 2 + 2 * top ≤ 2 * top ^ 2 + 2 * j := by nlinarith
          omega
        omega
      · rintro ⟨hu3, hutop⟩
        have hstep : ∀ t : ℕ, 1 ≤ t → t ≤ top → 3 ≤ u → u ≤ 2 * t ^ 2 - 2 * t + n - 1 →
            ∃ j, 1 ≤ j ∧ j ≤ t ∧ 2 * j ^ 2 + 1 ≤ u ∧ u ≤ 2 * j ^ 2 - 2 * j + n - 1 := by
          intro t
          induction t with
          | zero => intro h; omega
          | succ t iht =>
            intro _ httop _ hut
            by_cases ht0 : t = 0
            · subst ht0; exact ⟨1, le_refl 1, le_refl 1, by omega, by omega⟩
            · by_cases hu_hi : 2 * (t + 1) ^ 2 + 1 ≤ u
              · exact ⟨t + 1, by omega, le_refl _, hu_hi, hut⟩
              · have h6 : 6 * t + 3 ≤ n := by
                  have h1 : t ≤ (n - 3) / 6 := Nat.le_of_add_le_add_right (le_trans httop htop_le1)
                  have h2 := Nat.mul_div_le (n - 3) 6
                  exact Nat.add_le_of_le_sub (by omega) (le_trans (Nat.mul_le_mul_left 6 h1) h2)
                have hle_prev : u ≤ 2 * t ^ 2 - 2 * t + n - 1 := by
                  have hsub : 2 * t ≤ 2 * t ^ 2 := by nlinarith
                  have hadd : 2 * (t + 1) ^ 2 + 2 * t + 1 ≤ 2 * t ^ 2 + n := by nlinarith only [h6]
                  omega
                rcases iht (by omega) (by omega) hu3 hle_prev with ⟨j, hj1, hjt, h1, h2⟩
                exact ⟨j, hj1, by omega, h1, h2⟩
        exact hstep top htop1 (le_refl top) hu3 hutop
    constructor
    · rintro (hsq | ⟨j, hj1, hju, h1, h2⟩)
      · exact Or.inr hsq
      · left
        by_cases hjtop : j ≤ top
        · left; exact hmerge.mp ⟨j, hj1, hjtop, h1, h2⟩
        · right; exact ⟨j, ⟨by omega, hju⟩, h1, h2⟩
    · rintro ((hA | ⟨j, ⟨hj1, hju⟩, h1, h2⟩) | hsq)
      · rcases hmerge.mpr hA with ⟨j, hj1, hjtop, h1, h2⟩
        exact Or.inr ⟨j, hj1, le_trans hjtop htop_le2, h1, h2⟩
      · exact Or.inr ⟨j, by omega, hju, h1, h2⟩
      · exact Or.inl hsq
  have hdisj_AB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro u huA huB
    simp only [A, B, mem_Icc, mem_biUnion] at huA huB
    rcases huB with ⟨j, ⟨hj1, hju⟩, hu1, _⟩
    have htop_eq : top = (n - 3) / 6 + 1 := by dsimp [top] at *; omega
    have h6 : n ≤ 6 * top + 2 := by omega
    clear A B C ev hev_mem hev_eq hcard_ev
    have hsub : 2 * top ≤ 2 * top ^ 2 := by nlinarith only [htop1]
    have hadd : 2 * top ^ 2 + n < 2 * (top + 1) ^ 2 + 1 + 2 * top + 1 := by nlinarith only [h6]
    have h2 : 2 * (top + 1) ^ 2 + 1 ≤ 2 * j ^ 2 + 1 := by nlinarith only [hj1]
    omega
  have hdisj_ABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro u huAB huC
    by_cases hn1 : n % 2 = 1
    · simp only [C, if_pos hn1, mem_singleton] at huC
      subst huC
      have hlt : ∀ x ∈ A ∪ B, x < m ^ 2 / 2 := by
        intro x hx
        have hex : ∃ j, 1 ≤ j ∧ j ≤ (n - 2) / 2 ∧ x ≤ 2 * j ^ 2 - 2 * j + n - 1 := by
          rcases mem_union.mp hx with hxA | hxB
          · simp only [A, mem_Icc] at hxA
            exact ⟨top, htop1, htop_le2, hxA.2⟩
          · simp only [B, mem_biUnion, mem_Icc] at hxB
            rcases hxB with ⟨j, ⟨hj1, hju⟩, _, hx2⟩
            exact ⟨j, by omega, hju, hx2⟩
        rcases hex with ⟨j, hj1, hju, hle⟩
        have hm_eq : m = 2 * ((n - 1) / 2) := by omega
        have hn_eq : n = 2 * ((n - 1) / 2) + 1 := by omega
        have hj_add : j + 1 ≤ (n - 1) / 2 := by omega
        have hsq : m ^ 2 / 2 = 2 * ((n - 1) / 2) ^ 2 := by
          rw [hm_eq]; have : (2 * ((n - 1) / 2)) ^ 2 = 2 * (2 * ((n - 1) / 2) ^ 2) := by ring
          rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
        rw [hsq]
        have hsub : 2 * j ≤ 2 * j ^ 2 := by nlinarith only [hj1]
        have hadd : 2 * j ^ 2 + n < 2 * ((n - 1) / 2) ^ 2 + 2 * j + 1 := by nlinarith only [hj_add, hn_eq, hj1]
        omega
      exact lt_irrefl _ (hlt _ huAB)
    · simp [C, hn1] at huC
  have hdisj_B : (Finset.Icc (top + 1) ((n - 2) / 2) : Set ℕ).PairwiseDisjoint
      (fun j => Finset.Icc (2 * j ^ 2 + 1) (2 * j ^ 2 - 2 * j + n - 1)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, mem_Icc] at ha hb
    have htop_eq : top = (n - 3) / 6 + 1 := by dsimp [top] at *; omega
    have h6 : n ≤ 6 * top + 2 := by omega
    rw [Function.onFun, Finset.disjoint_left]
    intro u hua hub
    simp only [mem_Icc] at hua hub
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have ha1 : 1 ≤ a := by omega
      have hna : n ≤ 6 * a := by omega
      have hle : a + 1 ≤ b := hlt
      have hsub : 2 * a ≤ 2 * a ^ 2 := by nlinarith only [ha1]
      have hadd : 2 * a ^ 2 + n < 2 * b ^ 2 + 1 + 2 * a + 1 := by nlinarith only [hna, hle]
      omega
    · have hb1 : 1 ≤ b := by omega
      have hnb : n ≤ 6 * b := by omega
      have hle : b + 1 ≤ a := hgt
      have hsub : 2 * b ≤ 2 * b ^ 2 := by nlinarith only [hb1]
      have hadd : 2 * b ^ 2 + n < 2 * a ^ 2 + 1 + 2 * b + 1 := by nlinarith only [hnb, hle]
      omega
  rw [hev_eq, Finset.card_union_of_disjoint hdisj_ABC, Finset.card_union_of_disjoint hdisj_AB,
    Finset.card_biUnion hdisj_B]
  -- Compute cards of A, B blocks, and C!
  have hcardA : A.card = 2 * top ^ 2 - 2 * top + n - 3 := by
    dsimp only [A]; rw [Nat.card_Icc]
    have : 2 * top ≤ 2 * top ^ 2 := by nlinarith
    omega
  have hcardB : ∀ j ∈ Finset.Icc (top + 1) ((n - 2) / 2),
      (Finset.Icc (2 * j ^ 2 + 1) (2 * j ^ 2 - 2 * j + n - 1)).card = n - 1 - 2 * j := by
    intro j hj; simp only [mem_Icc] at hj
    rw [Nat.card_Icc]
    have : 2 * j ≤ 2 * j ^ 2 := by nlinarith
    omega
  have hcardC : C.card = if n % 2 = 1 then 1 else 0 := by
    dsimp only [C]; split_ifs <;> simp
  rw [hcardA, Finset.sum_congr rfl hcardB, hcardC]

private lemma card_odd_part (n : ℕ) (hn : 4 ≤ n) :
    ((targetSet (n - 1)).filter fun v => v % 2 = 1).card =
      let top := min (n / 6) ((n - 3) / 2)
      (2 * top ^ 2 + n - 2) +
      (∑ j ∈ Finset.Icc (top + 1) ((n - 3) / 2), (n - 2 - 2 * j)) +
      (if n % 2 = 0 then 1 else 0) := by
  let m := n - 1
  have hm : 3 ≤ m := by omega
  let od : Finset ℕ := ((targetSet m).filter fun v => v % 2 = 1).image (fun v => (v - 1) / 2)
  have hcard_od : ((targetSet m).filter fun v => v % 2 = 1).card = od.card := by
    refine (Finset.card_image_of_injOn ?_).symm
    intro a ha b hb hab
    have ha2 := (mem_filter.mp ha).2
    have hb2 := (mem_filter.mp hb).2
    dsimp only at hab; omega
  rw [hcard_od]
  have hod_mem : ∀ u : ℕ, u ∈ od ↔
      (n % 2 = 0 ∧ u = (m ^ 2 - 1) / 2) ∨
      ∃ j : ℕ, j ≤ (n - 3) / 2 ∧ 2 * j ^ 2 + 2 * j + 1 ≤ u ∧ u ≤ 2 * j ^ 2 + n - 2 := by
    intro u
    simp only [od, mem_image, mem_filter, targetSet, if_neg (show m ≠ 0 by omega),
      mem_insert, mem_biUnion, mem_Icc]
    constructor
    · rintro ⟨v, ⟨rfl | ⟨k, ⟨hk1, hkm⟩, s, ⟨hs1, hsu⟩, rfl⟩, hv2⟩, rfl⟩
      · left
        have hm2 : m % 2 = 1 := by
          have hsq : m ^ 2 = m * m := sq m
          rw [hsq, Nat.mul_mod] at hv2
          have := Nat.mod_lt m (by norm_num : 0 < 2)
          interval_cases (m % 2) <;> simp_all
        exact ⟨by omega, rfl⟩
      · right
        have hk2 : k % 2 = 1 := by
          have hsq : k ^ 2 = k * k := sq k
          rw [hsq, Nat.add_mod, Nat.mul_mod] at hv2
          have := Nat.mod_lt k (by norm_num : 0 < 2)
          interval_cases (k % 2) <;> simp_all
        refine ⟨(k - 1) / 2, by omega, ?_, ?_⟩
        · have hk_eq : k = 2 * ((k - 1) / 2) + 1 := by omega
          have h1 : k ^ 2 + 2 * s - 1 = 2 * (2 * ((k - 1) / 2) ^ 2 + 2 * ((k - 1) / 2) + s) := by
            have hsq : k ^ 2 = 4 * ((k - 1) / 2) ^ 2 + 4 * ((k - 1) / 2) + 1 := by
              conv_lhs => rw [hk_eq]
              ring
            omega
          rw [h1, Nat.mul_div_cancel_left _ (by norm_num)]
          omega
        · have hk_eq : k = 2 * ((k - 1) / 2) + 1 := by omega
          have h1 : k ^ 2 + 2 * s - 1 = 2 * (2 * ((k - 1) / 2) ^ 2 + 2 * ((k - 1) / 2) + s) := by
            have hsq : k ^ 2 = 4 * ((k - 1) / 2) ^ 2 + 4 * ((k - 1) / 2) + 1 := by
              conv_lhs => rw [hk_eq]
              ring
            omega
          rw [h1, Nat.mul_div_cancel_left _ (by norm_num)]
          omega
    · rintro (⟨hn0, rfl⟩ | ⟨j, hju, hu1, hu2⟩)
      · refine ⟨m ^ 2, ⟨Or.inl rfl, ?_⟩, rfl⟩
        have hm_eq : m = 2 * (m / 2) + 1 := by omega
        have hsq : m ^ 2 = 2 * (2 * (m / 2) ^ 2 + 2 * (m / 2)) + 1 := by
          conv_lhs => rw [hm_eq]
          ring
        rw [hsq]; omega
      · refine ⟨2 * u + 1, ⟨Or.inr ⟨2 * j + 1, ⟨by omega, by omega⟩,
          u - (2 * j ^ 2 + 2 * j), ⟨by omega, by omega⟩, ?_⟩, by omega⟩, by omega⟩
        have : (2 * j + 1) ^ 2 + 2 * (u - (2 * j ^ 2 + 2 * j)) = 2 * u + 1 := by
          have : 2 * j ^ 2 + 2 * j ≤ u := by omega
          have hsq : (2 * j + 1) ^ 2 = 4 * j ^ 2 + 4 * j + 1 := by ring
          omega
        exact this
  let top := min (n / 6) ((n - 3) / 2)
  have htop_le1 : top ≤ n / 6 := min_le_left _ _
  have htop_le2 : top ≤ (n - 3) / 2 := min_le_right _ _
  let A : Finset ℕ := Finset.Icc 1 (2 * top ^ 2 + n - 2)
  let B : Finset ℕ := (Finset.Icc (top + 1) ((n - 3) / 2)).biUnion fun j =>
    Finset.Icc (2 * j ^ 2 + 2 * j + 1) (2 * j ^ 2 + n - 2)
  let C : Finset ℕ := if n % 2 = 0 then {(m ^ 2 - 1) / 2} else ∅
  have hod_eq : od = A ∪ B ∪ C := by
    ext u
    rw [hod_mem, mem_union, mem_union]
    simp only [A, B, C, mem_Icc, mem_biUnion]
    have hC : (u ∈ if n % 2 = 0 then ({(m ^ 2 - 1) / 2} : Finset ℕ) else ∅) ↔
        (n % 2 = 0 ∧ u = (m ^ 2 - 1) / 2) := by
      split_ifs with h <;> simp [h]
    rw [hC]
    have hmerge : (∃ j, j ≤ top ∧ 2 * j ^ 2 + 2 * j + 1 ≤ u ∧ u ≤ 2 * j ^ 2 + n - 2) ↔
        1 ≤ u ∧ u ≤ 2 * top ^ 2 + n - 2 := by
      constructor
      · rintro ⟨j, hjtop, hu1, hu2⟩
        have : 2 * j ^ 2 ≤ 2 * top ^ 2 := by nlinarith
        omega
      · rintro ⟨hu1, hutop⟩
        have hstep : ∀ t : ℕ, t ≤ top → 1 ≤ u → u ≤ 2 * t ^ 2 + n - 2 →
            ∃ j, j ≤ t ∧ 2 * j ^ 2 + 2 * j + 1 ≤ u ∧ u ≤ 2 * j ^ 2 + n - 2 := by
          intro t
          induction t with
          | zero => intro _ h1 h2; exact ⟨0, le_refl 0, by omega, by omega⟩
          | succ t iht =>
            intro httop _ hut
            by_cases hu_hi : 2 * (t + 1) ^ 2 + 2 * (t + 1) + 1 ≤ u
            · exact ⟨t + 1, le_refl _, hu_hi, hut⟩
            · have h6 : 6 * (t + 1) ≤ n := by omega
              have hadd : 2 * (t + 1) ^ 2 + 2 * (t + 1) + 2 ≤ 2 * t ^ 2 + n := by nlinarith
              have hle_prev : u ≤ 2 * t ^ 2 + n - 2 := by omega
              rcases iht (by omega) hu1 hle_prev with ⟨j, hjt, h1, h2⟩
              exact ⟨j, by omega, h1, h2⟩
        exact hstep top (le_refl top) hu1 hutop
    constructor
    · rintro (hsq | ⟨j, hju, h1, h2⟩)
      · exact Or.inr hsq
      · left
        by_cases hjtop : j ≤ top
        · left; exact hmerge.mp ⟨j, hjtop, h1, h2⟩
        · right; exact ⟨j, ⟨by omega, hju⟩, h1, h2⟩
    · rintro ((hA | ⟨j, ⟨hj1, hju⟩, h1, h2⟩) | hsq)
      · rcases hmerge.mpr hA with ⟨j, hjtop, h1, h2⟩
        exact Or.inr ⟨j, le_trans hjtop htop_le2, h1, h2⟩
      · exact Or.inr ⟨j, hju, h1, h2⟩
      · exact Or.inl hsq
  have hdisj_AB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro u huA huB
    simp only [A, B, mem_Icc, mem_biUnion] at huA huB
    rcases huB with ⟨j, ⟨hj1, hju⟩, hu1, _⟩
    have htop_eq : top = n / 6 := by dsimp [top] at *; omega
    have h6 : n ≤ 6 * top + 5 := by omega
    have hadd : 2 * top ^ 2 + n < 2 * (top + 1) ^ 2 + 2 * (top + 1) + 1 + 2 := by nlinarith
    have h2 : 2 * (top + 1) ^ 2 + 2 * (top + 1) + 1 ≤ 2 * j ^ 2 + 2 * j + 1 := by nlinarith
    omega
  have hdisj_ABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro u huAB huC
    by_cases hn0 : n % 2 = 0
    · simp only [C, if_pos hn0, mem_singleton] at huC
      subst huC
      have hlt : ∀ x ∈ A ∪ B, x < (m ^ 2 - 1) / 2 := by
        intro x hx
        have hex : ∃ j, j ≤ (n - 3) / 2 ∧ x ≤ 2 * j ^ 2 + n - 2 := by
          rcases mem_union.mp hx with hxA | hxB
          · simp only [A, mem_Icc] at hxA
            exact ⟨top, htop_le2, hxA.2⟩
          · simp only [B, mem_biUnion, mem_Icc] at hxB
            rcases hxB with ⟨j, ⟨_, hju⟩, _, hx2⟩
            exact ⟨j, hju, hx2⟩
        rcases hex with ⟨j, hju, hle⟩
        have hm_eq : m = 2 * ((n - 1) / 2) + 1 := by omega
        have hn_eq : n = 2 * ((n - 1) / 2) + 2 := by omega
        have hj_add : j + 1 ≤ (n - 1) / 2 := by omega
        have hsq : (m ^ 2 - 1) / 2 = 2 * ((n - 1) / 2) ^ 2 + 2 * ((n - 1) / 2) := by
          rw [hm_eq]
          have : (2 * ((n - 1) / 2) + 1) ^ 2 - 1 = 2 * (2 * ((n - 1) / 2) ^ 2 + 2 * ((n - 1) / 2)) := by
            have h1 : (2 * ((n - 1) / 2) + 1) ^ 2 = 4 * ((n - 1) / 2) ^ 2 + 4 * ((n - 1) / 2) + 1 := by ring
            omega
          rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
        rw [hsq]
        have hadd : 2 * j ^ 2 + n < 2 * ((n - 1) / 2) ^ 2 + 2 * ((n - 1) / 2) + 2 := by nlinarith only [hj_add, hn_eq]
        omega
      exact lt_irrefl _ (hlt _ huAB)
    · simp [C, hn0] at huC
  have hdisj_B : (Finset.Icc (top + 1) ((n - 3) / 2) : Set ℕ).PairwiseDisjoint
      (fun j => Finset.Icc (2 * j ^ 2 + 2 * j + 1) (2 * j ^ 2 + n - 2)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, mem_Icc] at ha hb
    have htop_eq : top = n / 6 := by dsimp [top] at *; omega
    have h6 : n ≤ 6 * top + 5 := by omega
    rw [Function.onFun, Finset.disjoint_left]
    intro u hua hub
    simp only [mem_Icc] at hua hub
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hadd : 2 * a ^ 2 + n < 2 * b ^ 2 + 2 * b + 1 + 2 := by nlinarith
      omega
    · have hadd : 2 * b ^ 2 + n < 2 * a ^ 2 + 2 * a + 1 + 2 := by nlinarith
      omega
  rw [hod_eq, Finset.card_union_of_disjoint hdisj_ABC, Finset.card_union_of_disjoint hdisj_AB,
    Finset.card_biUnion hdisj_B]
  have hcardA : A.card = 2 * top ^ 2 + n - 2 := by
    dsimp only [A]; rw [Nat.card_Icc]; omega
  have hcardB : ∀ j ∈ Finset.Icc (top + 1) ((n - 3) / 2),
      (Finset.Icc (2 * j ^ 2 + 2 * j + 1) (2 * j ^ 2 + n - 2)).card = n - 2 - 2 * j := by
    intro j hj; simp only [mem_Icc] at hj
    rw [Nat.card_Icc]; omega
  have hcardC : C.card = if n % 2 = 0 then 1 else 0 := by
    dsimp only [C]; split_ifs <;> simp
  rw [hcardA, Finset.sum_congr rfl hcardB, hcardC]

private lemma sum_linear_Icc (L R c : ℕ) (hL : 1 ≤ L) (hLR : L ≤ R + 1) (h2R : 2 * R ≤ c) :
    (∑ j ∈ Finset.Icc L R, (c - 2 * j)) = (R + 1 - L) * (c - L - R) := by
  -- Prove in ℤ where subtraction is exact, then cast back!
  have hz : ((∑ j ∈ Finset.Icc L R, (c - 2 * j) : ℕ) : ℤ) =
      (((R + 1 - L) * (c - L - R) : ℕ) : ℤ) := by
    have hsum : ∀ k : ℕ, L + k ≤ R + 1 →
        ((∑ j ∈ Finset.Icc L (L + k - 1), (c - 2 * j) : ℕ) : ℤ) =
        (k : ℤ) * ((c : ℤ) - 2 * (L : ℤ) - (k : ℤ) + 1) := by
      intro k
      induction k with
      | zero =>
        intro _
        have hemp : Finset.Icc L (L + 0 - 1) = ∅ := by
          ext x; simp only [mem_Icc, notMem_empty, iff_false]; omega
        rw [hemp]; simp
      | succ k ihk =>
        intro hk
        have hins : Finset.Icc L (L + (k + 1) - 1) = insert (L + k) (Finset.Icc L (L + k - 1)) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp only [mem_Icc]; omega), Nat.cast_add, ihk (by omega)]
        rw [Nat.cast_sub (by omega : 2 * (L + k) ≤ c)]
        push_cast; ring
    have hspec := hsum (R + 1 - L) (by omega)
    rw [show L + (R + 1 - L) - 1 = R by omega] at hspec
    rw [hspec]
    by_cases hle : L ≤ R
    · rw [Nat.cast_mul, Nat.cast_sub hLR, Nat.cast_sub (by omega : R ≤ c - L), Nat.cast_sub (by omega : L ≤ c)]
      push_cast; ring
    · have h0 : R + 1 - L = 0 := by omega
      rw [h0]; simp
  exact_mod_cast hz

set_option maxHeartbeats 1600000 in
private lemma a_closed_form (n : ℕ) (hn : 4 ≤ n) : a n = (n ^ 2 - 3) / 3 := by
  rw [a_eq_targetSet_card n (by omega), targetSet_even_odd_split (n - 1) (by omega),
    card_even_part n hn, card_odd_part n hn]
  let te := min ((n - 3) / 6 + 1) ((n - 2) / 2)
  let to_ := min (n / 6) ((n - 3) / 2)
  have hs1 : ∑ j ∈ Finset.Icc (te + 1) ((n - 2) / 2), (n - 1 - 2 * j) =
      ((n - 2) / 2 + 1 - (te + 1)) * (n - 1 - (te + 1) - (n - 2) / 2) := by
    exact sum_linear_Icc (te + 1) ((n - 2) / 2) (n - 1) (by omega) (by dsimp [te]; omega) (by omega)
  have hs2 : ∑ j ∈ Finset.Icc (to_ + 1) ((n - 3) / 2), (n - 2 - 2 * j) =
      ((n - 3) / 2 + 1 - (to_ + 1)) * (n - 2 - (to_ + 1) - (n - 3) / 2) := by
    exact sum_linear_Icc (to_ + 1) ((n - 3) / 2) (n - 2) (by omega) (by dsimp [to_]; omega) (by omega)
  dsimp only
  change (2 * te ^ 2 - 2 * te + n - 3) + (∑ j ∈ Finset.Icc (te + 1) ((n - 2) / 2), (n - 1 - 2 * j)) +
      (if n % 2 = 1 then 1 else 0) +
      ((2 * to_ ^ 2 + n - 2) + (∑ j ∈ Finset.Icc (to_ + 1) ((n - 3) / 2), (n - 2 - 2 * j)) +
      (if n % 2 = 0 then 1 else 0)) = (n ^ 2 - 3) / 3
  rw [hs1, hs2]
  by_cases h6 : n < 6
  · dsimp only [te, to_]
    interval_cases n <;> decide
  · have hte : te = (n - 3) / 6 + 1 := by dsimp [te]; omega
    have hto : to_ = n / 6 := by dsimp [to_]; omega
    rw [hte, hto]
    have hq : n = 6 * (n / 6) + n % 6 := (Nat.div_add_mod n 6).symm
    have hmod : n % 6 < 6 := Nat.mod_lt n (by norm_num)
    set q := n / 6
    have hq1 : 1 ≤ q := by omega
    set r := n % 6
    interval_cases r
    · -- n = 6*q
      have hn_eq : n = 6 * q := by omega
      rw [hn_eq]
      have h1 : (6 * q - 3) / 6 = q - 1 := by omega
      have h2 : (6 * q - 2) / 2 = 3 * q - 1 := by omega
      have h3 : (6 * q - 3) / 2 = 3 * q - 2 := by omega
      have h5 : (6 * q) % 2 = 0 := by omega
      have h6' : ((6 * q) ^ 2 - 3) / 3 = 12 * q ^ 2 - 1 := by
        have : (6 * q) ^ 2 - 3 = 3 * (12 * q ^ 2 - 1) := by
          have : 1 ≤ 12 * q ^ 2 := by nlinarith
          have : (6 * q) ^ 2 = 36 * q ^ 2 := by ring
          omega
        rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
      rw [h1, h2, h3, h5, h6']
      have hqsub : q - 1 + 1 = q := by omega
      rw [hqsub]
      simp only [show ¬ (0 = 1) by omega, ite_false, ite_true]
      zify [show 1 ≤ 12 * q ^ 2 by nlinarith,
        show 2 * q ≤ 2 * q ^ 2 by nlinarith,
        show 3 ≤ 2 * q ^ 2 - 2 * q + 6 * q by nlinarith,
        show q + 1 ≤ 3 * q - 1 + 1 by omega,
        show q + 1 ≤ 6 * q - 1 by omega,
        show 3 * q - 1 ≤ 6 * q - 1 - (q + 1) by omega,
        show 2 ≤ 2 * q ^ 2 + 6 * q by nlinarith,
        show q + 1 ≤ 3 * q - 2 + 1 by omega,
        show q + 1 ≤ 6 * q - 2 by omega,
        show 3 * q - 2 ≤ 6 * q - 2 - (q + 1) by omega,
        show 1 ≤ 3 * q by omega, show 2 ≤ 3 * q by omega,
        show 1 ≤ 6 * q by omega, show 2 ≤ 6 * q by omega]
      ring
    · -- n = 6*q + 1
      have hn_eq : n = 6 * q + 1 := by omega
      rw [hn_eq]
      have h1 : (6 * q + 1 - 3) / 6 = q - 1 := by omega
      have h2 : (6 * q + 1 - 2) / 2 = 3 * q - 1 := by omega
      have h3 : (6 * q + 1 - 3) / 2 = 3 * q - 1 := by omega
      have h5 : (6 * q + 1) % 2 = 1 := by omega
      have h6' : ((6 * q + 1) ^ 2 - 3) / 3 = 12 * q ^ 2 + 4 * q - 1 := by
        have : (6 * q + 1) ^ 2 - 3 = 3 * (12 * q ^ 2 + 4 * q - 1) + 1 := by
          have : 1 ≤ 12 * q ^ 2 + 4 * q := by nlinarith
          have : (6 * q + 1) ^ 2 = 36 * q ^ 2 + 12 * q + 1 := by ring
          omega
        rw [this]; omega
      rw [h1, h2, h3, h5, h6']
      have hqsub : q - 1 + 1 = q := by omega
      rw [hqsub]
      simp only [show ¬ (1 = 0) by omega, ite_false, ite_true]
      zify [show 1 ≤ 12 * q ^ 2 + 4 * q by nlinarith,
        show 2 * q ≤ 2 * q ^ 2 by nlinarith,
        show 3 ≤ 2 * q ^ 2 - 2 * q + (6 * q + 1) by nlinarith,
        show q + 1 ≤ 3 * q - 1 + 1 by omega,
        show q + 1 ≤ 6 * q + 1 - 1 by omega,
        show 3 * q - 1 ≤ 6 * q + 1 - 1 - (q + 1) by omega,
        show 2 ≤ 2 * q ^ 2 + (6 * q + 1) by nlinarith,
        show q + 1 ≤ 6 * q + 1 - 2 by omega,
        show 3 * q - 1 ≤ 6 * q + 1 - 2 - (q + 1) by omega,
        show 1 ≤ 3 * q by omega, show 1 ≤ 6 * q + 1 by omega, show 2 ≤ 6 * q + 1 by omega]
      ring
    · -- n = 6*q + 2
      have hn_eq : n = 6 * q + 2 := by omega
      rw [hn_eq]
      have h1 : (6 * q + 2 - 3) / 6 = q - 1 := by omega
      have h2 : (6 * q + 2 - 2) / 2 = 3 * q := by omega
      have h3 : (6 * q + 2 - 3) / 2 = 3 * q - 1 := by omega
      have h5 : (6 * q + 2) % 2 = 0 := by omega
      have h6' : ((6 * q + 2) ^ 2 - 3) / 3 = 12 * q ^ 2 + 8 * q := by
        have : (6 * q + 2) ^ 2 - 3 = 3 * (12 * q ^ 2 + 8 * q) + 1 := by
          have : (6 * q + 2) ^ 2 = 36 * q ^ 2 + 24 * q + 4 := by ring
          omega
        rw [this]; omega
      rw [h1, h2, h3, h5, h6']
      have hqsub : q - 1 + 1 = q := by omega
      rw [hqsub]
      simp only [show ¬ (0 = 1) by omega, ite_false, ite_true]
      zify [show 2 * q ≤ 2 * q ^ 2 by nlinarith,
        show 3 ≤ 2 * q ^ 2 - 2 * q + (6 * q + 2) by nlinarith,
        show q + 1 ≤ 3 * q + 1 by omega,
        show q + 1 ≤ 6 * q + 2 - 1 by omega,
        show 3 * q ≤ 6 * q + 2 - 1 - (q + 1) by omega,
        show 2 ≤ 2 * q ^ 2 + (6 * q + 2) by nlinarith,
        show q + 1 ≤ 3 * q - 1 + 1 by omega,
        show q + 1 ≤ 6 * q + 2 - 2 by omega,
        show 3 * q - 1 ≤ 6 * q + 2 - 2 - (q + 1) by omega,
        show 1 ≤ 3 * q by omega, show 1 ≤ 6 * q + 2 by omega, show 2 ≤ 6 * q + 2 by omega]
      ring
    · -- n = 6*q + 3
      have hn_eq : n = 6 * q + 3 := by omega
      rw [hn_eq]
      have h1 : (6 * q + 3 - 3) / 6 = q := by omega
      have h2 : (6 * q + 3 - 2) / 2 = 3 * q := by omega
      have h3 : (6 * q + 3 - 3) / 2 = 3 * q := by omega
      have h5 : (6 * q + 3) % 2 = 1 := by omega
      have h6' : ((6 * q + 3) ^ 2 - 3) / 3 = 12 * q ^ 2 + 12 * q + 2 := by
        have : (6 * q + 3) ^ 2 - 3 = 3 * (12 * q ^ 2 + 12 * q + 2) := by
          have : (6 * q + 3) ^ 2 = 36 * q ^ 2 + 36 * q + 9 := by ring
          omega
        rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
      rw [h1, h2, h3, h5, h6']
      simp only [show ¬ (1 = 0) by omega, ite_false, ite_true]
      zify [show 2 * (q + 1) ≤ 2 * (q + 1) ^ 2 by nlinarith,
        show 3 ≤ 2 * (q + 1) ^ 2 - 2 * (q + 1) + (6 * q + 3) by nlinarith,
        show q + 1 + 1 ≤ 3 * q + 1 by omega,
        show q + 1 + 1 ≤ 6 * q + 3 - 1 by omega,
        show 3 * q ≤ 6 * q + 3 - 1 - (q + 1 + 1) by omega,
        show 2 ≤ 2 * q ^ 2 + (6 * q + 3) by nlinarith,
        show q + 1 ≤ 3 * q + 1 by omega,
        show q + 1 ≤ 6 * q + 3 - 2 by omega,
        show 3 * q ≤ 6 * q + 3 - 2 - (q + 1) by omega,
        show 1 ≤ 6 * q + 3 by omega, show 2 ≤ 6 * q + 3 by omega]
      ring
    · -- n = 6*q + 4
      have hn_eq : n = 6 * q + 4 := by omega
      rw [hn_eq]
      have h1 : (6 * q + 4 - 3) / 6 = q := by omega
      have h2 : (6 * q + 4 - 2) / 2 = 3 * q + 1 := by omega
      have h3 : (6 * q + 4 - 3) / 2 = 3 * q := by omega
      have h5 : (6 * q + 4) % 2 = 0 := by omega
      have h6' : ((6 * q + 4) ^ 2 - 3) / 3 = 12 * q ^ 2 + 16 * q + 4 := by
        have : (6 * q + 4) ^ 2 - 3 = 3 * (12 * q ^ 2 + 16 * q + 4) + 1 := by
          have : (6 * q + 4) ^ 2 = 36 * q ^ 2 + 48 * q + 16 := by ring
          omega
        rw [this]; omega
      rw [h1, h2, h3, h5, h6']
      simp only [show ¬ (0 = 1) by omega, ite_false, ite_true]
      zify [show 2 * (q + 1) ≤ 2 * (q + 1) ^ 2 by nlinarith,
        show 3 ≤ 2 * (q + 1) ^ 2 - 2 * (q + 1) + (6 * q + 4) by nlinarith,
        show q + 1 + 1 ≤ 3 * q + 1 + 1 by omega,
        show q + 1 + 1 ≤ 6 * q + 4 - 1 by omega,
        show 3 * q + 1 ≤ 6 * q + 4 - 1 - (q + 1 + 1) by omega,
        show 2 ≤ 2 * q ^ 2 + (6 * q + 4) by nlinarith,
        show q + 1 ≤ 3 * q + 1 by omega,
        show q + 1 ≤ 6 * q + 4 - 2 by omega,
        show 3 * q ≤ 6 * q + 4 - 2 - (q + 1) by omega,
        show 1 ≤ 6 * q + 4 by omega, show 2 ≤ 6 * q + 4 by omega]
      ring
    · -- n = 6*q + 5
      have hn_eq : n = 6 * q + 5 := by omega
      rw [hn_eq]
      have h1 : (6 * q + 5 - 3) / 6 = q := by omega
      have h2 : (6 * q + 5 - 2) / 2 = 3 * q + 1 := by omega
      have h3 : (6 * q + 5 - 3) / 2 = 3 * q + 1 := by omega
      have h5 : (6 * q + 5) % 2 = 1 := by omega
      have h6' : ((6 * q + 5) ^ 2 - 3) / 3 = 12 * q ^ 2 + 20 * q + 7 := by
        have : (6 * q + 5) ^ 2 - 3 = 3 * (12 * q ^ 2 + 20 * q + 7) + 1 := by
          have : (6 * q + 5) ^ 2 = 36 * q ^ 2 + 60 * q + 25 := by ring
          omega
        rw [this]; omega
      rw [h1, h2, h3, h5, h6']
      simp only [show ¬ (1 = 0) by omega, ite_false, ite_true]
      zify [show 2 * (q + 1) ≤ 2 * (q + 1) ^ 2 by nlinarith,
        show 3 ≤ 2 * (q + 1) ^ 2 - 2 * (q + 1) + (6 * q + 5) by nlinarith,
        show q + 1 + 1 ≤ 3 * q + 1 + 1 by omega,
        show q + 1 + 1 ≤ 6 * q + 5 - 1 by omega,
        show 3 * q + 1 ≤ 6 * q + 5 - 1 - (q + 1 + 1) by omega,
        show 2 ≤ 2 * q ^ 2 + (6 * q + 5) by nlinarith,
        show q + 1 ≤ 3 * q + 1 + 1 by omega,
        show q + 1 ≤ 6 * q + 5 - 2 by omega,
        show 3 * q + 1 ≤ 6 * q + 5 - 2 - (q + 1) by omega,
        show 1 ≤ 6 * q + 5 by omega, show 2 ≤ 6 * q + 5 by omega]
      ring

/-!
## Part 4: Generating function identity
-/

private lemma a_values_small :
    a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 2 ∧ a 4 = 4 ∧ a 5 = 7 ∧ a 6 = 11 ∧ a 7 = 15 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a_eq_targetSet_card 1 (by omega)]; exact card_targetSet_small.1
  · rw [a_eq_targetSet_card 2 (by omega)]; exact card_targetSet_small.2.1
  · rw [a_eq_targetSet_card 3 (by omega)]; exact card_targetSet_small.2.2
  · rw [a_closed_form 4 (by omega)]; rfl
  · rw [a_closed_form 5 (by omega)]; rfl
  · rw [a_closed_form 6 (by omega)]; rfl
  · rw [a_closed_form 7 (by omega)]; rfl

theorem proof_main :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        (X ^ 5 - 2 * X ^ 4 + X ^ 3 - X ^ 2 + 2 * X - 1) =
      (X ^ 6 - 2 * X ^ 4 - X ^ 2 + X - 1) * X := by
  let F : PowerSeries ℚ := PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)
  have hcoeffF : ∀ n : ℕ, coeff n F = if n = 0 then (0 : ℚ) else (a n : ℚ) := fun n => by
    simp [F]
  ext n
  have hL : coeff n (F * (X ^ 5 - 2 * X ^ 4 + X ^ 3 - X ^ 2 + 2 * X - 1)) =
      (if 5 ≤ n then coeff (n - 5) F else 0) -
      2 * (if 4 ≤ n then coeff (n - 4) F else 0) +
      (if 3 ≤ n then coeff (n - 3) F else 0) -
      (if 2 ≤ n then coeff (n - 2) F else 0) +
      2 * (if 1 ≤ n then coeff (n - 1) F else 0) -
      coeff n F := by
    have hexp : F * (X ^ 5 - 2 * X ^ 4 + X ^ 3 - X ^ 2 + 2 * X - 1) =
        X ^ 5 * F - C 2 * (X ^ 4 * F) + X ^ 3 * F - X ^ 2 * F + C 2 * (X ^ 1 * F) - F := by
      rw [map_ofNat]; ring
    rw [hexp, map_sub, map_add, map_sub, map_add, map_sub,
      coeff_X_pow_mul', coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul',
      coeff_X_pow_mul', coeff_C_mul, coeff_X_pow_mul']
  have hR : coeff n ((X ^ 6 - 2 * X ^ 4 - X ^ 2 + X - 1) * X) =
      (if n = 7 then (1 : ℚ) else 0) -
      2 * (if n = 5 then (1 : ℚ) else 0) -
      (if n = 3 then (1 : ℚ) else 0) +
      (if n = 2 then (1 : ℚ) else 0) -
      (if n = 1 then (1 : ℚ) else 0) := by
    have hexp : (X ^ 6 - 2 * X ^ 4 - X ^ 2 + X - 1 : PowerSeries ℚ) * X =
        X ^ 7 - C 2 * X ^ 5 - X ^ 3 + X ^ 2 - X ^ 1 := by
      rw [map_ofNat]; ring
    rw [hexp, map_sub, map_add, map_sub, map_sub, coeff_C_mul]
    simp only [coeff_X_pow]
  rw [hL, hR]
  simp only [hcoeffF]
  rcases a_values_small with ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
  by_cases hn : n < 9
  · interval_cases n <;> simp [ha1, ha2, ha3, ha4, ha5, ha6, ha7, a_closed_form 8 (by omega)] <;> norm_num
  · -- For n ≥ 9, all indices n-5..n are ≥ 4!
    have hge : 5 ≤ n ∧ 4 ≤ n ∧ 3 ≤ n ∧ 2 ≤ n ∧ 1 ≤ n := by omega
    have hne : n - 5 ≠ 0 ∧ n - 4 ≠ 0 ∧ n - 3 ≠ 0 ∧ n - 2 ≠ 0 ∧ n - 1 ≠ 0 ∧ n ≠ 0 := by omega
    have hneq : n ≠ 7 ∧ n ≠ 5 ∧ n ≠ 3 ∧ n ≠ 2 ∧ n ≠ 1 := by omega
    simp only [hge.1, hge.2.1, hge.2.2.1, hge.2.2.2.1, hge.2.2.2.2,
      hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2,
      hneq.1, hneq.2.1, hneq.2.2.1, hneq.2.2.2.1, hneq.2.2.2.2, ite_true, ite_false]
    rw [a_closed_form (n - 5) (by omega), a_closed_form (n - 4) (by omega),
      a_closed_form (n - 3) (by omega), a_closed_form (n - 2) (by omega),
      a_closed_form (n - 1) (by omega), a_closed_form n (by omega)]
    -- Prove the integer recurrence (a(n-5) - 2a(n-4) + a(n-3) - a(n-2) + 2a(n-1) - a(n)) = 0
    -- by splitting on n % 3!
    have hrec : ((((n - 5) ^ 2 - 3) / 3 : ℕ) : ℤ) - 2 * ((((n - 4) ^ 2 - 3) / 3 : ℕ) : ℤ) +
        ((((n - 3) ^ 2 - 3) / 3 : ℕ) : ℤ) - ((((n - 2) ^ 2 - 3) / 3 : ℕ) : ℤ) +
        2 * ((((n - 1) ^ 2 - 3) / 3 : ℕ) : ℤ) - (((n ^ 2 - 3) / 3 : ℕ) : ℤ) = 0 := by
      have hdiv3 : ∀ k : ℕ, 4 ≤ k → 3 * (((k ^ 2 - 3) / 3 : ℕ) : ℤ) =
          (k : ℤ) ^ 2 - (if k % 3 = 0 then 3 else 4) := by
        intro k hk
        have h3 : (k ^ 2 - 3) % 3 = if k % 3 = 0 then 0 else 1 := by
          have hk_eq : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
          have hm : k % 3 < 3 := Nat.mod_lt k (by norm_num)
          set r := k % 3; set q := k / 3
          interval_cases r
          · simp only [↓reduceIte]
            have hq_pos : 1 ≤ 3 * q ^ 2 := by nlinarith
            have hsq : k ^ 2 = 9 * q ^ 2 := by rw [hk_eq]; ring
            have hsub : k ^ 2 - 3 = 3 * (3 * q ^ 2 - 1) := by omega
            rw [hsub]; omega
          · simp only [show ¬ (1 = 0) by omega, ↓reduceIte]
            have hq_pos : 1 ≤ 3 * q ^ 2 + 2 * q := by nlinarith
            have hsq : k ^ 2 = 9 * q ^ 2 + 6 * q + 1 := by rw [hk_eq]; ring
            have hsub : k ^ 2 - 3 = 3 * (3 * q ^ 2 + 2 * q - 1) + 1 := by omega
            rw [hsub]; omega
          · simp only [show ¬ (2 = 0) by omega, ↓reduceIte]
            have hsq : k ^ 2 = 9 * q ^ 2 + 12 * q + 4 := by rw [hk_eq]; ring
            have hsub : k ^ 2 - 3 = 3 * (3 * q ^ 2 + 4 * q) + 1 := by omega
            rw [hsub]; omega
        have hdm := Nat.div_add_mod (k ^ 2 - 3) 3
        rw [h3] at hdm
        have hge3 : 3 ≤ k ^ 2 := by nlinarith
        have hdmz : (3 : ℤ) * (((k ^ 2 - 3) / 3 : ℕ) : ℤ) + ((if k % 3 = 0 then (0 : ℕ) else 1 : ℕ) : ℤ) =
            ((k ^ 2 - 3 : ℕ) : ℤ) := by
          have := congrArg (Nat.cast (R := ℤ)) hdm
          simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using this
        rw [Nat.cast_sub hge3, Nat.cast_pow] at hdmz
        by_cases hk3 : k % 3 = 0
        · simp only [hk3, ↓reduceIte, Nat.cast_zero, add_zero, Nat.cast_ofNat] at hdmz ⊢; linarith
        · simp only [hk3, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat] at hdmz ⊢; linarith
      have h0 := hdiv3 n (by omega)
      have h1 := hdiv3 (n - 1) (by omega)
      have h2 := hdiv3 (n - 2) (by omega)
      have h3 := hdiv3 (n - 3) (by omega)
      have h4 := hdiv3 (n - 4) (by omega)
      have h5 := hdiv3 (n - 5) (by omega)
      have hsubs : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 ∧ ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 ∧
          ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 ∧ ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 ∧
          ((n - 5 : ℕ) : ℤ) = (n : ℤ) - 5 := by omega
      rw [hsubs.1] at h1; rw [hsubs.2.1] at h2; rw [hsubs.2.2.1] at h3
      rw [hsubs.2.2.2.1] at h4; rw [hsubs.2.2.2.2] at h5
      have hper1 : (n - 3) % 3 = n % 3 := by omega
      have hper2 : (n - 4) % 3 = (n - 1) % 3 := by omega
      have hper3 : (n - 5) % 3 = (n - 2) % 3 := by omega
      rw [hper1] at h3; rw [hper2] at h4; rw [hper3] at h5
      linarith
    have hq := congrArg (Int.cast (R := ℚ)) hrec
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
      Int.cast_zero] at hq
    linarith

end OMA.S_oeis_a199085.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a199085.main :=
  OMA.S_oeis_a199085.Proof.proof_main
