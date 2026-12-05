import OMAStatements.S_mo_238666
import Mathlib

open OMA.S_mo_238666
open scoped ContDiff

private theorem aff_smooth (a b : ℝ) : ContDiff ℝ ∞ (fun x : ℝ => a * x + b) :=
  (contDiff_const.mul contDiff_id).add contDiff_const

private theorem aff_deriv (a b : ℝ) : deriv (fun x : ℝ => a * x + b) = fun _ => a := by
  funext x
  have h := ((hasDerivAt_id x).const_mul a).add_const b
  simpa using h.deriv

private theorem aff_preserves (a b : ℝ) (ha : a ≠ 0) :
    Preserves Set.univ (fun x => a * x + b) := by
  refine ⟨(aff_smooth a b).contDiffOn, fun x _ => ?_⟩
  rw [aff_deriv]
  exact ⟨ha, deriv_const x a⟩

private theorem jet_family (k : ℕ) (x : ℝ) :
    Continuous (fun a : ℝ => jet k (fun t => a * t) x) := by
  refine continuous_const.prodMk (continuous_pi fun i => ?_)
  change Continuous (fun a : ℝ => iteratedDeriv i.val (fun t => a * t) x)
  rcases i.val with _ | n
  · simp only [iteratedDeriv_zero]
    exact continuous_id.mul continuous_const
  · rw [show (fun a : ℝ => iteratedDeriv (n+1) (fun t => a * t) x) =
          fun a => iteratedDeriv n (fun _ : ℝ => a) x by
        funext a
        rw [iteratedDeriv_succ']
        congr 1
        funext t
        simpa using congrFun (aff_deriv a 0) t]
    cases n with
    | zero => exact continuous_id
    | succ n =>
      convert (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ))) using 1
      funext a
      simp [iteratedDeriv_const]

private theorem closed_test {P : Set ℝ} (hP : IsClosed P)
    (h : ∀ a : ℝ, a ≠ 0 → a ∈ P) : (0 : ℝ) ∈ P := by
  have hd : Dense ({0}ᶜ : Set ℝ) := dense_compl_singleton 0
  rw [← closure_eq_iff_isClosed.mpr hP]
  apply closure_mono (t := P) _ (hd 0)
  intro a ha
  exact h a ha

theorem OMA.solution : type_of% @OMA.S_mo_238666.main := by
  have hg : G = {j | j.2 1 ≠ 0} := by
    ext j
    constructor
    · rintro ⟨U, f, x, ho, hx, hp, rfl⟩
      simpa [jet, iteratedDeriv_one] using (hp.2 x hx).1
    · intro h
      let a := j.2 1
      let b := j.2 0 - a * j.1
      refine ⟨Set.univ, fun x => a * x + b, j.1, isOpen_univ, Set.mem_univ _,
        aff_preserves a b h, ?_⟩
      apply Prod.ext
      · rfl
      · funext i
        fin_cases i
        · change a * j.1 + (j.2 0 - a * j.1) = j.2 0
          ring
        · change iteratedDeriv 1 (fun x => a * x + b) j.1 = a
          rw [iteratedDeriv_one, aff_deriv]
  refine ⟨?_, hg, ?_, ?_, ?_⟩
  · intro x y
    refine ⟨fun t => 1 * t + (y-x), aff_preserves 1 _ one_ne_zero, ?_⟩
    ring
  · rw [hg]
    exact isOpen_ne.preimage ((continuous_apply 1).comp continuous_snd)
  · intro hc
    have hh := closed_test (hc.preimage (jet_family 1 0)) (fun a ha => by
      change jet 1 (fun t => a * t) 0 ∈ G
      rw [hg]
      simpa [jet, iteratedDeriv_one] using ha)
    change jet 1 (fun t => (0:ℝ) * t) 0 ∈ G at hh
    rw [hg] at hh
    simpa [jet, iteratedDeriv_one] using hh
  · rintro ⟨k, P, hc, hP⟩
    have hall : ∀ x : ℝ, jet k (fun t => (0:ℝ) * t) x ∈ P := by
      intro x
      apply closed_test (hc.preimage (jet_family k x))
      intro a ha
      have hp : Preserves Set.univ (fun t => a * t) := by
        simpa using aff_preserves a 0 ha
      exact (hP _ _ isOpen_univ hp.1).mp hp x (Set.mem_univ x)
    have hs : ContDiffOn ℝ ∞ (fun t : ℝ => (0:ℝ) * t) Set.univ := by
      simpa using (aff_smooth 0 0).contDiffOn (s := Set.univ)
    have hp := (hP _ _ isOpen_univ hs).mpr (fun x _ => hall x)
    simpa using (hp.2 0 (Set.mem_univ 0)).1
