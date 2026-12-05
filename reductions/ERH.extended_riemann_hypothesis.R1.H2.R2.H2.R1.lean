import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R2
import Mathlib.Analysis.Calculus.Deriv.Star

/-! On each fixed subdisk a field-dependent collar of the Euler region is
zero-free. Choose its width before the truncation and the mesh. For the
complement the symmetry of the arithmetic Taylor coefficients makes the
upper half of the integer lattice sufficient. -/

namespace OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1
open Complex NumberField
open scoped ComplexConjugate

/-- An expanding Euler region Re(s) ≥ 1-1/q passes on every sufficiently late mesh. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let T := fun w : ℂ => (2+w)/(1-w)
    let d := Module.finrank ℚ K + 5
    let F := fun w : ℂ => (1-w)^d * ((T w-1)*dedekindZeta K (T w))
    let a := fun j : ℕ => iteratedDeriv j F 0 / j.factorial
    ∀ m : ℕ, ∃ q : ℕ, 2 ≤ q ∧ ∃ N : ℕ, ∀ n ≥ N,
      let l := (n+1)^2+2
      let D := l*(n+1)
      let B := ∑ i ∈ Finset.range l, ‖a i‖*(i:ℝ)
      ∀ j ∈ Finset.Icc (-(D:ℤ)) D, ∀ k ∈ Finset.Icc (-(D:ℤ)) D,
        let v : ℂ := ⟨(j:ℝ)/D,(k:ℝ)/D⟩
        0 ≤ (q:ℤ)*((D:ℤ)^2+(D:ℤ)*j-2*(j^2+k^2))+((D:ℤ)-j)^2+k^2 →
          ‖v‖ ≤ (m:ℝ)/(m+1) →
          1/((n:ℝ)+1) + 2*B/(D:ℝ) < ‖∑ i ∈ Finset.range l, a i*v^i‖

/-- Arbitrarily late truncations pass on the upper-half complement of each collar. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let T := fun w : ℂ => (2+w)/(1-w)
    let d := Module.finrank ℚ K + 5
    let F := fun w : ℂ => (1-w)^d * ((T w-1)*dedekindZeta K (T w))
    let a := fun j : ℕ => iteratedDeriv j F 0 / j.factorial
    ∀ m q : ℕ, 2 ≤ q → ∀ L : ℕ, ∃ n ≥ L,
      let l := (n+1)^2+2
      let D := l*(n+1)
      let B := ∑ i ∈ Finset.range l, ‖a i‖*(i:ℝ)
      ∀ j ∈ Finset.Icc (-(D:ℤ)) D, ∀ k ∈ Finset.Icc (0:ℤ) D,
        let v : ℂ := ⟨(j:ℝ)/D,(k:ℝ)/D⟩
        (q:ℤ)*((D:ℤ)^2+(D:ℤ)*j-2*(j^2+k^2))+((D:ℤ)-j)^2+k^2 < 0 →
          ‖v‖ ≤ (m:ℝ)/(m+1) →
          1/((n:ℝ)+1) + 2*B/(D:ℝ) < ‖∑ i ∈ Finset.range l, a i*v^i‖

section Conjugation

private lemma zeta_conj (K : Type) [Field K] [NumberField K] (s : ℂ) :
    dedekindZeta K (conj s) = conj (dedekindZeta K s) := by
  unfold dedekindZeta LSeries
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [LSeries.term_of_ne_zero hn, map_div₀, map_natCast]
    rw [Complex.cpow_conj _ _ (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm)]
    simp

private lemma iterated_conj (f : ℂ → ℂ) (h : ∀ z, f (conj z) = conj (f z)) (j : ℕ) :
    conj ∘ iteratedDeriv j f ∘ conj = iteratedDeriv j f := by
  induction j with
  | zero =>
    funext z
    simp [Function.comp_apply, h]
  | succ j ih => rw [iteratedDeriv_succ, ← deriv_conj_conj, ih]

private lemma real_coefficients (K : Type) [Field K] [NumberField K] :
    let T := fun w : ℂ => (2+w)/(1-w)
    let d := Module.finrank ℚ K + 5
    let F := fun w : ℂ => (1-w)^d * ((T w-1)*dedekindZeta K (T w))
    ∀ i : ℕ, conj (iteratedDeriv i F 0 / (i.factorial : ℂ)) =
      iteratedDeriv i F 0 / (i.factorial : ℂ) := by
  intro T d F i
  have two_fixed : conj (2 : ℂ) = 2 := by rw [show (2 : ℂ) = 1+1 by norm_num, map_add, map_one]
  have hT (z : ℂ) : T (conj z) = conj (T z) := by simp [T, two_fixed]
  have hF (z : ℂ) : F (conj z) = conj (F z) := by simp [F, hT, zeta_conj]
  rw [map_div₀, map_natCast]
  have h := congrFun (iterated_conj F hF i) 0
  simpa only [Function.comp_apply, map_zero] using congrArg (fun x : ℂ => x / i.factorial) h

private lemma reflect_section (a : ℕ → ℂ) (ha : ∀ i, conj (a i) = a i) (l : ℕ) (v : ℂ) :
    ‖∑ i ∈ Finset.range l, a i*(conj v)^i‖ = ‖∑ i ∈ Finset.range l, a i*v^i‖ := by
  calc _ = ‖conj (∑ i ∈ Finset.range l, a i*v^i)‖ := by simp only [map_sum, map_mul, map_pow, ha]
       _ = _ := Complex.norm_conj _

end Conjugation

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2.H2 := by
  intro hinner houter K _ _ T d F a P m L
  obtain ⟨q, hq, N, hN⟩ := hinner K m
  obtain ⟨n, hn, hout⟩ := houter K m q hq (max N L)
  let l := (n+1)^2+2
  let D := l*(n+1)
  have ha (i : ℕ) : conj (a i) = a i := real_coefficients K i
  refine ⟨n, D, (le_max_right _ _).trans hn, by dsimp [D,l]; positivity, ?_⟩
  dsimp only
  intro j hj k hk hrad
  let v (b : ℤ) : ℂ := ⟨(j:ℝ)/D,(b:ℝ)/D⟩
  let S (b : ℤ) := (q:ℤ)*((D:ℤ)^2+(D:ℤ)*j-2*(j^2+b^2))+((D:ℤ)-j)^2+b^2
  by_cases inside : 0 ≤ S k
  · exact hN n ((le_max_left _ _).trans hn) j hj k hk inside hrad
  · have outside := lt_of_not_ge inside
    by_cases upper : 0 ≤ k
    · exact hout j hj k (Finset.mem_Icc.mpr ⟨upper,(Finset.mem_Icc.mp hk).2⟩) outside hrad
    · have hk' : -k ∈ Finset.Icc (0:ℤ) D :=
        Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp hk).1; omega⟩
      have outside' : S (-k) < 0 := by simpa only [S, neg_sq] using outside
      have reflect : v (-k) = conj (v k) := by
        apply Complex.ext <;> simp [v, neg_div]
      have same_radius : ‖v (-k)‖ = ‖v k‖ := by rw [reflect, Complex.norm_conj]
      have same_value : ‖P l (v (-k))‖ = ‖P l (v k)‖ := by
        rw [reflect]
        exact reflect_section a ha l (v k)
      have lower := hout j hj (-k) hk' outside' (same_radius.trans_le hrad)
      change _ < ‖P l (v (-k))‖ at lower
      rw [same_value] at lower
      exact lower

end OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1
