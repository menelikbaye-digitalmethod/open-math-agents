import FormalConjectures.OEIS.«64313»
import Mathlib

/-!
Use the least Dirichlet denominator for alpha = 1/(4 pi).
A floor crossing would yield an integer in a short rational interval
whose residue is the approximant numerator times n squared. The two
hypotheses exclude this for the two signs of the approximation error.

The analytic bounds are from the merged proof of R1.H1.
-/

namespace OMA.R_OeisA64313_conjecture_R2

open OeisA64313

namespace AreaError

open Real

/-- A function vanishing at `0` with nonnegative derivative on `[0, ∞)` is nonnegative there. -/
theorem nonneg_of_deriv {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (hd : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun y _ => (hf y).continuousAt.continuousWithinAt
    · exact fun y _ => (hf y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hf y).deriv]
      exact hd y (le_of_lt hy)
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  linarith

theorem cos_le (x : ℝ) (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_deriv (f := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - cos x)
    (f' := fun x => -x + x ^ 3 / 6 + sin x) (fun y => by
      have := ((((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
        ((hasDerivAt_pow 4 y).div_const 24)).sub (Real.hasDerivAt_cos y))
      convert this using 1 <;> first | rfl | (norm_num; ring)) (by simp) (fun y hy => by have := Real.sin_ge_sub_cube hy; linarith) hx
  linarith

theorem sin_le (x : ℝ) (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_deriv (f := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - sin x)
    (f' := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - cos x) (fun y => by
      have := ((((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
        ((hasDerivAt_pow 5 y).div_const 120)).sub (Real.hasDerivAt_sin y))
      convert this using 1 <;> first | rfl | (norm_num; ring)) (by simp) (fun y hy => by have := cos_le y hy; linarith) hx
  linarith

theorem le_cos (x : ℝ) (hx : 0 ≤ x) : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  have h := nonneg_of_deriv (f := fun x => cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
    (f' := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - sin x) (fun y => by
      have := (Real.hasDerivAt_cos y).sub ((((hasDerivAt_const y (1 : ℝ)).sub
        ((hasDerivAt_pow 2 y).div_const 2)).add ((hasDerivAt_pow 4 y).div_const 24)).sub
        ((hasDerivAt_pow 6 y).div_const 720))
      convert this using 1 <;> first | rfl | (norm_num; ring)) (by simp) (fun y hy => by have := sin_le y hy; linarith) hx
  linarith

theorem le_sin (x : ℝ) (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  have h := nonneg_of_deriv (f := fun x => sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040))
    (f' := fun x => cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)) (fun y => by
      have := (Real.hasDerivAt_sin y).sub ((((hasDerivAt_id y).sub
        ((hasDerivAt_pow 3 y).div_const 6)).add ((hasDerivAt_pow 5 y).div_const 120)).sub
        ((hasDerivAt_pow 7 y).div_const 5040))
      convert this using 1 <;> first | rfl | (norm_num; ring)) (by simp) (fun y hy => by have := le_cos y hy; linarith) hx
  linarith

theorem pi3_lo : 31 < π ^ 3 := by
  have := pow_lt_pow_left₀ Real.pi_gt_d6 (by norm_num) three_ne_zero
  norm_num at this ⊢
  linarith

theorem pi3_hi : π ^ 3 < 31.0063 := by
  have := pow_lt_pow_left₀ Real.pi_lt_d6 Real.pi_pos.le three_ne_zero
  norm_num at this ⊢
  linarith

theorem keyA (x : ℝ) (hx0 : 0 < x) (hx1 : x < 0.62832) :
    0 < sin x * (1 - x ^ 2 / 3) - cos x * x := by
  have L1 := cos_le x hx0.le
  have L4 := le_sin x hx0.le
  have hy : x ^ 2 < 0.39479 := by nlinarith
  have hq : 0 < 1 - x ^ 2 / 3 := by linarith
  have h1 : cos x * x ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) * x := mul_le_mul_of_nonneg_right L1 hx0.le
  have h2 : (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) * (1 - x ^ 2 / 3) ≤
      sin x * (1 - x ^ 2 / 3) := mul_le_mul_of_nonneg_right L4 hq.le
  have e : (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) * (1 - x ^ 2 / 3) -
      (1 - x ^ 2 / 2 + x ^ 4 / 24) * x = x ^ 5 * (1 / 45 - x ^ 2 / 336 + x ^ 4 / 15120) := by ring
  have hp : 0 < x ^ 5 * (1 / 45 - x ^ 2 / 336 + x ^ 4 / 15120) := by
    apply mul_pos (pow_pos hx0 5)
    have : 0 ≤ x ^ 4 := by positivity
    linarith
  linarith

theorem keyB (x : ℝ) (hx0 : 0 < x) (hx1 : x < 0.62832) :
    π ^ 3 * (sin x * (1 - x ^ 2 / 3) - cos x * x) < 0.724 * sin x * x ^ 4 := by
  have L2 := sin_le x hx0.le
  have L3 := le_cos x hx0.le
  have L5 := Real.sin_ge_sub_cube hx0.le
  have hy : x ^ 2 < 0.39479 := by nlinarith
  have hq : 0 < 1 - x ^ 2 / 3 := by linarith
  have h4 : sin x * (1 - x ^ 2 / 3) ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) * (1 - x ^ 2 / 3) :=
    mul_le_mul_of_nonneg_right L2 hq.le
  have h5 : (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) * x ≤ cos x * x :=
    mul_le_mul_of_nonneg_right L3 hx0.le
  have e2 : (x - x ^ 3 / 6 + x ^ 5 / 120) * (1 - x ^ 2 / 3) -
      (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) * x = x ^ 5 * (1 / 45 - x ^ 2 / 720) := by ring
  have hDle : sin x * (1 - x ^ 2 / 3) - cos x * x ≤ x ^ 5 * (1 / 45 - x ^ 2 / 720) := by linarith
  have hP3lo := pi3_lo
  have hP3hi := pi3_hi
  have hB0 : 0 ≤ 0.724 / 6 - π ^ 3 / 720 := by linarith
  have hB1 : 0.724 / 6 - π ^ 3 / 720 ≤ 0.0777 := by linarith
  have hyB : x ^ 2 * (0.724 / 6 - π ^ 3 / 720) ≤ 0.39479 * 0.0777 :=
    mul_le_mul hy.le hB1 hB0 (by norm_num)
  have hbr : 0 < 0.724 * (1 - x ^ 2 / 6) - π ^ 3 * (1 / 45 - x ^ 2 / 720) := by
    have e3 : 0.724 * (1 - x ^ 2 / 6) - π ^ 3 * (1 / 45 - x ^ 2 / 720) =
        (0.724 - π ^ 3 / 45) - x ^ 2 * (0.724 / 6 - π ^ 3 / 720) := by ring
    rw [e3]
    linarith
  have hx5 : 0 < x ^ 5 := pow_pos hx0 5
  have m1 : π ^ 3 * (sin x * (1 - x ^ 2 / 3) - cos x * x) ≤
      π ^ 3 * (x ^ 5 * (1 / 45 - x ^ 2 / 720)) :=
    mul_le_mul_of_nonneg_left hDle (by positivity)
  have m2 : π ^ 3 * (x ^ 5 * (1 / 45 - x ^ 2 / 720)) < 0.724 * (x - x ^ 3 / 6) * x ^ 4 := by
    have h := mul_pos hx5 hbr
    have e4 : x ^ 5 * (0.724 * (1 - x ^ 2 / 6) - π ^ 3 * (1 / 45 - x ^ 2 / 720)) =
        0.724 * (x - x ^ 3 / 6) * x ^ 4 - π ^ 3 * (x ^ 5 * (1 / 45 - x ^ 2 / 720)) := by ring
    linarith
  have m3 : 0.724 * (x - x ^ 3 / 6) * x ^ 4 ≤ 0.724 * sin x * x ^ 4 := by
    have : 0 ≤ x ^ 4 := by positivity
    have := mul_le_mul_of_nonneg_right L5 this
    linarith
  linarith

theorem bounds (n : ℕ) (hn : 5 ≤ n) :
    (n : ℝ) ^ 2 / (4 * π) - π / 12 - 181 / 1000 / (n : ℝ) ^ 2 < OeisA64313.area n ∧
      OeisA64313.area n < (n : ℝ) ^ 2 / (4 * π) - π / 12 := by
  have hN5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpi2 := Real.pi_lt_d6
  have hpipos := Real.pi_pos
  set N : ℝ := (n : ℝ) with hNdef
  set x : ℝ := π / N with hxdef
  have hNpos : 0 < N := by linarith
  have hx0 : 0 < x := div_pos hpipos hNpos
  have hxle : x ≤ π / 5 := div_le_div_of_nonneg_left hpipos.le (by norm_num) hN5
  have hx1 : x < 0.62832 := by linarith
  have hNx : N = π / x := by rw [hxdef]; field_simp
  have hs : 0 < sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith)
  have hc : 0 < cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have harea : OeisA64313.area n = N * cos x / (4 * sin x) := by
    unfold OeisA64313.area
    rw [← hNdef, ← hxdef, Real.tan_eq_sin_div_cos]
    field_simp
  have kA := keyA x hx0 hx1
  have kB := keyB x hx0 hx1
  constructor
  · have hid : OeisA64313.area n - (N ^ 2 / (4 * π) - π / 12 - 181 / 1000 / N ^ 2) =
        (0.724 * sin x * x ^ 4 - π ^ 3 * (sin x * (1 - x ^ 2 / 3) - cos x * x)) /
          (4 * sin x * x ^ 2 * π ^ 2) := by
      rw [harea, hNx]
      field_simp
      ring
    have : 0 < (0.724 * sin x * x ^ 4 - π ^ 3 * (sin x * (1 - x ^ 2 / 3) - cos x * x)) /
        (4 * sin x * x ^ 2 * π ^ 2) := div_pos (by linarith) (by positivity)
    linarith
  · have hid : N ^ 2 / (4 * π) - π / 12 - OeisA64313.area n =
        π * (sin x * (1 - x ^ 2 / 3) - cos x * x) / (4 * sin x * x ^ 2) := by
      rw [harea, hNx]
      field_simp
      ring
    have : 0 < π * (sin x * (1 - x ^ 2 / 3) - cos x * x) / (4 * sin x * x ^ 2) :=
      div_pos (mul_pos hpipos kA) (by positivity)
    linarith

end AreaError

/-- Modular exclusion for the approximation from below. -/
def H1 : Prop :=
  ∀ n q : ℕ, 5 ≤ n → 0 < q → q ≤ 2*n^2 →
    let α : ℝ := 1/(4*Real.pi)
    let N : ℝ := (n : ℝ)^2
    let a : ℤ := round ((q : ℝ)*α)
    let ε : ℝ := 1/(2*N+1)
    |(q : ℝ)*α - (a : ℝ)| ≤ ε →
    (∀ s : ℕ, 0 < s → s < q → ε < |(s : ℝ)*α - (round ((s : ℝ)*α) : ℝ)|) →
    0 < a → 0 ≤ (q : ℝ)*α - (a : ℝ) →
    let R : ℝ := (q : ℝ)^2/(48*(a : ℝ))
    let E : ℝ := (N+4)/(2*N+1)
    let D : ℝ := 181*(q : ℝ)/(1000*N)
    ∀ w : ℤ, w ≡ a*(n : ℤ)^2 [ZMOD q] → (R-E ≤ (w : ℝ) ∧ (w : ℝ) < R+D) → False

/-- Modular exclusion for the approximation from above. -/
def H2 : Prop :=
  ∀ n q : ℕ, 5 ≤ n → 0 < q → q ≤ 2*n^2 →
    let α : ℝ := 1/(4*Real.pi)
    let N : ℝ := (n : ℝ)^2
    let a : ℤ := round ((q : ℝ)*α)
    let ε : ℝ := 1/(2*N+1)
    |(q : ℝ)*α - (a : ℝ)| ≤ ε →
    (∀ s : ℕ, 0 < s → s < q → ε < |(s : ℝ)*α - (round ((s : ℝ)*α) : ℝ)|) →
    0 < a → (q : ℝ)*α - (a : ℝ) < 0 →
    let R : ℝ := (q : ℝ)^2/(48*(a : ℝ))
    let E : ℝ := (N+4)/(2*N+1)
    let D : ℝ := 181*(q : ℝ)/(1000*N)
    ∀ w : ℤ, w ≡ a*(n : ℤ)^2 [ZMOD q] → (R ≤ (w : ℝ) ∧ (w : ℝ) < R+D+E) → False

theorem modular_gap (lower : H1) (upper : H2) (n : ℕ) (hn : 5 ≤ n) :
    181 / 1000 / (n : ℝ)^2 ≤ Int.fract ((n : ℝ)^2/(4*Real.pi)-Real.pi/12) := by
  classical
  let α : ℝ := 1/(4*Real.pi)
  let N : ℝ := (n : ℝ)^2
  let ε : ℝ := 1/(2*N+1)
  let good (q : ℕ) : Prop :=
    0 < q ∧ q ≤ 2*n^2 ∧ |(q : ℝ)*α-(round ((q : ℝ)*α) : ℝ)| ≤ ε
  have existsGood : ∃ q, good q := by
    obtain ⟨q, hp, hq, he⟩ :=
      Real.exists_nat_abs_mul_sub_round_le α (n := 2*n^2) (by positivity)
    exact ⟨q, hp, hq, by simpa [ε, N] using he⟩
  let q := Nat.find existsGood
  have hq : good q := Nat.find_spec existsGood
  obtain ⟨hq0, hqmax, hqerr⟩ := hq
  have hminimal :
      ∀ s : ℕ, 0 < s → s < q → ε < |(s : ℝ)*α-(round ((s : ℝ)*α) : ℝ)| := by
    intro s hs hsq
    apply lt_of_not_ge
    intro he
    have hgood : good s := ⟨hs, hsq.le.trans hqmax, he⟩
    exact (Nat.find_min' existsGood hgood).not_gt hsq
  let a : ℤ := round ((q : ℝ)*α)
  let u : ℝ := (q : ℝ)*α - (a : ℝ)
  have hu : |u| ≤ ε := hqerr
  have hN5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN25 : (25 : ℝ) ≤ N := by
    have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hN5 2
    norm_num at hs
    exact hs
  have hNpos : 0 < N := by linarith
  have hεpos : 0 < ε := by dsimp [ε]; positivity
  have hεsmall : ε ≤ 1/50 := by
    dsimp only [ε]
    apply (div_le_iff₀ (by positivity : 0 < 2*N+1)).mpr
    linarith
  have hαpos : 0 < α := by dsimp [α]; positivity
  have hαsmall : (1 : ℝ)/13 < α := by
    dsimp only [α]
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith [Real.pi_lt_d6]
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq0
  have hqone : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hqα : α ≤ (q : ℝ)*α := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hqone) hαpos.le]
  have hapos : 0 < (a : ℝ) := by
    have h := (abs_le.mp hu).2
    dsimp only [u] at h
    linarith only [h, hqα, hαsmall, hεsmall]
  have ha : 0 < a := by exact_mod_cast hapos
  have haone : 1 ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
  have hqa : (q : ℝ)*α ≤ (51/50 : ℝ)*(a : ℝ) := by
    have h := (abs_le.mp hu).2
    dsimp only [u] at h
    linarith only [h, hεsmall, haone]
  have hαsq : (51/50 : ℝ) ≤ 192*α^2 := by
    have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/13) hαsmall.le 2
    nlinarith only [hs]
  let extra : ℝ := (q : ℝ)/(48*(a : ℝ)*α)
  have hextraPos : 0 ≤ extra := by dsimp [extra]; positivity
  have hextra : extra ≤ 4 := by
    dsimp only [extra]
    apply (div_le_iff₀ (by positivity : 0 < 48*(a : ℝ)*α)).mpr
    have h := hqa.trans (mul_le_mul_of_nonneg_right hαsq hapos.le)
    apply le_of_mul_le_mul_right _ hαpos
    nlinarith only [h]
  let X : ℝ := N/(4*Real.pi)-Real.pi/12
  let δ : ℝ := Int.fract X
  let k : ℤ := ⌊X⌋
  let w : ℤ := a*(n : ℤ)^2-k*(q : ℤ)
  let R : ℝ := (q : ℝ)^2/(48*(a : ℝ))
  let E : ℝ := (N+4)/(2*N+1)
  let D : ℝ := 181*(q : ℝ)/(1000*N)
  change 181/1000/N ≤ δ
  apply le_of_not_gt
  intro gap
  have hδ0 : 0 ≤ δ := Int.fract_nonneg X
  have hβ : Real.pi/12 = 1/(48*α) := by
    dsimp only [α]
    field_simp [Real.pi_ne_zero] <;> ring
  have hδ : δ = α*N-1/(48*α)-(k : ℝ) := by
    change X-(k : ℝ) = _
    dsimp only [X]
    have hmul : N/(4*Real.pi) = α*N := by
      dsimp only [α]
      field_simp [Real.pi_ne_zero] <;> ring
    rw [hβ, hmul]
  have hw : (w : ℝ) = (a : ℝ)*N-(k : ℝ)*(q : ℝ) := by
    dsimp only [w, N]
    push_cast
    ring
  have identity : (q : ℝ)*δ = (w : ℝ)-R+u*(N+extra) := by
    rw [hδ, hw]
    dsimp only [R, u, extra]
    field_simp [hαpos.ne', hapos.ne'] <;> ring
  have congruence : w ≡ a*(n : ℤ)^2 [ZMOD q] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨k, ?_⟩
    dsimp [w]
    ring
  have qlo : 0 ≤ (q : ℝ)*δ := mul_nonneg hqpos.le hδ0
  have qhi : (q : ℝ)*δ < D := by
    calc
      (q : ℝ)*δ < (q : ℝ)*(181/1000/N) := mul_lt_mul_of_pos_left gap hqpos
      _ = D := by dsimp only [D]; field_simp [hNpos.ne'] <;> ring
  have factorPos : 0 ≤ N+extra := by linarith only [hNpos, hextraPos]
  have factorBound : N+extra ≤ N+4 := by linarith only [hextra]
  have epsilonFactor : ε*(N+4) = E := by dsimp only [ε, E]; ring
  by_cases sign : 0 ≤ u
  · have upperError : u*(N+extra) ≤ E := by
      rw [← epsilonFactor]
      exact mul_le_mul (abs_le.mp hu).2 factorBound factorPos hεpos.le
    have lowerError : 0 ≤ u*(N+extra) := mul_nonneg sign factorPos
    exact lower n q hn hq0 hqmax hqerr hminimal ha sign w congruence
      ⟨by linarith only [identity, qlo, upperError],
        by linarith only [identity, qhi, lowerError]⟩
  · have lowerError : -E ≤ u*(N+extra) := by
      have hnu : -u ≤ ε := by linarith only [(abs_le.mp hu).1]
      have hbound := mul_le_mul hnu factorBound factorPos hεpos.le
      rw [epsilonFactor] at hbound
      linarith only [hbound]
    have upperError : u*(N+extra) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge sign) factorPos
    exact upper n q hn hq0 hqmax hqerr hminimal ha (lt_of_not_ge sign) w congruence
      ⟨by linarith only [identity, qlo, upperError],
        by linarith only [identity, qhi, lowerError]⟩

theorem main : H1 → H2 → type_of% @OeisA64313.conjecture := by
  intro h1 h2 n hn
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  have hpi0 := Real.pi_pos
  rcases (show n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with rfl | rfl | h5
  · rw [a_3]
    have hf : Int.floor (((3 : ℕ) : ℝ) ^ 2 / (4 * Real.pi) - Real.pi / 12) = 0 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor
      · rw [sub_nonneg, div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]; nlinarith
    rw [hf]; rfl
  · rw [a_4]
    have hf : Int.floor (((4 : ℕ) : ℝ) ^ 2 / (4 * Real.pi) - Real.pi / 12) = 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]; nlinarith
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]; nlinarith
    rw [hf]; rfl
  · obtain ⟨hlo, hhi⟩ := AreaError.bounds n h5
    have hfr := modular_gap h1 h2 n h5
    set B : ℝ := (n : ℝ) ^ 2 / (4 * Real.pi) - Real.pi / 12 with hB
    have hfl : Int.floor (area n) = Int.floor B := by
      rw [Int.floor_eq_iff]
      constructor
      · have := Int.self_sub_floor B
        rw [Int.fract] at hfr
        linarith
      · linarith [Int.lt_floor_add_one B]
    rw [a, hfl]

end OMA.R_OeisA64313_conjecture_R2
