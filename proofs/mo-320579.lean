import OMAStatements.S_mo_320579
import Mathlib

open LiouvilleNumber MvPolynomial OMA.S_mo_320579

private noncomputable def surface (t : ℝ) : MvPolynomial (Fin 3) ℝ :=
  X 0 * X 2 - X 1 ^ 2 + C t * X 0 * X 1 - C (t^2) * X 0 ^ 2

private lemma hit {t s q : ℝ} {p d : ℕ} (hq : q = (d:ℝ))
    (hp : s*q = p) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hd : 10 ≤ q) (he : q^3 * (t-s) < 1/10) :
    eval (orbitPt ![t,t^2,t^3] ((d:ℤ)^3)) (surface t) = 0 := by
  let x := q^3 * (t-s)
  have hx : 0 ≤ x := mul_nonneg (by positivity) (sub_nonneg.mpr hst)
  have hx' : x < 1/10 := he
  have h1 : Int.fract (q^3*t) = x := Int.fract_eq_iff.mpr ⟨hx, by linarith, (p:ℤ)*d^2, by push_cast; rw [← hq, ← hp]; dsimp [x]; ring⟩
  have h2 : Int.fract (q^3*t^2) = x*(t+s) := by
    apply Int.fract_eq_iff.mpr
    refine ⟨mul_nonneg hx (by linarith), ?_, (p:ℤ)^2*d, ?_⟩
    · nlinarith [mul_nonneg hx (show 0 ≤ 2-(t+s) by linarith)]
    · push_cast; rw [← hq, ← hp]; dsimp [x]; ring
  have ht0 : 0 ≤ t := hs.trans hst
  have ht2 : t^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 1+t by linarith)]
  have hs2 : s^2 ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ 1-s by linarith) (show 0 ≤ 1+s by linarith)]
  have hts : t*s ≤ 1 := by nlinarith [sq_nonneg (t-s)]
  have h3 : Int.fract (q^3*t^3) = x*(t^2+t*s+s^2) := by
    apply Int.fract_eq_iff.mpr
    refine ⟨mul_nonneg hx (by positivity), ?_, (p:ℤ)^3, ?_⟩
    · nlinarith [mul_nonneg hx (show 0 ≤ 3-(t^2+t*s+s^2) by linarith)]
    · push_cast; rw [← hp]; dsimp [x]; ring
  simp [surface, orbitPt, ← hq, h1, h2, h3] <;> ring

private lemma independent (t : ℝ) (h : Transcendental ℚ t) :
    LinearIndependent ℚ (Fin.cons 1 ![t,t^2,t^3] : Fin 4 → ℝ) := by
  let F := (Polynomial.aeval (R:=ℚ) t).toLinearMap
  have hi := ((Polynomial.basisMonomials ℚ).linearIndependent.map' F
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp h))).comp
      (fun i : Fin 4 => i.val) Fin.val_injective
  have heq : (Fin.cons 1 ![t,t^2,t^3] : Fin 4 → ℝ) = ((F ∘ (Polynomial.basisMonomials ℚ)) ∘ fun i : Fin 4 => i.val) := by
    funext i
    fin_cases i <;> simp [F, Function.comp_def, Polynomial.coe_basisMonomials, Polynomial.aeval_monomial]
  rw [heq]; exact hi

theorem OMA.solution : type_of% @OMA.S_mo_320579.main := by
  classical
  let t := liouvilleNumber 10
  have htr : Transcendental ℚ t := fun ha => (transcendental_liouvilleNumber (m:=10) (by decide)) ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr ha)
  refine ⟨3, ![t,t^2,t^3], independent t htr, surface t, ?_, ?_⟩
  · intro h
    have := congrArg (eval (![0,1,0] : Fin 3 → ℝ)) h
    norm_num [surface] at this
  · intro hfin
    obtain ⟨B,hB⟩ := hfin.bddAbove
    let k := B.natAbs + 4
    let d := 10^k.factorial
    let q : ℝ := d
    let s := partialSum 10 k
    obtain ⟨p,hp⟩ := partialSum_eq_rat (m:=10) (by decide) k
    have hdN : 10 ≤ d := by simpa [d] using Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.factorial_pos k)
    have hd : 10 ≤ q := by dsimp [q]; exact_mod_cast hdN
    have hq : 0 < q := by linarith
    have hs : 0 ≤ s := by dsimp [s,partialSum]; positivity
    have hsum : s + remainder 10 k = t := partialSum_add_remainder (by norm_num : (1:ℝ)<10) k
    have hst : s ≤ t := by linarith [remainder_pos (by norm_num : (1:ℝ)<10) k]
    have ht : t ≤ 1 := by
      have h := partialSum_add_remainder (by norm_num : (1:ℝ)<10) 1
      have h' := remainder_lt 1 (by norm_num : (2:ℝ)≤10)
      norm_num [partialSum,Finset.sum_range_succ] at h h'
      dsimp [t]; linarith
    have hdiff : t - s < 1 / q^k := by
      have h := remainder_lt k (by norm_num : (2:ℝ)≤10)
      rw [← hsum]; simpa [q,d] using h
    have h4 : q^4 ≤ q^k := pow_le_pow_right₀ (by linarith) (by dsimp [k]; omega)
    have hh : (t-s)*q^4 < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr hst)) ((lt_div_iff₀ (by positivity)).mp hdiff)
    have he : q^3*(t-s)<1/10 := by
      by_contra! hn
      nlinarith [mul_le_mul_of_nonneg_left hn hq.le]
    have hhit := hit (d:=d) (p:=p) (q:=q) (s:=s) (t:=t) rfl
      ((eq_div_iff (ne_of_gt hq)).mp (by simpa [s,q,d] using hp)) hs hst ht hd he
    have bound : (d:ℤ)^3 ≤ B := hB hhit
    have hkd : k < d := (k.lt_two_pow_self).trans_le ((Nat.pow_le_pow_left (by decide : 2 ≤ 10) k).trans (Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.self_le_factorial k)))
    have hk : (k:ℤ) < d := by exact_mod_cast hkd
    have hb : B ≤ (B.natAbs:ℤ) := Int.le_natAbs
    have hdd : (d:ℤ) ≤ (d:ℤ)^3 := by simpa using (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ d by omega)) (show 1 ≤ 3 by decide) : (d:ℤ)^1 ≤ (d:ℤ)^3)
    dsimp [k] at hk; omega
