import OMAStatements.S_oeis_a012780

-- Problem: A012780: Expansion of e.g.f. arcsin(tan(x)) (odd powers only)
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a012780.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A012780

open Filter
open scoped Topology

noncomputable def seed : ℝ → ℝ := deriv (fun x => Real.arcsin (Real.tan x))

theorem seed_at (x : ℝ) (hc : Real.cos x ≠ 0)
    (h₁ : -1 < Real.tan x) (h₂ : Real.tan x < 1) :
    seed x = (1 / Real.sqrt (1 - Real.tan x ^ 2)) * (1 / Real.cos x ^ 2) :=
  ((Real.hasDerivAt_arcsin h₁.ne' h₂.ne).comp x (Real.hasDerivAt_tan hc)).deriv

theorem seed_zero : seed 0 = 1 := by
  rw [seed_at 0 (by simp) (by simp) (by simp)]
  norm_num

theorem coefficient_eq (a : ℕ → ℤ) (ha : ∀ n : ℕ,
    (a n : ℝ) = iteratedDeriv (2 * n + 1) (fun x => Real.arcsin (Real.tan x)) 0)
    (n : ℕ) : (a n : ℝ) = iteratedDeriv (2 * n) seed 0 := by
  simpa only [iteratedDeriv_succ', seed] using ha n

theorem seed_square_germ : ∀ᶠ x : ℝ in 𝓝 0,
    seed x ^ 2 * Real.cos x ^ 2 * Real.cos (2 * x) = 1 := by
  have ht : ContinuousAt Real.tan (0 : ℝ) := Real.continuousAt_tan.mpr (by simp)
  have ht₁ : ∀ᶠ x : ℝ in 𝓝 0, -1 < Real.tan x := ht.eventually_const_lt (by norm_num)
  have ht₂ : ∀ᶠ x : ℝ in 𝓝 0, Real.tan x < 1 := ht.eventually_lt_const (by norm_num)
  have hc : ∀ᶠ x : ℝ in 𝓝 0, 0 < Real.cos x :=
    Real.continuous_cos.continuousAt.eventually_const_lt (by norm_num)
  filter_upwards [ht₁, ht₂, hc] with x hx₁ hx₂ hcx
  have hpos : 0 < 1 - Real.tan x ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hx₂) (show 0 < 1 + Real.tan x by linarith)]
  have hs : Real.sqrt (1 - Real.tan x ^ 2) ^ 2 = 1 - Real.tan x ^ 2 :=
    Real.sq_sqrt hpos.le
  have htan : Real.tan x * Real.cos x = Real.sin x := by
    rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcx.ne']
  rw [seed_at x hcx.ne' hx₁ hx₂, Real.cos_two_mul]
  field_simp [hcx.ne', (Real.sqrt_pos.2 hpos).ne']
  nlinarith [congrArg (fun t : ℝ => t ^ 2) htan, Real.sin_sq_add_cos_sq x,
    congrArg (fun t : ℝ => t * Real.cos x ^ 2) hs]

def jet : ℕ → Bool → ℤ → ℤ → ℤ
  | 0, false, _, _ => 1
  | 0, true, _, _ => 0
  | n + 1, false, i, j =>
      -i * jet n true (i - 1) j + 2 * j * jet n true (i + 1) (j + 2)
  | n + 1, true, i, j =>
      (i + 1) * jet n false (i + 1) j - i * jet n false (i - 1) j +
      2 * j * jet n false (i + 1) (j + 2) - 2 * j * jet n false (i + 3) (j + 2)

noncomputable def weight (x : ℝ) : ℝ := (Real.sqrt (Real.cos (2 * x)))⁻¹

noncomputable def basis : Bool → ℤ → ℤ → ℝ → ℝ
  | false, i, j, x => Real.cos x ^ i * weight x ^ j
  | true, i, j, x => Real.sin x * (Real.cos x ^ i * weight x ^ j)

theorem weight_deriv {x : ℝ} (hc : 0 < Real.cos (2 * x)) :
    HasDerivAt weight (2 * Real.sin x * Real.cos x * weight x ^ 3) x := by
  have hg : HasDerivAt (fun y : ℝ => Real.cos (2 * y)) (-Real.sin (2 * x) * 2) x := by
    simpa [Function.comp_def] using! (Real.hasDerivAt_cos (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  convert! (hg.sqrt hc.ne').inv (Real.sqrt_pos.2 hc).ne' using 1
  simp only [weight, Real.sin_two_mul]
  field_simp

theorem weight_ne {x : ℝ} (hc : 0 < Real.cos (2 * x)) : weight x ≠ 0 :=
  inv_ne_zero (Real.sqrt_pos.2 hc).ne'

theorem zpow_smooth {f : ℝ → ℝ} {x : ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f x)
    (h : f x ≠ 0) (k : ℤ) : ContDiffAt ℝ n (fun y => f y ^ k) x := by
  cases k with
  | ofNat k => simpa using hf.pow k
  | negSucc k => simpa [zpow_negSucc, Pi.inv_apply] using! (hf.pow (k + 1)).inv (pow_ne_zero _ h)

theorem basis_smooth (b : Bool) (i j : ℤ) (n : ℕ) : ContDiffAt ℝ n (basis b i j) 0 := by
  have hc : ContDiffAt ℝ n Real.cos 0 := Real.contDiff_cos.contDiffAt
  have hc₂ : ContDiffAt ℝ n (fun x : ℝ => Real.cos (2 * x)) 0 := by fun_prop
  have hw : ContDiffAt ℝ n weight 0 :=
    (hc₂.sqrt (by norm_num)).inv (by norm_num)
  have hb := (zpow_smooth hc (by simp) i).mul (zpow_smooth hw (by simp [weight]) j)
  cases b with
  | false => exact hb
  | true => exact Real.contDiff_sin.contDiffAt.mul hb

theorem basis_deriv_false (i j : ℤ) {x : ℝ} (hc : Real.cos x ≠ 0)
    (hc₂ : 0 < Real.cos (2 * x)) :
    HasDerivAt (basis false i j)
      (-(i : ℝ) * basis true (i - 1) j x + 2 * (j : ℝ) * basis true (i + 1) (j + 2) x) x := by
  have hw := weight_ne hc₂
  have hd := ((hasDerivAt_zpow i _ (Or.inl hc)).comp x (Real.hasDerivAt_cos x)).mul
    ((hasDerivAt_zpow j _ (Or.inl hw)).comp x (weight_deriv hc₂))
  convert! hd using 1
  simp only [basis, Function.comp_apply, zpow_add₀ hc, zpow_one]
  have hj : weight x ^ (j + 2) = weight x ^ (j - 1) * weight x ^ (3 : ℕ) := by
    convert zpow_add₀ hw (j - 1) 3 using 1 <;> norm_num
    ring_nf

  rw [hj]
  ring

theorem basis_deriv_true (i j : ℤ) {x : ℝ} (hc : Real.cos x ≠ 0)
    (hc₂ : 0 < Real.cos (2 * x)) :
    HasDerivAt (basis true i j)
      (((i : ℝ) + 1) * basis false (i + 1) j x - (i : ℝ) * basis false (i - 1) j x +
      2 * (j : ℝ) * basis false (i + 1) (j + 2) x -
      2 * (j : ℝ) * basis false (i + 3) (j + 2) x) x := by
  convert! (Real.hasDerivAt_sin x).mul (basis_deriv_false i j hc hc₂) using 1
  have hp : Real.cos x ^ (i + 1) = Real.cos x ^ (i - 1) * Real.cos x ^ (2 : ℕ) := by
    convert zpow_add₀ hc (i - 1) 2 using 1 <;> norm_num
    ring_nf
  have hq : Real.cos x ^ (i + 3) = Real.cos x ^ (i + 1) * Real.cos x ^ (2 : ℕ) := by
    convert zpow_add₀ hc (i + 1) 2 using 1 <;> norm_num
    ring_nf
  have hr : Real.cos x ^ i * Real.cos x = Real.cos x ^ (i + 1) := by
    simp [zpow_add₀ hc]
  simp only [basis]
  linear_combination (norm := ring_nf) ((i : ℝ) * weight x ^ j) * hp +
    (-(2 * (j : ℝ)) * weight x ^ (j + 2)) * hq - weight x ^ j * hr +
    ((i : ℝ) * Real.cos x ^ (i - 1) * weight x ^ j -
    2 * (j : ℝ) * Real.cos x ^ (i + 1) * weight x ^ (j + 2)) * (Real.sin_sq_add_cos_sq x)

theorem good_germ : ∀ᶠ x : ℝ in 𝓝 0, 0 < Real.cos x ∧ 0 < Real.cos (2 * x) := by
  have h : ContinuousAt (fun y : ℝ => Real.cos (2 * y)) 0 := by fun_prop
  exact (Real.continuous_cos.continuousAt.eventually_const_lt (by norm_num)).and
    (h.eventually_const_lt (by norm_num))

theorem jet_eq (n : ℕ) (b : Bool) (i j : ℤ) :
    iteratedDeriv n (basis b i j) 0 = (jet n b i j : ℝ) := by
  induction n generalizing b i j with
  | zero => cases b <;> simp [jet, basis, weight]
  | succ n ih =>
    rw [iteratedDeriv_succ']
    cases b with
    | false =>
      have hg : deriv (basis false i j) =ᶠ[𝓝 0] (fun x =>
          -(i : ℝ) * basis true (i - 1) j x + 2 * (j : ℝ) * basis true (i + 1) (j + 2) x) := by
        filter_upwards [good_germ] with x hx
        exact (basis_deriv_false i j hx.1.ne' hx.2).deriv
      have hs (c : ℝ) (u v : ℤ) : ContDiffAt ℝ n (fun x => c * basis true u v x) 0 :=
        contDiffAt_const.mul (basis_smooth _ _ _ _)
      rw [hg.iteratedDeriv_eq n, iteratedDeriv_fun_add (hs _ _ _) (hs _ _ _)]
      simp only [iteratedDeriv_const_mul_field, ih, jet, Int.cast_add, Int.cast_mul,
        Int.cast_neg, Int.cast_ofNat]
    | true =>
      have hg : deriv (basis true i j) =ᶠ[𝓝 0] (fun x =>
          (((i : ℝ) + 1) * basis false (i + 1) j x - (i : ℝ) * basis false (i - 1) j x +
          2 * (j : ℝ) * basis false (i + 1) (j + 2) x -
          2 * (j : ℝ) * basis false (i + 3) (j + 2) x)) := by
        filter_upwards [good_germ] with x hx
        exact (basis_deriv_true i j hx.1.ne' hx.2).deriv
      have hs (c : ℝ) (u v : ℤ) : ContDiffAt ℝ n (fun x => c * basis false u v x) 0 :=
        contDiffAt_const.mul (basis_smooth _ _ _ _)
      rw [hg.iteratedDeriv_eq n, iteratedDeriv_fun_sub (((hs _ _ _).sub (hs _ _ _)).add
        (hs _ _ _)) (hs _ _ _), iteratedDeriv_fun_add ((hs _ _ _).sub (hs _ _ _)) (hs _ _ _),
        iteratedDeriv_fun_sub (hs _ _ _) (hs _ _ _)]
      simp only [iteratedDeriv_const_mul_field, ih, jet, Int.cast_add, Int.cast_sub,
        Int.cast_mul, Int.cast_one, Int.cast_ofNat]

theorem seed_basis : seed =ᶠ[𝓝 0] basis false (-1) 1 := by
  have ht : ContinuousAt Real.tan (0 : ℝ) := Real.continuousAt_tan.mpr (by simp)
  have ht₁ : ∀ᶠ x : ℝ in 𝓝 0, -1 < Real.tan x := ht.eventually_const_lt (by norm_num)
  have ht₂ : ∀ᶠ x : ℝ in 𝓝 0, Real.tan x < 1 := ht.eventually_lt_const (by norm_num)
  filter_upwards [good_germ, seed_square_germ, ht₁, ht₂] with x hx hsq hx₁ hx₂
  have hg : 0 ≤ seed x := by rw [seed_at x hx.1.ne' hx₁ hx₂]; positivity
  have h : (seed x * Real.cos x * Real.sqrt (Real.cos (2 * x))) ^ 2 = 1 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hx.2.le, hsq]
  have h' := congrArg Real.sqrt h
  have hcos := hx.1
  rw [Real.sqrt_sq (by positivity), Real.sqrt_one] at h'
  simp only [basis, weight, zpow_neg_one, zpow_one]
  field_simp [hx.1.ne', (Real.sqrt_pos.2 hx.2).ne']
  nlinarith [h']

theorem a_eq_jet (a : ℕ → ℤ) (ha : ∀ n : ℕ,
    (a n : ℝ) = iteratedDeriv (2 * n + 1) (fun x => Real.arcsin (Real.tan x)) 0)
    (n : ℕ) : a n = jet (2 * n) false (-1) 1 := by
  exact_mod_cast (coefficient_eq a ha n).trans ((seed_basis.iteratedDeriv_eq _).trans
    (jet_eq _ _ _ _))


theorem jet_mod {k : ℤ} (n : ℕ) (s : Bool) {i i' j j' : ℤ}
    (hi : i ≡ i' [ZMOD k]) (hj : j ≡ j' [ZMOD k]) :
    jet n s i j ≡ jet n s i' j' [ZMOD k] := by
  induction n generalizing s i i' j j' with
  | zero => cases s <;> exact .rfl
  | succ n ih =>
    have shifted (r : ℤ) : i+r ≡ i'+r [ZMOD k] := hi.add_right r
    have negShift : i-1 ≡ i'-1 [ZMOD k] := hi.sub_right 1
    have plusTwo : j+2 ≡ j'+2 [ZMOD k] := hj.add_right 2
    have factor : 2*j ≡ 2*j' [ZMOD k] := hj.mul_left 2
    cases s with
    | false =>
      exact (hi.neg.mul (ih true negShift hj)).add (factor.mul (ih true (shifted 1) plusTwo))
    | true =>
      exact ((((shifted 1).mul (ih false (shifted 1) hj)).sub
        (hi.mul (ih false negShift hj))).add (factor.mul (ih false (shifted 1) plusTwo))).sub
        (factor.mul (ih false (shifted 3) plusTwo))

abbrev Families := ℤ → ℤ → ℤ

def increment (v : Families) (z j : ℤ) : ℤ :=
  let i := 2*z+1
  (-2*z^2-2*z-1) * v z j + i*z * v (z-1) j
    - j*(2*i+1) * v z (j+2) + 2*j*(i+1) * v (z+1) (j+2)
    + 2*j*(j+2) * (v (z+1) (j+4) - v (z+2) (j+4))

def increase : Module.End ℤ Families where
  toFun := increment
  map_add' f g := by funext z j; dsimp [increment]; ring
  map_smul' c f := by funext z j; dsimp [increment]; ring

def stepOp : Module.End ℤ Families := 1 + 2 • increase

def evenJet (n : ℕ) : Families := fun z j => jet (2*n) false (2*z+1) j

theorem evenJet_step (n : ℕ) : evenJet (n+1) = stepOp (evenJet n) := by
  funext z j
  change jet (2*(n+1)) false (2*z+1) j =
    jet (2*n) false (2*z+1) j + (2:ℤ) * increment (evenJet n) z j
  rw [show 2*(n+1) = 2*n+1+1 by omega]
  simp only [jet, increment, evenJet]
  ring_nf

theorem evenJet_pow (n : ℕ) : evenJet n = (stepOp ^ n) (evenJet 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [evenJet_step, ih, pow_succ']; rfl

theorem stepOp_lift (s : ℕ) : ∃ b : Module.End ℤ Families,
    stepOp ^ (2^s) = 1 + ((2:ℕ)^(s+1)) • b := by
  induction s with
  | zero => exact ⟨increase, by simp [stepOp]⟩
  | succ s ih =>
    obtain ⟨b,hb⟩ := ih
    let q := (2:ℕ)^s
    have hq : 2^(s+1) = q+q := by dsimp [q]; rw [pow_succ]; omega
    refine ⟨b + q • (b*b), ?_⟩
    rw [pow_succ 2 s, pow_mul, hb, sq, add_mul, mul_add, mul_add, one_mul,
      mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add, smul_smul]
    rw [show (2:ℕ)^(s+1+1) = 2^(s+1)+2^(s+1) by rw [pow_succ 2 (s+1)]; omega,
      show (2^(s+1)+2^(s+1))*q = 2^(s+1)*2^(s+1) by rw [hq]; ring, add_smul]
    abel

theorem evenJet_period_two (s n : ℕ) :
    jet (2*(n+2^s)) false (-1) 1 ≡ jet (2*n) false (-1) 1 [ZMOD (2:ℤ)^(s+1)] := by
  obtain ⟨b,hb⟩ := stepOp_lift s
  have e : evenJet (n+2^s) = (1 + ((2:ℕ)^(s+1)) • b) (evenJet n) := by
    rw [Nat.add_comm, evenJet_pow, pow_add, hb, evenJet_pow n]; rfl
  have ee := congrFun (congrFun e (-1)) 1
  change jet (2*(n+2^s)) false (-1) 1 =
    jet (2*n) false (-1) 1 + ((2:ℕ)^(s+1)) • b (evenJet n) (-1) 1 at ee
  rw [ee, Int.modEq_iff_dvd, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact ⟨-b (evenJet n) (-1) 1, by ring⟩

noncomputable def wave : List ℤ → ℤ → ℝ → ℝ
  | [], m => fun x => Real.cos (m*x)
  | h :: l, m => wave l (m+h) + wave l (m-h)

def moment : List ℤ → ℤ → ℕ → ℤ
  | [], m, n => (-(m^2))^n
  | h :: l, m, n => moment l (m+h) n + moment l (m-h) n

theorem wave_formula (l : List ℤ) (m : ℤ) (x : ℝ) :
    wave l m x = (2:ℝ)^l.length * Real.cos (m*x) *
      (l.map (fun h : ℤ => Real.cos (h*x))).prod := by
  induction l generalizing m with
  | nil => simp [wave]
  | cons h l ih =>
    simp only [wave, Pi.add_apply, ih, Int.cast_add, Int.cast_sub, add_mul, sub_mul,
      Real.cos_add, Real.cos_sub, List.length_cons, List.map_cons, List.prod_cons, pow_succ]
    ring

theorem wave_smooth (l : List ℤ) (m : ℤ) (r : ℕ) : ContDiff ℝ r (wave l m) := by
  induction l generalizing m with
  | nil => exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  | cons h l ih => exact (ih _).add (ih _)

theorem wave_deriv (l : List ℤ) (m : ℤ) (n : ℕ) :
    iteratedDeriv (2*n) (wave l m) 0 = (moment l m n : ℝ) := by
  induction l generalizing m with
  | nil =>
    simp only [wave, moment, iteratedDeriv_comp_const_mul Real.contDiff_cos,
      Real.iteratedDeriv_even_cos, Pi.mul_apply, Pi.pow_apply, mul_zero, Real.cos_zero,
      mul_one, Int.cast_pow, Int.cast_neg, pow_mul, Pi.neg_apply, Pi.one_apply]
    ring
  | cons h l ih =>
    rw [wave, iteratedDeriv_add (wave_smooth _ _ _).contDiffAt
      (wave_smooth _ _ _).contDiffAt, ih, ih, moment, Int.cast_add]

theorem power_period {p s n : ℕ} (hp : p.Prime) (hn : s ≤ n) (v : ℤ) :
    v^(n+(p^s).totient) ≡ v^n [ZMOD ↑(p^s : ℕ)] := by
  by_cases hv : (p:ℤ) ∣ v
  · have hd : ((p^s : ℕ):ℤ) ∣ v^n := by
      rw [Nat.cast_pow]
      exact (pow_dvd_pow_of_dvd hv s).trans (pow_dvd_pow v hn)
    rw [Int.modEq_iff_dvd, pow_add]
    simpa only [mul_sub, mul_one] using dvd_mul_of_dvd_left hd (1-v^(p^s).totient)
  · have hc : IsCoprime ((p:ℤ)^s) v := by
      exact ((Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd.mpr hv).pow_left
    have hu : IsUnit (v : ZMod (p^s)) :=
      (ZMod.coe_int_isUnit_iff_isCoprime _ _).2 (by simpa using hc)
    obtain ⟨u,hu⟩ := hu
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    push_cast
    rw [pow_add, ← hu]
    have he := congrArg (fun t : (ZMod (p^s))ˣ => (t : ZMod (p^s))) (ZMod.pow_totient u)
    have he' : (u : ZMod (p^s)) ^ (p^s).totient = 1 := he
    rw [he', mul_one]

theorem moment_period {p s n : ℕ} (hp : p.Prime) (hn : s ≤ n) (l : List ℤ) (m : ℤ) :
    moment l m (n+(p^s).totient) ≡ moment l m n [ZMOD ↑(p^s : ℕ)] := by
  induction l generalizing m with
  | nil => exact power_period hp hn _
  | cons h l ih => exact (ih _).add (ih _)

open Filter
open scoped Topology

def frequencies (r : ℕ) : List ℤ := List.replicate (2*r) 1 ++ List.replicate r 2

theorem scaled_jet (r n : ℕ) :
    (2:ℤ)^(frequencies r).length * jet (2*n) false (2*r : ℕ) (-(2*r : ℕ) : ℤ) =
      moment (frequencies r) 0 n := by
  have hc : ∀ᶠ x : ℝ in 𝓝 0, 0 < Real.cos (2*x) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt.eventually_const_lt
      (by norm_num)
  have he : wave (frequencies r) 0 =ᶠ[𝓝 (0:ℝ)]
      (fun x => (2:ℝ)^(frequencies r).length * basis false (2*r : ℕ) (-(2*r : ℕ) : ℤ) x) := by
    filter_upwards [hc] with x hx
    rw [wave_formula]
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one, basis, weight, zpow_neg,
      zpow_natCast, inv_pow, inv_inv]
    simp [frequencies, pow_mul, Real.sq_sqrt hx.le]
  have ee := he.iteratedDeriv_eq (2*n)
  rw [wave_deriv, iteratedDeriv_const_mul_field, jet_eq] at ee
  exact_mod_cast ee.symm

def PeriodAt (a : ℕ → ℤ) (k : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, a (n+k.totient) ≡ a n [ZMOD ↑k]

theorem multiple_period {a : ℕ → ℤ} {k d N : ℕ}
    (h : ∀ n ≥ N, a (n+d) ≡ a n [ZMOD ↑k]) (e n : ℕ) (hn : N ≤ n) :
    a (n+d*e) ≡ a n [ZMOD ↑k] := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact (h _ (by omega)).trans ih

theorem combine_period {a : ℕ → ℤ} {k l : ℕ} (hc : k.Coprime l)
    (h : PeriodAt a k) (g : PeriodAt a l) : PeriodAt a (k*l) := by
  obtain ⟨N,hN⟩ := h
  obtain ⟨M,hM⟩ := g
  refine ⟨max N M, fun n hn => ?_⟩
  rw [Nat.totient_mul hc, Nat.cast_mul]
  apply (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hc)).mp
  constructor
  · exact multiple_period hN _ _ (by omega)
  · rw [Nat.mul_comm k.totient l.totient]
    exact multiple_period hM _ _ (by omega)

theorem odd_period {p s : ℕ} (hp : p.Prime) (ho : Odd (p^s)) :
    PeriodAt (fun n => jet (2*n) false (-1) 1) (p^s) := by
  obtain ⟨r,hr⟩ := ho
  have hr' : ((p^s : ℕ):ℤ) = 2*(r:ℤ)+1 := by exact_mod_cast hr
  push_cast at hr'
  have hi : (-1:ℤ) ≡ ((2*r : ℕ):ℤ) [ZMOD ↑(p^s : ℕ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨1, ?_⟩
    push_cast
    omega
  have hj : (1:ℤ) ≡ -((2*r : ℕ):ℤ) [ZMOD ↑(p^s : ℕ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-1, ?_⟩
    push_cast
    omega
  have hunit : IsUnit (2 : ZMod (p^s)) := by
    exact (ZMod.isUnit_iff_coprime 2 _).2 (Nat.coprime_two_left.mpr ⟨r,hr⟩)
  refine ⟨s, fun n hn => ?_⟩
  change jet _ false _ _ ≡ jet _ false _ _ [ZMOD _]
  apply (jet_mod _ false hi hj).trans
  apply Int.ModEq.trans _ (jet_mod _ false hi hj).symm
  have hm := moment_period hp hn (frequencies r) 0
  rw [← scaled_jet, ← scaled_jet] at hm
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  apply (hunit.pow (frequencies r).length).mul_left_cancel
  simpa using (ZMod.intCast_eq_intCast_iff _ _ _).mpr hm

theorem jet_period (k : ℕ) : PeriodAt (fun n => jet (2*n) false (-1) 1) k := by
  induction k using Nat.recOnPosPrimePosCoprime with
  | prime_pow p s hp hs =>
    by_cases h : p = 2
    · subst p
      obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
      refine ⟨0, fun n _ => ?_⟩
      simpa [Nat.totient_prime_pow_succ Nat.prime_two] using evenJet_period_two t n
    · exact odd_period hp ((hp.odd_of_ne_two h).pow)
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨0, by simp [Int.modEq_iff_dvd]⟩
  | coprime k l _ _ hc ih₁ ih₂ => exact combine_period hc ih₁ ih₂

end A012780

theorem OMA.solution : type_of% @OMA.S_oeis_a012780.main := by
  intro a ha k _
  obtain ⟨N,hN⟩ := A012780.jet_period k
  exact ⟨N, fun n hn => by simpa only [A012780.a_eq_jet a ha] using hN n hn⟩
