import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1
import Mathlib

/-!
The Gaussian cusp recursion implements quarter-translation and Fricke
inversion on the normalized weight-two Abel periods at level 32. The
positive denominator decreases strictly except at the two explicit base
cases. Twisting these periods gives a finite Fourier transform with one
Gauss multiplier for each odd prime in the squarefree part.

The inputs are the Abel periods of y² = x³ − x, central Abel vanishing
for the congruent-number curves (the CM theorem of Coates and Wiles, 1977),
and a coefficient identity from quadratic Gauss sums and the twist of the
local Euler factors. The proof below verifies the recursion, the transport
of the limits, and the product of the finite Fourier transforms.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R2

open Filter
open scoped BigOperators Topology

/-- The rational argument in the inversion step is represented without
reducing the fraction. The proof uses only the bound on the denominator. -/
theorem cusp_value (M : ℚ → ℂ)
    (hT : ∀ (r : ℚ) (k : ℤ), M (r + (k : ℚ) / 4) = Complex.I ^ (k % 4).toNat * M r)
    (hW : ∀ r : ℚ, r ≠ 0 → M r + M (-1 / (32*r)) = M 0) (r : ℚ) :
    let i : GaussianInt := ⟨0, 1⟩
    let step := fun (f : ℤ → ℕ → GaussianInt) (x : ℤ) (d : ℕ) ↦
      let k := (2*x + d) / (2*d)
      let b := x - k*d
      i ^ (k % 4).toNat * (if b = 0 then 1 else if 2*b = -(d : ℤ) then 1-i
        else 1 - f (if b < 0 then d else -(d : ℤ)) (2*b.natAbs))
    let aux := fun fuel => Nat.rec (motive := fun _ ↦ ℤ → ℕ → GaussianInt)
      (fun _ _ ↦ 0) (fun _ prev ↦ step prev) fuel
    M r = GaussianInt.toComplex (aux r.den (4*r.num) r.den) * M 0 := by
  intro i step aux
  have hi : GaussianInt.toComplex i = Complex.I := by
    simpa [i] using GaussianInt.toComplex_def' 0 1
  have haux : ∀ (fuel : ℕ) (x : ℤ) (d : ℕ), 0 < d → d ≤ fuel →
      M ((x : ℚ) / (4*d)) = GaussianInt.toComplex (aux fuel x d) * M 0 := by
    intro fuel
    induction fuel with
    | zero => intro x d hd hle; omega
    | succ fuel ih =>
      intro x d hd hle
      let k : ℤ := (2*x + d) / (2*d)
      let b : ℤ := x-k*d
      have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
      have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
      have hbq : ((x : ℚ) / (4*d)) = (b : ℚ) / (4*d) + (k : ℚ) / 4 := by
        have hx : x = b + k * (d : ℤ) := by dsimp only [b]; ring
        have hxc : (x : ℚ) = (b : ℚ) + (k : ℚ) * (d : ℚ) := by exact_mod_cast hx
        rw [hxc]
        field_simp
      have hk₀ : (0 : ℤ) ≤ (2*x+d) % (2*d) := Int.emod_nonneg _ (by omega)
      have hk₁ : (2*x+d) % (2*d) < (2*d : ℤ) := Int.emod_lt_of_pos _ (by omega)
      have hk₂ : (2*x+d) % (2*d) = 2*b+d := by
        dsimp only [k, b]
        linear_combination Int.emod_add_ediv_mul (2*x+(d : ℤ)) (2*d)
      have blo : -(d : ℤ) ≤ 2*b := by omega
      have bhi : 2*b < (d : ℤ) := by omega
      change M ((x : ℚ) / (4*d)) = GaussianInt.toComplex
        (i ^ (k % 4).toNat * (if b = 0 then 1 else if 2*b = -(d : ℤ) then 1-i
          else 1 - aux fuel (if b < 0 then d else -(d : ℤ)) (2*b.natAbs))) * M 0
      rw [hbq, hT, map_mul, map_pow, mul_assoc, hi]
      congr 1
      by_cases bzero : b = 0
      · simp [bzero]
      simp only [if_neg bzero]
      by_cases btie : 2*b = -(d : ℤ)
      · have bq : (b : ℚ) / (4*d) = -(1/8 : ℚ) := by
          have hc : 2 * (b : ℚ) = -(d : ℚ) := by exact_mod_cast btie
          field_simp
          linarith
        rw [bq, if_pos btie, map_sub, map_one, hi]
        have he := hW (-(1/8 : ℚ)) (by norm_num)
        norm_num at he
        have he' : M (1/4) = Complex.I * M 0 := by simpa using hT 0 1
        rw [he'] at he
        linear_combination he
      · have hbn : 0 < b.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr bzero)
        have hba : 2*b.natAbs < d := by omega
        let y : ℤ := if b < 0 then d else -(d : ℤ)
        have hB : (b : ℚ) ≠ 0 := by exact_mod_cast bzero
        have hrec : (y : ℚ) / (4*(2*b.natAbs : ℕ)) = -1 / (32*((b : ℚ)/(4*d))) := by
          by_cases hn : b < 0
          · have hneg : (b.natAbs : ℚ) = -(b : ℚ) := by
              simpa only [Int.cast_natCast, Int.cast_neg] using
                congrArg (fun z : ℤ => (z : ℚ)) (Int.ofNat_natAbs_of_nonpos hn.le)
            have hy : y = (d : ℤ) := if_pos hn
            rw [hy]
            push_cast
            rw [hneg]
            field_simp
            ring
          · have hpos : (b.natAbs : ℚ) = (b : ℚ) := by
              simpa only [Int.cast_natCast] using
                congrArg (fun z : ℤ => (z : ℚ)) (Int.natAbs_of_nonneg (le_of_not_gt hn))
            have hy : y = -(d : ℤ) := if_neg hn
            rw [hy]
            push_cast
            rw [hpos]
            field_simp
            ring
        have he := hW ((b : ℚ)/(4*d)) (div_ne_zero hB (by positivity))
        rw [← hrec, ih y (2*b.natAbs) (by omega) (by omega)] at he
        rw [if_neg btie, map_sub, map_one]
        change M ((b : ℚ) / (4*d)) = (1 - GaussianInt.toComplex (aux fuel y (2*b.natAbs))) * M 0
        linear_combination he
  have he := haux r.den (4*r.num) r.den r.den_pos le_rfl
  have hr : (((4*r.num : ℤ) : ℚ) / (4*r.den)) = r := by
    push_cast
    rw [mul_div_mul_left _ _ (by norm_num : (4 : ℚ) ≠ 0), Rat.num_div_den]
  rwa [hr] at he

/-- Finite twisting preserves the period scaling, commutes with limits
and series, and acts diagonally on additive exponentials. -/
theorem finite_twists (χ : (p : ℕ) → Fin p → ℤ) :
    let twist : {R : Type} → [Ring R] → ℕ → (ℚ → R) → ℚ → R :=
      fun {R} _ p f r => ∑ a : Fin p, (χ p a : R) * f (r + (a.val : ℚ)/p)
    let phase := fun (j : ℕ) (r : ℚ) => Complex.exp (2*Real.pi*Complex.I*(j+1)*(r : ℂ))
    (∀ (m : List ℕ) (M : ℚ → ℂ) (C : ℂ) (g : ℚ → GaussianInt),
      (∀ r, M r = GaussianInt.toComplex (g r) * C) → ∀ r,
        m.foldr twist M r = GaussianInt.toComplex (m.foldr twist g r) * C) ∧
    (∀ {l : Filter ℝ} {U : ℚ → ℝ → ℂ} {M : ℚ → ℂ},
      (∀ r, Tendsto (U r) l (𝓝 (M r))) → ∀ (m : List ℕ) (r : ℚ),
        Tendsto (fun y => m.foldr twist (fun q => U q y) r) l (𝓝 (m.foldr twist M r))) ∧
    (∀ {F : ℕ → ℚ → ℂ},
      (∀ r, Summable (fun j => F j r)) → ∀ (m : List ℕ) (r : ℚ),
        HasSum (fun j => m.foldr twist (F j) r) (m.foldr twist (fun q => ∑' j, F j q) r)) ∧
    (∀ (m : List ℕ) (j : ℕ) (c : ℂ) (r : ℚ),
      m.foldr twist (fun q => c * phase j q) r =
        c * phase j r * (m.map (fun p => twist p (phase j) 0)).prod) := by
  intro twist phase
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m M C g hc r
    induction m generalizing r with
    | nil => exact hc r
    | cons p l ih =>
      simp only [List.foldr_cons, twist, map_sum, map_mul, map_intCast, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun a _ => by rw [ih, mul_assoc])
  · intro l U M h m r
    induction m generalizing r with
    | nil => exact h r
    | cons p m ih =>
      simpa only [List.foldr_cons, twist] using tendsto_finsetSum (Finset.univ : Finset (Fin p))
        (fun a _ => tendsto_const_nhds.mul (ih (r + (a.val : ℚ)/p)))
  · intro F h m r
    induction m generalizing r with
    | nil => exact (h r).hasSum
    | cons p m ih =>
      simpa only [List.foldr_cons, twist] using hasSum_sum (s := (Finset.univ : Finset (Fin p)))
        (fun a _ => (ih (r + (a.val : ℚ)/p)).mul_left (χ p a : ℂ))
  · intro m j c r
    have phase_add (r s : ℚ) : phase j (r+s) = phase j r * phase j s := by
      simp only [phase, Rat.cast_add, mul_add, Complex.exp_add]
    induction m generalizing r with
    | nil => simp
    | cons p m ih =>
      simp only [List.foldr_cons, twist, ih, phase_add, List.map_cons, List.prod_cons, zero_add,
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun a _ => by ring)

/-- Abel periods for the base curve, with the two level-32 transformations. -/
def H1 : Prop :=
  let a := (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).LFunction
  let f := fun (r : ℚ) (y : ℝ) (j : ℕ) =>
    (a (j+1) : ℂ) / ((j+1 : ℕ) : ℂ) * Complex.exp (-((j+1 : ℕ) : ℂ) * (y : ℂ)) *
      Complex.exp (2*Real.pi*Complex.I*(j+1)*(r : ℂ))
  ∃ M : ℚ → ℂ, M 0 ≠ 0 ∧
    (∀ r : ℚ, ∀ k : ℤ, M (r + (k : ℚ) / 4) = Complex.I ^ (k % 4).toNat * M r) ∧
    (∀ r : ℚ, r ≠ 0 → M r + M (-1 / (32*r)) = M 0) ∧
    (∀ r : ℚ, ∀ y : ℝ, 0 < y → Summable (f r y)) ∧
    ∀ r : ℚ, Tendsto (fun y : ℝ => ∑' j, f r y j) (𝓝[>] (0 : ℝ)) (𝓝 (M r))

/-- Central Abel vanishing for the twist associated to a primitive triangle. -/
def H2 : Prop := ∀ n : ℕ, Squarefree n → (n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3) →
  let a := (⟨0, 0, 0, -((n : ℚ)^2), 0⟩ : WeierstrassCurve ℚ).LFunction
  ∀ r s w : ℤ, 0 < s → s < r → IsCoprime r s → Odd (r-s) →
    r*s*(r-s)*(r+s) = (n : ℤ)*w^2 →
    Tendsto (fun y : ℝ => ∑' j : ℕ,
      (a (j+1) : ℂ) / ((j+1 : ℕ) : ℂ) * Complex.exp (-((j+1 : ℕ) : ℂ) * (y : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ))

/-- The odd Gauss transforms, and the phase at 1/8 for an even twist,
recover its coefficients up to a common scalar. -/
def H3 : Prop := ∀ n : ℕ, Squarefree n → (n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3) →
  let a := (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).LFunction
  let b := (⟨0, 0, 0, -((n : ℚ)^2), 0⟩ : WeierstrassCurve ℚ).LFunction
  let q : ℚ := if n % 2 = 0 then 1/8 else 0
  let m := (if n % 2 = 0 then n/2 else n).primeFactorsList
  let phase := fun (j : ℕ) (r : ℚ) => Complex.exp (2*Real.pi*Complex.I*(j+1)*(r : ℂ))
  let χ := fun (p : ℕ) (x : Fin p) =>
    (if (x.val : ZMod p) = 0 then 0 else if (x.val : ZMod p) ^ (p/2) = 1 then 1 else -1 : ℤ)
  ∃ K : ℂ, ∀ j : ℕ, (a (j+1) : ℂ) * phase j q *
    (m.map (fun p => ∑ x : Fin p, (χ p x : ℂ) * phase j ((x.val : ℚ)/p))).prod = K * (b (j+1) : ℂ)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1.H2 := by
  intro dynamics vanishing arithmetic n hn _ r s w hs hsr hcp ho he
  let i : GaussianInt := ⟨0, 1⟩
  let step := fun (f : ℤ → ℕ → GaussianInt) (x : ℤ) (d : ℕ) ↦
    let k := (2*x + d) / (2*d)
    let b := x - k*d
    i ^ (k % 4).toNat * (if b = 0 then 1 else if 2*b = -(d : ℤ) then 1-i
      else 1 - f (if b < 0 then d else -(d : ℤ)) (2*b.natAbs))
  let cusp := fun (q : ℚ) => (Nat.rec (motive := fun _ ↦ ℤ → ℕ → GaussianInt)
    (fun _ _ ↦ 0) (fun _ prev ↦ step prev) q.den) (4*q.num) q.den
  let χ := fun (p : ℕ) (x : Fin p) =>
    (if (x.val : ZMod p) = 0 then 0 else if (x.val : ZMod p) ^ (p/2) = 1 then 1 else -1 : ℤ)
  let twist : {R : Type} → [Ring R] → ℕ → (ℚ → R) → ℚ → R :=
    fun {R} _ p f q => ∑ x : Fin p, (χ p x : R) * f (q + (x.val : ℚ)/p)
  change (if n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 then (0 : GaussianInt)
    else if n % 2 = 0 then (n/2).primeFactorsList.foldr twist cusp (1/8)
    else n.primeFactorsList.foldr twist cusp 0) = 0
  by_cases hmask : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7
  · simp [hmask]
  have hf : ¬4 ∣ n := Nat.squarefree_iff_prime_squarefree.mp hn 2 (by decide)
  have hc : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 := by omega
  obtain ⟨M, hM, hT, hW, hS, hL⟩ := dynamics
  obtain ⟨K, hK⟩ := arithmetic n hn hc
  obtain ⟨fg, ft, fs, fp⟩ := finite_twists χ
  let m := (if n % 2 = 0 then n/2 else n).primeFactorsList
  let q : ℚ := if n % 2 = 0 then 1/8 else 0
  let phase := fun (j : ℕ) (x : ℚ) => Complex.exp (2*Real.pi*Complex.I*(j+1)*(x : ℂ))
  let coeff := fun (v : ℕ) => (⟨0, 0, 0, -((v : ℚ)^2), 0⟩ : WeierstrassCurve ℚ).LFunction
  let damped := fun (v j : ℕ) (y : ℝ) =>
    (coeff v (j+1) : ℂ) / ((j+1 : ℕ) : ℂ) * Complex.exp (-((j+1 : ℕ) : ℂ) * (y : ℂ))
  have hbase (j : ℕ) : coeff 1 (j+1) = (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).LFunction (j+1) := by
    have e : ((1 : ℕ) : ℚ)^2 = 1 := by norm_num
    simp only [coeff, e]
  have hC : ∀ x, M x = GaussianInt.toComplex (cusp x) * M 0 := cusp_value M hT hW
  have hg : m.foldr twist M q = GaussianInt.toComplex (m.foldr twist cusp q) * M 0 :=
    fg m M (M 0) cusp hC q
  have hL' (x : ℚ) : Tendsto (fun y : ℝ => ∑' j, damped 1 j y * phase j x) (𝓝[>] (0 : ℝ)) (𝓝 (M x)) := by
    simpa only [damped, hbase] using hL x
  have ht := ft hL' m q
  have hpt (j : ℕ) (y : ℝ) :
      damped 1 j y * phase j q * (m.map (fun p => twist p (phase j) 0)).prod = K * damped n j y := by
    have h := hK j
    dsimp only [damped]
    simp only [hbase]
    change ((⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).LFunction (j+1) : ℂ) * phase j q *
      ((m.map fun p => ∑ x : Fin p, (χ p x : ℂ) * phase j ((x.val : ℚ)/p))).prod =
      K * (coeff n (j+1) : ℂ) at h
    simp only [twist, zero_add]
    linear_combination h * ((((j+1 : ℕ) : ℂ))⁻¹ * Complex.exp (-((j+1 : ℕ) : ℂ) * (y : ℂ)))
  have h0 : Tendsto (fun y : ℝ => K * ∑' j, damped n j y) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := K)).mul
      (vanishing n hn hc r s w hs hsr hcp ho he)
  have heq : (fun y : ℝ => K * ∑' j, damped n j y) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun y => m.foldr twist (fun x => ∑' j, damped 1 j y * phase j x) q) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hS' (x : ℚ) : Summable (fun j => damped 1 j y * phase j x) := by
      simpa only [damped, hbase] using hS x y hy
    have hsum : HasSum (fun j => m.foldr twist (fun x => damped 1 j y * phase j x) q)
        (m.foldr twist (fun x => ∑' j, damped 1 j y * phase j x) q) := fs hS' m q
    rw [← hsum.tsum_eq]
    have hp (j : ℕ) : m.foldr twist (fun x => damped 1 j y * phase j x) q =
        damped 1 j y * phase j q * (m.map (fun p => twist p (phase j) 0)).prod := fp m j (damped 1 j y) q
    simp_rw [hp, hpt, tsum_mul_left]
  have hzero := tendsto_nhds_unique ht (h0.congr' heq)
  rw [hzero] at hg
  have hsym : m.foldr twist cusp q = 0 :=
    GaussianInt.toComplex_eq_zero.mp ((mul_eq_zero.mp hg.symm).resolve_right hM)
  by_cases hpar : n % 2 = 0 <;>
    simpa only [m, q, if_neg hmask, hpar, if_true, if_false] using hsym

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R2
