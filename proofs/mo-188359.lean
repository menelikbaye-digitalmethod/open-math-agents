import OMAStatements.S_mo_188359

/-!
# Proof of MathOverflow 188359: Dense diagonals in `𝕋²` from the Prüfer `p`-group

We prove both parts of `OMA.S_mo_188359.main`:
1. Given a prime `p`, we recursively construct a coherent sequence `b : ℕ → ℕ` with
   `b (n + 1) ≡ b n [MOD p ^ n]` that simultaneously hits every `p`-adic rational grid
   box `(u / p ^ d, v / p ^ d)` in `[0, 1)²` via `(k / p ^ n, k * b n / p ^ n)`.
   Taking `f = id` and `g = homOfSeq b` yields `Dense (imagePair f g)`.
2. For any `f, g : pruferSubgroup p →* pruferSubgroup p`, `Dense (imagePair f g)` holds iff
   there is no `(a, b) ∈ ℤ² \ {(0, 0)}` with `(f x : Circle) ^ a * (g x : Circle) ^ b = 1`
   for all `x`. Forward direction uses continuity and `irrational_pi`. Reverse direction
   transfers to `UnitAddTorus (Fin 2)` via `AddCircle.toCircle` and applies Parseval
   (`UnitAddTorus.hasSum_sq_mFourierCoeff`) to `x ↦ Metric.infDist x (closure H')`.
-/

noncomputable section

namespace MO188359

open OMA.S_mo_188359
open Complex Real MeasureTheory Filter Set

private lemma modEq_of_le {p : ℕ} (b : ℕ → ℕ)
    (hb : ∀ n : ℕ, b (n + 1) ≡ b n [MOD p ^ n]) :
    ∀ m n : ℕ, m ≤ n → b n ≡ b m [MOD p ^ m] := by
  intro m n hmn
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · have hmle : m ≤ n := Nat.lt_succ_iff.mp hlt
      have hstep : b (n + 1) ≡ b n [MOD p ^ m] :=
        (hb n).of_dvd (Nat.pow_dvd_pow p hmle)
      exact hstep.trans (ih hmle)

private lemma prufer_angle_eq_iff {p : ℕ} (hp : p ≠ 0) {n₁ n₂ : ℕ} {k₁ k₂ : ℤ} :
    Complex.exp (↑k₁ * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ n₁)) =
      Complex.exp (↑k₂ * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ n₂)) ↔
    ∃ m : ℤ, k₁ * (p : ℤ) ^ (max n₁ n₂ - n₁) - k₂ * (p : ℤ) ^ (max n₁ n₂ - n₂) =
      m * (p : ℤ) ^ (max n₁ n₂) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  set N := max n₁ n₂
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hpN : (p : ℂ) ^ N ≠ 0 := pow_ne_zero N hpC
  have hpiI : 2 * ↑Real.pi * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hpow1 : (p : ℂ) ^ N = (p : ℂ) ^ n₁ * (p : ℂ) ^ (N - n₁) := by
    rw [← pow_add, Nat.add_sub_of_le (le_max_left n₁ n₂)]
  have hpow2 : (p : ℂ) ^ N = (p : ℂ) ^ n₂ * (p : ℂ) ^ (N - n₂) := by
    rw [← pow_add, Nat.add_sub_of_le (le_max_right n₁ n₂)]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hmul :
        (↑k₁ * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ n₁) -
          ↑k₂ * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ n₂)) * (p : ℂ) ^ N =
        ↑m * (2 * ↑Real.pi * Complex.I) * (p : ℂ) ^ N := by
      linear_combination (p : ℂ) ^ N * hm
    have h1 : ↑k₁ * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ n₁) * (p : ℂ) ^ N =
        ↑k₁ * (p : ℂ) ^ (N - n₁) * (2 * ↑Real.pi * Complex.I) := by
      have : (p : ℂ) ^ n₁ ≠ 0 := pow_ne_zero _ hpC
      rw [hpow1]; field_simp
    have h2 : ↑k₂ * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ n₂) * (p : ℂ) ^ N =
        ↑k₂ * (p : ℂ) ^ (N - n₂) * (2 * ↑Real.pi * Complex.I) := by
      have : (p : ℂ) ^ n₂ ≠ 0 := pow_ne_zero _ hpC
      rw [hpow2]; field_simp
    rw [sub_mul, h1, h2] at hmul
    have hfact : ((↑k₁ * (p : ℂ) ^ (N - n₁) - ↑k₂ * (p : ℂ) ^ (N - n₂)) -
        ↑m * (p : ℂ) ^ N) * (2 * ↑Real.pi * Complex.I) = 0 := by
      linear_combination hmul
    have hc : (↑(k₁ * (p : ℤ) ^ (N - n₁) - k₂ * (p : ℤ) ^ (N - n₂)) : ℂ) =
        (↑(m * (p : ℤ) ^ N) : ℂ) := by
      push_cast
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_right hpiI)
    exact Int.cast_injective hc
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hc : (↑(k₁ * (p : ℤ) ^ (N - n₁) - k₂ * (p : ℤ) ^ (N - n₂)) : ℂ) =
        (↑(m * (p : ℤ) ^ N) : ℂ) := congrArg Int.cast hm
    push_cast at hc
    have h1 : (p : ℂ) ^ n₁ ≠ 0 := pow_ne_zero _ hpC
    have h2 : (p : ℂ) ^ n₂ ≠ 0 := pow_ne_zero _ hpC
    apply mul_right_cancel₀ hpN
    rw [add_mul]
    have h1' : ↑k₁ * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ n₁) * (p : ℂ) ^ N =
        ↑k₁ * (p : ℂ) ^ (N - n₁) * (2 * ↑Real.pi * Complex.I) := by
      rw [hpow1]; field_simp
    have h2' : ↑k₂ * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ n₂) * (p : ℂ) ^ N =
        ↑k₂ * (p : ℂ) ^ (N - n₂) * (2 * ↑Real.pi * Complex.I) := by
      rw [hpow2]; field_simp
    rw [h1', h2']
    linear_combination (2 * ↑Real.pi * Complex.I) * hc

private lemma prufer_seq_welldef {p : ℕ} (hp : p ≠ 0) (b : ℕ → ℕ)
    (hb : ∀ n : ℕ, b (n + 1) ≡ b n [MOD p ^ n])
    {n₁ n₂ : ℕ} {k₁ k₂ : ℤ}
    (heq : Complex.exp (↑k₁ * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ n₁)) =
      Complex.exp (↑k₂ * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ n₂))) :
    Complex.exp (↑(k₁ * (b n₁ : ℤ)) * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ n₁)) =
      Complex.exp (↑(k₂ * (b n₂ : ℤ)) * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ n₂)) := by
  set N := max n₁ n₂
  obtain ⟨m, hm⟩ := (prufer_angle_eq_iff hp).mp heq
  rw [prufer_angle_eq_iff hp]
  have hbm1 : (b N : ℤ) ≡ (b n₁ : ℤ) [ZMOD (p : ℤ) ^ n₁] := by
    exact_mod_cast modEq_of_le b hb n₁ N (le_max_left n₁ n₂)
  have hbm2 : (b N : ℤ) ≡ (b n₂ : ℤ) [ZMOD (p : ℤ) ^ n₂] := by
    exact_mod_cast modEq_of_le b hb n₂ N (le_max_right n₁ n₂)
  obtain ⟨t₁, ht₁⟩ := Int.modEq_iff_dvd.mp hbm1.symm
  obtain ⟨t₂, ht₂⟩ := Int.modEq_iff_dvd.mp hbm2.symm
  have hpN1 : (p : ℤ) ^ N = (p : ℤ) ^ n₁ * (p : ℤ) ^ (N - n₁) := by
    rw [← pow_add, Nat.add_sub_of_le (le_max_left n₁ n₂)]
  have hpN2 : (p : ℤ) ^ N = (p : ℤ) ^ n₂ * (p : ℤ) ^ (N - n₂) := by
    rw [← pow_add, Nat.add_sub_of_le (le_max_right n₁ n₂)]
  refine ⟨m * (b N : ℤ) - k₁ * t₁ + k₂ * t₂, ?_⟩
  have h1 : (b n₁ : ℤ) = (b N : ℤ) - (p : ℤ) ^ n₁ * t₁ := by linarith [ht₁]
  have h2 : (b n₂ : ℤ) = (b N : ℤ) - (p : ℤ) ^ n₂ * t₂ := by linarith [ht₂]
  rw [h1, h2]
  calc
    k₁ * ((b N : ℤ) - (p : ℤ) ^ n₁ * t₁) * (p : ℤ) ^ (N - n₁) -
        k₂ * ((b N : ℤ) - (p : ℤ) ^ n₂ * t₂) * (p : ℤ) ^ (N - n₂)
      = (k₁ * (p : ℤ) ^ (N - n₁) - k₂ * (p : ℤ) ^ (N - n₂)) * (b N : ℤ) -
          k₁ * t₁ * ((p : ℤ) ^ n₁ * (p : ℤ) ^ (N - n₁)) +
          k₂ * t₂ * ((p : ℤ) ^ n₂ * (p : ℤ) ^ (N - n₂)) := by ring
    _ = (m * (p : ℤ) ^ N) * (b N : ℤ) - k₁ * t₁ * (p : ℤ) ^ N + k₂ * t₂ * (p : ℤ) ^ N := by
      rw [hm, ← hpN1, ← hpN2]
    _ = (m * (b N : ℤ) - k₁ * t₁ + k₂ * t₂) * (p : ℤ) ^ N := by ring

private noncomputable def pruferPt (p n : ℕ) (k : ℤ) : pruferSubgroup p :=
  ⟨Circle.exp (↑k * (2 * Real.pi / (p : ℝ) ^ n)), by
    refine ⟨n, k, ?_⟩
    rw [Circle.coe_exp]
    congr 1
    push_cast
    ring⟩

private lemma pruferPt_coe {p n : ℕ} {k : ℤ} :
    ((pruferPt p n k : pruferSubgroup p) : Circle) =
      Circle.exp (↑k * (2 * Real.pi / (p : ℝ) ^ n)) := rfl

private noncomputable def homOfSeq {p : ℕ} (hp : p ≠ 0) (b : ℕ → ℕ)
    (hb : ∀ n : ℕ, b (n + 1) ≡ b n [MOD p ^ n]) :
    pruferSubgroup p →* pruferSubgroup p where
  toFun x :=
    let n := x.2.choose
    let k := x.2.choose_spec.choose
    pruferPt p n (k * (b n : ℤ))
  map_one' := by
    apply Subtype.ext
    apply Circle.ext
    dsimp only
    change ((pruferPt p ((1 : pruferSubgroup p).2.choose)
      ((1 : pruferSubgroup p).2.choose_spec.choose * (b _ : ℤ)) : pruferSubgroup p) : ℂ) = 1
    have hspec := (1 : pruferSubgroup p).2.choose_spec.choose_spec
    have hexp := prufer_seq_welldef hp b hb
      (n₁ := (1 : pruferSubgroup p).2.choose)
      (k₁ := (1 : pruferSubgroup p).2.choose_spec.choose)
      (n₂ := 0) (k₂ := 0) (by simpa using hspec.symm)
    rw [pruferPt_coe, Circle.coe_exp]
    convert hexp using 2
    · push_cast; ring
    · simp
  map_mul' x y := by
    apply Subtype.ext
    apply Circle.ext
    dsimp only
    set nx := x.2.choose
    set kx := x.2.choose_spec.choose
    have hx : (x : ℂ) = Complex.exp (↑kx * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ nx)) :=
      x.2.choose_spec.choose_spec
    set ny := y.2.choose
    set ky := y.2.choose_spec.choose
    have hy : (y : ℂ) = Complex.exp (↑ky * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ ny)) :=
      y.2.choose_spec.choose_spec
    set nxy := (x * y).2.choose
    set kxy := (x * y).2.choose_spec.choose
    have hxy : ((x * y : pruferSubgroup p) : ℂ) =
        Complex.exp (↑kxy * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ nxy)) :=
      (x * y).2.choose_spec.choose_spec
    set N := max nx ny
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
    have hpow1 : (p : ℂ) ^ N = (p : ℂ) ^ nx * (p : ℂ) ^ (N - nx) := by
      rw [← pow_add, Nat.add_sub_of_le (le_max_left nx ny)]
    have hpow2 : (p : ℂ) ^ N = (p : ℂ) ^ ny * (p : ℂ) ^ (N - ny) := by
      rw [← pow_add, Nat.add_sub_of_le (le_max_right nx ny)]
    set K : ℤ := kx * (p : ℤ) ^ (N - nx) + ky * (p : ℤ) ^ (N - ny)
    have hmul_eq :
        ((x * y : pruferSubgroup p) : ℂ) =
          Complex.exp (↑K * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ N)) := by
      change (x : ℂ) * (y : ℂ) = _
      rw [hx, hy, ← Complex.exp_add]
      congr 1
      push_cast [K]
      have h1 : (p : ℂ) ^ nx ≠ 0 := pow_ne_zero _ hpC
      have h2 : (p : ℂ) ^ ny ≠ 0 := pow_ne_zero _ hpC
      have hd1 : (p : ℂ) ^ (N - nx) ≠ 0 := pow_ne_zero _ hpC
      have hd2 : (p : ℂ) ^ (N - ny) ≠ 0 := pow_ne_zero _ hpC
      rw [add_mul]
      congr 1
      · rw [hpow1]; field_simp
      · rw [hpow2]; field_simp
    have hwxy := prufer_seq_welldef hp b hb (hxy.symm.trans hmul_eq)
    have hbx : (b N : ℤ) ≡ (b nx : ℤ) [ZMOD (p : ℤ) ^ nx] := by
      exact_mod_cast modEq_of_le b hb nx N (le_max_left nx ny)
    have hby : (b N : ℤ) ≡ (b ny : ℤ) [ZMOD (p : ℤ) ^ ny] := by
      exact_mod_cast modEq_of_le b hb ny N (le_max_right nx ny)
    obtain ⟨tx, htx⟩ := Int.modEq_iff_dvd.mp hbx.symm
    obtain ⟨ty, hty⟩ := Int.modEq_iff_dvd.mp hby.symm
    have hbx' : (b nx : ℤ) = (b N : ℤ) - (p : ℤ) ^ nx * tx := by linarith [htx]
    have hby' : (b ny : ℤ) = (b N : ℤ) - (p : ℤ) ^ ny * ty := by linarith [hty]
    have hexp_split :
        Complex.exp (↑(K * (b N : ℤ)) * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ N)) =
          Complex.exp (↑(kx * (b nx : ℤ)) * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ nx)) *
            Complex.exp (↑(ky * (b ny : ℤ)) * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ ny)) := by
      rw [← Complex.exp_add]
      apply Complex.exp_eq_exp_iff_exists_int.mpr
      refine ⟨kx * tx + ky * ty, ?_⟩
      have h1 : (p : ℂ) ^ nx ≠ 0 := pow_ne_zero _ hpC
      have h2 : (p : ℂ) ^ ny ≠ 0 := pow_ne_zero _ hpC
      have hd1 : (p : ℂ) ^ (N - nx) ≠ 0 := pow_ne_zero _ hpC
      have hd2 : (p : ℂ) ^ (N - ny) ≠ 0 := pow_ne_zero _ hpC
      have hNne : (p : ℂ) ^ N ≠ 0 := pow_ne_zero _ hpC
      apply mul_right_cancel₀ hNne
      have hRHS :
          (↑(kx * (b nx : ℤ)) * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ nx) +
              ↑(ky * (b ny : ℤ)) * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ ny) +
              ↑(kx * tx + ky * ty) * (2 * ↑Real.pi * Complex.I)) * (p : ℂ) ^ N =
            ↑(kx * (b nx : ℤ)) * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ nx) * (p : ℂ) ^ N +
              ↑(ky * (b ny : ℤ)) * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ ny) * (p : ℂ) ^ N +
              ↑(kx * tx + ky * ty) * (2 * ↑Real.pi * Complex.I) * (p : ℂ) ^ N := by
        ring
      have hL : ↑(K * (b N : ℤ)) * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ N) * (p : ℂ) ^ N =
          (↑kx * (p : ℂ) ^ (N - nx) + ↑ky * (p : ℂ) ^ (N - ny)) * (b N : ℂ) *
            (2 * ↑Real.pi * Complex.I) := by
        push_cast [K]; field_simp
      have hR1 : ↑(kx * (b nx : ℤ)) * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ nx) * (p : ℂ) ^ N =
          ↑kx * ((b N : ℂ) - (p : ℂ) ^ nx * ↑tx) * (p : ℂ) ^ (N - nx) *
            (2 * ↑Real.pi * Complex.I) := by
        rw [hbx']; push_cast; rw [hpow1]; field_simp
      have hR2 : ↑(ky * (b ny : ℤ)) * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ ny) * (p : ℂ) ^ N =
          ↑ky * ((b N : ℂ) - (p : ℂ) ^ ny * ↑ty) * (p : ℂ) ^ (N - ny) *
            (2 * ↑Real.pi * Complex.I) := by
        rw [hby']; push_cast; rw [hpow2]; field_simp
      rw [hRHS, hL, hR1, hR2]
      have hx_term : ↑kx * ((b N : ℂ) - (p : ℂ) ^ nx * ↑tx) * (p : ℂ) ^ (N - nx) =
          ↑kx * (p : ℂ) ^ (N - nx) * (b N : ℂ) - ↑kx * ↑tx * (p : ℂ) ^ N := by
        rw [hpow1]; ring
      have hy_term : ↑ky * ((b N : ℂ) - (p : ℂ) ^ ny * ↑ty) * (p : ℂ) ^ (N - ny) =
          ↑ky * (p : ℂ) ^ (N - ny) * (b N : ℂ) - ↑ky * ↑ty * (p : ℂ) ^ N := by
        rw [hpow2]; ring
      rw [hx_term, hy_term]
      push_cast
      ring
    have hmul_c : ((pruferPt p nxy (kxy * (b nxy : ℤ)) : pruferSubgroup p) : ℂ) =
        ((pruferPt p nx (kx * (b nx : ℤ)) : pruferSubgroup p) : ℂ) *
          ((pruferPt p ny (ky * (b ny : ℤ)) : pruferSubgroup p) : ℂ) := by
      simp only [pruferPt_coe, Circle.coe_exp]
      have hlhs : Complex.exp (↑(↑(kxy * (b nxy : ℤ)) * (2 * Real.pi / (p : ℝ) ^ nxy)) * Complex.I) =
          Complex.exp (↑(kxy * (b nxy : ℤ)) * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ nxy)) := by
        congr 1; push_cast; ring
      have hrhs1 : Complex.exp (↑(↑(kx * (b nx : ℤ)) * (2 * Real.pi / (p : ℝ) ^ nx)) * Complex.I) =
          Complex.exp (↑(kx * (b nx : ℤ)) * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ nx)) := by
        congr 1; push_cast; ring
      have hrhs2 : Complex.exp (↑(↑(ky * (b ny : ℤ)) * (2 * Real.pi / (p : ℝ) ^ ny)) * Complex.I) =
          Complex.exp (↑(ky * (b ny : ℤ)) * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ ny)) := by
        congr 1; push_cast; ring
      rw [hlhs, hrhs1, hrhs2]
      exact hwxy.trans hexp_split
    change ((pruferPt p nxy (kxy * (b nxy : ℤ)) : pruferSubgroup p) : ℂ) =
        (((pruferPt p nx (kx * (b nx : ℤ)) * pruferPt p ny (ky * (b ny : ℤ)) :
          pruferSubgroup p) : Circle) : ℂ)
    rw [Subgroup.coe_mul, Circle.coe_mul]
    exact hmul_c

private lemma homOfSeq_pruferPt {p : ℕ} (hp : p ≠ 0) (b : ℕ → ℕ)
    (hb : ∀ n : ℕ, b (n + 1) ≡ b n [MOD p ^ n]) (n : ℕ) (k : ℤ) :
    (homOfSeq hp b hb (pruferPt p n k) : Circle) =
      Circle.exp (↑(k * (b n : ℤ)) * (2 * Real.pi / (p : ℝ) ^ n)) := by
  ext1
  set x := pruferPt p n k
  set nx := x.2.choose
  set kx := x.2.choose_spec.choose
  have hx : (x : ℂ) = Complex.exp (↑kx * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ nx)) :=
    x.2.choose_spec.choose_spec
  have hx' : (x : ℂ) = Complex.exp (↑k * (2 * ↑Real.pi * Complex.I / (p : ℂ) ^ n)) := by
    simp only [x, pruferPt_coe, Circle.coe_exp]
    congr 1; push_cast; ring
  have hw := prufer_seq_welldef hp b hb (hx.symm.trans hx')
  change ((pruferPt p nx (kx * (b nx : ℤ)) : pruferSubgroup p) : ℂ) = _
  simp only [pruferPt_coe, Circle.coe_exp]
  convert hw using 2 <;> (push_cast; ring)

private def denseStep (p : ℕ) (hp : Nat.Prime p) (m : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  let N := st.1
  let b := st.2
  let d := (Nat.unpair m).1 + 1
  let uv := Nat.unpair (Nat.unpair m).2
  let u := uv.1 % p ^ d
  let v := uv.2 % p ^ d
  let k := u * p ^ (N + 1) + 1
  let q := (k * b) / p ^ N
  let M := p ^ (d + 1)
  have hM : M ≠ 0 := pow_ne_zero _ hp.ne_zero
  haveI : NeZero M := ⟨hM⟩
  have hcop : Nat.Coprime k M := by
    refine Nat.Coprime.pow_right (d + 1) ?_
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hdiv
    have hdiv1 : p ∣ u * p ^ (N + 1) := dvd_mul_of_dvd_right (dvd_pow_self p (Nat.succ_ne_zero N)) u
    have : p ∣ 1 := (Nat.dvd_add_right hdiv1).mp hdiv
    exact hp.not_dvd_one this
  let c := ((ZMod.unitOfCoprime k hcop)⁻¹ * (((v * p : ℕ) : ZMod M) - (q : ZMod M))).val
  (N + d + 1, b + c * p ^ N)

private def denseState (p : ℕ) (hp : Nat.Prime p) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | m + 1 => denseStep p hp m (denseState p hp m)

private lemma denseState_fst_ge (p : ℕ) (hp : Nat.Prime p) :
    ∀ m : ℕ, m ≤ (denseState p hp m).1
  | 0 => le_rfl
  | m + 1 => by
    have ih := denseState_fst_ge p hp m
    simp only [denseState, denseStep]
    omega

private lemma denseState_mod (p : ℕ) (hp : Nat.Prime p) (m : ℕ) :
    (denseState p hp (m + 1)).2 ≡ (denseState p hp m).2 [MOD p ^ (denseState p hp m).1] := by
  simp only [denseState, denseStep, Nat.ModEq]
  simp [Nat.add_mod]

private lemma denseSeq_mod (p : ℕ) (hp : Nat.Prime p) (n : ℕ) :
    (denseState p hp (n + 1)).2 ≡ (denseState p hp n).2 [MOD p ^ n] :=
  (denseState_mod p hp n).of_dvd (Nat.pow_dvd_pow p (denseState_fst_ge p hp n))

private lemma denseState_fst_succ_eq (p : ℕ) (hp : Nat.Prime p) (m : ℕ) :
    (denseState p hp (m + 1)).1 = (denseState p hp m).1 + (Nat.unpair m).1 + 2 := by
  simp only [denseState, denseStep]
  omega

private lemma denseState_snd_succ_eq (p : ℕ) (hp : Nat.Prime p) (m d u v : ℕ)
    (hm_d : (Nat.unpair m).1 + 1 = d)
    (hm_u : (Nat.unpair (Nat.unpair m).2).1 % p ^ d = u)
    (hm_v : (Nat.unpair (Nat.unpair m).2).2 % p ^ d = v) :
    let N := (denseState p hp m).1
    let b := (denseState p hp m).2
    let k := u * p ^ (N + 1) + 1
    let q := (k * b) / p ^ N
    let M := p ^ (d + 1)
    ∀ (hcop : Nat.Coprime k M),
      letI : NeZero M := ⟨pow_ne_zero _ hp.ne_zero⟩
      let c := ((ZMod.unitOfCoprime k hcop)⁻¹ * (((v * p : ℕ) : ZMod M) - (q : ZMod M))).val
      (denseState p hp (m + 1)).2 = b + c * p ^ N := by
  intro N b k q M hcop
  subst d; subst u; subst v
  rfl

private lemma denseState_fst_succ (p : ℕ) (hp : Nat.Prime p) (m : ℕ) :
    (denseState p hp m).1 ≤ (denseState p hp (m + 1)).1 := by
  simp only [denseState, denseStep]
  omega

private lemma denseState_fst_mono (p : ℕ) (hp : Nat.Prime p) :
    ∀ {m j : ℕ}, m ≤ j → (denseState p hp m).1 ≤ (denseState p hp j).1
  | m, 0, h => by
    obtain rfl : m = 0 := Nat.le_zero.mp h
    exact le_rfl
  | m, j + 1, h => by
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · exact (denseState_fst_mono p hp (Nat.lt_succ_iff.mp hlt)).trans (denseState_fst_succ p hp j)

private lemma denseState_snd_modEq (p : ℕ) (hp : Nat.Prime p) (m : ℕ) :
    ∀ j : ℕ, m ≤ j → (denseState p hp j).2 ≡ (denseState p hp m).2 [MOD p ^ (denseState p hp m).1]
  | 0, h => by
    obtain rfl : m = 0 := Nat.le_zero.mp h
    rfl
  | j + 1, h => by
    rcases eq_or_lt_of_le h with rfl | hlt
    · rfl
    · have hmj : m ≤ j := Nat.lt_succ_iff.mp hlt
      have hstep : (denseState p hp (j + 1)).2 ≡ (denseState p hp j).2
          [MOD p ^ (denseState p hp m).1] :=
        (denseState_mod p hp j).of_dvd (Nat.pow_dvd_pow p (denseState_fst_mono p hp hmj))
      exact hstep.trans (denseState_snd_modEq p hp m j hmj)

private lemma norm_exp_mul_I_sub_exp_mul_I_le (a b : ℝ) :
    ‖Complex.exp (↑a * Complex.I) - Complex.exp (↑b * Complex.I)‖ ≤ |a - b| := by
  have hdiff : Complex.exp (↑a * Complex.I) - Complex.exp (↑b * Complex.I) =
      Complex.exp (↑b * Complex.I) * (Complex.exp (↑(a - b) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hdiff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hf : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ Complex.exp (↑x * Complex.I))
      (Complex.I * Complex.exp (↑t * Complex.I)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    simpa [mul_comm] using h1.cexp
  have hlip : LipschitzWith 1 (fun x : ℝ ↦ Complex.exp (↑x * Complex.I)) :=
    lipschitzWith_of_nnnorm_deriv_le (fun t ↦ (hf t).differentiableAt) (fun t ↦ by
      rw [(hf t).deriv, nnnorm_mul, nnnorm_I, one_mul, ← NNReal.coe_le_coe, coe_nnnorm,
        NNReal.coe_one, Complex.norm_exp_ofReal_mul_I])
  simpa [dist_eq_norm, Real.dist_eq, sub_zero] using hlip.dist_le_mul (a - b) 0

private lemma dist_circleExp_le (a b : ℝ) :
    dist (Circle.exp a) (Circle.exp b) ≤ |a - b| := by
  have hd : dist (Circle.exp a) (Circle.exp b) = ‖(Circle.exp a : ℂ) - (Circle.exp b : ℂ)‖ := by
    change dist (Circle.exp a : ℂ) (Circle.exp b : ℂ) = _
    exact dist_eq_norm _ _
  rw [hd, Circle.coe_exp, Circle.coe_exp]
  exact norm_exp_mul_I_sub_exp_mul_I_le a b

private lemma dense_exists_of_prime (p : ℕ) (hp : Nat.Prime p) :
    ∃ f g : pruferSubgroup p →* pruferSubgroup p, Dense (imagePair f g) := by
  let b : ℕ → ℕ := fun n ↦ (denseState p hp n).2
  have hb : ∀ n, b (n + 1) ≡ b n [MOD p ^ n] := denseSeq_mod p hp
  refine ⟨MonoidHom.id (pruferSubgroup p), homOfSeq hp.ne_zero b hb, ?_⟩
  rw [Metric.dense_iff]
  rintro ⟨z₁, z₂⟩ ε hε
  obtain ⟨θ₁, rfl⟩ := Circle.exp_surjective z₁
  obtain ⟨θ₂, rfl⟩ := Circle.exp_surjective z₂
  -- Shift angles into `[0, 2π)`
  set t₁ : ℝ := θ₁ - 2 * Real.pi * ↑(Int.floor (θ₁ / (2 * Real.pi)))
  set t₂ : ℝ := θ₂ - 2 * Real.pi * ↑(Int.floor (θ₂ / (2 * Real.pi)))
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have ht₁_mem : t₁ ∈ Set.Ico 0 (2 * Real.pi) := by
    have hfl := Int.floor_le (θ₁ / (2 * Real.pi))
    have hlt := Int.lt_floor_add_one (θ₁ / (2 * Real.pi))
    constructor
    · have : ↑⌊θ₁ / (2 * Real.pi)⌋ * (2 * Real.pi) ≤ θ₁ := (le_div_iff₀ h2pi).mp hfl
      linarith
    · have : θ₁ < (↑⌊θ₁ / (2 * Real.pi)⌋ + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hlt
      linarith
  have ht₂_mem : t₂ ∈ Set.Ico 0 (2 * Real.pi) := by
    have hfl := Int.floor_le (θ₂ / (2 * Real.pi))
    have hlt := Int.lt_floor_add_one (θ₂ / (2 * Real.pi))
    constructor
    · have : ↑⌊θ₂ / (2 * Real.pi)⌋ * (2 * Real.pi) ≤ θ₂ := (le_div_iff₀ h2pi).mp hfl
      linarith
    · have : θ₂ < (↑⌊θ₂ / (2 * Real.pi)⌋ + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hlt
      linarith
  have ht₁_nonneg : 0 ≤ t₁ := ht₁_mem.1
  have ht₂_nonneg : 0 ≤ t₂ := ht₂_mem.1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hexp₁ : Circle.exp θ₁ = Circle.exp t₁ := by
    symm
    apply Circle.exp_eq_exp.mpr
    refine ⟨-⌊θ₁ / (2 * Real.pi)⌋, ?_⟩
    simp only [t₁, Int.cast_neg]
    ring
  have hexp₂ : Circle.exp θ₂ = Circle.exp t₂ := by
    symm
    apply Circle.exp_eq_exp.mpr
    refine ⟨-⌊θ₂ / (2 * Real.pi)⌋, ?_⟩
    simp only [t₂, Int.cast_neg]
    ring
  -- Choose `d ≥ 1` with `4 * π / p ^ d < ε`
  obtain ⟨d₀, hd₀⟩ := pow_unbounded_of_one_lt (4 * Real.pi / ε) (Nat.one_lt_cast.mpr hp.one_lt)
  set d := d₀ + 1
  have hpd_pos : (0 : ℝ) < (p : ℝ) ^ d := by positivity
  have hpd_lt : 4 * Real.pi / (p : ℝ) ^ d < ε := by
    have h1 : (4 * Real.pi / ε) < (p : ℝ) ^ d :=
      lt_of_lt_of_le hd₀ (pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) (Nat.le_succ d₀))
    exact (div_lt_iff₀ hpd_pos).mpr <| by
      calc 4 * Real.pi = (4 * Real.pi / ε) * ε := by field_simp
        _ < (p : ℝ) ^ d * ε := mul_lt_mul_of_pos_right h1 hε
        _ = ε * (p : ℝ) ^ d := mul_comm _ _
  set u : ℕ := Nat.floor (t₁ / (2 * Real.pi) * (p : ℝ) ^ d)
  set v : ℕ := Nat.floor (t₂ / (2 * Real.pi) * (p : ℝ) ^ d)
  have hu_lt : u < p ^ d := by
    rw [← @Nat.cast_lt ℝ]
    refine (Nat.floor_le (by positivity)).trans_lt ?_
    have : t₁ / (2 * Real.pi) < 1 := (div_lt_one h2pi).mpr ht₁_mem.2
    push_cast
    nlinarith
  have hv_lt : v < p ^ d := by
    rw [← @Nat.cast_lt ℝ]
    refine (Nat.floor_le (by positivity)).trans_lt ?_
    have : t₂ / (2 * Real.pi) < 1 := (div_lt_one h2pi).mpr ht₂_mem.2
    push_cast
    nlinarith
  obtain ⟨m, hm_d, hm_u, hm_v⟩ : ∃ m : ℕ,
      (Nat.unpair m).1 + 1 = d ∧
      (Nat.unpair (Nat.unpair m).2).1 % p ^ d = u ∧
      (Nat.unpair (Nat.unpair m).2).2 % p ^ d = v :=
    ⟨Nat.pair (d - 1) (Nat.pair u v), by simp [Nat.unpair_pair, d],
      by simp [Nat.unpair_pair, Nat.mod_eq_of_lt hu_lt],
      by simp [Nat.unpair_pair, Nat.mod_eq_of_lt hv_lt]⟩
  let N := (denseState p hp m).1
  let bN := (denseState p hp m).2
  let n := N + d + 1
  have hn_eq : n = (denseState p hp (m + 1)).1 := by
    rw [denseState_fst_succ_eq]
    have : (Nat.unpair m).1 + 2 = d + 1 := by omega
    change N + d + 1 = N + (Nat.unpair m).1 + 2
    omega
  let k : ℕ := u * p ^ (N + 1) + 1
  let x : pruferSubgroup p := pruferPt p n k
  refine ⟨⟨(x : Circle), (homOfSeq hp.ne_zero b hb x : Circle)⟩, ?_, ?_⟩
  · refine Metric.mem_ball.mpr ?_
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · -- First coordinate: `f x = x`
      change dist ((x : Circle)) (Circle.exp θ₁) < ε
      rw [hexp₁, pruferPt_coe]
      have hang : dist (Circle.exp (↑(k : ℤ) * (2 * Real.pi / (p : ℝ) ^ n))) (Circle.exp t₁) ≤
          |(k : ℝ) * (2 * Real.pi / (p : ℝ) ^ n) - t₁| :=
        dist_circleExp_le _ _
      refine hang.trans_lt ?_
      have hkp : (k : ℝ) * (2 * Real.pi / (p : ℝ) ^ n) =
          (u : ℝ) * (2 * Real.pi / (p : ℝ) ^ d) + 2 * Real.pi / (p : ℝ) ^ n := by
        have hpn : (p : ℝ) ^ n = (p : ℝ) ^ d * (p : ℝ) ^ (N + 1) := by
          rw [← pow_add]; congr 1; omega
        have hpN1 : (p : ℝ) ^ (N + 1) ≠ 0 := by positivity
        simp only [k]
        push_cast
        rw [hpn]
        field_simp
      have hu_bound : |t₁ - (u : ℝ) * (2 * Real.pi / (p : ℝ) ^ d)| ≤ 2 * Real.pi / (p : ℝ) ^ d := by
        have h1 : (u : ℝ) ≤ t₁ / (2 * Real.pi) * (p : ℝ) ^ d := Nat.floor_le (by positivity)
        have h2 : t₁ / (2 * Real.pi) * (p : ℝ) ^ d < (u : ℝ) + 1 := by
          simpa [Nat.succ_eq_add_one] using Nat.lt_succ_floor (t₁ / (2 * Real.pi) * (p : ℝ) ^ d)
        have hcancel : (t₁ / (2 * Real.pi) * (p : ℝ) ^ d) * (2 * Real.pi / (p : ℝ) ^ d) = t₁ := by
          field_simp
        have h1' : (u : ℝ) * (2 * Real.pi / (p : ℝ) ^ d) ≤ t₁ := by
          calc (u : ℝ) * (2 * Real.pi / (p : ℝ) ^ d)
              ≤ (t₁ / (2 * Real.pi) * (p : ℝ) ^ d) * (2 * Real.pi / (p : ℝ) ^ d) :=
                mul_le_mul_of_nonneg_right h1 (div_nonneg h2pi.le hpd_pos.le)
            _ = t₁ := hcancel
        have h2' : t₁ < ((u : ℝ) + 1) * (2 * Real.pi / (p : ℝ) ^ d) := by
          calc t₁ = (t₁ / (2 * Real.pi) * (p : ℝ) ^ d) * (2 * Real.pi / (p : ℝ) ^ d) := hcancel.symm
            _ < ((u : ℝ) + 1) * (2 * Real.pi / (p : ℝ) ^ d) :=
                mul_lt_mul_of_pos_right h2 (div_pos h2pi hpd_pos)
        rw [abs_of_nonneg (sub_nonneg.mpr h1')]
        linarith
      have hpn_lt : 2 * Real.pi / (p : ℝ) ^ n < 2 * Real.pi / (p : ℝ) ^ d := by
        refine div_lt_div_of_pos_left h2pi hpd_pos ?_
        exact pow_lt_pow_right₀ (by exact_mod_cast hp.one_lt) (by omega)
      calc |(k : ℝ) * (2 * Real.pi / (p : ℝ) ^ n) - t₁|
          = |((u : ℝ) * (2 * Real.pi / (p : ℝ) ^ d) - t₁) + 2 * Real.pi / (p : ℝ) ^ n| := by
            rw [hkp]; ring_nf
        _ ≤ |(u : ℝ) * (2 * Real.pi / (p : ℝ) ^ d) - t₁| + |2 * Real.pi / (p : ℝ) ^ n| :=
            abs_add_le _ _
        _ = |t₁ - (u : ℝ) * (2 * Real.pi / (p : ℝ) ^ d)| + 2 * Real.pi / (p : ℝ) ^ n := by
            rw [abs_sub_comm, abs_of_pos (div_pos h2pi (by positivity))]
        _ < 2 * Real.pi / (p : ℝ) ^ d + 2 * Real.pi / (p : ℝ) ^ d := add_lt_add_of_le_of_lt hu_bound hpn_lt
        _ = 4 * Real.pi / (p : ℝ) ^ d := by ring
        _ < ε := hpd_lt
    · -- Second coordinate: `g x`
      rw [hexp₂, homOfSeq_pruferPt hp.ne_zero b hb n k]
      have hb_mod : b n ≡ (denseState p hp (m + 1)).2 [MOD p ^ n] := by
        have hmn : m + 1 ≤ n := by
          have hmN : m ≤ N := denseState_fst_ge p hp m
          omega
        have hb_mod0 := denseState_snd_modEq p hp (m + 1) n hmn
        rw [← hn_eq] at hb_mod0
        exact hb_mod0
      obtain ⟨T, hT⟩ : ∃ T : ℤ, (k : ℤ) * (b n : ℤ) - (k : ℤ) * ((denseState p hp (m + 1)).2 : ℤ) =
          T * (p : ℤ) ^ n := by
        have hzb : (b n : ℤ) ≡ ((denseState p hp (m + 1)).2 : ℤ) [ZMOD (p : ℤ) ^ n] := by
          exact_mod_cast hb_mod
        obtain ⟨T0, hT0⟩ := Int.modEq_iff_dvd.mp hzb.symm
        refine ⟨(k : ℤ) * T0, ?_⟩
        calc (k : ℤ) * (b n : ℤ) - (k : ℤ) * ((denseState p hp (m + 1)).2 : ℤ)
            = (k : ℤ) * ((b n : ℤ) - ((denseState p hp (m + 1)).2 : ℤ)) := by ring
          _ = (k : ℤ) * ((p : ℤ) ^ n * T0) := by rw [hT0]
          _ = ((k : ℤ) * T0) * (p : ℤ) ^ n := by ring
      -- Unpack `denseStep` at `m`
      let M := p ^ (d + 1)
      have hM : M ≠ 0 := pow_ne_zero _ hp.ne_zero
      have : NeZero M := ⟨hM⟩
      have hcop : Nat.Coprime k M := by
        refine Nat.Coprime.pow_right (d + 1) ?_
        refine (hp.coprime_iff_not_dvd.mpr ?_).symm
        intro hdiv
        have hdiv1 : p ∣ u * p ^ (N + 1) := dvd_mul_of_dvd_right (dvd_pow_self p (Nat.succ_ne_zero N)) u
        exact hp.not_dvd_one ((Nat.dvd_add_right hdiv1).mp hdiv)
      let q := (k * bN) / p ^ N
      let r := (k * bN) % p ^ N
      let c := ((ZMod.unitOfCoprime k hcop)⁻¹ * (((v * p : ℕ) : ZMod M) - (q : ZMod M))).val
      have hst_snd : (denseState p hp (m + 1)).2 = bN + c * p ^ N := by
        exact denseState_snd_succ_eq p hp m d u v hm_d hm_u hm_v hcop
      have hc_zmod : ((q + k * c : ℕ) : ZMod M) = ((v * p : ℕ) : ZMod M) := by
        push_cast
        have hval : ((c : ℕ) : ZMod M) =
            (ZMod.unitOfCoprime k hcop)⁻¹ * (((v * p : ℕ) : ZMod M) - (q : ZMod M)) := by
          simp [c]
        rw [hval]
        let uZ : (ZMod M)ˣ := ZMod.unitOfCoprime k hcop
        have hkunit : (k : ZMod M) = (uZ : ZMod M) := rfl
        have hmul : (uZ : ZMod M) * ((uZ⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        rw [hkunit, ← mul_assoc, hmul, one_mul]
        push_cast
        ring
      obtain ⟨S, hS⟩ : ∃ S : ℤ, (q : ℤ) + (k : ℤ) * (c : ℤ) = (v : ℤ) * (p : ℤ) + S * (M : ℤ) := by
        have hz : ((q + k * c : ℤ) : ZMod M) = ((v * p : ℤ) : ZMod M) := by
          exact_mod_cast hc_zmod
        rw [ZMod.intCast_eq_intCast_iff] at hz
        obtain ⟨S, hS⟩ := Int.modEq_iff_dvd.mp hz.symm
        refine ⟨S, ?_⟩
        linarith
      have hkb_eq : (k : ℤ) * (b n : ℤ) =
          (r : ℤ) + (v : ℤ) * (p : ℤ) ^ (N + 1) + (T + S) * (p : ℤ) ^ n := by
        have hdiv_mod : (k : ℤ) * (bN : ℤ) = (p : ℤ) ^ N * (q : ℤ) + (r : ℤ) := by
          exact_mod_cast (Nat.div_add_mod (k * bN) (p ^ N)).symm
        have hpnM : (p : ℤ) ^ n = (M : ℤ) * (p : ℤ) ^ N := by
          simp only [M, n]
          push_cast
          rw [← pow_add]
          congr 1; omega
        have hpN1 : (p : ℤ) ^ (N + 1) = (p : ℤ) * (p : ℤ) ^ N := by
          rw [pow_succ']
        calc (k : ℤ) * (b n : ℤ)
            = (k : ℤ) * ((denseState p hp (m + 1)).2 : ℤ) + T * (p : ℤ) ^ n := by linarith [hT]
          _ = (k : ℤ) * ((bN : ℤ) + (c : ℤ) * (p : ℤ) ^ N) + T * (p : ℤ) ^ n := by
            rw [hst_snd]; push_cast; rfl
          _ = ((k : ℤ) * (bN : ℤ)) + (k : ℤ) * (c : ℤ) * (p : ℤ) ^ N + T * (p : ℤ) ^ n := by ring
          _ = ((p : ℤ) ^ N * (q : ℤ) + (r : ℤ)) + (k : ℤ) * (c : ℤ) * (p : ℤ) ^ N + T * (p : ℤ) ^ n := by
            rw [hdiv_mod]
          _ = (r : ℤ) + ((q : ℤ) + (k : ℤ) * (c : ℤ)) * (p : ℤ) ^ N + T * (p : ℤ) ^ n := by ring
          _ = (r : ℤ) + ((v : ℤ) * (p : ℤ) + S * (M : ℤ)) * (p : ℤ) ^ N + T * (p : ℤ) ^ n := by
            rw [hS]
          _ = (r : ℤ) + (v : ℤ) * ((p : ℤ) * (p : ℤ) ^ N) + S * ((M : ℤ) * (p : ℤ) ^ N) + T * (p : ℤ) ^ n := by
            ring
          _ = (r : ℤ) + (v : ℤ) * (p : ℤ) ^ (N + 1) + (T + S) * (p : ℤ) ^ n := by
            rw [← hpN1, ← hpnM]; ring
      have hexp_shift :
          Circle.exp (↑((k : ℤ) * (b n : ℤ)) * (2 * Real.pi / (p : ℝ) ^ n)) =
            Circle.exp ((v : ℝ) * (2 * Real.pi / (p : ℝ) ^ d) + (r : ℝ) * (2 * Real.pi / (p : ℝ) ^ n)) := by
        apply Circle.exp_eq_exp.mpr
        refine ⟨T + S, ?_⟩
        have hpn : (p : ℝ) ^ n = (p : ℝ) ^ d * (p : ℝ) ^ (N + 1) := by
          rw [← pow_add]; congr 1; omega
        have hpn_ne : (p : ℝ) ^ n ≠ 0 := by positivity
        have hpd_ne : (p : ℝ) ^ d ≠ 0 := by positivity
        have hkbR : ((k : ℤ) * (b n : ℤ) : ℝ) =
            (r : ℝ) + (v : ℝ) * (p : ℝ) ^ (N + 1) + ((T + S : ℤ) : ℝ) * (p : ℝ) ^ n := by
          exact_mod_cast hkb_eq
        push_cast
        push_cast at hkbR
        rw [hkbR, hpn]
        field_simp
        ring
      rw [hexp_shift]
      have hr_lt : (r : ℝ) < (p : ℝ) ^ N := by
        exact_mod_cast Nat.mod_lt (k * bN) (pow_pos hp.pos N)
      have hr_bound : (r : ℝ) * (2 * Real.pi / (p : ℝ) ^ n) < 2 * Real.pi / (p : ℝ) ^ d := by
        have hpn : (p : ℝ) ^ n = (p : ℝ) ^ N * (p : ℝ) ^ (d + 1) := by
          rw [← pow_add]; rfl
        have hpd1 : (p : ℝ) ^ d < (p : ℝ) ^ (d + 1) :=
          pow_lt_pow_right₀ (by exact_mod_cast hp.one_lt) (Nat.lt_succ_self d)
        have h1 : (r : ℝ) * (2 * Real.pi / (p : ℝ) ^ n) < (p : ℝ) ^ N * (2 * Real.pi / (p : ℝ) ^ n) :=
          mul_lt_mul_of_pos_right hr_lt (div_pos h2pi (by positivity))
        have h2 : (p : ℝ) ^ N * (2 * Real.pi / (p : ℝ) ^ n) = 2 * Real.pi / (p : ℝ) ^ (d + 1) := by
          rw [hpn]; field_simp
        have h3 : 2 * Real.pi / (p : ℝ) ^ (d + 1) < 2 * Real.pi / (p : ℝ) ^ d :=
          div_lt_div_of_pos_left h2pi hpd_pos hpd1
        linarith
      have hv_bound : |t₂ - (v : ℝ) * (2 * Real.pi / (p : ℝ) ^ d)| ≤ 2 * Real.pi / (p : ℝ) ^ d := by
        have h1 : (v : ℝ) ≤ t₂ / (2 * Real.pi) * (p : ℝ) ^ d := Nat.floor_le (by positivity)
        have h2 : t₂ / (2 * Real.pi) * (p : ℝ) ^ d < (v : ℝ) + 1 := by
          simpa [Nat.succ_eq_add_one] using Nat.lt_succ_floor (t₂ / (2 * Real.pi) * (p : ℝ) ^ d)
        have hcancel : (t₂ / (2 * Real.pi) * (p : ℝ) ^ d) * (2 * Real.pi / (p : ℝ) ^ d) = t₂ := by
          field_simp
        have h1' : (v : ℝ) * (2 * Real.pi / (p : ℝ) ^ d) ≤ t₂ := by
          calc (v : ℝ) * (2 * Real.pi / (p : ℝ) ^ d)
              ≤ (t₂ / (2 * Real.pi) * (p : ℝ) ^ d) * (2 * Real.pi / (p : ℝ) ^ d) :=
                mul_le_mul_of_nonneg_right h1 (div_nonneg h2pi.le hpd_pos.le)
            _ = t₂ := hcancel
        have h2' : t₂ < ((v : ℝ) + 1) * (2 * Real.pi / (p : ℝ) ^ d) := by
          calc t₂ = (t₂ / (2 * Real.pi) * (p : ℝ) ^ d) * (2 * Real.pi / (p : ℝ) ^ d) := hcancel.symm
            _ < ((v : ℝ) + 1) * (2 * Real.pi / (p : ℝ) ^ d) :=
                mul_lt_mul_of_pos_right h2 (div_pos h2pi hpd_pos)
        rw [abs_of_nonneg (sub_nonneg.mpr h1')]
        linarith
      refine (dist_circleExp_le _ _).trans_lt ?_
      calc |(v : ℝ) * (2 * Real.pi / (p : ℝ) ^ d) + (r : ℝ) * (2 * Real.pi / (p : ℝ) ^ n) - t₂|
          = |((v : ℝ) * (2 * Real.pi / (p : ℝ) ^ d) - t₂) + (r : ℝ) * (2 * Real.pi / (p : ℝ) ^ n)| := by
            ring_nf
        _ ≤ |(v : ℝ) * (2 * Real.pi / (p : ℝ) ^ d) - t₂| + |(r : ℝ) * (2 * Real.pi / (p : ℝ) ^ n)| :=
            abs_add_le _ _
        _ = |t₂ - (v : ℝ) * (2 * Real.pi / (p : ℝ) ^ d)| + (r : ℝ) * (2 * Real.pi / (p : ℝ) ^ n) := by
            rw [abs_sub_comm, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg r) (div_nonneg h2pi.le (by positivity)))]
        _ < 2 * Real.pi / (p : ℝ) ^ d + 2 * Real.pi / (p : ℝ) ^ d := add_lt_add_of_le_of_lt hv_bound hr_bound
        _ = 4 * Real.pi / (p : ℝ) ^ d := by ring
        _ < ε := hpd_lt
  · exact ⟨x, rfl⟩

private lemma dense_imagePair_mp {p : ℕ} (f g : pruferSubgroup p →* pruferSubgroup p)
    (hd : Dense (imagePair f g)) :
    ∀ a b : ℤ, (∀ x : pruferSubgroup p, (f x : Circle) ^ a * (g x : Circle) ^ b = 1) →
      a = 0 ∧ b = 0 := by
  intro a b hab
  let χ : Circle × Circle → Circle := fun y ↦ y.1 ^ a * y.2 ^ b
  have hχ : Continuous χ := by fun_prop
  have hsub : imagePair f g ⊆ χ ⁻¹' {1} := by
    rintro _ ⟨x, rfl⟩
    exact hab x
  have hclosed : IsClosed (χ ⁻¹' ({1} : Set Circle)) := isClosed_singleton.preimage hχ
  have huniv : χ ⁻¹' ({1} : Set Circle) = Set.univ :=
    Set.univ_subset_iff.mp (hd.closure_eq ▸ closure_minimal hsub hclosed)
  have hval : ∀ z₁ z₂ : Circle, z₁ ^ a * z₂ ^ b = 1 := fun z₁ z₂ ↦ by
    have : (z₁, z₂) ∈ χ ⁻¹' ({1} : Set Circle) := huniv.symm ▸ Set.mem_univ _
    simpa [χ] using this
  constructor
  · by_contra ha
    have h1 : (Circle.exp 1) ^ a = 1 := by simpa using hval (Circle.exp 1) 1
    have h1' : Circle.exp (a : ℝ) = 1 := by
      ext1
      simpa [Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul] using congrArg Subtype.val h1
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp h1'
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp only [Int.cast_zero, zero_mul, Int.cast_eq_zero] at hm
      exact ha hm
    have hpi : Real.pi = ((a : ℚ) / (2 * (m : ℚ)) : ℚ) := by
      push_cast
      have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm0
      linarith [show (a : ℝ) = (m : ℝ) * (2 * Real.pi) from hm,
        show (a : ℝ) / (2 * (m : ℝ)) = Real.pi by field_simp; linarith]
    exact irrational_pi.ne_rat ((a : ℚ) / (2 * (m : ℚ))) hpi
  · by_contra hb
    have h1 : (Circle.exp 1) ^ b = 1 := by simpa using hval 1 (Circle.exp 1)
    have h1' : Circle.exp (b : ℝ) = 1 := by
      ext1
      simpa [Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul] using congrArg Subtype.val h1
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp h1'
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp only [Int.cast_zero, zero_mul, Int.cast_eq_zero] at hm
      exact hb hm
    have hpi : Real.pi = ((b : ℚ) / (2 * (m : ℚ)) : ℚ) := by
      push_cast
      have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm0
      linarith [show (b : ℝ) = (m : ℝ) * (2 * Real.pi) from hm,
        show (b : ℝ) / (2 * (m : ℝ)) = Real.pi by field_simp; linarith]
    exact irrational_pi.ne_rat ((b : ℚ) / (2 * (m : ℚ))) hpi

private noncomputable def unitAddCircleHomeoCircle : UnitAddCircle ≃ₜ Circle :=
  AddCircle.homeomorphCircle one_ne_zero

private noncomputable def unitAddTorusTwoHomeo : UnitAddTorus (Fin 2) ≃ₜ Circle × Circle :=
  { toFun := fun x ↦ (unitAddCircleHomeoCircle (x 0), unitAddCircleHomeoCircle (x 1))
    invFun := fun p i ↦ if i = 0 then unitAddCircleHomeoCircle.symm p.1 else unitAddCircleHomeoCircle.symm p.2
    left_inv := fun x ↦ by
      ext i
      fin_cases i <;> simp
    right_inv := fun p ↦ by
      ext <;> simp
    continuous_toFun := by fun_prop
    continuous_invFun := continuous_pi fun i ↦ by
      fin_cases i <;> simp <;> fun_prop }

@[simp]
private lemma unitAddCircleHomeoCircle_apply (x : UnitAddCircle) :
    unitAddCircleHomeoCircle x = AddCircle.toCircle x :=
  AddCircle.homeomorphCircle_apply one_ne_zero x

@[simp]
private lemma unitAddTorusTwoHomeo_apply (x : UnitAddTorus (Fin 2)) :
    unitAddTorusTwoHomeo x = (AddCircle.toCircle (x 0), AddCircle.toCircle (x 1)) := by
  simp [unitAddTorusTwoHomeo]

private lemma dense_imagePair_mpr {p : ℕ} (f g : pruferSubgroup p →* pruferSubgroup p)
    (hchar : ∀ a b : ℤ, (∀ x : pruferSubgroup p, (f x : Circle) ^ a * (g x : Circle) ^ b = 1) →
      a = 0 ∧ b = 0) :
    Dense (imagePair f g) := by
  let : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  have : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
  by_contra hnot
  let e := unitAddTorusTwoHomeo
  -- `imagePair f g` as an `AddSubgroup` of `UnitAddTorus (Fin 2)`
  let H₀ : Subgroup (Circle × Circle) :=
    { carrier := imagePair f g
      one_mem' := ⟨1, Prod.ext (by simp) (by simp)⟩
      mul_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x * y, by simp⟩
      inv_mem' := by
        rintro _ ⟨x, rfl⟩
        exact ⟨x⁻¹, by simp⟩ }
  let H' : AddSubgroup (UnitAddTorus (Fin 2)) :=
    { carrier := e ⁻¹' (H₀ : Set (Circle × Circle))
      zero_mem' := by
        change e 0 ∈ H₀
        simp only [e, unitAddTorusTwoHomeo_apply, Pi.zero_apply, AddCircle.toCircle_zero]
        exact H₀.one_mem
      add_mem' := by
        intro x y hx hy
        change e (x + y) ∈ H₀
        change e x ∈ H₀ at hx
        change e y ∈ H₀ at hy
        simpa [e, AddCircle.toCircle_add] using H₀.mul_mem hx hy
      neg_mem' := by
        intro x hx
        change e (-x) ∈ H₀
        change e x ∈ H₀ at hx
        simpa [e, AddCircle.toCircle_neg] using H₀.inv_mem hx }
  let K : AddSubgroup (UnitAddTorus (Fin 2)) := H'.topologicalClosure
  have hH_not_univ : closure (imagePair f g) ≠ Set.univ := by
    intro heq
    exact hnot (dense_iff_closure_eq.mpr heq)
  have hK_not_univ : (K : Set (UnitAddTorus (Fin 2))) ≠ Set.univ := by
    intro heq
    apply hH_not_univ
    have hK_eq : (K : Set (UnitAddTorus (Fin 2))) = e ⁻¹' closure (imagePair f g) := by
      change closure (e ⁻¹' (H₀ : Set (Circle × Circle))) = _
      exact e.preimage_closure (H₀ : Set (Circle × Circle)) |>.symm
    rw [heq] at hK_eq
    have := congrArg (fun s ↦ e '' s) hK_eq
    simpa [e.image_preimage] using this.symm
  have hne_K : ∃ x₀ : UnitAddTorus (Fin 2), x₀ ∉ K := by
    by_contra h
    push Not at h
    apply hK_not_univ
    ext x
    simp [h x]
  obtain ⟨x₀, hx₀⟩ := hne_K
  let φ : C(UnitAddTorus (Fin 2), ℂ) :=
    ⟨fun x ↦ (Metric.infDist x (K : Set (UnitAddTorus (Fin 2))) : ℂ), by
      fun_prop⟩
  have hK_closed : IsClosed (K : Set (UnitAddTorus (Fin 2))) := isClosed_closure
  have hφ0 : φ 0 = 0 := by
    simp [φ, Metric.infDist_zero_of_mem (K.zero_mem)]
  have hφx₀ : φ x₀ ≠ 0 := by
    simp only [φ, ContinuousMap.coe_mk, Complex.ofReal_eq_zero, ne_eq]
    have hpos : 0 < Metric.infDist x₀ (K : Set (UnitAddTorus (Fin 2))) :=
      (hK_closed.notMem_iff_infDist_pos ⟨0, K.zero_mem⟩).mp hx₀
    exact hpos.ne'
  -- If all nonzero Fourier coefficients vanish, `φ` is a.e. constant hence constant
  have hcoeff_ne : ∃ n : Fin 2 → ℤ, n ≠ 0 ∧ UnitAddTorus.mFourierCoeff φ n ≠ 0 := by
    by_contra hzero
    push Not at hzero
    let c₀ := UnitAddTorus.mFourierCoeff φ 0
    let ψ : C(UnitAddTorus (Fin 2), ℂ) := φ - ContinuousMap.const _ c₀
    have hψ_coeff : ∀ n : Fin 2 → ℤ, UnitAddTorus.mFourierCoeff ψ n = 0 := by
      intro n
      simp only [UnitAddTorus.mFourierCoeff, ψ, ContinuousMap.coe_sub, ContinuousMap.coe_const,
        Pi.sub_apply, Function.const_apply, smul_sub]
      have hint1 : Integrable (fun t ↦ UnitAddTorus.mFourier (-n) t • φ t) :=
        (Continuous.smul (UnitAddTorus.mFourier (-n)).continuous φ.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun t ↦ UnitAddTorus.mFourier (-n) t • c₀) :=
        (Continuous.smul (UnitAddTorus.mFourier (-n)).continuous continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_sub hint1 hint2]
      rcases eq_or_ne n 0 with rfl | hn
      · simp only [neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_smul]
        have hc₀ : (∫ t : UnitAddTorus (Fin 2), c₀) = c₀ := by
          rw [integral_const, probReal_univ, one_smul]
        have hc₀' : (∫ t : UnitAddTorus (Fin 2), φ t) = c₀ := by
          simp [c₀, UnitAddTorus.mFourierCoeff, UnitAddTorus.mFourier_zero]
        rw [hc₀, hc₀', sub_self]
      · have h0 := hzero n hn
        have h1 : (∫ t : UnitAddTorus (Fin 2), UnitAddTorus.mFourier (-n) t • φ t) = 0 := h0
        have h2 : (∫ t : UnitAddTorus (Fin 2), UnitAddTorus.mFourier (-n) t • c₀) = 0 := by
          have := UnitAddTorus.orthonormal_mFourier (d := Fin 2)
          have horth := (orthonormal_iff_ite.mp this) n 0
          simp only [if_neg hn, ContinuousMap.inner_toLp, ← UnitAddTorus.mFourier_neg,
            UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_mul] at horth
          calc ∫ t : UnitAddTorus (Fin 2), UnitAddTorus.mFourier (-n) t * c₀
              = (∫ t : UnitAddTorus (Fin 2), UnitAddTorus.mFourier (-n) t) * c₀ :=
                integral_mul_const _ _
            _ = 0 * c₀ := by rw [horth]
            _ = 0 := zero_mul _
        rw [h1, h2, sub_zero]
    have hparseval := UnitAddTorus.hasSum_sq_mFourierCoeff (ContinuousMap.toLp 2 volume ℂ ψ)
    simp only [UnitAddTorus.mFourierCoeff_toLp, hψ_coeff, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at hparseval
    have hsum0 : ∫ t : UnitAddTorus (Fin 2),
        ‖(ContinuousMap.toLp 2 volume ℂ ψ) t‖ ^ 2 = 0 :=
      (hasSum_zero.unique hparseval).symm
    have hint_norm : Integrable (fun t : UnitAddTorus (Fin 2) ↦ ‖ψ t‖ ^ 2) :=
      (ψ.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsq_zero : ∫ t : UnitAddTorus (Fin 2), ‖ψ t‖ ^ 2 = 0 := by
      have hcongr : (fun t ↦ ‖(ContinuousMap.toLp 2 volume ℂ ψ) t‖ ^ 2) =ᵐ[volume]
          (fun t ↦ ‖ψ t‖ ^ 2) := by
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume ψ] with t ht
        rw [ht]
      rw [← integral_congr_ae hcongr]
      exact hsum0
    have hae : (fun t : UnitAddTorus (Fin 2) ↦ ‖ψ t‖ ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_norm).mp hsq_zero
    have hcont_zero : ∀ t : UnitAddTorus (Fin 2), ψ t = 0 := by
      intro t
      by_contra hne
      have hpos_open : IsOpen {s : UnitAddTorus (Fin 2) | 0 < ‖ψ s‖ ^ 2} :=
        isOpen_lt continuous_const (ψ.continuous.norm.pow 2)
      have hpos_ne : {s : UnitAddTorus (Fin 2) | 0 < ‖ψ s‖ ^ 2}.Nonempty :=
        ⟨t, sq_pos_of_pos (norm_pos_iff.mpr hne)⟩
      have hmeas_pos : 0 < volume {s : UnitAddTorus (Fin 2) | 0 < ‖ψ s‖ ^ 2} :=
        hpos_open.measure_pos volume hpos_ne
      have hae0 : volume {s : UnitAddTorus (Fin 2) | ‖ψ s‖ ^ 2 ≠ 0} = 0 := ae_iff.mp hae
      have hsub : {s : UnitAddTorus (Fin 2) | 0 < ‖ψ s‖ ^ 2} ⊆
          {s : UnitAddTorus (Fin 2) | ‖ψ s‖ ^ 2 ≠ 0} := fun _ hs ↦ ne_of_gt hs
      exact hmeas_pos.ne' (measure_mono_null hsub hae0)
    have h0' := hcont_zero 0
    have hx₀' := hcont_zero x₀
    simp only [ψ, ContinuousMap.coe_sub, ContinuousMap.coe_const, Pi.sub_apply,
      Function.const_apply, sub_eq_zero] at h0' hx₀'
    exact hφx₀ (hx₀'.trans (h0'.symm.trans hφ0))
  obtain ⟨n, hn_ne, hn_coeff⟩ := hcoeff_ne
  -- Show `mFourier (-n) h = 1` for all `h ∈ H'`
  have hvanish : ∀ h ∈ H', UnitAddTorus.mFourier (-n) h = 1 := by
    intro h hh
    have hhK : h ∈ K := subset_closure hh
    have hφ_inv : ∀ x : UnitAddTorus (Fin 2), φ (x + h) = φ x := by
      intro x
      simp only [φ, ContinuousMap.coe_mk, Complex.ofReal_inj]
      refine le_antisymm ?_ ?_
      · refine (Metric.le_infDist ⟨0, K.zero_mem⟩).mpr fun y hy ↦ ?_
        rw [← (isometry_add_right h).dist_eq x y]
        exact Metric.infDist_le_dist_of_mem (K.add_mem hy hhK)
      · refine (Metric.le_infDist ⟨0, K.zero_mem⟩).mpr fun z hz ↦ ?_
        have hdist : dist (x + h) z = dist x (z - h) := by
          rw [← dist_add_right x (z - h) h, sub_add_cancel]
        rw [hdist]
        exact Metric.infDist_le_dist_of_mem (K.sub_mem hz hhK)
    have hcoeff_eq : UnitAddTorus.mFourierCoeff φ n =
        UnitAddTorus.mFourier (-n) h * UnitAddTorus.mFourierCoeff φ n := by
      have htrans := integral_add_right_eq_self (μ := (volume : Measure (UnitAddTorus (Fin 2))))
        (fun t ↦ UnitAddTorus.mFourier (-n) t • φ t) h
      calc UnitAddTorus.mFourierCoeff φ n
          = ∫ t, UnitAddTorus.mFourier (-n) (t + h) • φ (t + h) := htrans.symm
        _ = ∫ t, (UnitAddTorus.mFourier (-n) h * UnitAddTorus.mFourier (-n) t) • φ t := by
          refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
          dsimp only
          rw [hφ_inv t]
          congr 1
          simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, Pi.neg_apply,
            fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
          rw [Finset.prod_mul_distrib, mul_comm]
        _ = UnitAddTorus.mFourier (-n) h * UnitAddTorus.mFourierCoeff φ n := by
          simp only [smul_eq_mul, mul_assoc, integral_const_mul, UnitAddTorus.mFourierCoeff]
    have hmul1 : (UnitAddTorus.mFourier (-n) h - 1) * UnitAddTorus.mFourierCoeff φ n = 0 := by
      linear_combination -hcoeff_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul1).resolve_right hn_coeff)
  have hrel : ∀ x : pruferSubgroup p,
      (f x : Circle) ^ (-n 0) * (g x : Circle) ^ (-n 1) = 1 := by
    intro x
    let p0 : Circle × Circle := ((f x : Circle), (g x : Circle))
    let h : UnitAddTorus (Fin 2) := e.symm p0
    have hh : h ∈ H' := by
      change e (e.symm p0) ∈ H₀
      rw [e.apply_symm_apply]
      exact ⟨x, rfl⟩
    have hv := hvanish h hh
    have he : (AddCircle.toCircle (h 0), AddCircle.toCircle (h 1)) = p0 := by
      have h_app := e.apply_symm_apply p0
      simp only [e, unitAddTorusTwoHomeo_apply] at h_app
      exact h_app
    have he0 : AddCircle.toCircle (h 0) = (f x : Circle) := congrArg Prod.fst he
    have he1 : AddCircle.toCircle (h 1) = (g x : Circle) := congrArg Prod.snd he
    have hv' : (((f x : Circle) ^ (-n 0) * (g x : Circle) ^ (-n 1) : Circle) : ℂ) = 1 := by
      rw [← hv]
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, Pi.neg_apply,
        fourier_apply, AddCircle.toCircle_zsmul, he0, he1, Circle.coe_mul]
    exact Circle.ext (by simpa using hv')
  obtain ⟨h0, h1⟩ := hchar (-n 0) (-n 1) hrel
  apply hn_ne
  ext i
  fin_cases i
  · exact neg_eq_zero.mp h0
  · exact neg_eq_zero.mp h1

end MO188359

theorem OMA.solution : type_of% @OMA.S_mo_188359.main := by
  intro p hp
  refine ⟨MO188359.dense_exists_of_prime p hp, fun f g ↦ ?_⟩
  exact ⟨MO188359.dense_imagePair_mp f g, MO188359.dense_imagePair_mpr f g⟩
