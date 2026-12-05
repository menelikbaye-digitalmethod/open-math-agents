import OMAStatements.S_oeis_a001176
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Reduction oeis-a001176.R1 of the A001176 Fibonacci-zero density theorem
-- Proves Vinson's theorem (1963) in Lean 4 via 2x2 Fibonacci matrices over ZMod p:
-- for every odd prime p, fibZeros p is 4 if Odd (rho p), 1 if rho p % 4 = 2, and
-- 2 if 4 | rho p, where rho p = sInf {k | 0 < k /\ p | Nat.fib k} is A001177(p).
-- Also proves via quadratic reciprocity that 4 nmid rho p for all primes p = 21, 29 (mod 40),
-- reducing all five density limits of OMA.S_oeis_a001176.main to three Moree/Chebotarev
-- density hypotheses on rho p mod 4 (eliminating pisanoPeriod, fibZeros, and two redundant limits).

open Filter Topology Finset

namespace OMA.R_oeis_a001176_R1

/-- Among primes p = 1 or 9 (mod 40), the relative density with rho(p) = 2 (mod 4) is 1/6. -/
def H1 : Prop :=
  Tendsto (fun x : ℕ =>
    ((((Finset.range x).filter fun p => Nat.Prime p ∧ (p % 40 = 1 ∨ p % 40 = 9)).filter
      fun p => sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k} % 4 = 2).card : ℝ) /
    (((Finset.range x).filter fun p => Nat.Prime p ∧ (p % 40 = 1 ∨ p % 40 = 9)).card : ℝ))
    atTop (𝓝 (1 / 6))

/-- Among primes p = 1 or 9 (mod 40), the relative density with Odd (rho(p)) is 1/6. -/
def H2 : Prop :=
  Tendsto (fun x : ℕ =>
    ((((Finset.range x).filter fun p => Nat.Prime p ∧ (p % 40 = 1 ∨ p % 40 = 9)).filter
      fun p => Odd (sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k})).card : ℝ) /
    (((Finset.range x).filter fun p => Nat.Prime p ∧ (p % 40 = 1 ∨ p % 40 = 9)).card : ℝ))
    atTop (𝓝 (1 / 6))

/-- Among primes p = 21 or 29 (mod 40), the relative density with Odd (rho(p)) is 1/2. -/
def H3 : Prop :=
  Tendsto (fun x : ℕ =>
    ((((Finset.range x).filter fun p => Nat.Prime p ∧ (p % 40 = 21 ∨ p % 40 = 29)).filter
      fun p => Odd (sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k})).card : ℝ) /
    (((Finset.range x).filter fun p => Nat.Prime p ∧ (p % 40 = 21 ∨ p % 40 = 29)).card : ℝ))
    atTop (𝓝 (1 / 2))

/-- Power of the 2x2 Fibonacci matrix over `ZMod p`. -/
lemma fibMat_pow (p : ℕ) (k : ℕ) :
    (!![(1 : ZMod p), 1; 1, 0]) ^ k =
      !![(Nat.fib (k + 1) : ZMod p), (Nat.fib k : ZMod p);
         (Nat.fib k : ZMod p), (Nat.fib (k + 1) : ZMod p) - (Nat.fib k : ZMod p)] := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Nat.fib]
  | succ k ih =>
    rw [pow_succ', ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two]; try ring)

/-- Determinant of the k-th power of the Fibonacci matrix is `(-1)^k`. -/
lemma fibMat_det_pow (p : ℕ) (k : ℕ) :
    ((!![(1 : ZMod p), 1; 1, 0]) ^ k).det = (-1 : ZMod p) ^ k := by
  rw [Matrix.det_pow, Matrix.det_fin_two]
  simp

/-- The Fibonacci matrix over `ZMod p` is a unit (invertible). -/
lemma fibMat_isUnit (p : ℕ) : IsUnit (!![(1 : ZMod p), 1; 1, 0]) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
  simp

/-- Periodicity of `Nat.fib n % p` is equivalent to `M^d = 1` over `ZMod p`. -/
lemma fib_period_iff_mat_pow_eq_one {p d : ℕ} (hp : p.Prime) :
    (∀ n : ℕ, Nat.fib (n + d) % p = Nat.fib n % p) ↔
      (!![(1 : ZMod p), 1; 1, 0]) ^ d = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro h
    have h0 : (Nat.fib d : ZMod p) = 0 := by
      have := h 0
      rw [zero_add, Nat.fib_zero, Nat.zero_mod] at this
      exact (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero this)
    have h1 : (Nat.fib (d + 1) : ZMod p) = 1 := by
      have := h 1
      rw [add_comm 1 d, Nat.fib_one] at this
      have hmod : Nat.fib (d + 1) % p = 1 % p := this
      rw [← ZMod.natCast_mod (Nat.fib (d + 1)) p, hmod, ZMod.natCast_mod, Nat.cast_one]
    rw [fibMat_pow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h0, h1]
  · intro hmat n
    have hpow : (!![(1 : ZMod p), 1; 1, 0]) ^ (n + d) = (!![(1 : ZMod p), 1; 1, 0]) ^ n := by
      rw [pow_add, hmat, mul_one]
    have hent := congrFun (congrFun hpow 0) 1
    rw [fibMat_pow, fibMat_pow] at hent
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at hent
    exact (ZMod.natCast_eq_natCast_iff _ _ p).mp hent

/-- `pisanoPeriod p` is positive and equals `orderOf` of the Fibonacci matrix over `ZMod p`. -/
lemma pisanoPeriod_eq_orderOf {p : ℕ} (hp : p.Prime) :
    OMA.S_oeis_a001176.pisanoPeriod p = orderOf (!![(1 : ZMod p), 1; 1, 0]) := by
  have : Fact p.Prime := ⟨hp⟩
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 1; 1, 0]
  have hunit : IsUnit M := fibMat_isUnit p
  obtain ⟨u, hu⟩ := hunit
  have hord_pos : 0 < orderOf M := by
    rw [← hu, orderOf_units]
    exact orderOf_pos u
  have hne : {d : ℕ | 0 < d ∧ ∀ n : ℕ, Nat.fib (n + d) % p = Nat.fib n % p}.Nonempty :=
    ⟨orderOf M, hord_pos, (fib_period_iff_mat_pow_eq_one hp).mpr (pow_orderOf_eq_one M)⟩
  have hmem := Nat.sInf_mem hne
  have hle1 : OMA.S_oeis_a001176.pisanoPeriod p ≤ orderOf M :=
    Nat.sInf_le ⟨hord_pos, (fib_period_iff_mat_pow_eq_one hp).mpr (pow_orderOf_eq_one M)⟩
  have hle2 : orderOf M ≤ OMA.S_oeis_a001176.pisanoPeriod p := by
    have hpow : M ^ OMA.S_oeis_a001176.pisanoPeriod p = 1 :=
      (fib_period_iff_mat_pow_eq_one hp).mp hmem.2
    exact Nat.le_of_dvd hmem.1 (orderOf_dvd_of_pow_eq_one hpow)
  exact le_antisymm hle1 hle2

/-- `p ∣ Nat.fib k` iff `M^k` is a scalar multiple of `1` over `ZMod p`, specifically `F_{k+1} • 1`. -/
lemma fib_dvd_iff_mat_scalar {p k : ℕ} (hp : p.Prime) :
    p ∣ Nat.fib k ↔
      (!![(1 : ZMod p), 1; 1, 0]) ^ k = (Nat.fib (k + 1) : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [fibMat_pow]
  constructor
  · intro hd
    have hz : (Nat.fib k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hz]
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero] at h01
    exact (ZMod.natCast_eq_zero_iff _ p).mp h01

/-- Divisibility of Fibonacci numbers by `p` is characterized by multiples of the rank of apparition `rho p`. -/
lemma fib_dvd_iff_rho_dvd {p : ℕ} (hp : p.Prime) :
    let rho := sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}
    0 < rho ∧ ∀ k : ℕ, p ∣ Nat.fib k ↔ rho ∣ k := by
  have : Fact p.Prime := ⟨hp⟩
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 1; 1, 0]
  have hpi_eq := pisanoPeriod_eq_orderOf hp
  have hord_pos : 0 < OMA.S_oeis_a001176.pisanoPeriod p := by
    rw [hpi_eq]
    obtain ⟨u, hu⟩ := fibMat_isUnit p
    rw [← hu, orderOf_units]
    exact orderOf_pos u
  have hpi_dvd : p ∣ Nat.fib (OMA.S_oeis_a001176.pisanoPeriod p) := by
    have hpow : M ^ OMA.S_oeis_a001176.pisanoPeriod p = 1 := by
      rw [hpi_eq]; exact pow_orderOf_eq_one M
    have h01 := congrFun (congrFun hpow 0) 1
    rw [fibMat_pow] at h01
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
    exact (ZMod.natCast_eq_zero_iff _ p).mp h01
  set rho := sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}
  have hne : {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}.Nonempty := ⟨_, hord_pos, hpi_dvd⟩
  have hrho_mem := Nat.sInf_mem hne
  refine ⟨hrho_mem.1, fun k => ?_⟩
  have hclosed : ∀ a b : ℕ, p ∣ Nat.fib a → p ∣ Nat.fib b → p ∣ Nat.fib (a + b) := by
    intro a b ha hb
    rw [fib_dvd_iff_mat_scalar hp] at ha hb ⊢
    have hmul : M ^ (a + b) = ((Nat.fib (a + 1) : ZMod p) * (Nat.fib (b + 1) : ZMod p)) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
      rw [pow_add, ha, hb, smul_mul_smul_comm, mul_one]
    have h01 := congrFun (congrFun hmul 0) 1
    rw [fibMat_pow] at h01
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero] at h01
    exact (fib_dvd_iff_mat_scalar hp).mp ((ZMod.natCast_eq_zero_iff _ p).mp h01)
  have hmul_dvd : ∀ t : ℕ, p ∣ Nat.fib (rho * t) := by
    intro t
    induction t with
    | zero => simp
    | succ t iht => rw [Nat.mul_succ]; exact hclosed (rho * t) rho iht hrho_mem.2
  constructor
  · intro hk
    by_contra hnd
    have hrem_pos : 0 < k % rho := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
    have hrem_lt : k % rho < rho := Nat.mod_lt k hrho_mem.1
    have hdiv : rho * (k / rho) + k % rho = k := Nat.div_add_mod k rho
    have hq_sc := (fib_dvd_iff_mat_scalar hp).mp (hmul_dvd (k / rho))
    have hk_sc := (fib_dvd_iff_mat_scalar hp).mp hk
    have hc_ne : (Nat.fib (rho * (k / rho) + 1) : ZMod p) ≠ 0 := by
      intro h0
      have hdet := fibMat_det_pow p (rho * (k / rho))
      rw [hq_sc, h0, zero_smul, Matrix.det_zero] at hdet
      exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) hdet.symm
    have hrem_sc : M ^ (k % rho) =
        ((Nat.fib (rho * (k / rho) + 1) : ZMod p)⁻¹ * (Nat.fib (k + 1) : ZMod p)) •
          (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
      have h1 : M ^ (rho * (k / rho)) * M ^ (k % rho) = M ^ k := by rw [← pow_add, hdiv]
      rw [hq_sc, hk_sc, smul_mul_assoc, one_mul] at h1
      have h2 := congrArg ((Nat.fib (rho * (k / rho) + 1) : ZMod p)⁻¹ • ·) h1
      rw [smul_smul, smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at h2
      exact h2
    have h01 := congrFun (congrFun hrem_sc 0) 1
    rw [fibMat_pow] at h01
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero] at h01
    have hrem_dvd : p ∣ Nat.fib (k % rho) := (ZMod.natCast_eq_zero_iff _ p).mp h01
    have hle : rho ≤ k % rho := Nat.sInf_le ⟨hrem_pos, hrem_dvd⟩
    omega
  · rintro ⟨t, rfl⟩
    exact hmul_dvd t

/-- Vinson's theorem (1963): for every odd prime `p`, `fibZeros p` is determined by `rho p % 4`:
4 if `Odd (rho p)`, 1 if `rho p % 4 = 2`, and 2 if `rho p % 4 = 0`. -/
lemma vinson_fibZeros {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    let rho := sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}
    (Odd rho → OMA.S_oeis_a001176.fibZeros p = 4) ∧
    (rho % 4 = 2 → OMA.S_oeis_a001176.fibZeros p = 1) ∧
    (rho % 4 = 0 → OMA.S_oeis_a001176.fibZeros p = 2) := by
  have : Fact p.Prime := ⟨hp⟩
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 1; 1, 0]
  set rho := sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}
  obtain ⟨hrho_pos, hrho_iff⟩ := fib_dvd_iff_rho_dvd hp
  have hrho_dvd : p ∣ Nat.fib rho := (hrho_iff rho).mpr (dvd_refl rho)
  have hM_rho : M ^ rho = (Nat.fib (rho + 1) : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) :=
    (fib_dvd_iff_mat_scalar hp).mp hrho_dvd
  set c : ZMod p := (Nat.fib (rho + 1) : ZMod p)
  -- Express fibZeros p as pisanoPeriod p / rho = orderOf c.
  have hpi_eq := pisanoPeriod_eq_orderOf hp
  have hpi_dvd_rho : rho ∣ OMA.S_oeis_a001176.pisanoPeriod p := by
    have h1 : p ∣ Nat.fib (OMA.S_oeis_a001176.pisanoPeriod p) := by
      have hpow : M ^ OMA.S_oeis_a001176.pisanoPeriod p = 1 := by
        rw [hpi_eq]; exact pow_orderOf_eq_one M
      have h01 := congrFun (congrFun hpow 0) 1
      rw [fibMat_pow] at h01
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
      exact (ZMod.natCast_eq_zero_iff _ p).mp h01
    exact (hrho_iff _).mp h1
  obtain ⟨q, hq⟩ := hpi_dvd_rho
  have hfz_eq_q : OMA.S_oeis_a001176.fibZeros p = q := by
    unfold OMA.S_oeis_a001176.fibZeros
    rw [hq]
    have hset : (Finset.range (rho * q)).filter (fun k => Nat.fib k % p = 0) =
        (Finset.range q).image (fun j => rho * j) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hk, hmod⟩
        obtain ⟨j, rfl⟩ := (hrho_iff k).mp (Nat.dvd_of_mod_eq_zero hmod)
        exact ⟨j, Nat.lt_of_mul_lt_mul_left hk, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨Nat.mul_lt_mul_of_pos_left hj hrho_pos,
          Nat.mod_eq_zero_of_dvd ((hrho_iff _).mpr (dvd_mul_right rho j))⟩
    rw [hset, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hrho_pos h),
      Finset.card_range]
  have hq_eq_ord : q = orderOf c := by
    have hpow_c : ∀ t : ℕ, M ^ (rho * t) = 1 ↔ c ^ t = 1 := by
      intro t
      rw [pow_mul, hM_rho, smul_pow, one_pow]
      constructor
      · intro h
        have h00 := congrFun (congrFun h 0) 0
        simpa using h00
      · intro h
        rw [h, one_smul]
    have hq_pos : 0 < q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq
      have hord_pos : 0 < OMA.S_oeis_a001176.pisanoPeriod p := by
        rw [hpi_eq]
        obtain ⟨u, hu⟩ := fibMat_isUnit p
        rw [← hu, orderOf_units]
        exact orderOf_pos u
      omega
    have hc_pow : c ^ q = 1 := (hpow_c q).mp (by rw [← hq, hpi_eq]; exact pow_orderOf_eq_one M)
    have hle1 : orderOf c ≤ q := Nat.le_of_dvd hq_pos (orderOf_dvd_of_pow_eq_one hc_pow)
    have hle2 : q ≤ orderOf c := by
      have hc_ne : c ≠ 0 := by
        intro h0
        rw [h0, zero_pow hq_pos.ne'] at hc_pow
        exact zero_ne_one hc_pow
      have hord_c_pos : 0 < orderOf c := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨q, hq_pos, hc_pow⟩)
      have hM_ord : M ^ (rho * orderOf c) = 1 := (hpow_c (orderOf c)).mpr (pow_orderOf_eq_one c)
      have hdvd : OMA.S_oeis_a001176.pisanoPeriod p ∣ rho * orderOf c := by
        rw [hpi_eq]; exact orderOf_dvd_of_pow_eq_one hM_ord
      rw [hq] at hdvd
      exact Nat.le_of_dvd hord_c_pos ((mul_dvd_mul_iff_left hrho_pos.ne').mp hdvd)
    exact le_antisymm hle2 hle1
  have hfz : OMA.S_oeis_a001176.fibZeros p = orderOf c := hfz_eq_q.trans hq_eq_ord
  have hneg1_ne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod p) = 0 := by linear_combination -h
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have := Nat.le_of_dvd (by decide) hd2
    have := hp.two_le
    omega
  have hc_sq : c ^ 2 = (-1 : ZMod p) ^ rho := by
    have hdet := fibMat_det_pow p rho
    rw [hM_rho, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet
    exact hdet
  refine ⟨?_, ?_, ?_⟩
  · -- Case 1: Odd rho => c^2 = -1 => orderOf c = 4
    intro hodd
    rw [hfz]
    rw [hodd.neg_one_pow] at hc_sq
    have hc4 : c ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hc_sq]; ring
    have hdvd4 : orderOf c ∣ 4 := orderOf_dvd_of_pow_eq_one hc4
    have hne1 : orderOf c ≠ 1 := by
      intro h1
      have hc1 : c = 1 := orderOf_eq_one_iff.mp h1
      rw [hc1, one_pow] at hc_sq
      exact hneg1_ne hc_sq.symm
    have hne2 : orderOf c ≠ 2 := by
      intro h2
      have := pow_orderOf_eq_one c
      rw [h2, hc_sq] at this
      exact hneg1_ne this
    have hle4 : orderOf c ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
    interval_cases orderOf c
    · norm_num at hdvd4
    · exact (hne1 rfl).elim
    · exact (hne2 rfl).elim
    · norm_num at hdvd4
    · rfl
  · -- Case 2: rho % 4 = 2 => c = 1 => orderOf c = 1
    intro hmod2
    rw [hfz]
    let m := rho / 2
    have hrho2m : rho = 2 * m := by dsimp only [m]; omega
    have hm_odd : Odd m := by dsimp only [m]; exact ⟨rho / 4, by omega⟩
    have hm_pos : 0 < m := by omega
    have hm_lt : m < rho := by omega
    have hb_ne : (Nat.fib m : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ Nat.fib m := (ZMod.natCast_eq_zero_iff _ p).mp h0
      have := Nat.le_of_dvd hm_pos ((hrho_iff m).mp hd)
      omega
    have hsq_m : M ^ m * M ^ m = c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
      rw [← pow_add, ← two_mul, ← hrho2m, hM_rho]
    set a : ZMod p := (Nat.fib (m + 1) : ZMod p)
    set b : ZMod p := (Nat.fib m : ZMod p)
    have h01 := congrFun (congrFun hsq_m 0) 1
    have h00 := congrFun (congrFun hsq_m 0) 0
    rw [fibMat_pow] at h01 h00
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, mul_one] at h01 h00
    have h2a : b = 2 * a := by
      have hfac : b * (2 * a - b) = 0 := by linear_combination h01
      have h0 := (mul_eq_zero.mp hfac).resolve_left hb_ne
      linear_combination -h0
    have hdet_m := fibMat_det_pow p m
    rw [fibMat_pow, Matrix.det_fin_two] at hdet_m
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at hdet_m
    have hc_val : c = -((-1 : ZMod p) ^ m) := by
      linear_combination -h00 - hdet_m - a * h2a
    rw [hm_odd.neg_one_pow, neg_neg] at hc_val
    rw [hc_val, orderOf_one]
  · -- Case 3: rho % 4 = 0 => c = -1 => orderOf c = 2
    intro hmod0
    rw [hfz]
    let m := rho / 2
    have hrho2m : rho = 2 * m := by dsimp only [m]; omega
    have hm_even : Even m := by dsimp only [m]; exact ⟨rho / 4, by omega⟩
    have hm_pos : 0 < m := by omega
    have hm_lt : m < rho := by omega
    have hb_ne : (Nat.fib m : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ Nat.fib m := (ZMod.natCast_eq_zero_iff _ p).mp h0
      have := Nat.le_of_dvd hm_pos ((hrho_iff m).mp hd)
      omega
    have hsq_m : M ^ m * M ^ m = c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
      rw [← pow_add, ← two_mul, ← hrho2m, hM_rho]
    set a : ZMod p := (Nat.fib (m + 1) : ZMod p)
    set b : ZMod p := (Nat.fib m : ZMod p)
    have h01 := congrFun (congrFun hsq_m 0) 1
    have h00 := congrFun (congrFun hsq_m 0) 0
    rw [fibMat_pow] at h01 h00
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, mul_one] at h01 h00
    have h2a : b = 2 * a := by
      have hfac : b * (2 * a - b) = 0 := by linear_combination h01
      have h0 := (mul_eq_zero.mp hfac).resolve_left hb_ne
      linear_combination -h0
    have hdet_m := fibMat_det_pow p m
    rw [fibMat_pow, Matrix.det_fin_two] at hdet_m
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at hdet_m
    have hc_val : c = -((-1 : ZMod p) ^ m) := by
      linear_combination -h00 - hdet_m - a * h2a
    rw [hm_even.neg_one_pow] at hc_val
    rw [hc_val]
    have h2 : (-1 : ZMod p) ^ 2 = 1 := by ring
    have hdvd2 : orderOf (-1 : ZMod p) ∣ 2 := orderOf_dvd_of_pow_eq_one h2
    have hne1 : orderOf (-1 : ZMod p) ≠ 1 := fun h1 => hneg1_ne (orderOf_eq_one_iff.mp h1)
    have hle2 : orderOf (-1 : ZMod p) ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    interval_cases orderOf (-1 : ZMod p)
    · norm_num at hdvd2
    · exact (hne1 rfl).elim
    · rfl

/-- For primes `p = 21` or `29 (mod 40)`, `4` does not divide `rho p`. -/
lemma not_four_dvd_rho_mod40 {p : ℕ} (hp : p.Prime) (hmod : p % 40 = 21 ∨ p % 40 = 29) :
    sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k} % 4 ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hp5 : p ≠ 5 := by omega
  have hp5mod : p % 5 = 1 ∨ p % 5 = 4 := by omega
  -- 5 is a square in ZMod p by quadratic reciprocity.
  have hsq5 : IsSquare (5 : ZMod p) := by
    have hleg : legendreSym p 5 = 1 := by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      have hqr := legendreSym.quadratic_reciprocity hp2 (by decide : (5 : ℕ) ≠ 2) hp5
      have hsign : (-1 : ℤ) ^ (p / 2 * (5 / 2)) = 1 := by
        have hp4 : p % 4 = 1 := by omega
        have heven : Even (p / 2) := ⟨p / 4, by omega⟩
        exact (heven.mul_right (5 / 2)).neg_one_pow
      rw [hsign] at hqr
      have hcast : ((p : ℤ) : ZMod 5) = ((p % 5 : ℕ) : ZMod 5) := by
        rw [Int.cast_natCast, ZMod.natCast_mod]
      have hleg5 : legendreSym 5 (p : ℤ) = 1 := by
        rcases hp5mod with h1 | h4
        · rw [legendreSym.eq_one_iff]
          · rw [hcast, h1]; exact ⟨1, by norm_num⟩
          · rw [hcast, h1]; norm_num
        · rw [legendreSym.eq_one_iff]
          · rw [hcast, h4]; exact ⟨2, by norm_num⟩
          · rw [hcast, h4]
            intro h0
            have hd := (ZMod.natCast_eq_zero_iff 4 5).mp h0
            norm_num at hd
      rw [hleg5, one_mul] at hqr
      exact hqr
    simpa using (legendreSym.eq_one_iff p (by
      intro h0
      have hd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) hd
      omega)).mp hleg
  obtain ⟨s, hs⟩ := hsq5
  have hs2 : s ^ 2 = 5 := by rw [sq, ← hs]
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hs2
    have hd5 : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp hs2.symm
    have := Nat.le_of_dvd (by decide) hd5
    omega
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Nat.le_of_dvd (by decide) hd2
    omega
  let α : ZMod p := (1 + s) / 2
  let β : ZMod p := (1 - s) / 2
  have hα2 : α ^ 2 = α + 1 := by
    dsimp only [α]
    field_simp [h2_ne]
    linear_combination hs2
  have hβ2 : β ^ 2 = β + 1 := by
    dsimp only [β]
    field_simp [h2_ne]
    linear_combination hs2
  have hαβ : α * β = -1 := by
    dsimp only [α, β]
    field_simp [h2_ne]
    linear_combination -hs2
  -- Binet's formula in ZMod p: s * F_n = α^n - β^n
  have hbinet : ∀ n : ℕ, s * (Nat.fib n : ZMod p) = α ^ n - β ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => simp
      | 1 =>
        simp only [Nat.fib_one, Nat.cast_one, mul_one, pow_one, α, β]
        field_simp [h2_ne]
        ring
      | n + 2 =>
        rw [Nat.fib_add_two, Nat.cast_add, mul_add, ih n (by omega), ih (n + 1) (by omega)]
        rw [pow_add α n 2, pow_add β n 2, hα2, hβ2]
        ring
  -- Show F_{(p-1)/2} = 0 in ZMod p.
  let h := (p - 1) / 2
  have hh_eq : 2 * h = p - 1 := by dsimp only [h]; omega
  have hh_even : Even h := ⟨(p - 1) / 4, by dsimp only [h]; omega⟩
  have hh_pos : 0 < h := by dsimp only [h]; omega
  have hα_ne : α ≠ 0 := fun h0 => by rw [h0, zero_mul] at hαβ; exact one_ne_zero (neg_eq_zero.mp hαβ.symm)
  have hβ_ne : β ≠ 0 := fun h0 => by rw [h0, mul_zero] at hαβ; exact one_ne_zero (neg_eq_zero.mp hαβ.symm)
  have hα_sq : (α ^ h) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm h 2, hh_eq]
    exact ZMod.pow_card_sub_one_eq_one hα_ne
  have hβ_sq : (β ^ h) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm h 2, hh_eq]
    exact ZMod.pow_card_sub_one_eq_one hβ_ne
  have hprod_h : α ^ h * β ^ h = 1 := by
    rw [← mul_pow, hαβ, hh_even.neg_one_pow]
  have hαβ_eq : α ^ h = β ^ h := by
    rcases sq_eq_one_iff.mp hα_sq with h1 | h1 <;> rcases sq_eq_one_iff.mp hβ_sq with h2 | h2
    · rw [h1, h2]
    · rw [h1, h2, one_mul] at hprod_h
      have h20 : (2 : ZMod p) = 0 := by linear_combination -hprod_h
      exact absurd h20 h2_ne
    · rw [h1, h2, mul_one] at hprod_h
      have h20 : (2 : ZMod p) = 0 := by linear_combination -hprod_h
      exact absurd h20 h2_ne
    · rw [h1, h2]
  have hfib_h : p ∣ Nat.fib h := by
    have hz : s * (Nat.fib h : ZMod p) = 0 := by rw [hbinet h, hαβ_eq, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ p).mp ((mul_eq_zero.mp hz).resolve_left hs_ne)
  obtain ⟨_, hrho_iff⟩ := fib_dvd_iff_rho_dvd hp
  have hdvd_h : sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k} ∣ h := (hrho_iff h).mp hfib_h
  intro hmod0
  have h4dvd : 4 ∣ h := (Nat.dvd_of_mod_eq_zero hmod0).trans hdvd_h
  have : h % 4 = 2 := by dsimp only [h]; omega
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a001176.main := by
  classical
  intro h1 h2 h3
  -- Helper: fibZeros p = 1 <-> rho p % 4 = 2, fibZeros p = 4 <-> Odd (rho p), fibZeros p = 2 <-> rho p % 4 = 0
  have hchar : ∀ {p : ℕ}, p.Prime → p ≠ 2 →
      let rho := sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}
      (OMA.S_oeis_a001176.fibZeros p = 1 ↔ rho % 4 = 2) ∧
      (OMA.S_oeis_a001176.fibZeros p = 2 ↔ rho % 4 = 0) ∧
      (OMA.S_oeis_a001176.fibZeros p = 4 ↔ Odd rho) := by
    intro p hp hp2
    obtain ⟨h4, h1', h2'⟩ := vinson_fibZeros hp hp2
    set rho := sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}
    have hcases : Odd rho ∨ rho % 4 = 2 ∨ rho % 4 = 0 := by
      rcases Nat.even_or_odd rho with ⟨k, hk⟩ | ho
      · by_cases h4k : rho % 4 = 0
        · exact Or.inr (Or.inr h4k)
        · exact Or.inr (Or.inl (by omega))
      · exact Or.inl ho
    refine ⟨⟨fun hv => ?_, h1'⟩, ⟨fun hv => ?_, h2'⟩, ⟨fun hv => ?_, h4⟩⟩
    · rcases hcases with ho | hm2 | hm0
      · rw [h4 ho] at hv; omega
      · exact hm2
      · rw [h2' hm0] at hv; omega
    · rcases hcases with ho | hm2 | hm0
      · rw [h4 ho] at hv; omega
      · rw [h1' hm2] at hv; omega
      · exact hm0
    · rcases hcases with ho | hm2 | hm0
      · exact ho
      · rw [h1' hm2] at hv; omega
      · rw [h2' hm0] at hv; omega
  -- 1. densityMod40 1 9 1 -> 1/6
  have hd19_1 : Tendsto (OMA.S_oeis_a001176.densityMod40 1 9 1) atTop (𝓝 (1 / 6)) := by
    refine h1.congr fun x => ?_
    unfold OMA.S_oeis_a001176.densityMod40 OMA.S_oeis_a001176.primesMod40
    congr 3
    apply Finset.filter_congr
    intro p hp
    obtain ⟨_, hpr, hmod⟩ := Finset.mem_filter.mp hp
    exact (hchar hpr (by omega)).1.symm
  -- 2. densityMod40 1 9 4 -> 1/6
  have hd19_4 : Tendsto (OMA.S_oeis_a001176.densityMod40 1 9 4) atTop (𝓝 (1 / 6)) := by
    refine h2.congr fun x => ?_
    unfold OMA.S_oeis_a001176.densityMod40 OMA.S_oeis_a001176.primesMod40
    congr 3
    apply Finset.filter_congr
    intro p hp
    obtain ⟨_, hpr, hmod⟩ := Finset.mem_filter.mp hp
    exact (hchar hpr (by omega)).2.2.symm
  -- 3. densityMod40 1 9 2 -> 2/3 (from 1 - 1/6 - 1/6 = 2/3)
  have hd19_2 : Tendsto (OMA.S_oeis_a001176.densityMod40 1 9 2) atTop (𝓝 (2 / 3)) := by
    have hsum_tend : Tendsto (fun x : ℕ =>
        1 - OMA.S_oeis_a001176.densityMod40 1 9 1 x - OMA.S_oeis_a001176.densityMod40 1 9 4 x)
        atTop (𝓝 (1 - 1 / 6 - 1 / 6 : ℝ)) :=
      (tendsto_const_nhds.sub hd19_1).sub hd19_4
    rw [show (1 - 1 / 6 - 1 / 6 : ℝ) = 2 / 3 by norm_num] at hsum_tend
    refine hsum_tend.congr' ?_
    filter_upwards [eventually_ge_atTop 42] with x hx
    have hne : (OMA.S_oeis_a001176.primesMod40 1 9 x).Nonempty :=
      ⟨41, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide, Or.inl (by decide)⟩⟩
    have hpos : ((OMA.S_oeis_a001176.primesMod40 1 9 x).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
    set S := OMA.S_oeis_a001176.primesMod40 1 9 x
    have hpart : (S.filter (fun p => OMA.S_oeis_a001176.fibZeros p = 1)).card +
        (S.filter (fun p => OMA.S_oeis_a001176.fibZeros p = 2)).card +
        (S.filter (fun p => OMA.S_oeis_a001176.fibZeros p = 4)).card = S.card := by
      have hd12 : Disjoint (S.filter (fun p => OMA.S_oeis_a001176.fibZeros p = 1))
          (S.filter (fun p => OMA.S_oeis_a001176.fibZeros p = 2)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hd124 : Disjoint (S.filter (fun p => OMA.S_oeis_a001176.fibZeros p = 1) ∪
          S.filter (fun p => OMA.S_oeis_a001176.fibZeros p = 2))
          (S.filter (fun p => OMA.S_oeis_a001176.fibZeros p = 4)) := by
        rw [Finset.disjoint_union_left]
        exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h4 => by omega,
          Finset.disjoint_filter.mpr fun _ _ h2 h4 => by omega⟩
      rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd124]
      congr 1
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
      · intro hp
        obtain ⟨_, hpr, hmod⟩ := Finset.mem_filter.mp hp
        obtain ⟨h4, h1', h2'⟩ := vinson_fibZeros hpr (by omega)
        set rho := sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}
        rcases Nat.even_or_odd rho with ⟨k, hk⟩ | ho
        · by_cases h4k : rho % 4 = 0
          · exact Or.inl (Or.inr ⟨hp, h2' h4k⟩)
          · exact Or.inl (Or.inl ⟨hp, h1' (by omega)⟩)
        · exact Or.inr ⟨hp, h4 ho⟩
    unfold OMA.S_oeis_a001176.densityMod40
    have hpartR : ((S.filter (fun p => OMA.S_oeis_a001176.fibZeros p = 1)).card : ℝ) +
        ((S.filter (fun p => OMA.S_oeis_a001176.fibZeros p = 2)).card : ℝ) +
        ((S.filter (fun p => OMA.S_oeis_a001176.fibZeros p = 4)).card : ℝ) = (S.card : ℝ) := by
      exact_mod_cast hpart
    field_simp [hpos]
    linarith
  -- 4. densityMod40 21 29 4 -> 1/2
  have hd2129_4 : Tendsto (OMA.S_oeis_a001176.densityMod40 21 29 4) atTop (𝓝 (1 / 2)) := by
    refine h3.congr fun x => ?_
    unfold OMA.S_oeis_a001176.densityMod40 OMA.S_oeis_a001176.primesMod40
    congr 3
    apply Finset.filter_congr
    intro p hp
    obtain ⟨_, hpr, hmod⟩ := Finset.mem_filter.mp hp
    exact (hchar hpr (by omega)).2.2.symm
  -- 5. densityMod40 21 29 1 -> 1/2 (from 1 - 1/2 = 1/2 since fibZeros p in {1, 4})
  have hd2129_1 : Tendsto (OMA.S_oeis_a001176.densityMod40 21 29 1) atTop (𝓝 (1 / 2)) := by
    have hsum_tend : Tendsto (fun x : ℕ => 1 - OMA.S_oeis_a001176.densityMod40 21 29 4 x)
        atTop (𝓝 (1 - 1 / 2 : ℝ)) := tendsto_const_nhds.sub hd2129_4
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hsum_tend
    refine hsum_tend.congr' ?_
    filter_upwards [eventually_ge_atTop 30] with x hx
    have hne : (OMA.S_oeis_a001176.primesMod40 21 29 x).Nonempty :=
      ⟨29, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide, Or.inr (by decide)⟩⟩
    have hpos : ((OMA.S_oeis_a001176.primesMod40 21 29 x).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
    set S := OMA.S_oeis_a001176.primesMod40 21 29 x
    have hpart : (S.filter (fun p => OMA.S_oeis_a001176.fibZeros p = 1)).card +
        (S.filter (fun p => OMA.S_oeis_a001176.fibZeros p = 4)).card = S.card := by
      have hd14 : Disjoint (S.filter (fun p => OMA.S_oeis_a001176.fibZeros p = 1))
          (S.filter (fun p => OMA.S_oeis_a001176.fibZeros p = 4)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h4 => by omega
      rw [← Finset.card_union_of_disjoint hd14]
      congr 1
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp
        obtain ⟨_, hpr, hmod⟩ := Finset.mem_filter.mp hp
        obtain ⟨h4, h1', _⟩ := vinson_fibZeros hpr (by omega)
        have hnot0 := not_four_dvd_rho_mod40 hpr hmod
        set rho := sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}
        rcases Nat.even_or_odd rho with ⟨k, hk⟩ | ho
        · exact Or.inl ⟨hp, h1' (by omega)⟩
        · exact Or.inr ⟨hp, h4 ho⟩
    unfold OMA.S_oeis_a001176.densityMod40
    have hpartR : ((S.filter (fun p => OMA.S_oeis_a001176.fibZeros p = 1)).card : ℝ) +
        ((S.filter (fun p => OMA.S_oeis_a001176.fibZeros p = 4)).card : ℝ) = (S.card : ℝ) := by
      exact_mod_cast hpart
    field_simp [hpos]
    linarith
  exact ⟨hd19_1, hd19_2, hd19_4, hd2129_1, hd2129_4⟩

end OMA.R_oeis_a001176_R1
