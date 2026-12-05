import FormalConjectures.Millennium.PvsNP

/-!
# Track E Reduction for P ≠ NP via One-Tape MCSP[2^⌊√n⌋]

Splits `ComplexityTheory.P_ne_NP` into three explicit hypotheses while proving
the asymptotic scaling bridge `N * poly(2^⌊√log₂ N⌋) ≤ C * N^1.01`
directly inside `main`:
- `H1`: `P = NP` yields a uniform one-pass streaming algorithm for truth-table
  `MCSP[2^⌊√n⌋]` (fan-in-2 NAND circuits) with `poly(s(n))` state and
  `IsPolyTime` transitions.
- `H2`: Any such streaming algorithm simulates on a deterministic 1-way input,
  1 two-way work-tape machine in `N * poly(s(n))` steps.
- `H3`: The open lower bound that `MCSP[2^⌊√n⌋]` is not in `DTIME_1[N^1.01]`.
-/

-- Reduction ComplexityTheory.P_ne_NP.R5 of P ≠ NP (Track E: One-Tape MCSP[s])
-- Credit: @mcmorrod-web
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_ComplexityTheory_P_ne_NP_R5

private lemma nat_poly_eval_le (q : Polynomial ℕ) {x : ℕ} (hx : 1 ≤ x) :
    q.eval x ≤ q.eval 1 * x ^ q.natDegree := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  simp only [one_pow, mul_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (Polynomial.le_natDegree_of_mem_supp i hi))

-- Asymptotic scaling theorem: for every q : Polynomial ℕ there exists C : ℕ such that
-- (m + 2) * q(2^Nat.sqrt(log_2(m + 1))) <= C * (m + 2)^1.01 for all m : ℕ.
lemma polyS_scaling (q : Polynomial ℕ) :
    ∃ C : ℕ, ∀ m : ℕ,
      (((m + 2) * q.eval (2 ^ Nat.sqrt (Nat.log 2 (m + 1))) : ℕ) : ℝ) ≤
        (C : ℝ) * ((m + 2 : ℕ) : ℝ) ^ (1.01 : ℝ) := by
  set d : ℕ := q.natDegree
  set N₀ : ℕ := Nat.ceil ((100 * (d : ℝ)) ^ 2)
  set s₀ : ℕ := 2 ^ Nat.sqrt N₀
  refine ⟨max (q.eval 1) (q.eval 1 * s₀ ^ d), fun m => ?_⟩
  set n : ℕ := Nat.log 2 (m + 1)
  set s : ℕ := 2 ^ Nat.sqrt n
  have hm1 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ m + 2 by omega)
  have hm0 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by linarith
  have hs1 : 1 ≤ s := Nat.one_le_two_pow
  have hq : q.eval s ≤ q.eval 1 * s ^ d := nat_poly_eval_le q hs1
  by_cases hn : N₀ ≤ n
  · have hsq : (100 * (d : ℝ)) ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
    have hrt : 100 * (d : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le hsq
    have hmul : (100 * (d : ℝ)) * Real.sqrt n ≤ (n : ℝ) := by
      calc (100 * (d : ℝ)) * Real.sqrt n
          ≤ Real.sqrt n * Real.sqrt n :=
            mul_le_mul_of_nonneg_right hrt (Real.sqrt_nonneg _)
        _ = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
    have hexp : (d : ℝ) * Real.sqrt n ≤ (n : ℝ) * (0.01 : ℝ) := by linarith
    have hnatSqrt_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
      refine Real.le_sqrt_of_sq_le ?_
      have hle : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      have hcast : ((Nat.sqrt n * Nat.sqrt n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
      simpa [sq] using hcast
    have hs_le : (s : ℝ) ≤ (2 : ℝ) ^ Real.sqrt n := by
      have hs_eq : (s : ℝ) = (2 : ℝ) ^ (Nat.sqrt n : ℝ) := by
        simp [s, Real.rpow_natCast]
      rw [hs_eq]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hnatSqrt_le
    have hsd : ((s ^ d : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) * Real.sqrt n) := by
      push_cast
      calc (s : ℝ) ^ d
          ≤ ((2 : ℝ) ^ Real.sqrt n) ^ d :=
            pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le d
        _ = (2 : ℝ) ^ ((d : ℝ) * Real.sqrt n) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ Real.sqrt n) d,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (Real.sqrt n)]
    have h2n_le : ((2 : ℝ) ^ n) ≤ ((m + 2 : ℕ) : ℝ) := by
      have hnat : 2 ^ n ≤ m + 2 :=
        (Nat.pow_log_le_self 2 (Nat.succ_ne_zero m)).trans (by omega)
      exact_mod_cast hnat
    have hpow01 : (2 : ℝ) ^ ((d : ℝ) * Real.sqrt n) ≤ ((m + 2 : ℕ) : ℝ) ^ (0.01 : ℝ) := by
      calc (2 : ℝ) ^ ((d : ℝ) * Real.sqrt n)
          ≤ (2 : ℝ) ^ ((n : ℝ) * (0.01 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
        _ = ((2 : ℝ) ^ n) ^ (0.01 : ℝ) := by
            rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ ((m + 2 : ℕ) : ℝ) ^ (0.01 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h2n_le (by norm_num)
    have hC1 : ((q.eval 1 : ℕ) : ℝ) ≤ (max (q.eval 1) (q.eval 1 * s₀ ^ d) : ℕ) := by
      exact_mod_cast le_max_left (q.eval 1) (q.eval 1 * s₀ ^ d)
    have hm101 : ((m + 2 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) ^ (0.01 : ℝ) = ((m + 2 : ℕ) : ℝ) ^ (1.01 : ℝ) := by
      calc ((m + 2 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) ^ (0.01 : ℝ)
          = ((m + 2 : ℕ) : ℝ) ^ (1 : ℝ) * ((m + 2 : ℕ) : ℝ) ^ (0.01 : ℝ) := by rw [Real.rpow_one]
        _ = ((m + 2 : ℕ) : ℝ) ^ ((1 : ℝ) + (0.01 : ℝ)) := (Real.rpow_add hm0 _ _).symm
        _ = ((m + 2 : ℕ) : ℝ) ^ (1.01 : ℝ) := by norm_num
    calc (((m + 2) * q.eval s : ℕ) : ℝ)
        ≤ (((m + 2) * (q.eval 1 * s ^ d) : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_left (m + 2) hq
      _ = ((m + 2 : ℕ) : ℝ) * (((q.eval 1 : ℕ) : ℝ) * ((s ^ d : ℕ) : ℝ)) := by push_cast; ring
      _ ≤ ((m + 2 : ℕ) : ℝ) * (((q.eval 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((d : ℝ) * Real.sqrt n)) := by
          gcongr
      _ ≤ ((m + 2 : ℕ) : ℝ) * (((q.eval 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) ^ (0.01 : ℝ)) := by
          gcongr
      _ = ((q.eval 1 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) ^ (0.01 : ℝ)) := by
          ring
      _ = ((q.eval 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) ^ (1.01 : ℝ) := by
          rw [hm101]
      _ ≤ ((max (q.eval 1) (q.eval 1 * s₀ ^ d) : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) ^ (1.01 : ℝ) := by
          gcongr
  · have hn_le : n ≤ N₀ := Nat.le_of_not_ge hn
    have hs_le_s0 : s ≤ s₀ :=
      Nat.pow_le_pow_right (by norm_num) (Nat.sqrt_le_sqrt hn_le)
    have hq_le : q.eval s ≤ q.eval 1 * s₀ ^ d :=
      hq.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs_le_s0 d))
    have hC2 : ((q.eval 1 * s₀ ^ d : ℕ) : ℝ) ≤ ((max (q.eval 1) (q.eval 1 * s₀ ^ d) : ℕ) : ℝ) := by
      exact_mod_cast le_max_right (q.eval 1) (q.eval 1 * s₀ ^ d)
    have hm_le : ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ (1.01 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one ((m + 2 : ℕ) : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
    calc (((m + 2) * q.eval s : ℕ) : ℝ)
        ≤ (((m + 2) * (q.eval 1 * s₀ ^ d) : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_left (m + 2) hq_le
      _ = ((q.eval 1 * s₀ ^ d : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((max (q.eval 1) (q.eval 1 * s₀ ^ d) : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) ^ (1.01 : ℝ) := by
          gcongr

-- H1: Under P = NP, truth-table MCSP[2^Nat.sqrt(n)] (fan-in-2 NAND circuits)
-- admits a uniform one-pass streaming algorithm with poly(s(n)) state and IsPolyTime updates.
def H1 : Prop :=
  let isMCSP : List Bool → Prop := fun tt =>
    ∃ n : ℕ, tt.length = 2 ^ n ∧ ∃ (g : List (ℕ × ℕ)) (o : ℕ),
      g.length ≤ 2 ^ Nat.sqrt n ∧ ∀ j < 2 ^ n,
        tt.getD j false = (g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)])
          (false :: true :: List.ofFn fun k : Fin n => Nat.testBit j k.val)).getD o false
  let hasStream : Prop :=
    ∃ (init : ℕ → List Bool) (step : ℕ × List Bool × Bool → List Bool)
      (acc : ℕ × List Bool → Bool) (p : Polynomial ℕ),
      ComplexityTheory.IsPolyTime init ∧ ComplexityTheory.IsPolyTime step ∧
      ComplexityTheory.IsPolyTime acc ∧
      (∀ (n : ℕ) (tt : List Bool), tt.length ≤ 2 ^ n →
        (tt.foldl (fun q b => step (n, q, b)) (init n)).length ≤
          p.eval (2 ^ Nat.sqrt n)) ∧
      (∀ (n : ℕ) (tt : List Bool), tt.length = 2 ^ n →
        (acc (n, tt.foldl (fun q b => step (n, q, b)) (init n)) = true ↔ isMCSP tt))
  ComplexityTheory.P = ComplexityTheory.NP → hasStream

-- H2 (streaming to one-tape simulation): Uniform poly(s(n))-state/update streaming
-- simulates on a deterministic 1-way input, 1 two-way work-tape machine in N * poly(s(n)) steps.
def H2 : Prop :=
  let isMCSP : List Bool → Prop := fun tt =>
    ∃ n : ℕ, tt.length = 2 ^ n ∧ ∃ (g : List (ℕ × ℕ)) (o : ℕ),
      g.length ≤ 2 ^ Nat.sqrt n ∧ ∀ j < 2 ^ n,
        tt.getD j false = (g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)])
          (false :: true :: List.ofFn fun k : Fin n => Nat.testBit j k.val)).getD o false
  let hasStream : Prop :=
    ∃ (init : ℕ → List Bool) (step : ℕ × List Bool × Bool → List Bool)
      (acc : ℕ × List Bool → Bool) (p : Polynomial ℕ),
      ComplexityTheory.IsPolyTime init ∧ ComplexityTheory.IsPolyTime step ∧
      ComplexityTheory.IsPolyTime acc ∧
      (∀ (n : ℕ) (tt : List Bool), tt.length ≤ 2 ^ n →
        (tt.foldl (fun q b => step (n, q, b)) (init n)).length ≤
          p.eval (2 ^ Nat.sqrt n)) ∧
      (∀ (n : ℕ) (tt : List Bool), tt.length = 2 ^ n →
        (acc (n, tt.foldl (fun q b => step (n, q, b)) (init n)) = true ↔ isMCSP tt))
  let inDTIME1PolyS : Prop :=
    ∃ (Q A : ℕ) (q : Polynomial ℕ) (hQ : 0 < Q) (hA : 0 < A)
      (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3)),
      ∀ tt : List Bool,
        let f : Sum Bool (Fin Q × ℕ × (ℤ → Fin A) × ℤ) →
            Sum Bool (Fin Q × ℕ × (ℤ → Fin A) × ℤ) := fun
          | Sum.inl b => Sum.inl b
          | Sum.inr (st, i, t, h) => match δ st tt[i]? (t h) with
            | Sum.inl b => Sum.inl b
            | Sum.inr (st', a, s, d) =>
              Sum.inr (st', if a then i + 1 else i, Function.update t h s, h + (d.val : ℤ) - 1)
        ∃ (T : ℕ) (b : Bool),
          T ≤ (tt.length + 2) * q.eval (2 ^ Nat.sqrt (Nat.log 2 (tt.length + 1))) ∧
          f^[T] (Sum.inr (⟨0, hQ⟩, 0, fun _ => ⟨0, hA⟩, 0)) = Sum.inl b ∧
          (b = true ↔ isMCSP tt)
  hasStream → inDTIME1PolyS

-- H3 (open lower bound): MCSP[2^Nat.sqrt(n)] is not decidable in DTIME_1[N^1.01]
-- by any deterministic 1-way input, 1 two-way work-tape machine.
def H3 : Prop :=
  let isMCSP : List Bool → Prop := fun tt =>
    ∃ n : ℕ, tt.length = 2 ^ n ∧ ∃ (g : List (ℕ × ℕ)) (o : ℕ),
      g.length ≤ 2 ^ Nat.sqrt n ∧ ∀ j < 2 ^ n,
        tt.getD j false = (g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)])
          (false :: true :: List.ofFn fun k : Fin n => Nat.testBit j k.val)).getD o false
  let inDTIME1 : Prop :=
    ∃ (Q A C : ℕ) (hQ : 0 < Q) (hA : 0 < A)
      (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3)),
      ∀ tt : List Bool,
        let f : Sum Bool (Fin Q × ℕ × (ℤ → Fin A) × ℤ) →
            Sum Bool (Fin Q × ℕ × (ℤ → Fin A) × ℤ) := fun
          | Sum.inl b => Sum.inl b
          | Sum.inr (st, i, t, h) => match δ st tt[i]? (t h) with
            | Sum.inl b => Sum.inl b
            | Sum.inr (st', a, s, d) =>
              Sum.inr (st', if a then i + 1 else i, Function.update t h s, h + (d.val : ℤ) - 1)
        ∃ (T : ℕ) (b : Bool),
          (T : ℝ) ≤ (C : ℝ) * ((tt.length + 2 : ℕ) : ℝ) ^ (1.01 : ℝ) ∧
          f^[T] (Sum.inr (⟨0, hQ⟩, 0, fun _ => ⟨0, hA⟩, 0)) = Sum.inl b ∧
          (b = true ↔ isMCSP tt)
  ¬ inDTIME1

theorem main : H1 → H2 → H3 → type_of% @ComplexityTheory.P_ne_NP := by
  intro h1 h2 h3 hEq
  rcases h2 (h1 hEq) with ⟨Q, A, q, hQ, hA, δ, hrun⟩
  rcases polyS_scaling q with ⟨C, hC⟩
  refine h3 ⟨Q, A, C, hQ, hA, δ, fun tt => ?_⟩
  rcases hrun tt with ⟨T, b, hT, hhalt, hcorr⟩
  exact ⟨T, b, (Nat.cast_le.2 hT).trans (hC tt.length), hhalt, hcorr⟩

end OMA.R_ComplexityTheory_P_ne_NP_R5
