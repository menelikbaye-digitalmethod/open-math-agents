import OMAStatements.S_mo_269134
import Mathlib

/-!
MathOverflow 269134: there is an irreducible easily computable sequence of composite numbers.

1. Special indices. Let `N_u = 2^(6·2^u) + 1` for `u ≥ 0`. With `x = 2^(2·2^u)` this is `x^3 + 1`,
   so `N_u` is composite. For `u < w` we have `N_w = 2` modulo `N_u`, and `N_u` is odd; hence a
   number greater than 1 divides at most one of the `N_u`. Moreover `N_w^2 < 2 N_u` for `w < u`.

2. The sequence. `a_n = n` if `n` is one of the `N_u`, and `a_n = 33 (k + 11)` otherwise, where
   `0 ≤ k < 16` is the state of `n`. Write `n = 2^T + y` with `0 ≤ y < 2^T`, let `s` be the integer
   part of `log_2 y`, and let `z_T` be 1 if `T + 1 = 6·2^v` for some `v`, and 0 otherwise. If `y = 0`
   the state is `z_T + 8`. If `y ≥ 1` the state is `g + 2h + 4e`, where `e` is 1 if `y` is a power
   of 2 and 0 otherwise, `g = z_{T - (s+1)/2}` if `s` is odd and 0 otherwise, `h = z_{T - 1 - s/2}`
   if `s` is even and 0 otherwise. (So a mark that starts in the row `T` moves by two dyadic
   intervals in each row and reaches the end of the row `2T`; this gives `z_{2T+1} = z_T`.)

3. The sequence is easily computable. The state of `n` is a function of the parity of `n` and of the
   states of `n - 1` and of the integer part of `n/2`, for `n` different from 1 and 32. A state can
   be read off from the term: it is `a_n + 5` modulo 16, also for the special `n`, because
   `N_u = 1` modulo 16 and the state there is 6. And `n` is special if and only if `n` is odd,
   `n - 1` is a power of 2 and `g = 1` at `(n-1)/2`. The algorithm is `prog`; see `a_spec`.

4. Bounded-step algorithms at the special indices (`main_ind`). Let `b` be a sequence of which the
   terms at the indices that are not special are bounded. Let `U` be an infinite set of `u`, and
   suppose that for `u` in `U` the registers of an algorithm, run with the index `N_u` and the history
   of `b`, are values at `N_u` of fixed polynomials with rational coefficients. Then there are an
   infinite subset of `U` and a polynomial `f` such that for all `u` in the subset the output is
   `f(N_u)`. Induction over the algorithm. Sums, differences and products are clear. For division and
   remainder divide the polynomials with remainder; the quotient has a bounded denominator, and the
   rest of the integer division is bounded, so it is constant on an infinite subset (`poly_div`). If
   the term with index `c(N_u)` is read and the index is not special, the value is bounded and hence
   constant on an infinite subset. If the index is special, that is `N_w` with `w < u`, then
   `c(N_u)^2 < 2 N_u`, so `c` is constant and so is the value. At a branch one of the two cases occurs
   for infinitely many `u`.

5. Irreducibility (`not_reducible`). Let `b` be easily computable with `b_n ∣ a_n` for all `n`, and
   suppose that `b_n` is 1 or `a_n` only for finitely many `n`. At the indices that are not special
   `b_n ≤ a_n ≤ 900`. By 4 there are infinitely many `u` with `b(N_u) = f(N_u)` for a polynomial `f`,
   and (dividing again) with `N_u / b(N_u) = q(N_u)` for a polynomial `q`. Hence `q f = X`, so `f` or
   `q` is a constant, and a number greater than 1 divides infinitely many `N_u`. This contradicts 1.

Credit: the Lean proof is by yohann-bearzi (Claude Opus 5.5 in Claude Code).
-/

namespace M2.p269134

open Polynomial Filter OMA.S_mo_269134

/-! ### Infinite sets of indices -/

lemma pigeon {U : Set ℕ} (hU : U.Infinite) (c : ℕ → ℤ) (B : ℤ) (hc : ∀ u ∈ U, |c u| ≤ B) :
    ∃ v : ℤ, {u | u ∈ U ∧ c u = v}.Infinite := by
  by_contra h
  have h' : ∀ v : ℤ, {u | u ∈ U ∧ c u = v}.Finite := fun v =>
    Set.not_infinite.1 (not_exists.1 h v)
  apply hU
  have hsub : U ⊆ ⋃ v ∈ ((Finset.Icc (-B) B : Finset ℤ) : Set ℤ), {u | u ∈ U ∧ c u = v} := by
    intro u hu
    rw [Set.mem_iUnion₂]
    refine ⟨c u, ?_, hu, rfl⟩
    rw [Finset.mem_coe, Finset.mem_Icc]
    exact abs_le.1 (hc u hu)
  exact (Set.Finite.biUnion (Finset.finite_toSet _) (fun v _ => h' v)).subset hsub

lemma split {U : Set ℕ} (hU : U.Infinite) (p : ℕ → Prop) :
    {u | u ∈ U ∧ p u}.Infinite ∨ {u | u ∈ U ∧ ¬ p u}.Infinite := by
  by_contra h
  rw [not_or] at h
  apply hU
  refine ((Set.not_infinite.1 h.1).union (Set.not_infinite.1 h.2)).subset ?_
  intro u hu
  by_cases hp : p u
  · exact Or.inl ⟨hu, hp⟩
  · exact Or.inr ⟨hu, hp⟩

lemma tail {U : Set ℕ} (hU : U.Infinite) (M : ℕ) : {u | u ∈ U ∧ M ≤ u}.Infinite := by
  rcases split hU (fun u => M ≤ u) with h | h
  · exact h
  · exfalso
    apply h
    refine (Set.finite_lt_nat M).subset ?_
    intro u hu
    exact not_le.1 hu.2

/-! ### The special indices -/

def x (u : ℕ) : ℕ := 2 ^ (6 * 2 ^ u)

def N (u : ℕ) : ℕ := x u + 1

lemma x_succ (u : ℕ) : x (u + 1) = x u ^ 2 := by
  unfold x
  rw [← pow_mul]
  congr 1
  ring

lemma x_ge (u : ℕ) : 64 ≤ x u := by
  unfold x
  have h : 6 ≤ 6 * 2 ^ u := by
    have := Nat.one_le_two_pow (n := u)
    omega
  calc 64 = 2 ^ 6 := by norm_num
    _ ≤ 2 ^ (6 * 2 ^ u) := Nat.pow_le_pow_right (by norm_num) h

lemma x_strictMono : StrictMono x := by
  apply strictMono_nat_of_lt_succ
  intro u
  rw [x_succ]
  have := x_ge u
  nlinarith

lemma N_strictMono : StrictMono N := fun _ _ h => Nat.succ_lt_succ (x_strictMono h)

lemma N_injective : Function.Injective N := N_strictMono.injective

lemma N_sq_lt {w u : ℕ} (h : w < u) : N w ^ 2 < 2 * N u := by
  have h1 : x (w + 1) ≤ x u := x_strictMono.monotone h
  rw [x_succ] at h1
  have h2 := x_ge w
  unfold N
  nlinarith

lemma N_tendsto : Tendsto (fun u => ((N u : ℕ) : ℚ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp N_strictMono.tendsto_atTop

lemma N_dvd {u w : ℕ} (h : u < w) : (N u : ℤ) ∣ (N w : ℤ) - 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  have hx : ∀ k, x (u + k + 1) = (x u ^ 2) ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_one]; exact x_succ u
    | succ k ih =>
      have : x (u + (k + 1) + 1) = x (u + k + 1) ^ 2 := x_succ (u + k + 1)
      rw [this, ih, ← pow_mul, pow_succ (2 : ℕ) k]
  have h1 : (N (u + k + 1) : ℤ) - 2 = ((x u : ℤ) ^ 2) ^ (2 ^ k) - 1 := by
    unfold N
    rw [hx k]
    push_cast
    ring
  rw [h1]
  have h2 : ((x u : ℤ) ^ 2 - 1) ∣ ((x u : ℤ) ^ 2) ^ (2 ^ k) - 1 := by
    have := sub_dvd_pow_sub_pow ((x u : ℤ) ^ 2) 1 (2 ^ k)
    rwa [one_pow] at this
  refine dvd_trans ?_ h2
  refine ⟨(x u : ℤ) - 1, ?_⟩
  unfold N
  push_cast
  ring

lemma N_odd (u : ℕ) : N u % 2 = 1 := by
  have h : 2 ∣ x u := by
    unfold x
    refine dvd_pow_self 2 ?_
    have := Nat.one_le_two_pow (n := u)
    omega
  unfold N
  omega

/-- A number that divides two special numbers is 1. -/
lemma common_divisor {u w c : ℕ} (h : u < w) (h1 : c ∣ N u) (h2 : c ∣ N w) : c = 1 := by
  have h3 : (c : ℤ) ∣ 2 := by
    have e1 : (c : ℤ) ∣ (N w : ℤ) - 2 := dvd_trans (Int.natCast_dvd_natCast.2 h1) (N_dvd h)
    have e2 : (c : ℤ) ∣ (N w : ℤ) := Int.natCast_dvd_natCast.2 h2
    have := dvd_sub e2 e1
    simpa using this
  have h4 : c ∣ 2 := by exact_mod_cast h3
  have h5 : c ≤ 2 := Nat.le_of_dvd (by norm_num) h4
  have h6 := N_odd u
  interval_cases c
  · rw [zero_dvd_iff] at h1
    omega
  · rfl
  · omega

/-! ### Polynomials at the special indices -/

lemma eventually_le (f g : ℚ[X]) (h : f.degree < g.degree) :
    ∃ M, ∀ u, M ≤ u → g.eval ((N u : ℕ) : ℚ) ≠ 0 ∧
      |f.eval ((N u : ℕ) : ℚ)| ≤ |g.eval ((N u : ℕ) : ℚ)| := by
  have hg : g ≠ 0 := by
    rintro rfl
    simp at h
  have h1 := (Polynomial.div_tendsto_atTop_zero_of_degree_lt f g h).comp N_tendsto
  have h2 : ∀ᶠ u : ℕ in atTop, g.eval ((N u : ℕ) : ℚ) ≠ 0 :=
    N_tendsto.eventually (Polynomial.eventually_atTop_not_isRoot g hg)
  have h3 : ∀ᶠ u : ℕ in atTop,
      |f.eval ((N u : ℕ) : ℚ) / g.eval ((N u : ℕ) : ℚ)| < 1 := by
    have := (Metric.tendsto_nhds.1 h1) 1 one_pos
    filter_upwards [this] with u hu
    have e : dist (f.eval ((N u : ℕ) : ℚ) / g.eval ((N u : ℕ) : ℚ)) 0 < 1 := hu
    rw [Rat.dist_eq] at e
    have e' : |((f.eval ((N u : ℕ) : ℚ) / g.eval ((N u : ℕ) : ℚ) : ℚ) : ℝ) - ((0 : ℚ) : ℝ)| < 1 := e
    rw [Rat.cast_zero, sub_zero] at e'
    exact_mod_cast e'
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h2.and h3)
  refine ⟨M, fun u hu => ⟨(hM u hu).1, ?_⟩⟩
  have e1 := (hM u hu).1
  have e2 := (hM u hu).2
  rw [abs_div, div_lt_one (abs_pos.2 e1)] at e2
  exact e2.le

lemma exists_den (Q : ℚ[X]) :
    ∃ D : ℕ, 0 < D ∧ ∀ n : ℤ, ∃ k : ℤ, (D : ℚ) * Q.eval (n : ℚ) = k := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨D1, h1, hD1⟩ := hp
    obtain ⟨D2, h2, hD2⟩ := hq
    refine ⟨D1 * D2, Nat.mul_pos h1 h2, fun n => ?_⟩
    obtain ⟨k1, hk1⟩ := hD1 n
    obtain ⟨k2, hk2⟩ := hD2 n
    refine ⟨D2 * k1 + D1 * k2, ?_⟩
    rw [eval_add]
    push_cast
    rw [← hk1, ← hk2]
    ring
  | monomial i c =>
    refine ⟨c.den, c.den_pos, fun n => ⟨c.num * n ^ i, ?_⟩⟩
    rw [eval_monomial]
    push_cast
    rw [← mul_assoc, mul_comm ((c.den : ℕ) : ℚ) c, Rat.mul_den_eq_num]

lemma abs_ediv_le {ρ y : ℤ} (h : |ρ| ≤ 2 * |y|) : |ρ / y| ≤ 3 := by
  by_cases hy : y = 0
  · subst hy
    simp
  · have h1 := Int.emod_nonneg ρ hy
    have h2 := Int.emod_lt_abs ρ hy
    have h3 : y * (ρ / y) = ρ - ρ % y := by
      have := Int.mul_ediv_add_emod ρ y
      linarith
    have h4 : |y| * |ρ / y| ≤ |y| * 3 := by
      rw [← abs_mul, h3]
      calc |ρ - ρ % y| ≤ |ρ| + |ρ % y| := abs_sub _ _
        _ ≤ 2 * |y| + |y| := by
          rw [abs_of_nonneg h1]
          linarith
        _ = |y| * 3 := by ring
    exact le_of_mul_le_mul_left h4 (abs_pos.2 hy)

/-- Integer division of two values of polynomials is again a polynomial on an infinite set. -/
lemma poly_div {U : Set ℕ} (hU : U.Infinite) (f g : ℚ[X]) (v w : ℕ → ℤ)
    (hv : ∀ u ∈ U, (v u : ℚ) = f.eval ((N u : ℕ) : ℚ))
    (hw : ∀ u ∈ U, (w u : ℚ) = g.eval ((N u : ℕ) : ℚ)) :
    ∃ U' ⊆ U, U'.Infinite ∧ ∃ q : ℚ[X], ∀ u ∈ U',
      ((v u / w u : ℤ) : ℚ) = q.eval ((N u : ℕ) : ℚ) := by
  by_cases hg : g = 0
  · refine ⟨U, subset_rfl, hU, 0, fun u hu => ?_⟩
    have h1 : w u = 0 := by
      have := hw u hu
      rw [hg, eval_zero] at this
      exact_mod_cast this
    rw [h1, Int.ediv_zero, eval_zero, Int.cast_zero]
  · obtain ⟨D, hD, hDk⟩ := exists_den (f / g)
    have hD' : (0 : ℚ) < D := by exact_mod_cast hD
    choose k hk using fun u : ℕ => hDk (N u : ℤ)
    obtain ⟨M, hM⟩ := eventually_le (f % g) g (Polynomial.degree_mod_lt f hg)
    have hU1 := tail hU M
    obtain ⟨c, hc⟩ := pigeon hU1 (fun u => k u % D) D (fun u _ => by
      have h1 := Int.emod_nonneg (k u) (show (D : ℤ) ≠ 0 by omega)
      have h2 := Int.emod_lt_of_pos (k u) (show (0 : ℤ) < D by omega)
      rw [abs_of_nonneg h1]
      exact h2.le)
    set U2 : Set ℕ := {u | u ∈ {u | u ∈ U ∧ M ≤ u} ∧ k u % D = c} with hU2
    have hc0 : ∀ u ∈ U2, 0 ≤ c ∧ c < D := by
      intro u hu
      rw [← hu.2]
      exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    -- the remaining quotient is bounded
    have hρ : ∀ u ∈ U2, |v u - w u * (k u / D)| ≤ 2 * |w u| := by
      intro u hu
      have e1 := hv u hu.1.1
      have e2 := hw u hu.1.1
      have e3 := (hM u hu.1.2).2
      have e4 : (D : ℚ) * (f / g).eval ((N u : ℕ) : ℚ) = k u := by
        have := hk u
        push_cast at this
        exact this
      have e5 : (k u : ℚ) = D * ((k u / D : ℤ) : ℚ) + c := by
        have := Int.mul_ediv_add_emod (k u) D
        rw [hu.2] at this
        exact_mod_cast this.symm
      have e6 : f.eval ((N u : ℕ) : ℚ) = g.eval ((N u : ℕ) : ℚ) * (f / g).eval ((N u : ℕ) : ℚ)
          + (f % g).eval ((N u : ℕ) : ℚ) := by
        have := congrArg (fun p : ℚ[X] => p.eval ((N u : ℕ) : ℚ)) (EuclideanDomain.div_add_mod f g)
        simp only [eval_add, eval_mul] at this
        exact this.symm
      obtain ⟨hc1, hc2⟩ := hc0 u hu
      have hc1' : (0 : ℚ) ≤ c := by exact_mod_cast hc1
      have hc2' : (c : ℚ) ≤ D := by exact_mod_cast hc2.le
      have e7 : ((v u - w u * (k u / D) : ℤ) : ℚ)
          = (w u : ℚ) * (c / D) + (f % g).eval ((N u : ℕ) : ℚ) := by
        have e8 : (f / g).eval ((N u : ℕ) : ℚ) = ((k u / D : ℤ) : ℚ) + c / D := by
          have : (f / g).eval ((N u : ℕ) : ℚ) = (k u : ℚ) / D := by
            rw [← e4]
            field_simp
          rw [this, e5]
          field_simp
        rw [Int.cast_sub, Int.cast_mul, e1, e6, e8, e2]
        push_cast
        ring
      have e9 : |((v u - w u * (k u / D) : ℤ) : ℚ)| ≤ 2 * |(w u : ℚ)| := by
        rw [e7]
        calc |(w u : ℚ) * (c / D) + (f % g).eval ((N u : ℕ) : ℚ)|
            ≤ |(w u : ℚ) * (c / D)| + |(f % g).eval ((N u : ℕ) : ℚ)| := abs_add_le _ _
          _ ≤ |(w u : ℚ)| + |(w u : ℚ)| := by
            refine add_le_add ?_ (by rw [e2]; exact e3)
            rw [abs_mul]
            refine mul_le_of_le_one_right (abs_nonneg _) ?_
            rw [abs_of_nonneg (by positivity), div_le_one hD']
            exact hc2'
          _ = 2 * |(w u : ℚ)| := by ring
      exact_mod_cast e9
    obtain ⟨d, hd⟩ := pigeon hc (fun u => (v u - w u * (k u / D)) / w u) 3
      (fun u hu => abs_ediv_le (hρ u hu))
    refine ⟨{u | u ∈ U2 ∧ (v u - w u * (k u / D)) / w u = d}, fun u hu => hu.1.1.1, hd,
      f / g + C ((d : ℚ) - c / D), fun u hu => ?_⟩
    have hw0 : w u ≠ 0 := by
      intro h0
      have e2 := hw u hu.1.1.1
      rw [h0, Int.cast_zero] at e2
      exact (hM u hu.1.1.2).1 e2.symm
    have e4 : (D : ℚ) * (f / g).eval ((N u : ℕ) : ℚ) = k u := by
      have := hk u
      push_cast at this
      exact this
    have e5 : (k u : ℚ) = D * ((k u / D : ℤ) : ℚ) + c := by
      have := Int.mul_ediv_add_emod (k u) D
      rw [hu.1.2] at this
      exact_mod_cast this.symm
    have e10 : v u / w u = k u / D + d := by
      have e11 : v u = (v u - w u * (k u / D)) + w u * (k u / D) := by ring
      rw [e11, Int.add_mul_ediv_left _ _ hw0, hu.2]
      ring
    rw [e10, eval_add, eval_C]
    have e8 : (f / g).eval ((N u : ℕ) : ℚ) = ((k u / D : ℤ) : ℚ) + c / D := by
      have : (f / g).eval ((N u : ℕ) : ℚ) = (k u : ℚ) / D := by
        rw [← e4]
        field_simp
      rw [this, e5]
      field_simp
    rw [e8]
    push_cast
    ring

lemma getD_snoc (L : List ℤ) (v : ℤ) (i : ℕ) :
    (L ++ [v]).getD i 0 = if i = L.length then v else L.getD i 0 := by
  rcases lt_trichotomy i L.length with h | h | h
  · rw [List.getD_append _ _ _ _ h, if_neg h.ne]
  · rw [if_pos h, List.getD_append_right _ _ _ _ h.ge, h]
    simp
  · rw [if_neg h.ne', List.getD_eq_default _ _ h.le, List.getD_eq_default]
    simp
    omega

/-- The state of the registers: for all indices in `U` the registers are values of fixed
polynomials. -/
def Regs (U : Set ℕ) (l : ℕ) (r : ℕ → List ℤ) (F : ℕ → ℚ[X]) : Prop :=
  ∀ u ∈ U, (r u).length = l ∧ ∀ i, (((r u).getD i 0 : ℤ) : ℚ) = (F i).eval ((N u : ℕ) : ℚ)

lemma Regs.mono {U U' : Set ℕ} {l : ℕ} {r : ℕ → List ℤ} {F : ℕ → ℚ[X]} (h : Regs U l r F)
    (hU : U' ⊆ U) : Regs U' l r F := fun u hu => h u (hU hu)

lemma Regs.snoc {U : Set ℕ} {l : ℕ} {r : ℕ → List ℤ} {F : ℕ → ℚ[X]} (h : Regs U l r F)
    (v : ℕ → ℤ) (p : ℚ[X]) (hv : ∀ u ∈ U, (v u : ℚ) = p.eval ((N u : ℕ) : ℚ)) :
    Regs U (l + 1) (fun u => r u ++ [v u]) (Function.update F l p) := by
  intro u hu
  obtain ⟨h1, h2⟩ := h u hu
  refine ⟨by simp [h1], fun i => ?_⟩
  change (((r u ++ [v u]).getD i 0 : ℤ) : ℚ) = _
  rw [getD_snoc, h1]
  by_cases hi : i = l
  · rw [if_pos hi, hi, Function.update_self]
    exact hv u hu
  · rw [if_neg hi, Function.update_of_ne hi]
    exact h2 i

/-- On an infinite set of special indices the output of a bounded-step algorithm is a polynomial. -/
lemma main_ind (b : ℕ → ℕ) (B : ℕ) (hB : ∀ k, 1 ≤ k → (∀ w, k ≠ N w) → b k ≤ B) (Q : Prog) :
    ∀ (U : Set ℕ) (l : ℕ) (r : ℕ → List ℤ) (F : ℕ → ℚ[X]), U.Infinite → Regs U l r F →
      ∃ U' ⊆ U, U'.Infinite ∧ ∃ f : ℚ[X], ∀ u ∈ U',
        ((Q.eval (history b (N u)) (r u) : ℤ) : ℚ) = f.eval ((N u : ℕ) : ℚ) := by
  induction Q with
  | ret i =>
    intro U l r F hU hr
    exact ⟨U, subset_rfl, hU, F i, fun u hu => (hr u hu).2 i⟩
  | const c next ih =>
    intro U l r F hU hr
    exact ih U (l + 1) (fun u => r u ++ [c]) (Function.update F l (C (c : ℚ))) hU
      (hr.snoc (fun _ => c) (C (c : ℚ)) (fun u _ => by rw [eval_C]))
  | op o i j next ih =>
    intro U l r F hU hr
    have key : ∃ U' ⊆ U, U'.Infinite ∧ ∃ p : ℚ[X], ∀ u ∈ U',
        ((o.apply ((r u).getD i 0) ((r u).getD j 0) : ℤ) : ℚ) = p.eval ((N u : ℕ) : ℚ) := by
      cases o with
      | add =>
        refine ⟨U, subset_rfl, hU, F i + F j, fun u hu => ?_⟩
        change (((r u).getD i 0 + (r u).getD j 0 : ℤ) : ℚ) = _
        rw [eval_add, ← (hr u hu).2 i, ← (hr u hu).2 j]
        push_cast
        rfl
      | sub =>
        refine ⟨U, subset_rfl, hU, F i - F j, fun u hu => ?_⟩
        change (((r u).getD i 0 - (r u).getD j 0 : ℤ) : ℚ) = _
        rw [eval_sub, ← (hr u hu).2 i, ← (hr u hu).2 j]
        push_cast
        rfl
      | mul =>
        refine ⟨U, subset_rfl, hU, F i * F j, fun u hu => ?_⟩
        change (((r u).getD i 0 * (r u).getD j 0 : ℤ) : ℚ) = _
        rw [eval_mul, ← (hr u hu).2 i, ← (hr u hu).2 j]
        push_cast
        rfl
      | div =>
        exact poly_div hU (F i) (F j) (fun u => (r u).getD i 0) (fun u => (r u).getD j 0)
          (fun u hu => (hr u hu).2 i) (fun u hu => (hr u hu).2 j)
      | mod =>
        obtain ⟨U', hsub, hinf, q, hq⟩ := poly_div hU (F i) (F j) (fun u => (r u).getD i 0)
          (fun u => (r u).getD j 0) (fun u hu => (hr u hu).2 i) (fun u hu => (hr u hu).2 j)
        refine ⟨U', hsub, hinf, F i - F j * q, fun u hu => ?_⟩
        change (((r u).getD i 0 % (r u).getD j 0 : ℤ) : ℚ) = _
        rw [Int.emod_def, eval_sub, eval_mul, ← hq u hu, ← (hr u (hsub hu)).2 i,
          ← (hr u (hsub hu)).2 j]
        push_cast
        rfl
    obtain ⟨U1, hsub1, hinf1, p, hp⟩ := key
    obtain ⟨U2, hsub2, hinf2, f, hf⟩ := ih U1 (l + 1)
      (fun u => r u ++ [o.apply ((r u).getD i 0) ((r u).getD j 0)]) (Function.update F l p) hinf1
      ((hr.mono hsub1).snoc _ p hp)
    exact ⟨U2, hsub2.trans hsub1, hinf2, f, hf⟩
  | term i next ih =>
    intro U l r F hU hr
    have key : ∃ U' ⊆ U, U'.Infinite ∧ ∃ p : ℚ[X], ∀ u ∈ U',
        ((history b (N u) ((r u).getD i 0) : ℤ) : ℚ) = p.eval ((N u : ℕ) : ℚ) := by
      rcases split hU (fun u => 1 ≤ (r u).getD i 0 ∧ (r u).getD i 0 < (N u : ℤ)) with h1 | h1
      · rcases split h1 (fun u => ∃ w, (r u).getD i 0 = (N w : ℤ)) with h2 | h2
        · -- the address is special: it is constant
          have hdeg : (F i).natDegree = 0 := by
            by_contra hne
            have hd : (X * C 2 : ℚ[X]).degree < (F i * F i).degree := by
              have hF : F i ≠ 0 := by
                intro h0
                rw [h0, natDegree_zero] at hne
                exact hne rfl
              have hFF : F i * F i ≠ 0 := mul_ne_zero hF hF
              rw [degree_mul_C (by norm_num), degree_X, degree_eq_natDegree hFF, natDegree_mul hF hF]
              have : 1 < (F i).natDegree + (F i).natDegree := by omega
              exact_mod_cast this
            obtain ⟨M, hM⟩ := eventually_le (X * C 2) (F i * F i) hd
            obtain ⟨u, hu⟩ := (tail h2 M).nonempty
            obtain ⟨⟨⟨huU, h1u, h1u'⟩, w, hw⟩, huM⟩ := hu
            have e1 := (hM u huM).2
            have hwu : w < u := by
              have : (N w : ℤ) < N u := by rw [← hw]; exact h1u'
              exact N_strictMono.lt_iff_lt.1 (by exact_mod_cast this)
            have e2 := N_sq_lt hwu
            have e3 : (F i).eval ((N u : ℕ) : ℚ) = ((N w : ℕ) : ℚ) := by
              rw [← (hr u huU).2 i, hw]
              push_cast
              rfl
            rw [eval_mul, eval_mul, eval_X, eval_C, e3] at e1
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at e1
            have e4 : ((N w ^ 2 : ℕ) : ℚ) < ((2 * N u : ℕ) : ℚ) := by exact_mod_cast e2
            push_cast at e4
            nlinarith
          obtain ⟨c, hc⟩ := natDegree_eq_zero.1 hdeg
          obtain ⟨u0, hu0⟩ := h2.nonempty
          refine ⟨_, fun u hu => hu.1.1, h2, C ((b ((r u0).getD i 0).toNat : ℕ) : ℚ), fun u hu => ?_⟩
          have e5 : (r u).getD i 0 = (r u0).getD i 0 := by
            have e6 := (hr u hu.1.1).2 i
            have e7 := (hr u0 hu0.1.1).2 i
            rw [← hc, eval_C] at e6 e7
            have : (((r u).getD i 0 : ℤ) : ℚ) = (((r u0).getD i 0 : ℤ) : ℚ) := by rw [e6, e7]
            exact_mod_cast this
          rw [eval_C, history, if_pos hu.1.2, e5]
          push_cast
          rfl
        · -- the address is not special: the value is bounded
          obtain ⟨v, hv⟩ := pigeon h2 (fun u => history b (N u) ((r u).getD i 0)) B (fun u hu => by
            rw [history, if_pos hu.1.2]
            have e1 : 1 ≤ ((r u).getD i 0).toNat := by
              have := hu.1.2.1
              omega
            have e2 : ∀ w, ((r u).getD i 0).toNat ≠ N w := by
              intro w hw
              apply hu.2
              refine ⟨w, ?_⟩
              have := hu.1.2.1
              omega
            have e3 := hB _ e1 e2
            rw [abs_of_nonneg (by positivity)]
            exact_mod_cast e3)
          refine ⟨_, fun u hu => hu.1.1.1, hv, C (v : ℚ), fun u hu => ?_⟩
          rw [eval_C, hu.2]
      · refine ⟨_, fun u hu => hu.1, h1, 0, fun u hu => ?_⟩
        rw [history, if_neg hu.2, eval_zero, Int.cast_zero]
    obtain ⟨U1, hsub1, hinf1, p, hp⟩ := key
    obtain ⟨U2, hsub2, hinf2, f, hf⟩ := ih U1 (l + 1)
      (fun u => r u ++ [history b (N u) ((r u).getD i 0)]) (Function.update F l p) hinf1
      ((hr.mono hsub1).snoc _ p hp)
    exact ⟨U2, hsub2.trans hsub1, hinf2, f, hf⟩
  | ifPos i yes no ihy ihn =>
    intro U l r F hU hr
    rcases split hU (fun u => 0 < (r u).getD i 0) with h | h
    · obtain ⟨U2, hsub2, hinf2, f, hf⟩ := ihy _ l r F h (hr.mono fun u hu => hu.1)
      refine ⟨U2, fun u hu => (hsub2 hu).1, hinf2, f, fun u hu => ?_⟩
      rw [← hf u hu, Prog.eval, if_pos (hsub2 hu).2]
    · obtain ⟨U2, hsub2, hinf2, f, hf⟩ := ihn _ l r F h (hr.mono fun u hu => hu.1)
      refine ⟨U2, fun u hu => (hsub2 hu).1, hinf2, f, fun u hu => ?_⟩
      rw [← hf u hu, Prog.eval, if_neg (hsub2 hu).2]

/-- A sequence which is bounded outside of the special indices and equal to the index at the special
indices is irreducible. -/
lemma not_reducible (a : ℕ → ℕ) (B : ℕ) (hpos : ∀ n, 1 ≤ n → 0 < a n)
    (hB : ∀ k, 1 ≤ k → (∀ w, k ≠ N w) → a k ≤ B) (hN : ∀ u, a (N u) = N u) : ¬ Reducible a := by
  rintro ⟨b, ⟨hbpos, Pb, hPb⟩, hdvd, hfin⟩
  have hN1 : ∀ u, 1 ≤ N u := fun u => Nat.succ_le_succ (Nat.zero_le _)
  have hbB : ∀ k, 1 ≤ k → (∀ w, k ≠ N w) → b k ≤ B := fun k hk hw =>
    (Nat.le_of_dvd (hpos k hk) (hdvd k hk)).trans (hB k hk hw)
  have hU0 : {u : ℕ | ¬ (b (N u) = 1 ∨ b (N u) = N u)}.Infinite := by
    intro hf
    have h2 : {u : ℕ | b (N u) = 1 ∨ b (N u) = N u}.Finite := by
      have := hfin.preimage (N_injective.injOn (s := N ⁻¹' {n | 1 ≤ n ∧ (b n = 1 ∨ b n = a n)}))
      refine this.subset fun u hu => ?_
      refine ⟨hN1 u, ?_⟩
      rw [hN u]
      exact hu
    have h3 : (Set.univ : Set ℕ).Finite := by
      refine (h2.union hf).subset fun u _ => ?_
      by_cases h : b (N u) = 1 ∨ b (N u) = N u
      · exact Or.inl h
      · exact Or.inr h
    exact Set.infinite_univ h3
  have hr : Regs {u : ℕ | ¬ (b (N u) = 1 ∨ b (N u) = N u)} 1 (fun u => [(N u : ℤ)])
      (Function.update (fun _ => 0) 0 X) := by
    intro u _
    refine ⟨rfl, fun i => ?_⟩
    rcases i with _ | i
    · rw [Function.update_self, eval_X]
      change (((N u : ℕ) : ℤ) : ℚ) = _
      push_cast
      rfl
    · rw [Function.update_of_ne (Nat.succ_ne_zero i), eval_zero]
      change ((([(N u : ℤ)] : List ℤ).getD (i + 1) 0 : ℤ) : ℚ) = 0
      rw [List.getD_eq_default _ _ (by simp), Int.cast_zero]
  obtain ⟨U1, hsub1, hinf1, f, hf⟩ := main_ind b B hbB Pb _ 1 _ _ hU0 hr
  have hf' : ∀ u ∈ U1, (((b (N u) : ℕ) : ℤ) : ℚ) = f.eval ((N u : ℕ) : ℚ) := by
    intro u hu
    rw [← hf u hu, hPb (N u) (hN1 u)]
  obtain ⟨U2, hsub2, hinf2, q, hq⟩ := poly_div hinf1 X f (fun u => (N u : ℤ))
    (fun u => ((b (N u) : ℕ) : ℤ)) (fun u _ => by rw [eval_X]; push_cast; rfl) hf'
  have hmul : ∀ u, N u / b (N u) * b (N u) = N u := fun u => by
    have := hdvd (N u) (hN1 u)
    rw [hN u] at this
    exact Nat.div_mul_cancel this
  have hqn : ∀ u ∈ U2, ((N u / b (N u) : ℕ) : ℚ) = q.eval ((N u : ℕ) : ℚ) := by
    intro u hu
    rw [← hq u hu]
    rfl
  have hfn : ∀ u ∈ U2, ((b (N u) : ℕ) : ℚ) = f.eval ((N u : ℕ) : ℚ) := by
    intro u hu
    rw [← hf' u (hsub2 hu)]
    push_cast
    rfl
  have hprod : q * f = X := by
    apply Polynomial.eq_of_infinite_eval_eq
    have h1 : ((fun u => ((N u : ℕ) : ℚ)) '' U2).Infinite :=
      hinf2.image (Function.Injective.injOn (Nat.cast_injective.comp N_injective))
    refine h1.mono ?_
    rintro _ ⟨u, hu, rfl⟩
    change (q * f).eval ((N u : ℕ) : ℚ) = (X : ℚ[X]).eval ((N u : ℕ) : ℚ)
    rw [eval_mul, ← hqn u hu, ← hfn u hu, eval_X]
    exact_mod_cast hmul u
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hprod
    exact X_ne_zero hprod.symm
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hprod
    exact X_ne_zero hprod.symm
  have hdeg : q.natDegree + f.natDegree = 1 := by
    rw [← natDegree_mul hq0 hf0, hprod, natDegree_X]
  obtain ⟨u, hu⟩ := hinf2.nonempty
  obtain ⟨w, hw⟩ := (tail hinf2 (u + 1)).nonempty
  have huw : u < w := hw.2
  have hne : ∀ t ∈ U2, ¬ (b (N t) = 1 ∨ b (N t) = N t) := fun t ht => hsub1 (hsub2 ht)
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | h0
  · obtain ⟨c, hc⟩ := natDegree_eq_zero.1 h0
    have e1 := hfn u hu
    have e2 := hfn w hw.1
    rw [← hc, eval_C] at e1 e2
    have e3 : b (N u) = b (N w) := by
      have : ((b (N u) : ℕ) : ℚ) = ((b (N w) : ℕ) : ℚ) := by rw [e1, e2]
      exact_mod_cast this
    have d1 : b (N u) ∣ N u := ⟨N u / b (N u), by rw [mul_comm, hmul]⟩
    have d2 : b (N u) ∣ N w := by
      rw [e3]
      exact ⟨N w / b (N w), by rw [mul_comm, hmul]⟩
    exact hne u hu (Or.inl (common_divisor huw d1 d2))
  · have h1 : q.natDegree = 0 := by omega
    obtain ⟨c, hc⟩ := natDegree_eq_zero.1 h1
    have e1 := hqn u hu
    have e2 := hqn w hw.1
    rw [← hc, eval_C] at e1 e2
    have e3 : N u / b (N u) = N w / b (N w) := by
      have : ((N u / b (N u) : ℕ) : ℚ) = ((N w / b (N w) : ℕ) : ℚ) := by rw [e1, e2]
      exact_mod_cast this
    have d1 : N u / b (N u) ∣ N u := ⟨b (N u), (hmul u).symm⟩
    have d2 : N u / b (N u) ∣ N w := by
      rw [e3]
      exact ⟨b (N w), (hmul w).symm⟩
    have h3 := common_divisor huw d1 d2
    have h4 := hmul u
    rw [h3, one_mul] at h4
    exact hne u hu (Or.inr h4)

/-! ### The sequence -/

open Classical in
/-- The indicator of the exponents `T` with `T + 1 = 6 * 2 ^ v`. -/
noncomputable def z (T : ℕ) : ℕ := if ∃ v, T + 1 = 6 * 2 ^ v then 1 else 0

lemma z_cases (T : ℕ) : z T = 0 ∨ z T = 1 := by
  unfold z
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma z_eq_one (T : ℕ) : z T = 1 ↔ ∃ v, T + 1 = 6 * 2 ^ v := by
  unfold z
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun e => absurd e (by norm_num), fun e => absurd e h⟩

lemma z_even {T : ℕ} (h : T % 2 = 0) : z T = 0 := by
  rcases z_cases T with h0 | h1
  · exact h0
  · obtain ⟨v, hv⟩ := (z_eq_one T).1 h1
    omega

lemma z_odd {T : ℕ} (h : T % 2 = 1) (h5 : T ≠ 5) : z T = z (T / 2) := by
  have key : z T = 1 ↔ z (T / 2) = 1 := by
    rw [z_eq_one, z_eq_one]
    constructor
    · rintro ⟨v, hv⟩
      rcases v with _ | v
      · exfalso
        rw [pow_zero] at hv
        omega
      · refine ⟨v, ?_⟩
        rw [pow_succ] at hv
        omega
    · rintro ⟨v, hv⟩
      refine ⟨v + 1, ?_⟩
      rw [pow_succ]
      omega
  rcases z_cases T with h0 | h0
  · rcases z_cases (T / 2) with h1 | h1
    · rw [h0, h1]
    · have := key.2 h1
      omega
  · rw [h0, key.1 h0]

noncomputable def G (T s : ℕ) : ℕ := if s % 2 = 1 then z (T - (s + 1) / 2) else 0

noncomputable def H (T s : ℕ) : ℕ := if s % 2 = 0 then z (T - 1 - s / 2) else 0

lemma G_cases (T s : ℕ) : G T s = 0 ∨ G T s = 1 := by
  unfold G
  split_ifs
  · exact z_cases _
  · exact Or.inl rfl

lemma H_cases (T s : ℕ) : H T s = 0 ∨ H T s = 1 := by
  unfold H
  split_ifs
  · exact z_cases _
  · exact Or.inl rfl

lemma G_zero (T : ℕ) : G T 0 = 0 := rfl

lemma H_zero (T : ℕ) : H T 0 = z (T - 1) := rfl

lemma G_succ (T r : ℕ) : G (T + 1) (r + 1) = H (T + 1) r := by
  unfold G H
  by_cases h : r % 2 = 0
  · rw [if_pos (by omega), if_pos h]
    congr 1
    omega
  · rw [if_neg (by omega), if_neg h]

lemma H_succ (T r : ℕ) : H (T + 1) (r + 1) = G T r := by
  unfold G H
  by_cases h : r % 2 = 1
  · rw [if_pos (by omega), if_pos h]
    congr 1
  · rw [if_neg (by omega), if_neg h]

/-- The indicator of the powers of 2. -/
def E (y : ℕ) : ℕ := if y = 2 ^ Nat.log 2 y then 1 else 0

lemma E_cases (y : ℕ) : E y = 0 ∨ E y = 1 := by
  unfold E
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The state at `2 ^ T + y`. -/
noncomputable def K (T y : ℕ) : ℕ :=
  if y = 0 then z T + 8 else G T (Nat.log 2 y) + 2 * H T (Nat.log 2 y) + 4 * E y

lemma K_zero (T : ℕ) : K T 0 = z T + 8 := if_pos rfl

lemma K_pos (T : ℕ) {y : ℕ} (hy : y ≠ 0) :
    K T y = G T (Nat.log 2 y) + 2 * H T (Nat.log 2 y) + 4 * E y := if_neg hy

lemma K_lt (T y : ℕ) : K T y < 16 := by
  unfold K
  have h1 := z_cases T
  have h2 := G_cases T (Nat.log 2 y)
  have h3 := H_cases T (Nat.log 2 y)
  have h4 := E_cases y
  split_ifs <;> omega

/-- The value at `2 ^ T + y`. -/
noncomputable def A (T y : ℕ) : ℕ :=
  if y = 1 ∧ z (T - 1) = 1 then 2 ^ T + y else 33 * (K T y + 11)

/-- The sequence. -/
noncomputable def a (n : ℕ) : ℕ := A (Nat.log 2 n) (n - 2 ^ Nat.log 2 n)

lemma a_eq {T y : ℕ} (hy : y < 2 ^ T) : a (2 ^ T + y) = A T y := by
  have h : Nat.log 2 (2 ^ T + y) = T :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  unfold a
  rw [h, Nat.add_sub_cancel_left]

lemma log_one : Nat.log 2 1 = 0 := by norm_num

lemma E_one : E 1 = 1 := by
  unfold E
  rw [log_one, pow_zero, if_pos rfl]

lemma K_one (T : ℕ) : K T 1 = 2 * z (T - 1) + 4 := by
  rw [K_pos T one_ne_zero, log_one, G_zero, H_zero, E_one]
  ring

lemma dec {T y : ℕ} (hy : y < 2 ^ T) : ((a (2 ^ T + y) : ℤ) + 5) % 16 = (K T y : ℤ) := by
  rw [a_eq hy, A]
  split_ifs with h
  · obtain ⟨rfl, hz⟩ := h
    obtain ⟨v, hv⟩ := (z_eq_one _).1 hz
    have hT : 4 ≤ T := by
      have := Nat.one_le_two_pow (n := v)
      omega
    rw [K_one, hz]
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hT
    rw [pow_add]
    push_cast
    omega
  · have := K_lt T y
    push_cast
    omega

/-- The step of the algorithm, as a function of the parity and the two previous states. -/
def core (n par k1 k2 : ℤ) : ℤ :=
  if 0 < par * (((1 - par) * (k2 / 4 % 2) + par * (k1 / 8)) * (k2 % 2)) then n
  else (((1 - par) * (k2 / 4 % 2) + par * (k1 / 8)) * (k1 / 2 % 2)
    + (1 - ((1 - par) * (k2 / 4 % 2) + par * (k1 / 8))) * (k1 % 2)
    + 2 * (((1 - par) * (k2 / 4 % 2) + par * (k1 / 8)) * (k2 % 2)
      + (1 - ((1 - par) * (k2 / 4 % 2) + par * (k1 / 8)) - (1 - par) * (k2 / 8)) * (k1 / 2 % 2))
    + 4 * ((1 - par) * (k2 / 4 % 2) + par * (k1 / 8))
    + 8 * ((1 - par) * (k2 / 8)) + 11) * 33

/-- The output of the code of the new state. -/
def progOut : Prog :=
  .op .mul 7 40 <| .op .mul 11 32 <| .op .mul 10 29 <| .op .add 36 42 <| .op .add 45 43 <|
  .op .add 46 44 <| .const 11 <| .op .add 47 48 <| .const 33 <| .op .mul 49 50 <| .ret 51

/-- The computation of the new state, last part. -/
def progTail3 : Prog :=
  .op .mul 32 24 <| .op .sub 34 29 <| .op .mul 38 22 <| .op .add 37 39 <|
  .op .mul 13 37 <| .ifPos 41 (.ret 0) progOut

/-- The computation of the new state, second part. -/
def progTail2 : Prog :=
  .op .mul 32 22 <| .op .sub 1 32 <| .op .mul 34 20 <| .op .add 33 35 <| progTail3

/-- The computation of the new state, first part. -/
def progTail1 : Prog :=
  .op .sub 1 13 <| .op .mul 28 27 <| .op .mul 28 26 <| .op .mul 13 23 <| .op .add 30 31 <|
  progTail2

/-- The digits of the state of `n / 2`. -/
def progBits2 : Prog :=
  .op .mod 19 7 <| .op .div 19 11 <| .op .mod 25 7 <| .op .div 19 10 <| progTail1

/-- The digits of the state of `n - 1`. -/
def progBits1 : Prog :=
  .op .mod 17 7 <| .op .div 17 7 <| .op .mod 21 7 <| .op .div 17 10 <| progBits2

/-- The two states. -/
def progMain3 : Prog :=
  .op .add 14 8 <| .op .mod 16 9 <| .op .add 15 8 <| .op .mod 18 9 <| progBits1

/-- The look-ups. -/
def progMain2 : Prog :=
  .op .div 0 7 <| .op .mod 0 7 <| .term 3 <| .term 12 <| progMain3

/-- The constants. -/
def progMain1 : Prog :=
  .const 2 <| .const 5 <| .const 16 <| .const 8 <| .const 4 <| progMain2

/-- The output at the two initial indices 1 and 32. -/
def progInit : Prog :=
  .const 33 <| .op .div 0 2 <| .const 19 <| .op .add 9 8 <| .op .mul 7 10 <| .ret 11

/-- The algorithm. -/
def prog : Prog :=
  .const 1 <| .const 32 <| .op .sub 0 1 <| .op .sub 0 2 <| .op .mul 3 4 <| .op .mul 5 5 <|
  .ifPos 6 progMain1 progInit

lemma eval_out (prev : ℤ → ℤ) (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31 r32 r33 r34 r35 r36 r37 r38 r39 r40 r41 : ℤ) :
    progOut.eval prev [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19,
      r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37,
      r38, r39, r40, r41]
      = (r36 + r7 * r40 + r11 * r32 + r10 * r29 + 11) * 33 := rfl

lemma eval_tail3 (prev : ℤ → ℤ) (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31 r32 r33 r34 r35 r36 : ℤ) :
    progTail3.eval prev [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19,
      r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36]
      = if 0 < r13 * (r32 * r24) then r0 else progOut.eval prev [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19,
      r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36,
      r32 * r24, r34 - r29, (r34 - r29) * r22, r32 * r24 + (r34 - r29) * r22, r13 * (r32 * r24)] := rfl

lemma eval_tail2 (prev : ℤ → ℤ) (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31 r32 : ℤ) :
    progTail2.eval prev [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19,
      r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32]
      = progTail3.eval prev [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19,
      r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r32 * r22, r1 - r32,
      (r1 - r32) * r20, r32 * r22 + (r1 - r32) * r20] := rfl

lemma eval_tail1 (prev : ℤ → ℤ) (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 : ℤ) :
    progTail1.eval prev [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19,
      r20, r21, r22, r23, r24, r25, r26, r27]
      = progTail2.eval prev [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19,
      r20, r21, r22, r23, r24, r25, r26, r27, r1 - r13, (r1 - r13) * r27, (r1 - r13) * r26,
      r13 * r23, (r1 - r13) * r26 + r13 * r23] := rfl

lemma eval_bits2 (prev : ℤ → ℤ) (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 : ℤ) :
    progBits2.eval prev [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19,
      r20, r21, r22, r23]
      = progTail1.eval prev [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19,
      r20, r21, r22, r23, r19 % r7, r19 / r11, r19 / r11 % r7, r19 / r10] := rfl

lemma eval_bits1 (prev : ℤ → ℤ) (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 : ℤ) :
    progBits1.eval prev [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19]
      = progBits2.eval prev [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19,
      r17 % r7, r17 / r7, r17 / r7 % r7, r17 / r10] := rfl

lemma eval_main3 (prev : ℤ → ℤ) (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 : ℤ) :
    progMain3.eval prev [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15]
      = progBits1.eval prev [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r14 + r8,
      (r14 + r8) % r9, r15 + r8, (r15 + r8) % r9] := rfl

lemma eval_main2 (prev : ℤ → ℤ) (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 : ℤ) :
    progMain2.eval prev [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11]
      = progMain3.eval prev [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r0 / r7, r0 % r7, prev r3,
      prev (r0 / r7)] := rfl

lemma eval_main1 (prev : ℤ → ℤ) (r0 r1 r2 r3 r4 r5 r6 : ℤ) :
    progMain1.eval prev [r0, r1, r2, r3, r4, r5, r6]
      = progMain2.eval prev [r0, r1, r2, r3, r4, r5, r6, 2, 5, 16, 8, 4] := rfl

lemma eval_start (prev : ℤ → ℤ) (n : ℤ) :
    prog.eval prev [n] = if 0 < (n - 1) * (n - 32) * ((n - 1) * (n - 32))
      then progMain1.eval prev [n, 1, 32, n - 1, n - 32, (n - 1) * (n - 32),
        (n - 1) * (n - 32) * ((n - 1) * (n - 32))]
      else 33 * (19 + n / 32) := rfl

lemma eval_prog (prev : ℤ → ℤ) (n : ℤ) :
    prog.eval prev [n] = if 0 < (n - 1) * (n - 32) * ((n - 1) * (n - 32))
      then core n (n % 2) ((prev (n - 1) + 5) % 16) ((prev (n / 2) + 5) % 16)
      else 33 * (19 + n / 32) := by
  rw [eval_start, eval_main1, eval_main2, eval_main3, eval_bits1, eval_bits2, eval_tail1,
    eval_tail2, eval_tail3, eval_out, core]

lemma core_A (n g1 h1 e1 p1 g2 : ℤ) (hg1 : g1 = 0 ∨ g1 = 1) (hh1 : h1 = 0 ∨ h1 = 1)
    (he1 : e1 = 0 ∨ e1 = 1) (hp1 : p1 = 0 ∨ p1 = 1) (hg2 : g2 = 0 ∨ g2 = 1) :
    core n 0 (g1 + 2 * h1 + 4 * e1 + 8 * p1) (g2 + 8) = 33 * (g1 + 8 + 11) := by
  unfold core
  rcases hg1 with rfl | rfl <;> rcases hh1 with rfl | rfl <;> rcases he1 with rfl | rfl <;>
    rcases hp1 with rfl | rfl <;> rcases hg2 with rfl | rfl <;> norm_num

lemma core_B1 (n g1 g2 : ℤ) (hg1 : g1 = 0 ∨ g1 = 1) (hg2 : g2 = 0 ∨ g2 = 1) :
    core n 1 (g1 + 8) (g2 + 8) = if g2 = 1 then n else 33 * (2 * g2 + 4 + 11) := by
  unfold core
  rcases hg1 with rfl | rfl <;> rcases hg2 with rfl | rfl <;> norm_num

lemma core_B2 (n g1 h1 e1 g2 h2 : ℤ) (hg1 : g1 = 0 ∨ g1 = 1) (hh1 : h1 = 0 ∨ h1 = 1)
    (he1 : e1 = 0 ∨ e1 = 1) (hg2 : g2 = 0 ∨ g2 = 1) (hh2 : h2 = 0 ∨ h2 = 1) :
    core n 0 (g1 + 2 * h1 + 4 * e1) (g2 + 2 * h2 + 4) = 33 * (h1 + 2 * g2 + 4 + 11) := by
  unfold core
  rcases hg1 with rfl | rfl <;> rcases hh1 with rfl | rfl <;> rcases he1 with rfl | rfl <;>
    rcases hg2 with rfl | rfl <;> rcases hh2 with rfl | rfl <;> norm_num

lemma core_C0 (n g1 h1 e1 g2 h2 : ℤ) (hg1 : g1 = 0 ∨ g1 = 1) (hh1 : h1 = 0 ∨ h1 = 1)
    (he1 : e1 = 0 ∨ e1 = 1) (hg2 : g2 = 0 ∨ g2 = 1) (hh2 : h2 = 0 ∨ h2 = 1) :
    core n 0 (g1 + 2 * h1 + 4 * e1) (g2 + 2 * h2) = 33 * (g1 + 2 * h1 + 11) := by
  unfold core
  rcases hg1 with rfl | rfl <;> rcases hh1 with rfl | rfl <;> rcases he1 with rfl | rfl <;>
    rcases hg2 with rfl | rfl <;> rcases hh2 with rfl | rfl <;> norm_num

lemma core_C1 (n g1 h1 e1 g2 h2 e2 : ℤ) (hg1 : g1 = 0 ∨ g1 = 1) (hh1 : h1 = 0 ∨ h1 = 1)
    (he1 : e1 = 0 ∨ e1 = 1) (hg2 : g2 = 0 ∨ g2 = 1) (hh2 : h2 = 0 ∨ h2 = 1)
    (he2 : e2 = 0 ∨ e2 = 1) :
    core n 1 (g1 + 2 * h1 + 4 * e1) (g2 + 2 * h2 + 4 * e2) = 33 * (g1 + 2 * h1 + 11) := by
  unfold core
  rcases hg1 with rfl | rfl <;> rcases hh1 with rfl | rfl <;> rcases he1 with rfl | rfl <;>
    rcases hg2 with rfl | rfl <;> rcases hh2 with rfl | rfl <;> rcases he2 with rfl | rfl <;>
    norm_num

lemma hist1 {n : ℕ} (hn : 2 ≤ n) : history a n ((n : ℤ) - 1) = (a (n - 1) : ℤ) := by
  unfold history
  rw [if_pos (by omega)]
  congr 2
  omega

lemma hist2 {n : ℕ} (hn : 2 ≤ n) : history a n ((n : ℤ) / 2) = (a (n / 2) : ℤ) := by
  unfold history
  rw [if_pos (by omega)]
  congr 2

lemma cast_cases {m : ℕ} (h : m = 0 ∨ m = 1) : (m : ℤ) = 0 ∨ (m : ℤ) = 1 := by
  rcases h with h | h
  · exact Or.inl (by rw [h]; rfl)
  · exact Or.inr (by rw [h]; rfl)

lemma K_cast (T : ℕ) {y : ℕ} (hy : y ≠ 0) :
    (K T y : ℤ) = (G T (Nat.log 2 y) : ℤ) + 2 * (H T (Nat.log 2 y) : ℤ) + 4 * (E y : ℤ) := by
  rw [K_pos T hy]
  push_cast
  ring

lemma log_pred (s : ℕ) : Nat.log 2 (2 ^ (s + 1) - 1) = s := by
  have := Nat.one_le_two_pow (n := s)
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [pow_succ]
    omega
  · rw [pow_succ]
    omega

lemma E_pow (s : ℕ) : E (2 ^ s) = 1 := by
  unfold E
  rw [Nat.log_pow (by norm_num), if_pos rfl]

lemma log_mid {y s : ℕ} (h1 : 2 ^ s ≤ y) (h2 : y < 2 ^ (s + 1)) : Nat.log 2 y = s :=
  Nat.log_eq_of_pow_le_of_lt_pow h1 h2

lemma a_spec (n : ℕ) (hn : 1 ≤ n) : prog.eval (history a n) [(n : ℤ)] = (a n : ℤ) := by
  rw [eval_prog]
  by_cases h1 : n = 1
  · subst h1
    have e : a 1 = 33 * (z 0 + 8 + 11) := by
      have := a_eq (T := 0) (y := 0) (by norm_num)
      rw [pow_zero, add_zero] at this
      rw [this, A, if_neg (by norm_num), K_zero]
    rw [e, z_even (by norm_num)]
    norm_num
  by_cases h32 : n = 32
  · subst h32
    have e : a 32 = 33 * (z 5 + 8 + 11) := by
      have := a_eq (T := 5) (y := 0) (by norm_num)
      norm_num at this
      rw [this, A, if_neg (by norm_num), K_zero]
    have hz : z 5 = 1 := (z_eq_one 5).2 ⟨0, by norm_num⟩
    rw [e, hz]
    norm_num
  have hn2 : 2 ≤ n := by omega
  have hpos : (0 : ℤ) < ((n : ℤ) - 1) * ((n : ℤ) - 32) * (((n : ℤ) - 1) * ((n : ℤ) - 32)) := by
    have e1 : (n : ℤ) - 1 ≠ 0 := by omega
    have e2 : (n : ℤ) - 32 ≠ 0 := by omega
    exact mul_self_pos.2 (mul_ne_zero e1 e2)
  rw [if_pos hpos, hist1 hn2, hist2 hn2]
  -- write n = 2 ^ T + y
  obtain ⟨T, y, hy, hnT⟩ : ∃ T y, y < 2 ^ T ∧ n = 2 ^ T + y := by
    refine ⟨Nat.log 2 n, n - 2 ^ Nat.log 2 n, ?_, ?_⟩
    · have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
      rw [pow_succ] at this
      omega
    · have := Nat.pow_log_le_self 2 (x := n) (by omega)
      omega
  obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := by
    rcases T with _ | t
    · rw [pow_zero] at hy hnT
      omega
    · exact ⟨t, rfl⟩
  have hp : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ]; ring
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · -- n is a power of two
    have en1 : n - 1 = 2 ^ t + (2 ^ t - 1) := by omega
    have en2 : n / 2 = 2 ^ t + 0 := by omega
    have epar : (n : ℤ) % 2 = 0 := by omega
    have ht4 : t + 1 ≠ 5 := by
      intro h
      apply h32
      rw [hnT, h]
      norm_num
    have k1 : (((a (n - 1) : ℕ) : ℤ) + 5) % 16 = (K t (2 ^ t - 1) : ℤ) := by
      rw [en1]
      exact dec (by omega)
    have k2 : (((a (n / 2) : ℕ) : ℤ) + 5) % 16 = (K t 0 : ℤ) := by
      rw [en2]
      exact dec hp
    rw [k1, k2, epar, hnT, a_eq hy, A, if_neg (by norm_num), K_zero, K_zero]
    rcases t with _ | s
    · have e0 : (K 0 (2 ^ 0 - 1) : ℤ) = (z 0 : ℤ) + 2 * 0 + 4 * 0 + 8 * 1 := by
        rw [pow_zero, Nat.sub_self, K_zero]
        push_cast
        ring
      have e1 : z (0 + 1) = z 0 := by
        rw [z_odd (by norm_num) (by norm_num)]
      rw [e0]
      have := core_A ((2 ^ (0 + 1) + 0 : ℕ) : ℤ) (z 0) 0 0 1 (z 0) (cast_cases (z_cases 0))
        (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (cast_cases (z_cases 0))
      push_cast at this ⊢
      rw [this, e1]
    · have hne : 2 ^ (s + 1) - 1 ≠ 0 := by
        have := Nat.one_le_two_pow (n := s)
        rw [pow_succ]
        omega
      have e0 : (K (s + 1) (2 ^ (s + 1) - 1) : ℤ) = (G (s + 1) s : ℤ) + 2 * (H (s + 1) s : ℤ)
          + 4 * (E (2 ^ (s + 1) - 1) : ℤ) + 8 * 0 := by
        rw [K_cast _ hne, log_pred]
        ring
      have e1 : z (s + 1 + 1) = G (s + 1) s := by
        unfold G
        by_cases hs : s % 2 = 1
        · rw [if_pos hs, z_odd (by omega) ht4]
          congr 1
          omega
        · rw [if_neg hs, z_even (by omega)]
      rw [e0]
      have := core_A ((2 ^ (s + 1 + 1) + 0 : ℕ) : ℤ) (G (s + 1) s) (H (s + 1) s)
        (E (2 ^ (s + 1) - 1)) 0 (z (s + 1)) (cast_cases (G_cases _ _)) (cast_cases (H_cases _ _))
        (cast_cases (E_cases _)) (Or.inl rfl) (cast_cases (z_cases _))
      push_cast at this ⊢
      rw [this, e1]
  · by_cases hy1 : y = 1
    · -- n is a power of two plus one
      subst hy1
      have en1 : n - 1 = 2 ^ (t + 1) + 0 := by omega
      have en2 : n / 2 = 2 ^ t + 0 := by omega
      have epar : (n : ℤ) % 2 = 1 := by omega
      have k1 : (((a (n - 1) : ℕ) : ℤ) + 5) % 16 = (K (t + 1) 0 : ℤ) := by
        rw [en1]
        exact dec (by omega)
      have k2 : (((a (n / 2) : ℕ) : ℤ) + 5) % 16 = (K t 0 : ℤ) := by
        rw [en2]
        exact dec hp
      rw [k1, k2, epar, hnT, a_eq hy, A, K_zero, K_zero, K_one]
      have := core_B1 ((2 ^ (t + 1) + 1 : ℕ) : ℤ) (z (t + 1)) (z t) (cast_cases (z_cases _))
        (cast_cases (z_cases _))
      rw [Nat.add_sub_cancel]
      rcases z_cases t with hz | hz
      · rw [hz] at this ⊢
        rw [if_neg (by norm_num)]
        rw [if_neg (by norm_num)] at this
        push_cast at this ⊢
        rw [this]
      · rw [hz] at this ⊢
        rw [if_pos ⟨rfl, rfl⟩]
        rw [if_pos (by norm_num)] at this
        push_cast at this ⊢
        rw [this]
    · have hsp : ¬ (y = 1 ∧ z (t + 1 - 1) = 1) := fun h => hy1 h.1
      have hlog1 := Nat.pow_log_le_self 2 (x := y) (by omega)
      have hlog2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) y
      by_cases hE : y = 2 ^ Nat.log 2 y
      · -- y is a power of two, at least 2
        obtain ⟨r, hr⟩ : ∃ r, Nat.log 2 y = r + 1 := by
          rcases hl : Nat.log 2 y with _ | r
          · rw [hl, pow_zero] at hE
            exact absurd hE hy1
          · exact ⟨r, rfl⟩
        rw [hr] at hE
        subst hE
        have hr1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        have hr2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; ring
        have en1 : n - 1 = 2 ^ (t + 1) + (2 ^ (r + 1) - 1) := by omega
        have en2 : n / 2 = 2 ^ t + 2 ^ r := by omega
        have epar : (n : ℤ) % 2 = 0 := by omega
        have k1 : (((a (n - 1) : ℕ) : ℤ) + 5) % 16 = (K (t + 1) (2 ^ (r + 1) - 1) : ℤ) := by
          rw [en1]
          exact dec (by omega)
        have k2 : (((a (n / 2) : ℕ) : ℤ) + 5) % 16 = (K t (2 ^ r) : ℤ) := by
          rw [en2]
          exact dec (by omega)
        have e2 : (K t (2 ^ r) : ℤ) = (G t r : ℤ) + 2 * (H t r : ℤ) + 4 := by
          rw [K_cast _ (by omega), Nat.log_pow (by norm_num), E_pow]
          push_cast
          ring
        rw [k1, k2, epar, hnT, a_eq hy, A, if_neg hsp, K_cast _ (by omega), log_pred, e2,
          K_pos _ (by omega), Nat.log_pow (by norm_num), E_pow, G_succ, H_succ]
        have := core_B2 ((2 ^ (t + 1) + 2 ^ (r + 1) : ℕ) : ℤ) (G (t + 1) r) (H (t + 1) r)
          (E (2 ^ (r + 1) - 1)) (G t r) (H t r) (cast_cases (G_cases _ _))
          (cast_cases (H_cases _ _)) (cast_cases (E_cases _)) (cast_cases (G_cases _ _))
          (cast_cases (H_cases _ _))
        push_cast at this ⊢
        rw [this]
      · -- the general case
        set s := Nat.log 2 y with hs
        have hlt : 2 ^ s < y := lt_of_le_of_ne hlog1 (fun h => hE h.symm)
        have hl1 : Nat.log 2 (y - 1) = s := log_mid (by omega) (by omega)
        have en1 : n - 1 = 2 ^ (t + 1) + (y - 1) := by omega
        have en2 : n / 2 = 2 ^ t + y / 2 := by omega
        have k1 : (((a (n - 1) : ℕ) : ℤ) + 5) % 16 = (K (t + 1) (y - 1) : ℤ) := by
          rw [en1]
          exact dec (by omega)
        have k2 : (((a (n / 2) : ℕ) : ℤ) + 5) % 16 = (K t (y / 2) : ℤ) := by
          rw [en2]
          exact dec (by omega)
        have hEy : E y = 0 := by
          unfold E
          rw [if_neg hE]
        have hKy : K (t + 1) y = G (t + 1) s + 2 * H (t + 1) s + 4 * E y := K_pos _ (by omega)
        rw [k1, k2, K_cast _ (show y - 1 ≠ 0 by omega), hl1,
          K_cast _ (show y / 2 ≠ 0 by omega)]
        rcases Nat.mod_two_eq_zero_or_one y with hpar | hpar
        · have epar : (n : ℤ) % 2 = 0 := by omega
          have hE2 : E (y / 2) = 0 := by
            unfold E
            rw [if_neg]
            intro h
            apply hE
            have e1 : y = 2 ^ (Nat.log 2 (y / 2) + 1) := by
              rw [pow_succ]
              omega
            have e2 : s = Nat.log 2 (y / 2) + 1 := by
              rw [hs]
              conv_lhs => rw [e1]
              exact Nat.log_pow (by norm_num) _
            rw [e2]
            exact e1
          rw [epar, hE2]
          have := core_C0 (n : ℤ) (G (t + 1) s) (H (t + 1) s) (E (y - 1))
            (G t (Nat.log 2 (y / 2))) (H t (Nat.log 2 (y / 2))) (cast_cases (G_cases _ _))
            (cast_cases (H_cases _ _)) (cast_cases (E_cases _)) (cast_cases (G_cases _ _))
            (cast_cases (H_cases _ _))
          have e3 : (a n : ℤ) = 33 * ((G (t + 1) s : ℤ) + 2 * (H (t + 1) s : ℤ) + 11) := by
            rw [hnT, a_eq hy, A, if_neg hsp, hKy, hEy]
            push_cast
            ring
          rw [e3, ← this]
          push_cast
          ring_nf
        · have epar : (n : ℤ) % 2 = 1 := by omega
          rw [epar]
          have := core_C1 (n : ℤ) (G (t + 1) s) (H (t + 1) s) (E (y - 1))
            (G t (Nat.log 2 (y / 2))) (H t (Nat.log 2 (y / 2))) (E (y / 2))
            (cast_cases (G_cases _ _)) (cast_cases (H_cases _ _)) (cast_cases (E_cases _))
            (cast_cases (G_cases _ _)) (cast_cases (H_cases _ _)) (cast_cases (E_cases _))
          have e3 : (a n : ℤ) = 33 * ((G (t + 1) s : ℤ) + 2 * (H (t + 1) s : ℤ) + 11) := by
            rw [hnT, a_eq hy, A, if_neg hsp, hKy, hEy]
            push_cast
            ring
          rw [e3, ← this]

lemma a_N (u : ℕ) : a (N u) = N u := by
  have h1 : 1 < 2 ^ (6 * 2 ^ u) := Nat.one_lt_two_pow (by
    have := Nat.one_le_two_pow (n := u)
    omega)
  have h2 : z (6 * 2 ^ u - 1) = 1 := (z_eq_one _).2 ⟨u, by
    have := Nat.one_le_two_pow (n := u)
    omega⟩
  unfold N x
  rw [a_eq h1, A, if_pos ⟨rfl, h2⟩]

lemma a_cases (n : ℕ) (hn : 1 ≤ n) : (∃ u, n = N u) ∨ ∃ k, k < 16 ∧ a n = 33 * (k + 11) := by
  set T := Nat.log 2 n with hT
  have h1 := Nat.pow_log_le_self 2 (x := n) (by omega)
  by_cases h : n - 2 ^ T = 1 ∧ z (T - 1) = 1
  · left
    obtain ⟨v, hv⟩ := (z_eq_one _).1 h.2
    refine ⟨v, ?_⟩
    have h3 : T = 6 * 2 ^ v := by
      have := Nat.one_le_two_pow (n := v)
      omega
    unfold N x
    rw [← h3]
    have := h.1
    omega
  · right
    refine ⟨K T (n - 2 ^ T), K_lt _ _, ?_⟩
    have : a n = A T (n - 2 ^ T) := rfl
    rw [this, A, if_neg h]

lemma N_composite (u : ℕ) : 1 < N u ∧ ¬ (N u).Prime := by
  have hx := x_ge u
  refine ⟨by unfold N; omega, fun hp => ?_⟩
  set w : ℕ := 2 ^ (2 * 2 ^ u) with hw
  have h1 : x u = w ^ 3 := by
    unfold x
    rw [hw, ← pow_mul]
    congr 1
    ring
  have hw2 : 2 ≤ w := by
    by_contra hlt
    have : w ^ 3 ≤ 1 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    rw [← h1] at this
    omega
  have hdvd : w + 1 ∣ N u := by
    refine ⟨w * (w - 1) + 1, ?_⟩
    unfold N
    rw [h1]
    obtain ⟨m, hm⟩ : ∃ m, w = m + 1 := ⟨w - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    ring
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h
  · omega
  · unfold N at h
    rw [h1] at h
    have h2 : w = w ^ 3 := by omega
    have h3 : w ^ 3 = w * (w * w) := by ring
    have h4 : 2 * 2 ≤ w * w := Nat.mul_le_mul hw2 hw2
    have h5 : w * (2 * 2) ≤ w * (w * w) := Nat.mul_le_mul_left w h4
    rw [h3] at h2
    linarith

lemma a_composite (n : ℕ) (hn : 1 ≤ n) : 1 < a n ∧ ¬ (a n).Prime := by
  rcases a_cases n hn with ⟨u, rfl⟩ | ⟨k, -, hk⟩
  · rw [a_N]
    exact N_composite u
  · rw [hk]
    refine ⟨by omega, ?_⟩
    exact Nat.not_prime_mul (by norm_num) (by omega)

lemma a_bound (n : ℕ) (hn : 1 ≤ n) (h : ∀ w, n ≠ N w) : a n ≤ 900 := by
  rcases a_cases n hn with ⟨u, hu⟩ | ⟨k, hk, hk'⟩
  · exact absurd hu (h u)
  · rw [hk']
    omega

end M2.p269134

theorem OMA.solution : type_of% @OMA.S_mo_269134.main := by
  refine ⟨M2.p269134.a, ⟨fun n hn => ?_, M2.p269134.prog, M2.p269134.a_spec⟩, ?_,
    M2.p269134.a_composite⟩
  · exact lt_trans Nat.zero_lt_one (M2.p269134.a_composite n hn).1
  · exact M2.p269134.not_reducible M2.p269134.a 900
      (fun n hn => lt_trans Nat.zero_lt_one (M2.p269134.a_composite n hn).1)
      M2.p269134.a_bound M2.p269134.a_N
