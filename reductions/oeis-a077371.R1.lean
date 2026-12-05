import OMAStatements.S_oeis_a077371

/-!
Credit: @DanielZagaynov

The two hypotheses are projective unit-equation statements in the quadratic
algebra with a root of X²-X-1. The first concerns a vanishing units digit.
The second has an additional nonzero constant term. Each follows from the
Evertse–Schlickewei–Schmidt theorem by selecting a minimal vanishing subsum
containing the power-of-ten term. The proof below supplies Binet's identity,
the quadratic norm calculation and the decimal digit bounds.
-/

namespace OMA.R_oeis_a077371_R1

/-- The marked power-of-ten term in a five-term relation has one of a
finite set of ratios to another term. The signs are absorbed in the ratios. -/
def H1 : Prop :=
  let a : QuadraticAlgebra ℚ 1 1 := ⟨0, 1⟩
  let b : QuadraticAlgebra ℚ 1 1 := ⟨1, -1⟩
  ∃ S : Finset (QuadraticAlgebra ℚ 1 1), ∀ n m t d : ℕ, 0 < d → d < 10 →
    a^n - b^n - 10*(a^m - b^m) = (a-b)*(d*10^t : ℕ) →
    ∃ z ∈ S, ∃ u ∈ ({a^n, b^n, 10*a^m, 10*b^m} : Finset _),
      (a-b)*(d*10^t : ℕ) = z*u

/-- The corresponding unit equation with an additional nonzero constant. -/
def H2 : Prop :=
  let a : QuadraticAlgebra ℚ 1 1 := ⟨0, 1⟩
  let b : QuadraticAlgebra ℚ 1 1 := ⟨1, -1⟩
  ∃ S : Finset (QuadraticAlgebra ℚ 1 1), ∀ n m t d e : ℕ, 0 < d → d < 10 → 0 < e → e < 10 →
    a^n - b^n - 10*(a^m - b^m) - (a-b)*e = (a-b)*(d*10^t : ℕ) →
    ∃ z ∈ S, ∃ u ∈ ({a^n, b^n, 10*a^m, 10*b^m, (a-b)*e} : Finset _),
      (a-b)*(d*10^t : ℕ) = z*u

theorem quadratic_binet {K : Type*} [CommRing K] (a b : K)
    (ha : a^2 = a+1) (hb : b^2 = b+1) (n : ℕ) :
    a^n - b^n = (a-b)*(Nat.fib n : K) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n hn hs =>
    rw [Nat.fib_add_two, Nat.cast_add, mul_add, ← hn, ← hs]
    rw [pow_add, pow_add, ha, hb, pow_succ, pow_succ]
    ring

theorem other_norm_bound {a b : QuadraticAlgebra ℚ 1 1} (ha : a.norm = -1)
    (hb : b.norm = -1) (hab : (a-b).norm = -5) {n m e : ℕ} (he : e < 10)
    {u : QuadraticAlgebra ℚ 1 1}
    (hu : u ∈ ({a^n, b^n, 10*a^m, 10*b^m, (a-b)*e} : Finset _)) :
    |u.norm| ≤ 405 := by
  have ten : (10 : QuadraticAlgebra ℚ 1 1).norm = 100 := by
    exact_mod_cast (QuadraticAlgebra.norm_natCast (R := ℚ) (a := 1) (b := 1) 10)
  have he' : (e : ℚ) ≤ 9 := by exact_mod_cast (show e ≤ 9 by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl
  all_goals simp only [map_mul, map_pow, ha, hb, hab, ten, QuadraticAlgebra.norm_natCast,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (Nat.cast_nonneg e : (0:ℚ) ≤ e)]
  all_goals norm_num
  nlinarith [sq_nonneg (e : ℚ), mul_nonneg (by positivity : (0:ℚ) ≤ 9 + e) (sub_nonneg.mpr he')]

theorem place_bound {Z : Finset (QuadraticAlgebra ℚ 1 1)} {z u w : QuadraticAlgebra ℚ 1 1}
    {p : ℕ} (hz : z ∈ Z) (hn : w.norm = -5) (hu : |u.norm| ≤ 405)
    (hr : w*(p : QuadraticAlgebra ℚ 1 1) = z*u) :
    p ≤ Z.sup (fun v => ⌈|v.norm|⌉₊) * 405 := by
  let B := Z.sup (fun v => ⌈|v.norm|⌉₊)
  have hceil : ⌈|z.norm|⌉₊ ≤ B :=
    Finset.le_sup (s := Z) (f := fun v : QuadraticAlgebra ℚ 1 1 => ⌈|v.norm|⌉₊) hz
  have hcast : (⌈|z.norm|⌉₊ : ℚ) ≤ (B : ℚ) := by exact_mod_cast hceil
  have zu : |z.norm| ≤ (B : ℚ) := (Nat.le_ceil |z.norm|).trans hcast
  have bound := mul_le_mul zu hu (abs_nonneg _) (Nat.cast_nonneg B)
  have norm_eq := congrArg (fun y : QuadraticAlgebra ℚ 1 1 => |y.norm|) hr
  change |(w * (p : QuadraticAlgebra ℚ 1 1)).norm| = |(z*u).norm| at norm_eq
  rw [map_mul, hn, QuadraticAlgebra.norm_natCast, map_mul, abs_mul, abs_mul,
    abs_pow, abs_of_nonneg (Nat.cast_nonneg p : (0:ℚ) ≤ p)] at norm_eq
  rw [show |(-5 : ℚ)| = 5 by norm_num] at norm_eq
  have small : 5*p^2 ≤ B*405 := by exact_mod_cast norm_eq.trans_le bound
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact Nat.zero_le _
  have hp' : 1 ≤ p := hp
  have sq : p ≤ p^2 := by
    simpa only [pow_two, one_mul] using Nat.mul_le_mul_right p hp'
  omega

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a077371.main := by
  classical
  rintro ⟨S₀, h₀⟩ ⟨S₁, h₁⟩
  let a : QuadraticAlgebra ℚ 1 1 := ⟨0, 1⟩
  let b : QuadraticAlgebra ℚ 1 1 := ⟨1, -1⟩
  have ha : a^2 = a+1 := by ext <;> norm_num [a, pow_two, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hb : b^2 = b+1 := by ext <;> norm_num [b, pow_two, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have na : a.norm = -1 := by norm_num [a, QuadraticAlgebra.norm_def]
  have nb : b.norm = -1 := by norm_num [b, QuadraticAlgebra.norm_def]
  have nab : (a-b).norm = -5 := by norm_num [a, b, QuadraticAlgebra.norm_def]
  let Z := S₀ ∪ S₁
  let B := Z.sup (fun z => ⌈|z.norm|⌉₊)
  apply (Set.finite_Iic (10*(405*B))).subset
  rintro x ⟨⟨n, hn⟩, ⟨m, hm⟩⟩
  change x ≤ 10*(405*B)
  by_cases hx : x = 0
  · simp [hx]
  let t := (Nat.digits 10 x).length - 1
  let d := x / 10^t
  let e := x % 10^t % 10
  have hlen : (Nat.digits 10 x).length = t+1 := by
    have hpos := (Nat.lt_digits_length_iff (b := 10) (k := 0) (by decide) x).mpr
      (by simpa using (show 1 ≤ x by omega))
    dsimp [t]
    omega
  have power_le := (Nat.lt_digits_length_iff (b := 10) (k := t) (by decide) x).mp (by omega)
  have power_pos : 0 < 10^t := by positivity
  have upper : x < 10^t * 10 := by
    simpa only [hlen, pow_succ] using Nat.lt_base_pow_length_digits (b := 10) (m := x) (by decide)
  have hd : 0 < d := Nat.div_pos power_le power_pos
  have hd' : d < 10 := (Nat.div_lt_iff_lt_mul power_pos).mpr (by simpa [mul_comm] using upper)
  have he : e < 10 := Nat.mod_lt _ (by decide)
  have hdec : Nat.fib n = d*10^t + 10*Nat.fib m + e := by
    have hp := Nat.mod_add_div x (10^t)
    have hr := Nat.mod_add_div (x%10^t) 10
    change Nat.fib m = (x%10^t)/10 at hm
    rw [mul_comm d, hn, hm]
    dsimp [d,e]
    omega
  have hcast : (Nat.fib n : QuadraticAlgebra ℚ 1 1) =
      (d*10^t : ℕ) + 10*(Nat.fib m : QuadraticAlgebra ℚ 1 1) + e := by
    exact_mod_cast hdec
  have hrel : a^n-b^n-10*(a^m-b^m)-(a-b)*e = (a-b)*(d*10^t : ℕ) := by
    rw [quadratic_binet a b ha hb, quadratic_binet a b ha hb, hcast]
    ring
  obtain ⟨z, hz, u, hu, hratio⟩ : ∃ z ∈ Z, ∃ u ∈
      ({a^n, b^n, 10*a^m, 10*b^m, (a-b)*e} : Finset _), (a-b)*(d*10^t : ℕ) = z*u := by
    by_cases hez : e = 0
    · obtain ⟨z, hz, u, hu, eq⟩ := h₀ n m t d hd hd'
        (by simpa only [hez, Nat.cast_zero, mul_zero, sub_zero] using hrel)
      refine ⟨z, Finset.mem_union_left _ hz, u, ?_, eq⟩
      change u ∈ ({a^n, b^n, 10*a^m, 10*b^m} : Finset _) at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · obtain ⟨z, hz, u, hu, eq⟩ := h₁ n m t d e hd hd' (by omega) he hrel
      exact ⟨z, Finset.mem_union_right _ hz, u, hu, eq⟩
  have uu := other_norm_bound na nb nab he hu
  have small : d*10^t ≤ B*405 := place_bound hz nab uu hratio
  have place : 10^t ≤ d*10^t := by simpa using Nat.mul_le_mul_right (10^t) hd
  omega

end OMA.R_oeis_a077371_R1
