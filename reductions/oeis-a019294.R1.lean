import OMAStatements.S_oeis_a019294

/-!
# First returns of the sum-of-divisors map at rational power scales

For a rational q between 0 and 2, count starts n ≤ N whose positive iterates
with index strictly below N^q all miss a multiple of n. Write W(q,N) for
this count times N^q. For q = i/d the cutoff compares the integer powers
m^d < N^i. All exponents in the three hypotheses are rational, so the
weighted comparisons for N ≥ 1 also reduce to inequalities of integers.

The level q = 2 detects even one orbit that never returns. Once the first
return times are below N², the levels 0, 1/d, ..., 2 approximate their
sum to within a factor of (2d+1) N^(1/d). The denominator d is fixed
before taking N to infinity.

The OEIS attributes the exponent conjecture to Benoit Cloitre.
https://oeis.org/A019294

Cohen and te Riele studied the first-return question in
*Iterating the Sum-of-Divisors Function* (1996).
https://ir.cwi.nl/pub/4920/
-/

namespace OMA.R_oeis_a019294_R1

open Filter OMA.S_oeis_a019294
open scoped BigOperators Topology Classical

/-- A common upper exponent below 1.7 at each fixed rational scale. -/
def H1 : Prop :=
  let W (q : ℚ) (N : ℕ) : ℝ :=
    let T := (N : ℝ) ^ (q : ℝ)
    T * ((Finset.Icc 1 N).filter (fun n => ∀ m ∈ Finset.Ico 1 ⌈T⌉₊,
      ¬ n ∣ (fun k => ArithmeticFunction.sigma 1 k)^[m] n)).card
  ∃ b : ℚ, (b : ℝ) < 1.7 ∧ ∀ q ∈ Set.Icc (0 : ℚ) 2,
    ∀ᶠ N : ℕ in atTop, W q N ≤ (N : ℝ) ^ (b : ℝ)

/-- Every exponent below 1.6 is attained arbitrarily far out at some fixed scale. -/
def H2 : Prop :=
  let W (q : ℚ) (N : ℕ) : ℝ :=
    let T := (N : ℝ) ^ (q : ℝ)
    T * ((Finset.Icc 1 N).filter (fun n => ∀ m ∈ Finset.Ico 1 ⌈T⌉₊,
      ¬ n ∣ (fun k => ArithmeticFunction.sigma 1 k)^[m] n)).card
  ∀ s : ℚ, (s : ℝ) < 1.6 → ∃ q ∈ Set.Icc (0 : ℚ) 2,
    ∃ᶠ N : ℕ in atTop, (N : ℝ) ^ (s : ℝ) ≤ W q N

/-- If one scale attains exponent v arbitrarily far out, finitely many scales
together attain every smaller exponent at all sufficiently large N. -/
def H3 : Prop :=
  let W (q : ℚ) (N : ℕ) : ℝ :=
    let T := (N : ℝ) ^ (q : ℝ)
    T * ((Finset.Icc 1 N).filter (fun n => ∀ m ∈ Finset.Ico 1 ⌈T⌉₊,
      ¬ n ∣ (fun k => ArithmeticFunction.sigma 1 k)^[m] n)).card
  ∀ q ∈ Set.Icc (0 : ℚ) 2, ∀ u v : ℚ, u < v →
    (∃ᶠ N : ℕ in atTop, (N : ℝ) ^ (v : ℝ) ≤ W q N) →
    ∃ G : Finset ℚ, (∀ p ∈ G, p ∈ Set.Icc (0 : ℚ) 2) ∧
      ∀ᶠ N : ℕ in atTop, ∃ p ∈ G, (N : ℝ) ^ (u : ℝ) ≤ W p N

section FirstReturn

/-- Compare an iteration index to a rational power by an integer inequality. -/
theorem before_cutoff_iff {N m i d : ℕ} (hd : 0 < d) :
    m < ⌈(N : ℝ)^((i : ℝ)/d)⌉₊ ↔ m^d < N^i := by
  have hp : ((N : ℝ)^((i : ℝ)/d))^d = (N : ℝ)^i := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),
      div_mul_cancel₀ _ (by positivity), Real.rpow_natCast]
  rw [Nat.lt_ceil, ← pow_lt_pow_iff_left₀ (Nat.cast_nonneg m)
    (Real.rpow_nonneg (Nat.cast_nonneg N) _) hd.ne', hp]
  norm_cast

/-- After putting two rational exponents over the same denominator, the
comparison of weighted counts can be made in exact rational arithmetic. -/
theorem weighted_count_le_iff {N d : ℕ} (hd : 0 < d) (i j : ℤ) (c e : ℕ) :
    (N : ℝ)^((i : ℝ)/d) * c ≤ (N : ℝ)^((j : ℝ)/d) * e ↔
    (N : ℚ)^i * (c : ℚ)^d ≤ (N : ℚ)^j * (e : ℚ)^d := by
  have hp (k : ℤ) : ((N : ℝ)^((k : ℝ)/d))^d = (N : ℝ)^k := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),
      div_mul_cancel₀ _ (by positivity), Real.rpow_intCast]
  rw [← pow_le_pow_iff_left₀ (by positivity : 0 ≤ (N : ℝ)^((i : ℝ)/d) * c)
    (by positivity : 0 ≤ (N : ℝ)^((j : ℝ)/d) * e) hd.ne', mul_pow, mul_pow, hp, hp,
    ← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

variable (D : ℕ → ℕ → Prop) (W : ℚ → ℕ → ℝ)
variable (hW : ∀ (q : ℚ) (N : ℕ) (S : Finset ℕ), (∀ n, n ∈ S ↔ n ∈ Finset.Icc 1 N ∧
  ∀ m ∈ Finset.Ico 1 ⌈(N : ℝ) ^ (q : ℝ)⌉₊, ¬ D n m) →
  W q N = (N : ℝ) ^ (q : ℝ) * S.card)

include hW

/-- An upper bound below the weight of one survivor forces a simultaneous
finite cutoff for every start up to N. -/
theorem cutoff_of_upper (q : ℚ) {b : ℝ} (hb : b < (q : ℝ))
    (hupper : ∀ᶠ N : ℕ in atTop, W q N ≤ (N : ℝ) ^ b) :
    ∀ᶠ N : ℕ in atTop, ∀ n ∈ Finset.Icc 1 N,
      ∃ m : ℕ, 1 ≤ m ∧ D n m ∧ (m : ℝ) < (N : ℝ) ^ (q : ℝ) := by
  filter_upwards [hupper, eventually_ge_atTop 2] with N hN htwo n hn
  have hbase : 1 < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  let t := (N : ℝ) ^ (q : ℝ)
  by_contra hmiss
  let survivors := (Finset.Icc 1 N).filter (fun n =>
    ∀ m ∈ Finset.Ico 1 ⌈t⌉₊, ¬ D n m)
  have hn' : n ∈ survivors := by
    simp only [survivors, Finset.mem_filter]
    refine ⟨hn, ?_⟩
    intro m hm hd
    exact hmiss ⟨m, (Finset.mem_Ico.mp hm).1, hd,
      Nat.lt_ceil.mp (Finset.mem_Ico.mp hm).2⟩
  have hcard : (1 : ℝ) ≤ survivors.card := by
    exact_mod_cast (Finset.card_pos.mpr ⟨n, hn'⟩)
  have hw : W q N = t * survivors.card :=
    hW q N survivors (fun n => by simp [survivors, t])
  have htpos : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hlarge : t ≤ W q N := by
    rw [hw]
    exact le_mul_of_one_le_right htpos hcard
  exact (Real.rpow_lt_rpow_of_exponent_lt hbase hb).not_ge (hlarge.trans hN)

variable (f : ℕ → ℕ)
variable (hfirst : ∀ n, 1 ≤ n →
  (1 ≤ f n ∧ D n (f n)) ∧ (∀ m, 1 ≤ m → D n m → f n ≤ m))

include hfirst

/-- For returning orbits W is the total weight of a single tail level. -/
theorem rectangle_sum (q : ℚ) (N : ℕ) : W q N =
    ∑ n ∈ Finset.Icc 1 N, if (N : ℝ) ^ (q : ℝ) ≤ (f n : ℝ)
      then (N : ℝ) ^ (q : ℝ) else 0 := by
  let T := (N : ℝ) ^ (q : ℝ)
  let S := (Finset.Icc 1 N).filter (fun n => ∀ m ∈ Finset.Ico 1 ⌈T⌉₊, ¬ D n m)
  rw [hW q N S (fun n => by simp [S, T])]
  simp only [S, T, Finset.natCast_card_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have he : (∀ m ∈ Finset.Ico 1 ⌈T⌉₊, ¬ D n m) ↔ T ≤ (f n : ℝ) := by
    obtain ⟨⟨hf, hd⟩, hmin⟩ := hfirst n (Finset.mem_Icc.mp hn).1
    constructor
    · intro h
      by_contra! hlt
      exact h _ (Finset.mem_Ico.mpr ⟨hf, Nat.lt_ceil.mpr hlt⟩) hd
    · intro h m hm hd'
      have hle : (f n : ℝ) ≤ m := by exact_mod_cast hmin m (Finset.mem_Ico.mp hm).1 hd'
      exact (Nat.lt_ceil.mp (Finset.mem_Ico.mp hm).2).not_ge (h.trans hle)
  dsimp [T] at he
  by_cases h : (N : ℝ) ^ (q : ℝ) ≤ (f n : ℝ)
  · rw [if_pos (he.mpr h), if_pos h, mul_one]
  · rw [if_neg (he.not.mpr h), if_neg h, mul_zero]

end FirstReturn

private theorem first_minimum {n : ℕ}
    (h : ∃ m : ℕ, 1 ≤ m ∧ n ∣ (fun k => ArithmeticFunction.sigma 1 k)^[m] n) :
    (1 ≤ a n ∧ n ∣ (fun k => ArithmeticFunction.sigma 1 k)^[a n] n) ∧
    (∀ m, 1 ≤ m → n ∣ (fun k => ArithmeticFunction.sigma 1 k)^[m] n → a n ≤ m) := by
  let S := {m : ℕ | 1 ≤ m ∧ n ∣ (fun k => ArithmeticFunction.sigma 1 k)^[m] n}
  have hS : S.Nonempty := h
  exact ⟨csInf_mem hS, fun m hm hd => (isLeast_csInf hS).2 (show m ∈ S from ⟨hm, hd⟩)⟩

private theorem covered_by_grid (B x : ℝ) (hB : 1 ≤ B) (hx : 1 ≤ x)
    (L : ℕ) (hcut : x ≤ B ^ L) :
    x ≤ ∑ j ∈ Finset.range (L + 1), if B ^ j ≤ x then B ^ (j + 1) else 0 := by
  induction L with
  | zero => simp [hx, (by simpa using hcut : x ≤ 1).trans hB]
  | succ L ih =>
    rw [Finset.sum_range_succ]
    by_cases h : x ≤ B ^ L
    · exact (ih h).trans (le_add_of_nonneg_right (by split_ifs <;> positivity))
    · have hprev : B ^ L ≤ x := le_of_not_ge h
      have hterm : x ≤ ∑ j ∈ Finset.range (L+1), if B ^ j ≤ x then B ^ (j+1) else 0 := by
        rw [Finset.sum_range_succ, if_pos hprev]
        exact hcut.trans (le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => by
          split_ifs <;> positivity)))
      exact hterm.trans (le_add_of_nonneg_right (by split_ifs <;> positivity))

section Grid

variable (f : ℕ → ℕ) (W : ℚ → ℕ → ℝ)
variable (hw : ∀ q N, W q N =
  ∑ n ∈ Finset.Icc 1 N, if (N : ℝ) ^ (q : ℝ) ≤ (f n : ℝ)
    then (N : ℝ) ^ (q : ℝ) else 0)

include hw

private theorem rectangle_le_total (q : ℚ) (N : ℕ) :
    W q N ≤ ∑ n ∈ Finset.Icc 1 N, (f n : ℝ) := by
  rw [hw]
  exact Finset.sum_le_sum fun n _ => by split_ifs with h <;> first | exact h | positivity

/-- Geometric partition on a fixed mesh. Its cost in the exponent is 1/d. -/
theorem grid_sum_bound (N d : ℕ) (hN : 1 ≤ N) (hd : 0 < d)
    (hcut : ∀ n ∈ Finset.Icc 1 N, 1 ≤ f n ∧ (f n : ℝ) ≤ (N : ℝ) ^ 2) :
    (∑ n ∈ Finset.Icc 1 N, (f n : ℝ)) ≤
      (N : ℝ) ^ (1 / (d : ℝ)) *
        ∑ j ∈ Finset.range (2*d+1), W ((j : ℚ)/d) N := by
  let B := (N : ℝ) ^ (1 / (d : ℝ))
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : 0 ≤ (N : ℝ) := by positivity
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have hB : 1 ≤ B := Real.one_le_rpow hN' (by positivity)
  have hpow (j : ℕ) : B ^ j = (N : ℝ) ^ ((((j : ℚ)/d : ℚ) : ℝ)) := by
    dsimp [B]
    rw [← Real.rpow_mul_natCast hN0]
    push_cast
    congr 1
    ring
  have htop : B ^ (2*d) = (N : ℝ)^2 := by
    rw [hpow]
    push_cast
    rw [mul_div_cancel_right₀ _ hd', Real.rpow_two]
  have hcell (j : ℕ) :
      (∑ n ∈ Finset.Icc 1 N, if B^j ≤ (f n : ℝ) then B^(j+1) else 0) =
        B * W ((j : ℚ)/d) N := by
    rw [hw, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [← hpow, pow_succ]
    split_ifs <;> ring
  calc
    (∑ n ∈ Finset.Icc 1 N, (f n : ℝ)) ≤
        ∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range (2*d+1),
          if B^j ≤ (f n : ℝ) then B^(j+1) else 0 := by
      apply Finset.sum_le_sum
      intro n hn
      apply covered_by_grid B _ hB (by exact_mod_cast (hcut n hn).1)
      rw [htop]
      exact (hcut n hn).2
    _ = B * ∑ j ∈ Finset.range (2*d+1), W ((j : ℚ)/d) N := by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => hcell j)

/-- For any two powers u < v, there is one fixed finite mesh such that
upper bounds N^u on the mesh give a strict upper bound N^v on the sum. -/
theorem finite_power_mesh
    (hcut : ∀ᶠ N : ℕ in atTop, ∀ n ∈ Finset.Icc 1 N,
      1 ≤ f n ∧ (f n : ℝ) ≤ (N : ℝ)^2) {u v : ℝ} (huv : u < v) :
    ∃ G : Finset ℚ, (∀ q ∈ G, q ∈ Set.Icc (0 : ℚ) 2) ∧
      ∀ᶠ N : ℕ in atTop, (∀ q ∈ G, W q N ≤ (N : ℝ)^u) →
        (∑ n ∈ Finset.Icc 1 N, (f n : ℝ)) < (N : ℝ)^v := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr huv)
  let d := k + 1
  have hd : 0 < d := Nat.succ_pos k
  let δ := 1 / (d : ℝ)
  have hδ : δ < v - u := by simpa [δ, d] using hk
  have hgap : 0 < v - (δ + u) := by linarith
  let J := Finset.range (2*d+1)
  let grid := J.image (fun j : ℕ => (j : ℚ)/d)
  refine ⟨grid, ?_, ?_⟩
  · intro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    have hj' : j ≤ 2*d := by simpa [J, Nat.lt_succ_iff] using hj
    exact ⟨by positivity, (div_le_iff₀ (by exact_mod_cast hd : 0 < (d : ℚ))).mpr
      (by exact_mod_cast hj')⟩
  · have hc : ∀ᶠ N : ℕ in atTop, (J.card : ℝ) < (N : ℝ) ^ (v - (δ + u)) :=
      ((tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _
    filter_upwards [hc, hcut, eventually_ge_atTop 1] with N hcN hcutN hN hlevels
    have hpos : 0 < (N : ℝ) := by exact_mod_cast hN
    have hsum : (∑ j ∈ J, W ((j : ℚ)/d) N) ≤ J.card * (N : ℝ)^u := by
      calc
        _ ≤ ∑ _j ∈ J, (N : ℝ)^u := Finset.sum_le_sum (fun j hj =>
          hlevels _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩))
        _ = _ := by simp [nsmul_eq_mul]
    calc
      _ ≤ (N : ℝ)^δ * ∑ j ∈ J, W ((j : ℚ)/d) N :=
        grid_sum_bound f W hw N d hN hd hcutN
      _ ≤ (N : ℝ)^δ * (J.card * (N : ℝ)^u) :=
        mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hpos.le _)
      _ = J.card * (N : ℝ)^(δ+u) := by rw [Real.rpow_add hpos]; ring
      _ < (N : ℝ)^(v-(δ+u)) * (N : ℝ)^(δ+u) :=
        mul_lt_mul_of_pos_right hcN (Real.rpow_pos_of_pos hpos _)
      _ = (N : ℝ)^v := by rw [← Real.rpow_add hpos, sub_add_cancel]

end Grid

private theorem below_log_rate {x X t : ℝ} (hx : 1 < x) (hX : 0 < X) :
    t < Real.log X / Real.log x ↔ x ^ t < X := by
  rw [lt_div_iff₀ (Real.log_pos hx), ← Real.log_rpow (zero_lt_one.trans hx),
    Real.log_lt_log_iff (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _) hX]

private theorem log_rate_below {x X t : ℝ} (hx : 1 < x) (hX : 0 < X) :
    Real.log X / Real.log x < t ↔ X < x ^ t := by
  rw [div_lt_iff₀ (Real.log_pos hx), ← Real.log_rpow (zero_lt_one.trans hx),
    Real.log_lt_log_iff hX (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _)]

/-- The power-scale criteria are also necessary. The finite set in H3 allows
the contributing scale to vary with N. -/
theorem characterization : (H1 ∧ H2 ∧ H3) ↔ type_of% @OMA.S_oeis_a019294.main := by
  let D (n m : ℕ) := n ∣ (fun k => ArithmeticFunction.sigma 1 k)^[m] n
  let W (q : ℚ) (N : ℕ) : ℝ :=
    let T := (N : ℝ) ^ (q : ℝ)
    T * ((Finset.Icc 1 N).filter (fun n => ∀ m ∈ Finset.Ico 1 ⌈T⌉₊,
      ¬ n ∣ (fun k => ArithmeticFunction.sigma 1 k)^[m] n)).card
  let F (N : ℕ) := ∑ n ∈ Finset.Icc 1 N, (a n : ℝ)
  have hW (q : ℚ) (N : ℕ) (S : Finset ℕ)
      (hS : ∀ n, n ∈ S ↔ n ∈ Finset.Icc 1 N ∧
        ∀ m ∈ Finset.Ico 1 ⌈(N : ℝ) ^ (q : ℝ)⌉₊, ¬ D n m) :
      W q N = (N : ℝ) ^ (q : ℝ) * S.card := by
    dsimp only [W]
    apply congrArg (fun A : Finset ℕ => (N : ℝ) ^ (q : ℝ) * (A.card : ℝ))
    ext n
    simp only [Finset.mem_filter, hS, D]
  have hsummand {n N : ℕ} (hn : n ∈ Finset.Icc 1 N) : (a n : ℝ) ≤ F N :=
    Finset.single_le_sum (f := fun i => (a i : ℝ)) (fun i _ => Nat.cast_nonneg _) hn
  have hpos (ht : ∀ n, 1 ≤ n → ∃ m, 1 ≤ m ∧ D n m) {N : ℕ} (hN : 1 ≤ N) :
      0 < F N := by
    have h₁ : 0 < (a 1 : ℝ) := by exact_mod_cast (first_minimum (ht 1 le_rfl)).1.1
    exact h₁.trans_le (hsummand (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩))
  have hrect (ht : ∀ n, 1 ≤ n → ∃ m, 1 ≤ m ∧ D n m) :=
    rectangle_sum D W hW a (fun n hn => first_minimum (ht n hn))
  constructor
  · rintro ⟨⟨b, hb, hupper⟩, hseen, hpersist⟩
    have hcut : ∀ᶠ N : ℕ in atTop, ∀ n ∈ Finset.Icc 1 N,
        ∃ m : ℕ, 1 ≤ m ∧ D n m ∧ (m : ℝ) < (N : ℝ)^2 := by
      simpa using cutoff_of_upper D W hW 2 (b := b) (by norm_num; linarith)
        (hupper 2 (by norm_num))
    have ht : ∀ n, 1 ≤ n → ∃ m, 1 ≤ m ∧ D n m := by
      intro n hn
      obtain ⟨N, hcutN, hnN⟩ := (hcut.and (eventually_ge_atTop n)).exists
      obtain ⟨m, hm, hd, _⟩ := hcutN n (Finset.mem_Icc.mpr ⟨hn, hnN⟩)
      exact ⟨m, hm, hd⟩
    have haCut : ∀ᶠ N : ℕ in atTop, ∀ n ∈ Finset.Icc 1 N,
        1 ≤ a n ∧ (a n : ℝ) ≤ (N : ℝ)^2 := by
      filter_upwards [hcut] with N hN n hn
      obtain ⟨m, hm, hd, hsmall⟩ := hN n hn
      have hmin := first_minimum (ht n (Finset.mem_Icc.mp hn).1)
      exact ⟨hmin.1.1, (show (a n : ℝ) ≤ m by exact_mod_cast hmin.2 m hm hd).trans hsmall.le⟩
    let E : Set ℝ := {s | ∃ r : ℚ, (r : ℝ) = s ∧ ∃ q ∈ Set.Icc (0 : ℚ) 2,
      ∃ᶠ N : ℕ in atTop, (N : ℝ)^(r : ℝ) ≤ W q N}
    have hbound : ∀ s ∈ E, s ≤ (b : ℝ) := by
      rintro _ ⟨r, rfl, q, hq, hfreq⟩
      by_contra! h
      obtain ⟨N, ⟨hsN, hbN⟩, hN⟩ :=
        ((hfreq.and_eventually (hupper q hq)).and_eventually (eventually_ge_atTop 2)).exists
      have hx : 1 < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
      exact (Real.rpow_lt_rpow_of_exponent_lt hx h).not_ge (hsN.trans hbN)
    have hbd : BddAbove E := ⟨b, hbound⟩
    have hne : E.Nonempty := ⟨_, 0, rfl, hseen 0 (by norm_num)⟩
    have hlo : 1.6 ≤ sSup E := by
      by_contra! h
      obtain ⟨s, hs, hs'⟩ := exists_rat_btwn h
      exact hs.not_ge (le_csSup hbd ⟨s, rfl, hseen s hs'⟩)
    refine ⟨ht, sSup E, hlo, (csSup_le hne hbound).trans_lt hb, ?_⟩
    change Tendsto (fun N : ℕ => Real.log (F N) / Real.log N) atTop (𝓝 (sSup E))
    apply tendsto_order.mpr
    constructor
    · intro x hx
      obtain ⟨_, ⟨v, rfl, q, hq, hfreq⟩, hxv⟩ := (lt_csSup_iff hbd hne).mp hx
      obtain ⟨u, hxu, huv⟩ := exists_rat_btwn hxv
      obtain ⟨G, _, hp⟩ := hpersist q hq u v (by exact_mod_cast huv) hfreq
      filter_upwards [hp, eventually_ge_atTop 2] with N hpN hN
      obtain ⟨p, _, hp'⟩ := hpN
      have hbase : 1 < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
      apply (below_log_rate hbase (hpos ht (by omega))).mpr
      exact (Real.rpow_lt_rpow_of_exponent_lt hbase hxu).trans_le
        (hp'.trans (rectangle_le_total a W (hrect ht) p N))
    · intro y hy
      obtain ⟨u, hCu, huy⟩ := exists_rat_btwn hy
      obtain ⟨G, hG, hmesh⟩ := finite_power_mesh a W (hrect ht) haCut huy
      have pointwise (q : ℚ) (hq : q ∈ G) :
          ∀ᶠ N : ℕ in atTop, W q N ≤ (N : ℝ)^(u : ℝ) := by
        have hn : ¬ ∃ᶠ N : ℕ in atTop, (N : ℝ)^(u : ℝ) ≤ W q N :=
          fun hf => hCu.not_ge (le_csSup hbd ⟨u, rfl, q, hG q hq, hf⟩)
        exact (not_frequently.mp hn).mono (fun _ h => (lt_of_not_ge h).le)
      filter_upwards [hmesh, (eventually_all_finset G).mpr pointwise, eventually_ge_atTop 2]
        with N hm hall hN
      have hbase : 1 < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
      exact (log_rate_below hbase (hpos ht (by omega))).mpr (hm hall)
  · rintro ⟨ht, C, hlo, hhi, hlim⟩
    change Tendsto (fun N : ℕ => Real.log (F N) / Real.log N) atTop (𝓝 C) at hlim
    have upper {v : ℝ} (hv : C < v) : ∀ᶠ N : ℕ in atTop, F N < (N : ℝ)^v := by
      filter_upwards [(tendsto_order.mp hlim).2 v hv, eventually_ge_atTop 2] with N h hN
      have hbase : 1 < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
      exact (log_rate_below hbase (hpos ht (by omega))).mp h
    have lower {v : ℝ} (hv : v < C) : ∀ᶠ N : ℕ in atTop, (N : ℝ)^v < F N := by
      filter_upwards [(tendsto_order.mp hlim).1 v hv, eventually_ge_atTop 2] with N h hN
      have hbase : 1 < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
      exact (below_log_rate hbase (hpos ht (by omega))).mp h
    have haCut : ∀ᶠ N : ℕ in atTop, ∀ n ∈ Finset.Icc 1 N,
        1 ≤ a n ∧ (a n : ℝ) ≤ (N : ℝ)^2 := by
      filter_upwards [upper (v := 2) (by linarith)] with N hN n hn
      rw [Real.rpow_two] at hN
      exact ⟨(first_minimum (ht n (Finset.mem_Icc.mp hn).1)).1.1, (hsummand hn).trans hN.le⟩
    have stable {u : ℝ} (hu : u < C) :
        ∃ G : Finset ℚ, (∀ p ∈ G, p ∈ Set.Icc (0 : ℚ) 2) ∧
          ∀ᶠ N : ℕ in atTop, ∃ p ∈ G, (N : ℝ)^u ≤ W p N := by
      obtain ⟨v, huv, hv⟩ := exists_between hu
      obtain ⟨G, hG, hmesh⟩ := finite_power_mesh a W (hrect ht) haCut huv
      refine ⟨G, hG, ?_⟩
      filter_upwards [hmesh, lower hv] with N hme hlow
      by_contra! h
      exact (hme (fun q hq => (h q hq).le)).not_ge hlow.le
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨b, hb, hb'⟩ := exists_rat_btwn hhi
      exact ⟨b, hb', fun q _ => (upper hb).mono fun N h =>
        (rectangle_le_total a W (hrect ht) q N).trans h.le⟩
    · intro s hs
      obtain ⟨G, hG, hp⟩ := stable (hs.trans_le hlo)
      by_contra hnone
      have each (q : ℚ) (hq : q ∈ G) : ∀ᶠ N : ℕ in atTop, ¬ (N : ℝ)^(s : ℝ) ≤ W q N :=
        not_frequently.mp (fun hf => hnone ⟨q, hG q hq, hf⟩)
      obtain ⟨N, ⟨q, hq, hw⟩, hall⟩ := (hp.and ((eventually_all_finset G).mpr each)).exists
      exact hall q hq hw
    · intro q hq u v huv hf
      apply stable
      apply (show (u : ℝ) < (v : ℝ) by exact_mod_cast huv).trans_le
      by_contra! h
      obtain ⟨N, hvN, hN⟩ := (hf.and_eventually (upper h)).exists
      exact hN.not_ge (hvN.trans (rectangle_le_total a W (hrect ht) q N))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a019294.main := by
  intro h₁ h₂ h₃
  exact characterization.mp ⟨h₁, h₂, h₃⟩

end OMA.R_oeis_a019294_R1
