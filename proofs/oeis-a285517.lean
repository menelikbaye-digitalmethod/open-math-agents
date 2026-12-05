import OMAStatements.S_oeis_a285517
import Mathlib

/-!
Proof of the golden ratio limit for A285517. The iterates of 0 -> 11, 1 -> 0011 are doublings
of the iterates h k of f : 0 -> 11, 1 -> 0101 applied to the word 1, so A285515 is the limit
of the odd iterates of f. With phi the golden ratio and mu = 1 - sqrt 5, the weight
psi(w) = (number of 1s) - phi (number of 0s) satisfies psi(f w) = mu psi(w). A prefix of f(l)
of length n is f of a prefix of l of length at most n/2 plus at most 4 letters, which gives
|psi| of a prefix of length n < 2^j at most 32 ((5/4)^j - 1), as |mu| ≤ 5/4. Hence the number
of 1s among the first n letters is n phi/(1+phi) + o(n), and the n-th 1 sits at n (1+phi)/phi
+ o(n) = n phi + o(n).
-/

namespace OMA.P_oeis_a285517

open OMA.S_oeis_a285517 Filter Topology

/-- The morphism 0 -> 11, 1 -> 0101. -/
def f : ℕ → List ℕ
  | 0 => [1, 1]
  | _ => [0, 1, 0, 1]

/-- Iterates of f on the word 1. -/
def h : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => (h k).flatMap f

/-- Doubling of every letter. -/
def dbl (l : List ℕ) : List ℕ := l.flatMap (fun x => [x, x])

theorem dbl_cons (x : ℕ) (l : List ℕ) : dbl (x :: l) = x :: x :: dbl l := rfl

theorem sub_dbl (l : List ℕ) : (dbl l).flatMap sub = dbl (l.flatMap f) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [dbl_cons, List.flatMap_cons, List.flatMap_cons, ih, List.flatMap_cons]
    simp only [dbl, List.flatMap_append, ← List.append_assoc]
    congr 1
    rcases x with _ | x <;> rfl

theorem iter_dbl (k : ℕ) : iter (k + 1) = dbl (h k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (iter (k + 1)).flatMap sub = dbl ((h k).flatMap f)
    rw [ih, sub_dbl]

theorem collapse_dbl (l : List ℕ) (hl : ∀ x ∈ l, x ≤ 1) : collapse (dbl l) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx : x ≤ 1 := hl x (by simp)
    have ih' := ih (fun y hy => hl y (by simp [hy]))
    rw [dbl_cons]
    obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
    · simp [collapse, ih']
    · simp [collapse, ih']

theorem h_letters (k : ℕ) : ∀ x ∈ h k, x ≤ 1 := by
  cases k with
  | zero => simp [h]
  | succ k =>
    intro x hx
    simp only [h, List.mem_flatMap] at hx
    obtain ⟨y, _, hy⟩ := hx
    rcases y with _ | y <;> simp [f] at hy <;> omega

theorem take_dbl (l : List ℕ) (n : ℕ) : (dbl l).take (2 * n) = dbl (l.take n) := by
  induction l generalizing n with
  | nil => simp [dbl]
  | cons x l ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [dbl_cons, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, List.take_succ_cons,
        List.take_succ_cons, ih, List.take_succ_cons, dbl_cons]

theorem len_flatMap_f (l : List ℕ) : 2 * l.length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hf : 2 ≤ (f x).length := by rcases x with _ | x <;> simp [f]
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem len_h (k : ℕ) : 2 ^ k ≤ (h k).length := by
  induction k with
  | zero => simp [h]
  | succ k ih =>
    have := len_flatMap_f (h k)
    show 2 ^ (k + 1) ≤ ((h k).flatMap f).length
    rw [pow_succ]; omega

theorem len_dbl (l : List ℕ) : (dbl l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [dbl_cons]; simp [ih]; ring

theorem len_iter (k : ℕ) : k + 1 ≤ (iter (2 * k)).length := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [iter]
  · rw [show 2 * k = (2 * k - 1) + 1 by omega, iter_dbl, len_dbl]
    have h1 := len_h (2 * k - 1)
    have h2 : k < 2 ^ (2 * k - 1) := by
      calc k < 2 ^ k := Nat.lt_two_pow_self
        _ ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

theorem flatMap_prefix {g : ℕ → List ℕ} {l1 l2 : List ℕ} (hp : l1 <+: l2) :
    l1.flatMap g <+: l2.flatMap g := by
  obtain ⟨t, rfl⟩ := hp
  rw [List.flatMap_append]
  exact List.prefix_append _ _

theorem iter_step (k : ℕ) : iter (2 * k) <+: iter (2 * (k + 1)) := by
  induction k with
  | zero => exact ⟨[0, 1, 1, 0, 0, 1, 1], rfl⟩
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by ring]
    exact flatMap_prefix (flatMap_prefix ih)

theorem iter_chain (k d : ℕ) : iter (2 * k) <+: iter (2 * (k + d)) := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih => exact ih.trans (iter_step (k + d))

theorem h_step (k : ℕ) : h (2 * k + 1) <+: h (2 * (k + 1) + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring,
      show 2 * (k + 1 + 1) + 1 = 2 * (k + 1) + 1 + 2 by ring]
    exact flatMap_prefix (flatMap_prefix ih)

theorem h_chain (k d : ℕ) : h (2 * k + 1) <+: h (2 * (k + d) + 1) := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih => exact ih.trans (h_step (k + d))

theorem b_eq (i K : ℕ) (hK : i + 1 ≤ K) : b (i + 1) = (iter (2 * K)).getD i 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, K = i + 1 + d := ⟨K - (i + 1), by omega⟩
  obtain ⟨t, ht⟩ := iter_chain (i + 1) d
  unfold b
  rw [← ht, Nat.add_sub_cancel]
  exact (List.getD_append _ _ _ _ (by have := len_iter (i + 1); omega)).symm

theorem prefix_b (n : ℕ) :
    (List.range (2 * n)).map (fun i => b (i + 1)) = (iter (2 * (2 * n))).take (2 * n) := by
  have hl := len_iter (2 * n)
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_take]
    simp only [List.length_map, List.length_range] at h1
    rw [b_eq i (2 * n) (by omega), List.getD_eq_getElem _ _ (by omega)]

theorem c_form (n : ℕ) (hn : 1 ≤ n) : c n = (h (4 * n - 1)).getD (n - 1) 0 := by
  unfold c
  rw [prefix_b, show 2 * (2 * n) = (4 * n - 1) + 1 by omega, iter_dbl, take_dbl,
    collapse_dbl _ (fun x hx => h_letters _ x (List.mem_of_mem_take hx))]
  have := len_h (4 * n - 1)
  have h2 : n < 2 ^ (4 * n - 1) := by
    calc n < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ 2 ^ (4 * n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega),
    List.getElem_take]

theorem c_stable (m n : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ n) :
    c m = (h (4 * n - 1)).getD (m - 1) 0 := by
  rw [c_form m h1]
  obtain ⟨t, ht⟩ := h_chain (2 * m - 1) (2 * (n - m))
  rw [show 4 * n - 1 = 2 * (2 * m - 1 + 2 * (n - m)) + 1 by omega, ← ht,
    show 4 * m - 1 = 2 * (2 * m - 1) + 1 by omega]
  have := len_h (2 * (2 * m - 1) + 1)
  have h3 : m < 2 ^ (2 * (2 * m - 1) + 1) := by
    calc m < 2 ^ m := Nat.lt_two_pow_self
      _ ≤ 2 ^ (2 * (2 * m - 1) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact (List.getD_append _ _ _ _ (by omega)).symm

/-- The golden ratio. -/
noncomputable def φ : ℝ := (1 + Real.sqrt 5) / 2

/-- The second eigenvalue. -/
noncomputable def μ : ℝ := 1 - Real.sqrt 5

theorem sq5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)

theorem s5_lo : 2 ≤ Real.sqrt 5 := by
  rw [show (2 : ℝ) = Real.sqrt 4 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by norm_num)

theorem s5_hi : Real.sqrt 5 ≤ 9 / 4 := by
  rw [show (9 / 4 : ℝ) = Real.sqrt ((9 / 4) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by norm_num)

theorem φ_pos : 0 < φ := by unfold φ; linarith [s5_lo]

theorem φ_le : φ ≤ 2 := by unfold φ; linarith [s5_hi]

theorem μ_abs : |μ| ≤ 5 / 4 := by
  unfold μ; rw [abs_le]; constructor <;> linarith [s5_lo, s5_hi]

/-- The weight: number of 1s minus phi times number of 0s. -/
noncomputable def ψ (l : List ℕ) : ℝ := (l.map (fun x => if x = 0 then -φ else 1)).sum

theorem ψ_append (l1 l2 : List ℕ) : ψ (l1 ++ l2) = ψ l1 + ψ l2 := by
  simp [ψ]

theorem ψ_abs_le (l : List ℕ) : |ψ l| ≤ 2 * l.length := by
  induction l with
  | nil => simp [ψ]
  | cons x l ih =>
    have h : ψ (x :: l) = ψ [x] + ψ l := ψ_append [x] l
    rw [h, List.length_cons]
    have hx : |ψ [x]| ≤ 2 := by
      have := φ_pos; have := φ_le
      by_cases hx : x = 0
      · simp [ψ, hx, abs_of_pos φ_pos]; linarith
      · simp [ψ, hx]
    have := abs_add_le (ψ [x]) (ψ l)
    push_cast
    linarith

theorem ψ_f (x : ℕ) : ψ (f x) = μ * ψ [x] := by
  have := sq5
  rcases x with _ | x
  · simp [ψ, f, μ, φ]; nlinarith
  · simp [ψ, f, μ, φ]; ring

theorem step (l : List ℕ) (n : ℕ) :
    ∃ m, 2 * m ≤ n ∧ |ψ ((l.flatMap f).take n) - μ * ψ (l.take m)| ≤ 8 := by
  induction l generalizing n with
  | nil => exact ⟨0, by omega, by simp [ψ]⟩
  | cons x l ih =>
    have h2 : 2 ≤ (f x).length := by rcases x with _ | x <;> simp [f]
    have h4 : (f x).length ≤ 4 := by rcases x with _ | x <;> simp [f]
    rw [List.flatMap_cons, List.take_append]
    by_cases hn : n ≤ (f x).length
    · refine ⟨0, by omega, ?_⟩
      have h0 : n - (f x).length = 0 := by omega
      rw [h0]
      have hψ0 : ψ [] = 0 := by simp [ψ]
      simp only [List.take_zero, List.append_nil, hψ0, mul_zero, sub_zero]
      have h1 := ψ_abs_le ((f x).take n)
      have h3 : (((f x).take n).length : ℝ) ≤ 4 := by
        rw [List.length_take]; exact_mod_cast (show min n (f x).length ≤ 4 by omega)
      linarith
    · obtain ⟨m, hm, hb⟩ := ih (n - (f x).length)
      refine ⟨m + 1, by omega, ?_⟩
      rw [List.take_of_length_le (by omega), ψ_append, List.take_succ_cons,
        show x :: l.take m = [x] ++ l.take m from rfl, ψ_append, ψ_f]
      have : μ * ψ [x] + ψ (List.take (n - (f x).length) (l.flatMap f)) -
          μ * (ψ [x] + ψ (List.take m l)) =
          ψ (List.take (n - (f x).length) (l.flatMap f)) - μ * ψ (List.take m l) := by ring
      rw [this]
      exact hb

/-- The bound function. -/
noncomputable def T (j : ℕ) : ℝ := 32 * ((5 / 4 : ℝ) ^ j - 1)

theorem T_succ (j : ℕ) : T (j + 1) = 5 / 4 * T j + 8 := by
  unfold T; rw [pow_succ]; ring

theorem T_nonneg (j : ℕ) : 0 ≤ T j := by
  unfold T
  have : (1 : ℝ) ≤ (5 / 4) ^ j := one_le_pow₀ (by norm_num)
  linarith

theorem bound (k j n : ℕ) (hn : n < 2 ^ j) : |ψ ((h k).take n)| ≤ T j := by
  induction k generalizing n j with
  | zero =>
    rcases j with _ | j
    · rw [show n = 0 by simpa using hn]; simp [ψ, T]
    · have h1 := ψ_abs_le ((h 0).take n)
      have h2 : (((h 0).take n).length : ℝ) ≤ 1 := by
        rw [List.length_take]; exact_mod_cast (show min n (h 0).length ≤ 1 by simp [h])
      have h3 : T (j + 1) ≥ 8 := by rw [T_succ]; have := T_nonneg j; linarith
      linarith
  | succ k ih =>
    rcases j with _ | j
    · rw [show n = 0 by simpa using hn]; simp [ψ, T]
    · obtain ⟨m, hm, hb⟩ := step (h k) n
      have hm' : m < 2 ^ j := by rw [pow_succ] at hn; omega
      have hi := ih j m hm'
      show |ψ (((h k).flatMap f).take n)| ≤ T (j + 1)
      rw [T_succ]
      have e1 : |μ * ψ ((h k).take m)| ≤ 5 / 4 * T j := by
        rw [abs_mul]
        exact mul_le_mul μ_abs hi (abs_nonneg _) (by norm_num)
      have := abs_sub_abs_le_abs_sub (ψ (((h k).flatMap f).take n)) (μ * ψ ((h k).take m))
      linarith

/-- The predicate of A285517. -/
abbrev p (m : ℕ) : Prop := 0 < m ∧ c m = 1

/-- Number of 1s among c 1, ..., c n. -/
noncomputable def N1 (n : ℕ) : ℕ := Nat.count p (n + 1)

theorem cnt (L : List ℕ) (hL : ∀ x ∈ L, x ≤ 1) (n : ℕ) (hlen : n ≤ L.length)
    (hw : ∀ m, 1 ≤ m → m ≤ n → c m = L.getD (m - 1) 0) :
    ψ (L.take n) = (1 + φ) * N1 n - φ * n := by
  induction n with
  | zero =>
    have : N1 0 = 0 := by
      unfold N1; rw [Nat.count_succ]; simp [p]
    simp [this, ψ]
  | succ n ih =>
    have ih' := ih (by omega) (fun m h1 h2 => hw m h1 (by omega))
    have hx : L[n]? = some (L.getD n 0) := by
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem?_eq_getElem (by omega)]
    have hmem : L.getD n 0 ∈ L := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have hle := hL _ hmem
    have hc := hw (n + 1) (by omega) le_rfl
    simp only [Nat.add_sub_cancel] at hc
    have hN : N1 (n + 1) = N1 n + if c (n + 1) = 1 then 1 else 0 := by
      unfold N1; rw [Nat.count_succ]; simp [p]
    rw [List.take_add_one, ψ_append, ih', hx, hN, hc]
    simp only [Option.toList_some]
    generalize L.getD n 0 = x at hle
    obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
    · simp [ψ]; ring
    · simp [ψ]; ring

theorem disc (n : ℕ) (hn : 1 ≤ n) :
    |(1 + φ) * N1 n - φ * n| ≤ 40 * (5 / 4 : ℝ) ^ Nat.log 2 n := by
  have hl := len_h (4 * n - 1)
  have h2 : n < 2 ^ (4 * n - 1) := by
    calc n < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ 2 ^ (4 * n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [← cnt (h (4 * n - 1)) (h_letters _) n (by omega) (fun m h1 h2 => c_stable m n h1 h2)]
  refine (bound (4 * n - 1) (Nat.log 2 n + 1) n (Nat.lt_pow_succ_log_self (by norm_num) n)).trans ?_
  unfold T
  rw [pow_succ]
  have : (0 : ℝ) ≤ (5 / 4) ^ Nat.log 2 n := by positivity
  linarith

theorem log_tend : Tendsto (fun n : ℕ => Nat.log 2 n) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨2 ^ b, fun n hn => Nat.le_log_of_pow_le (by norm_num) hn⟩

theorem N1_lim : Tendsto (fun n : ℕ => (N1 n : ℝ) / n) atTop (𝓝 (φ / (1 + φ))) := by
  have hφ := φ_pos
  have hg : Tendsto (fun n : ℕ => 40 * (5 / 8 : ℝ) ^ Nat.log 2 n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 5 / 8)
      (by norm_num)).comp log_tend
    simpa using this.const_mul 40
  have hD : Tendsto (fun n : ℕ => ((1 + φ) * N1 n - φ * n) / n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hg
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hp : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hn', div_le_iff₀ hn']
    have h5 : (5 / 8 : ℝ) ^ Nat.log 2 n * 2 ^ Nat.log 2 n = (5 / 4) ^ Nat.log 2 n := by
      rw [← mul_pow]; norm_num
    have h6 : (0 : ℝ) ≤ (5 / 8) ^ Nat.log 2 n := by positivity
    calc |(1 + φ) * N1 n - φ * n| ≤ 40 * (5 / 4 : ℝ) ^ Nat.log 2 n := disc n hn
      _ = 40 * (5 / 8 : ℝ) ^ Nat.log 2 n * 2 ^ Nat.log 2 n := by rw [← h5]; ring
      _ ≤ 40 * (5 / 8 : ℝ) ^ Nat.log 2 n * n := by gcongr
  have := (hD.add_const φ).div_const (1 + φ)
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem p_inf : (Set.ofPred p).Infinite := by
  intro hfin
  have hφ := φ_pos
  have hC : ∀ n, N1 n ≤ hfin.toFinset.card := fun n => Nat.count_le_card hfin _
  have h0 : Tendsto (fun n : ℕ => (hfin.toFinset.card : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hle : φ / (1 + φ) ≤ 0 := by
    refine le_of_tendsto_of_tendsto' N1_lim h0 fun n => ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast hC n) (by positivity)
  have : 0 < φ / (1 + φ) := by positivity
  linarith

theorem final : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 ((1 + Real.sqrt 5) / 2)) := by
  have hφ := φ_pos
  have hpa : ∀ n, p (a n) := fun n => Nat.nth_mem_of_infinite p_inf _
  have hN : ∀ n, 1 ≤ n → N1 (a n) = n := by
    intro n hn
    unfold N1 a
    rw [Nat.count_succ, Nat.count_nth_of_infinite p_inf, if_pos (Nat.nth_mem_of_infinite p_inf _)]
    omega
  have hat : Tendsto a atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B => ⟨B + 1, fun n hn => ?_⟩
    have : n - 1 ≤ a n := Nat.le_nth fun hf => absurd hf p_inf
    omega
  have hlim := (N1_lim.comp hat).inv₀ (ne_of_gt (by positivity))
  have hval : (φ / (1 + φ))⁻¹ = (1 + Real.sqrt 5) / 2 := by
    have := sq5
    unfold φ
    rw [inv_div]
    have h1 : (1 + Real.sqrt 5) / 2 ≠ 0 := by linarith [s5_lo]
    field_simp
    nlinarith
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have ha0 : (a n : ℝ) ≠ 0 := by have := (hpa n).1; positivity
  simp only [Function.comp, hN n hn, inv_div]

end OMA.P_oeis_a285517

theorem OMA.solution : type_of% @OMA.S_oeis_a285517.main := OMA.P_oeis_a285517.final
