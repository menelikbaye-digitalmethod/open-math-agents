import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_83_R1_H1_R1

open Finset

namespace OMA_DDT

lemma fiber (N a : ℕ) (ha : 0 < a) :
    ((Icc 1 N).filter (fun b => a * b ≤ N)).card = N / a := by
  have : (Icc 1 N).filter (fun b => a * b ≤ N) = Icc 1 (N / a) := by
    ext b
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, (Nat.le_div_iff_mul_le ha).2 (by rw [mul_comm]; exact h3)⟩
    · rintro ⟨h1, h2⟩
      have h4 := (Nat.le_div_iff_mul_le ha).1 h2
      refine ⟨⟨h1, le_trans h2 (Nat.div_le_self _ _)⟩, ?_⟩
      rw [mul_comm]; exact h4
  rw [this]; simp

lemma card_rect (N s : ℕ) (hs : s ≤ N) :
    ((Icc 1 s ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)).card
      = ∑ a ∈ Icc 1 s, N / a := by
  rw [card_filter, sum_product]
  refine sum_congr rfl (fun a ha => ?_)
  rw [← card_filter]
  have ha' := mem_Icc.mp ha
  exact fiber N a (by omega)

lemma card_rect' (N s : ℕ) (hs : s ≤ N) :
    ((Icc 1 N ×ˢ Icc 1 s).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)).card
      = ∑ a ∈ Icc 1 s, N / a := by
  rw [card_filter, sum_product_right]
  refine sum_congr rfl (fun b hb => ?_)
  rw [← card_filter]
  have hb' := mem_Icc.mp hb
  rw [← fiber N b (by omega)]
  congr 1
  ext a
  simp [mul_comm]

lemma hyper (N : ℕ) :
    ∑ n ∈ Icc 1 N, N / n + Nat.sqrt N * Nat.sqrt N
      = 2 * ∑ d ∈ Icc 1 (Nat.sqrt N), N / d := by
  set s := Nat.sqrt N with hsdef
  have hss : s * s ≤ N := Nat.sqrt_le N
  have hlt : N < (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
  have hsN : s ≤ N := le_trans (Nat.le_mul_self s) hss
  set A := (Icc 1 s ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)
  set B := (Icc 1 N ×ˢ Icc 1 s).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)
  set P := (Icc 1 N ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)
  have hP : P.card = ∑ n ∈ Icc 1 N, N / n := card_rect N N le_rfl
  have hU : A ∪ B = P := by
    ext ⟨a, b⟩
    simp only [A, B, P, mem_union, mem_filter, mem_product, mem_Icc]
    constructor
    · rintro (⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ | ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩)
      · exact ⟨⟨⟨h1, by omega⟩, h3, h4⟩, h5⟩
      · exact ⟨⟨⟨h1, h2⟩, h3, by omega⟩, h5⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
      by_cases has : a ≤ s
      · exact Or.inl ⟨⟨⟨h1, has⟩, h3, h4⟩, h5⟩
      · by_cases hbs : b ≤ s
        · exact Or.inr ⟨⟨⟨h1, h2⟩, h3, hbs⟩, h5⟩
        · exfalso
          push_neg at has hbs
          have : (s + 1) * (s + 1) ≤ a * b := Nat.mul_le_mul has hbs
          omega
  have hI : A ∩ B = Icc 1 s ×ˢ Icc 1 s := by
    ext ⟨a, b⟩
    simp only [A, B, mem_inter, mem_filter, mem_product, mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, ⟨⟨h6, h7⟩, h8, h9⟩, h10⟩
      exact ⟨⟨h1, h2⟩, h8, h9⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have : a * b ≤ s * s := Nat.mul_le_mul h2 h4
      exact ⟨⟨⟨⟨h1, h2⟩, h3, by omega⟩, by omega⟩, ⟨⟨h1, by omega⟩, h3, h4⟩, by omega⟩
  have key := card_union_add_card_inter A B
  rw [hU, hI, card_product, hP, card_rect N s hsN, card_rect' N s hsN] at key
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at key
  omega

end OMA_DDT

lemma OMA_DDT.small (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    |x * (Real.log x + 2 * Real.eulerMascheroniConstant - 1)| ≤ 12 * (Real.sqrt x + 1) := by
  have h1 := Real.abs_log_mul_self_lt x hx hx1.le
  have g1 := Real.one_half_lt_eulerMascheroniConstant
  have g2 := Real.eulerMascheroniConstant_lt_two_thirds
  have e : x * (Real.log x + 2 * Real.eulerMascheroniConstant - 1)
      = Real.log x * x + x * (2 * Real.eulerMascheroniConstant - 1) := by ring
  have h2 : |x * (2 * Real.eulerMascheroniConstant - 1)| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith
  have hs := Real.sqrt_nonneg x
  rw [e]
  calc _ ≤ |Real.log x * x| + |x * (2 * Real.eulerMascheroniConstant - 1)| := abs_add_le _ _
    _ ≤ 12 * (Real.sqrt x + 1) := by linarith

set_option maxHeartbeats 1000000 in
theorem OMA_DDT.ddt : ∃ K : ℝ, ∀ x : ℝ, 0 < x →
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ)) -
      x * (Real.log x + 2 * Real.eulerMascheroniConstant - 1)| ≤ K * (Real.sqrt x + 1) := by
  refine ⟨12, fun x hx => ?_⟩
  set N := ⌊x⌋₊ with hN
  have hsum : ∑ n ∈ Icc 1 N, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ)
      = ((∑ n ∈ Icc 1 N, N / n : ℕ) : ℝ) := by
    have h := ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div N
    have e : Ioc 0 N = Icc 1 N := by ext n; simp only [mem_Ioc, mem_Icc]; omega
    rw [e] at h
    rw [← h, Nat.cast_sum]
  rw [hsum]
  rcases lt_or_ge x 1 with hx1 | hx1
  · have hN0 : N = 0 := Nat.floor_eq_zero.mpr hx1
    rw [hN0]
    simp only [Icc_eq_empty_of_lt one_pos, sum_empty, Nat.cast_zero, zero_sub, abs_neg]
    exact OMA_DDT.small x hx hx1
  -- main case
  set s := Nat.sqrt N with hs
  have hN1 : 1 ≤ N := Nat.one_le_floor_iff x |>.mpr hx1
  have hs1 : 1 ≤ s := Nat.le_sqrt.mpr (by simpa using hN1)
  have hsR1 : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hsR0 : (0 : ℝ) < s := by linarith
  set r := Real.sqrt x with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg x
  have hrr : r * r = x := Real.mul_self_sqrt hx.le
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx.le
  have hxN : x < N + 1 := Nat.lt_floor_add_one x
  have hsr : (s : ℝ) ≤ r := by
    calc (s : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
      _ ≤ r := Real.sqrt_le_sqrt hNx
  have hrs : r < s + 1 := by
    rw [hr, Real.sqrt_lt' (by linarith)]
    have h1 : N < (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
    have h2 : ((N : ℕ) : ℝ) + 1 ≤ ((s : ℝ) + 1) * ((s : ℝ) + 1) := by exact_mod_cast h1
    nlinarith
  -- hyperbola identity
  have hyp := OMA_DDT.hyper N
  rw [← hs] at hyp
  have hypR : ((∑ n ∈ Icc 1 N, N / n : ℕ) : ℝ) + (s : ℝ) * s
      = 2 * ∑ d ∈ Icc 1 s, ((N / d : ℕ) : ℝ) := by
    have := congrArg (fun m : ℕ => (m : ℝ)) hyp
    push_cast at this ⊢
    linarith
  -- harmonic sum
  set H : ℝ := ∑ d ∈ Icc 1 s, (1 : ℝ) / d with hH
  have hHh : H = (harmonic s : ℝ) := by
    rw [hH, harmonic_eq_sum_Icc]
    simp only [one_div, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  set T : ℝ := ∑ d ∈ Icc 1 s, ((N / d : ℕ) : ℝ) with hT
  have hTup : T ≤ x * H := by
    rw [hT, hH, mul_sum]
    refine sum_le_sum (fun d hd => ?_)
    have hd := (mem_Icc.mp hd).1
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have e : ((N / d : ℕ) : ℝ) = (⌊x / d⌋₊ : ℝ) := by rw [Nat.floor_div_natCast]
    rw [e, mul_one_div]
    exact Nat.floor_le (div_nonneg hx.le hdR.le)
  have hTlo : x * H - s ≤ T := by
    have h1 : x * H - s = ∑ d ∈ Icc 1 s, (x * (1 / (d : ℝ)) - 1) := by
      rw [sum_sub_distrib, ← mul_sum, ← hH]; simp
    rw [h1, hT]
    refine sum_le_sum (fun d hd => ?_)
    have hd := (mem_Icc.mp hd).1
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have e : ((N / d : ℕ) : ℝ) = (⌊x / d⌋₊ : ℝ) := by rw [Nat.floor_div_natCast]
    rw [e, mul_one_div]
    have := Nat.lt_floor_add_one (x / d)
    linarith
  -- Euler-Mascheroni bounds
  have hg1 : Real.eulerMascheroniConstant < H - Real.log s := by
    have := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' s
    rw [Real.eulerMascheroniSeq', if_neg (by omega)] at this
    rw [hHh]; exact this
  have hg2 : H - Real.log (s + 1) < Real.eulerMascheroniConstant := by
    have := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant s
    rw [Real.eulerMascheroniSeq] at this
    rw [hHh]; exact_mod_cast this
  have hlog1 : Real.log (s + 1) - Real.log s ≤ 1 / s := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (s + 1) / s by positivity)
    have e : ((s : ℝ) + 1) / s - 1 = 1 / s := by field_simp; ring
    linarith
  have hlog2 : Real.log r - Real.log s ≤ (r - s) / s := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < r / s by
      apply div_pos _ hsR0; linarith)
    have e : r / s - 1 = (r - s) / s := by field_simp
    linarith
  have hlog3 : Real.log s ≤ Real.log r := Real.log_le_log hsR0 hsr
  have hlogx : Real.log x = 2 * Real.log r := by
    rw [hr, Real.log_sqrt hx.le]; ring
  set L := Real.log r - Real.log s with hL
  set ε := H - Real.log s - Real.eulerMascheroniConstant with hε
  have hL0 : 0 ≤ L := by linarith
  have hsL : s * L ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hlog2 hsR0.le
    rw [mul_div_cancel₀ _ hsR0.ne'] at h
    linarith
  have hε0 : 0 < ε := by linarith
  have hsε : s * ε ≤ 1 := by
    have h : ε ≤ 1 / s := by linarith
    have h2 := mul_le_mul_of_nonneg_left h hsR0.le
    rw [mul_one_div_cancel hsR0.ne'] at h2
    exact h2
  have hx2 : x ≤ 2 * r * s := by nlinarith
  have hxL : x * L ≤ 2 * r := by
    have h : s * (x * L) ≤ s * (2 * r) := by nlinarith
    exact le_of_mul_le_mul_left h hsR0
  have hxε : x * ε ≤ 2 * r := by
    have h : s * (x * ε) ≤ s * (2 * r) := by nlinarith
    exact le_of_mul_le_mul_left h hsR0
  have hxL0 : 0 ≤ x * L := mul_nonneg hx.le hL0
  have hxε0 : 0 ≤ x * ε := mul_nonneg hx.le hε0.le
  have hss : (s : ℝ) * s ≤ r * r := mul_le_mul hsr hsr hsR0.le hr0
  have hsq0 : 0 ≤ x - s * s := by linarith
  have hsq1 : (r - s) * (r + s) ≤ 1 * (r + s) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hsq : x - s * s ≤ 2 * r := by
    have e : x - s * s = (r - s) * (r + s) := by rw [← hrr]; ring
    rw [e]; linarith
  -- assemble
  have hE : ((∑ n ∈ Icc 1 N, N / n : ℕ) : ℝ) -
      x * (Real.log x + 2 * Real.eulerMascheroniConstant - 1)
      = 2 * (T - x * H) - 2 * (x * L) + 2 * (x * ε) + (x - s * s) := by
    rw [hlogx]
    have : ((∑ n ∈ Icc 1 N, N / n : ℕ) : ℝ) = 2 * T - s * s := by linarith
    rw [this, hL, hε]; ring
  rw [hE, abs_le]
  constructor <;> linarith

theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_83_R1_H1_R1.H2 :=
  OMA_DDT.ddt
