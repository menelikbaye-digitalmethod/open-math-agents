import OMAStatements.S_oeis_a246138

/-!
Formalization of the A246138 part of Lien-Hung Su's paper
*Exact Ratio and Root-Ratio Monotonicity for Two Binomial-Sum Sequences*
(doi:10.5281/zenodo.23787599).
-/

open OMA.S_oeis_a246138
open Finset Filter Topology

private def term (n k : ℕ) : ℚ :=
  (n.choose k : ℚ)^2 * ((2*k).choose k : ℚ) / (2 * (k : ℚ) - 1)

private theorem term_zero {n k : ℕ} (h : n < k) : term n k = 0 := by
  simp [term, Nat.choose_eq_zero_of_lt h]

private theorem term_down (n k : ℕ) :
    ((n : ℚ) + 1)^2 * term n k = ((n : ℚ) + 1 - k)^2 * term (n+1) k := by
  by_cases h : k ≤ n+1
  · have hc := congrArg (fun v : ℕ => (v : ℚ)) (Nat.choose_mul_succ_eq n k)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h] at hc
    unfold term
    rw [show ((n : ℚ)+1)^2 * ((n.choose k : ℚ)^2 * ((2*k).choose k : ℚ) /
        (2 * (k : ℚ) - 1)) =
        (((n.choose k : ℚ) * ((n : ℚ)+1))^2 * ((2*k).choose k : ℚ) /
        (2 * (k : ℚ) - 1)) by ring, hc]
    ring
  · rw [term_zero (by omega : n < k), term_zero (by omega : n+1 < k)]
    simp

private theorem term_next (n k : ℕ) (h : k ≤ n) :
    ((k : ℚ)+1)^3 * term n (k+1) =
      2 * (2*(k : ℚ)-1) * ((n : ℚ)-k)^2 * term n k := by
  have hk : (k : ℚ) + 1 ≠ 0 := by positivity
  have hd : 2 * (k : ℚ) - 1 ≠ 0 := by
    rcases k with _ | k
    · norm_num
    · push_cast
      have hk_nonneg : (0 : ℚ) ≤ (k : ℚ) := by positivity
      exact ne_of_gt (by linarith)
  have hc := congrArg (fun v : ℕ => (v : ℚ)) (Nat.choose_succ_right_eq n k)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h] at hc
  have hb := congrArg (fun v : ℕ => (v : ℚ)) (Nat.succ_mul_centralBinom_succ k)
  simp only [Nat.centralBinom, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at hb
  have hchoose : (n.choose (k+1) : ℚ) = (n.choose k : ℚ) * ((n : ℚ)-k) / ((k : ℚ)+1) :=
    (eq_div_iff hk).mpr hc
  have hbinom : ((2*(k+1)).choose (k+1) : ℚ) =
      2 * (2 * (k : ℚ)+1) * ((2*k).choose k : ℚ) / ((k : ℚ)+1) :=
    (eq_div_iff hk).mpr (by simpa [mul_comm ((k : ℚ)+1)] using hb)
  simp only [term, hchoose, hbinom, Nat.cast_add, Nat.cast_one]
  rw [show 2 * ((k : ℚ) + 1) - 1 = 2 * (k : ℚ) + 1 by ring]
  have hplus : 2 * (k : ℚ) + 1 ≠ 0 := by positivity
  generalize (k : ℚ) + 1 = kp at hk ⊢
  generalize 2 * (k : ℚ) - 1 = d at hd ⊢
  generalize 2 * (k : ℚ) + 1 = e at hplus ⊢
  field_simp [hk, hd, hplus] <;> ring

-- Creative telescoping gives a recurrence for the binomial sums.
private def certPoly (m k : ℚ) : ℚ :=
  3*k^3 + (8-10*m)*k^2 + (8*m^2-10*m-3)*k + 4*m

private def cert (m k : ℕ) : ℚ :=
  term m k * ((k : ℚ)^3 * certPoly m k / ((m : ℚ)^2 * ((m : ℚ)-1)^2))

private theorem scaled_cert (m k : ℕ) (hm : 3 ≤ m) :
    ((m : ℚ)^2 * ((m : ℚ)-1)^2) * cert m k =
      (k : ℚ)^3 * term m k * certPoly m k := by
  have hm' : (3 : ℚ) ≤ m := by exact_mod_cast hm
  have h₁ : (m : ℚ) ≠ 0 := by positivity
  have h₂ : (m : ℚ) - 1 ≠ 0 := by linarith
  unfold cert
  field_simp [h₁, h₂]

private def polyA (n : ℚ) := 19*n^2 + 58*n + 63
private def polyB (n : ℚ) := 11*n^2 + 46*n + 47

private theorem cert_diff (n k : ℕ) (hk : k ≤ n+3) :
    cert (n+3) (k+1) - cert (n+3) k =
      9*((n : ℚ)+1)^2 * term n k - polyA n * term (n+1) k +
        polyB n * term (n+2) k - ((n : ℚ)+3)^2 * term (n+3) k := by
  let m : ℚ := (n : ℚ)+3
  let D : ℚ := m^2 * (m-1)^2
  have hD : D ≠ 0 := by
    dsimp [D, m]
    rw [show (n : ℚ) + 3 - 1 = (n : ℚ) + 2 by ring]
    positivity
  apply mul_left_cancel₀ hD
  have hG₀ := scaled_cert (n+3) k (by omega)
  have hG₁ := scaled_cert (n+3) (k+1) (by omega)
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hG₀ hG₁
  have hnext := term_next (n+3) k hk
  simp only [Nat.cast_add, Nat.cast_ofNat] at hnext
  have hg₁ : D * cert (n+3) (k+1) =
      (2*(2*(k : ℚ)-1)*((n : ℚ)+3-k)^2 * term (n+3) k) *
        certPoly ((n : ℚ)+3) ((k : ℚ)+1) := by
    rw [show D = ((n : ℚ)+3)^2 * (((n : ℚ)+3)-1)^2 by rfl, hG₁, hnext]
  have h1 := term_down (n+2) k
  have h2 := term_down (n+1) k
  have h3 := term_down n k
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h1 h2
  rw [show n+2+1=n+3 by omega] at h1
  have h₂ : D * term (n+1) k =
      (((n : ℚ)+3-k)*((n : ℚ)+2-k))^2 * term (n+3) k := by
    dsimp [D, m]
    linear_combination ((n : ℚ)+3)^2 * h2 + ((n : ℚ)+2-k)^2 * h1
  have h₃ : D * (((n : ℚ)+1)^2 * term n k) =
      (((n : ℚ)+3-k)*((n : ℚ)+2-k)*((n : ℚ)+1-k))^2 * term (n+3) k := by
    dsimp [D, m] at h₂ ⊢
    linear_combination (((n : ℚ)+3)^2 * ((n : ℚ)+2)^2) * h3 + ((n : ℚ)+1-k)^2 * h₂
  dsimp [D, m] at hg₁ h₂ h₃ ⊢
  unfold certPoly at hG₀ hg₁
  unfold polyA polyB
  linear_combination hg₁ - hG₀ - 9*h₃ + (19*(n : ℚ)^2 + 58*n + 63) * h₂ -
    ((11*(n : ℚ)^2 + 46*n + 47) * ((n : ℚ)+2)^2) * h1

private theorem sum_term {m N : ℕ} (h : m+1 ≤ N) :
    ∑ k ∈ range N, term m k = u m := by
  symm
  change (∑ k ∈ range (m+1), term m k) = ∑ k ∈ range N, term m k
  apply Finset.sum_subset (range_mono h)
  intro k _ hk
  exact term_zero (by simp only [mem_range] at hk; omega)

private theorem u_recurrence_three (n : ℕ) :
    9*((n : ℚ)+1)^2*u n - polyA n*u (n+1) + polyB n*u (n+2) - ((n : ℚ)+3)^2*u (n+3) = 0 := by
  have hsum :
      (∑ k ∈ range (n+4), (cert (n+3) (k+1) - cert (n+3) k)) =
      ∑ k ∈ range (n+4), (9*((n : ℚ)+1)^2 * term n k - polyA n * term (n+1) k +
        polyB n * term (n+2) k - ((n : ℚ)+3)^2 * term (n+3) k) := by
    apply Finset.sum_congr rfl
    intro k hk
    exact cert_diff n k (by simp only [mem_range] at hk; omega)
  -- The endpoint at k=0 has its k³ factor, and at k=n+4 the binomial vanishes.
  have hleft : (∑ k ∈ range (n+4), (cert (n+3) (k+1) - cert (n+3) k)) = 0 := by
    have ht : ∀ N : ℕ, (∑ k ∈ range N, (cert (n+3) (k+1) - cert (n+3) k)) =
        cert (n+3) N - cert (n+3) 0 := by
      intro N
      induction N with
      | zero => simp
      | succ j ih => rw [sum_range_succ, ih]; ring
    rw [ht]
    simp [cert, term_zero (show n+3<n+4 by omega)]
  simp only [hleft, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    sum_term (show n+1 ≤ n+4 by omega), sum_term (show n+1+1 ≤ n+4 by omega),
    sum_term (show n+2+1 ≤ n+4 by omega), sum_term (show n+3+1 ≤ n+4 by omega)] at hsum
  exact hsum.symm

private def D (x : ℚ) := (x+1)^2*(8*x-3)
private def N (x : ℚ) := 80*x^3-6*x^2-14*x+3
private def M (x : ℚ) := 9*x^2*(8*x+5)

private theorem u_recurrence (n : ℕ) :
    D ((n : ℚ)+1) * u (n+2) - N ((n : ℚ)+1) * u (n+1) + M ((n : ℚ)+1) * u n = 0 := by
  induction n with
  | zero => norm_num [D, N, M, u, sum_range_succ, Nat.choose]
  | succ n ih =>
    have h := u_recurrence_three n
    unfold D N M at ih ⊢
    unfold polyA polyB at h
    push_cast
    simp only [Nat.add_assoc, Nat.reduceAdd] at ih h ⊢
    linear_combination ih - (8*((n : ℚ)+1)+5)*h

private def b (n : ℕ) : ℚ := (∑ k ∈ range n, u k) / (n : ℚ)^2

private theorem u_step (n : ℕ) : u n = ((n : ℚ)+1)^2*b (n+1) - (n : ℚ)^2*b n := by
  have hnext : ((n : ℚ)+1)^2*b (n+1) = ∑ k ∈ range (n+1), u k := by
    unfold b; push_cast; field_simp
  have hprev : (n : ℚ)^2*b n = ∑ k ∈ range n, u k := by
    rcases n with _ | n
    · simp [b]
    · unfold b; push_cast; field_simp
  rw [hnext, hprev, sum_range_succ]
  ring

private def bResidual (n : ℕ) : ℚ :=
  ((n : ℚ)+1)^2*b (n+1) - 2*((n : ℚ)-1)*(5*(n : ℚ)-3)*b n +
    9*((n : ℚ)-1)^2*b (n-1)

private theorem residual_zero (n : ℕ) : bResidual (n+2) = 0 := by
  induction n with
  | zero => norm_num [bResidual, b, u, sum_range_succ, Nat.choose]
  | succ n ih =>
    have h := u_recurrence (n+1)
    rw [u_step (n+1+2), u_step (n+1+1), u_step (n+1)] at h
    have hrel : D ((n : ℚ)+2) * bResidual (n+3) -
        ((n : ℚ)+2)^2*(8*((n : ℚ)+2)+5)*bResidual (n+2) = 0 := by
      unfold D bResidual
      unfold D N M at h
      push_cast at h ⊢
      simp only [Nat.add_assoc, Nat.reduceAdd] at h ⊢
      linear_combination h
    rw [ih, mul_zero, sub_zero] at hrel
    have hD : D ((n : ℚ)+2) ≠ 0 := by unfold D; ring_nf; positivity
    exact (mul_eq_zero.mp hrel).resolve_left hD

private theorem base_values : a 3 = 1 ∧ a 4 = 3 ∧ a 5 = 9 ∧ a 6 = 32 ∧ a 7 = 135 := by
  norm_num [a, u, sum_range_succ, Nat.choose]

private theorem a_rec {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ)+1)^2 * a (n+1) = 2*((n : ℝ)-1)*(5*(n : ℝ)-3)*a n -
      9*((n : ℝ)-1)^2*a (n-1) := by
  have hb := residual_zero (n-2)
  rw [Nat.sub_add_cancel hn] at hb
  unfold bResidual at hb
  have hc : ((n : ℝ)+1)^2 * (b (n+1) : ℝ) - 2*((n : ℝ)-1)*(5*(n : ℝ)-3)*(b n : ℝ) +
      9*((n : ℝ)-1)^2*(b (n-1) : ℝ) = 0 := by exact_mod_cast hb
  change ((n : ℝ)+1)^2 * a (n+1) - 2*((n : ℝ)-1)*(5*(n : ℝ)-3)*a n +
    9*((n : ℝ)-1)^2*a (n-1) = 0 at hc
  linarith only [hc]

-- The recurrence gives a Riccati map for successive ratios.
private noncomputable def ratio (n : ℕ) : ℝ := a n / a (n-1)
private noncomputable def recA (n : ℝ) := 2*(n-1)*(5*n-3)/(n+1)^2
private noncomputable def recB (n : ℝ) := 9*(n-1)^2/(n+1)^2
private noncomputable def riccati (n x : ℝ) := recA n - recB n / x
private noncomputable def barrier (n : ℝ) := 9*(n-1)*(n-3)/n^2

private theorem ratio_step {n : ℕ} (hn : 2 ≤ n) (ha : 0 < a n) (hb : 0 < a (n-1)) :
    ratio (n+1) = riccati n (ratio n) := by
  unfold ratio riccati recA recB
  rw [Nat.add_sub_cancel]
  have hn' : (n : ℝ)+1 ≠ 0 := by positivity
  have heq := a_rec hn
  field_simp [ha.ne', hb.ne', hn']
  linear_combination heq

private theorem riccati_mono {n x y : ℝ} (hn : 6 ≤ n) (hx : 0 < x) (hxy : x < y) :
    riccati n x < riccati n y := by
  have hb₀ : 0 < n-1 := by linarith
  have hb₁ : 0 < n+1 := by linarith
  have hB : 0 < recB n := by unfold recB; positivity
  unfold riccati
  linarith only [div_lt_div_of_pos_left hB hx hxy]

private theorem barrier_pos_lt {n : ℝ} (hn : 6 ≤ n) : 3 < barrier n ∧ barrier n < 9 := by
  have hn₀ : 0 < n := by linarith
  have h1 : 0 ≤ n*(n-6) := mul_nonneg hn₀.le (by linarith)
  unfold barrier
  constructor
  · apply (lt_div_iff₀ (by positivity : 0 < n^2)).mpr
    nlinarith only [h1]
  · apply (div_lt_iff₀ (by positivity : 0 < n^2)).mpr
    nlinarith only [hn]

private theorem riccati_lower {n : ℝ} (hn : 6 ≤ n) : 3 < riccati n 3 := by
  have hn₀ : 0 < n := by linarith
  have hn₁ : 0 < n+1 := by linarith
  have hn₄ : 0 < n-4 := by linarith
  have heq : riccati n 3 - 3 = 4*n*(n-4)/(n+1)^2 := by
    unfold riccati recA recB
    field_simp [hn₁.ne']
    ring
  have : 0 < 4*n*(n-4)/(n+1)^2 := by positivity
  linarith only [heq, this]

private theorem riccati_upper {n : ℝ} (hn : 6 ≤ n) :
    riccati n (barrier n) < barrier (n+1) := by
  have hn₀ : 0 < n := by linarith
  have hn₁ : 0 < n+1 := by linarith
  have hn₂ : 0 < n-1 := by linarith
  have hn₃ : 0 < n-3 := by linarith
  have heq : barrier (n+1) - riccati n (barrier n) = 18/((n-3)*(n+1)^2) := by
    unfold riccati recA recB barrier
    field_simp [hn₀.ne', hn₁.ne', hn₂.ne', hn₃.ne']
    ring
  have : 0 < (18 : ℝ)/((n-3)*(n+1)^2) := by positivity
  linarith only [heq, this]

private theorem ratio_bounds (n : ℕ) (hn : 6 ≤ n) :
    0 < a (n-1) ∧ 0 < a n ∧ 3 < ratio n ∧ ratio n < barrier n := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨_, _, h5, h6, _⟩ := base_values
    norm_num [ratio, barrier, h5, h6]
  | @succ n hn ih =>
    obtain ⟨ha₀, ha₁, hq₀, hq₁⟩ := ih
    have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
    have hstep := ratio_step (n := n) (by omega) ha₁ ha₀
    have hl : 3 < ratio (n+1) := by
      rw [hstep]
      exact (riccati_lower hn').trans (riccati_mono hn' (by norm_num) hq₀)
    have hu : ratio (n+1) < barrier (n+1 : ℕ) := by
      rw [hstep, Nat.cast_add, Nat.cast_one]
      exact (riccati_mono hn' (by linarith) hq₁).trans (riccati_upper hn')
    have hp : 0 < a (n+1) := by
      have hq : 0 < ratio (n+1) := by linarith
      simpa [ratio, div_pos_iff_of_pos_right ha₁] using hq
    simpa using And.intro ha₁ (And.intro hp (And.intro hl hu))

private theorem a_pos {n : ℕ} (hn : 3 ≤ n) : 0 < a n := by
  by_cases hn₆ : 6 ≤ n
  · exact (ratio_bounds n hn₆).2.1
  · obtain ⟨h3, h4, h5, _, _⟩ := base_values
    interval_cases n <;> norm_num [h3, h4, h5]

private theorem quad_positive {c d v w x : ℝ}
    (hw : v < w) (hx : v ≤ x) (hx' : x < w)
    (hl : 0 < -(v^2) + c*v - d) (hr : 0 ≤ -(w^2) + c*w - d) :
    0 < -(x^2) + c*x - d := by
  let t := (x-v)/(w-v)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx) (sub_pos.mpr hw).le
  have ht₁ : t < 1 := (div_lt_one (sub_pos.mpr hw)).mpr (by linarith)
  have hxe : v + (w-v)*t = x := by dsimp [t]; field_simp [sub_ne_zero.mpr hw.ne'] <;> ring
  have heq : -(x^2) + c*x - d =
      (1-t)*(-(v^2)+c*v-d) + t*(-(w^2)+c*w-d) + t*(1-t)*(w-v)^2 := by
    conv_lhs => rw [← hxe]
    ring
  rw [heq]
  have ht₂ : 0 < 1-t := by linarith
  positivity

private theorem riccati_increases {n x : ℝ} (hn : 6 ≤ n) (hx : 3 ≤ x) (hx' : x < barrier n) :
    x < riccati n x := by
  have hn₀ : 0 < n := by linarith
  have hn₁ : 0 < n+1 := by linarith
  have hlow : 0 < -(3:ℝ)^2 + recA n*3 - recB n := by
    have h := riccati_lower hn
    unfold riccati at h
    linarith only [h]
  have hhigh : 0 ≤ -(barrier n)^2 + recA n*barrier n - recB n := by
    have heq : -(barrier n)^2 + recA n*barrier n - recB n =
        81*(n-1)^2*(4*n^2-12*n-9)/(n^4*(n+1)^2) := by
      unfold barrier recA recB
      field_simp [hn₀.ne', hn₁.ne']
      ring
    have h := mul_nonneg hn₀.le (show 0 ≤ n-6 by linarith)
    have hp : 0 < 4*n^2-12*n-9 := by nlinarith only [h, hn]
    rw [heq]
    positivity
  have hpoly := quad_positive (barrier_pos_lt hn).1 hx hx' hlow hhigh
  have hpos : 0 < x := by linarith
  have heq : x * (riccati n x-x) = -(x^2) + recA n*x - recB n := by
    unfold riccati
    field_simp [hpos.ne']
    ring
  have hprod : 0 < x*(riccati n x-x) := heq ▸ hpoly
  have := (mul_pos_iff_of_pos_left hpos).mp hprod
  linarith only [this]

private theorem ratio_increases {n : ℕ} (hn : 5 ≤ n) : ratio n < ratio (n+1) := by
  by_cases hn₆ : 6 ≤ n
  · obtain ⟨ha, hb, hl, hu⟩ := ratio_bounds n hn₆
    rw [ratio_step (by omega) hb ha]
    exact riccati_increases (by exact_mod_cast hn₆) hl.le hu
  · have heq : n = 5 := by omega
    obtain ⟨_, h4, h5, h6, _⟩ := base_values
    norm_num [heq, ratio, h4, h5, h6]

-- Arithmetic concavity of the ratios reduces to positivity of a cubic.
private noncomputable def Y (n x : ℝ) := recA n*x - recB n
private noncomputable def F (n x : ℝ) :=
  2*(Y n x)^2 - x^2*Y n x - recA (n+1)*x*Y n x + recB (n+1)*x^2

private noncomputable def cubicSlope (n v : ℝ) :=
  4*Y n v*recA n - 2*v*Y n v - v^2*recA n -
    recA (n+1)*(Y n v + v*recA n) + 2*recB (n+1)*v

private def P (z : ℝ) : ℝ :=
  4*z^6+140*z^5+1938*z^4+13416*z^3+47727*z^2+77550*z+35361
private def Q (z : ℝ) : ℝ :=
  14*z^6+472*z^5+6267*z^4+41085*z^3+133857*z^2+178047*z+18882
private def R (z : ℝ) : ℝ :=
  28*z^7+900*z^6+11844*z^5+81553*z^4+309306*z^3+612333*z^2+501984*z+31752

private theorem F_left {n : ℝ} (hn : 6 ≤ n) : 0 < F n 3 := by
  have hn₁ : 0 < n+1 := by linarith
  have hn₂ : 0 < n+2 := by linarith
  have hz : 0 ≤ n-6 := by linarith
  have heq : F n 3 = 36*P (n-6)/((n+1)^4*(n+2)^2) := by
    unfold F Y recA recB P
    rw [show n+1+1=n+2 by ring]
    field_simp [hn₁.ne', hn₂.ne'] <;> ring
  rw [heq]
  unfold P
  positivity

private theorem slope_left {n : ℝ} (hn : 6 ≤ n) : 0 < cubicSlope n 3 := by
  have hn₁ : 0 < n+1 := by linarith
  have hn₂ : 0 < n+2 := by linarith
  have hz : 0 ≤ n-6 := by linarith
  have heq : cubicSlope n 3 = 12*Q (n-6)/((n+1)^4*(n+2)^2) := by
    unfold cubicSlope Y recA recB Q
    rw [show n+1+1=n+2 by ring]
    field_simp [hn₁.ne', hn₂.ne'] <;> ring
  rw [heq]
  unfold Q
  positivity

private theorem F_right {n : ℝ} (hn : 6 ≤ n) : 0 < F n (barrier n) := by
  have hn₀ : 0 < n := by linarith
  have hn₁ : 0 < n+1 := by linarith
  have hn₂ : 0 < n+2 := by linarith
  have hn₃ : 0 < n-1 := by linarith
  have hz : 0 ≤ n-6 := by linarith
  have heq : F n (barrier n) = 1458*(n-1)^2*R (n-6)/(n^6*(n+1)^4*(n+2)^2) := by
    unfold F Y recA recB barrier R
    rw [show n+1+1=n+2 by ring]
    field_simp [hn₀.ne', hn₁.ne', hn₂.ne'] <;> ring
  rw [heq]
  unfold R
  positivity

-- Hermite interpolation for this cubic uses the value and slope at the left
-- endpoint and the value at the right endpoint. Its remaining term is nonnegative.
private theorem F_positive {n x : ℝ} (hn : 6 ≤ n) (hx : 3 ≤ x) (hx' : x < barrier n) :
    0 < F n x := by
  let d := barrier n - 3
  have hd : 0 < d := sub_pos.mpr (barrier_pos_lt hn).1
  let t := (x-3)/d
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx) hd.le
  have ht₁ : t < 1 := (div_lt_one hd).mpr (by dsimp [d]; linarith)
  have ht₂ : 0 < 1-t := by linarith
  have ht₃ : 0 < 1-t^2 := by nlinarith only [mul_pos ht₂ (show 0 < 1+t by linarith)]
  have hxe : 3 + d*t = x := by
    dsimp [t]
    field_simp [hd.ne'] <;> ring
  have heq : F n x = (1-t^2)*F n 3 + d*t*(1-t)*cubicSlope n 3 +
      t^2*F n (barrier n) + recA n*d^3*t^2*(1-t) := by
    conv_lhs => rw [← hxe]
    unfold F cubicSlope Y
    dsimp only [d]
    ring
  have hF₀ := F_left hn
  have hF₁ := F_right hn
  have hS := slope_left hn
  have hA : 0 < recA n := by
    have : 0 < n-1 := by linarith
    have : 0 < 5*n-3 := by linarith
    have : 0 < n+1 := by linarith
    unfold recA
    positivity
  rw [heq]
  positivity

private theorem riccati_concave {n x : ℝ} (hn : 6 ≤ n) (hx : 3 < x) (hx' : x < barrier n) :
    x + riccati (n+1) (riccati n x) < 2*riccati n x := by
  have hx₀ : 0 < x := by linarith
  have hT : 0 < riccati n x :=
    lt_trans (by norm_num : (0 : ℝ) < 3)
      ((riccati_lower hn).trans (riccati_mono hn (by norm_num) hx))
  have hT_eq : riccati n x = Y n x / x := by
    unfold riccati Y
    field_simp [hx₀.ne']
  have hY : 0 < Y n x := (div_pos_iff_of_pos_right hx₀).mp (hT_eq ▸ hT)
  have heq : 2*riccati n x - x - riccati (n+1) (riccati n x) = F n x/(x*Y n x) := by
    rw [hT_eq]
    unfold riccati F
    field_simp [hx₀.ne', hY.ne'] <;> ring
  have hF := F_positive hn hx.le hx'
  have hp : 0 < F n x/(x*Y n x) := by positivity
  linarith only [heq, hp]

private theorem ratio_concave {n : ℕ} (hn : 6 ≤ n) :
    ratio n + ratio (n+2) < 2*ratio (n+1) := by
  obtain ⟨h₀,h₁,hl,hu⟩ := ratio_bounds n hn
  have h₂ := a_pos (n := n+1) (by omega)
  rw [ratio_step (n := n+1) (by omega) h₂ (by simpa using h₁),
    ratio_step (by omega) h₁ h₀, Nat.cast_add, Nat.cast_one]
  exact riccati_concave (by exact_mod_cast hn) hl hu

private theorem ratio_pos {n : ℕ} (hn : 4 ≤ n) : 0 < ratio n :=
  div_pos (a_pos (by omega)) (a_pos (by omega))

private theorem ratio_le_nine {n : ℕ} (hn : 4 ≤ n) : ratio n ≤ 9 := by
  by_cases h : 6 ≤ n
  · exact (ratio_bounds n h).2.2.2.le.trans (barrier_pos_lt (by exact_mod_cast h)).2.le
  · obtain ⟨h3,h4,h5,_,_⟩ := base_values
    interval_cases n <;> norm_num [ratio, h3,h4,h5]

private theorem ratio_ge_three {n : ℕ} (hn : 4 ≤ n) : 3 ≤ ratio n := by
  by_cases h : 6 ≤ n
  · exact (ratio_bounds n h).2.2.1.le
  · obtain ⟨h3,h4,h5,_,_⟩ := base_values
    interval_cases n <;> norm_num [ratio, h3,h4,h5]

private theorem ratio_tendsto : Tendsto ratio atTop (𝓝 9) := by
  let q : ℕ → ℝ := fun n => ratio (n+6)
  have hmono : Monotone q :=
    monotone_of_le_add_one fun n _ => (ratio_increases (n := n+6) (by omega)).le
  have hbound : BddAbove (Set.range q) :=
    ⟨9, fun _ ⟨n,hn⟩ => hn ▸ ratio_le_nine (by omega)⟩
  let L := ⨆ n, q n
  have hq : Tendsto q atTop (𝓝 L) := tendsto_atTop_ciSup hmono hbound
  have hL : 3 ≤ L := (ratio_ge_three (n := 6) (by omega)).trans (le_ciSup hbound 0)
  have hL₀ : L ≠ 0 := by linarith
  have hT : Tendsto ratio atTop (𝓝 L) := (tendsto_add_atTop_iff_nat 6).mp hq
  have hi : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hA : Tendsto (fun n : ℕ => recA n) atTop (𝓝 10) := by
    have hh := ((tendsto_const_nhds (x := (2 : ℝ))).mul
      (hi.const_sub (1 : ℝ)) |>.mul ((hi.const_mul (3 : ℝ)).const_sub 5)).div
      ((hi.const_add (1 : ℝ)).pow 2) (by norm_num)
    norm_num at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hnp : (n : ℝ)+1 ≠ 0 := by positivity
    have hden : 1 + (n : ℝ)⁻¹ ≠ 0 := by positivity
    change 2*(1-(n : ℝ)⁻¹)*(5-3*(n : ℝ)⁻¹)/(1+(n : ℝ)⁻¹)^2 = recA n
    unfold recA
    field_simp [hn₀, hnp, hden]
  have hB : Tendsto (fun n : ℕ => recB n) atTop (𝓝 9) := by
    have hh := (((hi.const_sub (1 : ℝ)).pow 2).const_mul 9).div
      ((hi.const_add (1 : ℝ)).pow 2) (by norm_num)
    norm_num at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hnp : (n : ℝ)+1 ≠ 0 := by positivity
    have hden : 1 + (n : ℝ)⁻¹ ≠ 0 := by positivity
    change 9*(1-(n : ℝ)⁻¹)^2/(1+(n : ℝ)⁻¹)^2 = recB n
    unfold recB
    field_simp [hn₀, hnp, hden]
  have hR : Tendsto (fun n : ℕ => ratio (n+1)) atTop (𝓝 (10 - 9/L)) := by
    refine (hA.sub (hB.div hT hL₀)).congr' ?_
    filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn
    exact (ratio_step (by omega) (a_pos (by omega)) (a_pos (by omega))).symm
  have hfix := tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr hT) hR
  have hprod : (L-1)*(L-9) = 0 := by
    field_simp [hL₀] at hfix
    linear_combination hfix
  have h9 : L = 9 := by
    rcases mul_eq_zero.mp hprod with h|h <;> linarith
  simpa [h9] using hT

private noncomputable def loga (n : ℕ) := Real.log (a n)
private noncomputable def logRoot (n : ℕ) := loga n / (n : ℝ)
-- The scaled negative second difference of the logarithms of the roots.
private noncomputable def delta (n : ℕ) :=
  2*(n : ℝ)*((n : ℝ)+2)*loga (n+1) - (n : ℝ)*((n : ℝ)+1)*loga (n+2) -
    ((n : ℝ)+1)*((n : ℝ)+2)*loga n

private theorem log_ratio {n : ℕ} (hn : 3 ≤ n) :
    Real.log (ratio (n+1)) = loga (n+1) - loga n := by
  unfold ratio loga
  rw [Nat.add_sub_cancel, Real.log_div (a_pos (by omega)).ne' (a_pos hn).ne']

private theorem log_ratio_concave {n : ℕ} (hn : 6 ≤ n) :
    Real.log (ratio n) + Real.log (ratio (n+2)) < 2*Real.log (ratio (n+1)) := by
  have h₀ := ratio_pos (n := n) (by omega)
  have h₁ := ratio_pos (n := n+1) (by omega)
  have h₂ := ratio_pos (n := n+2) (by omega)
  have hc := ratio_concave hn
  have hh : 0 < 2*ratio (n+1) - ratio n - ratio (n+2) := by linarith
  have hp := mul_pos hh (show 0 < 2*ratio (n+1) + ratio n + ratio (n+2) by positivity)
  have hprod : ratio n * ratio (n+2) < ratio (n+1)^2 := by
    nlinarith only [hp, sq_nonneg (ratio n - ratio (n+2))]
  have h := Real.log_lt_log (mul_pos h₀ h₂) hprod
  rw [Real.log_mul h₀.ne' h₂.ne', Real.log_pow] at h
  simpa using h

private theorem delta_increment {n : ℕ} (hn : 5 ≤ n) : delta n < delta (n+1) := by
  have hlog := log_ratio_concave (n := n+1) (by omega)
  rw [show n+1+2=n+3 by omega, show n+1+1=n+2 by omega,
    log_ratio (n := n) (by omega), log_ratio (n := n+2) (by omega),
    log_ratio (n := n+1) (by omega)] at hlog
  have hpos : 0 < 2*(loga (n+2)-loga (n+1)) -
      ((loga (n+1)-loga n) + (loga (n+3)-loga (n+2))) := by linarith
  have hf : 0 < ((n : ℝ)+1)*((n : ℝ)+2) := by positivity
  have hp := mul_pos hf hpos
  unfold delta
  push_cast
  simp only [Nat.add_assoc, Nat.reduceAdd]
  nlinarith only [hp]

private theorem delta_initial : 0 < delta 3 ∧ 0 < delta 4 ∧ 0 < delta 5 := by
  obtain ⟨h3,h4,h5,h6,h7⟩ := base_values
  have h31 := Real.log_lt_log (show 0 < (9 : ℝ)^12 by positivity)
    (show (9 : ℝ)^12 < 3^30 by norm_num)
  have h41 := Real.log_lt_log (show 0 < (32 : ℝ)^20*3^30 by positivity)
    (show (32 : ℝ)^20*3^30 < 9^48 by norm_num)
  have h51 := Real.log_lt_log (show 0 < (135 : ℝ)^30*9^42 by positivity)
    (show (135 : ℝ)^30*9^42 < 32^70 by norm_num)
  rw [Real.log_pow, Real.log_pow] at h31
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h41 h51
  norm_num [delta, loga, h3,h4,h5,h6,h7] at h31 h41 h51 ⊢
  exact ⟨by linarith only [h31], by linarith only [h41], by linarith only [h51]⟩

private theorem delta_positive {n : ℕ} (hn : 3 ≤ n) : 0 < delta n := by
  by_cases h : 5 ≤ n
  · clear hn
    induction n, h using Nat.le_induction with
    | base => exact delta_initial.2.2
    | @succ n hn ih => exact ih.trans (delta_increment hn)
  · interval_cases n
    · exact delta_initial.1
    · exact delta_initial.2.1

private noncomputable def rootRatio (n : ℕ) :=
  a (n+1) ^ (1 / ((n : ℝ)+1)) / a n ^ (1 / (n : ℝ))

private theorem rootRatio_eq {n : ℕ} (hn : 3 ≤ n) :
    rootRatio n = Real.exp (logRoot (n+1) - logRoot n) := by
  unfold rootRatio logRoot loga
  rw [Real.rpow_def_of_pos (a_pos (by omega)), Real.rpow_def_of_pos (a_pos hn), ← Real.exp_sub]
  push_cast
  congr 1
  ring

private theorem rootRatio_decreases {n : ℕ} (hn : 3 ≤ n) :
    rootRatio (n+1) < rootRatio n := by
  rw [rootRatio_eq (by omega), rootRatio_eq hn, Real.exp_lt_exp]
  rw [show n+1+1=n+2 by omega]
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn₁ : 0 < (n : ℝ)+1 := by positivity
  have hn₂ : 0 < (n : ℝ)+2 := by positivity
  have hprod : 0 < (n : ℝ)*((n : ℝ)+1)*((n : ℝ)+2) := by positivity
  apply (mul_lt_mul_iff_right₀ hprod).mp
  unfold logRoot
  push_cast
  have heq : (n : ℝ)*((n : ℝ)+1)*((n : ℝ)+2) *
      ((loga (n+1)/((n : ℝ)+1)-loga n/n) -
        (loga (n+2)/((n : ℝ)+2)-loga (n+1)/((n : ℝ)+1))) = delta n := by
    unfold delta
    field_simp [hpos.ne', hn₁.ne', hn₂.ne'] <;> ring
  linarith only [heq, delta_positive hn]

private theorem log_ratio_bounds {n : ℕ} (hn : 3 ≤ n) :
    0 ≤ Real.log (ratio (n+1)) ∧ Real.log (ratio (n+1)) ≤ Real.log 9 := by
  exact ⟨Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 3).trans (ratio_ge_three (by omega))),
    Real.log_le_log (ratio_pos (by omega)) (ratio_le_nine (by omega))⟩

private theorem loga_bounds {n : ℕ} (hn : 3 ≤ n) :
    0 ≤ loga n ∧ loga n ≤ (n : ℝ)*Real.log 9 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h9 : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
    norm_num [loga, base_values.1]
    positivity
  | succ n hn ih =>
    obtain ⟨hl,hu⟩ := log_ratio_bounds hn
    rw [log_ratio hn] at hl hu
    obtain ⟨hl₀,hu₀⟩ := ih
    push_cast
    constructor <;> linarith only [hl,hu,hl₀,hu₀]

private theorem logRoot_tendsto_diff :
    Tendsto (fun n : ℕ => logRoot (n+1)-logRoot n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => Real.log 9 / ((n : ℝ)+1)) atTop (𝓝 0) := by
    refine ((tendsto_const_div_atTop_nhds_zero_nat (Real.log 9)).comp (tendsto_add_atTop_nat 1)).congr ?_
    intro n
    simp
  have hb {n : ℕ} (hn : 3 ≤ n) : |logRoot (n+1)-logRoot n| ≤ Real.log 9/((n : ℝ)+1) := by
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn₁ : 0 < (n : ℝ)+1 := by positivity
    have heq : logRoot (n+1)-logRoot n = (Real.log (ratio (n+1))-logRoot n)/((n : ℝ)+1) := by
      rw [log_ratio hn]
      unfold logRoot
      push_cast
      field_simp [hn₀.ne', hn₁.ne'] <;> ring
    obtain ⟨hL₀,hL₁⟩ := log_ratio_bounds hn
    obtain ⟨ha₀,ha₁⟩ := loga_bounds hn
    have hr₀ : 0 ≤ logRoot n := div_nonneg ha₀ hn₀.le
    have hr₁ : logRoot n ≤ Real.log 9 :=
      (div_le_iff₀ hn₀).mpr (by simpa [mul_comm] using ha₁)
    rw [heq, abs_div, abs_of_pos hn₁]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hn₁.le
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlim.neg) hlim
  · filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
    exact (abs_le.mp (hb hn)).1
  · filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
    exact (abs_le.mp (hb hn)).2

private theorem rootRatio_tendsto : Tendsto rootRatio atTop (𝓝 1) := by
  refine (Real.tendsto_exp_nhds_zero_nhds_one.comp logRoot_tendsto_diff).congr' ?_
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
  exact (rootRatio_eq hn).symm

theorem OMA.solution : type_of% @OMA.S_oeis_a246138.main := by
  refine ⟨?_, ?_, ?_, rootRatio_tendsto⟩
  · change StrictMonoOn (fun n : ℕ => a (n+1)/a n) (Set.Ici 4)
    apply strictMonoOn_of_lt_add_one Set.ordConnected_Ici
    intro n _ hn _
    simpa [ratio] using ratio_increases (n := n+1) (by simpa using Nat.succ_le_succ hn)
  · simpa [ratio] using (tendsto_add_atTop_iff_nat 1).mpr ratio_tendsto
  · change StrictAntiOn rootRatio (Set.Ici 3)
    exact strictAntiOn_of_add_one_lt Set.ordConnected_Ici (fun _ _ hn _ => rootRatio_decreases hn)
