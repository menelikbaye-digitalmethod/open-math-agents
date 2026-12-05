import OMAStatements.S_mo_350554

/-!
We prove both identities by the recurrences in Sun's MathOverflow question
(https://mathoverflow.net/questions/350554). Polynomial telescoping
certificates give the recurrences for the three binomial convolutions.
The alternating binomial transform is a convolution after dividing by
factorials, so its recurrence follows by shifting two finite sums.
-/

namespace Proof_S_mo_350554

open OMA.S_mo_350554 (gb S)
open Finset

private theorem gb_zero (x : ℚ) : gb x 0 = 1 := by simp [gb]

private theorem gb_step (x : ℚ) (n : ℕ) :
    ((n : ℚ) + 1) * gb x (n + 1) = (x - n) * gb x n := by
  unfold gb
  rw [prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn' : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp

private theorem gb_one (x : ℚ) : gb x 1 = x := by
  simpa [gb_zero] using gb_step x 0

/-- Extend coefficients by zero so that shifting a convolution keeps its boundary terms. -/
private def extend (f : ℕ → ℚ) (j : ℤ) : ℚ :=
  if 0 ≤ j then f j.toNat else 0

@[simp] private theorem extend_nat (f : ℕ → ℚ) (j : ℕ) : extend f j = f j := by
  simp [extend]

private theorem extend_neg (f : ℕ → ℚ) {j : ℤ} (h : j < 0) : extend f j = 0 := by
  simp [extend, not_le.mpr h]

private theorem extend_sub (f : ℕ → ℚ) {n k : ℕ} (h : k ≤ n) :
    extend f ((n : ℤ) - k) = f (n - k) := by
  rw [← Int.ofNat_sub h, extend_nat]

private theorem extend_step {f : ℕ → ℚ} {p : ℕ} (hp : p ≠ 0) (Q : ℚ → ℚ)
    (hf : ∀ n : ℕ, ((n : ℚ) + 1)^p * f (n + 1) = Q n * f n) (j : ℤ) :
    (j : ℚ)^p * extend f j = Q ((j : ℚ) - 1) * extend f (j - 1) := by
  by_cases hj : 0 < j
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, j = (n : ℤ) + 1 :=
      ⟨(j-1).toNat, by omega⟩
    subst j
    have hc : (↑((n : ℤ) + 1) : ℚ) = (n : ℚ) + 1 := by simp
    rw [hc, add_sub_cancel_right, add_sub_cancel_right,
      show (n : ℤ) + 1 = ↑(n+1) by omega, extend_nat, extend_nat]
    exact hf n
  · by_cases hz : j = 0
    · subst j
      rw [extend_neg f (by decide : (0 : ℤ) - 1 < 0)]
      simp [zero_pow hp]
    · rw [extend_neg f (by omega : j < 0), extend_neg f (by omega : j - 1 < 0)]
      simp

private def conv (f : ℕ → ℚ) (g : ℤ → ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ range (n + 1), f k * g ((n : ℤ) - k)

private theorem conv_extend (f : ℕ → ℚ) (g : ℤ → ℚ) (hg : ∀ j < 0, g j = 0)
    {n N : ℕ} (h : n ≤ N) :
    conv f g n = ∑ k ∈ range (N + 1), f k * g ((n : ℤ) - k) := by
  apply sum_subset (range_mono (by omega))
  intro k _ hk
  rw [hg _ (by simp only [mem_range, not_lt] at hk; omega), mul_zero]

private theorem sum_shift (N : ℕ) (F : ℕ → ℚ)
    (h₀ : F 0 = 0) (hN : F (N + 1) = 0) :
    ∑ k ∈ range (N + 1), F (k + 1) = ∑ k ∈ range (N + 1), F k := by
  have hs : ∑ k ∈ range (N + 2), F k = ∑ k ∈ range (N + 1), F k := by
    rw [sum_range_succ, hN, add_zero]
  rwa [sum_range_succ', h₀, add_zero] at hs

private def Rec (A B C : ℚ → ℚ) (u : ℕ → ℚ) : Prop :=
  ∀ n : ℕ, A (n + 2) * u (n + 2) + B (n + 2) * u (n + 1) + C (n + 2) * u n = 0

private theorem rec_unique {A B C : ℚ → ℚ} {u v : ℕ → ℚ}
    (hA : ∀ n : ℕ, A (n + 2) ≠ 0)
    (hu : Rec A B C u) (hv : Rec A B C v) (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain _ | _ | n := n
    · exact h0
    · exact h1
    · have h := hu n
      rw [ih n (by omega), ih (n + 1) (by omega)] at h
      exact (mul_right_inj' (hA n)).mp (by linarith [hv n])

/-- Sum a polynomial telescoping certificate over a diagonal of a convolution. -/
private theorem convolution_rec (f : ℕ → ℚ) (g : ℤ → ℚ) (p : ℕ)
    (P Q A B C : ℚ → ℚ) (U V L R : ℚ → ℚ → ℚ)
    (hf : ∀ k : ℕ, ((k : ℚ) + 1)^2 * f (k + 1) = P k * f k)
    (hg : ∀ j : ℤ, (j : ℚ)^p * g j = Q ((j : ℚ) - 1) * g (j - 1))
    (hneg : ∀ j < 0, g j = 0)
    (hA : ∀ k j : ℚ, A (k+j) + k^2 * U (k+j) j = L (k+j) j * j^p)
    (hB : ∀ k j : ℚ, B (k+j) + k^2 * V (k+j) j - P k * U (k+j) (j-1) =
      -L (k+j) j * Q (j-1) + R (k+j) j * (j-1)^p)
    (hC : ∀ k j : ℚ, C (k+j) - P k * V (k+j) (j-1) = -R (k+j) j * Q (j-2)) :
    Rec A B C (conv f g) := by
  intro n
  let N := n + 2
  change A (n+2) * conv f g N + B (n+2) * conv f g (n+1) +
    C (n+2) * conv f g n = 0
  have hN : (N : ℚ) = (n : ℚ) + 2 := by simp [N]
  rw [← hN, conv_extend f g hneg (show n+1 ≤ N by omega),
    conv_extend f g hneg (show n ≤ N by omega)]
  unfold conv
  let F (k : ℕ) : ℚ :=
    let j : ℤ := (N : ℤ) - k
    (k : ℚ)^2 * f k * (U N j * g j + V N j * g (j-1))
  have hF0 : F 0 = 0 := by simp [F]
  have hFN : F (N+1) = 0 := by
    dsimp [F]
    rw [hneg _ (by omega), hneg _ (by omega)]
    ring
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  calc
    _ = ∑ k ∈ range (N + 1), (F (k+1) - F k) := by
      apply sum_congr rfl
      intro k _
      let j : ℤ := (N : ℤ) - k
      have h1 : (↑(n+1) : ℤ) - k = j - 1 := by dsimp [j, N]; omega
      have h2 : (n : ℤ) - k = j - 2 := by dsimp [j, N]; omega
      have hj : (N : ℤ) - ↑(k+1) = j - 1 := by dsimp [j]; omega
      have hNj : (k : ℚ) + (j : ℚ) = N := by simp [j]
      rw [h1, h2]
      change _ = F (k+1) - F k
      dsimp only [F]
      rw [hj, show (↑(k+1) : ℚ) = (k : ℚ)+1 by exact Nat.cast_succ k, hf k]
      rw [show j - 1 - 1 = j - 2 by omega, Int.cast_sub, Int.cast_one]
      have hg₁ := hg (j-1)
      rw [Int.cast_sub, Int.cast_one, show j-1-1 = j-2 by omega,
        show (j : ℚ) - 1 - 1 = (j : ℚ) - 2 by ring] at hg₁
      have ha := hA k j
      have hb := hB k j
      have hc := hC k j
      rw [hNj] at ha hb hc
      change A (N : ℚ) * (f k * g j) + B (N : ℚ) * (f k * g (j-1)) +
        C (N : ℚ) * (f k * g (j-2)) =
        P k * f k * (U N ((j : ℚ)-1) * g (j-1) + V N ((j : ℚ)-1) * g (j-2)) -
        (k : ℚ)^2 * f k * (U N j * g j + V N j * g (j-1))
      linear_combination f k * g j * ha + f k * g (j-1) * hb + f k * g (j-2) * hc +
        f k * L N j * hg j + f k * R N j * hg₁
    _ = 0 := by rw [sum_sub_distrib, sum_shift N F hF0 hFN, sub_self]

private def pair (a b : ℚ) (k : ℕ) : ℚ := gb a k * gb b k
private def pairPoly (a b z : ℚ) : ℚ := (a-z)*(b-z)

private theorem pair_step (a b : ℚ) (k : ℕ) :
    ((k : ℚ)+1)^2 * pair a b (k+1) = pairPoly a b k * pair a b k := by
  unfold pair pairPoly
  calc
    _ = (((k : ℚ)+1) * gb a (k+1)) * (((k : ℚ)+1) * gb b (k+1)) := by ring
    _ = _ := by rw [gb_step, gb_step]; ring

private def signedSquare (x : ℚ) (k : ℕ) : ℚ := (-1 : ℚ)^k * gb x k ^ 2

private theorem square_step (x : ℚ) (k : ℕ) :
    ((k : ℚ)+1)^2 * signedSquare x (k+1) = -(x-k)^2 * signedSquare x k := by
  unfold signedSquare
  rw [pow_succ (-1 : ℚ) k]
  calc
    _ = -((-1 : ℚ)^k) * (((k : ℚ)+1) * gb x (k+1))^2 := by ring
    _ = _ := by rw [gb_step]; ring

private def lead (z : ℚ) : ℚ := 4 * z^3
private def mid (d z : ℚ) : ℚ := -2 * (2 * z - 1) * (2 * z^2 - 2 * z + d + 1)
private def tail (d z : ℚ) : ℚ := (z - 1) * ((2 * z - 3) * (2 * z - 1) - 4 * d)

private def sSeq (x : ℚ) : ℕ → ℚ :=
  conv (pair (x/2) ((x-1)/2)) (extend (pair (-(x+1)/2) (-(x+2)/2)))

private def wSeq (x : ℚ) : ℕ → ℚ :=
  conv (signedSquare x) (extend (gb (-1-x)))

private def vSeq (x : ℚ) : ℕ → ℚ :=
  conv (pair (x/2) (-(x+1)/2)) (extend (pair ((x-1)/2) (-(x+2)/2)))

private theorem sRec (x : ℚ) : Rec lead (mid (x*x+x)) (tail 0) (sSeq x) := by
  apply convolution_rec _ _ 2 (pairPoly (x/2) ((x-1)/2))
    (pairPoly (-(x+1)/2) (-(x+2)/2)) _ _ _
    (fun N j => -4*N-8*j) (fun N j => 2*(2*N+2*x-3)+8*j)
    (fun N j => 4*(3*N-2*j)) (fun N j => 2*(-6*N+4*j+2*x+1))
  · exact pair_step _ _
  · exact extend_step (by decide) _ (pair_step _ _)
  · exact fun _ => extend_neg _
  all_goals intro k j; simp only [lead, mid, tail, pairPoly]; ring

private theorem wRec (x : ℚ) :
    Rec (fun z => z^2) (fun z => 2*z^2-2*z+(x*x+x)+1) (fun z => (z-1)^2) (wSeq x) := by
  apply convolution_rec _ _ 1 (fun k => -(x-k)^2) (fun j => -1-x-j) _ _ _
    (fun _ _ => -1) (fun _ _ => -1)
    (fun N j => 2*N-j) (fun N j => 2*N-j-x-1)
  · exact square_step _
  · apply extend_step (by decide)
    intro k
    simpa only [pow_one] using gb_step (-1-x) k
  · exact fun _ => extend_neg _
  all_goals intro k j; ring

private theorem vRec (x : ℚ) :
    Rec lead (mid (-(x*x+x))) (tail (x*x+x)) (vSeq x) := by
  apply convolution_rec _ _ 2 (pairPoly (x/2) (-(x+1)/2))
    (pairPoly ((x-1)/2) (-(x+2)/2)) _ _ _
    (fun N j => -4*N-8*j) (fun N j => 2*(2*N-3)+8*j)
    (fun N j => 4*(3*N-2*j)) (fun N j => 2*(-6*N+4*j+1))
  · exact pair_step _ _
  · exact extend_step (by decide) _ (pair_step _ _)
  · exact fun _ => extend_neg _
  all_goals intro k j; simp only [lead, mid, tail, pairPoly]; ring

private theorem conv_nat (f g : ℕ → ℚ) (n : ℕ) :
    conv f (extend g) n = ∑ k ∈ range (n+1), f k * g (n-k) := by
  apply sum_congr rfl
  intro k hk
  rw [extend_sub _ (by simpa only [mem_range, Nat.lt_succ_iff] using hk)]

private theorem s_eq (x : ℚ) (n : ℕ) : sSeq x n = S n x := by
  rw [sSeq, conv_nat, S]
  apply sum_congr rfl
  intro k _
  unfold pair
  ring

private theorem s_zero (x : ℚ) : sSeq x 0 = 1 := by
  norm_num [sSeq, conv_nat, pair, sum_range_succ, gb_zero]

private theorem s_one (x : ℚ) : sSeq x 1 = (x*x+x+1)/2 := by
  norm_num [sSeq, conv_nat, pair, sum_range_succ, gb_zero, gb_one]
  ring

private theorem v_zero (x : ℚ) : vSeq x 0 = 1 := by
  norm_num [vSeq, conv_nat, pair, sum_range_succ, gb_zero]

private theorem v_one (x : ℚ) : vSeq x 1 = (1-x*x-x)/2 := by
  norm_num [vSeq, conv_nat, pair, sum_range_succ, gb_zero, gb_one]
  ring

private theorem w_zero (x : ℚ) : wSeq x 0 = 1 := by
  norm_num [wSeq, conv_nat, signedSquare, sum_range_succ, gb_zero]

private theorem w_one (x : ℚ) : wSeq x 1 = -(x*x+x+1) := by
  norm_num [wSeq, conv_nat, signedSquare, sum_range_succ, gb_zero, gb_one]
  ring

private theorem scale_w (x : ℚ) :
    Rec lead (mid (x*x+x)) (tail 0) (fun n => gb (-1/2) n * wSeq x n) := by
  intro n
  let N : ℚ := (n : ℚ) + 2
  let h : ℕ → ℚ := gb (-1/2)
  let M : ℚ := 2*N^2-2*N+(x*x+x)+1
  have h₁ : (N-1) * h (n+1) + (N-3/2) * h n = 0 := by
    dsimp [N, h]
    linear_combination gb_step (-1/2) n
  have h₂ : N * h (n+2) + (N-1/2) * h (n+1) = 0 := by
    have hh := gb_step (-1/2) (n+1)
    push_cast at hh
    dsimp [N, h]
    linear_combination hh
  have hw : N^2 * wSeq x (n+2) + M * wSeq x (n+1) + (N-1)^2 * wSeq x n = 0 :=
    wRec x n
  change lead N * (h (n+2) * wSeq x (n+2)) + mid (x*x+x) N * (h (n+1) * wSeq x (n+1)) +
    tail 0 N * (h n * wSeq x n) = 0
  unfold lead mid tail
  change (4*N^3) * (h (n+2) * wSeq x (n+2)) +
    (-2*(2*N-1)*M) * (h (n+1) * wSeq x (n+1)) +
    (N-1)*((2*N-3)*(2*N-1)-4*0) * (h n * wSeq x n) = 0
  linear_combination (4*N*h (n+2)) * hw +
    (2*(N-1)*(2*N-1)*wSeq x n) * h₁ +
    (-4*M*wSeq x (n+1)-4*(N-1)^2*wSeq x n) * h₂

private theorem first_identity (x : ℚ) :
    sSeq x = fun n => gb (-1/2) n * wSeq x n := by
  refine rec_unique (fun n => ?_) (sRec x) (scale_w x) ?_ ?_
  · unfold lead
    positivity
  · rw [s_zero, gb_zero, w_zero, mul_one]
  · rw [s_one, gb_one, w_one]
    ring

private def reducedTail (d z : ℚ) : ℚ := (2 * z - 3) * (2 * z - 1) - 4 * d
private def scaled (u : ℕ → ℚ) (k : ℕ) : ℚ := (-1 : ℚ)^k * u k / (k.factorial : ℚ)
private def invFactorial (k : ℕ) : ℚ := (k.factorial : ℚ)⁻¹

private theorem factorial_step (k : ℕ) :
    ((k+1).factorial : ℚ) = ((k : ℚ)+1) * (k.factorial : ℚ) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]

private theorem invFactorial_step (j : ℤ) :
    (j : ℚ) * extend invFactorial j = extend invFactorial (j-1) := by
  have h := extend_step (f := invFactorial) (p := 1) (by decide) (fun _ => 1) ?_ j
  · simpa only [pow_one, one_mul] using h
  · intro k
    simp only [invFactorial, pow_one, one_mul, factorial_step]
    have hk : (k : ℚ) + 1 ≠ 0 := by positivity
    have hf : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    field_simp

private theorem scaled_rec (u : ℕ → ℚ) (d : ℚ)
    (hu : Rec lead (mid d) (tail 0) u) (h₀ : u 0 = 1) (h₁ : u 1 = (d+1)/2)
    (k : ℕ) :
    4*(k : ℚ)^4 * scaled u k +
      (-mid d k) * extend (scaled u) ((k : ℤ)-1) +
      reducedTail 0 k * extend (scaled u) ((k : ℤ)-2) = 0 := by
  obtain _ | _ | n := k
  · rw [extend_neg _ (by omega : (↑(0 : ℕ) : ℤ)-1 < 0),
      extend_neg _ (by omega : (↑(0 : ℕ) : ℤ)-2 < 0)]
    simp
  · rw [extend_neg _ (by omega : (↑(1 : ℕ) : ℤ)-2 < 0),
      show (↑(1 : ℕ) : ℤ)-1 = ↑(0 : ℕ) by decide, extend_nat]
    norm_num [scaled, mid, h₀, h₁]
    ring
  · rw [show (↑(n+2) : ℤ)-1 = ↑(n+1) by omega,
      show (↑(n+2) : ℤ)-2 = ↑n by omega, extend_nat, extend_nat]
    let N : ℚ := (n : ℚ) + 2
    have hN : (↑(n+2) : ℚ) = N := by simp [N]
    have hN' : (↑(n+1) : ℚ)+1 = N := by push_cast; dsimp [N]; ring
    have hN'' : (n : ℚ)+1 = N-1 := by dsimp [N]; ring
    have hfac : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hN0 : N ≠ 0 := by dsimp [N]; positivity
    have hN1 : N-1 ≠ 0 := by rw [← hN'']; positivity
    rw [hN]
    calc
      _ = ((-1 : ℚ)^n / ((N-1) * (n.factorial : ℚ))) *
          (lead N * u (n+2) + mid d N * u (n+1) + tail 0 N * u n) := by
        unfold scaled lead tail reducedTail
        rw [factorial_step (n+1), factorial_step n, hN', hN'']
        simp only [pow_succ]
        field_simp
      _ = 0 := by rw [hu n, mul_zero]

/-- Convolution with inverse factorials gives the binomial transform after rescaling. -/
private theorem transformed_conv_rec (u : ℕ → ℚ) (d : ℚ)
    (hu : Rec lead (mid d) (tail 0) u) (h₀ : u 0 = 1) (h₁ : u 1 = (d+1)/2) :
    Rec (fun z => 4*z^4) (mid (-d)) (reducedTail d)
      (conv (scaled u) (extend invFactorial)) := by
  intro n
  let N := n+2
  let f := scaled u
  let g := extend invFactorial
  have hg : ∀ j < 0, g j = 0 := fun _ => extend_neg _
  have hN : (N : ℚ) = (n : ℚ) + 2 := by simp [N]
  change 4*((n : ℚ)+2)^4 * conv f g N + mid (-d) (n+2) * conv f g (n+1) +
    reducedTail d (n+2) * conv f g n = 0
  rw [← hN, conv_extend f g hg (show n+1 ≤ N by omega),
    conv_extend f g hg (show n ≤ N by omega)]
  unfold conv
  let F₀ (k : ℕ) : ℚ := 4*(k : ℚ)^4 * f k * g ((N : ℤ)-k)
  let F₁ (k : ℕ) : ℚ := (-mid d k) * extend f ((k : ℤ)-1) * g ((N : ℤ)-k)
  let F₂ (k : ℕ) : ℚ := reducedTail 0 k * extend f ((k : ℤ)-2) * g ((N : ℤ)-k)
  have hF₁₀ : F₁ 0 = 0 := by
    dsimp [F₁]
    rw [extend_neg _ (by omega), mul_zero, zero_mul]
  have hF₂₀ : F₂ 0 = 0 := by
    dsimp [F₂]
    rw [extend_neg _ (by omega), mul_zero, zero_mul]
  have hF₂₁ : F₂ 1 = 0 := by
    dsimp [F₂]
    rw [extend_neg _ (by omega), mul_zero, zero_mul]
  have hF₁N : F₁ (N+1) = 0 := by
    dsimp [F₁]
    rw [hg _ (by omega), mul_zero]
  have hF₂N : F₂ (N+1) = 0 := by
    dsimp [F₂]
    rw [hg _ (by omega), mul_zero]
  have hF₂N' : F₂ (N+1+1) = 0 := by
    dsimp [F₂]
    rw [hg _ (by omega), mul_zero]
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  calc
    _ = ∑ k ∈ range (N+1), (F₀ k + F₁ (k+1) + F₂ (k+1+1)) := by
      apply sum_congr rfl
      intro k _
      let j : ℤ := (N : ℤ)-k
      have h1 : (↑(n+1) : ℤ)-k = j-1 := by dsimp [j, N]; omega
      have h2 : (n : ℤ)-k = j-2 := by dsimp [j, N]; omega
      have hNj : (k : ℚ) + (j : ℚ) = N := by simp [j]
      have hg₁ : (j : ℚ) * g j = g (j-1) := invFactorial_step j
      have hg₂ : ((j : ℚ)-1) * g (j-1) = g (j-2) := by
        simpa only [Int.cast_sub, Int.cast_one, sub_sub, one_add_one_eq_two]
          using invFactorial_step (j-1)
      rw [h1, h2]
      dsimp only [F₀, F₁, F₂]
      rw [show (↑(k+1) : ℤ)-1 = ↑k by omega,
        show (↑(k+1+1) : ℤ)-2 = ↑k by omega, extend_nat,
        show (N : ℤ)-↑(k+1) = j-1 by dsimp [j]; omega,
        show (N : ℤ)-↑(k+1+1) = j-2 by dsimp [j]; omega]
      rw [← hg₂, ← hg₁]
      rw [← hNj, show (↑(k+1+1) : ℚ) = (k : ℚ)+2 by push_cast; ring,
        show (↑(k+1) : ℚ) = (k : ℚ)+1 by exact Nat.cast_succ k]
      unfold mid reducedTail
      ring
    _ = ∑ k ∈ range (N+1), (F₀ k + F₁ k + F₂ k) := by
      simp only [sum_add_distrib]
      rw [sum_shift N F₁ hF₁₀ hF₁N,
        sum_shift N (fun k => F₂ (k+1)) hF₂₁ hF₂N',
        sum_shift N F₂ hF₂₀ hF₂N]
    _ = 0 := by
      apply sum_eq_zero
      intro k _
      dsimp only [F₀, F₁, F₂, g, f]
      rw [← add_mul, ← add_mul, scaled_rec u d hu h₀ h₁ k, zero_mul]

private theorem factorial_rescale (u : ℕ → ℚ) (d : ℚ)
    (hu : Rec (fun z => 4*z^4) (mid (-d)) (reducedTail d) u) :
    Rec lead (mid (-d)) (tail d) (fun n => (n.factorial : ℚ) * u n) := by
  intro n
  let N : ℚ := (n : ℚ) + 2
  change lead N * (↑(n+2).factorial * u (n+2)) +
    mid (-d) N * (↑(n+1).factorial * u (n+1)) + tail d N * (↑n.factorial * u n) = 0
  calc
    _ = ((n+1).factorial : ℚ) *
        (4*N^4 * u (n+2) + mid (-d) N * u (n+1) + reducedTail d N * u n) := by
      rw [factorial_step (n+1), factorial_step n]
      push_cast
      unfold lead tail reducedTail N
      ring
    _ = 0 := by rw [hu n, mul_zero]

private def binomialTransform (u : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ range (n+1), (n.choose k : ℚ) * (-1 : ℚ)^k * u k

private theorem transform_conv (u : ℕ → ℚ) (n : ℕ) :
    (n.factorial : ℚ) * conv (scaled u) (extend invFactorial) n = binomialTransform u n := by
  rw [conv_nat, mul_sum, binomialTransform]
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hchoose : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n-k).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hk₀ : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk₁ : ((n-k).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-k)
  rw [scaled, invFactorial, ← hchoose]
  field_simp

private theorem transform_rec (u : ℕ → ℚ) (d : ℚ)
    (hu : Rec lead (mid d) (tail 0) u) (h₀ : u 0 = 1) (h₁ : u 1 = (d+1)/2) :
    Rec lead (mid (-d)) (tail d) (binomialTransform u) := by
  have heq : (fun n => (n.factorial : ℚ) * conv (scaled u) (extend invFactorial) n) =
      binomialTransform u := funext (transform_conv u)
  rw [← heq]
  exact factorial_rescale _ d (transformed_conv_rec u d hu h₀ h₁)

private theorem second_identity (x : ℚ) : binomialTransform (sSeq x) = vSeq x := by
  refine rec_unique (fun n => ?_)
    (transform_rec _ _ (sRec x) (s_zero x) (s_one x)) (vRec x) ?_ ?_
  · unfold lead
    positivity
  · norm_num [binomialTransform, sum_range_succ, s_zero, v_zero]
  · norm_num [binomialTransform, sum_range_succ, s_zero, s_one, v_one]
    ring

end Proof_S_mo_350554

theorem OMA.solution : type_of% @OMA.S_mo_350554.main := by
  open Proof_S_mo_350554 OMA.S_mo_350554 in
  intro n x
  constructor
  · rw [← s_eq x n, first_identity x]
    simp only [wSeq, conv_nat, signedSquare]
  · have h := congrFun (second_identity x) n
    simpa only [binomialTransform, s_eq, vSeq, conv_nat, pair, mul_assoc] using h
