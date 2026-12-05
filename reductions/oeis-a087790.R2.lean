import OMAStatements.S_oeis_a087790
import Mathlib

/-!
# Finite-horizon approximation to the 4/3 return-time sequence

The integer recurrence and its proof are adapted from @ehsanmok's PR #110588.
The residue-class counting method follows Lagarias and Sloane, Approximate Squaring, Theorem 6.
-/
namespace OMA.R_oeis_a087790_R2
open OMA.S_oeis_a087790 Finset
theorem step_nat (n : ℕ) : step (n : ℚ) = 4 / 3 * (n : ℚ) := by
  simp [step]

theorem step_ceil (x : ℚ) : step (⌈x⌉ : ℚ) = step x := by
  simp [step]

theorem ceil_val (n : ℕ) (h : ¬ 3 ∣ n) :
    ⌈(4 / 3 * (n : ℚ))⌉ = (((4 * n + 2) / 3 : ℕ) : ℤ) := by
  rw [Int.ceil_eq_iff]
  have h3 : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3 with h3 | h3
  · obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q + 1 := ⟨n / 3, by omega⟩
    have e : (4 * (3 * q + 1) + 2) / 3 = 4 * q + 2 := by omega
    rw [e]
    push_cast
    constructor <;> linarith
  · obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q + 2 := ⟨n / 3, by omega⟩
    have e : (4 * (3 * q + 2) + 2) / 3 = 4 * q + 3 := by omega
    rw [e]
    push_cast
    constructor <;> linarith

theorem not_int (n : ℕ) (h : ¬ 3 ∣ n) (z : ℤ) : 4 / 3 * (n : ℚ) ≠ (z : ℚ) := by
  intro hz
  have h1 : ((4 * n : ℤ) : ℚ) = ((3 * z : ℤ) : ℚ) := by
    push_cast
    linarith
  have h2 : (4 * n : ℤ) = 3 * z := by exact_mod_cast h1
  omega

theorem iter_shift (n : ℕ) (h : ¬ 3 ∣ n) (j : ℕ) :
    step^[j + 2] (n : ℚ) = step^[j + 1] (((4 * n + 2) / 3 : ℕ) : ℚ) := by
  have e : step (step (n : ℚ)) = step (((4 * n + 2) / 3 : ℕ) : ℚ) := by
    rw [← step_ceil (step (n : ℚ)), step_nat, ceil_val n h, Int.cast_natCast]
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e,
    ← Function.iterate_succ_apply]

theorem find_shift {p q : ℕ → Prop} {_ : DecidablePred p} {_ : DecidablePred q}
    (hp0 : ¬ p 0) (hk : ∀ k, p (k + 1) ↔ q k) (hq : ∃ k, q k) (hp : ∃ k, p k) :
    Nat.find hp = Nat.find hq + 1 := by
  rw [Nat.find_eq_iff]
  constructor
  · exact (hk _).2 (Nat.find_spec hq)
  · intro k hlt hpk
    rcases k with _ | k
    · exact hp0 hpk
    · exact Nat.find_min hq (by omega) ((hk k).1 hpk)

theorem find_one {p : ℕ → Prop} {_ : DecidablePred p}
    (hp0 : ¬ p 0) (hp1 : p 1) (hp : ∃ k, p k) : Nat.find hp = 1 := by
  rw [Nat.find_eq_iff]
  refine ⟨hp1, ?_⟩
  intro k hk hpk
  rcases k with _ | k
  · exact hp0 hpk
  · omega

/-- Centered remaining return times on trajectories still alive at the cutoff. -/
def H1 : Prop :=
  let T : ℕ → ℕ → ℤ := Nat.rec (fun m => b m-3) (fun _ prev n =>
    if 3∣n then 0 else prev ((4*n+2)/3))
  (fun n : ℕ => ((∑ i ∈ range (n+1), T (Nat.log 4 (n+1)) i : ℤ) : ℝ)) =O[Filter.atTop]
    (fun n => Real.sqrt (n:ℝ))

/-- Nonreturning starts, counted once per truncated step. -/
def H2 : Prop :=
  (fun n : ℕ => (((Nat.log 4 (n+1) : ℤ) *
    ∑ i ∈ range (n+1), (if b i = -1 then (1:ℤ) else 0) : ℤ) : ℝ)) =O[Filter.atTop]
    (fun n => Real.sqrt (n:ℝ))

theorem recursion : (∀ n : ℕ, -1 ≤ b n) ∧ (∀ n : ℕ, 3 ∣ n → b n = 1) ∧
  (∀ n : ℕ, ¬ 3 ∣ n → b n = if b ((4*n+2)/3) = -1 then -1 else 1+b ((4*n+2)/3)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    unfold b
    split_ifs with h
    · omega
    · exact le_rfl
  · intro n hn
    obtain ⟨q, rfl⟩ := hn
    have hs : step^[1] ((3 * q : ℕ) : ℚ) = ((4 * q : ℤ) : ℚ) := by
      rw [Function.iterate_one, step_nat]
      push_cast
      ring
    have hP : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, step^[k] ((3 * q : ℕ) : ℚ) = (m : ℚ) :=
      ⟨1, le_rfl, 4 * q, hs⟩
    unfold b
    rw [dif_pos hP, find_one (fun h => absurd h.1 (by omega)) ⟨le_rfl, 4 * q, hs⟩ hP]
    rfl
  · intro n hn
    have key : ∀ k : ℕ, (1 ≤ k + 1 ∧ ∃ z : ℤ, step^[k + 1] (n : ℚ) = (z : ℚ)) ↔
        (1 ≤ k ∧ ∃ z : ℤ, step^[k] (((4 * n + 2) / 3 : ℕ) : ℚ) = (z : ℚ)) := by
      intro k
      rcases k with _ | j
      · rw [zero_add, Function.iterate_one, step_nat]
        constructor
        · rintro ⟨_, z, hz⟩
          exact absurd hz (not_int n hn z)
        · rintro ⟨h0, _⟩
          omega
      · rw [iter_shift n hn j]
        constructor
        · rintro ⟨_, z, hz⟩
          exact ⟨by omega, z, hz⟩
        · rintro ⟨_, z, hz⟩
          exact ⟨by omega, z, hz⟩
    have hn0 : ¬ (1 ≤ 0 ∧ ∃ z : ℤ, step^[0] (n : ℚ) = (z : ℚ)) := by
      rintro ⟨h0, _⟩
      omega
    have hex : (∃ k : ℕ, 1 ≤ k ∧ ∃ z : ℤ, step^[k] (n : ℚ) = (z : ℚ)) ↔
        (∃ k : ℕ, 1 ≤ k ∧ ∃ z : ℤ, step^[k] (((4 * n + 2) / 3 : ℕ) : ℚ) = (z : ℚ)) := by
      constructor
      · rintro ⟨k, hk⟩
        rcases k with _ | k
        · exact absurd hk hn0
        · exact ⟨k, (key k).1 hk⟩
      · rintro ⟨k, hk⟩
        exact ⟨k + 1, (key k).2 hk⟩
    unfold b
    by_cases hM : ∃ k : ℕ, 1 ≤ k ∧ ∃ z : ℤ, step^[k] (((4 * n + 2) / 3 : ℕ) : ℚ) = (z : ℚ)
    · rw [dif_pos (hex.2 hM), dif_pos hM, find_shift hn0 key hM (hex.2 hM)]
      rw [if_neg (by omega)]
      push_cast
      ring
    · rw [dif_neg (fun h => hM (hex.1 h)), dif_neg hM, if_pos rfl]


set_option maxHeartbeats 2800000 in
/-- Return-time bounds for individual pairs, partial sums, and the finite approximations.
The finite-horizon errors and covariance counts use every residue in a complete period. -/
theorem return_time_estimates :
    (∀ N h : ℕ, N≤3^h → -(((h:ℤ)+6)*2^h) ≤ (∑ i ∈ range N, b i)-3*N) ∧
    (∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in Filter.atTop, (3-ε)*((n:ℝ)+1) ≤ (a n:ℝ)) ∧
    (∀ h n : ℕ, ((b n = -1 ∨ (h:ℤ)<b n) ∧ (b (n+1) = -1 ∨ (h:ℤ)<b (n+1))) ↔ 3^h∣n+2) ∧
    (∃ (A : ℕ → ℕ → ℤ) (K : ℕ → ℕ → ℤ),
      (∀ n, A 0 n=3) ∧ (∀ h n, A (h+1) n = if 3∣n then 1 else 1+A h ((4*n+2)/3)) ∧
      (∀ h x d N : ℕ, d%3=1 →
        |∑ i ∈ range N, (A h (x+d*i)-3)| ≤ 2*((2:ℤ)^h-1)) ∧
      (∀ h x d t : ℕ, d%3=1 → ∑ i ∈ range (3^h),
        (A h (x+d*i)-3)*(A h (x+d*i+t)-3) = K h t) ∧
      (∀ t, K 0 t=0) ∧ (∀ h t, let u := 4*(t/3)+t%3+(if t%3=2 then 1 else 0)
        K (h+1) t = if 3∣t then 6*3^h+2*K h u else -3*3^h+K h u) ∧
      (∀ h, K h 0=6*((3:ℤ)^h-2^h)) ∧ (∀ h, 2*K h 1 = -3*((3:ℤ)^h-1))) ∧
    (H1 → H2 → type_of% @OMA.S_oeis_a087790.main) := by
  classical
  let nextN (n : ℕ) := (4*n+2)/3

  /- Value obtained by assigning three further steps to each trajectory still alive at depth h. -/
  let approx : ℕ → ℕ → ℤ :=
    Nat.rec (fun _ => 3) (fun _ prev n => if 3 ∣ n then 1 else 1 + prev (nextN n))

  have approxZ (n : ℕ) : approx 0 n=3 := rfl
  have approxS (h n : ℕ) : approx (h+1) n=(if 3∣n then 1 else 1+approx h (nextN n)) := rfl

  /- Retain just the terminal value of a survivor. -/
  let tail (f : ℕ → ℤ) : ℕ → ℕ → ℤ :=
    Nat.rec f (fun _ prev n => if 3 ∣ n then 0 else prev (nextN n))

  have tailZ (f : ℕ → ℤ) (n : ℕ) : tail f 0 n=f n := rfl
  have tailS (f : ℕ → ℤ) (h n : ℕ) : tail f (h+1) n=(if 3∣n then 0 else tail f h (nextN n)) := rfl

  let lost (n : ℕ) : ℤ := if b n = -1 then 1 else 0

  have lost_step (n : ℕ) (hn : ¬3 ∣ n) : lost n = lost (nextN n) := by
    have e := recursion.2.2 n hn
    change b n = (if b (nextN n) = -1 then -1 else 1+b (nextN n)) at e
    have bound := recursion.1 (nextN n)
    unfold lost
    split_ifs at * <;> omega

  have exact_tail (h n : ℕ) :
      b n = approx h n + tail (fun m => b m - 3) h n - h * lost n := by
    induction h generalizing n with
    | zero => simp [approxZ,tailZ]
    | succ h ih =>
      by_cases hn : 3 ∣ n
      · simp [approxS,tailS,hn,lost,recursion.2.1 n hn]
      · have e := recursion.2.2 n hn
        change b n = (if b (nextN n) = -1 then -1 else 1+b (nextN n)) at e
        have hr := ih (nextN n)
        simp only [approxS,tailS,if_neg hn,Nat.cast_succ,add_mul,one_mul,lost_step n hn]
        by_cases hb : b (nextN n) = -1
        · rw [if_pos hb] at e
          have hl : lost (nextN n)=1 := by simp [lost,hb]
          rw [hl] at hr ⊢
          omega
        · rw [if_neg hb] at e
          have hl : lost (nextN n)=0 := by simp [lost,hb]
          rw [hl] at hr ⊢
          omega

  let count₀ (n : ℕ) := (n+2)/3
  let count₁ (n : ℕ) := (n+1)/3
  let count₂ (n : ℕ) := n/3

  have partition3 (f : ℕ → ℤ) (n : ℕ) :
      ∑ i ∈ range n, f i = (∑ j ∈ range (count₀ n), f (3*j)) +
        (∑ j ∈ range (count₁ n), f (3*j+1)) + ∑ j ∈ range (count₂ n), f (3*j+2) := by
    induction n with
    | zero => simp [count₀,count₁,count₂]
    | succ n ih =>
      rw [sum_range_succ,ih]
      have h : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
      rcases h with h|h|h
      · simp only [show count₀ (n+1) = count₀ n+1 by unfold count₀; omega,
            show count₁ (n+1) = count₁ n by unfold count₁; omega,
            show count₂ (n+1) = count₂ n by unfold count₂; omega,sum_range_succ]
        rw [show 3*(count₀ n)=n by unfold count₀; omega]
        ring
      · simp only [show count₀ (n+1) = count₀ n by unfold count₀; omega,
            show count₁ (n+1) = count₁ n+1 by unfold count₁; omega,
            show count₂ (n+1) = count₂ n by unfold count₂; omega,sum_range_succ]
        rw [show 3*(count₁ n)+1=n by unfold count₁; omega]
        ring
      · simp only [show count₀ (n+1) = count₀ n by unfold count₀; omega,
            show count₁ (n+1) = count₁ n by unfold count₁; omega,
            show count₂ (n+1) = count₂ n+1 by unfold count₂; omega,sum_range_succ]
        rw [show 3*(count₂ n)+2=n by unfold count₂; omega]
        ring

  let err (h x d N : ℕ) : ℤ := ∑ i ∈ range N, (approx h (x+d*i)-3)

  have branch_sum (h x d r N : ℕ) :
      (∑ i ∈ range N, (approx (h+1) (x+d*(3*i+r))-3)) =
        if 3 ∣ x+d*r then -2*(N:ℤ) else N+err h (nextN (x+d*r)) (4*d) N := by
    simp only [err]
    have hs (i : ℕ) : x+d*(3*i+r) = (x+d*r)+3*(d*i) := by ring
    have hn (i : ℕ) : nextN ((x+d*r)+3*(d*i))=nextN (x+d*r)+4*d*i := by
      unfold nextN
      rw [show 4*(x+d*r+3*(d*i))+2=(4*(x+d*r)+2)+3*(4*d*i) by ring,
        Nat.add_mul_div_left _ _ (by decide : 0<3)]
    have hdvd (i : ℕ) : 3 ∣ ((x+d*r)+3*(d*i)) ↔ 3 ∣ x+d*r := by omega
    simp_rw [hs, approxS, hdvd,hn]
    by_cases hr : 3 ∣ x+d*r
    · simp [hr]; ring
    · simp [hr,show ∀ z : ℤ, 1+z-3=1+(z-3) by omega,Finset.sum_add_distrib]

  have err_split (h x d N : ℕ) :
      err (h+1) x d N =
        (if 3 ∣ x+d*0 then -2*(count₀ N:ℤ) else count₀ N+err h (nextN (x+d*0)) (4*d) (count₀ N)) +
        (if 3 ∣ x+d*1 then -2*(count₁ N:ℤ) else count₁ N+err h (nextN (x+d*1)) (4*d) (count₁ N)) +
        (if 3 ∣ x+d*2 then -2*(count₂ N:ℤ) else count₂ N+err h (nextN (x+d*2)) (4*d) (count₂ N)) := by
    have eqn := partition3 (fun i => approx (h+1) (x+d*i)-3) N
    change err (h+1) x d N = _ at eqn
    rw [show (∑ j ∈ range (count₀ N), (approx (h+1) (x+d*(3*j))-3)) =
      (∑ j ∈ range (count₀ N), (approx (h+1) (x+d*(3*j+0))-3)) by simp,
      branch_sum,branch_sum,branch_sum] at eqn
    exact eqn

  /- Uniform discrepancy for every truncation, interval, and stride congruent to one mod three. -/
  have approx_error (h x d N : ℕ) (hd : d%3=1) :
      |err h x d N| ≤ 2*(2^h-1 : ℤ) := by
    induction h generalizing x d N with
    | zero => simp [err,approxZ]
    | succ h ih =>
      have hd' : (4*d)%3=1 := by omega
      have h0 := abs_le.mp (ih (nextN (x+d*0)) (4*d) (count₀ N) hd')
      have h1 := abs_le.mp (ih (nextN (x+d*1)) (4*d) (count₁ N) hd')
      have h2 := abs_le.mp (ih (nextN (x+d*2)) (4*d) (count₂ N) hd')
      have eqn := err_split h x d N
      rw [eqn,abs_le,pow_succ]
      have ns : (count₀ N:ℤ)+(count₁ N:ℤ)+(count₂ N:ℤ)=N := by unfold count₀ count₁ count₂; omega
      have e0 : -2≤(N:ℤ)-3*(count₀ N:ℤ) ∧ (N:ℤ)-3*(count₀ N:ℤ)≤2 := by unfold count₀; omega
      have e1 : -2≤(N:ℤ)-3*(count₁ N:ℤ) ∧ (N:ℤ)-3*(count₁ N:ℤ)≤2 := by unfold count₁; omega
      have e2 : -2≤(N:ℤ)-3*(count₂ N:ℤ) ∧ (N:ℤ)-3*(count₂ N:ℤ)≤2 := by unfold count₂; omega
      split_ifs <;> omega

  have full_counts (h : ℕ) :
      count₀ (3^(h+1)) = 3^h ∧ count₁ (3^(h+1)) = 3^h ∧ count₂ (3^(h+1)) = 3^h := by
    unfold count₀ count₁ count₂
    rw [pow_succ]
    omega

  /- The assigned three-step terminal value gives exactly the mean on every complete block. -/
  have full_mean (h x d : ℕ) (hd : d%3=1) : err h x d (3^h)=0 := by
    induction h generalizing x d with
    | zero => simp [err,approxZ]
    | succ h ih =>
      obtain ⟨a,c,e⟩ := full_counts h
      have hd' : (4*d)%3=1 := by omega
      rw [err_split,a,c,e,ih _ _ hd',ih _ _ hd',ih _ _ hd']
      split_ifs <;> omega

  have tail_branch (f : ℕ → ℤ) (h x d r N : ℕ) :
      (∑ i ∈ range N, tail f (h+1) (x+d*(3*i+r))) =
      if 3 ∣ x+d*r then 0 else ∑ i ∈ range N, tail f h (nextN (x+d*r)+4*d*i) := by
    have hs (i : ℕ) : x+d*(3*i+r)=(x+d*r)+3*(d*i) := by ring
    have hn (i : ℕ) : nextN ((x+d*r)+3*(d*i))=nextN (x+d*r)+4*d*i := by
      unfold nextN
      rw [show 4*(x+d*r+3*(d*i))+2=(4*(x+d*r)+2)+3*(4*d*i) by ring,
        Nat.add_mul_div_left _ _ (by decide : 0<3)]
    have hdvd (i : ℕ) : 3 ∣ ((x+d*r)+3*(d*i)) ↔ 3 ∣ x+d*r := by omega
    simp_rw [hs,tailS,hdvd,hn]
    split_ifs <;> simp

  let alive (h n : ℕ) := tail (fun _ => 1) h n

  have full_survivors (h x d : ℕ) (hd : d%3=1) :
      ∑ i ∈ range (3^h), alive h (x+d*i) = (2:ℤ)^h := by
    unfold alive
    induction h generalizing x d with
    | zero => simp [tailZ]
    | succ h ih =>
      obtain ⟨e0,e1,e2⟩ := full_counts h
      rw [partition3 (fun i => tail (fun _ => 1) (h+1) (x+d*i)),e0,e1,e2]
      conv_lhs => enter [1,1,2,j]; rw [← Nat.add_zero (3*j)]
      rw [tail_branch,tail_branch,tail_branch]
      have hd' : (4*d)%3=1 := by omega
      rw [ih _ _ hd',ih _ _ hd',ih _ _ hd',pow_succ]
      split_ifs <;> omega

  have alive_nonneg (h n : ℕ) : 0≤alive h n := by
    unfold alive
    induction h generalizing n with
    | zero => simp [tailZ]
    | succ h ih => simp only [tailS]; split <;> first | exact ih _ | norm_num

  have lost_le_alive (h n : ℕ) : lost n≤alive h n := by
    induction h generalizing n with
    | zero => simp only [lost,alive,tailZ]; split <;> norm_num
    | succ h ih =>
      by_cases hn : 3∣n
      · simp [lost,alive,tailS,hn,recursion.2.1 n hn]
      · simpa [alive,tailS,hn,lost_step n hn] using ih (nextN n)

  have tail_lower (h n : ℕ) : -(4*alive h n) ≤ tail (fun m => b m-3) h n := by
    unfold alive
    induction h generalizing n with
    | zero => simp only [tailZ]; linarith [recursion.1 n]
    | succ h ih => simp only [tailS]; split <;> first | exact ih _ | norm_num

  /- The nonreturning count and the full continuation deficit are bounded on any prefix of a triadic block. -/
  have prefix_survivors (h x d N : ℕ) (hd : d%3=1) (hn : N≤3^h) :
      ∑ i ∈ range N, alive h (x+d*i) ≤ (2:ℤ)^h := by
    rw [←full_survivors h x d hd]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun i _ _ => alive_nonneg _ _)

  have lower_prefix (N h : ℕ) (hn : N≤3^h) :
      -(((h:ℤ)+6)*2^h) ≤ (∑ i ∈ range N, b i)-3*N := by
    have ha := prefix_survivors h 0 1 N (by decide) hn
    simp only [zero_add,one_mul] at ha
    have hb := (abs_le.mp (approx_error h 0 1 N (by decide))).1
    have hp (i : ℕ) : -(4*alive h i) - (h:ℤ)*alive h i ≤ b i-approx h i := by
      have e := exact_tail h i
      have a := tail_lower h i
      have bnd := mul_le_mul_of_nonneg_left (lost_le_alive h i) (Int.natCast_nonneg h)
      linarith
    have sums := Finset.sum_le_sum (s:=range N) (fun i _ => hp i)
    simp only [sum_sub_distrib,sum_neg_distrib,←mul_sum] at sums
    simp only [err,zero_add,one_mul,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hb
    have hm := mul_le_mul_of_nonneg_left ha (Int.natCast_nonneg h)
    nlinarith

  /- The actual return-time average has lower limit at least three, even with the -1 convention. -/
  have asymptotic_lower (ε : ℝ) (hε : 0<ε) :
      ∀ᶠ n : ℕ in Filter.atTop, (3-ε)*((n:ℝ)+1) ≤ (a n:ℝ) := by
    have hr : |(2/3:ℝ)|<1 := by norm_num
    have ht : Filter.Tendsto (fun h : ℕ => 2*((h:ℝ)+7)*(2/3:ℝ)^h) Filter.atTop (nhds 0) := by
      have h1 := tendsto_self_mul_const_pow_of_abs_lt_one hr
      have h2 := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr
      have hh := (h1.const_mul 2).add (h2.const_mul 14)
      have he : (fun k : ℕ => 2*((k:ℝ)+7)*(2/3:ℝ)^k) =
          (fun k : ℕ => 2*((k:ℝ)*(2/3:ℝ)^k)+14*(2/3:ℝ)^k) := by funext k; ring
      rw [he]
      simpa only [mul_zero,add_zero] using hh
    obtain ⟨H,hH⟩ := Filter.eventually_atTop.1 (ht.eventually_lt_const hε)
    filter_upwards [Filter.eventually_ge_atTop (3^H)] with n hn
    let h := Nat.log 3 (n+1)
    have hh : H≤h := (Nat.le_log_iff_pow_le (by decide : 1<3) (by omega : n+1≠0)).2 (by omega)
    have hp : 3^h ≤ n+1 := Nat.pow_log_le_self _ (by omega)
    have hpp : n+1≤3^(h+1) := (Nat.lt_pow_succ_log_self (by decide : 1<3) (n+1)).le
    have hlow := lower_prefix (n+1) (h+1) hpp
    change -(((h+1:ℕ):ℤ)+6)*2^(h+1) ≤ _ at hlow
    have hlow' : -(((h:ℝ)+1)+6)*2^(h+1) ≤ (a n:ℝ)-3*((n:ℝ)+1) := by
      unfold a
      exact_mod_cast hlow
    have hsmall := hH h hh
    simp only [div_pow] at hsmall
    have hsmall' : 2*((h:ℝ)+7)*2^h < ε*3^h := by
      exact (div_lt_iff₀ (by positivity : (0:ℝ)<3^h)).mp (by simpa [mul_div_assoc] using hsmall)
    have hp' : (3:ℝ)^h ≤ (n:ℝ)+1 := by exact_mod_cast hp
    have he := mul_le_mul_of_nonneg_left hp' hε.le
    rw [pow_succ] at hlow'
    linarith

  /- Periods of the first h residue tests and the offset accumulated at their end. -/
  have tail_lift (f : ℕ → ℤ) (h x z : ℕ) :
      tail f h (x+3^h*z) = tail (fun m => f (m+4^h*z)) h x := by
    induction h generalizing x z with
    | zero => simp [tailZ]
    | succ h ih =>
      have e : x+3^(h+1)*z=x+3*(3^h*z) := by rw [pow_succ]; ring
      have ha : 3∣x+3*(3^h*z) ↔ 3∣x := by omega
      have hb : nextN (x+3*(3^h*z)) = nextN x+3^h*(4*z) := by
        unfold nextN
        rw [show 4*(x+3*(3^h*z))+2=(4*x+2)+3*(3^h*(4*z)) by ring,
          Nat.add_mul_div_left _ _ (by decide : 0<3)]
      simp only [e,tailS,ha,hb]
      split
      · rfl
      · rw [ih]
        simp only [pow_succ]
        congr 1
        funext m
        congr 1
        ring

  have aligned_count (h x d blocks : ℕ) (hd : d%3=1) :
      ∑ i ∈ range (3^h*blocks), alive h (x+d*i) = (blocks:ℤ)*2^h := by
    induction blocks with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ,sum_range_add,ih]
      have he (i : ℕ) : x+d*(3^h*q+i)=(x+d*(3^h*q))+d*i := by ring
      simp only [he,full_survivors h _ _ hd,Nat.cast_succ]
      ring

  have count_error (h x d N : ℕ) (hd : d%3=1) :
      let S := ∑ i ∈ range N, alive h (x+d*i)
      ((N/3^h:ℕ):ℤ)*2^h ≤ S ∧ S ≤ (((N/3^h:ℕ):ℤ)+1)*2^h := by
    dsimp only
    have hp : 0<(3:ℕ)^h := by positivity
    have lo := Nat.mul_div_le N (3^h)
    have hi : N≤3^h*(N/3^h+1) := by
      have := Nat.mod_add_div N (3^h)
      have := Nat.mod_lt N hp
      rw [Nat.mul_succ]
      omega
    constructor
    · rw [←aligned_count h x d _ hd]
      exact sum_le_sum_of_subset_of_nonneg (range_mono lo) (fun i _ _ => alive_nonneg _ _)
    · rw [←Nat.cast_succ,←aligned_count h x d _ hd]
      exact sum_le_sum_of_subset_of_nonneg (range_mono hi) (fun i _ _ => alive_nonneg _ _)

  have first_hit_count (j k x d : ℕ) (hd : d%3=1) :
      ∑ i ∈ range (3^(j+1+k)), (alive j (x+d*i) - alive (j+1) (x+d*i)) =
        (2:ℤ)^j*3^k := by
    rw [sum_sub_distrib]
    have hA : (3:ℕ)^(j+1+k) = 3^j*(3*3^k) := by rw [pow_add,pow_succ]; ring
    conv_lhs => enter [1]; rw [hA,aligned_count j x d _ hd]
    rw [pow_add,aligned_count (j+1) x d _ hd]
    push_cast
    rw [pow_succ]
    ring

  have survives_iff (h n : ℕ) : alive h n=1 ↔ b n = -1 ∨ (h:ℤ)<b n := by
    classical
    induction h generalizing n with
    | zero =>
      have hb : b n=-1 ∨ 1≤b n := by
        unfold b
        split
        next h => right; exact_mod_cast (Nat.find_spec h).1
        next => exact Or.inl rfl
      simp only [alive,tailZ,Nat.cast_zero,true_iff]
      exact hb.imp_right (fun hh => by omega)
    | succ h ih =>
      by_cases hn : 3∣n
      · simp [alive,tailS,hn,recursion.2.1 n hn]
      · have e := recursion.2.2 n hn
        change b n = (if b (nextN n) = -1 then -1 else 1+b (nextN n)) at e
        change (if 3∣n then 0 else alive h (nextN n))=1 ↔ _
        rw [if_neg hn,ih,e]
        have hx := recursion.1 (nextN n)
        by_cases hm : b (nextN n) = -1
        · simp [hm]
        · simp only [if_neg hm,Nat.cast_succ]
          omega

  /- Two adjacent starts survive h steps together exactly on one residue class. -/
  have adjacent_survival (h n : ℕ) :
      (alive h n=1 ∧ alive h (n+1)=1) ↔ 3^h ∣ n+2 := by
    induction h generalizing n with
    | zero => simp [alive,tailZ]
    | succ h ih =>
      by_cases hn : n%3=1
      · obtain ⟨q,rfl⟩ : ∃ q, n=3*q+1 := ⟨n/3,by omega⟩
        have h0 : ¬3∣3*q+1 := by omega
        have h1 : ¬3∣3*q+1+1 := by omega
        change ((if 3∣3*q+1 then 0 else alive h (nextN (3*q+1)))=1 ∧
          (if 3∣3*q+1+1 then 0 else alive h (nextN (3*q+1+1)))=1) ↔ _
        have hn0 : nextN (3*q+1)=4*q+2 := by unfold nextN; omega
        have hn1 : nextN (3*q+1+1)=(4*q+2)+1 := by unfold nextN; omega
        rw [if_neg h0,if_neg h1,hn0,hn1,ih,show 4*q+2+2=4*(q+1) by omega,
          (show Nat.Coprime (3^h) 4 from (by decide : Nat.Coprime 3 4).pow_left h).dvd_mul_left,
          pow_succ',show 3*q+1+2=3*(q+1) by omega,Nat.mul_dvd_mul_iff_left (by decide : 0<3)]
      · have hi : ¬3^(h+1)∣n+2 := by
          intro he
          have hg : 3∣3^(h+1) := by rw [pow_succ']; exact dvd_mul_right .. 
          have := hg.trans he
          omega
        have hdiv : 3∣n ∨ 3∣n+1 := by omega
        rcases hdiv with h₀|h₁
        · simp [alive,tailS,h₀,hi]
        · simp [alive,tailS,h₁,hi]

  have adjacent_return (h n : ℕ) :
      ((b n = -1 ∨ (h:ℤ)<b n) ∧ (b (n+1) = -1 ∨ (h:ℤ)<b (n+1))) ↔ 3^h ∣ n+2 := by
    simpa only [←survives_iff] using adjacent_survival h n

  /- At least one trajectory from any consecutive pair returns in logarithmically many steps. -/
  have neighbor_bound (n : ℕ) :
      let k := Nat.log 3 (n+2)+1
      (b n ≠ -1 ∧ b n ≤ k) ∨ (b (n+1) ≠ -1 ∧ b (n+1) ≤ k) := by
    dsimp only
    have he := adjacent_return (Nat.log 3 (n+2)+1) n
    have hn := Nat.lt_pow_succ_log_self (by decide : 1<3) (n+2)
    have hnd : ¬3^(Nat.log 3 (n+2)+1) ∣ n+2 := fun hh => (not_le_of_gt hn) (Nat.le_of_dvd (by omega) hh)
    have hh := mt he.mp hnd
    omega

  /- Product of the two survival indicators, with k extra tests on one member of the pair. -/
  let joint (longFirst : Bool) (j k n : ℕ) : ℤ :=
    if longFirst then alive (j+k) n * alive j (n+1)
    else alive j n * alive (j+k) (n+1)

  have joint_step (longFirst : Bool) (j k n : ℕ) :
      joint longFirst (j+1) k n =
        if n%3=1 then joint longFirst j k (nextN n) else 0 := by
    by_cases h : n%3=1
    · have hn : ¬3∣n := by omega
      have hs : ¬3∣n+1 := by omega
      have he : nextN (n+1)=nextN n+1 := by unfold nextN; omega
      cases longFirst <;> simp [joint,alive,show j+1+k=(j+k)+1 by omega,tailS,h,hn,hs,he]
    · have hd : 3∣n ∨ 3∣n+1 := by omega
      rcases hd with h₀|h₁
      · cases longFirst <;> simp [joint,alive,show j+1+k=(j+k)+1 by omega,tailS,h,h₀]
      · cases longFirst <;> simp [joint,alive,show j+1+k=(j+k)+1 by omega,tailS,h,h₁]

  have joint_branch (longFirst : Bool) (j k x d r N : ℕ) :
      (∑ i ∈ range N, joint longFirst (j+1) k (x+d*(3*i+r))) =
      if (x+d*r)%3=1 then
        ∑ i ∈ range N, joint longFirst j k (nextN (x+d*r)+4*d*i) else 0 := by
    have hs (i : ℕ) : x+d*(3*i+r)=(x+d*r)+3*(d*i) := by ring
    have hn (i : ℕ) : nextN ((x+d*r)+3*(d*i))=nextN (x+d*r)+4*d*i := by
      unfold nextN
      rw [show 4*(x+d*r+3*(d*i))+2=(4*(x+d*r)+2)+3*(4*d*i) by ring,
        Nat.add_mul_div_left _ _ (by decide : 0<3)]
    have hm (i : ℕ) : ((x+d*r)+3*(d*i))%3=(x+d*r)%3 := by omega
    simp_rw [hs,joint_step,hm,hn]
    split_ifs <;> simp

  /- With j common tests and k more on either neighbor, precisely 2^k of the
  3^(j+k) starts survive. The two lengths can thus be ordered either way. -/
  have joint_count (longFirst : Bool) (j k x d : ℕ) (hd : d%3=1) :
      ∑ i ∈ range (3^(j+k)), joint longFirst j k (x+d*i) = (2:ℤ)^k := by
    induction j generalizing x d with
    | zero =>
      have ha (m : ℕ) : alive 0 m=1 := rfl
      cases longFirst
      · simpa [joint,ha,show ∀ i, x+d*i+1=(x+1)+d*i by intro i; omega] using full_survivors k (x+1) d hd
      · simpa [joint,ha] using full_survivors k x d hd
    | succ j ih =>
      rw [show j+1+k=(j+k)+1 by omega]
      obtain ⟨h₀,h₁,h₂⟩ := full_counts (j+k)
      rw [partition3 (fun i => joint longFirst (j+1) k (x+d*i)),h₀,h₁,h₂]
      conv_lhs => enter [1,1,2,i]; rw [←Nat.add_zero (3*i)]
      rw [joint_branch,joint_branch,joint_branch]
      have hd' : (4*d)%3=1 := by omega
      rw [ih _ _ hd',ih _ _ hd',ih _ _ hd']
      split_ifs <;> omega

  /- Separation of the successor states when both trajectories pass the current test. -/
  let jump (t : ℕ) := 4*(t/3) + t%3 + (if t%3=2 then 1 else 0)

  have jump_eq (x t : ℕ) (hx : ¬3∣x) (hy : ¬3∣x+t) :
      nextN (x+t)=nextN x+jump t := by
    obtain ⟨p,i,hi,rfl⟩ : ∃ p i : ℕ, i<3 ∧ x=3*p+i := ⟨x/3,x%3,by omega,by omega⟩
    obtain ⟨q,j,hj,rfl⟩ : ∃ q j : ℕ, j<3 ∧ t=3*q+j := ⟨t/3,t%3,by omega,by omega⟩
    unfold nextN jump
    interval_cases i <;> interval_cases j <;> split <;> omega

  /- Unnormalized two-point covariance of finite return-time approximations over a full period. -/
  let cov : ℕ → ℕ → ℤ :=
    Nat.rec (fun _ => 0) (fun h prev t =>
      if 3∣t then 6*3^h+2*prev (jump t) else -3*3^h+prev (jump t))

  have covZ (t : ℕ) : cov 0 t=0 := rfl
  have covS (h t : ℕ) : cov (h+1) t=(if 3∣t then 6*3^h+2*cov h (jump t) else -3*3^h+cov h (jump t)) := rfl

  let centered (h n : ℕ) := approx h n-3

  have center_step (h x d i : ℕ) : centered (h+1) (x+3*(d*i)) =
      if 3∣x then -2 else 1+centered h (nextN x+4*d*i) := by
    have hd : 3∣x+3*(d*i) ↔ 3∣x := by omega
    have hn : nextN (x+3*(d*i)) = nextN x+4*d*i := by
      unfold nextN
      rw [show 4*(x+3*(d*i))+2=(4*x+2)+3*(4*d*i) by ring,
          Nat.add_mul_div_left _ _ (by decide : 0<3)]
    simp only [centered,approxS,hd,hn]
    split <;> ring

  have cov_branch (h x d t : ℕ) (hd : d%3=1)
      (ih : ∀ x d, d%3=1 →
        ∑ i ∈ range (3^h), centered h (x+d*i)*centered h (x+d*i+jump t) = cov h (jump t)) :
      ∑ i ∈ range (3^h), centered (h+1) (x+3*(d*i))*centered (h+1) (x+t+3*(d*i)) =
        if 3∣x then (if 3∣x+t then 4*(3:ℤ)^h else -2*3^h)
        else (if 3∣x+t then -2*(3:ℤ)^h else 3^h+cov h (jump t)) := by
    have hd' : (4*d)%3=1 := by omega
    have mean (a : ℕ) : ∑ i ∈ range (3^h), centered h (a+4*d*i)=0 := full_mean h a _ hd'
    simp_rw [center_step]
    by_cases hx : 3∣x <;> by_cases hy : 3∣x+t
    · simp [hx,hy]; ring
    · simp only [hx,hy,if_true,if_false,mul_add,mul_one,sum_add_distrib,←mul_sum,mean,
        sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]; ring
    · simp only [hx,hy,if_true,if_false,add_mul,one_mul,sum_add_distrib,←sum_mul,mean,
        sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]; ring
    · have he (i : ℕ) : nextN (x+t)+4*d*i = nextN x+4*d*i+jump t := by rw [jump_eq x t hx hy]; omega
      simp only [hx,hy,if_false,add_mul,mul_add,one_mul,mul_one,sum_add_distrib,mean,
         sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      simp only [he,ih _ _ hd']
      ring

  have covariance (h x d t : ℕ) (hd : d%3=1) :
      ∑ i ∈ range (3^h), centered h (x+d*i)*centered h (x+d*i+t) = cov h t := by
    induction h generalizing x d t with
    | zero => simp [centered,approxZ,covZ]
    | succ h ih =>
      obtain ⟨h₀,h₁,h₂⟩ := full_counts h
      rw [partition3 (fun i => centered (h+1) (x+d*i)*centered (h+1) (x+d*i+t)),h₀,h₁,h₂]
      have e (r i : ℕ) : x+d*(3*i+r)=x+d*r+3*(d*i) := by ring
      have f (r i : ℕ) : x+d*r+3*(d*i)+t=x+d*r+t+3*(d*i) := by omega
      conv_lhs => enter [1,1,2,i]; rw [←Nat.add_zero (3*i)]
      simp only [e,f,cov_branch h _ d t hd (fun a b hb => ih a b (jump t) hb),covS]
      split_ifs <;> omega

  have variance (h : ℕ) : cov h 0 = 6*((3:ℤ)^h-2^h) := by
    induction h with
    | zero => simp [covZ]
    | succ h ih => simp [covS,jump,ih,pow_succ]; ring

  have adjacent_covariance (h : ℕ) : 2*cov h 1 = -3*((3:ℤ)^h-1) := by
    induction h with
    | zero => simp [covZ]
    | succ h ih =>
      simp only [covS,show ¬3∣1 by decide,if_false,show jump 1=1 by decide,pow_succ]
      linarith

  let horizon (n : ℕ) := Nat.log 4 (n+1)

  let residual (n : ℕ) : ℤ :=
    ∑ k ∈ range (n+1), tail (fun m => b m-3) (horizon n) k

  let penalty (n : ℕ) : ℤ :=
    (horizon n:ℤ)* ∑ k ∈ range (n+1), lost k

  have discrepancy_identity (n : ℕ) :
      a n - 3*(n:ℤ) =
        err (horizon n) 0 1 (n+1) + 3 + residual n - penalty n := by
    have e : ∀ k, b k = (approx (horizon n) k-3) + 3 +
         tail (fun m => b m-3) (horizon n) k - (horizon n : ℤ)*lost k := by
      intro k
      linarith only [exact_tail (horizon n) k]
    unfold a err residual penalty
    simp only [one_mul,zero_add,Finset.mul_sum]
    conv_lhs => enter [1,2,k]; rw [e k]
    simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring

  have approx_sqrt (n : ℕ) : |(err (horizon n) 0 1 (n+1) : ℝ)| ≤ 2*Real.sqrt (n+1) := by
    have hb := approx_error (horizon n) 0 1 (n+1) (by decide)
    have hcast : |(err (horizon n) 0 1 (n+1) : ℝ)| ≤ 2*((2:ℝ)^horizon n-1) := by exact_mod_cast hb
    have hn : 4^horizon n ≤ n+1 := Nat.pow_log_le_self 4 (by omega)
    have hn' : (4:ℝ)^horizon n ≤ (n:ℝ)+1 := by exact_mod_cast hn
    have hpow : ((2:ℝ)^horizon n)^2 = 4^horizon n := by rw [←pow_mul,mul_comm,pow_mul]; norm_num
    have hs := Real.sq_sqrt (show 0≤(n:ℝ)+1 by positivity)
    nlinarith [Real.sqrt_nonneg ((n:ℝ)+1),sq_nonneg (((2:ℝ)^horizon n)-Real.sqrt (n+1))]

  have low_bigO : (fun n : ℕ => (err (horizon n) 0 1 (n+1):ℝ)+3) =O[Filter.atTop]
      (fun n => Real.sqrt (n:ℝ)) := by
    apply Asymptotics.IsBigO.of_bound 7
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hs := Real.sq_sqrt (show 0≤(n:ℝ)+1 by positivity)
    have ht := Real.sq_sqrt (show 0≤(n:ℝ) by positivity)
    have hn₁ : 1 ≤ Real.sqrt (n:ℝ) := by rw [←Real.sqrt_one]; exact Real.sqrt_le_sqrt hn'
    have hn₂ : Real.sqrt ((n:ℝ)+1) ≤ 2*Real.sqrt (n:ℝ) := by
      nlinarith [Real.sqrt_nonneg ((n:ℝ)+1),Real.sqrt_nonneg (n:ℝ)]
    simp only [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ |(err (horizon n) 0 1 (n+1) : ℝ)| + |(3:ℝ)| := abs_add_le .. 
      _ ≤ _ := by nlinarith [approx_sqrt n,show |(3:ℝ)|=3 by norm_num]

  have combined_iff : (type_of% @OMA.S_oeis_a087790.main) ↔
      (fun n : ℕ => (residual n:ℝ)-(penalty n:ℝ)) =O[Filter.atTop] (fun n => Real.sqrt (n:ℝ)) := by
    have eqn (n : ℕ) : (a n:ℝ)-3*n = ((err (horizon n) 0 1 (n+1):ℝ)+3) + ((residual n:ℝ)-(penalty n:ℝ)) := by
      have he := discrepancy_identity n
      exact_mod_cast (show a n - 3*(n:ℤ) = _ from he.trans (by ring))
    constructor
    · intro h
      have hfun : (fun n : ℕ => (residual n:ℝ)-(penalty n:ℝ)) =
          (fun n : ℕ => (a n:ℝ)-3*n) - (fun n : ℕ => (err (horizon n) 0 1 (n+1):ℝ)+3) := by
        funext n
        simp only [Pi.sub_apply,eqn]
        ring
      rw [hfun]
      exact h.sub low_bigO
    · intro h
      simpa only [eqn,Pi.add_apply] using low_bigO.add h

  exact ⟨lower_prefix,asymptotic_lower,adjacent_return,
    ⟨approx,cov,fun _ => rfl,fun _ _ => rfl,approx_error,covariance,
      fun _ => rfl,fun _ _ => rfl,variance,adjacent_covariance⟩,
    fun (h₁ : H1) (h₂ : H2) => combined_iff.mpr (Asymptotics.IsBigO.sub
      (show (fun n : ℕ => (residual n:ℝ)) =O[Filter.atTop] _ from h₁)
      (show (fun n : ℕ => (penalty n:ℝ)) =O[Filter.atTop] _ from h₂))⟩

theorem asymptotic_lower (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in Filter.atTop, (3-ε)*((n:ℝ)+1) ≤ (a n:ℝ) :=
  return_time_estimates.2.1 ε hε

theorem adjacent_return (h n : ℕ) :
    ((b n = -1 ∨ (h:ℤ)<b n) ∧ (b (n+1) = -1 ∨ (h:ℤ)<b (n+1))) ↔ 3^h∣n+2 :=
  return_time_estimates.2.2.1 h n

/-- One of the adjacent initial states returns at precisely this valuation, and
the other cannot have returned sooner. -/
theorem first_adjacent_return (n : ℕ) :
    let v := (padicValNat 3 (n+2) : ℤ)
    (b n=v+1 ∨ b (n+1)=v+1) ∧
      (b n = -1 ∨ v < b n) ∧ (b (n+1) = -1 ∨ v < b (n+1)) := by
  let p := padicValNat 3 (n+2)
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hd : 3^p ∣ n+2 := pow_padicValNat_dvd
  have hn : ¬3^(p+1) ∣ n+2 := pow_succ_padicValNat_not_dvd (p := 3) (by omega : n+2≠0)
  have lo := (adjacent_return p n).mpr hd
  have hi := mt (adjacent_return (p+1) n).mp hn
  change (b n=(p:ℤ)+1 ∨ b (n+1)=(p:ℤ)+1) ∧ _
  exact ⟨by push_cast at hi; omega, lo⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087790.main :=
  return_time_estimates.2.2.2.2

end OMA.R_oeis_a087790_R2
