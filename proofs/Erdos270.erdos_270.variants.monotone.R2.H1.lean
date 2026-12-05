import OMAReductions.R_Erdos270_erdos_270_variants_monotone_R2
import Mathlib

/-! Rational approximations from the first place where the monotone order exceeds a cutoff.
The summation index n here corresponds to the integer n+1 in the original series. -/
noncomputable section
namespace Plateau270
open Finset Filter
open scoped Topology

def P (n k : ℕ) := (n+2).ascFactorial k
def term (n k : ℕ) : ℝ := ((P n k : ℕ) : ℝ)⁻¹
def den (n m : ℕ) := (m+1) * P n (m+1)
def tail (n m : ℕ) : ℝ := ((den n m : ℕ) : ℝ)⁻¹

theorem ppos (n k : ℕ) : 0 < P n k := Nat.ascFactorial_pos (n+1) _
theorem dpos (n m : ℕ) : 0 < den n m := Nat.mul_pos (by omega) (ppos _ _)
theorem psucc (n k : ℕ) : P n (k+1) = (n+2+k)*P n k := Nat.ascFactorial_succ

theorem anti (n : ℕ) : StrictAnti (term n) := by
  apply strictAnti_nat_of_succ_lt
  intro k
  apply inv_strictAnti₀ (by exact_mod_cast ppos n k)
  change (P n k : ℝ) < (P n (k+1) : ℝ)
  exact_mod_cast (show P n k < P n (k+1) by rw [psucc]; nlinarith [ppos n k])

theorem telescopes (n m : ℕ) : term n (m+2) = tail n m - tail (n+1) m := by
  let W := (den n m : ℝ) * (n+m+3)
  have hw : 0 < W := by dsimp [W]; exact mul_pos (by exact_mod_cast dpos n m) (by positivity)
  have htop : (n+2)*P (n+1) (m+1) = P n (m+2) := by
    rw [psucc n (m+1)]
    exact Nat.succ_ascFactorial (n+2) (m+1)
  have h₁ : (m+1:ℝ) * (P n (m+2) : ℝ) = W := by
    dsimp [W,den]; rw [psucc n (m+1)]; push_cast; ring
  have h₂ : (den (n+1) m : ℝ) * (n+2) = W := by
    rw [← h₁, ← htop]; unfold den; push_cast; ring
  unfold term tail
  apply (mul_left_inj' hw.ne').mp
  rw [sub_mul]
  have h₃ : (↑(P n (m+2)) : ℝ)⁻¹ * W = m+1 := by
    rw [← h₁]; field_simp [show (P n (m+2):ℝ) ≠ 0 by exact_mod_cast (ppos _ _).ne']
  have h₄ : (↑(den n m) : ℝ)⁻¹ * W = n+m+3 := by
    dsimp [W]; rw [inv_mul_cancel_left₀ (by exact_mod_cast (dpos n m).ne')]
  have h₅ : (↑(den (n+1) m) : ℝ)⁻¹ * W = n+2 := by
    rw [← h₂,inv_mul_cancel_left₀ (by exact_mod_cast (dpos (n+1) m).ne')]
  rw [h₃,h₄,h₅]; ring

theorem constant_tail (a m : ℕ) : HasSum (fun i => term (i+a) (m+2)) (tail a m) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => inv_nonneg.mpr (Nat.cast_nonneg _)) _).mpr
  have hd : Tendsto (fun i : ℕ => (den (i+a) m : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (f := fun i : ℕ => (i:ℝ)) _ tendsto_natCast_atTop_atTop
    intro i
    exact_mod_cast (show i ≤ den (i+a) m by
      have h := ppos (i+a) m
      unfold den
      apply le_trans _ (Nat.le_mul_of_pos_left _ (by omega : 0 < m+1))
      rw [psucc]
      apply le_trans _ (Nat.le_mul_of_pos_right _ h)
      omega)
  have hzero := tendsto_inv_atTop_zero.comp hd
  have hsum (N : ℕ) : ∑ i ∈ range N, term (i+a) (m+2) = tail a m - tail (N+a) m := by
    simp_rw [telescopes]
    simpa only [Nat.zero_add,Nat.add_right_comm] using sum_range_sub' (fun j => tail (j+a) m) N
  change Tendsto (fun N : ℕ => ∑ i ∈ range N, term (i+a) (m+2)) _ _
  simp_rw [hsum]
  change Tendsto (fun n => tail a m - tail (n+a) m) _ _
  simpa only [sub_zero] using (tendsto_const_nhds (x := tail a m)).sub (show Tendsto (fun i => tail (i+a) m) _ _ from hzero)

def capped (f : ℕ → ℕ) (m n : ℕ) := term n (min (f (n+1)) (m+2))
def approx (f : ℕ → ℕ) (m : ℕ) := ∑' n, capped f m n

theorem summable_orders (g : ℕ → ℕ) (hg : ∀ n, 2 ≤ g n) : Summable (fun n => term n (g n)) := by
  apply Summable.of_nonneg_of_le (fun n => inv_nonneg.mpr (Nat.cast_nonneg _))
    (fun n => (anti n).antitone (hg n))
  simpa using (constant_tail 0 0).summable

theorem official_series (f : ℕ → ℕ) : Erdos270.series f = ∑' n, term n (f (n+1)) := by
  apply tsum_congr
  intro n
  have hp (k : ℕ) : ∏ i ∈ Icc (n+2) (n+1+k), (i:ℝ) = (P n k : ℝ) := by
    induction k with
    | zero => simp [P]
    | succ k ih =>
      rw [← Nat.add_assoc, prod_Icc_succ_top (by omega),ih,psucc]
      push_cast; ring
  rw [hp]; rfl

/-- A cutoff a specifies precisely which terms first exceed order m+2. -/
def Crossing (f : ℕ → ℕ) (m a : ℕ) := ∀ n, m+2 < f (n+1) ↔ a ≤ n

theorem completion_at (f : ℕ → ℕ) (hf : ∀ n, 2 ≤ f (n+1)) {m a : ℕ}
    (hb : ∀ i < a, f (i+1) ≤ m+2) (he : ∀ i, a ≤ i → m+2 ≤ f (i+1)) : approx f m =
    (∑ i ∈ range a, term i (f (i+1))) + tail a m := by
  have hs := summable_orders (fun n => min (f (n+1)) (m+2))
    (fun n => le_min (hf n) (by omega))
  have h := hs.sum_add_tsum_nat_add a
  change _ + _ = approx f m at h
  rw [← h]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [min_eq_left (hb _ (mem_range.mp hi))]
  · rw [← (constant_tail a m).tsum_eq]
    apply tsum_congr
    intro i
    rw [min_eq_right (he _ (by omega))]

theorem completion (f : ℕ → ℕ) (hf : ∀ n, 2 ≤ f (n+1)) {m a : ℕ}
    (ha : Crossing f m a) : approx f m =
    (∑ i ∈ range a, term i (f (i+1))) + tail a m := by
  apply completion_at f hf
  · intro i hi
    exact le_of_not_gt (fun h => hi.not_ge ((ha i).mp h))
  · intro i hi
    exact ((ha i).mpr hi).le

theorem step (f : ℕ → ℕ) (hf : ∀ n, 2 ≤ f (n+1)) {m a : ℕ} (ha : Crossing f m a) :
    approx f (m+1) = approx f m - tail a m + tail a (m+1) := by
  rw [completion f hf ha, completion_at f hf (m := m+1) (a := a)]
  · ring
  · intro i hi
    have hh := (ha i).not.mpr hi.not_ge
    omega
  · intro i hi
    have hh := (ha i).mpr hi
    omega

theorem gap (f : ℕ → ℕ) (hf : ∀ n, 2 ≤ f (n+1)) {m a : ℕ}
    (ha : Crossing f m a) :
    0 < approx f m - Erdos270.series f ∧ approx f m - Erdos270.series f ≤ tail a m := by
  have hs := summable_orders (fun n => f (n+1)) hf
  rw [official_series]
  constructor
  · apply sub_pos.mpr
    apply Summable.tsum_lt_tsum (i := a) (fun n => (anti n).antitone (min_le_left _ _)) _
      hs (summable_orders _ (fun n => le_min (hf n) (by omega)))
    have haa := (ha a).mpr le_rfl
    exact (anti a) ((min_le_right _ _).trans_lt haa)
  · rw [completion f hf ha, ← hs.sum_add_tsum_nat_add a]
    have hpos : 0 ≤ ∑' i, term (i+a) (f (i+a+1)) := tsum_nonneg (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    linarith

def multiplier (n m : ℕ) := (m+2)*(m+1)*P n (m+2)
def height (a : ℕ → ℕ) (D : ℕ) : ℕ → ℕ
  | 0 => D
  | m+1 => height a D m * multiplier (a m) m

theorem mul_tail (a m : ℕ) :
    (multiplier a m : ℝ) * tail a m = ((m+2)*(a+m+3) : ℕ) ∧
    (multiplier a m : ℝ) * tail a (m+1) = (m+1 : ℕ) := by
  have h₁ : multiplier a m = ((m+2)*(a+m+3)) * den a m := by
    unfold multiplier den; rw [psucc a (m+1)]; ring
  have h₂ : multiplier a m = (m+1) * den a (m+1) := by unfold multiplier den; ring
  constructor
  · unfold tail; rw [h₁,Nat.cast_mul,mul_inv_cancel_right₀ (by exact_mod_cast (dpos a m).ne')]
  · unfold tail; rw [h₂,Nat.cast_mul,mul_inv_cancel_right₀ (by exact_mod_cast (dpos a (m+1)).ne')]

theorem base (f : ℕ → ℕ) (hf : ∀ n, 2 ≤ f (n+1)) : approx f 0 = 1/2 := by
  rw [completion_at f hf (m := 0) (a := 0) (by omega) (fun i _ => hf i)]
  norm_num [tail,den,P,Nat.ascFactorial]

/-- Any rational value forces all the first crossings to satisfy the explicit height bounds. -/
theorem rational_height (f a : ℕ → ℕ) (hf : ∀ n, 2 ≤ f (n+1))
    (ha : ∀ m, Crossing f m (a m)) (q : ℚ) (hq : Erdos270.series f = (q : ℝ)) :
    ∀ m, den (a m) m ≤ height a (2*q.den) m := by
  let D := height a (2*q.den)
  have hd (m : ℕ) : 0 < D m := by
    induction m with
    | zero => exact Nat.mul_pos (by decide) q.den_pos
    | succ m ih => exact Nat.mul_pos ih (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (ppos _ _))
  have Z (m : ℕ) : ∃ z : ℤ, (D m : ℝ) * (approx f m - Erdos270.series f) = z := by
    induction m with
    | zero =>
      refine ⟨(q.den : ℤ) - 2*q.num,?_⟩
      rw [base f hf,hq,Rat.cast_def]
      change ((2*q.den : ℕ) : ℝ) * _ = _
      push_cast; field_simp [show (q.den:ℝ) ≠ 0 by exact_mod_cast q.den_pos.ne']
    | succ m ih =>
      obtain ⟨z,hz⟩ := ih
      let M := multiplier (a m) m
      refine ⟨(M:ℤ)*z - D m * (((m+2)*(a m+m+3) : ℕ) : ℤ) + D m * ((m+1 : ℕ):ℤ),?_⟩
      change (((D m * M : ℕ):ℝ)) * _ = _
      have ht := mul_tail (a m) m
      rw [step f hf (ha m),Nat.cast_mul]
      calc
        _ = (M:ℝ) * ((D m : ℝ) * (approx f m - Erdos270.series f)) -
            D m * ((M:ℝ) * tail (a m) m) + D m * ((M:ℝ) * tail (a m) (m+1)) := by ring
        _ = _ := by rw [hz,ht.1,ht.2]; push_cast; ring
  intro m
  obtain ⟨z,hz⟩ := Z m
  have hg := gap f hf (ha m)
  have hz' : (0:ℝ) < z := hz ▸ mul_pos (by exact_mod_cast hd m) hg.1
  have hz0 : (0:ℤ) < z := by exact_mod_cast hz'
  have hz1 : (1:ℝ) ≤ z := by exact_mod_cast (show (1:ℤ) ≤ z by omega)
  have h := mul_le_mul_of_nonneg_left hg.2 (show 0 ≤ (D m:ℝ) by positivity)
  rw [hz] at h
  have hle : (1:ℝ) ≤ (D m:ℝ) / (den (a m) m:ℝ) := by simpa [tail,div_eq_mul_inv] using hz1.trans h
  have hh := (le_div_iff₀ (show 0 < (den (a m) m : ℝ) by exact_mod_cast dpos _ _)).mp hle
  exact_mod_cast (show (den (a m) m : ℝ) ≤ (D m : ℝ) by simpa using hh)

/-- Finitely many orders below two contribute a rational change of sum. -/
theorem normalize (f : ℕ → ℕ) (ht : Tendsto f atTop atTop) :
    ∃ r : ℚ, Erdos270.series f =
      Erdos270.series (fun n => max 2 (f n)) + (r : ℝ) := by
  let g := fun n => max 2 (f n)
  obtain ⟨N,hN⟩ := (ht.eventually_ge_atTop 2).exists_forall_of_atTop
  have hg := summable_orders (fun n => g (n+1)) (fun n => le_max_left _ _)
  have same (i : ℕ) : term (i+N) (f (i+N+1)) = term (i+N) (g (i+N+1)) := by
    rw [show g (i+N+1) = f (i+N+1) from max_eq_right (hN _ (by omega))]
  have hs : Summable (fun n => term n (f (n+1))) := by
    apply (summable_nat_add_iff N).mp
    exact ((summable_nat_add_iff N).mpr hg).congr fun i => (same i).symm
  let R (n k : ℕ) : ℚ := (P n k : ℚ)⁻¹
  refine ⟨∑ i ∈ range N, (R i (f (i+1)) - R i (g (i+1))),?_⟩
  rw [official_series,official_series,← hs.sum_add_tsum_nat_add N,← hg.sum_add_tsum_nat_add N]
  rw [Finset.sum_sub_distrib]
  have he : (∑' i, term (i+N) (f (i+N+1))) = ∑' i, term (i+N) (g (i+N+1)) := tsum_congr same
  rw [he]
  push_cast [R,term]
  ring

theorem crossings_exist (f : ℕ → ℕ) (hm : Monotone f) (ht : Tendsto f atTop atTop) :
    ∃ a : ℕ → ℕ, ∀ m, Crossing f m (a m) := by
  classical
  have habove (m : ℕ) : ∃ n : ℕ, m+2 < f (n+1) := by
    obtain ⟨x,hx⟩ := (ht.eventually_ge_atTop (m+3)).exists
    exact ⟨x,(show m+2 < f x by omega).trans_le (hm (Nat.le_succ x))⟩
  refine ⟨fun m => Nat.find (habove m),fun m n => ⟨Nat.find_min' (habove m),fun hn => ?_⟩⟩
  exact (Nat.find_spec (habove m)).trans_le (hm (Nat.succ_le_succ hn))

theorem log_crossing {a m D : ℕ} (h : den a m ≤ D) :
    ((m:ℝ)+1)*Real.log ((a:ℝ)+2) ≤ Real.log (D:ℝ) := by
  have hp := Nat.pow_succ_le_ascFactorial (a+2) (m+1)
  have hh : (a+2)^(m+1) ≤ D := hp.trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < m+1)).trans h)
  have hr := Real.log_le_log (show (0:ℝ) < ((a:ℝ)+2)^(m+1) by positivity)
    (show ((a:ℝ)+2)^(m+1) ≤ (D:ℝ) by exact_mod_cast hh)
  simpa only [Real.log_pow,Nat.cast_add,Nat.cast_one] using hr

theorem log_step {a : ℕ → ℕ} {b m : ℕ} (h : den (a m) m ≤ height a b m) :
    Real.log (height a b (m+1):ℝ) ≤ 2*Real.log (height a b m:ℝ) +
      Real.log ((a m:ℝ)+2) + 2*Real.log ((m:ℝ)+2) := by
  let D := height a b m
  have hd : 0 < D := (dpos _ _).trans_le h
  have he : multiplier (a m) m = (m+2)*(a m+m+3)*den (a m) m := by
    unfold multiplier den; rw [psucc (a m) (m+1)]; ring
  have hah : a m + m+3 ≤ (m+2)*(a m+2) := by nlinarith
  have hb : height a b (m+1) ≤ D*D*((m+2)*(m+2))*(a m+2) := by
    change D*multiplier (a m) m ≤ _
    rw [he]
    have hh := Nat.mul_le_mul_left D (Nat.mul_le_mul (Nat.mul_le_mul_left (m+2) hah) h)
    convert hh using 1; ring
  have hl := Real.log_le_log (show 0 < (height a b (m+1):ℝ) by
    exact_mod_cast Nat.mul_pos hd (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (ppos (a m) (m+2))))
    (show (height a b (m+1):ℝ) ≤ (D:ℝ)*D*(((m:ℝ)+2)*(m+2))*((a m:ℝ)+2) by exact_mod_cast hb)
  have h₀ : (D:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul h₀ h₀,Real.log_mul (by positivity) (by positivity)] at hl
  change _ ≤ 2*Real.log (D:ℝ) + _ + _
  linarith

/-- Squaring the height recurrence gives the factor 4^m (2m+1). -/
theorem square_growth (a : ℕ → ℕ) (b : ℕ) (h : ∀ m, den (a m) m ≤ height a b m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      (((m:ℝ)+1)*Real.log ((a m:ℝ)+2))^2 ≤ C*4^m*(2*m+1) := by
  let d := fun m => Real.log (height a b m:ℝ)
  let u := fun m : ℕ => d m + 4*((m:ℝ)+4)^2
  have dh (m : ℕ) : 0 ≤ d m := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ height a b m from (dpos _ _).trans_le (h m)))
  have uh (m : ℕ) : 0 ≤ u m := add_nonneg (dh m) (by positivity)
  have hstep (m : ℕ) : ((m:ℝ)+1)*u (m+1) ≤ (2*m+3)*u m := by
    have hh := mul_le_mul_of_nonneg_left (log_step (h m)) (show 0 ≤ (m:ℝ)+1 by positivity)
    have hl := log_crossing (h m)
    have ht := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (show 0 < (m:ℝ)+2 by positivity)) (show 0 ≤ (m:ℝ)+1 by positivity)
    unfold u d
    push_cast
    nlinarith only [hh,hl,ht,Nat.cast_nonneg (α := ℝ) m,sq_nonneg (m:ℝ)]
  let C := (u 0)^2
  have hc : 0 ≤ C := sq_nonneg _
  have hg (m : ℕ) : (u m)^2 ≤ C*(4:ℝ)^m*(2*m+1) := by
    induction m with
    | zero => simp [C]
    | succ m ih =>
      have hr := pow_le_pow_left₀ (mul_nonneg (by positivity) (uh (m+1))) (hstep m) 2
      rw [mul_pow,mul_pow] at hr
      have hi := mul_le_mul_of_nonneg_left ih (sq_nonneg (2*(m:ℝ)+3))
      have he : (2*(m:ℝ)+3)^2*(2*m+1) ≤ ((m:ℝ)+1)^2 * 4*(2*m+3) := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hj := mul_le_mul_of_nonneg_left he (mul_nonneg hc (by positivity : 0 ≤ (4:ℝ)^m))
      apply le_of_mul_le_mul_left (a := ((m:ℝ)+1)^2) _ (by positivity)
      rw [pow_succ (4:ℝ) m]
      push_cast
      nlinarith only [hr,hi,hj]
  refine ⟨C,hc,fun m => ?_⟩
  have hl := log_crossing (h m)
  have hh : ((m:ℝ)+1)*Real.log ((a m:ℝ)+2) ≤ u m := by
    unfold u; exact hl.trans (le_add_of_nonneg_right (by positivity))
  exact (pow_le_pow_left₀ (mul_nonneg (by positivity) (Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (a m); linarith))) hh 2).trans (hg m)

theorem order_bound (f : ℕ → ℕ) (hf : ∀ n, 2 ≤ f (n+1)) (hm : Monotone f)
    (ht : Tendsto f atTop atTop) (q : ℚ) (hq : Erdos270.series f = (q:ℝ)) :
    ∃ C : ℝ, ∀ n : ℕ,
      ((f (n+1):ℝ)+1)*(Real.log ((n:ℝ)+2))^2 ≤ C*(4:ℝ)^(f (n+1)) := by
  obtain ⟨a,ha⟩ := crossings_exist f hm ht
  obtain ⟨C,hC,hbound⟩ := square_growth a (2*q.den) (rational_height f a hf ha q hq)
  refine ⟨C,fun n => ?_⟩
  let m := f (n+1)-2
  have he : f (n+1) = m+2 := by dsimp [m]; have := hf n; omega
  have hn : n < a m := by
    by_contra! h
    have := (ha m n).mpr h
    omega
  have hlog := Real.log_le_log (by positivity : 0 < (n:ℝ)+2)
    (show (n:ℝ)+2 ≤ (a m:ℝ)+2 by exact_mod_cast (show n+2 ≤ a m+2 by omega))
  have hlog0 : 0 ≤ Real.log ((n:ℝ)+2) := Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have hh := pow_le_pow_left₀ (mul_nonneg (by positivity) hlog0)
    (mul_le_mul_of_nonneg_left hlog (show 0 ≤ (m:ℝ)+1 by positivity)) 2
  have hs := hh.trans (hbound m)
  rw [mul_pow] at hs
  have hx := mul_le_mul_of_nonneg_left hs (show 0 ≤ (m:ℝ)+3 by positivity)
  have hz : ((m:ℝ)+3)*(2*m+1) ≤ 16*((m:ℝ)+1)^2 := by nlinarith [sq_nonneg (m:ℝ),Nat.cast_nonneg (α := ℝ) m]
  have hy := mul_le_mul_of_nonneg_left hz (mul_nonneg hC (by positivity : 0 ≤ (4:ℝ)^m))
  rw [he,pow_add]
  push_cast
  apply le_of_mul_le_mul_left (a := ((m:ℝ)+1)^2) _ (by positivity)
  nlinarith only [hx,hy]

theorem quantitative (f : ℕ → ℕ) (hm : Monotone f) (ht : Tendsto f atTop atTop)
    (q : ℚ) (hq : Erdos270.series f = (q:ℝ)) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ((f n:ℝ)+1)*(Real.log ((n:ℝ)+1))^2 ≤ K*(4:ℝ)^(f n) := by
  let g := fun n => max 2 (f n)
  have gm : Monotone g := fun i j hij => max_le_max_left 2 (hm hij)
  have gt : Tendsto g atTop atTop := tendsto_atTop_mono (fun n => le_max_right 2 (f n)) ht
  obtain ⟨r,hr⟩ := normalize f ht
  have he : Erdos270.series g = ((q-r:ℚ):ℝ) := by
    change Erdos270.series f = Erdos270.series g + (r:ℝ) at hr
    push_cast; linarith
  obtain ⟨K,hK⟩ := order_bound g (fun n => le_max_left _ _) gm gt (q-r) he
  refine ⟨K,?_⟩
  filter_upwards [eventually_ge_atTop 1,ht.eventually_ge_atTop 2] with n hn hf
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hh := hK i
  rw [show g (i+1) = f (i+1) from max_eq_right hf] at hh
  simpa only [Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using hh

end Plateau270

theorem OMA.solution : OMA.R_Erdos270_erdos_270_variants_monotone_R2.H1 :=
  Plateau270.quantitative
