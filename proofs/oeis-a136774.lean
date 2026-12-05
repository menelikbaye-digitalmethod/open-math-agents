import OMAStatements.S_oeis_a136774

/-!
# The missing trailing-zero counts in base sixteen

Use Legendre's formula for the two-adic valuation of a factorial. Each block
of 32 factorials attains a contiguous interval of zero counts, and consecutive
blocks are disjoint. Its interval has seven or eight terms according to the
binary digit sum of the block index modulo four. Across sixteen adjacent
indices the signed discrepancy is multiplied by -4. This gives a square-root
error in the missing-value count and hence the proposed asymptotic.

Conjecture: Charles R. Greathouse IV, https://oeis.org/A136774
For the factorial valuation and jump framework see Antonio M. Oller-Marcén,
https://arxiv.org/abs/0906.4868.
-/
open Finset Filter Asymptotics
open scoped BigOperators Topology
namespace FactorialGaps

def s (k : ℕ) : ℕ := (Nat.digits 2 k).sum
abbrev v (k : ℕ) := padicValNat 2 k.factorial
abbrev z (k : ℕ) := v k / 4

theorem leg (k : ℕ) : v k + s k = k := by
  have h := sub_one_mul_padicValNat_factorial (p:=2) k
  have hl := Nat.digit_sum_le 2 k
  norm_num at h; unfold s v; omega

theorem binary (k b : ℕ) (hb : b < 2) : s (2*k+b) = s k + b := by
  have h := padicValNat_factorial_mul_add (p:=2) k hb
  rw [padicValNat_factorial_mul] at h
  have := leg (2*k+b); have := leg k
  dsimp only [v] at *; omega

theorem block (h t b : ℕ) (hb : b < 2^h) : s (2^h*t+b) = s t+s b := by
  induction h generalizing b with
  | zero => simp_all [s]
  | succ h ih =>
    have e : 2^(h+1)*t+b = 2*(2^h*t+b/2)+b%2 := by rw [pow_succ',Nat.mul_assoc]; omega
    rw [e,binary _ _ (by omega),ih (b/2) (by rw [pow_succ] at hb; omega)]
    have e' := binary (b/2) (b%2) (by omega)
    rw [show 2*(b/2)+b%2=b by omega] at e'; omega

theorem vblock (t b : ℕ) (hb : b < 32) : v (32*t+b) = 31*t+v t+v b := by
  have h : s (32*t+b) = s t+s b := block 5 t b hb
  have := leg (32*t+b); have := leg t; have := leg b; omega

theorem zmono : Monotone z := by
  apply monotone_nat_of_le_succ
  intro k; dsimp only [z,v]; rw [Nat.factorial_succ, padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _)]
  omega

def smallVal (b : ℕ) := b - s b
theorem smallVal_eq (b : ℕ) : smallVal b = v b := by have := leg b; unfold smallVal; omega

theorem small_steps : ∀ b < 31, smallVal (b+1) ≤ smallVal b + 4 := by
  intro b hb; interval_cases b <;> decide +kernel

theorem block_step (t b : ℕ) (hb : b < 31) : z (32*t+b+1) ≤ z (32*t+b)+1 := by
  have h := small_steps b hb
  simp only [smallVal_eq] at h
  unfold z
  rw [Nat.add_assoc,vblock t (b+1) (by omega),vblock t b (by omega)]
  omega

theorem block_separate (t : ℕ) : z (32*t+31) < z (32*(t+1)) := by
  have hl : v 31 = 26 := (smallVal_eq 31).symm.trans (by decide +kernel)
  have hle : v t ≤ v (t+1) := by
    dsimp only [v]; rw [Nat.factorial_succ, padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _)]; omega
  have hzero : v 0 = 0 := by simp [v]
  have he := vblock (t+1) 0 (by decide)
  simp only [Nat.add_zero,hzero] at he
  dsimp only [z]; rw [he,vblock t 31 (by decide),hl]; omega

/-- A zero count is attained in this block exactly on this contiguous interval. -/
theorem block_covers (t m : ℕ) (lo : z (32*t) ≤ m) (hi : m ≤ z (32*t+31)) :
    ∃ k, z k = m := by
  suffices aux : ∀ b ≤ 31, z (32*t+b) ≥ m → ∃ k, z k = m by exact aux 31 le_rfl hi
  intro b
  induction b with
  | zero => intro _ h; exact ⟨32*t, by simpa using le_antisymm lo h⟩
  | succ b ih =>
    intro hb h
    by_cases h' : m ≤ z (32*t+b)
    · exact ih (by omega) h'
    · have := block_step t b (by omega)
      rw [← Nat.add_assoc] at h
      exact ⟨32*t+b+1, by omega⟩

def color (x : ℕ) : ℤ := if x%4 = 1 ∨ x%4 = 2 then 1 else -1

def disc (n : ℕ) : ℤ := ∑ i ∈ range n, color (s i)

theorem color_mod (a b : ℕ) : color (a+b) = color (a%4+b) := by
  simp only [color, Nat.add_mod a b 4, Nat.add_mod (a%4) b 4, Nat.mod_mod]

theorem color16 (t : ℕ) : ∑ b ∈ range 16, color (s (16*t+b)) = -4 * color (s t) := by
  have e : ∀ b ∈ range 16, s (16*t+b) = s t+s b := fun b hb => block 4 t b (mem_range.mp hb)
  rw [sum_congr rfl (fun b hb => congrArg color (e b hb))]
  simp_rw [color_mod (s t)]
  have h : ∀ r < 4, ∑ b ∈ range 16, color (r+s b) = -4 * color r := by
    intro r hr; interval_cases r <;> decide +kernel
  simpa [color] using h (s t % 4) (by omega)

theorem disc16 (n : ℕ) : disc (16*n) = -4*disc n := by
  induction n with
  | zero => simp [disc]
  | succ n ih =>
    unfold disc at *
    rw [Nat.mul_succ, sum_range_add, color16, ih, sum_range_succ]; ring

theorem diff_bound (a b : ℕ) : |disc (a+b)-disc a| ≤ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have he : disc (a+(b+1)) = disc (a+b)+color (s (a+b)) := by
      simp [disc,← Nat.add_assoc,sum_range_succ]
    have hc : |color (s (a+b))| = 1 := by unfold color; split <;> norm_num
    rw [he,show disc (a+b)+color (s (a+b))-disc a =
      (disc (a+b)-disc a)+color (s (a+b)) by ring]
    exact (abs_add_le ..).trans (by push_cast; linarith)

theorem discrepancy_sq (n : ℕ) (hn : 0 < n) : (|disc n|+5)^2 ≤ 400*(n:ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 16
    · have h0 := diff_bound 0 n
      simp [disc] at h0
      change |disc n| ≤ _ at h0
      have hl : (n:ℤ) ≤ 15 := by omega
      have hp : (1:ℤ) ≤ n := by omega
      nlinarith [sq_nonneg (disc n), abs_nonneg (disc n),
        mul_nonneg (by linarith : 15 - |disc n| ≥ 0) (by positivity : 15 + |disc n| ≥ 0)]
    · have hq := ih (n/16) (by omega) (by omega)
      have he : n = 16*(n/16)+n%16 := by omega
      have hb := diff_bound (16*(n/16)) (n%16)
      rw [← he,disc16] at hb
      have ht := abs_add_le (disc n - -4*disc (n/16)) (-4*disc (n/16))
      rw [sub_add_cancel, abs_mul] at ht
      norm_num at ht hb
      have hr : (n:ℤ)%16 ≤ 15 := by omega
      have hbound : |disc n|+5 ≤ 4*(|disc (n/16)|+5) := by linarith
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ |disc n|+5) hbound 2
      have hrem : 16*((n/16:ℕ):ℤ) ≤ n := by omega
      nlinarith

def missing (m : ℕ) : Prop := ¬ ∃ k, z k = m
open Classical in
noncomputable def cnt (m : ℕ) := Nat.count missing m

theorem occupancy (t : ℕ) :
    2*((z (32*t+31) : ℤ) - z (32*t) + 1) = 15+color (s t) := by
  have hv := vblock t 31 (by decide)
  have hz := vblock t 0 (by decide)
  have hl : v 31 = 26 := (smallVal_eq 31).symm.trans (by decide +kernel)
  have := leg t
  rw [hl] at hv
  simp only [show v 0 = 0 by simp [v],Nat.add_zero] at hz
  unfold z color; split <;> omega

theorem missing_between {t m : ℕ} (hlo : z (32*t+31) < m) (hhi : m < z (32*(t+1))) :
    missing m := by
  rintro ⟨k,rfl⟩
  rcases le_or_gt k (32*t+31) with h|h
  · exact hlo.not_ge (zmono h)
  · exact hhi.not_ge (zmono (by omega))

theorem count_step (t : ℕ) :
    (cnt (z (32*(t+1))) : ℤ) - cnt (z (32*t)) =
      (z (32*(t+1)) : ℤ) - z (32*t+31) - 1 := by
  classical
  let a := z (32*t)
  let b := z (32*t+31)+1
  let c := z (32*(t+1))
  have hab : a ≤ b := Nat.le_succ_of_le (zmono (Nat.le_add_right _ _))
  have hbc : b ≤ c := block_separate t
  have eq1 : cnt b = cnt a := by
    unfold cnt
    conv_lhs => rw [show b=a+(b-a) by omega, Nat.count_add]
    have hz : Nat.count (fun k => missing (a+k)) (b-a) = 0 := by
      apply Nat.count_of_forall_not
      intro k hk; exact fun h => h (block_covers t (a+k) (by dsimp [a]; omega)
        (by dsimp [b] at hk; omega))
    rw [hz, Nat.add_zero]
  have eq2 : cnt c = cnt b+(c-b) := by
    unfold cnt
    conv_lhs => rw [show c=b+(c-b) by omega, Nat.count_add]
    congr 1
    apply Nat.count_of_forall
    intro k hk; exact missing_between (t:=t) (by dsimp [b]; omega) (by change _ < c; omega)
  change (cnt c:ℤ)-cnt a = (c:ℤ)-z (32*t+31)-1
  rw [eq1] at eq2; dsimp [b] at eq2 hbc; omega

theorem exact_count (t : ℕ) :
    2*(cnt (z (32*t)) : ℤ) = 2*(z (32*t) : ℤ) - 15*t - disc t := by
  induction t with
  | zero =>
    classical
    simp [cnt,z,v,disc]
  | succ t ih =>
    have h := count_step t
    have occ := occupancy t
    rw [show disc (t+1)=disc t+color (s t) by simp [disc,sum_range_succ]]
    rw [Nat.cast_succ]; linarith

theorem digit_square (n : ℕ) : (s n : ℤ)^2 ≤ 4*n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · interval_cases n <;> decide +kernel
    · have hq := ih (n/2) (by omega)
      have he := binary (n/2) (n%2) (by omega)
      rw [show 2*(n/2)+n%2=n by omega] at he
      have hr : ((n%2:ℕ):ℤ) ≤ 1 := by omega
      have hrel : 2*((n/2:ℕ):ℤ)+((n%2:ℕ):ℤ) = n := by omega
      rw [he,Nat.cast_add]
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (s (n/2):ℤ)+((n%2:ℕ):ℤ))
        (by linarith : (s (n/2):ℤ)+((n%2:ℕ):ℤ) ≤ s (n/2)+1) 2
      by_cases hh : (3:ℤ) ≤ s (n/2)
      · nlinarith [mul_nonneg (by linarith : (s (n/2):ℤ)-3 ≥ 0) (by positivity : (s (n/2):ℤ)+1 ≥ 0)]
      · by_cases hn2 : n=2
        · subst n; decide +kernel
        · have := pow_le_pow_left₀ (by positivity : (0:ℤ) ≤ s (n/2)+1)
              (by omega : (s (n/2):ℤ)+1 ≤ 3) 2
          have n3 : (3:ℤ) ≤ n := by omega
          nlinarith

theorem count_lipschitz {a b : ℕ} (h : a ≤ b) : cnt a ≤ cnt b ∧ cnt b ≤ cnt a+(b-a) := by
  classical
  unfold cnt
  constructor
  · exact Nat.count_monotone missing h
  · conv_lhs => rw [show b=a+(b-a) by omega, Nat.count_add]
    exact Nat.add_le_add_left (Nat.count_le _) _

theorem global_error (m : ℕ) : (16*(cnt m:ℤ)-m)^2 ≤ 1000000*((m:ℤ)+1) := by
  let t := m/8
  let a := z (32*t)
  have hr : 8*t ≤ m ∧ m < 8*t+8 := by dsimp [t]; omega
  have he := exact_count t
  change 2*(cnt a:ℤ) = 2*(a:ℤ)-15*t-disc t at he
  have hv := vblock t 0 (by decide)
  simp only [show v 0=0 by simp [v],Nat.add_zero] at hv
  have hl := leg t
  have ha : a ≤ 8*t ∧ 8*t ≤ a+(s t+1) := by dsimp [a,z]; omega
  have hc := count_lipschitz (show a ≤ m by omega)
  have hd : |disc t|^2 ≤ 400*(t:ℤ) := by
    rcases Nat.eq_zero_or_pos t with h|h
    · simp [h,disc]
    · have := discrepancy_sq t h
      nlinarith [abs_nonneg (disc t)]
  have hs := digit_square t
  have h1 := neg_abs_le (disc t)
  have h2 := le_abs_self (disc t)
  have bound : |16*(cnt m:ℤ)-m| ≤ 32*(s t:ℤ)+151+8*|disc t| := by
    rw [abs_le]; constructor <;> omega
  have hsq := pow_le_pow_left₀ (abs_nonneg _) bound 2
  rw [sq_abs] at hsq
  have ht : (t:ℤ) ≤ m := by omega
  nlinarith [sq_nonneg (32*(s t:ℤ)-151), sq_nonneg (151-8*|disc t|),
    sq_nonneg (32*(s t:ℤ)-8*|disc t|)]

theorem missing_infinite : (Set.ofPred missing).Infinite := by
  classical
  intro hf
  let K := hf.toFinset.card
  let m := 10000000*(K+1)
  have hc : cnt m ≤ K := Nat.count_le_card hf m
  have he := global_error m
  have hbig : (4000002:ℤ) ≤ m := by dsimp [m]; omega
  have hsmall : (32:ℤ)*(cnt m:ℤ) ≤ m := by dsimp [m] at *; omega
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (m:ℤ))
      (by omega : (m:ℤ) ≤ 2*(m-16*(cnt m:ℤ))) 2
  nlinarith [mul_nonneg (by linarith : (m:ℤ)-4000001 ≥ 0) (by positivity : (m:ℤ)+1 ≥ 0)]

theorem ratio_limit : Tendsto (fun m : ℕ => 16*((cnt m:ℝ)+1)/m) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (4000000 / ε^2)
  refine ⟨max 2 N, fun n hn => ?_⟩
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (le_max_left 2 N).trans hn
  have hn' : (4000000:ℝ)/ε^2 < n := hN.trans_le (by exact_mod_cast (le_max_right 2 N).trans hn)
  have he : (16*(cnt n:ℝ)-n)^2 ≤ 1000000*((n:ℝ)+1) := by exact_mod_cast global_error n
  have hmul := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hn'
  have hstrict : (4000000:ℝ)*n < ((n:ℝ)*ε)^2 := by
    have := mul_lt_mul_of_pos_left hmul (by linarith : (0:ℝ)<n)
    nlinarith
  have hnew : (16*((cnt n:ℝ)+1)-n)^2 < ((n:ℝ)*ε)^2 := by
    nlinarith [sq_nonneg (16*(cnt n:ℝ)-n-16)]
  have hn0 : (0:ℝ)<n := by linarith
  rw [Real.dist_eq, show 16*((cnt n:ℝ)+1)/(n:ℝ)-1 =
    (16*((cnt n:ℝ)+1)-n)/n by field_simp, abs_div,abs_of_pos hn0,div_lt_iff₀ hn0]
  have hab := abs_lt_of_sq_lt_sq hnew (by positivity)
  linarith

theorem asymp_missing : IsEquivalent atTop (fun n : ℕ => (Nat.nth missing (n-1):ℝ))
    (fun n : ℕ => 16*(n:ℝ)) := by
  classical
  let f (n : ℕ) := Nat.nth missing (n-1)
  have hf : Tendsto f atTop atTop := by
    apply tendsto_atTop.mpr
    intro b; rw [eventually_atTop]
    refine ⟨b+1, fun n hn => ?_⟩
    have h : n-1 ≤ f n := Nat.le_nth fun hfin => (missing_infinite hfin).elim
    omega
  have hlim := ratio_limit.comp hf
  have hr : Tendsto (fun n : ℕ => (16*(n:ℝ))/(f n : ℝ)) atTop (𝓝 1) := by
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hc : cnt (f n) = n-1 := Nat.count_nth_of_infinite missing_infinite _
    change 16*((cnt (f n):ℝ)+1)/f n = _
    rw [hc, Nat.cast_sub hn, Nat.cast_one]; ring
  apply isEquivalent_of_tendsto_one
  change Tendsto (fun n : ℕ => (f n : ℝ)/(16*n)) atTop (𝓝 1)
  simpa [f] using hr.inv₀ (by norm_num : (1:ℝ) ≠ 0)

theorem missing_eq : missing = OMA.S_oeis_a136774.Missed := by
  funext m
  apply propext
  unfold missing OMA.S_oeis_a136774.Missed
  apply not_congr
  apply exists_congr
  intro k
  have he (r : ℕ) : 16^r ∣ k.factorial ↔ 4*r ≤ v k := by
    rw [show 16^r = (2:ℕ)^(4*r) by rw [pow_mul]; rfl]
    exact padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)
  rw [he,he]; unfold z; omega

end FactorialGaps

theorem OMA.solution : type_of% @OMA.S_oeis_a136774.main := by
  simpa only [FactorialGaps.missing_eq, OMA.S_oeis_a136774.a] using FactorialGaps.asymp_missing
