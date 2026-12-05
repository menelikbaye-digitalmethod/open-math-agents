import OMAStatements.S_mse_158293

-- Credit: @perturbedmuffin
/-!
A block of length L is determined by the starting residue modulo 2^(L+1).
The finite pattern-count lemma records the Markov transition law over all
seeds. The transfer to the fixed seed uses a second-moment estimate and
the pair collision count of its visited residues, with no hypothesis of
independence at different times.
-/
namespace OMA.R_mse_158293_R1

open OMA.S_mse_158293 Filter Topology Finset
open scoped Classical

lemma shift_four (x t : ℕ) : f (x + 4 * t) = f x + 6 * t := by
  unfold f
  split_ifs <;> omega

lemma iterate_dyadic_shift (k x t : ℕ) :
    f^[k] (x + 2 ^ (k + 1) * t) = f^[k] x + 2 * 3 ^ k * t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [show 2 ^ (k + 1 + 1) * t = 2 ^ (k + 1) * (2 * t) by rw [pow_succ]; ring]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    rw [show 2 * 3 ^ k * (2 * t) = 4 * (3 ^ k * t) by ring, shift_four, pow_succ 3 k]
    ring

lemma parity_lift {i k : ℕ} (hi : i ≤ k) (x : ℕ) :
    f^[i] (x + 2 ^ (k + 1)) % 2 = f^[i] x % 2 := by
  have h := iterate_dyadic_shift i x (2 ^ (k - i))
  rw [← pow_add, show i + 1 + (k - i) = k + 1 by omega] at h
  rw [h, Nat.mul_assoc]
  omega

lemma parity_next (x : ℕ) : f x % 2 = if x % 4 = 1 then 0 else 1 := by
  unfold f
  split_ifs <;> omega

/-- A pattern through time k has the indicated number of lifts to one specified
next parity when one more bit of the starting residue is known. -/
lemma parity_cylinder_count (k : ℕ) (w : ℕ → ℕ) (b : ℕ) (hb : b < 2) :
    ((range (2 ^ (k + 2))).filter (fun x =>
      (∀ i ≤ k, f^[i] x % 2 = w i) ∧ f^[k + 1] x % 2 = b)).card =
      (if w k = 0 then (if b = 1 then 2 else 0) else 1) *
      ((range (2 ^ (k + 1))).filter (fun x => ∀ i ≤ k, f^[i] x % 2 = w i)).card := by
  let M := 2 ^ (k + 1)
  let matchesWord := fun x : ℕ => ∀ i ≤ k, f^[i] x % 2 = w i
  let extended := fun x : ℕ => matchesWord x ∧ f^[k + 1] x % 2 = b
  let mult := if w k = 0 then (if b = 1 then 2 else 0) else 1
  change ((range (2 ^ (k + 2))).filter extended).card = mult * ((range M).filter matchesWord).card
  have per (x : ℕ) : matchesWord (M + x) ↔ matchesWord x := by
    dsimp [matchesWord, M]
    rw [Nat.add_comm (2 ^ (k + 1)) x]
    exact forall_congr' (fun i => forall_congr' (fun hi => by rw [parity_lift hi]))
  have pair (x : ℕ) :
      (if extended x then 1 else 0) + (if extended (M + x) then 1 else 0) =
      mult * (if matchesWord x then 1 else 0) := by
    by_cases h : matchesWord x
    · have h' := (per x).mpr h
      have hlast := h k le_rfl
      have hshift : f^[k] (M + x) = f^[k] x + 2 * 3 ^ k := by
        simpa [M, Nat.add_comm] using iterate_dyadic_shift k x 1
      have hthree : 3 ^ k % 2 = 1 := by simp [Nat.pow_mod]
      simp only [extended, h, h', true_and, if_true, mul_one, mult,
        Function.iterate_succ_apply', hshift, parity_next]
      split_ifs <;> omega
    · have h' : ¬matchesWord (M + x) := fun hh => h ((per x).mp hh)
      simp [extended, h, h']
  have size : 2 ^ (k + 2) = M + M := by dsimp [M]; rw [pow_succ]; omega
  rw [size]
  calc
    _ = ∑ x ∈ range (M + M), if extended x then 1 else 0 :=
      (Finset.sum_boole (R := ℕ) extended (range (M + M))).symm
    _ = ∑ x ∈ range M, mult * (if matchesWord x then 1 else 0) := by
      rw [sum_range_add, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => pair x
    _ = _ := by
      rw [← mul_sum]
      exact congrArg (mult * ·) (Finset.sum_boole (R := ℕ) matchesWord (range M))


lemma next_odd_iff (m : ℕ) : Odd (f m) ↔ m % 4 ≠ 1 := by
  rw [Nat.odd_iff]
  unfold f
  split_ifs <;> omega

lemma prefix_increment (P : ℕ → Prop) [DecidablePred P] (K : ℕ) :
    ((Finset.range (K+1)).filter P).card =
    ((Finset.range K).filter P).card + (if P K then 1 else 0) := by
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : P K <;> simp [h]

lemma parity_discrepancy (K : ℕ) :
    3 * ((Finset.range K).filter (fun k => Odd (u k))).card +
      ((Finset.range K).filter (fun k => u k % 4 = 1)).card +
      2 * (if Odd (u K) then 1 else 0) =
    2 * K + ((Finset.range K).filter (fun k => u k % 4 = 3)).card := by
  induction K with
  | zero => decide
  | succ K ih =>
    rw [prefix_increment, prefix_increment, prefix_increment]
    have hstep : u (K+1) = f (u K) := Function.iterate_succ_apply' _ _ _
    have hnext : Odd (f (u K)) ↔ u K % 4 ≠ 1 := next_odd_iff _
    simp only [hstep] at *
    simp only [hnext]
    simp only [Nat.odd_iff] at ih ⊢
    split_ifs at * <;> omega

lemma odd_iterate_mul (s m : ℕ) (hd : 2^s ∣ m+1) :
    2^s * (f^[s] m+1) = 3^s * (m+1) := by
  induction s generalizing m with
  | zero => simp
  | succ s ih =>
    obtain ⟨t, ht⟩ := hd
    have ht' : m+1 = 2*(2^s*t) := by rw [ht, pow_succ']; ring
    have parity : m%2 = 1 := by omega
    have hsingle : 2*(f m+1) = 3*(m+1) := by unfold f; split_ifs <;> omega
    have htf : f m+1 = 2^s*(3*t) := by nlinarith [ht',hsingle]
    have h := ih (f m) ⟨3*t,htf⟩
    rw [Function.iterate_succ_apply, pow_succ', pow_succ']
    calc
      _ = 2 * (2^s * (f^[s] (f m)+1)) := by ring
      _ = 2 * (3^s * (f m+1)) := by rw [h]
      _ = 3^s * (2*(f m+1)) := by ring
      _ = _ := by rw [hsingle]; ring


lemma shifted_sum_bound (b : ℕ → ℝ) (hb0 : ∀ n, 0 ≤ b n) (hb1 : ∀ n, b n ≤ 1)
    (K i : ℕ) : |(∑ k ∈ range K, b k) - ∑ k ∈ range K, b (k + i)| ≤ i := by
  have split := (sum_range_add b K i).symm.trans
    ((congrArg (fun t => ∑ k ∈ range t, b k) (Nat.add_comm K i)).trans (sum_range_add b i K))
  have identity : (∑ k ∈ range K, b k) - ∑ k ∈ range K, b (k + i) =
      (∑ j ∈ range i, b j) - ∑ j ∈ range i, b (K + j) := by
    simp only [Nat.add_comm i] at split
    linarith
  have bounds (s : ℕ) : 0 ≤ ∑ j ∈ range i, b (s + j) ∧ (∑ j ∈ range i, b (s + j)) ≤ i := by
    constructor
    · exact sum_nonneg fun j _ => hb0 (s + j)
    · calc
        _ ≤ ∑ _j ∈ range i, (1 : ℝ) := sum_le_sum fun j _ => hb1 (s + j)
        _ = _ := by simp
  have hstart := bounds 0
  simp only [zero_add] at hstart
  have hend := bounds K
  rw [identity, abs_le]
  constructor <;> linarith

/-- The scalar Cesàro mean differs from its sliding-window average by at most `L/K`. -/
lemma window_average_bound (b : ℕ → ℝ) (hb0 : ∀ n, 0 ≤ b n) (hb1 : ∀ n, b n ≤ 1)
    {L : ℕ} (hL : 0 < L) (K : ℕ) :
    |(∑ k ∈ range K, b k) / K - (∑ k ∈ range K, ∑ i ∈ range L, b (k+i)) / (K*L)| ≤ L/K := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  have Lpos : (0 : ℝ) < L := by exact_mod_cast hL
  have Kpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hm : (0 : ℝ) < K * L := mul_pos Kpos Lpos
  have eqn : (∑ k ∈ range K, b k) / K - (∑ k ∈ range K, ∑ i ∈ range L, b (k+i)) / (K*L) =
      (∑ i ∈ range L, ((∑ k ∈ range K, b k) - ∑ k ∈ range K, b (k+i))) / (K*L) := by
    rw [sum_sub_distrib, sum_comm (s := range K) (t := range L)]
    simp only [sum_const, card_range, nsmul_eq_mul]
    field_simp
  rw [eqn, abs_div, abs_of_pos hm, div_le_iff₀ hm]
  have h : |∑ i ∈ range L, ((∑ k ∈ range K, b k) - ∑ k ∈ range K, b (k+i))| ≤ (L:ℝ)*L := by
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _i ∈ range L, (L : ℝ) := by
        apply sum_le_sum
        intro i hi
        exact (shifted_sum_bound b hb0 hb1 K i).trans (by exact_mod_cast (mem_range.mp hi).le)
      _ = _ := by simp
  calc
    _ ≤ (L : ℝ) * L := h
    _ = (L : ℝ) / K * (K * L) := by field_simp

/-- Averaging all fixed-length windows preserves any limiting Cesàro mean. -/
lemma window_average (b : ℕ → ℝ) (hb0 : ∀ n, 0 ≤ b n) (hb1 : ∀ n, b n ≤ 1)
    {L : ℕ} (hL : 0 < L) :
    Tendsto (fun K : ℕ => (∑ k ∈ range K, b k) / K -
      (∑ k ∈ range K, ∑ i ∈ range L, b (k+i)) / (K*L)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero (fun _ => abs_nonneg _) (window_average_bound b hb0 hb1 hL)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)


lemma bin_cauchy {ι : Type*} (s : Finset ι) (h g : ι → ℝ) {Q K L A B : ℝ}
    (hQ : 0 < Q) (hK : 0 < K) (hL : 0 < L)
    (hh : (∑ i ∈ s, h i^2)*Q ≤ B*K^2)
    (hg : (∑ i ∈ s, g i^2) ≤ A*Q*L) :
    |(∑ i ∈ s, h i*g i)/(K*L)| ≤ Real.sqrt (A*B/L) := by
  have hH : (∑ i ∈ s, h i^2) ≤ B*K^2/Q := (le_div_iff₀ hQ).mpr hh
  have hHpos : 0 ≤ ∑ i ∈ s, h i^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hGpos : 0 ≤ ∑ i ∈ s, g i^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hCS := (Finset.sum_mul_sq_le_sq_mul_sq s h g).trans <|
    mul_le_mul hH hg hGpos (hHpos.trans hH)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, div_pow, div_le_iff₀ (by positivity)]
  apply hCS.trans_eq
  field_simp

lemma bin_cauchy_linear {ι : Type*} (s : Finset ι) (h g : ι → ℝ) {Q K L A β : ℝ}
    (hQ : 0 < Q) (hK : 0 < K) (hL : 0 < L)
    (hh : (∑ i ∈ s, h i^2)*Q ≤ β*L*K^2)
    (hg : (∑ i ∈ s, g i^2) ≤ A*Q*L) :
    |(∑ i ∈ s, h i*g i)/(K*L)| ≤ Real.sqrt (A*β) := by
  have hc := bin_cauchy s h g hQ hK hL hh hg
  rwa [show A*(β*L)/L = A*β by field_simp] at hc


lemma bin_window_sum (K L : ℕ) :
    let Q := 2 ^ (L + 1)
    let b (k : ℕ) := if Odd (u k) then (1 : ℝ) else 0
    let g (r : ℕ) := ∑ i ∈ range L, ((if Odd (f^[i] r) then (1 : ℝ) else 0) - 2/3)
    let h (r : ℕ) := (((range K).filter (fun k => u k % Q = r)).card : ℝ)
    (∑ r ∈ range Q, h r * g r) = (∑ k ∈ range K, ∑ i ∈ range L, b (k+i)) - K * L * (2/3) := by
  dsimp only
  let Q : ℕ := 2 ^ (L + 1)
  let b (k : ℕ) := if Odd (u k) then (1 : ℝ) else 0
  let g (r : ℕ) := ∑ i ∈ range L, ((if Odd (f^[i] r) then (1 : ℝ) else 0) - 2/3)
  let h (r : ℕ) := (((range K).filter (fun k => u k % Q = r)).card : ℝ)
  change (∑ r ∈ range Q, h r * g r) = (∑ k ∈ range K, ∑ i ∈ range L, b (k+i)) - _
  have parity (m i : ℕ) (hi : i ≤ L) : Odd (f^[i] (m % Q)) ↔ Odd (f^[i] m) := by
    let t := 2 ^ (L - i) * (m / Q)
    have decomp : m % Q + 2^(i+1)*t = m := by
      dsimp [t]
      rw [← Nat.mul_assoc, ← pow_add, show i + 1 + (L-i) = L+1 by omega]
      exact Nat.mod_add_div m Q
    have step := iterate_dyadic_shift i (m % Q) t
    rw [decomp, Nat.mul_assoc] at step
    rw [Nat.odd_iff, Nat.odd_iff, step]
    omega
  have eval (k : ℕ) : g (u k % Q) = ∑ i ∈ range L, (b (k+i) - 2/3) := by
    apply sum_congr rfl
    intro i hi
    have horbit : u (k+i) = f^[i] (u k) := by
      rw [u, Nat.add_comm k i, Function.iterate_add_apply]
      rfl
    simp only [b, horbit, parity _ _ (mem_range.mp hi).le]
  have maps (k : ℕ) (_ : k ∈ range K) : u k % Q ∈ range Q :=
    mem_range.mpr (Nat.mod_lt _ (by dsimp [Q]; positivity))
  calc
    _ = ∑ k ∈ range K, g (u k % Q) := by
      simpa only [h, sum_const, nsmul_eq_mul] using sum_fiberwise_of_maps_to' maps g
    _ = ∑ k ∈ range K, ∑ i ∈ range L, (b (k+i) - 2/3) := sum_congr rfl fun k _ => eval k
    _ = _ := by simp [sum_sub_distrib, mul_assoc]


/-- Uniform dyadic seeds have only linear second moment for the length-L
centered parity count. -/
def H1 : Prop := ∀ L : ℕ, 0 < L →
  let Q := 2^(L+1)
  let g := fun r : ℕ => ∑ i ∈ range L,
    ((if Odd (f^[i] r) then (1:ℝ) else 0) - 2/3)
  (∑ r ∈ range Q, (g r)^2) ≤ 2*(Q:ℝ)*L

/-- At every precision the pair count is measured along the single orbit.
Its normalized energy is allowed any growth sublinear in the number of bits. -/
def H2 : Prop := ∀ η : ℝ, 0 < η → ∀ᶠ L : ℕ in atTop, ∀ᶠ K : ℕ in atTop,
  let Q := 2^(L+1)
  let h := fun r : ℕ => (((range K).filter fun k => u k % Q = r).card : ℝ)
  (∑ r ∈ range Q, (h r)^2)*(Q:ℝ) ≤ η*L*(K:ℝ)^2

theorem main : H1 → H2 → type_of% @OMA.S_mse_158293.main := by
  intro variance collisions
  let b := fun k : ℕ => if Odd (u k) then (1:ℝ) else 0
  have hb0 (k : ℕ) : 0 ≤ b k := by dsimp [b]; split <;> norm_num
  have hb1 (k : ℕ) : b k ≤ 1 := by dsimp [b]; split <;> norm_num
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε^2/32
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨L,hL,hcoll⟩ := ((eventually_gt_atTop (0:ℕ)).and (collisions η hη)).exists
  let Q : ℕ := 2^(L+1)
  let g := fun r : ℕ => ∑ i ∈ range L,
    ((if Odd (f^[i] r) then (1:ℝ) else 0) - 2/3)
  have hQ : (0:ℝ) < Q := by dsimp [Q]; positivity
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have smallroot : Real.sqrt (2*η) < ε/2 := by
    apply (Real.sqrt_lt' (by positivity : 0 < ε/2)).mpr
    dsimp [η]
    nlinarith [sq_pos_of_pos hε]
  have hw := (Metric.tendsto_nhds.mp (window_average b hb0 hb1 hL)) (ε/2) (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℕ),hcoll,hw] with K hK hE hwindow
  let h := fun r : ℕ => (((range K).filter fun k => u k % Q = r).card : ℝ)
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hz := bin_cauchy_linear (range Q) h g hQ hK' hL' hE (variance L hL)
  have bins : (∑ r ∈ range Q, h r * g r) =
      (∑ k ∈ range K, ∑ i ∈ range L, b (k+i)) - (K:ℝ)*L*(2/3) := by
    exact bin_window_sum K L
  rw [bins] at hz
  have whiten (x : ℝ) : (x - (K:ℝ)*L*(2/3))/((K:ℝ)*L) = x/((K:ℝ)*L) - 2/3 := by
    field_simp
  rw [whiten] at hz
  simp only [Real.dist_eq, sub_zero] at hwindow ⊢
  have finish := (abs_sub_le ((∑ k ∈ range K, b k)/(K:ℝ))
    ((∑ k ∈ range K, ∑ i ∈ range L, b (k+i))/((K:ℝ)*L)) (2/3)).trans_lt
      (add_lt_add hwindow (hz.trans_lt smallroot))
  simpa [b] using (show |(∑ k ∈ range K, b k)/(K:ℝ)-2/3| < ε by linarith)

end OMA.R_mse_158293_R1
