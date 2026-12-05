import OMAStatements.S_oeis_a007917

/-!
# Oppermann's two prime intervals imply Shunia's previous-prime formula

The hypotheses below are the lower and upper intervals of Oppermann's conjecture.
In a prime gap that crosses a square, this square contributes at most one unit
after division by the exponential of the preceding prime. The nonsquare
terms satisfy a stronger totient deficit and are bounded by geometric sums.

The previous-prime lower bound and the geometric sum estimate follow
landvaluetaxfan's A007917 desk notes. The totient deficit argument uses the
estimates of @connoranderson in the published reduction oeis-a067126.R1.H2.R1.
The bounded implication applies to the finite Oppermann computation of
Jonathan Sorenson and Jonathan Webster, DOI 10.1007/s40993-024-00589-4.
-/

namespace OMA.R_oeis_a007917_R1

open Finset

/-- The lower interval in Oppermann's conjecture. -/
def H1 : Prop := ∀ m : ℕ, 2 ≤ m →
  ∃ r ∈ Ioo (m * (m - 1)) (m ^ 2), r.Prime

/-- The upper interval in Oppermann's conjecture. -/
def H2 : Prop := ∀ m : ℕ, 2 ≤ m →
  ∃ r ∈ Ioo (m ^ 2) (m * (m + 1)), r.Prime

open OMA.S_oeis_a007917

private lemma prev_mem {n : ℕ} (hn : 2 ≤ n) : (a n).Prime ∧ a n ≤ n :=
  Nat.sSup_mem (s := {r : ℕ | r.Prime ∧ r ≤ n}) ⟨2, Nat.prime_two, hn⟩
    ⟨n, fun _ h => h.2⟩

private lemma le_prev {r n : ℕ} (hr : r.Prime) (h : r ≤ n) : r ≤ a n :=
  le_csSup (show BddAbove {q : ℕ | q.Prime ∧ q ≤ n} from ⟨n, fun _ h => h.2⟩) ⟨hr, h⟩

private lemma decay (t : ℕ) : Real.exp (-(t : ℝ)) ≤ (3 / 8 : ℝ) ^ t := by
  have he : Real.exp (-1) ≤ 3 / 8 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [Real.exp_one_gt_d9]
  simpa only [← Real.exp_nat_mul, mul_neg, mul_one] using
    pow_le_pow_left₀ (Real.exp_pos (-1)).le he t

private lemma sum_geom (n : ℕ) :
    (∑ k ∈ range (n + 1), Real.exp (k : ℝ)) ≤ 2 * Real.exp (n : ℝ) := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ, Real.exp_add]
    linarith [mul_le_mul_of_nonneg_left he (Real.exp_pos (n : ℝ)).le]

/-- A linear upper bound on the totients compares the whole set with one geometric sum. -/
private lemma geometric (s : Finset ℕ) (p u t : ℕ)
    (h : ∀ k ∈ s, k ≤ u ∧ k.totient + 1 + u + t ≤ p + k) :
    ∑ k ∈ s, Real.exp ((k.totient : ℝ) + 1 - (p : ℝ)) ≤ 2 * (3 / 8 : ℝ) ^ t := by
  let c := Real.exp (-(t : ℝ) - (u : ℝ))
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have hsum : (∑ k ∈ s, Real.exp (k : ℝ)) ≤ 2 * Real.exp (u : ℝ) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (t := range (u + 1)) ?_ ?_) (sum_geom u)
    · exact fun k hk => mem_range.mpr (Nat.lt_succ_of_le (h k hk).1)
    · exact fun k _ _ => (Real.exp_pos _).le
  calc
    ∑ k ∈ s, Real.exp ((k.totient : ℝ) + 1 - (p : ℝ)) ≤ ∑ k ∈ s, c * Real.exp (k : ℝ) := by
      apply sum_le_sum
      intro k hk
      rw [show c = Real.exp (-(t : ℝ) - (u : ℝ)) from rfl, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh : (k.totient : ℝ) + 1 + u + t ≤ p + (k : ℝ) := by exact_mod_cast (h k hk).2
      linarith
    _ = c * ∑ k ∈ s, Real.exp (k : ℝ) := (mul_sum ..).symm
    _ ≤ c * (2 * Real.exp (u : ℝ)) := mul_le_mul_of_nonneg_left hsum hc
    _ = 2 * Real.exp (-(t : ℝ)) := by
      rw [mul_left_comm, show c = Real.exp (-(t : ℝ) - (u : ℝ)) from rfl, ← Real.exp_add]
      ring_nf
    _ ≤ _ := by linarith [decay t]

private lemma single_bound (s : Finset ℕ) (p j t : ℕ)
    (h : ∀ k ∈ s, k = j ∧ k.totient + 1 + t ≤ p) :
    ∑ k ∈ s, Real.exp ((k.totient : ℝ) + 1 - (p : ℝ)) ≤ (3 / 8 : ℝ) ^ t := by
  by_cases hj : j ∈ s
  · have eq : s = {j} := by
      ext k
      simp only [mem_singleton]
      exact ⟨fun hk => (h k hk).1, fun e => e ▸ hj⟩
    rw [eq, sum_singleton]
    apply le_trans _ (decay t)
    apply Real.exp_le_exp.mpr
    have hh : (j.totient : ℝ) + 1 + t ≤ p := by exact_mod_cast (h j hj).2
    linarith
  · have eq : s = ∅ := eq_empty_iff_forall_notMem.mpr fun k hk => hj ((h k hk).1 ▸ hk)
    rw [eq, sum_empty]
    positivity

private lemma split_bound (s : Finset ℕ) (p : ℕ) (P : ℕ → Prop) [DecidablePred P]
    {x y : ℝ} (h₁ : ∑ k ∈ s.filter P, Real.exp ((k.totient : ℝ) + 1 - (p : ℝ)) ≤ x)
    (h₂ : ∑ k ∈ s.filter (fun k => ¬ P k), Real.exp ((k.totient : ℝ) + 1 - (p : ℝ)) ≤ y) :
    ∑ k ∈ s, Real.exp ((k.totient : ℝ) + 1 - (p : ℝ)) ≤ x + y := by
  rw [← sum_filter_add_sum_filter_not s P (fun k : ℕ => Real.exp ((k.totient : ℝ) + 1 - (p : ℝ)))]
  exact add_le_add h₁ h₂

private lemma totient_mul_le (a m : ℕ) : (m * a).totient ≤ m * a.totient := by
  induction m using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul r m hr ih =>
    rw [mul_assoc, mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_left r ih)
    by_cases hd : r ∣ m * a
    · exact (Nat.totient_mul_of_prime_of_dvd hr hd).le
    · rw [Nat.totient_mul_of_prime_of_not_dvd hr hd]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

/-- Beyond 63 a composite which is not a square loses at least twice its
square root minus one under the totient. -/
private lemma deficit (k : ℕ) (large : 64 ≤ k) (composite : ¬ k.Prime)
    (nonsquare : ∀ j : ℕ, j ^ 2 ≠ k) : 4 * k ≤ (k - k.totient + 1)^2 := by
  induction k using Nat.recOnPrimeCoprime with
  | zero => omega
  | coprime a b ha hb hab _ _ =>
    have ha' := Nat.totient_lt a ha
    have hb' := Nat.totient_lt b hb
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    have prod := Nat.mul_le_mul (show u.succ.totient ≤ u by omega) (show v.succ.totient ≤ v by omega)
    have add : u.succ + v.succ ≤ u.succ * v.succ - (u.succ * v.succ).totient + 1 := by
      rw [Nat.totient_mul hab, show u.succ * v.succ = u*v+u+v+1 by simp only [Nat.succ_eq_add_one]; ring]
      omega
    simpa only [Nat.mul_assoc] using (four_mul_le_sq_add u.succ v.succ).trans (Nat.pow_le_pow_left add 2)
  | prime_pow r j hr =>
    rcases j with _ | j
    · norm_num at large
    rcases j with _ | j
    · exact (composite (by simpa using hr)).elim
    rcases j with _ | j
    · exact (nonsquare r rfl).elim
    let d := r ^ (j + 2)
    have hd : r ^ (j + 3) - (r ^ (j + 3)).totient = d := by
      rw [Nat.totient_prime_pow_succ hr (j+2), pow_succ r (j+2), Nat.mul_sub, Nat.mul_one]
      have pos := hr.pos
      have h := Nat.mul_le_mul_left d (show 1 ≤ r by omega)
      change d * r - (d * r - d) = d
      simp only [Nat.mul_one] at h
      omega
    change 4 * r ^ (j + 3) ≤ (r ^ (j + 3) - (r ^ (j + 3)).totient + 1)^2
    rw [hd]
    have h2 : r ^ 2 ≤ d := Nat.pow_le_pow_right hr.pos (by omega : 2 ≤ j + 2)
    have cube : (r ^ (j + 3)) ^ 2 ≤ d ^ 3 := by
      rw [pow_succ r (j+2)]
      change (d * r)^2 ≤ d^3
      nlinarith only [Nat.mul_le_mul_left (d^2) h2]
    by_contra! bad
    have ds : d^2 < 4 * r^(j+3) := by nlinarith only [bad, Nat.zero_le d]
    have h₁ := Nat.pow_le_pow_left cube 2
    have h₂ := Nat.pow_lt_pow_left ds (by decide : (3:ℕ) ≠ 0)
    have h₃ := Nat.mul_le_mul_right ((r^(j+3))^3) large
    change 64 * (r^(j+3))^3 ≤ r^(j+3) * (r^(j+3))^3 at h₃
    nlinarith only [h₁, h₂, h₃]

/-- The finite range preceding the first prime past the deficit cutoff. -/
private lemma small_sum {n : ℕ} (hn : 2 ≤ n) (small : n < 67) :
    ∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1 - (a n : ℝ)) ≤ 8 / 3 := by
  let P := Nat.findGreatest Nat.Prime
  have eq : a n = P n := le_antisymm
    (Nat.le_findGreatest (prev_mem hn).2 (prev_mem hn).1)
    (le_prev (Nat.findGreatest_spec hn Nat.prime_two) (Nat.findGreatest_le _))
  have certificate : ∀ i : Fin 67, 2 ≤ i.val →
      (∀ k ∈ Icc 2 i.val, k.totient + 1 ≤ Nat.findGreatest Nat.Prime i.val) ∧
      ∑ k ∈ Icc 2 i.val, (2/5 : ℚ)^(Nat.findGreatest Nat.Prime i.val - (k.totient+1)) ≤ 8/3 := by
    decide +kernel
  obtain ⟨he, hs⟩ := certificate ⟨n,small⟩ hn
  rw [eq]
  calc
    ∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1 - (P n : ℝ)) ≤ ∑ k ∈ Icc 2 n, (2/5 : ℝ)^(P n - (k.totient+1)) := by
      apply sum_le_sum
      intro k hk
      let t := P n - (k.totient+1)
      have h : (t : ℝ) = (P n : ℝ) - ((k.totient : ℝ) + 1) := by
        dsimp [t, P]
        rw [Nat.cast_sub (he k hk), Nat.cast_add, Nat.cast_one]
      rw [show (k.totient : ℝ) + 1 - (P n : ℝ) = -(t : ℝ) by linarith]
      exact (decay t).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) t)
    _ ≤ 8/3 := by
      have hh := (Rat.cast_le (K := ℝ)).mpr hs
      push_cast at hh
      exact hh

private lemma floor_of_bound {n : ℕ} (hn : 2 ≤ n)
    (bound : ∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1 - (a n : ℝ)) ≤ 8/3) :
    (a n : ℤ) = ⌊Real.log (∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1))⌋ := by
  obtain ⟨hp, hpn⟩ := prev_mem hn
  have hφ : ((a n).totient : ℝ) + 1 = (a n : ℝ) := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.pos, Nat.cast_one, sub_add_cancel]
  have low : Real.exp (a n : ℝ) ≤ ∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1) := by
    nth_rw 1 [← hφ]
    exact single_le_sum (f := fun k : ℕ => Real.exp ((k.totient : ℝ) + 1)) (fun k _ => (Real.exp_pos _).le) (mem_Icc.mpr ⟨hp.two_le, hpn⟩)
  have pos := lt_of_lt_of_le (Real.exp_pos _) low
  apply Eq.symm
  rw [Int.floor_eq_iff, Int.cast_natCast]
  refine ⟨(Real.le_log_iff_exp_le pos).mpr low, (Real.log_lt_iff_lt_exp pos).mpr ?_⟩
  have scaled : (∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1 - (a n : ℝ))) * Real.exp (a n : ℝ) =
      ∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro k _
    rw [← Real.exp_add, sub_add_cancel]
  rw [← scaled, Real.exp_add, mul_comm (Real.exp (a n : ℝ))]
  apply mul_lt_mul_of_pos_right _ (Real.exp_pos _)
  exact bound.trans_lt (by linarith [Real.exp_one_gt_d9])

private lemma prefix_bound (s : Finset ℕ) {p : ℕ} (hp : p.Prime) (large : 67 ≤ p)
    (hs : ∀ k ∈ s, 2 ≤ k ∧ k ≤ p) : ∑ k ∈ s, Real.exp ((k.totient : ℝ) + 1 - (p : ℝ)) ≤ 4/3 := by
  obtain ⟨b, hb⟩ := hp.odd_of_ne_two (by omega)
  have even_bound : (p-1).totient ≤ b := by
    rw [show p-1 = b*2 by omega]
    simpa only [Nat.totient_two, Nat.mul_one] using totient_mul_le 2 b
  calc
    ∑ k ∈ s, Real.exp ((k.totient : ℝ) + 1 - (p : ℝ)) ≤ (3/8 : ℝ)^0 + ((3/8)^4 + 2 * (3/8)^2) := by
      apply split_bound s p (· = p)
      · apply single_bound _ _ p 0
        intro k hk
        have ht := Nat.totient_lt p hp.one_lt
        obtain ⟨_, rfl⟩ := mem_filter.mp hk
        exact ⟨rfl, by omega⟩
      · apply split_bound _ p (· = p-1)
        · apply single_bound _ _ (p-1) 4
          intro k hk
          obtain ⟨_, rfl⟩ := mem_filter.mp hk
          exact ⟨rfl, by omega⟩
        · apply geometric _ _ (p-2) 2
          intro k hk
          simp only [mem_filter] at hk
          obtain ⟨hk2,hkp⟩ := hs k hk.1.1
          have ht := Nat.totient_lt k (by omega)
          exact ⟨by omega, by omega⟩
    _ ≤ 4/3 := by norm_num

private lemma between_squares {k m : ℕ} (lo : m^2 < k) (hi : k < (m+1)^2) :
    ∀ j : ℕ, j^2 ≠ k := by
  intro j e
  rcases le_or_gt j m with h | h
  · exact lo.not_ge (e ▸ Nat.pow_le_pow_left h 2)
  · have h' := Nat.pow_le_pow_left (show m+1 ≤ j by omega) 2
    omega

/-- The integral deficit throughout the open interval between successive squares. -/
private lemma interval_deficit {k m : ℕ} (large : 64 ≤ k) (comp : ¬ k.Prime)
    (lo : m^2 < k) (hi : k < (m+1)^2) : k.totient + 2*m ≤ k := by
  have hd := deficit k large comp (between_squares lo hi)
  have bound : 2*m ≤ k-k.totient := by
    by_contra! h
    have hh := Nat.pow_le_pow_left (show k-k.totient+1 ≤ 2*m by omega) 2
    nlinarith only [lo, hd, hh]
  have := Nat.totient_le k
  omega

/-- A prime gap which stays strictly between two successive squares. -/
private lemma tail_without_square (s : Finset ℕ) {p n m : ℕ}
    (large : 67 ≤ p) (lo : m^2 < p) (hi : n+2 ≤ (m+1)^2)
    (hs : ∀ k ∈ s, p < k ∧ k ≤ n ∧ ¬k.Prime) :
    ∑ k ∈ s, Real.exp ((k.totient : ℝ) + 1 - (p : ℝ)) ≤ 4/3 := by
  apply le_trans (geometric s p ((m+1)^2-2) 1 ?_) (by norm_num)
  intro k hk
  obtain ⟨left,right,comp⟩ := hs k hk
  have hd := interval_deficit (by omega : 64 ≤ k) comp (lo.trans left) (by omega)
  have eq : (m+1)^2 = m^2+2*m+1 := by ring
  exact ⟨by omega, by omega⟩

/-- A gap that can contain the square of m+1 has two nonsquare pieces and
a single possible square term. -/
private lemma tail_with_square (s : Finset ℕ) {p n m : ℕ}
    (large : 67 ≤ p) (hm : 8 ≤ m) (lo : m*(m+1) < p) (hi : n+2 ≤ (m+1)*(m+2))
    (hs : ∀ k ∈ s, p < k ∧ k ≤ n ∧ ¬k.Prime) :
    ∑ k ∈ s, Real.exp ((k.totient : ℝ) + 1 - (p : ℝ)) ≤ 4/3 := by
  have pronic : m*(m+1) = m^2+m := by ring
  have square : (m+1)^2 = m^2+2*m+1 := by ring
  have next : (m+1)*(m+2) = m^2+3*m+2 := by ring
  have next_square : (m+1+1)^2 = m^2+4*m+4 := by ring
  have square_bound : ((m+1)^2).totient ≤ m*(m+1) := by
    rw [pow_two, mul_comm m (m+1)]
    exact (totient_mul_le (m+1) (m+1)).trans
      (Nat.mul_le_mul_left _ (by have := Nat.totient_lt (m+1) (by omega); omega))
  calc
    ∑ k ∈ s, Real.exp ((k.totient : ℝ) + 1 - (p : ℝ)) ≤ (3/8 : ℝ)^0 + (2*(3/8)^4 + 2*(3/8)^2) := by
      apply split_bound s p (· = (m+1)^2)
      · apply single_bound _ _ ((m+1)^2) 0
        intro k hk
        obtain ⟨_, rfl⟩ := mem_filter.mp hk
        exact ⟨rfl, by omega⟩
      · apply split_bound _ p (· < (m+1)^2)
        · apply geometric _ _ ((m+1)^2-1) 4
          intro k hk
          simp only [mem_filter] at hk
          obtain ⟨left,right,comp⟩ := hs k hk.1.1
          have hd := interval_deficit (by omega : 64 ≤ k) comp (by omega : m^2 < k) hk.2
          exact ⟨by omega, by omega⟩
        · apply geometric _ _ ((m+1)*(m+2)-2) 2
          intro k hk
          simp only [mem_filter] at hk
          obtain ⟨left,right,comp⟩ := hs k hk.1.1
          have hd := interval_deficit (by omega : 64 ≤ k) comp (by omega : (m+1)^2 < k) (by omega)
          exact ⟨by omega, by omega⟩
    _ ≤ 4/3 := by norm_num

private lemma tail_bound (s : Finset ℕ) {n : ℕ} (hn : 67 ≤ n)
    (gap : let m := (a n).sqrt
      n+2 ≤ if a n < m*(m+1) then (m+1)^2 else (m+1)*(m+2)) (hs : ∀ k ∈ s, a n < k ∧ k ≤ n) :
    ∑ k ∈ s, Real.exp ((k.totient : ℝ) + 1 - (a n : ℝ)) ≤ 4/3 := by
  let p := a n
  let m := p.sqrt
  change n+2 ≤ (if p < m*(m+1) then (m+1)^2 else (m+1)*(m+2)) at gap
  have hp : p.Prime := (prev_mem (by omega : 2 ≤ n)).1
  have large : 67 ≤ p := le_prev (by decide : Nat.Prime 67) hn
  have hm : 8 ≤ m := Nat.le_sqrt'.mpr (by omega)
  have low_sq : m^2 < p := lt_of_le_of_ne (Nat.sqrt_le' p) (fun h =>
    Nat.Prime.not_prime_pow (by decide : 2 ≤ (2:ℕ)) (h ▸ hp))
  have members : ∀ k ∈ s, p < k ∧ k ≤ n ∧ ¬k.Prime := by
    intro k hk
    obtain ⟨hl,hr⟩ := hs k hk
    exact ⟨hl, hr, fun pr => hl.not_ge (le_prev pr hr)⟩
  rcases lt_trichotomy p (m*(m+1)) with h | h | h
  · rw [if_pos h] at gap
    exact tail_without_square s large low_sq gap members
  · exact (Nat.not_prime_mul (by omega : m ≠ 1) (by omega : m+1 ≠ 1) (h ▸ hp)).elim
  · rw [if_neg h.not_gt] at gap
    exact tail_with_square s large hm h gap members

/-- For p the preceding prime, compare n+2 with the far endpoint of the
half-interval following the one containing p. This integer test is sufficient
for the floor identity at n. -/
theorem floor_of_interval_endpoint {n : ℕ} (hn : 67 ≤ n)
    (gap : let m := (a n).sqrt
      n+2 ≤ if a n < m*(m+1) then (m+1)^2 else (m+1)*(m+2)) :
    (a n : ℤ) = ⌊Real.log (∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1))⌋ := by
  apply floor_of_bound (by omega)
  have large : 67 ≤ a n := le_prev (by decide : Nat.Prime 67) hn
  have hp := (prev_mem (by omega : 2 ≤ n)).1
  calc
    ∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1 - (a n : ℝ)) ≤ 4/3 + 4/3 := by
      apply split_bound _ _ (· ≤ a n)
      · apply prefix_bound _ hp large
        intro k hk
        obtain ⟨hr,hp⟩ := mem_filter.mp hk
        exact ⟨(mem_Icc.mp hr).1, hp⟩
      · apply tail_bound _ hn gap
        intro k hk
        obtain ⟨hr,hp⟩ := mem_filter.mp hk
        exact ⟨by omega, (mem_Icc.mp hr).2⟩
    _ = 8/3 := by norm_num

/-- Verifying both half-intervals between consecutive squares up to N²
establishes the previous-prime identity at every input through N². -/
theorem floor_of_verified_intervals {N n : ℕ} (hn : 2 ≤ n) (bound : n ≤ N^2)
    (intervals : ∀ j : ℕ, 2 ≤ j → j < N →
      (∃ r ∈ Ioo (j^2) (j*(j+1)), r.Prime) ∧
      (∃ r ∈ Ioo (j*(j+1)) ((j+1)^2), r.Prime)) :
    (a n : ℤ) = ⌊Real.log (∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1))⌋ := by
  by_cases small : n < 67
  · exact floor_of_bound hn (small_sum hn small)
  apply floor_of_interval_endpoint (by omega)
  let p := a n
  let m := p.sqrt
  change n+2 ≤ (if p < m*(m+1) then (m+1)^2 else (m+1)*(m+2))
  obtain ⟨hp,hpn⟩ := prev_mem hn
  change p.Prime at hp
  have large : 67 ≤ p := le_prev (by decide : Nat.Prime 67) (by omega)
  have hm : 8 ≤ m := Nat.le_sqrt'.mpr (by omega)
  have within : m < N := Nat.sqrt_lt'.mpr (lt_of_le_of_ne (hpn.trans bound)
    (fun h => Nat.Prime.not_prime_pow (by decide : 2 ≤ (2:ℕ)) (h ▸ hp)))
  have after : ∀ r : ℕ, r.Prime → p < r → n < r := by
    intro r pr h
    by_contra! hle
    exact h.not_ge (le_prev pr hle)
  by_cases h : p < m*(m+1)
  · rw [if_pos h]
    obtain ⟨r, hr, pr⟩ := (intervals m (by omega) within).2
    obtain ⟨rl,rh⟩ := mem_Ioo.mp hr
    have nr := after r pr (h.trans rl)
    omega
  · rw [if_neg h]
    by_cases edge : m+1 = N
    · rw [← edge] at bound
      nlinarith only [bound, hm]
    obtain ⟨r, hr, pr⟩ := (intervals (m+1) (by omega) (by omega)).1
    obtain ⟨rl,rh⟩ := mem_Ioo.mp hr
    have nr := after r pr ((Nat.lt_succ_sqrt' p).trans rl)
    change r < (m+1)*(m+2) at rh
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a007917.main := by
  intro lower upper n hn
  apply floor_of_verified_intervals (N := n) hn (by nlinarith)
  intro j hj _
  refine ⟨upper j hj, ?_⟩
  simpa only [Nat.add_sub_cancel, mul_comm (j+1) j] using lower (j+1) (by omega)

end OMA.R_oeis_a007917_R1
