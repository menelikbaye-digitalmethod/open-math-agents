import OMAStatements.S_oeis_a278743

namespace OMA.S_oeis_a278743

/- The carry split, single-step equivariance, and its iteration adapt
xor2k's proof of the bounded A280052 theorem, PR 85910. -/

noncomputable def advance (B : ℕ) (v : ℕ × ℕ) : ℕ × ℕ :=
  let x := sInf {x : ℕ | v.1 < x ∧ NoCarry B v.2 x}
  (x, v.2 + x)

private theorem carry_split {n s x : ℕ} (hn : 2 ≤ n) :
    NoCarry n s x ↔ s % n + x % n < n ∧ NoCarry n (s / n) (x / n) := by
  simp only [NoCarry, Nat.getD_digits _ _ hn]
  constructor
  · intro h
    refine ⟨by simpa using h 0, fun i => ?_⟩
    simpa [Nat.div_div_eq_div_mul, pow_succ'] using h (i + 1)
  · rintro ⟨h, ht⟩ (_ | i)
    · simpa using h
    · simpa [Nat.div_div_eq_div_mul, pow_succ'] using ht i

private theorem mul_digits {n a d : ℕ} (hn : 2 ≤ n) (hd : d < n) :
    (n * a + d) / n = a ∧ (n * a + d) % n = d := by
  rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hd, Nat.mod_eq_of_lt hd,
    Nat.add_zero]
  exact ⟨rfl, rfl⟩

private theorem advance_eq {n a s x : ℕ} (hx : a < x ∧ NoCarry n s x)
    (hm : ∀ y, a < y → NoCarry n s y → x ≤ y) :
    advance n (a, s) = (x, s + x) := by
  let A := {y : ℕ | a < y ∧ NoCarry n s y}
  have hx' : x ∈ A := hx
  have h := Nat.sInf_mem (Set.nonempty_of_mem hx')
  have he : sInf A = x := le_antisymm (Nat.sInf_le hx') (hm _ h.1 h.2)
  change (sInf A, s + sInf A) = _
  rw [he]

private theorem fits_power {B : ℕ} (hb : 2 ≤ B) (r s : ℕ) (hs : s < B ^ r) : NoCarry B s (B^r) := by
  induction r generalizing s with
  | zero =>
    have he : s = 0 := by simpa using hs
    subst s
    intro i
    simp only [Nat.getD_digits _ _ hb, Nat.zero_div, Nat.zero_mod, Nat.zero_add]
    exact Nat.mod_lt _ (by omega)
  | succ r ih =>
    rw [carry_split hb, pow_succ, Nat.mul_mod_left, Nat.mul_div_left _ (by omega : 0 < B), Nat.add_zero]
    exact ⟨Nat.mod_lt _ (by omega), ih _ ((Nat.div_lt_iff_lt_mul (by omega : 0 < B)).mpr (by simpa [pow_succ] using hs))⟩

private theorem next_exists {B : ℕ} (hb : 2 ≤ B) (a s : ℕ) :
    ∃ x, a < x ∧ NoCarry B s x ∧ ∀ y, a < y → NoCarry B s y → x ≤ y := by
  let r := a+s+1
  have hg : r < B^r := (Nat.lt_two_pow_self (n := r)).trans_le (Nat.pow_le_pow_left hb r)
  have hbnd : a < B^r ∧ s<B^r := by dsimp [r] at *; omega
  let S := {x : ℕ | a<x ∧ NoCarry B s x}
  have h0 : S.Nonempty := ⟨B^r, hbnd.1, fits_power hb r s hbnd.2⟩
  have hm := Nat.sInf_mem h0
  exact ⟨sInf S, hm.1, hm.2, fun y hy hcarry => Nat.sInf_le (show y ∈ S from ⟨hy,hcarry⟩)⟩

/-- Append zero digits to the term and saturated digits to the cumulative sum. -/
def scale (d : ℕ) (v : ℕ × ℕ) : ℕ × ℕ :=
  (d * v.1, d * v.2 + (d - 1))

private theorem scale_mul (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (v : ℕ × ℕ) :
    scale a (scale b v) = scale (a * b) v := by
  obtain ⟨x, s⟩ := v
  have he : a * (b - 1) + (a - 1) = a * b - 1 := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have := Nat.le_mul_of_pos_right a hb
    omega
  simp [scale, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc, he]

private theorem advance_scale_base {n : ℕ} (hn : 2 ≤ n) (v : ℕ × ℕ) :
    advance n (scale n v) = scale n (advance n v) := by
  obtain ⟨a, s⟩ := v
  obtain ⟨x, ha, hs, hm⟩ := next_exists hn a s
  have he := advance_eq ⟨ha, hs⟩ hm
  rw [he]
  have hd := mul_digits (a := s) hn (show n - 1 < n by omega)
  have hnp : 0 < n := by omega
  have hc (y : ℕ) : NoCarry n (n * s + (n - 1)) y ↔
      y % n = 0 ∧ NoCarry n s (y / n) := by
    rw [carry_split hn, hd.1, hd.2]
    have : (n - 1 + y % n < n) ↔ y % n = 0 := by omega
    rw [this]
  change advance n (n * a, n * s + (n - 1)) =
    (n * x, n * (s + x) + (n - 1))
  rw [Nat.mul_add, Nat.add_right_comm (n * s)]
  apply advance_eq
  · refine ⟨Nat.mul_lt_mul_of_pos_left ha hnp, (hc _).mpr ?_⟩
    simpa [Nat.mul_div_cancel_left _ hnp] using hs
  · intro y hy hyc
    obtain ⟨hy₀, hyc⟩ := (hc y).mp hyc
    have hy' : y = n * (y / n) := by have := Nat.mod_add_div y n; omega
    have hq : a < y / n := by
      rw [hy'] at hy
      exact Nat.lt_of_mul_lt_mul_left hy
    rw [hy']
    exact Nat.mul_le_mul_left _ (hm _ hq hyc)

private theorem advance_scale {n : ℕ} (hn : 2 ≤ n) (b : ℕ) (v : ℕ × ℕ) :
    advance n (scale (n ^ b) v) = scale (n ^ b) (advance n v) := by
  induction b with
  | zero => simp [scale]
  | succ b ih =>
    rw [pow_succ', ← scale_mul _ _ (by omega) (pow_pos (by omega : 0 < n) _),
      advance_scale_base hn, ih, scale_mul _ _ (by omega) (pow_pos (by omega : 0 < n) _)]

private theorem st_succ (n k : ℕ) : state n (k + 1) = advance n (state n k) := by
  rw [state]
  cases state n k
  rfl

private theorem st_shift {n : ℕ} (hn : 2 ≤ n) {K P b : ℕ}
    (h : state n (K + P) = scale (n ^ b) (state n K)) (t : ℕ) :
    state n (K + t + P) = scale (n ^ b) (state n (K + t)) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    rw [show K + (t + 1) + P = (K + t + P) + 1 by omega,
      show K + (t + 1) = (K + t) + 1 by omega, st_succ, st_succ,
      ih, advance_scale hn]

theorem order_of_bounded_rank_states {B D : ℕ} (hb : 2 ≤ B) (k : ℕ → ℕ)
    (hk : StrictMono k) (cap : ℕ → Fin (B^D))
    (states : ∀ r, state B (k r) = scale (B^r) (B^D, B^D + (cap r : ℕ))) :
    IsScalingOrder B (order B) := by
  obtain ⟨r,s,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite cap
  wlog hrs : r < s generalizing r s
  · exact this s r hne.symm he.symm (by omega)
  have hbr : 0 < B := by omega
  have hs : state B (k s) = scale (B^(s-r)) (state B (k r)) := by
    rw [states s, states r, he, scale_mul _ _ (pow_pos hbr _) (pow_pos hbr _), ← pow_add,
      Nat.sub_add_cancel hrs.le]
  have hks := hk hrs
  let L := k s - k r
  have hkl : k r + L = k s := by dsimp [L]; omega
  apply Nat.sInf_mem (s := {L | IsScalingOrder B L})
  refine ⟨L, show 0 < L by dsimp [L]; omega, k r, s-r, by omega, ?_⟩
  intro j hj
  have eig := st_shift hb (K := k r) (P := L) (b := s-r) (hkl ▸ hs) (j-k r)
  rw [show k r + (j-k r) = j by omega] at eig
  exact (congrArg Prod.fst eig).trans (Nat.mul_comm _ _)


theorem saturated_tail_divides {B : ℕ} (hb : 2 ≤ B) (r s : ℕ)
    (sat : ∀ i < r, s / B^i % B = B-1) : B^r ∣ s+1 := by
  induction r generalizing s with
  | zero => simp
  | succ r ih =>
    have hz : s%B = B-1 := by simpa using sat 0 (by omega)
    have hq : B^r ∣ s/B+1 := by
      apply ih
      intro i hi
      simpa [Nat.div_div_eq_div_mul, pow_succ'] using sat (i+1) (by omega)
    have e : s+1 = B * (s/B+1) := by
      rw [Nat.mul_add, Nat.mul_one]
      have hh := Nat.mod_add_div s B
      omega
    rw [pow_succ', e]
    exact Nat.mul_dvd_mul_left B hq

/-- The index k(r) is the first term of rank r+D; old(r) is the cumulative
sum immediately before that term. -/
theorem order_of_saturated_starts {B D : ℕ} (hb : 2 ≤ B) (k old : ℕ → ℕ)
    (hk : StrictMono k)
    (term : ∀ r, (state B (k r)).1 = B^(r+D))
    (total : ∀ r, (state B (k r)).2 = old r + B^(r+D))
    (small : ∀ r, old r < B^(r+D))
    (sat : ∀ r i, i < r → old r / B^i % B = B-1) :
    IsScalingOrder B (order B) := by
  have bpos : 0 < B := by omega
  let q (r : ℕ) := (old r+1)/B^r
  have he (r : ℕ) : B^r * q r = old r+1 := Nat.mul_div_cancel' (saturated_tail_divides hb r _ (sat r))
  have hqp (r : ℕ) : 0 < q r := by
    have h := he r
    by_contra! hz
    rw [show q r = 0 by omega, Nat.mul_zero] at h
    omega
  have hqd (r : ℕ) : q r ≤ B^D := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos bpos r)
    rw [he, ← pow_add]
    exact small r
  let cap (r : ℕ) : Fin (B^D) := ⟨q r-1, by have := hqp r; have := hqd r; omega⟩
  apply order_of_bounded_rank_states hb k hk cap
  intro r
  apply Prod.ext
  · simpa [scale, pow_add] using term r
  · change (state B (k r)).2 = B^r * (B^D + (q r - 1)) + (B^r - 1)
    rw [total, pow_add, Nat.mul_add]
    have hd : 0 < B^r := pow_pos bpos r
    have he' : B^r * (q r - 1) + B^r = old r+1 := by
      rw [← Nat.mul_succ, show (q r-1).succ = q r by have := hqp r; omega, he]
    omega


end OMA.S_oeis_a278743


namespace OMA.S_oeis_a278743

theorem digit_succ_div {B : ℕ} (hb : 2 ≤ B) (a i : ℕ) :
    (Nat.digits B a).getD (i+1) 0 = (Nat.digits B (a/B)).getD i 0 := by
  simp only [Nat.getD_digits _ _ hb, Nat.div_div_eq_div_mul, pow_succ']

theorem noCarry_tail {B s x : ℕ} (hb : 2 ≤ B) (h : NoCarry B s x) :
    NoCarry B (s/B) (x/B) := by
  intro i
  simpa only [← digit_succ_div hb] using h (i+1)

theorem add_div_of_noCarry {B s x : ℕ} (hb : 2 ≤ B) (h : NoCarry B s x) :
    (s+x)/B = s/B + x/B := by
  have hc : s%B+x%B < B := by simpa only [Nat.getD_digits _ _ hb, pow_zero, Nat.div_one] using h 0
  have he : s+x = B*(s/B+x/B)+(s%B+x%B) := by
    rw [Nat.mul_add]
    have e1 := Nat.mod_add_div s B
    have e2 := Nat.mod_add_div x B
    omega
  rw [he, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, Nat.add_zero]

theorem digit_add_of_noCarry {B s x : ℕ} (hb : 2 ≤ B) (h : NoCarry B s x) (i : ℕ) :
    (Nat.digits B (s+x)).getD i 0 = (Nat.digits B s).getD i 0 + (Nat.digits B x).getD i 0 := by
  induction i generalizing s x with
  | zero =>
    have hc : s%B+x%B < B := by simpa only [Nat.getD_digits _ _ hb, pow_zero, Nat.div_one] using h 0
    simpa only [Nat.getD_digits _ _ hb, pow_zero, Nat.div_one] using Nat.add_mod_of_add_mod_lt hc
  | succ i ih =>
    rw [digit_succ_div hb, digit_succ_div hb s, digit_succ_div hb x, add_div_of_noCarry hb h]
    exact ih (noCarry_tail hb h)

theorem add_lt_pow_of_noCarry {B s x r : ℕ} (hb : 2 ≤ B) (h : NoCarry B s x)
    (hs : s < B^r) (hx : x < B^r) : s+x < B^r := by
  induction r generalizing s x with
  | zero => simp only [pow_zero] at hs hx ⊢; omega
  | succ r ih =>
    rw [pow_succ] at hs hx ⊢
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < B)).mp
    rw [add_div_of_noCarry hb h]
    exact ih (noCarry_tail hb h) ((Nat.div_lt_iff_lt_mul (by omega)).mpr hs)
      ((Nat.div_lt_iff_lt_mul (by omega)).mpr hx)

theorem digit_base_pow {B : ℕ} (hb : 2 ≤ B) (r i : ℕ) :
    (Nat.digits B (B^r)).getD i 0 = if i=r then 1 else 0 := by
  induction r generalizing i with
  | zero =>
    cases i with
    | zero => rw [Nat.getD_digits _ _ hb]; simp [Nat.mod_eq_of_lt (by omega : 1 < B)]
    | succ i =>
      rw [digit_succ_div hb]
      simp [Nat.div_eq_of_lt (by omega : 1 < B)]
  | succ r ih =>
    cases i with
    | zero => rw [Nat.getD_digits _ _ hb]; simp [pow_succ]
    | succ i =>
      rw [digit_succ_div hb, pow_succ, Nat.mul_div_cancel _ (by omega : 0 < B)]
      simpa using ih i

theorem digit_zero_of_lt_pow {B x : ℕ} (hb : 2 ≤ B) (p : ℕ) (h : x < B^p) :
    (Nat.digits B x).getD p 0 = 0 := by
  rw [Nat.getD_digits _ _ hb, Nat.div_eq_of_lt h, Nat.zero_mod]

theorem noCarry_pow_of_lt {B s r : ℕ} (hb : 2 ≤ B) (hs : s < B^r) :
    NoCarry B s (B^r) := by
  intro i
  rw [digit_base_pow hb]
  by_cases he : i=r
  · subst i
    rw [Nat.getD_digits _ _ hb]; simpa [Nat.div_eq_of_lt hs] using (by omega : 1 < B)
  · rw [Nat.getD_digits _ _ hb]; simpa [he] using Nat.mod_lt (s/B^i) (by omega : 0 < B)


theorem pow_dvd_of_digits_zero {B x p : ℕ} (hb : 2 ≤ B)
    (h : ∀ i < p, (Nat.digits B x).getD i 0 = 0) : B^p ∣ x := by
  induction p generalizing x with
  | zero => simp
  | succ p ih =>
    have hz : x%B=0 := by simpa only [Nat.getD_digits _ _ hb, pow_zero, Nat.div_one] using h 0 (by omega)
    obtain ⟨z,hz'⟩ := ih (x:=x/B) (by
      intro i hi
      rw [← digit_succ_div hb]
      exact h (i+1) (by omega))
    refine ⟨z, ?_⟩
    rw [pow_succ', Nat.mul_assoc, ← hz']
    simpa [hz] using (Nat.mod_add_div x B).symm







end OMA.S_oeis_a278743


namespace CarryFreeBlocks
open OMA.S_oeis_a278743

noncomputable def total (B k : ℕ) := (state B k).2

theorem total_succ (B k : ℕ) : total B (k+1) = total B k + c B (k+1) := rfl

theorem greedy (B : ℕ) (hb : 2 ≤ B) (fresh : ∀ s r, s < B^r → NoCarry B s (B^r)) (k : ℕ) :
    c B k < c B (k+1) ∧ NoCarry B (total B k) (c B (k+1)) ∧
    ∀ y, c B k < y → NoCarry B (total B k) y → c B (k+1) ≤ y := by
  let t := max (total B k) (c B k)
  have p : t < B^t := (show t < 2^t from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hb t)
  have ps : total B k < B^t := (le_max_left _ _).trans_lt p
  have pc : c B k < B^t := (le_max_right _ _).trans_lt p
  let A := {x | c B k < x ∧ NoCarry B (total B k) x}
  have ne : A.Nonempty := ⟨B^t, pc, fresh _ _ ps⟩
  have h : sInf A ∈ A := Nat.sInf_mem ne
  exact ⟨h.1, h.2, fun y hy hc => Nat.sInf_le (show y ∈ A from ⟨hy, hc⟩)⟩

theorem term_mono (B : ℕ) (hb : 2 ≤ B) (fresh : ∀ s r, s < B^r → NoCarry B s (B^r)) :
    StrictMono (c B) := strictMono_nat_of_lt_succ fun k => (greedy B hb fresh k).1

theorem total_below (B : ℕ) (hb : 2 ≤ B) (fresh : ∀ s r, s < B^r → NoCarry B s (B^r))
    (addBelow : ∀ s x r, NoCarry B s x → s < B^r → x < B^r → s+x < B^r)
    (k r : ℕ) (hk : c B k < B^r) : total B k < B^r := by
  induction k with
  | zero => change 0 < B^r; positivity
  | succ k ih =>
    obtain ⟨hlt, nc, _⟩ := greedy B hb fresh k
    rw [total_succ]
    exact addBelow _ _ _ nc (ih (hlt.trans hk)) hk

/-- The index of the first term in the block of rank r. -/
noncomputable def start (B r : ℕ) := sInf {k : ℕ | B^r ≤ c B k}

theorem start_power (B : ℕ) (hb : 2 ≤ B) (fresh : ∀ s r, s < B^r → NoCarry B s (B^r))
    (addBelow : ∀ s x r, NoCarry B s x → s < B^r → x < B^r → s+x < B^r) (r : ℕ) :
    c B (start B r) = B^r := by
  have mono := term_mono B hb fresh
  have ex : ({k : ℕ | B^r ≤ c B k} : Set ℕ).Nonempty := ⟨B^r, mono.id_le _⟩
  have ineq : B^r ≤ c B (start B r) := Nat.sInf_mem ex
  obtain ⟨k, hk⟩ : ∃ k, start B r = k+1 := by
    apply Nat.exists_eq_succ_of_ne_zero
    intro h
    rw [h] at ineq
    change B^r ≤ 0 at ineq
    have hpos : 0 < B^r := by positivity
    omega
  have before : c B k < B^r := by
    by_contra! h
    have t : start B r ≤ k := Nat.sInf_le (show k ∈ {k : ℕ | B^r ≤ c B k} from h)
    omega
  have sumSmall := total_below B hb fresh addBelow k r before
  have small := (greedy B hb fresh k).2.2 _ before (fresh _ _ sumSmall)
  rw [hk] at ineq ⊢
  exact le_antisymm small ineq

theorem monotone_start (B : ℕ) (hb : 2 ≤ B) (fresh : ∀ s r, s < B^r → NoCarry B s (B^r))
    (addBelow : ∀ s x r, NoCarry B s x → s < B^r → x < B^r → s+x < B^r) :
    StrictMono (start B) := by
  intro r s hrs
  apply (term_mono B hb fresh).lt_iff_lt.mp
  rw [start_power B hb fresh addBelow, start_power B hb fresh addBelow]
  exact Nat.pow_lt_pow_right (by omega) hrs

end CarryFreeBlocks

namespace CarryFreeBlocks
open OMA.S_oeis_a278743

def digit (B x i : ℕ) := (Nat.digits B x).getD i 0

/-- Sum immediately before the initial power of a block. -/
noncomputable def pre (B r : ℕ) := total B (start B r - 1)

/-- Residual digit capacity at the start of a block. -/
noncomputable def res (B r i : ℕ) := B-1 - digit B (pre B r) i

section
variable {B : ℕ} (hb : 2 ≤ B) (fresh : ∀ s r, s < B^r → NoCarry B s (B^r))
  (addBelow : ∀ s x r, NoCarry B s x → s < B^r → x < B^r → s+x < B^r)

include hb fresh addBelow in
theorem start_pos (r : ℕ) : 0 < start B r := by
  have hs := start_power B hb fresh addBelow r
  by_contra! h
  have hz : start B r = 0 := by omega
  rw [hz] at hs
  change 0 = B^r at hs
  have : 0 < B^r := by positivity
  omega

include hb fresh addBelow in
theorem before_start (r : ℕ) : pre B r < B^r := by
  have h := start_pos hb fresh addBelow r
  apply total_below B hb fresh addBelow
  rw [← start_power B hb fresh addBelow r]
  exact term_mono B hb fresh (by omega)

include hb fresh addBelow in
theorem total_start (r : ℕ) : total B (start B r) = pre B r + B^r := by
  have h := start_pos hb fresh addBelow r
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : start B r ≠ 0)
  rw [← start_power B hb fresh addBelow r, hk, total_succ]
  simp [pre, hk]

include hb fresh in
theorem digits_monotone (addDigit : ∀ s x i, NoCarry B s x → digit B (s+x) i = digit B s i + digit B x i)
    (i : ℕ) : Monotone (fun k => digit B (total B k) i) := by
  apply monotone_nat_of_le_succ
  intro k
  change digit B (total B k) i ≤ digit B (total B (k+1)) i
  rw [total_succ, addDigit _ _ _ (greedy B hb fresh k).2.1]
  omega

include hb fresh addBelow in
theorem residual_monotone (addDigit : ∀ s x i, NoCarry B s x → digit B (s+x) i = digit B s i + digit B x i)
    (r i : ℕ) : res B (r+1) i ≤ res B r i := by
  have h := monotone_start B hb fresh addBelow (show r < r+1 by omega)
  have h' := digits_monotone hb fresh addDigit i (show start B r - 1 ≤ start B (r+1) - 1 by omega)
  change digit B (total B (start B r-1)) i ≤ digit B (total B (start B (r+1)-1)) i at h'
  unfold res pre
  omega

end
end CarryFreeBlocks

namespace CarryFreeBlocks
open Finset

/-- Lower digit positions with nonzero spare capacity at the start of rank r. -/
def live (res : ℕ → ℕ → ℕ) (r : ℕ) := (range r).filter fun i => 0 < res r i

theorem live_bound (res : ℕ → ℕ → ℕ) (b : ℕ)
    (mon : ∀ t i, i < t → res (t+1) i ≤ res t i)
    (saturated : ∀ t, b ≤ (live res t).card → res (t+1) t = 0) :
    ∀ r, (live res r).card ≤ b := by
  intro r
  induction r with
  | zero => simp [live]
  | succ r ih =>
    have old {i : ℕ} (hi : i < r) (hl : i ∈ live res (r+1)) : i ∈ live res r := by
      have h := mon r i hi
      simp [live, hi] at hl ⊢
      omega
    by_cases hfull : b ≤ (live res r).card
    · have he : live res (r+1) ⊆ live res r := by
        intro i hi
        have hint : i < r+1 ∧ 0 < res (r+1) i := by simpa [live] using hi
        have hr0 := saturated r hfull
        have hne : i ≠ r := by
          intro e
          rw [e, hr0] at hint
          omega
        exact old (by omega) hi
      exact (card_le_card he).trans ih
    · have he : live res (r+1) ⊆ insert r (live res r) := by
        intro i hi
        by_cases h : i = r
        · simp [h]
        · apply mem_insert_of_mem
          have hint : i < r+1 ∧ 0 < res (r+1) i := by simpa [live] using hi
          exact old (by omega) hi
      have t := card_le_card he
      have w := Finset.card_insert_le r (live res r)
      omega

theorem total_bound (res : ℕ → ℕ → ℕ) (r c b : ℕ)
    (hcap : ∀ i < r, res r i ≤ c) (hcard : (live res r).card ≤ b) :
    (∑ i ∈ range r, res r i) ≤ c*b := by
  have e : (∑ i ∈ live res r, res r i) = ∑ i ∈ range r, res r i := by
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    have h := mem_range.mp hi
    simp [live, h] at hn
    omega
  rw [← e]
  calc
    _ ≤ ∑ i ∈ live res r, c := sum_le_sum (fun i hi => hcap i (by simpa [live] using (mem_filter.mp hi).1))
    _ = c * (live res r).card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left c hcard

/-- Every block spends a positive unit at the lowest remaining old digit.
A budget of D units at rank r therefore disappears by rank r+D. -/
theorem expires (res : ℕ → ℕ → ℕ) (r D : ℕ)
    (mon : ∀ t i, i < t → res (t+1) i ≤ res t i)
    (spend : ∀ t p, p < t → 0 < res t p → (∀ j < p, res t j = 0) → res (t+1) p < res t p)
    (bound : (∑ i ∈ range r, res r i) ≤ D) :
    ∀ i < r, res (r+D) i = 0 := by
  let E (t : ℕ) := ∑ i ∈ range r, res t i
  have falls (t : ℕ) (ht : r ≤ t) : E (t+1) ≤ E t - 1 := by
    by_cases hz : E t = 0
    · have le : E (t+1) ≤ E t := sum_le_sum (fun i hi => mon t i (by have := mem_range.mp hi; omega))
      omega
    · have any : ∃ p, p < r ∧ 0 < res t p := by
        by_contra! h
        apply hz
        exact sum_eq_zero (fun i hi => by have := h i (mem_range.mp hi); omega)
      let p := Nat.find any
      have hp := Nat.find_spec any
      have hm : ∀ j < p, res t j = 0 := by
        intro j hj
        have v := Nat.find_min any hj
        have hjr : j < r := by dsimp [p] at hj; omega
        omega
      have decrease := spend t p (by dsimp [p]; omega) hp.2 hm
      have lt : E (t+1) < E t := sum_lt_sum (fun i hi => mon t i (by have := mem_range.mp hi; omega))
        ⟨p, mem_range.mpr hp.1, decrease⟩
      omega
  have budget (d : ℕ) : E (r+d) ≤ D-d := by
    induction d with
    | zero => simpa [E] using bound
    | succ d ih =>
      change E (r+d+1) ≤ D-(d+1)
      have t := falls (r+d) (by omega)
      omega
  have exhausted := budget D
  intro i hi
  have h : res (r+D) i ≤ E (r+D) := single_le_sum (fun j _ => Nat.zero_le (res (r+D) j)) (mem_range.mpr hi)
  omega

end CarryFreeBlocks

namespace CarryFreeBlocks
open OMA.S_oeis_a278743

/-- In base at least three, the second term after entering a block increments
the least unsaturated old digit by one. The digit can only increase for the
rest of the block, so its residual capacity strictly decreases. -/
theorem spend_lowest {B : ℕ} (hB : 3 ≤ B)
    (zeroDvd : ∀ (x p : ℕ), (∀ i < p, digit B x i = 0) → B^p ∣ x)
    (r p : ℕ) (hp : p < r) (room : 0 < res B r p)
    (closed : ∀ j < p, res B r j = 0) :
    res B (r+1) p < res B r p := by
  have hb : 2 ≤ B := by omega
  have fresh : ∀ s r : ℕ, s < B^r → NoCarry B s (B^r) :=
    fun _ _ h => noCarry_pow_of_lt hb h
  have addBelow : ∀ s x r : ℕ, NoCarry B s x → s < B^r → x < B^r → s+x < B^r :=
    fun _ _ _ h hs hx => add_lt_pow_of_noCarry hb h hs hx
  have addDigit : ∀ s x i, NoCarry B s x → digit B (s+x) i = digit B s i + digit B x i :=
    fun _ _ i h => digit_add_of_noCarry hb h i
  have digitBound (x i : ℕ) : digit B x i < B := by
    unfold digit
    rw [Nat.getD_digits _ _ hb]
    exact Nat.mod_lt _ (by omega)
  have powDigit (r i : ℕ) : digit B (B^r) i = if i=r then 1 else 0 := digit_base_pow hb _ _
  have hpne : p ≠ r := by omega
  have hrne : r ≠ p := by omega
  let k := start B r
  have first : c B k = B^r := start_power B hb fresh addBelow r
  have enters : digit B (total B k) = fun i => digit B (pre B r) i + (if i=r then 1 else 0) := by
    funext i
    change digit B (total B (start B r)) i = _
    rw [total_start hb fresh addBelow r, addDigit _ _ _ (fresh _ _ (before_start hb fresh addBelow r)), powDigit]
  have disjointPowers : NoCarry B (B^r) (B^p) := by
    intro i
    change digit B (B^r) i + digit B (B^p) i < B
    rw [powDigit, powDigit]
    split <;> split <;> omega
  have candidateDigit (i : ℕ) : digit B (B^r+B^p) i =
      (if i=r then 1 else 0) + (if i=p then 1 else 0) := by
    rw [addDigit _ _ _ disjointPowers, powDigit, powDigit]
  have candidate : NoCarry B (total B k) (B^r+B^p) := by
    intro i
    change digit B (total B k) i + digit B (B^r+B^p) i < B
    rw [enters, candidateDigit]
    by_cases hir : i = r
    · subst i
      have e : digit B (pre B r) r = 0 := digit_zero_of_lt_pow hb r (before_start hb fresh addBelow r)
      simp [hrne, e]
      omega
    · by_cases hip : i = p
      · subst i
        simp [hpne]
        change 0 < B-1 - digit B (pre B r) p at room
        omega
      · simpa [hir, hip] using digitBound (pre B r) i
  obtain ⟨nextGt, legal, minimum⟩ := greedy B hb fresh k
  have qpos : 0 < B^p := by positivity
  have nextUpper := minimum (B^r+B^p) (by rw [first]; omega) candidate
  have nextDvd : B^p ∣ c B (k+1) := by
    apply zeroDvd
    intro i hi
    have old := closed i hi
    change B-1 - digit B (pre B r) i = 0 at old
    have leg := legal i
    change digit B (total B k) i + digit B (c B (k+1)) i < B at leg
    rw [enters] at leg
    simp only [if_neg (by omega : i ≠ r), Nat.add_zero] at leg
    omega
  have baseDvd : B^p ∣ B^r := ⟨B^(r-p), by rw [← pow_add]; congr 1; omega⟩
  have gain : B^r + B^p ≤ c B (k+1) := by
    rw [first] at nextGt
    obtain ⟨u, hu⟩ := baseDvd
    obtain ⟨v, hv⟩ := nextDvd
    rw [hu, hv] at nextGt ⊢
    have huv : u < v := (Nat.mul_lt_mul_left qpos).mp nextGt
    simpa [Nat.mul_succ] using Nat.mul_le_mul_left (B^p) (show u+1 ≤ v by omega)
  have second : c B (k+1) = B^r+B^p := le_antisymm nextUpper gain
  have stepGain : digit B (total B (k+1)) p = digit B (pre B r) p + 1 := by
    rw [total_succ, addDigit _ _ _ legal, enters, second, candidateDigit]
    simp [hpne]
  have smaller : c B (k+1) < B^(r+1) := by
    rw [second, pow_succ]
    have h := Nat.pow_lt_pow_right (by omega : 1 < B) hp
    have g := Nat.mul_le_mul_left (B^r) hb
    omega
  have inBlock : k+1 ≤ start B (r+1)-1 := by
    by_contra! bad
    have w := (term_mono B hb fresh).monotone (show start B (r+1) ≤ k+1 by omega)
    rw [start_power B hb fresh addBelow] at w
    omega
  have late := digits_monotone hb fresh addDigit p inBlock
  change digit B (total B (k+1)) p ≤ digit B (pre B (r+1)) p at late
  rw [stepGain] at late
  unfold res at room ⊢
  omega

end CarryFreeBlocks


namespace CarryFreeBlocks

theorem block_saturation (B r : ℕ) (hB : 3 ≤ B) (S : Finset ℕ) (hcard : B-2 ≤ S.card)
    (u : ℕ → ℕ) (s v : ℕ → ℕ → ℕ)
    (live : ∀ i ∈ S, i < r ∧ s 0 i < B-1)
    (first : u 0 = B^r) (top : s 0 r = 0)
    (add : ∀ t i, s (t+1) i = s t i + v t i)
    (high : ∀ t, u t < B^r+B^r → v t r = 1)
    (low : ∀ t i, i < r → u t < B^r+B^i → v t i = 0)
    (choose : ∀ t i, i < r → u t < B^r+B^i → s (t+1) r < B-1 →
      s (t+1) i < B-1 → u (t+1) ≤ B^r+B^i) :
    s (B-1) r = B-1 ∧ u (B-2) < B^r+B^r := by
  let e := S.orderEmbOfFin rfl
  let p (j : ℕ) := if h : j < S.card then e ⟨j,h⟩ else 0
  have pmem (j : ℕ) (hj : j < B-2) : p j ∈ S := by
    have h : j < S.card := by omega
    simp only [p, dif_pos h]
    exact S.orderEmbOfFin_mem rfl _
  have plt (i j : ℕ) (hij : i < j) (hj : j < B-2) : p i < p j := by
    have hi' : i < S.card := by omega
    have hj' : j < S.card := by omega
    simp only [p, dif_pos hi', dif_pos hj']
    exact e.strictMono (show (⟨i,hi'⟩ : Fin S.card) < ⟨j,hj'⟩ from hij)
  have accumulate (i z k : ℕ) (h : ∀ t < k, v t i = z) : s k i = s 0 i + k*z := by
    induction k with
    | zero => simp
    | succ k ih => rw [add, ih (fun t ht => h t (by omega)), h k (by omega), Nat.succ_mul]; omega
  have limit : ∀ j < B-2, u (j+1) ≤ B^r+B^(p j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      obtain ⟨hp, room⟩ := live _ (pmem j hj)
      have small (t : ℕ) (ht : t ≤ j) : u t < B^r+B^(p j) := by
        cases t with
        | zero => rw [first]; exact Nat.lt_add_of_pos_right (by positivity)
        | succ t =>
          have prev := ih t (by omega) (by omega)
          have pw := Nat.pow_lt_pow_right (by omega : 1 < B) (plt t j (by omega) hj)
          omega
      have qr := Nat.pow_lt_pow_right (by omega : 1 < B) hp
      have ar := accumulate r 1 (j+1) (fun t ht => high t (by have := small t (by omega); omega))
      have ap := accumulate (p j) 0 (j+1) (fun t ht => low t _ hp (small t (by omega)))
      apply choose j (p j) hp (small j (by omega))
      · rw [ar, top]; omega
      · simpa [ap] using room
  have allsmall (t : ℕ) (ht : t ≤ B-2) : u t < B^r+B^r := by
    cases t with
    | zero => rw [first]; exact Nat.lt_add_of_pos_right (by positivity)
    | succ i =>
      have hi : i < B-2 := by omega
      have h1 := limit i hi
      have h2 := Nat.pow_lt_pow_right (by omega : 1 < B) (live _ (pmem i hi)).1
      omega
  refine ⟨?_, allsmall _ (by omega)⟩
  rw [accumulate r 1 (B-1) (fun t ht => high t (allsmall t (by omega))), top]
  omega

end CarryFreeBlocks

namespace CarryFreeBlocks
open OMA.S_oeis_a278743

def blockDigit (B x i : ℕ) := (Nat.digits B x).getD i 0

theorem actual_saturation (B r : ℕ) (hb : 3 ≤ B)
    (fresh : ∀ x j, x < B^j → NoCarry B x (B^j))
    (dadd : ∀ x y, NoCarry B x y → ∀ i, blockDigit B (x+y) i = blockDigit B x i + blockDigit B y i)
    (dpow : ∀ j i, blockDigit B (B^j) i = if i=j then 1 else 0)
    (dzero : ∀ x j, x < B^j → blockDigit B x j = 0)
    (inc : StrictMono (c B))
    (next : ∀ k, NoCarry B (total B k) (c B (k+1)) ∧ ∀ y, c B k < y → NoCarry B (total B k) y → c B (k+1) ≤ y)
    (first : ∀ j, c B (start B j) = B^j)
    (smallSum : total B (start B r-1) < B^r)
    (hcard : B-2 ≤ ((Finset.range r).filter (fun i => 0 < B-1-blockDigit B (total B (start B r-1)) i)).card) :
    B-1-blockDigit B (total B (start B (r+1)-1)) r = 0 := by
  let k := start B r-1
  have positive : 0 < start B r := by
    by_contra! hz
    have hh := first r
    rw [show start B r=0 by omega] at hh
    change 0=B^r at hh
    have hp : 0 < B^r := by positivity
    omega
  have hk : k+1=start B r := by dsimp [k]; omega
  let u t := c B (k+t+1)
  let s t i := blockDigit B (total B (k+t)) i
  let v t i := blockDigit B (u t) i
  let S := (Finset.range r).filter fun i => 0 < B-1-s 0 i
  have hcard' : B-2 ≤ S.card := by simpa [S,s,k] using hcard
  have hfirst : u 0=B^r := by simpa [u,hk] using first r
  have ulo (t : ℕ) : B^r ≤ u t := by
    rw [←hfirst]; apply inc.monotone; omega
  have pieces (x i : ℕ) (hle : B^r ≤ x) (hlt : x < B^r+B^r) :
      blockDigit B x i = blockDigit B (x-B^r) i + (if i=r then 1 else 0) := by
    have hn := fresh (x-B^r) r (by omega)
    have hh := dadd _ _ hn i
    rwa [Nat.sub_add_cancel hle, dpow] at hh
  have diglt (x i : ℕ) : blockDigit B x i < B := by
    unfold blockDigit
    by_cases h : i < (Nat.digits B x).length
    · rw [List.getD_eq_getElem _ _ h]
      exact Nat.digits_lt_base (by omega) (List.getElem_mem h)
    · rw [List.getD_eq_default _ _ (by omega)]; omega
  have tadd (j i : ℕ) : blockDigit B (total B (j+1)) i = blockDigit B (total B j) i + blockDigit B (c B (j+1)) i := by
    rw [total_succ]; exact dadd _ _ (next j).1 i
  have mon (i : ℕ) : Monotone (fun t => blockDigit B (total B t) i) := by
    apply monotone_nat_of_le_succ
    intro j; rw [tadd]; omega
  have bc := block_saturation B r hb S hcard' u s v
  have sat : s (B-1) r = B-1 ∧ u (B-2) < B^r+B^r := by
    apply bc
    · intro i hi
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hi
      exact ⟨Finset.mem_range.mp h₁, by omega⟩
    · exact hfirst
    · simpa [s,k] using dzero _ r smallSum
    · intro t i; exact tadd (k+t) i
    · intro t ht
      change blockDigit B (u t) r = 1
      rw [pieces _ _ (ulo t) ht, dzero _ r (by omega), if_pos rfl]
    · intro t i hi ht
      have hpow := Nat.pow_lt_pow_right (by omega : 1 < B) hi
      change blockDigit B (u t) i = 0
      have base := ulo t
      have diff : u t - B^r < B^i := by omega
      rw [pieces _ _ base (by omega), dzero _ i diff, if_neg (ne_of_lt hi)]
    · intro t i hi hprev hr hp
      have hpow := Nat.pow_lt_pow_right (by omega : 1 < B) hi
      have choose := (next (k+t+1)).2 (B^r+B^i) hprev
      apply choose
      intro j
      change s (t+1) j + blockDigit B (B^r+B^i) j < B
      have hh := dadd _ _ (fresh (B^i) r hpow) j
      rw [Nat.add_comm (B^i) (B^r), dpow, dpow] at hh
      rw [hh]
      by_cases hj : j=i
      · subst j; simp [ne_of_lt hi]; omega
      · by_cases h' : j=r
        · subst j; simp [hj]; omega
        · simp [hj,h']; exact diglt _ _
  have before : k+(B-2)+1 < start B (r+1) := by
    apply inc.lt_iff_lt.mp
    rw [first]
    have low := sat.2
    have cap : B^r+B^r ≤ B^(r+1) := by
      rw [pow_succ]; nlinarith [Nat.mul_le_mul_left (B^r) (show 2 ≤ B by omega)]
    exact low.trans_le cap
  have late := mon r (show k+(B-1) ≤ start B (r+1)-1 by omega)
  change blockDigit B (total B (k+(B-1))) r ≤ blockDigit B (total B (start B (r+1)-1)) r at late
  have done : blockDigit B (total B (k+(B-1))) r = B-1 := sat.1
  omega

theorem leading_saturated (B : ℕ) (hB : 3 ≤ B) (r : ℕ)
    (hc : B-2 ≤ (live (res B) r).card) : res B (r+1) r = 0 := by
  have b2 : 2 ≤ B := by omega
  have fresh (s i : ℕ) (h : s < B^i) := noCarry_pow_of_lt b2 h
  have addBelow (s x j : ℕ) (h : NoCarry B s x) (hs : s < B^j) (hx : x < B^j) :=
    add_lt_pow_of_noCarry b2 h hs hx
  exact actual_saturation B r hB fresh (fun _ _ h i => digit_add_of_noCarry b2 h i)
    (digit_base_pow b2) (fun _ i h => digit_zero_of_lt_pow b2 i h)
    (term_mono B b2 fresh) (fun k => (greedy B b2 fresh k).2)
    (start_power B b2 fresh addBelow) (before_start b2 fresh addBelow r) hc

end CarryFreeBlocks

namespace OMA.S_oeis_a278743

theorem binary_order : IsScalingOrder 2 (order 2) := by
  have f1 : NoCarry 2 0 1 := by simpa using (fits_power (B := 2) (by decide) 0 0 (by decide))
  have f2 : NoCarry 2 1 2 := by simpa using (fits_power (B := 2) (by decide) 1 1 (by decide))
  have e1 : state 2 1 = (1,1) := by
    change advance 2 (0,0) = _
    exact advance_eq ⟨by decide,f1⟩ (fun y hy _ => by omega)
  have e2 : state 2 2 = (2,3) := by
    change advance 2 (state 2 1) = _
    rw [e1]
    exact advance_eq ⟨by decide,f2⟩ (fun y hy _ => by omega)
  have rep : state 2 (1+1) = scale (2^1) (state 2 1) := by rw [e1]; exact e2
  apply Nat.sInf_mem (s := {L | IsScalingOrder 2 L})
  refine ⟨1, by decide, 1, 1, by decide, ?_⟩
  intro j hj
  have e := st_shift (n := 2) (by decide) (K := 1) (P := 1) (b := 1) rep (j-1)
  rw [show 1+(j-1)=j by omega] at e
  exact (congrArg Prod.fst e).trans (Nat.mul_comm _ _)

end OMA.S_oeis_a278743

namespace CarryFreeBlocks
open OMA.S_oeis_a278743

theorem order_from_saturation_and_spend {B : ℕ} (hb3 : 3 ≤ B)
    (top : ∀ t, B-2 ≤ (live (res B) t).card → res B (t+1) t = 0)
    (sp : ∀ t p, p < t → 0 < res B t p → (∀ j < p, res B t j=0) → res B (t+1) p < res B t p) :
    IsScalingOrder B (order B) := by
  have hb : 2 ≤ B := by omega
  have fresh : ∀ s r : ℕ, s < B^r → NoCarry B s (B^r) := fun _ _ h => noCarry_pow_of_lt hb h
  have smallAdd : ∀ s x r : ℕ, NoCarry B s x → s < B^r → x < B^r → s+x < B^r :=
    fun _ _ _ h hs hx => add_lt_pow_of_noCarry hb h hs hx
  have ad : ∀ s x i, NoCarry B s x → digit B (s+x) i = digit B s i + digit B x i :=
    fun _ _ i h => digit_add_of_noCarry hb h i
  have mon : ∀ t i, i < t → res B (t+1) i ≤ res B t i := fun t i _ => residual_monotone hb fresh smallAdd ad t i
  have bd := live_bound (res B) (B-2) mon top
  let D := (B-1)*(B-2)
  have hx (r : ℕ) := expires (res B) r D mon sp
    (total_bound (res B) r (B-1) (B-2) (fun i _ => Nat.sub_le (B-1) _) (bd r))
  apply order_of_saturated_starts (D := D) hb (fun r => start B (r+D)) (fun r => pre B (r+D))
  · intro x y h
    exact monotone_start B hb fresh smallAdd (show x+D < y+D by omega)
  · intro r; exact start_power B hb fresh smallAdd _
  · intro r; exact total_start hb fresh smallAdd _
  · intro r; exact before_start hb fresh smallAdd _
  · intro r i hi
    have h : B-1-(Nat.digits B (pre B (r+D))).getD i 0 = 0 := hx r i hi
    rw [Nat.getD_digits _ _ hb] at h
    have hm := Nat.mod_lt (pre B (r+D) / B^i) (show 0 < B by omega)
    omega

end CarryFreeBlocks

theorem OMA.solution : type_of% @OMA.S_oeis_a278743.main := by
  intro B hb
  by_cases h : B = 2
  · subst B
    exact OMA.S_oeis_a278743.binary_order
  · have hb3 : 3 ≤ B := by omega
    exact CarryFreeBlocks.order_from_saturation_and_spend hb3
      (CarryFreeBlocks.leading_saturated B hb3)
      (CarryFreeBlocks.spend_lowest hb3 (fun _ _ hzero => OMA.S_oeis_a278743.pow_dvd_of_digits_zero hb hzero))
