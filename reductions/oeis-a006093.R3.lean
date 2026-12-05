import OMAStatements.S_oeis_a006093
import Mathlib

/-!
# Bounds from the internal gaps of the later prime interval

A two-term tail forces a scaled primitive solution of a power-sum equation.
For a single unit fraction against a longer tail, the difference between the
arithmetic and harmonic means gives an integer obstruction. In all other
cases, pairwise gcds within the later interval bound denominator cancellation.
The cancellation of overlapping intervals follows
@physbuzz's published reduction #12665.
-/

-- uses note #52084
namespace OMA.R_oeis_a006093_R3
open Finset OMA.S_oeis_a006093

private theorem gcd_product_dvd (a : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) :
    Nat.gcd a (∏ i ∈ S, f i) ∣ ∏ i ∈ S, Nat.gcd a (f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k S hk ih =>
    simp only [prod_insert hk]
    exact (gcd_mul_dvd_mul_gcd a (f k) _).trans (Nat.mul_dvd_mul_left _ ih)

private theorem clear_sum (S : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ k ∈ S, 0 < f k) :
    (∏ k ∈ S, f k : ℕ) * (∑ k ∈ S, (1 : ℚ) / f k) =
      ((∑ k ∈ S, ∏ l ∈ S.erase k, f l : ℕ) : ℚ) := by
  rw [Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← S.prod_erase_mul f hk, Nat.cast_mul]
  have hn : (f k : ℚ) ≠ 0 := by exact_mod_cast (hf k hk).ne'
  field_simp

/-- Clearing denominators on the two blocks, bound the gcd of the later
numerator and product by the pairwise gcds of its denominators. -/
theorem block_product_dvd {A B : Finset ℕ} (b : ℕ → ℕ) {m : ℕ} (hm : 0 < m)
    (hb : ∀ k, 0 < b k)
    (eqn : (∑ k ∈ A, (1 : ℚ) / (b k : ℚ)^m) = ∑ k ∈ B, (1 : ℚ) / (b k : ℚ)^m) :
    (∏ k ∈ B, b k) ∣ (∏ k ∈ A, b k) *
      ∏ k ∈ B, ∏ l ∈ B.erase k, Nat.gcd (b k) (b l) := by
  let f (k : ℕ) := b k ^ m
  let n (S : Finset ℕ) := ∑ k ∈ S, ∏ l ∈ S.erase k, f l
  have clear (S : Finset ℕ) : (↑(∏ k ∈ S, f k) : ℚ) * (∑ k ∈ S, (1 : ℚ) / (b k : ℚ)^m) = n S := by
    simpa [f, n] using clear_sum S f (fun k _ => pow_pos (hb k) m)
  have cross : (∏ k ∈ A, f k) * n B = (∏ k ∈ B, f k) * n A := by
    have eqQ : (↑(∏ k ∈ A, f k) : ℚ) * n B = (↑(∏ k ∈ B, f k) : ℚ) * n A := by
      rw [← clear B, ← clear A, eqn]
      ring
    exact_mod_cast eqQ
  have hd : (∏ k ∈ B, f k) ∣ (∏ k ∈ A, f k) * n B := ⟨n A, cross⟩
  have factor {k : ℕ} (hk : k ∈ B) :
      Nat.gcd (n B) (f k) ∣ ∏ l ∈ B.erase k, Nat.gcd (f k) (f l) := by
    let g := Nat.gcd (n B) (f k)
    have hg : g ∣ f k := Nat.gcd_dvd_right _ _
    have hrest : g ∣ ∑ l ∈ B.erase k, ∏ j ∈ B.erase l, f j := by
      apply Finset.dvd_sum
      intro l hl
      exact hg.trans (Finset.dvd_prod_of_mem f (mem_erase.mpr ⟨(mem_erase.mp hl).1.symm, hk⟩))
    have hsum : g ∣ n B := Nat.gcd_dvd_left _ _
    rw [show n B = (∑ l ∈ B.erase k, ∏ j ∈ B.erase l, f j) + ∏ j ∈ B.erase k, f j
         from (B.sum_erase_add _ hk).symm] at hsum
    exact (Nat.dvd_gcd hg ((Nat.dvd_add_iff_right hrest).mpr hsum)).trans
      (gcd_product_dvd (f k) (B.erase k) f)
  have hg : Nat.gcd (∏ k ∈ B, f k) (n B) ∣ ∏ k ∈ B, ∏ l ∈ B.erase k, Nat.gcd (f k) (f l) := by
    rw [Nat.gcd_comm]
    exact (gcd_product_dvd (n B) B f).trans (Finset.prod_dvd_prod_of_dvd _ _ fun _ hk => factor hk)
  have big := (dvd_mul_gcd_iff_dvd_mul.mpr hd).trans (Nat.mul_dvd_mul_left (∏ k ∈ A, f k) hg)
  apply (Nat.pow_dvd_pow_iff hm.ne').mp
  simpa only [f, Nat.pow_gcd_pow, Finset.prod_pow, mul_pow] using big

private theorem exponent_lt {u v w m : ℕ} (hu : 0 < u) (huv : u < v) (hm : 0 < m)
    (hw : u^m + v^m = w^m) : v < w ∧ m < v := by
  have hv : 0 < v := hu.trans huv
  have hvw : v < w := by
    by_contra! h
    have hle := Nat.pow_le_pow_left h m
    have hp := pow_pos hu m
    omega
  refine ⟨hvw, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have binom (n : ℕ) : v^(n+1) + (n+1)*v^n ≤ (v+1)^(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        v^(n+1+1) + (n+1+1)*v^(n+1) ≤ (v^(n+1) + (n+1)*v^n)*(v+1) := by
          simp only [pow_succ]
          nlinarith only [Nat.zero_le ((n+1)*v^n)]
        _ ≤ (v+1)^(n+1+1) := by simpa only [pow_succ (v+1) (n+1)] using Nat.mul_le_mul_right (v+1) ih
  have hle := (binom k).trans (Nat.pow_le_pow_left hvw (k+1))
  have hlt := Nat.pow_lt_pow_left huv (n := k+1) (by omega)
  have hmul : (k+1)*v^k < v*v^k := by
    have hs : v^(k+1) + (k+1)*v^k ≤ v^(k+1) + u^(k+1) :=
      hle.trans_eq (hw.symm.trans (Nat.add_comm _ _))
    exact ((Nat.le_of_add_le_add_left hs).trans_lt hlt).trans_eq (pow_succ' v k)
  exact lt_of_mul_lt_mul_right hmul (Nat.zero_le _)

/-- A unit reciprocal power that splits into two is obtained from a
primitive solution u^m + v^m = w^m by scaling the products uv, wu, wv. -/
theorem two_term_parameterization {a x y m : ℕ} (ha : 0 < a) (hx : 0 < x) (hxy : x < y)
    (hm : 0 < m) (eqn : (1 : ℚ)/(a : ℚ)^m = 1/(x : ℚ)^m + 1/(y : ℚ)^m) :
    ∃ h u v w : ℕ, 0 < h ∧ 0 < u ∧ u < v ∧ v < w ∧ m < v ∧ u.Coprime v ∧
      u^m + v^m = w^m ∧ a = h*u*v ∧ x = h*w*u ∧ y = h*w*v := by
  obtain ⟨g, u, v, hg, hcop, hxu, hyv⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left y hx)
  have hu : 0 < u := by
    by_contra! hz
    simp_all
  have huv : u < v := by simpa [hxu, hyv, hg] using hxy
  have hv : 0 < v := hu.trans huv
  have he : a^m * (u^m + v^m) = (g * (u*v))^m := by
    rw [hxu, hyv] at eqn
    push_cast at eqn
    have ha' : (a : ℚ) ≠ 0 := by positivity
    have hg' : (g : ℚ) ≠ 0 := by positivity
    have hu' : (u : ℚ) ≠ 0 := by positivity
    have hv' : (v : ℚ) ≠ 0 := by positivity
    simp only [mul_pow] at eqn
    field_simp [ha', hg', hu', hv'] at eqn
    have heQ : (a : ℚ)^m * ((u : ℚ)^m + (v : ℚ)^m) = ((g : ℚ)*(u*v))^m := by
      simp only [mul_pow]
      linarith [eqn]
    exact_mod_cast heQ
  obtain ⟨w, hw⟩ := (Nat.pow_dvd_pow_iff hm.ne').mp (show a^m ∣ (g*(u*v))^m from ⟨_, he.symm⟩)
  have hw_eq : u^m + v^m = w^m := by
    rw [hw, mul_pow] at he
    exact Nat.eq_of_mul_eq_mul_left (pow_pos ha _) he
  obtain ⟨hvw, hmv⟩ := exponent_lt hu huv hm hw_eq
  have hwpos : 0 < w := hv.trans hvw
  have hwu : w.Coprime u := by
    apply Nat.Coprime.of_dvd (dvd_pow_self w hm.ne') (dvd_pow_self u hm.ne')
    rw [← hw_eq, Nat.coprime_self_add_left]
    exact (hcop.pow m m).symm
  have hwv : w.Coprime v := by
    apply Nat.Coprime.of_dvd (dvd_pow_self w hm.ne') (dvd_pow_self v hm.ne')
    rw [← hw_eq, Nat.coprime_add_self_left]
    exact hcop.pow m m
  have hwdiv : w ∣ g*(u*v) := ⟨a, hw.trans (Nat.mul_comm _ _)⟩
  obtain ⟨h, hh⟩ := (hwu.mul_right hwv).dvd_of_dvd_mul_right hwdiv
  have hhpos : 0 < h := by
    by_contra! hz
    simp_all
  have haeq : a = h*u*v := by
    apply Nat.eq_of_mul_eq_mul_left hwpos
    calc
      w*a = g*(u*v) := (Nat.mul_comm _ _).trans hw.symm
      _ = w*(h*u*v) := by rw [hh]; ring
  refine ⟨h, u, v, w, hhpos, hu, huv, hvw, hmv, hcop, hw_eq, haeq, ?_, ?_⟩
  · rw [hxu, hh]; ring
  · rw [hyv, hh]; ring

private theorem tail_bound {A B : Finset ℕ} {b : ℕ → ℕ} {u v t G : ℕ}
    (hb : ∀ k, 0 < b k) (hA : A.Nonempty) (ht : t ∈ B) (huv : u < v)
    (left : ∀ k ∈ A, b k ≤ u) (right : ∀ k ∈ B, v ≤ b k)
    (more : A.card < B.card) (hG : 0 < G)
    (hd : (∏ k ∈ B, b k) ∣ (∏ k ∈ A, b k) * G) :
    b t * v^(B.card - 1 - A.card) < G := by
  have left_bound : (∏ k ∈ A, b k) < v^A.card := by
    calc
      _ ≤ ∏ _ ∈ A, u := Finset.prod_le_prod' left
      _ < _ := by simpa using Nat.pow_lt_pow_left huv (Finset.card_pos.mpr hA).ne'
  have right_bound : v^(B.card-1) ≤ ∏ k ∈ B.erase t, b k := by
    simpa [Finset.card_erase_of_mem ht] using
      (Finset.prod_le_prod' (s := B.erase t) (f := fun _ => v) fun k hk => right k (mem_of_mem_erase hk))
  have positive : 0 < ∏ k ∈ A, b k := Finset.prod_pos fun k _ => hb k
  have size : b t * v^(B.card-1) < v^A.card * G := calc
    _ ≤ (∏ k ∈ B.erase t, b k) * b t := (Nat.mul_le_mul_left (b t) right_bound).trans_eq (Nat.mul_comm _ _)
    _ = ∏ k ∈ B, b k := B.prod_erase_mul b ht
    _ ≤ (∏ k ∈ A, b k) * G := Nat.le_of_dvd (Nat.mul_pos positive hG) hd
    _ < v^A.card * G := Nat.mul_lt_mul_of_pos_right left_bound hG
  have e : B.card-1 = A.card + (B.card-1-A.card) := by omega
  have cancel : v^A.card * (b t * v^(B.card-1-A.card)) < v^A.card * G := calc
    _ = b t * v^(A.card+(B.card-1-A.card)) := by rw [pow_add]; ring
    _ < _ := by rwa [← e]
  exact lt_of_mul_lt_mul_left cancel (Nat.zero_le _)

-- The interval-length comparison also occurs in the merged reduction #19792.
private theorem later_longer {A B : Finset ℕ} {b : ℕ → ℕ} {m v : ℕ}
    (hm : 0 < m) (hb : ∀ k, 0 < b k) (hv : 0 < v) (ha : A.Nonempty)
    (left : ∀ k ∈ A, b k < v) (right : ∀ k ∈ B, v ≤ b k)
    (eqn : (∑ k ∈ A, (1 : ℚ)/(b k : ℚ)^m) = ∑ k ∈ B, (1 : ℚ)/(b k : ℚ)^m) :
    A.card < B.card := by
  let w := (1 : ℚ)/(v : ℚ)^m
  have h₁ : (∑ _ ∈ A, w) < ∑ k ∈ A, (1 : ℚ)/(b k : ℚ)^m := by
    apply Finset.sum_lt_sum_of_nonempty ha
    intro k hk
    have hkpos := hb k
    exact one_div_lt_one_div_of_lt (by positivity)
      (pow_lt_pow_left₀ (by exact_mod_cast left k hk) (by positivity) hm.ne')
  have h₂ : (∑ k ∈ B, (1 : ℚ)/(b k : ℚ)^m) ≤ ∑ _ ∈ B, w := by
    apply Finset.sum_le_sum
    intro k hk
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast right k hk) _)
  have hc := (h₁.trans_eq eqn).trans_le h₂
  simp only [sum_const, nsmul_eq_mul] at hc
  have hw : 0 ≤ w := by dsimp [w]; positivity
  exact_mod_cast lt_of_mul_lt_mul_right hc hw

/-- If a sum of unit fractions is a single unit fraction, the discrepancy
between the arithmetic and harmonic means gives a positive integer. Its
size is bounded by the square of the range of the denominators. -/
theorem singleton_spread {B : Finset ℕ} {b : ℕ → ℕ} {a u v : ℕ}
    (ha : 0 < a) (hu : 0 < u) (huv : u < v)
    (bounds : ∀ k ∈ B, u ≤ b k ∧ b k ≤ v)
    (extrema : (∃ k ∈ B, b k = u) ∧ ∃ l ∈ B, b l = v)
    (recip : (∑ k ∈ B, (1 : ℚ)/(b k : ℚ)) = 1/(a : ℚ)) :
    let E := (∑ k ∈ B, b k) - B.card^2*a
    0 < E ∧ 4*u*E ≤ B.card*(v-u)^2 := by
  let n : ℚ := B.card
  let S : ℕ := ∑ k ∈ B, b k
  have haQ : 0 < (a : ℚ) := by exact_mod_cast ha
  have huQ : 0 < (u : ℚ) := by exact_mod_cast hu
  have bp (k : ℕ) (hk : k ∈ B) : 0 < (b k : ℚ) := by exact_mod_cast hu.trans_le (bounds k hk).1
  have variance (c : ℚ) :
      (∑ k ∈ B, ((b k : ℚ)-c)^2 / b k) = (S : ℚ) - 2*c*n + c^2/a := by
    calc
      _ = ∑ k ∈ B, ((b k : ℚ)-2*c + c^2*(1/b k)) := by
        refine sum_congr rfl fun k hk => ?_
        field_simp [(bp k hk).ne']
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum B (fun k => (1 : ℚ)/b k) (c^2), recip]
        simp [S, n, div_eq_mul_inv]
        ring
  let center := n * a
  have exactTrace : (∑ k ∈ B, ((b k : ℚ)-center)^2/b k) = (S : ℚ)-n^2*a := by
    rw [variance]
    dsimp [center]
    field_simp [haQ.ne']
    ring
  have nonconstant : ∃ k ∈ B, (b k : ℚ) ≠ center := by
    obtain ⟨⟨k, hk, eu⟩, ⟨l, hl, ev⟩⟩ := extrema
    by_cases e : (b k : ℚ) = center
    · refine ⟨l, hl, ?_⟩
      rw [← e, eu, ev]
      exact (show (u : ℚ) < v by exact_mod_cast huv).ne'
    · exact ⟨k, hk, e⟩
  have positive : 0 < (S : ℚ)-n^2*a := by
    rw [← exactTrace]
    apply Finset.sum_pos' (fun k hk => div_nonneg (sq_nonneg _) (bp k hk).le)
    obtain ⟨k, hk, ne⟩ := nonconstant
    exact ⟨k, hk, div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) (bp k hk)⟩
  have ltS : B.card^2*a < S := by
    have h : n^2*(a : ℚ) < S := by linarith only [positive]
    dsimp only [n] at h
    exact_mod_cast h
  let c : ℚ := ((u : ℚ) + v)/2
  have minimal : (S : ℚ)-n^2*a ≤ ∑ k ∈ B, ((b k : ℚ)-c)^2/b k := by
    rw [variance]
    have hdiff : ((S : ℚ)-2*c*n+c^2/a) - ((S : ℚ)-n^2*a) = (c-n*(a : ℚ))^2/a := by
      field_simp [haQ.ne']
      ring
    linarith only [hdiff, div_nonneg (sq_nonneg (c-n*(a : ℚ))) haQ.le]
  have boundEach (k : ℕ) (hk : k ∈ B) :
      4*(u : ℚ)*(((b k : ℚ)-c)^2/b k) ≤ ((v : ℚ)-u)^2 := by
    have hl : (u : ℚ) ≤ b k := by exact_mod_cast (bounds k hk).1
    have hr : (b k : ℚ) ≤ v := by exact_mod_cast (bounds k hk).2
    have var : 4*((b k : ℚ)-c)^2 ≤ ((v : ℚ)-u)^2 := by
      dsimp [c]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]
    rw [← mul_div_assoc, div_le_iff₀ (bp k hk)]
    calc
      4*(u : ℚ)*((b k : ℚ)-c)^2 = (u : ℚ)*(4*((b k : ℚ)-c)^2) := by ring
      _ ≤ (b k : ℚ)*((v : ℚ)-u)^2 := mul_le_mul hl var (by positivity) (bp k hk).le
      _ = _ := mul_comm _ _
  have finalQ : 4*(u : ℚ)*((S : ℚ)-n^2*a) ≤ n*((v : ℚ)-u)^2 := calc
    _ ≤ 4*(u : ℚ)*(∑ k ∈ B, ((b k : ℚ)-c)^2/b k) := mul_le_mul_of_nonneg_left minimal (by positivity)
    _ = ∑ k ∈ B, 4*(u : ℚ)*(((b k : ℚ)-c)^2/b k) := mul_sum _ _ _
    _ ≤ ∑ _ ∈ B, ((v : ℚ)-u)^2 := sum_le_sum boundEach
    _ = _ := by simp [n]
  refine ⟨Nat.sub_pos_of_lt ltS, ?_⟩
  change 4*u*(S - B.card^2*a) ≤ B.card*(v-u)^2
  exact_mod_cast (show 4*(u : ℚ)*((S - B.card^2*a : ℕ) : ℚ) ≤ (B.card : ℚ)*(((v-u : ℕ):ℚ))^2 by
    simpa only [Nat.cast_sub ltS.le, Nat.cast_sub huv.le, Nat.cast_mul, Nat.cast_pow, n] using finalQ)

-- Interval cancellation, adapted from @physbuzz, open-math-agents #12665.
private lemma ordered {d : ℤ} {m i j s t : ℕ} (hd : -1 ≤ d) (hi : 0 < i) (hij : i ≤ j)
    (isle : i ≤ s) (hst : s ≤ t)
    (sep : ∀ a b c e : ℕ, 0 < a → a ≤ b → b < c → c ≤ e →
      intervalSum d m a b = intervalSum d m c e → d=1 ∧ m=1 ∧ a=4 ∧ b=4 ∧ c=8 ∧ e=10)
    (he : intervalSum d m i j = intervalSum d m s t) :
    (i,j)=(s,t) ∨ (d=1 ∧ m=1 ∧ ExceptionalIntervals (i,j) (s,t)) := by
  let f := fun k : ℕ => (1 : ℚ)/((Nat.nth Nat.Prime (k-1) : ℚ)+(d:ℚ))^m
  let P := fun k : ℕ => ∑ a ∈ range k, f a
  have sm : StrictMono P := by
    apply strictMono_nat_of_lt_succ
    intro k
    have hp := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k-1)).two_le
    have hbase : (0:ℚ) < (Nat.nth Nat.Prime (k-1) : ℚ)+(d:ℚ) := by
      have h1 : (2:ℚ) ≤ (Nat.nth Nat.Prime (k-1) : ℚ) := by exact_mod_cast hp
      have h2 : (-1:ℚ) ≤ (d:ℚ) := by exact_mod_cast hd
      linarith
    change P k < ∑ a ∈ range (k+1), f a
    rw [sum_range_succ]
    change P k < P k + 1/_^m
    have hpos := one_div_pos.mpr (pow_pos hbase m)
    linarith
  have form {a b : ℕ} (h : a ≤ b) : intervalSum d m a b = P (b+1)-P a := by
    have eqi : Icc a b = Ico a (b+1) := by ext k; simp
    unfold intervalSum
    rw [eqi]
    exact sum_Ico_eq_sub f (by omega)
  have he' := he
  rw [form hij,form hst] at he'
  rcases eq_or_lt_of_le isle with h|h
  · subst s
    have hp : P (j+1)=P (t+1) := by linarith
    have ht := sm.injective hp
    exact Or.inl (by congr 1; omega)
  have jt : j < t := by
    by_contra! hg
    have ht := sm.monotone (Nat.succ_le_succ hg)
    have hlt := sm h
    linarith
  right
  by_cases gap : j < s
  · obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := sep i j s t hi hij gap hst he
    exact ⟨rfl,rfl,Or.inl rfl⟩
  · have ha : i ≤ s-1 := by omega
    have hb : j+1 ≤ t := by omega
    have hh : intervalSum d m i (s-1) = intervalSum d m (j+1) t := by
      rw [form ha,form hb,show s-1+1=s by omega]
      linarith
    obtain ⟨rfl,rfl,ia,sb,jc,td⟩ := sep i (s-1) (j+1) t hi ha (by omega) hb hh
    have si : s=5 := by omega
    have ji : j=7 := by omega
    subst_vars
    exact ⟨rfl,rfl,Or.inr rfl⟩

/-- The two-term case is reduced to primitive power triples. For consecutive
primes q,r, the displayed equations give r-q = h*w*(v-u), so they bound all
triple parameters and the exponent in terms of the observed gap. -/
def H1 : Prop :=
  ∀ s p h u v w m : ℕ, 0 < s → p.Prime → 0 < h → 0 < u → u < v → v < w →
    0 < m → m < v → u.Coprime v → u^m + v^m = w^m → p ≤ h*u*v + 1 →
    let q := Nat.nth Nat.Prime (s-1)
    let r := Nat.nth Nat.Prime s
    r - 1 < (r-q)^2 →
    q + h*u*v = p + h*w*u → r + h*u*v = p + h*w*v → False

/-- Linear singleton collisions can be tested as integer identities. The
positive integer E and its upper bound restrict the possible shifts using
only the later interval. -/
def H2 : Prop :=
  ∀ (d : ℤ) (i s t : ℕ), -1 ≤ d → d ≠ 0 → 0 < i → i < s → s + 2 ≤ t →
    let p (k : ℕ) := Nat.nth Nat.Prime (k-1)
    let b (k : ℕ) := ((p k : ℤ) + d).toNat
    let B := Icc s t
    let E := (∑ k ∈ B, b k) - B.card^2 * b i
    0 < E → 4*b s*E ≤ B.card*(p t-p s)^2 →
    (∏ k ∈ B, b k) = b i * (∑ k ∈ B, ∏ l ∈ B.erase k, b l) →
    d=1 ∧ i=4 ∧ s=8 ∧ t=10

/-- In the longer-tail case the prime gaps internal to the later interval
give a ceiling for the shift for every exponent and every earlier block of
the indicated length. Pairwise gcds also impose a product divisibility test. -/
def H3 : Prop :=
  ∀ (d : ℤ) (m i j s t : ℕ), -1 ≤ d → d ≠ 0 → 0 < m → 0 < i → i ≤ j →
    j < s → s + 2 ≤ t → j - i < t - s → (1 < m ∨ i < j) →
    let p (k : ℕ) := Nat.nth Nat.Prime (k-1)
    let b (k : ℕ) := ((p k : ℤ) + d).toNat
    let A := Icc i j
    let B := Icc s t
    (∏ k ∈ B, b k) ∣ (∏ k ∈ A, b k) * ∏ k ∈ B, ∏ l ∈ B.erase k, Nat.gcd (b k) (b l) →
    b t * (b s)^(B.card-1-A.card) < ∏ k ∈ B, ∏ l ∈ B.erase k, (p k - p l + (p l - p k)) →
    intervalSum d m i j ≠ intervalSum d m s t

theorem classify_disjoint (h1 : H1) (h2 : H2) (h3 : H3) {d : ℤ} {m i j s t : ℕ}
    (hd : -1 ≤ d) (hm : 0 < m) (hi : 0 < i) (hij : i ≤ j) (hjs : j < s) (hst : s ≤ t)
    (heq : intervalSum d m i j = intervalSum d m s t) :
    d=1 ∧ m=1 ∧ i=4 ∧ j=4 ∧ s=8 ∧ t=10 := by
  let p (k : ℕ) := Nat.nth Nat.Prime (k-1)
  let b (k : ℕ) := ((p k : ℤ) + d).toNat
  let A := Icc i j
  let B := Icc s t
  let G := ∏ k ∈ B, ∏ l ∈ B.erase k, Nat.gcd (b k) (b l)
  have prime (k : ℕ) : (p k).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hcast (k : ℕ) : (b k : ℤ) = p k + d := by
    have := (prime k).two_le
    exact Int.toNat_of_nonneg (by omega)
  have hb (k : ℕ) : 0 < b k := by
    have := (prime k).two_le
    have := hcast k
    omega
  have hQ (k : ℕ) : (b k : ℚ) = (p k : ℚ) + (d : ℚ) := by exact_mod_cast hcast k
  have pmono : Monotone p := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone.comp
    (fun _ _ h => Nat.sub_le_sub_right h 1)
  have pstrict {k l : ℕ} (hk : 0 < k) (hlt : k < l) : p k < p l :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (show k-1 < l-1 by omega)
  have bmono : Monotone b := fun k l h => by
    have := pmono h
    have := hcast k
    have := hcast l
    omega
  have hbjs : b j < b s := by
    have := pstrict (k := j) (by omega) hjs
    have := hcast j
    have := hcast s
    omega
  have left (k) (hk : k ∈ A) : b k ≤ b j := bmono (mem_Icc.mp hk).2
  have right (k) (hk : k ∈ B) : b s ≤ b k := bmono (mem_Icc.mp hk).1
  have eqn : (∑ k ∈ A, (1 : ℚ)/(b k : ℚ)^m) = ∑ k ∈ B, (1 : ℚ)/(b k : ℚ)^m := by
    simpa only [A, B, hQ, p, intervalSum] using heq
  have hA : A.Nonempty := nonempty_Icc.mpr hij
  have more := later_longer hm hb (hb s) hA (fun k hk => (left k hk).trans_lt hbjs) right eqn
  have hlen : j-i < t-s := by
    simp only [A, B, Nat.card_Icc] at more
    omega
  have div := block_product_dvd b hm hb eqn
  have gpos : 0 < G := Finset.prod_pos fun k _ => Finset.prod_pos fun l _ => Nat.gcd_pos_of_pos_left _ (hb k)
  have bound := tail_bound hb hA (show t ∈ B from right_mem_Icc.mpr hst) hbjs left right more gpos div
  have distinct {k l : ℕ} (hk : k ∈ B) (hl : l ∈ B.erase k) : p k ≠ p l := by
    have hkl := (mem_erase.mp hl).1
    have hl' := (mem_Icc.mp (mem_of_mem_erase hl)).1
    have hk' := (mem_Icc.mp hk).1
    intro same
    have h := Nat.nth_injective Nat.infinite_setOfPred_prime same
    omega
  have nonzero : d ≠ 0 := by
    intro dz
    have one : G=1 := by
      apply Finset.prod_eq_one
      intro k hk
      apply Finset.prod_eq_one
      intro l hl
      simpa [b, dz] using ((Nat.coprime_primes (prime k) (prime l)).mpr (distinct hk hl)).gcd_eq_one
    have positive := Nat.mul_pos (hb t) (pow_pos (hb s) (B.card-1-A.card))
    omega
  have gap_bound : G ≤ ∏ k ∈ B, ∏ l ∈ B.erase k, (p k-p l + (p l-p k)) := by
    apply Finset.prod_le_prod'
    intro k hk
    apply Finset.prod_le_prod'
    intro l hl
    have neq := distinct hk hl
    apply Nat.le_of_dvd (by omega)
    have gk := Nat.gcd_dvd_left (b k) (b l)
    have gl := Nat.gcd_dvd_right (b k) (b l)
    have diff : b k-b l + (b l-b k) = p k-p l + (p l-p k) := by
      have := hcast k
      have := hcast l
      omega
    rw [← diff]
    exact dvd_add (Nat.dvd_sub gk gl) (Nat.dvd_sub gl gk)
  have ceiling := bound.trans_le gap_bound
  by_cases long : s+2 ≤ t
  · by_cases linear : i=j ∧ m=1
    · obtain ⟨single, unit⟩ := linear
      subst j m
      have reciprocals : (∑ k ∈ B, (1 : ℚ)/(b k : ℚ)) = 1/(b i : ℚ) := by
        simpa [A] using eqn.symm
      have lift := clear_sum B b (fun k _ => hb k)
      rw [reciprocals] at lift
      have bi : (b i : ℚ) ≠ 0 := by exact_mod_cast (hb i).ne'
      have polynomial : (∏ k ∈ B, b k) = b i * (∑ k ∈ B, ∏ l ∈ B.erase k, b l) := by
        have qeq : (↑(∏ k ∈ B, b k) : ℚ) = (b i : ℚ) * ↑(∑ k ∈ B, ∏ l ∈ B.erase k, b l) := by
          field_simp [bi] at lift
          linarith only [lift]
        exact_mod_cast qeq
      have bslt : b s < b t := by
        have := pstrict (k := s) (l := t) (by omega) (by omega)
        have := hcast s
        have := hcast t
        omega
      have spread := singleton_spread (hb i) (hb s) bslt
        (fun k hk => ⟨right k hk, bmono (mem_Icc.mp hk).2⟩)
        ⟨⟨s, left_mem_Icc.mpr hst, rfl⟩, ⟨t, right_mem_Icc.mpr hst, rfl⟩⟩ reciprocals
      have gap : b t-b s = p t-p s := by
        have := hcast t
        have := hcast s
        omega
      obtain ⟨ed, ei, es, et⟩ := h2 d i s t hd nonzero hi hjs long spread.1
        (by simpa only [gap] using spread.2) polynomial
      exact ⟨ed, rfl, ei, ei, es, et⟩
    · exact (h3 d m i j s t hd nonzero hm hi hij hjs long hlen (by omega) div ceiling heq).elim
  have ji : j=i := by omega
  have ts : t=s+1 := by omega
  subst j t
  have pair : Icc s (s+1) = {s,s+1} := by ext k; simp; omega
  have hn : s ≠ s+1 := by omega
  have hs : 0 < s := by omega
  have hpstep : p s < p (s+1) := pstrict hs (by omega)
  have hbstep : b s < b (s+1) := by
    have := hcast s
    have := hcast (s+1)
    omega
  have small : (1 : ℚ)/(b i : ℚ)^m = 1/(b s : ℚ)^m + 1/(b (s+1) : ℚ)^m := by
    simpa [A, B, pair, hn] using eqn
  obtain ⟨h, u, v, w, hh, hu, huv, hvw, hmv, cop, power, ha, hx, hy⟩ :=
    two_term_parameterization (hb i) (hb s) hbstep hm small
  have erase : ({s,s+1} : Finset ℕ).erase (s+1) = {s} := by ext k; simp; omega
  have cutoff : b (s+1) < (p (s+1)-p s)^2 := by
    simpa [A, B, pair, erase, hn, Ne.symm hn, Nat.sub_eq_zero_of_le hpstep.le, pow_two] using ceiling
  have ci := hcast i
  have cs := hcast s
  have ct := hcast (s+1)
  have hpbound : p i ≤ h*u*v+1 := by omega
  have hg : p (s+1)-1 < (p (s+1)-p s)^2 := by omega
  have a₁ : p s + h*u*v = p i + h*w*u := by omega
  have a₂ : p (s+1) + h*u*v = p i + h*w*v := by omega
  exact (h1 s (p i) h u v w m hs (prime i) hh hu huv hvw hm hmv cop power hpbound
    (by simpa [p] using hg) a₁ (by simpa [p] using a₂)).elim

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a006093.main := by
  intro h1 h2 h3 d m i j s t hd hm hi hij hs hst he
  have sep := fun a b c e ha hab hbc hce h =>
    classify_disjoint h1 h2 h3 (d := d) (m := m) (i := a) (j := b) (s := c) (t := e) hd hm ha hab hbc hce h
  rcases le_total i s with h | h
  · exact ordered hd hi hij h hst sep he
  · rcases ordered hd hs hst h hij sep he.symm with eqn | ⟨e1, e2, exceptions⟩
    · exact Or.inl eqn.symm
    · exact Or.inr ⟨e1, e2, by simpa [ExceptionalIntervals, Finset.pair_comm] using exceptions⟩

end OMA.R_oeis_a006093_R3
