import OMAReductions.R_oeis_a401895_R1_H3_R1
import Mathlib.NumberTheory.Pell

/-!
For each of the two prefix pairs in the repeated-second-block case, decimal
reversal determines a congruence for the reduced factors. The real interval
from the same prefixes places the associated rational between Farey neighbors.
Positive integral coordinates in that interval give two explicit linear forms.
The scale is the second coordinate of a fundamental Pell solution.
The prefix theorem was proved by yantisj2 in PR 116127. A separate Pell
reduction by ordinarybob in PR 147467 also identified the fundamental scale.
Here the four Farey certificates restrict the primitive factors themselves.
-/

namespace OMA.R_oeis_a401895_R1_H3_R1_H2_R1

open OMA.S_oeis_a401895

open Pell

private theorem twice_x {D : ℤ} (a : Solution₁ D) :
    (a ^ 2).x = 2 * a.x ^ 2 - 1 := by
  rw [pow_two, Solution₁.x_mul]
  nlinarith only [a.prop]

private theorem x_recurrence {D : ℤ} (a : Solution₁ D) (n : ℕ) :
    (a ^ (n + 2)).x + (a ^ n).x = 2 * a.x * (a ^ (n + 1)).x := by
  simp only [pow_succ, Solution₁.x_mul, Solution₁.y_mul]
  linear_combination -(a ^ n).x * a.prop

private theorem odd_x {D : ℤ} (a : Solution₁ D) (k : ℕ) :
    ∃ w : ℤ, (a ^ (2*k + 1)).x = a.x * (2*w + 1) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨(a ^ (2*k+2)).x - w - 1, ?_⟩
    have h := x_recurrence a (2*k+1)
    rw [hw] at h
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega]
    linarith only [h]

private theorem pow_x_bound {D : ℤ} (a : Solution₁ D)
    (hd : 0 ≤ D) (hx : 0 < a.x) (hy : 0 < a.y) (n : ℕ) :
    a.x ^ n ≤ (a ^ n).x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 0 ≤ (a ^ n).y := by
      cases n with
      | zero => simp
      | succ k => exact (Solution₁.y_pow_succ_pos hx hy k).le
    rw [pow_succ, pow_succ, Solution₁.x_mul]
    exact (mul_le_mul_of_nonneg_right ih hx.le).trans
      (le_add_of_nonneg_right (mul_nonneg hd (mul_nonneg hn hy.le)))

private theorem coprime_cubic_factor (x : ℤ) : IsCoprime (10 : ℤ) (4*x^2-3) := by
  let q := 4*x^2-3
  have tab : ∀ t : ZMod 10, (4*t^2-3)^4 = 1 := by decide
  have hd : (10 : ℤ) ∣ 1-q^4 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    dsimp [q]
    push_cast
    rw [tab]
    ring
  obtain ⟨v, hv⟩ := hd
  refine ⟨v, q^3, ?_⟩
  change v*10 + q^3*q = 1
  linarith only [hv]

/-- A positive Pell solution with first coordinate a positive power of ten
is the least positive solution for its parameter. -/
theorem decimal_pell_fundamental {D : ℤ} (s : Solution₁ D) (L : ℕ)
    (hL : 0 < L) (hs : s.x = 10^L) (hy : 0 < s.y) : IsFundamental s := by
  have hsx : 1 < s.x := hs ▸ one_lt_pow₀ (by decide) hL.ne'
  obtain ⟨a, ha⟩ := IsFundamental.exists_of_not_isSquare
    (Solution₁.d_pos_of_one_lt_x hsx) (Solution₁.d_nonsquare_of_one_lt_x hsx)
  obtain ⟨n, hn⟩ := ha.eq_pow_of_nonneg (lt_trans (by decide) hsx) hy.le
  have eqn : (a ^ n).x = 10^L := hn ▸ hs
  have tenEven : (2 : ℤ) ∣ 10 ^ L :=
    dvd_trans (by decide : (2 : ℤ) ∣ 10) (dvd_pow_self 10 hL.ne')
  have ni : Odd n := by
    by_contra hn'
    obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp hn'
    rw [hk, ← two_mul, mul_comm 2 k, pow_mul, twice_x] at eqn
    rw [← eqn] at tenEven
    omega
  obtain ⟨k, hk⟩ := ni
  obtain ⟨w, hw⟩ := odd_x a k
  rw [← hk] at hw
  have hcop : IsCoprime (2 : ℤ) (2*w+1) := ⟨-w, 1, by ring⟩
  have hd : (2 : ℤ)^L ∣ a.x := by
    apply hcop.pow_left.dvd_of_dvd_mul_right
    rw [← hw, eqn]
    exact pow_dvd_pow_of_dvd (by decide) _
  have hbase : (2 : ℤ)^L ≤ a.x := Int.le_of_dvd ha.x_pos hd
  have nsmall : n < 5 := by
    by_contra! h
    have high : (32 : ℤ)^L ≤ 10^L := calc
      (32 : ℤ)^L = (2^L)^5 := by rw [← pow_mul, mul_comm L 5, pow_mul]; norm_num
      _ ≤ a.x ^ 5 := pow_le_pow_left₀ (by positivity) hbase 5
      _ ≤ a.x ^ n := pow_le_pow_right₀ ha.1.le h
      _ ≤ (a ^ n).x := pow_x_bound a ha.d_pos.le ha.x_pos ha.2.1 n
      _ = 10^L := eqn
    exact (not_lt_of_ge high) (pow_lt_pow_left₀ (by decide) (by decide) hL.ne')
  have n13 : n = 1 ∨ n = 3 := by omega
  rcases n13 with h | h
  · simpa [hn, h] using ha
  · rw [h] at eqn
    have h3 : (a ^ 3).x = a.x * (4*a.x^2-3) := by
      have hr := x_recurrence a 1
      rw [pow_one] at hr
      change (a ^ 3).x + a.x = 2*a.x*(a^2).x at hr
      rw [twice_x] at hr
      linear_combination hr
    rw [h3] at eqn
    let q := 4*a.x^2-3
    have hqd : q ∣ (10 : ℤ)^L := ⟨a.x, by simpa [q,mul_comm] using eqn.symm⟩
    have hq1 := (coprime_cubic_factor a.x).symm.pow_right.dvd_of_dvd_mul_left
      (show q ∣ (10 : ℤ)^L * 1 by simpa using hqd)
    have hqle := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hq1
    nlinarith [ha.1]

/-- A fixed Pell parameter can occur at only one positive decimal width. -/
theorem pell_width_unique {D g h m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hg : 0 < g) (hh : 0 < h)
    (he : (10^m)^2 = 1 + D*g^2) (hf : (10^n)^2 = 1 + D*h^2) : m = n := by
  have mkSol (k e : ℕ) (H : (10^k)^2 = 1 + D*e^2) :
      ((10 : ℤ)^k)^2 - (D : ℤ)*(e : ℤ)^2 = 1 := by
    zify at H
    linarith only [H]
  let b := Solution₁.mk ((10 : ℤ)^m) (g : ℤ) (mkSol m g he)
  let c := Solution₁.mk ((10 : ℤ)^n) (h : ℤ) (mkSol n h hf)
  have hb := decimal_pell_fundamental b m hm rfl (by change 0 < (g : ℤ); exact_mod_cast hg)
  have hc := decimal_pell_fundamental c n hn rfl (by change 0 < (h : ℤ); exact_mod_cast hh)
  have eq := congrArg Solution₁.x (hb.subsingleton hc)
  change (10 : ℤ)^m = 10^n at eq
  exact (pow_right_injective₀ (by decide : (0 : ℤ) < 10) (by decide : (10 : ℤ) ≠ 1)) eq

/-- For a fixed ratio of the two factors, at most one positive width can give
an all-sixes product. The even factor is written as twice an integer. -/
theorem same_ratio_width {u v g h m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hg : 0 < g) (hh : 0 < h)
    (hmul : 3*(u*g)*(2*v*g)+2 = 2*10^(2*m))
    (hnul : 3*(u*h)*(2*v*h)+2 = 2*10^(2*n)) : m = n := by
  have eqn (k j : ℕ) (H : 3*(u*j)*(2*v*j)+2 = 2*10^(2*k)) :
      (10^k)^2 = 1 + (3*u*v)*j^2 := by
    rw [show 2*k = k*2 by omega, pow_mul] at H
    nlinarith only [H]
  exact pell_width_unique hm hn hg hh (eqn m g hmul) (eqn n h hnul)

private theorem sixes_value (k : ℕ) :
    3 * Nat.ofDigits 10 (List.replicate k 6) + 2 = 2 * 10^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    omega

/-- If the two factors have a common divisor, its square divides
`10^(2L) - 1`. The final two sixes rule out an even common divisor. -/
private theorem common_parameter {x y g L : ℕ} (hL : 0 < L) (gx : g ∣ x) (gy : g ∣ y)
    (prod : 3*(x*y)+2 = 2*10^(2*L)) :
    ∃ D : ℕ, (10^L)^2 = 1 + D*g^2 := by
  obtain ⟨a, rfl⟩ := gx
  obtain ⟨b, rfl⟩ := gy
  have ht : 2 ∣ 10^L := dvd_trans (by decide : 2 ∣ 10) (dvd_pow_self _ hL.ne')
  obtain ⟨w, hw⟩ := ht
  rw [show 2*L = L*2 by omega, pow_mul] at prod
  have godd : Odd g := by
    by_contra he
    obtain ⟨j, rfl⟩ := Nat.not_odd_iff_even.mp he
    rw [hw] at prod
    have hbad : 4*(3*j^2*a*b)+2 = 4*(2*w^2) := by nlinarith only [prod]
    omega
  have hend : Even (3*((g*a)*(g*b))) := ⟨(10^L)^2-1, by
    have pos : 0 < (10^L)^2 := by positivity
    omega⟩
  have ab : Even (a*b) := by
    rw [show 3*((g*a)*(g*b)) = (3*g^2)*(a*b) by ring, Nat.even_mul] at hend
    exact hend.resolve_left ((by simpa using (show Odd (3*g^2) from
      (by decide : Odd 3).mul godd.pow)) : ¬ Even (3*g^2))
  obtain ⟨v, hv⟩ := ab
  refine ⟨3*v, ?_⟩
  rw [show 3*((g*a)*(g*b)) = 3*g^2*(a*b) by ring, hv] at prod
  nlinarith only [prod]

/-- For each bound `B`, fewer than or equal to `B²` positive widths admit an
all-sixes product of length `2*L` with a common factor at least `10^L / B`.
Finiteness is asserted separately because `Set.ncard` is zero on infinite sets. -/
theorem large_common_factor_widths (B : ℕ) :
    let widths := {L : ℕ | 0 < L ∧ ∃ x y g : ℕ, 0 < g ∧ g ∣ x ∧ g ∣ y ∧
      10^L ≤ B*g ∧ Nat.digits 10 (x*y) = List.replicate (2*L) 6}
    widths.Finite ∧ widths.ncard ≤ B^2 := by
  classical
  dsimp only
  let widthsFor (D L : ℕ) : Prop := 0 < L ∧ ∃ g : ℕ, 0 < g ∧ (10^L)^2 = 1 + D*g^2
  let width (D : ℕ) : ℕ := if h : ∃ L, widthsFor D L then Nat.find h else 0
  let candidates : Finset ℕ := (Finset.range (B^2)).image width
  have sub : {L : ℕ | 0 < L ∧ ∃ x y g : ℕ, 0 < g ∧ g ∣ x ∧ g ∣ y ∧
      10^L ≤ B*g ∧ Nat.digits 10 (x*y) = List.replicate (2*L) 6} ⊆ (candidates : Set ℕ) := by
    rintro L ⟨hL, x, y, g, hg, gx, gy, bound, digit⟩
    have prod := sixes_value (2*L)
    rw [← digit, Nat.ofDigits_digits] at prod
    obtain ⟨D, he⟩ := common_parameter hL gx gy prod
    have dlt : D < B^2 := by
      by_contra! h
      have hle := Nat.pow_le_pow_left bound 2
      have hge := Nat.mul_le_mul_right (g^2) h
      nlinarith only [he, hle, hge]
    have existsWidth : ∃ j, widthsFor D j := ⟨L, hL, g, hg, he⟩
    have spec : widthsFor D (width D) := by
      simpa only [width, dif_pos existsWidth] using Nat.find_spec existsWidth
    obtain ⟨hj, z, hz, hzEq⟩ := spec
    exact Finset.mem_image.mpr ⟨D, Finset.mem_range.mpr dlt,
      pell_width_unique hj hL hz hg hzEq he⟩
  refine ⟨candidates.finite_toSet.subset sub, ?_⟩
  calc
    _ ≤ (candidates : Set ℕ).ncard := Set.ncard_le_ncard sub candidates.finite_toSet
    _ = candidates.card := Set.ncard_coe_finset _
    _ ≤ (Finset.range (B^2)).card := Finset.card_image_le
    _ = B^2 := Finset.card_range _

/-- The factor pair 777 and 858 does give six identical digits. Its reduced
ratio is 259 to 286. Among all positive integer pairs with that ratio,
only the original pair gives a string of sixes of positive even length. -/
theorem ratio_259_286 {g L : ℕ} (hg : 0 < g) (hL : 0 < L)
    (digits : Nat.digits 10 ((259*g)*(286*g)) = List.replicate (2*L) 6) :
    L = 3 ∧ g = 3 := by
  have mul := sixes_value (2*L)
  rw [← digits, Nat.ofDigits_digits] at mul
  have width := same_ratio_width (u := 259) (v := 143) (g := g) (h := 3)
    hL (by decide : 0 < 3) hg (by decide) (by nlinarith only [mul]) (by decide)
  subst L
  refine ⟨rfl, ?_⟩
  norm_num at mul
  nlinarith

/-- The 777-to-858 ratio, including every common integer rescaling of its
reduced form, cannot occur in a reversal solution of the sixes equation. -/
theorem no_scaled_reversal {g L : ℕ} (hg : 0 < g) (hL : 0 < L)
    (rev : OMA.S_oeis_a401895.R (259*g) = 286*g ∨
           OMA.S_oeis_a401895.R (286*g) = 259*g) :
    Nat.digits 10 ((259*g)*(286*g)) ≠ List.replicate (2*L) 6 := by
  intro digits
  obtain ⟨_, rfl⟩ := ratio_259_286 hg hL digits
  revert rev
  decide

private lemma farey (A B C M a b c d u v w : ℤ)
    (hv : 0 < v) (hB : 0 < B) (hM : 0 < M) (hb : 0 < b) (hd : 0 < d)
    (det : b*c - a*d = 1)
    (lower : 0 < b*(C*B-A-1) - a*M*B)
    (upper : 0 < c*M*(B+1) - d*(C*(B+1)-A))
    (hl : A*v < (B+1)*u) (hu : B*u < (A+1)*v)
    (cong : C*v - u = M*w) :
    b+d ≤ v ∧ ∃ i j : ℤ, 0 < i ∧ 0 < j ∧
      u = (C*d-M*c)*i+(C*b-M*a)*j ∧ v = d*i+b*j := by
  have h1 : 0 < (A+1)*v - B*u := by linarith only [hu]
  have h2 : 0 < (B+1)*u - A*v := by linarith only [hl]
  have left : 0 < B*M*(b*w-a*v) := by
    calc
      0 < v*(b*(C*B-A-1)-a*M*B) + b*((A+1)*v-B*u) :=
        add_pos (mul_pos hv lower) (mul_pos hb h1)
      _ = _ := by linear_combination b*B*cong
  have right : 0 < (B+1)*M*(c*v-d*w) := by
    calc
      0 < v*(c*M*(B+1)-d*(C*(B+1)-A)) + d*((B+1)*u-A*v) :=
        add_pos (mul_pos hv upper) (mul_pos hd h2)
      _ = _ := by linear_combination -d*(B+1)*cong
  have p : 0 < b*w-a*v := pos_of_mul_pos_right left (by positivity)
  have q : 0 < c*v-d*w := pos_of_mul_pos_right right (by positivity)
  let i := b*w-a*v
  let j := c*v-d*w
  have ev : v = d*i+b*j := by
    calc
      v = (b*c-a*d)*v := by rw [det, one_mul]
      _ = _ := by dsimp [i,j]; ring
  have ew : w = c*i+a*j := by
    calc
      w = (b*c-a*d)*w := by rw [det, one_mul]
      _ = _ := by dsimp [i,j]; ring
  refine ⟨?_, i, j, p, q, ?_, ev⟩
  · calc
      b+d = d*1+b*1 := by ring
      _ ≤ d*i+b*j :=
        add_le_add (mul_le_mul_of_nonneg_left (by omega : 1 ≤ b*w-a*v) hd.le)
          (mul_le_mul_of_nonneg_left (by omega : 1 ≤ c*v-d*w) hb.le)
      _ = v := ev.symm
  · linear_combination C*ev - M*ew - cong

private lemma ratio_interval {A B P g u v : ℕ} (hp : 0 < P) (hA : 0 < A) (hB : 0 < B)
    (hx : g*u/P = A) (hy : g*v/P = B) :
    A*v < (B+1)*u ∧ B*u < (A+1)*v := by
  obtain ⟨hx1,hx2⟩ := (Nat.div_eq_iff hp).mp hx
  obtain ⟨hy1,hy2⟩ := (Nat.div_eq_iff hp).mp hy
  have hx' : g*u < (A+1)*P := by rw [Nat.add_mul, one_mul]; omega
  have hy' : g*v < (B+1)*P := by rw [Nat.add_mul, one_mul]; omega
  have left : (A*v)*g < ((B+1)*u)*g := by
    calc
      _ = A*(g*v) := by ring
      _ < A*((B+1)*P) := Nat.mul_lt_mul_of_pos_left hy' hA
      _ = (B+1)*(A*P) := by ring
      _ ≤ (B+1)*(g*u) := Nat.mul_le_mul_left _ hx1
      _ = _ := by ring
  have right : (B*u)*g < ((A+1)*v)*g := by
    calc
      _ = B*(g*u) := by ring
      _ < B*((A+1)*P) := Nat.mul_lt_mul_of_pos_left hx' hB
      _ = (A+1)*(B*P) := by ring
      _ ≤ (A+1)*(g*v) := Nat.mul_le_mul_left _ hy1
      _ = _ := by ring
  exact ⟨Nat.lt_of_mul_lt_mul_right left, Nat.lt_of_mul_lt_mul_right right⟩

private lemma certificate {A B P g u v : ℕ} (C I : ℕ) (a b c d : ℤ)
    (hp : 0 < P) (hA : 0 < A) (hB : 0 < B)
    (hx : g*u/P = A) (hy : g*v/P = B)
    (sx : g*u ≡ R B [MOD 10^18])
    (sy : g*v ≡ R A [MOD 10^18])
    (ci : I * R B ≡ C [MOD 10^18])
    (id : I * R A ≡ 1 [MOD 10^18])
    (hb : 0 < b) (hd : 0 < d) (det : b*c-a*d=1)
    (lo : 0 < b*((C:ℤ)*B-A-1)-a*10^18*B)
    (hi : 0 < c*10^18*((B:ℤ)+1)-d*((C:ℤ)*(B+1)-A)) :
    b+d ≤ (v:ℤ) ∧ ∃ i j : ℤ, 0 < i ∧ 0 < j ∧
      (u:ℤ) = ((C:ℤ)*d-10^18*c)*i+((C:ℤ)*b-10^18*a)*j ∧ (v:ℤ) = d*i+b*j := by
  have hv : 0 < v := by
    by_contra! h
    have vz : v = 0 := by omega
    simp only [vz, Nat.mul_zero, Nat.zero_div] at hy
    omega
  have cross : R B * v ≡ R A * u [MOD 10^18] := calc
    _ ≡ g*u*v [MOD 10^18] := (sx.mul_right v).symm
    _ = g*v*u := by ring
    _ ≡ _ [MOD 10^18] := sy.mul_right u
  have congr : C*v ≡ u [MOD 10^18] := calc
    _ ≡ (I*R B)*v [MOD 10^18] := (ci.mul_right v).symm
    _ = I*(R B*v) := by ring
    _ ≡ I*(R A*u) [MOD 10^18] := cross.mul_left I
    _ = (I*R A)*u := by ring
    _ ≡ 1*u [MOD 10^18] := id.mul_right u
    _ = _ := one_mul _
  obtain ⟨w,hw⟩ := Nat.modEq_iff_dvd.mp congr.symm
  obtain ⟨hl,hu⟩ := ratio_interval hp hA hB hx hy
  exact farey A B C (10^18) a b c d u v w (by exact_mod_cast hv)
    (by exact_mod_cast hB) (by norm_num) hb hd det lo hi
    (by exact_mod_cast hl) (by exact_mod_cast hu) (by exact_mod_cast hw)


private lemma full_length {z A l : ℕ} (hl : 18 ≤ l)
    (hz : z / 10^(l-18) = A) (width : (Nat.digits 10 A).length = 18) :
    (Nat.digits 10 z).length = l := by
  have hp : 0 < 10^(l-18) := by positivity
  have ha : 10^17 ≤ A := (Nat.lt_digits_length_iff (b := 10) (by decide) A).mp (by omega)
  have hb : A < 10^18 := (Nat.digits_length_le_iff (b := 10) (by decide) A).mp (by omega)
  obtain ⟨low,hi⟩ := (Nat.div_eq_iff hp).mp hz
  have small : z < (A+1)*10^(l-18) := by rw [Nat.add_mul, one_mul]; omega
  have minz : 10^(l-1) ≤ z := calc
    _ = 10^17*10^(l-18) := by rw [← pow_add]; congr 1; omega
    _ ≤ A*10^(l-18) := Nat.mul_le_mul_right _ ha
    _ ≤ _ := low
  have maxz : z < 10^l := calc
    _ < (A+1)*10^(l-18) := small
    _ ≤ 10^18*10^(l-18) := Nat.mul_le_mul_right _ hb
    _ = _ := by rw [← pow_add]; congr 1; omega
  have left := (Nat.lt_digits_length_iff (b := 10) (by decide) z).mpr minz
  have right := (Nat.digits_length_le_iff (b := 10) (by decide) z).mpr maxz
  omega

private lemma suffix (s : List ℕ) (small : ∀ t ∈ s, t < 10) (hk : 18 ≤ s.length)
    (B : ℕ) (top : Nat.ofDigits 10 s.reverse / 10^(s.length-18) = B)
    (width : (Nat.digits 10 B).length = 18) : Nat.ofDigits 10 s ≡ R B [MOD 10^18] := by
  have e := OMA.R_oeis_a401895_R1_H3_R1.ends s small 18 hk
  dsimp only at e
  have val := (Nat.div_eq_of_lt_le e.2.1 e.2.2).symm.trans top
  have eqn : (s.take 18).reverse = Nat.digits 10 B :=
    Nat.ofDigits_inj_of_len_eq (by decide : 1 < 10)
      (by rw [List.length_reverse, List.length_take_of_le hk, width])
      (fun t h => small t (List.mem_of_mem_take (List.mem_reverse.mp h)))
      (fun _ h => Nat.digits_lt_base (by decide) h) (by rwa [Nat.ofDigits_digits])
  change Nat.ofDigits 10 s ≡ Nat.ofDigits 10 (Nat.digits 10 B).reverse [MOD 10^18]
  rw [← eqn, List.reverse_reverse]
  exact e.1

private lemma word_edges {n l A B : ℕ} (hl : 18 ≤ l)
    (hx : n / 10^(l-18) = A) (hy : R n / 10^(l-18) = B)
    (wa : (Nat.digits 10 A).length = 18) (wb : (Nat.digits 10 B).length = 18) :
    n ≡ R B [MOD 10^18] ∧ R n ≡ R A [MOD 10^18] := by
  let s := Nat.digits 10 n
  have len : s.length = l := full_length hl hx wa
  have sm : ∀ t ∈ s, t < 10 := fun _ h => Nat.digits_lt_base (by decide) h
  have fwd : Nat.ofDigits 10 s = n := Nat.ofDigits_digits _ _
  have rev : Nat.ofDigits 10 s.reverse = R n := rfl
  have e1 := suffix s sm (by omega) B (by simpa only [len,rev] using hy) wb
  have e2 := suffix s.reverse (fun t h => sm t (List.mem_reverse.mp h))
    (by simpa only [List.length_reverse,len] using hl) A
    (by simpa only [List.reverse_reverse,List.length_reverse,len,fwd] using hx) wa
  exact ⟨by simpa only [fwd] using e1, by simpa only [rev] using e2⟩

private lemma normalized {x y g l : ℕ} (A B C I : ℕ) (a b c d : ℤ) (hl : 18 ≤ l)
    (pair : (x/10^(l-18),y/10^(l-18)) = (A,B)) (rev : y = R x ∨ x = R y)
    (gx : g ∣ x) (gy : g ∣ y)
    (wa : (Nat.digits 10 A).length = 18) (wb : (Nat.digits 10 B).length = 18)
    (hA : 0 < A) (hB : 0 < B) (ci : I*R B ≡ C [MOD 10^18]) (id : I*R A ≡ 1 [MOD 10^18])
    (hb : 0 < b) (hd : 0 < d) (det : b*c-a*d=1)
    (lo : 0 < b*((C:ℤ)*B-A-1)-a*10^18*B)
    (hi : 0 < c*10^18*((B:ℤ)+1)-d*((C:ℤ)*(B+1)-A)) :
    b+d ≤ ((y/g:ℕ):ℤ) ∧ ∃ i j : ℤ, 0 < i ∧ 0 < j ∧
      ((x/g:ℕ):ℤ) = ((C:ℤ)*d-10^18*c)*i+((C:ℤ)*b-10^18*a)*j ∧
      ((y/g:ℕ):ℤ) = d*i+b*j := by
  obtain ⟨hx,hy⟩ := Prod.mk.inj pair
  have edges : x ≡ R B [MOD 10^18] ∧ y ≡ R A [MOD 10^18] := by
    rcases rev with rfl | rfl
    · exact word_edges hl hx hy wa wb
    · exact (word_edges hl hy hx wb wa).symm
  have ex := Nat.mul_div_cancel' gx
  have ey := Nat.mul_div_cancel' gy
  apply certificate (P := 10^(l-18)) (g := g) C I a b c d (by positivity) hA hB
    (by rwa [ex]) (by rwa [ey]) (by simpa only [ex] using edges.1)
    (by simpa only [ey] using edges.2) ci id hb hd det lo hi

lemma factors_1 {x y g l : ℕ} (hl : 18 ≤ l)
    (pair : (x/10^(l-18),y/10^(l-18)) = (777000000000000000,858000858000858000))
    (rev : y = R x ∨ x = R y) (gx : g ∣ x) (gy : g ∣ y) :
    1963875559967439879 ≤ y/g ∧ ∃ i j : ℤ, 0 < i ∧ 0 < j ∧
      ((x/g:ℕ):ℤ) = 1668202850274423544*i+110270091640950222*j ∧ ((y/g:ℕ):ℤ) = 1842110008822306636*i+121765551145133243*j := by
  have z := normalized 777000000000000000 858000858000858000 687259791506895754 998712998712998713
    83684567292726524 121765551145133243 1266008140595984355 1842110008822306636
    hl pair rev gx gy (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨by exact_mod_cast (show (1963875559967439879:ℤ) ≤ (y/g:ℕ) from z.1), z.2⟩

lemma factors_2 {x y g l : ℕ} (hl : 18 ≤ l)
    (pair : (x/10^(l-18),y/10^(l-18)) = (777000000000777000,858000858000000000))
    (rev : y = R x ∨ x = R y) (gx : g ∣ x) (gy : g ∣ y) :
    767253556835796263 ≤ y/g ∧ ∃ i j : ℤ, 0 < i ∧ 0 < j ∧
      ((x/g:ℕ):ℤ) = 659892893313009382*i+34926940610757920*j ∧ ((y/g:ℕ):ℤ) = 728685545238221783*i+38568011597574480*j := by
  have z := normalized 777000000000777000 858000858000000000 895751791506895754 999999998712998713
    34547365483386073 38568011597574480 652721382592316292 728685545238221783
    hl pair rev gx gy (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨by exact_mod_cast (show (767253556835796263:ℤ) ≤ (y/g:ℕ) from z.1), z.2⟩

lemma factors_3 {x y g l : ℕ} (hl : 18 ≤ l)
    (pair : (x/10^(l-18),y/10^(l-18)) = (777000777000000000,858000000000858000))
    (rev : y = R x ∨ x = R y) (gx : g ∣ x) (gy : g ∣ y) :
    1096457948276763625 ≤ y/g ∧ ∃ i j : ℤ, 0 < i ∧ 0 < j ∧
      ((x/g:ℕ):ℤ) = 969269589036893792*i+23677587837254458*j ∧ ((y/g:ℕ):ℤ) = 1070312066617774448*i+26145881658989177*j := by
  have z := normalized 777000777000000000 858000000000858000 791507999998895754 998712999999998713
    20694674500114334 26145881658989177 847160563223319529 1070312066617774448
    hl pair rev gx gy (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨by exact_mod_cast (show (1096457948276763625:ℤ) ≤ (y/g:ℕ) from z.1), z.2⟩

lemma factors_4 {x y g l : ℕ} (hl : 18 ≤ l)
    (pair : (x/10^(l-18),y/10^(l-18)) = (777000777000777000,858000000000000000))
    (rev : y = R x ∨ x = R y) (gx : g ∣ x) (gy : g ∣ y) :
    535039760588221747 ≤ y/g ∧ ∃ i j : ℤ, 0 < i ∧ 0 < j ∧
      ((x/g:ℕ):ℤ) = 9110515285150806*i+475418983203611432*j ∧ ((y/g:ℕ):ℤ) = 10060250061566639*i+524979510526655108*j := by
  have z := normalized 777000777000777000 858000000000000000 999999999998895754 999999999999998713
    524979510526075401 524979510526655108 10060250061555530 10060250061566639
    hl pair rev gx gy (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨by exact_mod_cast (show (535039760588221747:ℤ) ≤ (y/g:ℕ) from z.1), z.2⟩

/-- Every even-length reversal product consisting only of sixes has large
coprime factors after dividing by the greatest common divisor. The same bound
holds after dividing by any common divisor. -/
theorem reduced_factor_bound {n l g : ℕ} (hn : 0 < n) (hl : 0 < l)
    (digits : Nat.digits 10 (n*R n) = List.replicate (2*l) 6) (gn : g ∣ n) (gr : g ∣ R n) :
    535039760588221747 ≤ max (n/g) (R n/g) := by
  have all_rows {x y : ℕ} (h : 18 ≤ l) (pair : (x/10^(l-18),y/10^(l-18)) ∈
      [(777000000000000000,858000858000858000),
      (777000000000777000,858000858000000000),
      (777000777000000000,858000000000858000),
      (777000777000777000,858000000000000000)])
      (rev : y = R x ∨ x = R y) (gx : g ∣ x) (gy : g ∣ y) : 535039760588221747 ≤ y/g := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at pair
    rcases pair with p | p | p | p
    · exact le_trans (by decide) (factors_1 h p rev gx gy).1
    · exact le_trans (by decide) (factors_2 h p rev gx gy).1
    · exact le_trans (by decide) (factors_3 h p rev gx gy).1
    · exact (factors_4 h p rev gx gy).1
  obtain ⟨long,x,y,orientation,pair⟩ :=
    OMA.R_oeis_a401895_R1_H3_R1.all_sixes n l hn hl digits
  rcases orientation with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (all_rows (by omega) pair (Or.inl rfl) gn gr).trans (le_max_right _ _)
  · exact (all_rows (by omega) pair (Or.inr rfl) gr gn).trans (le_max_left _ _)

/-- The first repeated-block branch has denominator at least 1,096,457,948,276,763,625.
Test its two positive linear forms at the unique fundamental Pell scale. -/
def H1 : Prop := ∀ (i j : ℤ) (u v g l D : ℕ), 0 < i → 0 < j →
  (u:ℤ) = 969269589036893792*i+23677587837254458*j →
  (v:ℤ) = 1070312066617774448*i+26145881658989177*j →
  u.Coprime v → 363 ≤ l → l % 297 ∈ ([0,66,165,264] : List ℕ) →
  (g*u/10^(l-18),g*v/10^(l-18)) = (777000777000000000,858000000000858000) →
  2*D = 3*u*v →
  (∃ s : Pell.Solution₁ (D:ℤ), Pell.IsFundamental s ∧ s.x = 10^l ∧ s.y = (g:ℤ)) →
  ¬ (g*v = R (g*u) ∨ g*u = R (g*v))

/-- The second repeated-block branch has denominator at least 535,039,760,588,221,747.
Test its two positive linear forms at the unique fundamental Pell scale. -/
def H2 : Prop := ∀ (i j : ℤ) (u v g l D : ℕ), 0 < i → 0 < j →
  (u:ℤ) = 9110515285150806*i+475418983203611432*j →
  (v:ℤ) = 10060250061566639*i+524979510526655108*j →
  u.Coprime v → 363 ≤ l → l % 297 ∈ ([0,66,165,264] : List ℕ) →
  (g*u/10^(l-18),g*v/10^(l-18)) = (777000777000777000,858000000000000000) →
  2*D = 3*u*v →
  (∃ s : Pell.Solution₁ (D:ℤ), Pell.IsFundamental s ∧ s.x = 10^l ∧ s.y = (g:ℤ)) →
  ¬ (g*v = R (g*u) ∨ g*u = R (g*v))

theorem main : H1 → H2 → OMA.R_oeis_a401895_R1_H3_R1.H2 := by
  intro first second l x y long residues prefixes rev product
  have x_pos : 0 < x := by
    by_contra! h
    have xz : x = 0 := by omega
    have big : 1 < (10:ℕ)^(2*l) := one_lt_pow₀ (by decide) (by omega)
    rw [xz] at product
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add] at product
    omega
  let g := x.gcd y
  let u := x/g
  let v := y/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left y x_pos
  have gx : g ∣ x := Nat.gcd_dvd_left _ _
  have gy : g ∣ y := Nat.gcd_dvd_right _ _
  have ex : g*u = x := Nat.mul_div_cancel' gx
  have ey : g*v = y := Nat.mul_div_cancel' gy
  have co : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨D, dp⟩ := common_parameter (by omega : 0 < l) gx gy (by simpa only [Nat.mul_assoc] using product)
  have deq : 2*D = 3*u*v := by
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < g^2)
    rw [← ex, ← ey, show 2*l = l*2 by omega, pow_mul] at product
    nlinarith only [dp,product]
  have zeq : ((10:ℤ)^l)^2-(D:ℤ)*(g:ℤ)^2 = 1 := by
    zify at dp
    linarith only [dp]
  let s : Pell.Solution₁ (D:ℤ) := Pell.Solution₁.mk _ _ zeq
  have fs := decimal_pell_fundamental s l (by omega) rfl (by
    change 0 < (g:ℤ)
    exact_mod_cast hg)
  have scale : ∃ t : Pell.Solution₁ (D:ℤ), Pell.IsFundamental t ∧ t.x=10^l ∧ t.y=(g:ℤ) :=
    ⟨s,fs,rfl,rfl⟩
  have rev' : g*v = R (g*u) ∨ g*u = R (g*v) := by simpa only [ex,ey] using rev
  simp only [List.mem_cons, List.not_mem_nil, or_false] at prefixes
  rcases prefixes with p | p
  · obtain ⟨i,j,hi,hj,hu,hv⟩ := (factors_3 (by omega) p rev gx gy).2
    exact first i j u v g l D hi hj hu hv co long residues
      (by simpa only [ex,ey] using p) deq scale rev'
  · obtain ⟨i,j,hi,hj,hu,hv⟩ := (factors_4 (by omega) p rev gx gy).2
    exact second i j u v g l D hi hj hu hv co long residues
      (by simpa only [ex,ey] using p) deq scale rev'

end OMA.R_oeis_a401895_R1_H3_R1_H2_R1
