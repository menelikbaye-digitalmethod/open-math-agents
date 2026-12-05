import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H2_R2
import Mathlib

/-!
# Binary exponent `2 mod 4`: multiplicity bound for the prime factors of `a / 2`

Write `a = 2 * m` with `m` odd. Using the additive occurrence rules `W`,
`mass W n = 2 ^ (W 2 n) * 3 ^ (W 3 n)` satisfies `n ≤ mass W n` and
`mass W ((2 ^ a + 1) * (3 ^ e + 1)) < 2 * (2 ^ a + 1) * (3 ^ e + 1)`.
Thus every divisor `g` of `2 ^ a + 1` has `mass W g < 2 * g`.

For any layer `(2 ^ b + 1) * g = 2 ^ (b * u) + 1` with `6 ≤ b`, `b % 3 = 2`,
and `Odd u`, `2 ≤ u`, `b + 1` is divisible by `3` and greater than `3`, hence
composite. A Mersenne-tail estimate excludes `W 3 g = 0`, so each such step
consumes at least one unit of ternary weight `W 3`.

Also `9 ∤ m` since otherwise `5 * 37 ∣ 2 ^ 18 + 1 ∣ 2 ^ a + 1` forces
`W 5 (2 ^ a + 1) ≥ 2`, contradicting `W 5 (2 ^ a + 1) + W 5 (3 ^ e + 1) ≤ 1`.
Packing the prime factors of `m` coprime to `3` into blocks congruent to `1 mod 3`
(of length `1` or `2`, with at most one leftover prime `2 mod 3`) and starting from
`W 3 5 = 1` gives `m.primeFactorsList.length ≤ 3 * W 3 (2 ^ a + 1)`.
-/

namespace Mod4TwoTailBounds
open Finset

theorem sum_excess_product (L : Finset ℕ) (w : ℕ → ℚ)
    (hw : ∀ q ∈ L, 1 ≤ w q) :
    (1 - ∑ q ∈ L, (w q - 1)) * (∏ q ∈ L, w q) ≤ 1 := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | @insert q L hq ih =>
    have hq1 := hw q (Finset.mem_insert_self q L)
    have hL (j) (hj : j ∈ L) := hw j (Finset.mem_insert_of_mem hj)
    have hS : 0 ≤ ∑ j ∈ L, (w j - 1) := Finset.sum_nonneg (fun j hj => sub_nonneg.mpr (hL j hj))
    have hP : 0 ≤ ∏ j ∈ L, w j := Finset.prod_nonneg (fun j hj => le_trans zero_le_one (hL j hj))
    have hD := mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1)
       (add_nonneg (sub_nonneg.mpr hq1) hS)) hP
    rw [Finset.sum_insert hq, Finset.prod_insert hq]
    nlinarith only [ih hL, hD]

theorem gap_of_prod {L : Finset ℕ} {w : ℕ → ℚ} {x : ℚ}
    (hw : ∀ q ∈ L, 1 ≤ w q) (hx : 0 ≤ x)
    (h : 1 ≤ x * (∏ q ∈ L, w q)) : 1 - x ≤ ∑ q ∈ L, (w q - 1) := by
  let S : ℚ := ∑ q ∈ L, (w q - 1)
  let Z : ℚ := ∏ q ∈ L, w q
  change 1 - x ≤ S
  by_cases big : 1 ≤ S
  · linarith
  have hs : 0 ≤ 1 - S := by linarith
  have hz : (1 - S) * Z ≤ 1 := sum_excess_product L w hw
  have z : 1 - S ≤ x := calc
    1 - S = (1 - S) * 1 := (mul_one _).symm
    _ ≤ (1 - S) * (x * Z) := mul_le_mul_of_nonneg_left h hs
    _ = x * ((1 - S) * Z) := by ring
    _ ≤ x * 1 := mul_le_mul_of_nonneg_left hz hx
    _ = x := mul_one _
  linarith

set_option maxHeartbeats 1200000 in
private theorem sum_fourfold (f : ℕ → ℚ) : ∀ (n : ℕ) (T : Finset ℕ) (x : ℚ),
    T.card = n → 0 < x → (∀ q ∈ T, x ≤ f q) →
    (∀ q ∈ T, ∀ r ∈ T, q < r → 4 * f q ≤ f r) →
    (∑ q ∈ T, 2 / f q) ≤ 8 / (3 * x) := by
  classical
  intro n
  induction n with
  | zero =>
    intro T x card hx _ _
    rw [Finset.card_eq_zero.mp card, Finset.sum_empty]
    positivity
  | succ n ih =>
    intro T x card hx lo step
    have ne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hq, small⟩ : ∃ q ∈ T, ∀ r ∈ T, q ≤ r :=
      ⟨T.min' ne, Finset.min'_mem T ne, fun r hr => Finset.min'_le T r hr⟩
    have fq : 0 < f q := hx.trans_le (lo q hq)
    have rest := ih (T.erase q) (4 * f q)
      (by rw [Finset.card_erase_of_mem hq, card]; rfl) (by positivity)
      (fun r hr => step q hq r (Finset.mem_of_mem_erase hr)
        (lt_of_le_of_ne (small r (Finset.mem_of_mem_erase hr))
          (Finset.ne_of_mem_erase hr).symm))
      (fun y hy z hz => step y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz))
    rw [← Finset.add_sum_erase T _ hq]
    calc
      2 / f q + (∑ r ∈ T.erase q, 2 / f r) ≤ 2 / f q + 8 / (3 * (4 * f q)) := add_le_add_right rest _
      _ = 8 / (3 * f q) := by field_simp [ne_of_gt fq]; ring
      _ ≤ 8 / (3 * x) := by
        rw [div_le_div_iff₀ (by positivity : 0 < 3 * f q) (by positivity : 0 < 3 * x)]
        linarith [lo q hq]

theorem mersenne_excess_sum {M : Finset ℕ} {e : ℕ} (he : 2 ≤ e)
    (hm : ∀ p ∈ M, ∃ k : ℕ, e ≤ k ∧ k % 2 = 1 ∧ p + 1 = 2 ^ k) :
    (∑ p ∈ M, 2 / ((p : ℚ) - 1)) ≤ 8 / (3 * ((2 : ℚ) ^ e - 2)) := by
  have cap : 4 ≤ (2 : ℕ) ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) he
  have cap' : (4 : ℚ) ≤ (2 : ℚ) ^ e := by exact_mod_cast cap
  refine sum_fourfold (fun p : ℕ => (p : ℚ) - 1) M.card M ((2 : ℚ) ^ e - 2) rfl (by linarith) ?_ ?_
  · intro p hp
    obtain ⟨k, hk, _, eq⟩ := hm p hp
    have h : (2 : ℕ) ^ e ≤ p + 1 := by rw [eq]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have h' : (2 : ℚ) ^ e ≤ (p : ℚ) + 1 := by exact_mod_cast h
    linarith
  · intro p hp r hr pr
    obtain ⟨k, _, hk, eq⟩ := hm p hp
    obtain ⟨j, _, hj, er⟩ := hm r hr
    have lt : k < j := by
      by_contra! kj
      have zz := Nat.pow_le_pow_right (by decide : 0 < 2) kj
      omega
    have kj : k + 2 ≤ j := by omega
    have jump : (4 : ℕ) * (p + 1) ≤ r + 1 := calc
      4 * (p + 1) = (2 : ℕ) ^ (k + 2) := by rw [eq, pow_add]; ring
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) kj
      _ = r + 1 := er.symm
    have z : (4 : ℚ) * ((p : ℚ) + 1) ≤ (r : ℚ) + 1 := by exact_mod_cast jump
    linarith

end Mod4TwoTailBounds

namespace Mod4TwoTail
open Finset Mod4TwoTailBounds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem no_zero_complement {T G Y : ℕ} {P : Finset ℕ}
    (large : 6 ≤ T) (composite : ¬ (T + 1).Prime)
    (big : 2 ^ T ≤ Y) (factor : (2 ^ T + 1) * G = 2 ^ T * Y + 1)
    (pr : ∀ q ∈ P, q.Prime ∧ 3 < q) (power : ∃ v : ℕ, Y = 2 ^ v)
    (balance : G * (∏ q ∈ P, (q + 1)) = Y * (∏ q ∈ P, q)) : False := by
  let Z : ℕ := 2 ^ T
  change (Z + 1) * G = Z * Y + 1 at factor
  change Z ≤ Y at big
  have z4 : 4 ≤ Z := (by decide : 4 ≤ 2 ^ 6).trans (Nat.pow_le_pow_right (by decide) large)
  have yp : 0 < Y := by omega
  have gy : G ≤ Y := by nlinarith only [factor, big, z4]
  have zy : Z * (Y - G) < G := by
    have diff : Y - G + G = Y := Nat.sub_add_cancel gy
    nlinarith only [factor, congrArg (Z * ·) diff]
  have floorP (q) (hq : q ∈ P) : Z < q := by
    have product : 0 < ∏ p ∈ P.erase q, p := prod_pos (fun p hp => (pr p (mem_of_mem_erase hp)).1.pos)
    have inc : (∏ p ∈ P.erase q, p) ≤ ∏ p ∈ P.erase q, (p + 1) := prod_le_prod' (fun _ _ => Nat.le_succ _)
    have eq := balance
    rw [← mul_prod_erase P (fun p => p + 1) hq, ← mul_prod_erase P (fun p => p) hq] at eq
    have qineq : (G * (q + 1)) * (∏ p ∈ P.erase q, p) ≤ (Y * q) * (∏ p ∈ P.erase q, p) := by
      have step := Nat.mul_le_mul_left (G * (q + 1)) inc
      simpa only [mul_assoc] using step.trans_eq (by simpa only [mul_assoc] using eq)
    have qb := Nat.le_of_mul_le_mul_right qineq product
    by_contra! no
    have d : Y - G + G = Y := Nat.sub_add_cancel gy
    nlinarith only [zy, qb, congrArg (· * q) d, Nat.mul_le_mul_right (Y - G) no]
  have pp (q) (hq : q ∈ P) : q.Prime ∧ q ≠ 2 := ⟨(pr q hq).1, by have := (pr q hq).2; omega⟩
  have only2 (q : ℕ) (pq : q.Prime) (d : q ∣ Y) : q ∈ ({2} : Finset ℕ) := by
    obtain ⟨v, hv⟩ := power
    rw [hv] at d
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow d))
  have twice : (2 ^ 0 + 1) * G * (∏ p ∈ P, (p + 1)) = 2 ^ (0 + 1) * Y * (∏ p ∈ P, p) := by
    simpa [mul_assoc] using congrArg (fun t : ℕ => 2 * t) balance
  let W := fun q : ℕ => ((q : ℚ) + 1) / ((q : ℚ) - 1)
  obtain ⟨L, sub, leaf, low⟩ := master_gen (m := 0) pp only2 yp twice W
    (fun q h => ⟨one_add_le_B (pr q h).1.two_le, le_rfl⟩) (fun _ _ _ _ _ _ bad => (bad rfl).elim)
  have allM (q) (hq : q ∈ L) : ∃ k : ℕ, T + 2 ≤ k ∧ k % 2 = 1 ∧ q + 1 = 2 ^ k := by
    have fac (p : ℕ) (hp : p.Prime) (d : p ∣ q + 1) : p = 2 := by
      by_contra no
      exact no (mem_singleton.mp (leaf q hq p hp no d))
    let k := (q + 1).primeFactorsList.length
    have eq : q + 1 = 2 ^ k := Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero q) (fun hp hd => fac _ hp hd)
    have qprime := (pr q (sub hq)).1
    have qbig := (pr q (sub hq)).2
    have pk := (Nat.prime_of_pow_sub_one_prime (a := 2) (n := k)
      (by intro e; rw [e] at eq; norm_num at eq; omega) (by convert qprime using 1; omega)).2
    have kodd := pk.mod_two_eq_one_iff_ne_two.mpr (by intro e; rw [e] at eq; norm_num at eq; omega)
    have kt : T < k := by
      by_contra! no
      have le := Nat.pow_le_pow_right (by decide : 0 < 2) no
      have lt := floorP q (sub hq)
      change 2 ^ T < q at lt; omega
    have ne : k ≠ T + 1 := fun e => composite (e ▸ pk)
    exact ⟨k, by omega, kodd, eq⟩
  have tail := mersenne_excess_sum (by omega : 2 ≤ T + 2) allM
  have wt (q) (hq : q ∈ L) : 1 ≤ W q := by
    have := one_add_le_B (pr q (sub hq)).1.two_le
    dsimp [W]; linarith [show 0 ≤ 1 / (q : ℚ) by positivity]
  have rhs : 1 ≤ ((G : ℚ) / Y) * (∏ q ∈ L, W q) := by norm_num at low; linarith only [low]
  have gap := gap_of_prod wt (show (0 : ℚ) ≤ (G : ℚ) / Y by positivity) rhs
  have mass : (∑ q ∈ L, (W q - 1)) = ∑ q ∈ L, 2 / ((q : ℚ) - 1) := by
    apply sum_congr rfl; intro q hq
    have gt : (3 : ℚ) < q := by exact_mod_cast (pr q (sub hq)).2
    dsimp [W]; field_simp [show (q : ℚ) - 1 ≠ 0 by linarith]; ring
  rw [mass] at gap
  have zp : (0 : ℚ) < Z := by exact_mod_cast (show 0 < Z by omega)
  have lower : (4 : ℚ) ≤ Z := by exact_mod_cast z4
  have yy : (0 : ℚ) < Y := by exact_mod_cast yp
  have yz : (Z : ℚ) ≤ Y := by exact_mod_cast big
  have eqQ : ((Z : ℚ) + 1) * G = Z * Y + 1 := by exact_mod_cast factor
  have z8 : (8 : ℚ) ≤ Z := by exact_mod_cast ((by decide : 8 ≤ (2 : ℕ) ^ 6).trans (Nat.pow_le_pow_right (by decide) large))
  have identity : 1 - (G : ℚ) / Y = (Y - 1) / (((Z : ℚ) + 1) * Y) := by
    field_simp [ne_of_gt yy, show (Z : ℚ) + 1 ≠ 0 by linarith]; nlinarith only [eqQ]
  have strong : 3 / (4 * (Z : ℚ)) < 1 - (G : ℚ) / Y := by
    rw [identity, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr yz) (show 0 ≤ (Z : ℚ) - 3 by linarith),
      mul_nonneg (sub_nonneg.mpr z8) (le_of_lt zp), zp]
  have denom : 0 < 3 * (4 * (Z : ℚ) - 2) := by linarith
  have weak : (8 : ℚ) / (3 * (4 * (Z : ℚ) - 2)) < 3 / (4 * (Z : ℚ)) := by
    rw [div_lt_div_iff₀ denom (by positivity)]; linarith
  have zpwr : (2 : ℚ) ^ (T + 2) = 4 * (Z : ℚ) := by dsimp [Z]; push_cast; rw [pow_add]; ring
  rw [zpwr] at tail
  linarith only [gap, tail, strong, weak]

end Mod4TwoTail

namespace Mod4TwoForest

structure Rules (W : ℕ → ℕ → ℕ) : Prop where
  mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y
  two : ∀ b, W b 2 = if b = 2 then 1 else 0
  three : ∀ b, W b 3 = if b = 3 then 1 else 0
  shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0

private def grade (x : ℕ) := if x.Prime then 2 * x - 1 else x

theorem occurrence_list {W : ℕ → ℕ → ℕ} (h : Rules W) (n : ℕ) (hn : 0 < n) :
    ∃ L : List ℕ, (∀ p ∈ L, p.Prime ∧ 5 ≤ p) ∧
      (∀ p, p.Prime → 5 ≤ p → L.count p = W p n) ∧
      n * (L.map (· + 1)).prod = 2 ^ (W 2 n) * 3 ^ (W 3 n) * L.prod := by
  induction n using (measure grade).wf.induction with
  | h n ih =>
    have unit (b : ℕ) : W b 1 = 0 := by
      have H := h.mult b 1 1 (by decide) (by decide)
      simp at H; omega
    by_cases heq : n = 1
    · subst n; exact ⟨[], by simp, by simp [unit], by simp [unit]⟩
    by_cases htwo : n = 2
    · subst n
      refine ⟨[], by simp, ?_, by simp [h.two]⟩
      intro p _ hp
      simp [h.two, show p ≠ 2 by omega]
    by_cases hthree : n = 3
    · subst n
      refine ⟨[], by simp, ?_, by simp [h.three]⟩
      intro p _ hp
      simp [h.three, show p ≠ 3 by omega]
    by_cases hp : n.Prime
    · have big : 5 ≤ n := by
        have h4 : n ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
        omega
      have odd := hp.odd_of_ne_two htwo
      have notp : ¬ (n + 1).Prime := by
        apply Nat.not_prime_of_dvd_of_lt (show 2 ∣ n + 1 by obtain ⟨r, hr⟩ := odd; omega) (by decide) (by omega)
      have small : grade (n + 1) < grade n := by simp only [grade, notp, hp, if_false, if_true]; omega
      obtain ⟨L, pr, cnt, bal⟩ := ih (n + 1) small (by omega)
      refine ⟨n :: L, ?_, ?_, ?_⟩
      · simpa [hp, big] using pr
      · intro p pp pb
        rw [h.shift p n hp big, List.count_cons, cnt p pp pb]
        by_cases eq : p = n
        · subst p; simp
        · simp [eq, Ne.symm eq]
      · simp only [List.map_cons, List.prod_cons, h.shift 2 n hp big, h.shift 3 n hp big,
          show (2 : ℕ) ≠ n by omega, show (3 : ℕ) ≠ n by omega, if_false, add_zero]
        linear_combination n * bal
    · obtain ⟨a, b, han, hbn, hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hp
      have ha : 2 ≤ a := by by_contra! H; interval_cases a <;> simp_all
      have hb : 2 ≤ b := by by_contra! H; interval_cases b <;> simp_all
      have ga : grade a < grade n := by
        have bound := Nat.mul_le_mul_left a hb
        unfold grade; rw [if_neg hp]; split <;> omega
      have gb : grade b < grade n := by
        have bound := Nat.mul_le_mul_right b ha
        unfold grade; rw [if_neg hp]; split <;> omega
      obtain ⟨A, apr, ac, ab⟩ := ih a ga (by omega)
      obtain ⟨B, bpr, bc, bb⟩ := ih b gb (by omega)
      subst n
      refine ⟨A ++ B, ?_, ?_, ?_⟩
      · intro p hp
        exact (List.mem_append.mp hp).elim (apr p) (bpr p)
      · intro p pp pb
        rw [List.count_append, ac p pp pb, bc p pp pb, h.mult p a b (by omega) (by omega)]
      · simp only [List.map_append, List.prod_append, h.mult _ a b (by omega) (by omega), pow_add]
        calc
          _ = (a * (A.map (· + 1)).prod) * (b * (B.map (· + 1)).prod) := by ring
          _ = _ := by rw [ab, bb]; ring

def mass (W : ℕ → ℕ → ℕ) (n : ℕ) := 2 ^ (W 2 n) * 3 ^ (W 3 n)

theorem mass_ge {W} (h : Rules W) {n : ℕ} (hn : 0 < n) : n ≤ mass W n := by
  obtain ⟨L, hL, _, bal⟩ := occurrence_list h n hn
  have pos : 0 < L.prod := List.prod_pos (fun p hp => (hL p hp).1.pos)
  have shift (T : List ℕ) : T.prod ≤ (T.map (· + 1)).prod := by
    induction T with
    | nil => simp
    | cons p tail ih => simpa using Nat.mul_le_mul (Nat.le_succ p) ih
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left n (shift L)).trans_eq bal) pos

theorem mass_mul {W} (h : Rules W) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    mass W (m * n) = mass W m * mass W n := by
  simp only [mass, h.mult _ _ _ hm hn, pow_add]; ring

theorem weight_mono {W} (h : Rules W) {m n : ℕ} (b : ℕ) (hn : n ≠ 0) (hd : m ∣ n) : W b m ≤ W b n := by
  obtain ⟨r, rfl⟩ := hd
  have hm : m ≠ 0 := fun v => hn (by simp [v])
  have hr : r ≠ 0 := fun v => hn (by simp [v])
  rw [h.mult b _ _ hm hr]; omega

theorem local_deficiency {W} (h : Rules W) {m n : ℕ} (hn : n ≠ 0) (hd : m ∣ n)
    (below : mass W n < 2 * n) : mass W m < 2 * m := by
  obtain ⟨r, rfl⟩ := hd
  have hm : m ≠ 0 := fun v => hn (by simp [v])
  have hr : r ≠ 0 := fun v => hn (by simp [v])
  rw [mass_mul h hm hr] at below
  exact Nat.lt_of_mul_lt_mul_right ((Nat.mul_le_mul_left (mass W m) (mass_ge h hr.bot_lt)).trans_lt
    (by simpa only [Nat.mul_assoc] using below))

theorem nonzero_layer {W} (h : Rules W) {m d k g : ℕ} (hm : 0 < m) (hg : g ∣ m)
    (big : 6 ≤ d) (less : d ≤ k) (composite : ¬ (d + 1).Prime)
    (eqn : (2 ^ d + 1) * g = 2 ^ d * 2 ^ k + 1)
    (below : mass W m < 2 * m) (simple : ∀ p, p.Prime → 5 ≤ p → W p m ≤ 1) :
    1 ≤ W 3 g := by
  by_contra! bad
  have hzero : W 3 g = 0 := by omega
  have pg : 0 < g := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at eqn
    omega
  have lower := mass_ge h pg
  have upper := local_deficiency h hm.ne' hg below
  simp only [mass, hzero, pow_zero, mul_one] at lower upper
  have pp : 1 < 2 ^ d := one_lt_pow₀ (by decide) (by omega)
  have gy : g ≤ 2 ^ k := by nlinarith only [eqn, pp]
  have yg : 2 ^ k < 2 * g := by nlinarith only [eqn, pp, pg]
  have same : W 2 g = k := by
    rcases lt_trichotomy (W 2 g) k with hl | eq | hl
    · have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show W 2 g + 1 ≤ k by omega)
      rw [pow_succ] at p; omega
    · exact eq
    · have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show k + 1 ≤ W 2 g by omega)
      rw [pow_succ] at p; omega
  obtain ⟨L, hL, cnt, bal⟩ := occurrence_list h g pg
  have nd : L.Nodup := List.nodup_iff_count_le_one.mpr (fun p => by
    by_cases hp : p ∈ L
    · obtain ⟨pr, p5⟩ := hL p hp
      rw [cnt p pr p5]
      exact (weight_mono h p hm.ne' hg).trans (simple p pr p5)
    · simp [List.count_eq_zero_of_not_mem hp])
  apply Mod4TwoTail.no_zero_complement (P := L.toFinset) big composite
    (Nat.pow_le_pow_right (by decide) less) eqn (fun q hq => by
      obtain ⟨qr, qs⟩ := hL q (List.mem_toFinset.mp hq); exact ⟨qr, by omega⟩) ⟨k, rfl⟩
  rw [List.prod_toFinset _ nd, List.prod_toFinset _ nd]
  simpa [same, hzero] using bal

private lemma binary_dvd (b u : ℕ) (hu : Odd u) : 2 ^ b + 1 ∣ 2 ^ (b * u) + 1 := by
  simpa only [pow_mul, one_pow] using hu.nat_add_dvd_pow_add_pow (2 ^ b) 1

private lemma list_odd (L : List ℕ) (h : ∀ v ∈ L, Odd v) : Odd L.prod := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    exact (h p (by simp)).mul (ih fun q hq => h q (by simp [hq]))

theorem step_three {W} (h : Rules W) {M b u : ℕ} (hm : 0 < M)
    (below : mass W M < 2 * M) (simple : ∀ p, p.Prime → 5 ≤ p → W p M ≤ 1)
    (hb : 6 ≤ b) (hb3 : b % 3 = 2) (hu : Odd u) (hu2 : 2 ≤ u)
    (contains : 2 ^ (b * u) + 1 ∣ M) :
    W 3 (2 ^ b + 1) + 1 ≤ W 3 (2 ^ (b * u) + 1) := by
  obtain ⟨g, eqn⟩ := binary_dvd b u hu
  have hm3 : 3 ∣ b + 1 := by omega
  have comp := Nat.not_prime_of_dvd_of_lt hm3 (by decide) (by omega)
  let k := b * (u - 1)
  have hu1 : u - 1 + 1 = u := by omega
  have bk : b + k = b * u := by dsimp [k]; nlinarith only [congrArg (b * ·) hu1]
  have b_le_k : b ≤ k := by
    dsimp [k]
    exact (by simpa using Nat.mul_le_mul_left b (show 1 ≤ u - 1 by omega))
  have sub : g ∣ M := (show g ∣ 2 ^ (b * u) + 1 by rw [eqn]; exact dvd_mul_left _ _).trans contains
  have layer := nonzero_layer h hm sub hb b_le_k comp
    (by rw [← pow_add, bk, eqn]) below simple
  have gpos : g ≠ 0 := fun eq => hm.ne' (by simpa [eq] using sub)
  rw [eqn, h.mult _ _ _ (by positivity) gpos]
  omega

theorem block_chain {W} (h : Rules W) {M : ℕ} (hm : 0 < M)
    (below : mass W M < 2 * M) (simple : ∀ p, p.Prime → 5 ≤ p → W p M ≤ 1)
    (B : List ℕ) (good : ∀ v ∈ B, 3 ≤ v ∧ Odd v ∧ v % 3 = 1)
    (b : ℕ) (hb : 6 ≤ b) (hb3 : b % 3 = 2) (contains : 2 ^ (b * B.prod) + 1 ∣ M) :
    W 3 (2 ^ b + 1) + B.length ≤ W 3 (2 ^ (b * B.prod) + 1) := by
  induction B generalizing b with
  | nil => simp
  | cons v tail ih =>
    obtain ⟨v3, vo, vmod⟩ := good v (by simp)
    have old (q : ℕ) (hq : q ∈ tail) := good q (by simp [hq])
    have mult : (b * v) % 3 = 2 := by rw [Nat.mul_mod, hb3, vmod]
    have eq : b * (v :: tail).prod = (b * v) * tail.prod := by simp [Nat.mul_assoc]
    rw [eq] at contains ⊢
    have prev := (binary_dvd (b * v) tail.prod (list_odd tail fun q hq => (old q hq).2.1)).trans contains
    have step := step_three h hm below simple hb hb3 vo (by omega) prev
    have delayed := ih old (b * v) (by nlinarith) mult contains
    simp only [List.length_cons]; omega

private def eligible (p : ℕ) := 5 ≤ p ∧ Odd p ∧ p % 3 ≠ 0
private def unitBlock (b : ℕ) := 3 ≤ b ∧ Odd b ∧ b % 3 = 1

private theorem pack (L : List ℕ) (hL : ∀ p ∈ L, eligible p) :
    ∃ B R : List ℕ, (∀ u ∈ B, unitBlock u) ∧ (∀ p ∈ R, eligible p ∧ p % 3 = 2) ∧ R.length ≤ 1 ∧
      L.length ≤ 2 * B.length + R.length ∧ B.prod * R.prod = L.prod := by
  induction L with
  | nil => exact ⟨[], [], by simp, by simp, by simp, by simp, by simp⟩
  | cons z tail ih =>
    have hz := hL z (by simp)
    obtain ⟨B, R, hB, hR, rl, bound, prod⟩ := ih (fun p hp => hL p (by simp [hp]))
    by_cases hz1 : z % 3 = 1
    · refine ⟨z :: B, R, ?_, hR, rl, ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | h
        · exact ⟨by have := hz.1; omega, hz.2.1, hz1⟩
        · exact hB u h
      · simp only [List.length_cons] at bound ⊢; omega
      · simp only [List.prod_cons]; linear_combination z * prod
    · have hz2 : z % 3 = 2 := by have := hz.2.2; omega
      cases R with
      | nil =>
        refine ⟨B, [z], hB, ?_, by simp, ?_, ?_⟩
        · intro p hp
          rcases List.mem_singleton.mp hp with rfl
          exact ⟨hz, hz2⟩
        · simp only [List.length_cons, List.length_nil] at bound ⊢; omega
        · simp only [List.prod_cons, List.prod_nil, mul_one] at prod ⊢
          linear_combination z * prod
      | cons w ws =>
        have hws : ws = [] := by
          cases ws with
          | nil => rfl
          | cons _ _ => simp at rl
        subst hws
        obtain ⟨hw, hw2⟩ := hR w (by simp)
        refine ⟨(z * w) :: B, [], ?_, by simp, by simp, ?_, ?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | h
          · refine ⟨by nlinarith [hz.1, hw.1], hz.2.1.mul hw.2.1, ?_⟩
            rw [Nat.mul_mod, hz2, hw2]
          · exact hB u h
        · simp only [List.length_cons, List.length_nil] at bound ⊢; omega
        · simp only [List.prod_cons, List.prod_nil, mul_one] at prod ⊢
          linear_combination z * prod

private lemma seed5 {W} (h : Rules W) : W 3 5 = 1 := by
  rw [h.shift 3 5 (by decide) (by decide)]
  change W 3 (2 * 3) + 0 = 1
  rw [h.mult 3 2 3 (by decide) (by decide), h.two, h.three]
  decide

private lemma five_in_five {W} (h : Rules W) : 1 ≤ W 5 5 := by
  have h5 := h.shift 5 5 (by decide) (by decide)
  simp at h5
  omega

private lemma five_in_37 {W} (h : Rules W) : 1 ≤ W 5 37 := by
  have h37 := h.shift 5 37 (by decide) (by decide)
  have h19 := h.shift 5 19 (by decide) (by decide)
  have h38 : W 5 38 = W 5 2 + W 5 19 := by
    change W 5 (2 * 19) = _
    exact h.mult 5 2 19 (by decide) (by decide)
  have h20 : W 5 20 = W 5 4 + W 5 5 := by
    change W 5 (4 * 5) = _
    exact h.mult 5 4 5 (by decide) (by decide)
  have h5 := five_in_five h
  simp at h37 h19
  omega

private lemma not_nine_dvd {W} (h : Rules W) {a e : ℕ} (ha : a % 4 = 2)
    (simple : ∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) :
    ¬ 9 ∣ a / 2 := by
  rintro ⟨q, hq⟩
  have hodd_m : Odd (a / 2) := Nat.odd_iff.mpr (by omega)
  have hq_odd : Odd q := (Nat.odd_mul.mp (hq ▸ hodd_m)).2
  have ha18 : a = 18 * q := by omega
  have hd18 : 2 ^ 18 + 1 ∣ 2 ^ a + 1 := ha18 ▸ binary_dvd 18 q hq_odd
  have hd185 : 5 * 37 ∣ 2 ^ a + 1 := (by decide : 5 * 37 ∣ 2 ^ 18 + 1).trans hd18
  have hw185 : W 5 (5 * 37) ≤ W 5 (2 ^ a + 1) := weight_mono h 5 (by positivity) hd185
  rw [h.mult 5 5 37 (by decide) (by decide)] at hw185
  have h5 := five_in_five h
  have h37 := five_in_37 h
  have hlim := simple 5 (by decide) (by decide)
  omega

set_option maxHeartbeats 800000 in
theorem binary_multiplicity {W} (h : Rules W) {a e : ℕ} (ha : a % 4 = 2)
    (twos : W 2 (2 ^ a + 1) + W 2 (3 ^ e + 1) = a + 1)
    (threes : W 3 (2 ^ a + 1) + W 3 (3 ^ e + 1) = e)
    (simple : ∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) :
    (a / 2).primeFactorsList.length ≤ 3 * W 3 (2 ^ a + 1) := by
  let M := (2 ^ a + 1) * (3 ^ e + 1)
  have hm : 0 < M := by dsimp [M]; positivity
  have bin : 2 ^ a + 1 ∣ M := dvd_mul_right _ _
  have sep (p : ℕ) (hp : p.Prime) (hb : 5 ≤ p) : W p M ≤ 1 := by
    simpa only [M, h.mult _ _ _ (by positivity : 2 ^ a + 1 ≠ 0) (by positivity : 3 ^ e + 1 ≠ 0)] using simple p hp hb
  have below : mass W M < 2 * M := by
    simp only [mass, M, h.mult _ _ _ (by positivity : 2 ^ a + 1 ≠ 0) (by positivity : 3 ^ e + 1 ≠ 0), twos, threes, pow_succ]
    nlinarith only [show 0 < 2 ^ a by positivity, show 0 < 3 ^ e by positivity]
  let m := a / 2
  have am : 2 * m = a := by dsimp [m]; omega
  have mo : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have mp : 0 < m := mo.pos
  have hnot9 : ¬ 9 ∣ m := not_nine_dvd h ha simple
  -- Split off at most one factor of 3 from m.
  have hsplit : ∃ c3 m' : ℕ, c3 ≤ 1 ∧ Odd m' ∧ ¬ 3 ∣ m' ∧ m = 3 ^ c3 * m' ∧
      m.primeFactorsList.length = c3 + m'.primeFactorsList.length := by
    by_cases h3 : 3 ∣ m
    · obtain ⟨m', hm'⟩ := h3
      have hm'_odd : Odd m' := (Nat.odd_mul.mp (hm' ▸ mo)).2
      have hm'_n3 : ¬ 3 ∣ m' := fun ⟨t, ht⟩ => hnot9 ⟨t, by rw [hm', ht]; ring⟩
      refine ⟨1, m', le_rfl, hm'_odd, hm'_n3, by simpa using hm', ?_⟩
      have hperm := Nat.perm_primeFactorsList_mul (by decide : (3 : ℕ) ≠ 0) hm'_odd.pos.ne'
      have hlen := hperm.length_eq
      rw [List.length_append, Nat.primeFactorsList_prime Nat.prime_three, List.length_singleton] at hlen
      rw [hm', hlen]
    · exact ⟨0, m, Nat.zero_le 1, mo, h3, by simp, by simp⟩
  obtain ⟨c3, m', hc3, hm'o, hm'n3, hm_eq, hlen_eq⟩ := hsplit
  let L' := m'.primeFactorsList
  have lprod : L'.prod = m' := Nat.prod_primeFactorsList hm'o.pos.ne'
  have el (p : ℕ) (hp : p ∈ L') : eligible p := by
    have pr := Nat.prime_of_mem_primeFactorsList hp
    have d := Nat.dvd_of_mem_primeFactorsList hp
    have pne2 : p ≠ 2 := fun eq => hm'o.not_two_dvd_nat (eq ▸ d)
    have pne3 : p ≠ 3 := fun eq => hm'n3 (eq ▸ d)
    have htwo := pr.two_le
    have h4 : p ≠ 4 := fun eq => (by decide : ¬ Nat.Prime 4) (eq ▸ pr)
    refine ⟨by omega, pr.odd_of_ne_two pne2, fun eq => hm'n3 ((Nat.dvd_of_mod_eq_zero eq).trans d)⟩
  obtain ⟨B, R, good, remGood, rl, len, prod⟩ := pack L' el
  have m'prod : B.prod * R.prod = m' := prod.trans lprod
  have bo : Odd B.prod := list_odd B (fun u hu => (good u hu).2.1)
  have ro : Odd R.prod := list_odd R (fun u hu => (remGood u hu).1.2.1)
  let Q := 3 ^ c3 * R.prod
  have qo : Odd Q := ((by decide : Odd (3 : ℕ)).pow).mul ro
  have all : (2 * B.prod) * Q = a := by
    dsimp [Q]
    calc
      (2 * B.prod) * (3 ^ c3 * R.prod) = 2 * (3 ^ c3 * (B.prod * R.prod)) := by ring
      _ = 2 * (3 ^ c3 * m') := by rw [m'prod]
      _ = 2 * m := by rw [hm_eq]
      _ = a := am
  have start5 : 1 ≤ W 3 (2 ^ a + 1) := by
    have hd5 : 5 ∣ 2 ^ a + 1 := am ▸ binary_dvd 2 m mo
    have mono := weight_mono h 3 (by positivity : 2 ^ a + 1 ≠ 0) hd5
    rw [seed5 h] at mono
    exact mono
  change m.primeFactorsList.length ≤ 3 * W 3 (2 ^ a + 1)
  rw [hlen_eq]
  cases B with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at len
    change c3 + L'.length ≤ 3 * W 3 (2 ^ a + 1)
    omega
  | cons u us =>
    obtain ⟨u3, uo, umod⟩ := good u (by simp)
    have usg (v : ℕ) (hv : v ∈ us) := good v (by simp [hv])
    have eq : 2 * (u :: us).prod = (2 * u) * us.prod := by simp [Nat.mul_assoc]
    have initialDvd : 2 ^ (2 * (u :: us).prod) + 1 ∣ 2 ^ a + 1 :=
      all ▸ binary_dvd (2 * (u :: us).prod) Q qo
    have base : 1 ≤ W 3 (2 ^ (2 * u) + 1) := by
      have hd5 : 5 ∣ 2 ^ (2 * u) + 1 := binary_dvd 2 u uo
      have mono := weight_mono h 3 (by positivity : 2 ^ (2 * u) + 1 ≠ 0) hd5
      rw [seed5 h] at mono
      exact mono
    have b3 : (2 * u) % 3 = 2 := by rw [Nat.mul_mod, umod]
    rw [eq] at initialDvd all
    have chain := block_chain h hm below sep us usg (2 * u) (by omega) b3 (initialDvd.trans bin)
    simp only [List.length_cons] at len
    change c3 + L'.length ≤ 3 * W 3 (2 ^ a + 1)
    by_cases hQ1 : Q = 1
    · have hQeq : 3 ^ c3 * R.prod = 1 := hQ1
      have hc3_0 : c3 = 0 := by
        by_contra hne
        have h3ge : 3 ≤ 3 ^ c3 := by
          have : c3 = 1 := by omega
          rw [this]; decide
        have hRpos : 1 ≤ R.prod := ro.pos
        nlinarith only [hQeq, h3ge, hRpos]
      have hR_empty : R = [] := by
        cases R with
        | nil => rfl
        | cons r rs =>
          have hr5 := (remGood r (by simp)).1.1
          have hrs := (list_odd rs (fun j hj => (remGood j (by simp [hj])).1.2.1)).pos
          rw [hc3_0, pow_zero, one_mul, List.prod_cons] at hQeq
          nlinarith only [hQeq, hr5, hrs]
      have hmon := weight_mono h 3 (by positivity : 2 ^ a + 1 ≠ 0) initialDvd
      rw [hR_empty, List.length_nil, Nat.add_zero] at len
      omega
    · have hQ2 : 2 ≤ Q := by have := qo.pos; omega
      have usmod : us.prod % 3 = 1 := by
        have only (D : List ℕ) (hd : ∀ j ∈ D, j % 3 = 1) : D.prod % 3 = 1 := by
          induction D with
          | nil => decide
          | cons s ss ih =>
            rw [List.prod_cons, Nat.mul_mod, hd s (by simp), ih (fun j hj => hd j (by simp [hj]))]
        exact only us (fun j hj => (usg j hj).2.2)
      have ump := (list_odd us (fun j hj => (usg j hj).2.1)).pos
      have last := step_three h hm below sep (b := (2 * u) * us.prod) (u := Q)
        (by nlinarith only [u3, ump]) (by rw [Nat.mul_mod, b3, usmod]) qo hQ2 (by rwa [all])
      rw [all] at last
      omega

end Mod4TwoForest

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H2_R2.H1 := by
  intro W mul two three shift a e ha twos threes simple
  exact Mod4TwoForest.binary_multiplicity ⟨mul, two, three, shift⟩ ha twos threes simple
