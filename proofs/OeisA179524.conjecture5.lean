import FormalConjectures.OEIS.«179524»
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Sun's weighted congruence for A179524 (Conjecture 5)

Binomial reflection reduces the unweighted inner sum to a convolution; the remaining
one-dimensional sum is evaluated by Zudilin's shifted Wilf–Zeilberger pair.
-/

open Finset

namespace OMA.A179524Short

private abbrev Z (p : ℕ) := ZMod (p ^ 2)

private def L (a b : ℤ) (n : ℕ) : ℤ := ∏ i ∈ range n, (a + b * i)

private lemma L_succ (a b : ℤ) (n : ℕ) : L a b (n + 1) = L a b n * (a + b * n) := by
  simp [L, prod_range_succ]

private lemma L_left (a b : ℤ) (n : ℕ) : L a b (n + 1) = a * L (a + b) b n := by
  unfold L; rw [prod_range_succ', mul_comm]
  simp only [Nat.cast_succ, Nat.cast_zero, mul_zero, add_zero]
  congr 1; exact prod_congr rfl fun i _ => by ring

private lemma L_add (a b : ℤ) (n m : ℕ) : L a b (n + m) = L a b n * L (a + b * n) b m := by
  induction m with
  | zero => simp [L]
  | succ m ih => rw [show n + (m + 1) = n + m + 1 by omega, L_succ, ih, L_succ, Nat.cast_add]; ring

private lemma L_reflect (a b : ℤ) (n : ℕ) : L a b n = L (a + b * ((n : ℤ) - 1)) (-b) n := by
  unfold L; rw [← prod_range_reflect (fun i : ℕ => a + b * (i : ℤ)) n]
  exact prod_congr rfl fun i hi => by
    have := mem_range.mp hi
    rw [Nat.cast_sub (by omega : i ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring

private lemma L_neg (a b : ℤ) (n : ℕ) : L (-a) (-b) n = (-1) ^ n * L a b n := by
  induction n with
  | zero => simp [L]
  | succ n ih => rw [L_succ, L_succ, ih, pow_succ]; ring

private def fac (n : ℕ) : ℤ := n.factorial

private lemma fac_mul_L (n m : ℕ) : fac n * L (n + 1) 1 m = fac (n + m) := by
  induction m with
  | zero => simp [L]
  | succ m ih =>
    rw [L_succ, ← mul_assoc, ih, show n + (m + 1) = n + m + 1 by omega]
    simp only [fac, Nat.factorial_succ]; push_cast; ring

private def tail (a b : ℕ) : ℤ := L (a + 1) 1 (b - a)

private lemma tail_fac {a b : ℕ} (h : a ≤ b) : fac a * tail a b = fac b := by
  rw [tail, fac_mul_L, Nat.add_sub_of_le h]

private lemma choose_L {n k : ℕ} (hk : k ≤ n) : fac k * (n.choose k : ℤ) = L ((n : ℤ) - k + 1) 1 k := by
  have h : fac k * (n.choose k : ℤ) * fac (n - k) = fac n := by
    simpa [fac, mul_comm (k.factorial : ℤ)] using
      (show (n.choose k : ℤ) * k.factorial * (n - k).factorial = n.factorial by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk)
  apply mul_right_cancel₀ (show fac (n - k) ≠ 0 by simpa [fac] using Nat.factorial_ne_zero _)
  rw [h, mul_comm, ← Nat.cast_sub hk, fac_mul_L, Nat.sub_add_cancel hk]

private def base (m j : ℕ) : ℤ := (-4) ^ j * fac (2 * j) ^ 4 * tail (4 * j + 1) (4 * m + 1) * tail j m ^ 4
private def P (j k : ℕ) : ℤ := L (4 * (j : ℤ) + 1) (-2) k
private def Q (j k : ℕ) : ℤ := L (2 * (j : ℤ) + 1) 2 k
private def O (m k : ℕ) : ℤ := L (2 * (k : ℤ) + 1) 2 (m - k)
private def U (m j k : ℕ) : ℤ := base m j * (-1) ^ k * P j k * Q j k * O m k ^ 2
private def F (m j k : ℕ) : ℤ := (20 * (j : ℤ) + 2 * k + 7) * U m j k
private def G (m j k : ℕ) : ℤ :=
  16 * (2 * (j : ℤ) + 1) ^ 2 * (2 * j + 2 * k + 1) * (base m j * (-1) ^ k * P j k * Q j k * O m (k + 1) ^ 2)

private lemma O_step {m k : ℕ} (h : k < m) : O m k = (2 * (k : ℤ) + 1) * O m (k + 1) := by
  unfold O; rw [show m - k = m - (k + 1) + 1 by omega, L_left]; push_cast; congr 2

private lemma sum_G (m k : ℕ) (hk : k < m) :
    (∑ j ∈ range (m + 1), F m j (k + 1)) - (∑ j ∈ range (m + 1), F m j k) = -G m m k := by
  have hbase {j} (hj : j < m) : 8 * (2 * (j : ℤ) + 1) ^ 3 * base m j =
      -(j + 1) * (4 * (j : ℤ) + 3) * (4 * j + 5) * base m (j + 1) := by
    have ht : tail (4 * j + 1) (4 * m + 1) = L ((4 * j + 1 : ℕ) + 1) 1 4 * tail (4 * (j + 1) + 1) (4 * m + 1) := by
      unfold tail; rw [show 4 * m + 1 - (4 * j + 1) = 4 + (4 * m + 1 - (4 * (j + 1) + 1)) by omega, L_add]
      push_cast; congr 2
    have hts : tail j m = (j + 1) * tail (j + 1) m := by
      unfold tail; rw [show m - j = m - (j + 1) + 1 by omega, L_left, Nat.cast_add, Nat.cast_one]
    have hf : fac (2 * (j + 1)) = (2 * (j : ℤ) + 2) * (2 * j + 1) * fac (2 * j) := by
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega]; simp only [fac, Nat.factorial_succ]; push_cast; ring
    have hL4 (a : ℤ) : L a 1 4 = a * (a + 1) * (a + 2) * (a + 3) := by
      change L a 1 (0 + 1 + 1 + 1 + 1) = _; norm_num [L_succ, show L a 1 0 = 1 by simp [L]]
    simp only [base, hf, ht, hts, pow_succ (-4 : ℤ) j, hL4]; push_cast; ring
  have hG {j} (hj : j < m) : G m j k =
      -2 * ((j : ℤ) + 1) * (4 * ((j : ℤ) + 1) + 1 - 2 * k) * (4 * ((j : ℤ) + 1) - 1 - 2 * k) *
        (base m (j + 1) * (-1) ^ k * P (j + 1) k * Q (j + 1) k * O m (k + 1) ^ 2) := by
    have hP : (4 * (j : ℤ) + 5) * (4 * j + 3) * P j k = (4 * (j : ℤ) + 5 - 2 * k) * (4 * j + 3 - 2 * k) * P (j + 1) k := by
      unfold P
      have h1 := L_add (4 * ((j : ℕ) + 1 : ℤ) + 1) (-2) 2 k
      rw [Nat.add_comm 2 k, L_add] at h1; push_cast at h1
      rw [show 4 * ((j : ℤ) + 1) + 1 + -4 = 4 * j + 1 by ring] at h1
      simp only [show ∀ a : ℤ, L a (-2) 2 = a * (a - 2) by
        intro a; change L a (-2) (0 + 1 + 1) = _; rw [L_left, L_left, show ∀ b c, L b c 0 = 1 by simp [L]]; ring] at h1
      push_cast; linear_combination -h1
    have hQ : (2 * (j : ℤ) + 2 * k + 1) * Q j k = (2 * j + 1) * Q (j + 1) k := by
      unfold Q; rw [show 2 * (j : ℤ) + 2 * k + 1 = (2 * j + 1) + 2 * k by ring, mul_comm, ← L_succ, L_left]
      push_cast; congr 2
    apply mul_left_cancel₀ (show (2 * (j : ℤ) + 1) ≠ 0 by positivity)
    unfold G
    calc _ = 2 * (8 * (2 * (j : ℤ) + 1) ^ 3 * base m j) * (-1) ^ k * P j k *
            ((2 * (j : ℤ) + 2 * k + 1) * Q j k) * O m (k + 1) ^ 2 := by ring
      _ = -2 * ((j : ℤ) + 1) * base m (j + 1) * (-1) ^ k *
            ((4 * (j : ℤ) + 5) * (4 * j + 3) * P j k) * ((2 * (j : ℤ) + 1) * Q (j + 1) k) * O m (k + 1) ^ 2 := by
            rw [hbase hj, hQ]; ring
      _ = _ := by rw [hP]; ring
  rw [← sum_sub_distrib]
  suffices ∀ n ≤ m, (∑ j ∈ range (n + 1), (F m j (k + 1) - F m j k)) = -G m n k from this m le_rfl
  intro n hn; induction n with
  | zero => rw [sum_range_one]; simp only [F, U, G, P, Q, L_succ, O_step hk, pow_succ (-1 : ℤ) k]; push_cast; ring
  | succ n ih =>
    rw [sum_range_succ, ih (by omega)]
    have hstep : F m (n + 1) (k + 1) - F m (n + 1) k = G m n k - G m (n + 1) k := by
      rw [hG (by omega)]; simp only [F, U, G, P, Q, L_succ, O_step hk, pow_succ (-1 : ℤ) k]; push_cast; ring
    linarith

private lemma prod_mod {s : Finset ℕ} {a b : ℕ → ℤ} {d : ℤ}
    (h : ∀ i ∈ s, a i ≡ b i [ZMOD d]) : (∏ i ∈ s, a i) ≡ (∏ i ∈ s, b i) [ZMOD d] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

private lemma L_mod {a b a' b' d : ℤ} (ha : a ≡ a' [ZMOD d]) (hb : b ≡ b' [ZMOD d]) (n : ℕ) :
    L a b n ≡ L a' b' n [ZMOD d] :=
  prod_mod fun i _ => ha.add (hb.mul_right i)

private def d (p : ℕ) : ℤ := fac (p - 1) * L ((p : ℤ) + 1) 1 (p - 1)
private def D (p m : ℕ) : ℤ := d p * fac m ^ 4 * O m 0 ^ 2
private def C (j : ℕ) : ℤ := (-4) ^ j * ((2 * j).choose j : ℤ) ^ 2
private def V (p j : ℕ) : ℤ := C j * ((p + 2 * j).choose (4 * j + 1) : ℤ)

private lemma L_dvd (a b : ℤ) {n i : ℕ} (h : i < n) : a + b * i ∣ L a b n :=
  dvd_prod_of_mem (fun i : ℕ => a + b * i) (mem_range.mpr h)

private lemma d_fac {p : ℕ} (hp : 0 < p) : (p : ℤ) * d p = fac (2 * p - 1) := by
  unfold d
  have h1 : (p : ℤ) * fac (p - 1) = fac p := by
    have : p * (p - 1).factorial = p.factorial := by
      conv_rhs => rw [show p = p - 1 + 1 by omega, Nat.factorial_succ]; simp [Nat.sub_add_cancel hp]
    unfold fac; exact_mod_cast this
  rw [← mul_assoc, h1, fac_mul_L]; congr 1; omega

private lemma compare_U {p m j : ℕ} (hp : p = 2 * m + 1) (hj : j ≤ m) :
    D p m * V p j ≡ U m j 0 [ZMOD (p : ℤ) ^ 2] := by
  have hpair : L ((p : ℤ) - 2 * j) 1 (4 * j + 1) ≡ (p : ℤ) * fac (2 * j) ^ 2 [ZMOD (p : ℤ) ^ 2 * p] := by
    have he : L ((p : ℤ) - 2 * j) 1 (4 * j + 1) = (p : ℤ) * ∏ i ∈ range (2 * j), ((p : ℤ) - 1 - i) * ((p : ℤ) + 1 + i) := by
      rw [show 4 * j + 1 = 2 * j + (2 * j + 1) by omega, L_add, show (p : ℤ) - 2 * j + 1 * (2 * j : ℕ) = p by push_cast; ring,
        L_left, L_reflect ((p : ℤ) - 2 * j) 1 (2 * j), show (p : ℤ) - 2 * j + 1 * ((2 * j : ℕ) - 1) = p - 1 by push_cast; ring]
      simp only [L]; rw [← mul_assoc, mul_comm (∏ i ∈ range (2 * j), ((p : ℤ) - 1 + -1 * i)), mul_assoc, ← prod_mul_distrib]
      congr 1; exact prod_congr rfl fun i _ => by ring
    have hmod := prod_mod (s := range (2 * j)) (d := (p : ℤ) ^ 2)
      (a := fun i => ((p : ℤ) - 1 - i) * ((p : ℤ) + 1 + i)) (b := fun i => -((i : ℤ) + 1) ^ 2)
      fun i _ => by convert ((dvd_refl ((p : ℤ) ^ 2)).modEq_zero_int).add (Int.ModEq.refl (-((i : ℤ) + 1) ^ 2)) using 1 <;> ring
    have hfac : ∀ t : ℕ, (∏ i ∈ range t, -((i : ℤ) + 1) ^ 2) = (-1) ^ t * fac t ^ 2 := fun t => by
      induction t with
      | zero => simp [fac]
      | succ t ih => rw [prod_range_succ, ih, pow_succ]; simp only [fac, Nat.factorial_succ]; push_cast; ring
    rw [hfac, show (-1 : ℤ) ^ (2 * j) = 1 by rw [pow_mul]; norm_num, one_mul] at hmod
    rw [he]; simpa only [mul_comm ((p : ℤ) ^ 2) (p : ℤ)] using hmod.mul_left' (c := (p : ℤ))
  have hh : L ((p : ℤ) - 2 * j) 1 (4 * j + 1) = fac (4 * j + 1) * ((p + 2 * j).choose (4 * j + 1) : ℤ) := by
    rw [choose_L (by omega)]; congr 1; push_cast; ring
  have hd := d_fac (p := p) (by omega); rw [show 2 * p - 1 = 4 * m + 1 by omega] at hd
  have h1 := hpair.mul_left (tail (4 * j + 1) (4 * m + 1))
  rw [hh, ← mul_assoc, mul_comm (tail _ _) (fac _), tail_fac (by omega), ← hd] at h1
  have hdc : d p * ((p + 2 * j).choose (4 * j + 1) : ℤ) ≡ tail (4 * j + 1) (4 * m + 1) * fac (2 * j) ^ 2 [ZMOD (p : ℤ) ^ 2] :=
    Int.ModEq.mul_left_cancel' (show (p : ℤ) ≠ 0 by exact_mod_cast (by omega : p ≠ 0))
      (by rw [mul_comm (p : ℤ) ((p : ℤ) ^ 2)]; convert h1 using 1 <;> ring)
  have hft : fac m ^ 4 * ((2 * j).choose j : ℤ) ^ 2 = fac (2 * j) ^ 2 * tail j m ^ 4 := by
    have h0 := Nat.choose_mul_factorial_mul_factorial (n := 2 * j) (k := j) (by omega)
    rw [show 2 * j - j = j by omega] at h0
    have h : ((2 * j).choose j : ℤ) * fac j * fac j = fac (2 * j) := by unfold fac; exact_mod_cast h0
    rw [← tail_fac hj, ← h]; ring
  convert hdc.mul_left ((-4 : ℤ) ^ j * (fac m ^ 4 * ((2 * j).choose j : ℤ) ^ 2) * O m 0 ^ 2) using 1
  · unfold D V C; ring
  · rw [hft]; simp [U, base, P, Q, L]; ring

private lemma fac_unit {p n : ℕ} (hp : p.Prime) (h : n < p) : IsUnit (fac n : ZMod p) := by
  simpa [fac, ZMod.isUnit_iff_coprime] using (hp.coprime_factorial_of_lt h).symm

private lemma C_sign {p m : ℕ} [Fact p.Prime] (he : p = 2 * m + 1) : (C m : ZMod p) = (-1) ^ m := by
  have hp : p.Prime := Fact.out
  have hchoose : ((2 * m).choose m : ZMod p) = (-1) ^ m := by
    have hc := choose_L (n := 2 * m) (k := m) (by omega)
    rw [L_reflect, show ((2 * m : ℕ) : ℤ) - m + 1 + 1 * ((m : ℤ) - 1) = p - 1 by rw [he]; push_cast; ring] at hc
    have hl := L_mod (((dvd_refl (p : ℤ)).modEq_zero_int).sub_right 1) (Int.ModEq.refl (-1)) m
    rw [zero_sub, L_neg, show L 1 1 m = fac m by simpa [fac] using fac_mul_L 0 m, ← hc] at hl
    apply (fac_unit hp (by omega : m < p)).mul_left_cancel
    have hh := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hl; push_cast at hh; simpa [mul_comm] using hh
  have h2 : (2 : ZMod p) ≠ 0 := fun hd =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by have := hp.two_le; omega) ((ZMod.natCast_eq_zero_iff 2 p).mp hd)
  have h4 : (4 : ZMod p) ^ m = 1 := by
    rw [show (4 : ZMod p) = 2 ^ 2 by ring, ← pow_mul, show 2 * m = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one h2
  have hsq : ((-1 : ZMod p) ^ m) ^ 2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  unfold C; push_cast; rw [hchoose, hsq, mul_one, neg_pow, h4, mul_one]

private lemma weighted_V {p m : ℕ} [Fact p.Prime] (he : p = 2 * m + 1) (hm : 0 < m) :
    (∑ j ∈ range (m + 1), (20 * (j : ℤ) + 7) * V p j) ≡ 7 * (p : ℤ) [ZMOD (p : ℤ) ^ 2] := by
  have hp : p.Prime := Fact.out
  have hpcast : 2 * (m : ZMod p) + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
      (show ((2 * m + 1 : ℕ) : ZMod p) = 0 by rw [← he, ZMod.natCast_self])
  have hmodp {a b : ℤ} (h : a ≡ b [ZMOD (p : ℤ)]) : (p : ℤ) * a ≡ (p : ℤ) * b [ZMOD (p : ℤ) ^ 2] := by
    simpa [pow_two] using h.mul_left' (c := (p : ℤ))
  have hsqz : ((-1 : ZMod p) ^ m) ^ 2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have hcomp : D p m * (∑ j ∈ range (m + 1), (20 * (j : ℤ) + 7) * V p j) ≡ ∑ j ∈ range (m + 1), F m j 0 [ZMOD (p : ℤ) ^ 2] := by
    rw [mul_sum]; refine Int.ModEq.sum fun j hj => ?_
    simpa only [F, Nat.cast_zero, mul_zero, add_zero, mul_left_comm] using
      (compare_U he (by rw [mem_range] at hj; omega : j ≤ m)).mul_left (20 * (j : ℤ) + 7)
  have hshift : (∑ j ∈ range (m + 1), F m j m) ≡ ∑ j ∈ range (m + 1), F m j 0 [ZMOD (p : ℤ) ^ 2] := by
    suffices ∀ k ≤ m, (∑ j ∈ range (m + 1), F m j k) ≡ ∑ j ∈ range (m + 1), F m j 0 [ZMOD (p : ℤ) ^ 2] from this m le_rfl
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      have hG : (p : ℤ) ^ 2 ∣ -G m m k := ⟨-(16 * (2 * (m : ℤ) + 2 * k + 1) *
        (base m m * (-1) ^ k * P m k * Q m k * O m (k + 1) ^ 2)), by rw [G, he]; push_cast; ring⟩
      have hd := hG.modEq_zero_int; rw [← sum_G m k (by omega)] at hd
      have hs := hd.add (Int.ModEq.refl (∑ j ∈ range (m + 1), F m j k))
      rw [sub_add_cancel, zero_add] at hs; exact hs.trans (ih (by omega))
  have hF0 : F m 0 m ≡ (p : ℤ) * (3 * D p m) [ZMOD (p : ℤ) ^ 2] := by
    have hbase : base m 0 = (p : ℤ) * (d p * fac m ^ 4) := by
      have hd := d_fac (p := p) (by omega); rw [show 2 * p - 1 = 4 * m + 1 by omega] at hd
      have h1 : tail 1 (4 * m + 1) = fac (4 * m + 1) := by simpa [show fac 1 = 1 by rfl] using tail_fac (a := 1) (b := 4 * m + 1) (by omega)
      have h0 : tail 0 m = fac m := by simpa [show fac 0 = 1 by rfl] using tail_fac (a := 0) (b := m) (by omega)
      simp only [base, pow_zero, Nat.mul_zero, Nat.zero_add, one_mul, show fac 0 = 1 by rfl, one_pow, h0, h1, ← hd]; ring
    have hP0 : (-1 : ℤ) ^ m * P 0 m = -L 1 2 (m - 1) := by
      have h1 : P 0 m = (-1) ^ (m - 1) * L 1 2 (m - 1) := by
        unfold P; simp only [Nat.cast_zero, mul_zero, zero_add]
        rw [show L 1 (-2) m = L 1 (-2) ((m - 1) + 1) by rw [Nat.sub_add_cancel hm], L_left, one_mul]
        exact L_neg 1 2 (m - 1)
      rw [h1, ← mul_assoc, show (-1 : ℤ) ^ m = (-1) ^ (m - 1) * (-1) by rw [← pow_succ, Nat.sub_add_cancel hm],
        show (-1 : ℤ) ^ (m - 1) * (-1) * (-1) ^ (m - 1) = -(((-1 : ℤ) ^ (m - 1)) ^ 2) by ring,
        show ((-1 : ℤ) ^ (m - 1)) ^ 2 = 1 by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num, neg_one_mul]
    have hF : F m 0 m = (p : ℤ) * (-(2 * (m : ℤ) + 7) * (d p * fac m ^ 4) * L 1 2 (m - 1) * L 1 2 m) := by
      unfold F U; rw [show O m m = 1 by simp [O, L], hbase, show Q 0 m = L 1 2 m by simp [Q]]
      calc _ = (p : ℤ) * ((2 * (m : ℤ) + 7) * (d p * fac m ^ 4) * ((-1 : ℤ) ^ m * P 0 m) * L 1 2 m) := by simp; ring
        _ = _ := by rw [hP0]; ring
    rw [hF]; apply hmodp; apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    have hO : L 1 2 m = L 1 2 (m - 1) * (2 * (m : ℤ) - 1) := by
      nth_rw 1 [show m = (m - 1) + 1 by omega]; rw [L_succ, Nat.cast_sub hm, Nat.cast_one]; ring
    have hO' := congrArg (fun a : ℤ => (a : ZMod p)) hO; push_cast at hO'
    unfold D; rw [show O m 0 = L 1 2 m by simp [O]]; push_cast
    calc _ = 3 * (d p : ZMod p) * (fac m : ZMod p) ^ 4 * ((L 1 2 (m - 1) : ZMod p) * (2 * (m : ZMod p) - 1)) * (L 1 2 m : ZMod p) := by
          linear_combination -(d p : ZMod p) * (fac m : ZMod p) ^ 4 * (L 1 2 (m - 1) : ZMod p) * (L 1 2 m : ZMod p) * 4 * hpcast
      _ = _ := by rw [← hO']; ring
  have hFm : F m m m ≡ (p : ℤ) * (4 * D p m) [ZMOD (p : ℤ) ^ 2] := by
    have hQ : Q m m = (p : ℤ) * L (2 + (p : ℤ)) 2 (m - 1) := by
      unfold Q; rw [show 2 * (m : ℤ) + 1 = p by rw [he]; push_cast; ring,
        show L (p : ℤ) 2 m = L (p : ℤ) 2 ((m - 1) + 1) by rw [Nat.sub_add_cancel hm], L_left]; ring_nf
    have hP : (P m m : ZMod p) = (-1) ^ m * (O m 0 : ZMod p) := by
      have h := L_mod (a := 4 * (m : ℤ) + 1) (a' := -1) (b := -2) (b' := -2)
        (by rw [show 4 * (m : ℤ) + 1 = 2 * (p : ℤ) - 1 by rw [he]; push_cast; ring]
            simpa using (((dvd_refl (p : ℤ)).modEq_zero_int).mul_left 2).sub_right 1) Int.ModEq.rfl m
      rw [L_neg 1 2 m, show L 1 2 m = O m 0 by simp [O]] at h
      simpa only [P, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using (ZMod.intCast_eq_intCast_iff _ _ p).mpr h
    have hU' := (ZMod.intCast_eq_intCast_iff _ _ p).mpr
      ((compare_U he (j := m) le_rfl).of_dvd (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)))
    have hbase : (base m m : ZMod p) * (O m 0 : ZMod p) ^ 2 = (D p m : ZMod p) * (-1) ^ m := by
      simpa only [V, he, show (2 * m + 1) + 2 * m = 4 * m + 1 by omega, Nat.choose_self, Nat.cast_one,
        Int.cast_mul, mul_one, U, pow_zero, Int.cast_pow, show P m 0 = 1 by simp [P, L],
        show Q m 0 = 1 by simp [Q, L], C_sign he] using hU'.symm
    have hElast : (-1 : ZMod p) ^ m * (L (2 + (p : ℤ)) 2 (m - 1) : ZMod p) = -(O m 0 : ZMod p) := by
      have hc := (ZMod.intCast_eq_intCast_iff _ _ p).mpr
        (by simpa using L_mod (((dvd_refl (p : ℤ)).modEq_zero_int).add_left 2) (Int.ModEq.refl 2) (m - 1))
      rw [hc, show O m 0 = L 1 2 m by simp [O], L_reflect 1 2 m]
      have hcast := L_mod (a := 1 + 2 * ((m : ℤ) - 1)) (a' := -2) (b := -2) (b' := -2)
        (by have h := ((dvd_refl (p : ℤ)).modEq_zero_int).sub_right 2; rw [zero_sub] at h
            convert h using 1; rw [he]; push_cast; ring) Int.ModEq.rfl m
      rw [L_neg 2 2 m] at hcast
      rw [(ZMod.intCast_eq_intCast_iff _ _ p).mpr hcast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      have hL : L 2 2 m = L 2 2 (m - 1) * (2 * (m : ℤ)) := by
        nth_rw 1 [show m = (m - 1) + 1 by omega]; rw [L_succ, Nat.cast_sub hm, Nat.cast_one]; ring
      rw [hL]; push_cast; linear_combination (-1 : ZMod p) ^ m * (L 2 2 (m - 1) : ZMod p) * hpcast
    rw [show F m m m = (p : ℤ) * ((22 * (m : ℤ) + 7) * base m m * (-1) ^ m * P m m * L (2 + (p : ℤ)) 2 (m - 1)) by
      rw [F, U, hQ, show O m m = 1 by simp [O, L]]; ring]
    apply hmodp; apply (ZMod.intCast_eq_intCast_iff _ _ p).mp; push_cast
    rw [hP, show (22 : ZMod p) * m + 7 = -4 by linear_combination 11 * hpcast]
    calc _ = (-(4 : ZMod p)) * (base m m : ZMod p) * (O m 0 : ZMod p) *
            ((-1 : ZMod p) ^ m * ((-1 : ZMod p) ^ m * (L (2 + (p : ℤ)) 2 (m - 1) : ZMod p))) := by ring
      _ = 4 * ((base m m : ZMod p) * (O m 0 : ZMod p) ^ 2) * (-1) ^ m := by rw [hElast]; ring
      _ = _ := by rw [hbase]; linear_combination 4 * (D p m : ZMod p) * hsqz
  have hmid : (∑ j ∈ Ico 1 m, F m j m) ≡ 0 [ZMOD (p : ℤ) ^ 2] := by
    refine Int.ModEq.sum_zero fun j hj => ?_
    obtain ⟨h1, hlt⟩ := mem_Ico.mp hj
    rw [Int.modEq_zero_iff_dvd]; subst p
    have hQ : ((2 * m + 1 : ℕ) : ℤ) ∣ Q j m := by
      simpa only [Q, Nat.cast_sub hlt.le, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        show 2 * (j : ℤ) + 1 + 2 * ((m : ℤ) - j) = 2 * m + 1 by ring] using
        L_dvd (2 * (j : ℤ) + 1) 2 (show m - j < m by omega)
    obtain ⟨b, hb⟩ := hQ
    by_cases h : 2 * j < m
    · have hB : ((2 * m + 1 : ℕ) : ℤ) ∣ base m j := by
        have hd := L_dvd (((4 * j + 1 : ℕ) : ℤ) + 1) 1 (show 2 * m - (4 * j + 1) < (4 * m + 1) - (4 * j + 1) by omega)
        rw [Nat.cast_sub (by omega : 4 * j + 1 ≤ 2 * m),
          show ((4 * j + 1 : ℕ) : ℤ) + 1 + 1 * (((2 * m : ℕ) : ℤ) - ((4 * j + 1 : ℕ) : ℤ)) = ((2 * m + 1 : ℕ) : ℤ) by push_cast; ring] at hd
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
      obtain ⟨c, hc⟩ := hB
      exact ⟨(20 * (j : ℤ) + 2 * m + 7) * c * (-1) ^ m * P j m * b * O m m ^ 2, by rw [F, U, hc, hb]; ring⟩
    · have hP : ((2 * m + 1 : ℕ) : ℤ) ∣ P j m := by
        have hd := L_dvd (4 * (j : ℤ) + 1) (-2) (show 2 * j - m < m by omega)
        unfold P; convert hd using 1; rw [Nat.cast_sub (by omega : m ≤ 2 * j)]; push_cast; ring
      obtain ⟨c, hc⟩ := hP
      exact ⟨(20 * (j : ℤ) + 2 * m + 7) * base m j * (-1) ^ m * c * b * O m m ^ 2, by rw [F, U, hc, hb]; ring⟩
  have hlast : (∑ j ∈ range (m + 1), F m j m) ≡ (p : ℤ) * (3 * D p m) + (p : ℤ) * (4 * D p m) [ZMOD (p : ℤ) ^ 2] := by
    rw [sum_range_succ, ← sum_range_add_sum_Ico _ (show 1 ≤ m by omega), sum_range_one]
    simpa using (hF0.add hmid).add hFm
  have hD : IsUnit (D p m : Z p) := by
    have hfacSq {n} (hn : n < p) : IsUnit (fac n : Z p) := by
      simpa [fac, ZMod.isUnit_iff_coprime] using (hp.coprime_factorial_of_lt hn).symm.pow_right 2
    have ho : IsUnit (O m 0 : Z p) := by
      rw [show O m 0 = L 1 2 m by simp [O]]
      simp only [L, Int.cast_prod, Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat, Int.cast_natCast]
      refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun i hi => ?_
      have h : IsUnit ((1 + 2 * i : ℕ) : Z p) := (ZMod.isUnit_iff_coprime _ _).mpr
        ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by rw [mem_range] at hi; omega))).symm.pow_right 2)
      push_cast at h; exact h
    have hd : IsUnit (d p : Z p) := by
      unfold d; rw [Int.cast_mul]; refine (hfacSq (by have := hp.pos; omega)).mul ?_
      simp only [L, Int.cast_prod, Int.cast_add, Int.cast_one, Int.cast_natCast, one_mul]
      refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun i hi => ?_
      have hc : (p + (1 + i)).Coprime p := by
        simpa using (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by rw [mem_range] at hi; omega))).symm
      have ht := (ZMod.isUnit_iff_coprime _ _).mpr (hc.pow_right 2)
      push_cast at ht; simpa only [add_assoc] using ht
    unfold D; push_cast; exact (hd.mul ((hfacSq (by omega)).pow 4)).mul (ho.pow 2)
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]
  apply hD.mul_left_cancel
  have hc := (ZMod.intCast_eq_intCast_iff _ _ (p ^ 2)).mpr (by simpa only [Nat.cast_pow] using hcomp.trans (hshift.symm.trans hlast))
  push_cast at hc ⊢; linear_combination hc

private lemma sum_choose_sq {p j : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hj : 2 * j < p) :
    (∑ n ∈ range p, (n.choose (2 * j) : ℤ) ^ 2) ≡ ((p + 2 * j).choose (4 * j + 1) : ℤ) [ZMOD (p : ℤ) ^ 2] := by
  let m := 2 * j; let n := p - m - 1; let f (i : ℕ) : ℤ := ((m + i).choose m : ℤ)
  have hs : (∑ k ∈ range p, (k.choose (2 * j) : ℤ) ^ 2) = ∑ i ∈ range (n + 1), f i ^ 2 := by
    rw [← sum_range_add_sum_Ico _ (by omega : m ≤ p),
      sum_eq_zero fun k hk => by rw [Nat.choose_eq_zero_of_lt (mem_range.mp hk)]; simp,
      zero_add, sum_Ico_eq_sum_range, show p - m = n + 1 by dsimp [n]; omega]
  have hconv : (∑ i ∈ range (n + 1), f i * f (n - i)) = ((p + 2 * j).choose (4 * j + 1) : ℤ) := by
    have h := congrArg (fun u : (PowerSeries ℤ)ˣ => PowerSeries.coeff n u.val)
      (PowerSeries.invOneSubPow_add ℤ (d := m + 1) (m + 1))
    change PowerSeries.coeff n (PowerSeries.invOneSubPow ℤ (m + 1 + (m + 1))).val =
      PowerSeries.coeff n ((PowerSeries.invOneSubPow ℤ (m + 1)).val * (PowerSeries.invOneSubPow ℤ (m + 1)).val) at h
    rw [show m + 1 + (m + 1) = (m + m + 1) + 1 by omega,
      PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simpa [f, show m + m + 1 = 4 * j + 1 by dsimp [m]; omega, show 4 * j + 1 + n = p + 2 * j by dsimp [m, n]; omega] using h.symm
  have hd : ∀ i ∈ range (n + 1), (p : ℤ) ∣ f i - f (n - i) := fun i hi => by
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hl (k : ℕ) : fac m * ((m + k).choose m : ℤ) = L ((k : ℤ) + 1) 1 m := by
      rw [choose_L (by omega)]; congr 1; push_cast; ring
    have hh : L (((n - i : ℕ) : ℤ) + 1) 1 m ≡ L ((i : ℤ) + 1) 1 m [ZMOD (p : ℤ)] := by
      rw [L_reflect, show ((n - i : ℕ) : ℤ) + 1 + 1 * ((m : ℤ) - 1) = (p : ℤ) - ((i : ℤ) + 1) by
        dsimp [n]; rw [Nat.cast_sub hi', Nat.cast_sub (by omega : 1 ≤ p - m), Nat.cast_sub (by omega : m ≤ p)]; push_cast; ring]
      have h := L_mod (((dvd_refl (p : ℤ)).modEq_zero_int).sub_right ((i : ℤ) + 1)) (Int.ModEq.refl (-1)) m
      rw [zero_sub, L_neg, show (-1 : ℤ) ^ m = 1 by simp [m, pow_mul], one_mul] at h; exact h
    rw [← hl, ← hl] at hh
    have hmod : f i ≡ f (n - i) [ZMOD (p : ℤ)] := (ZMod.intCast_eq_intCast_iff _ _ p).mp <|
      (fac_unit hp hj).mul_left_cancel (by simpa only [Int.cast_mul] using (ZMod.intCast_eq_intCast_iff _ _ p).mpr hh.symm)
    exact Int.modEq_iff_dvd.mp hmod.symm
  have hsum : (2 : ℤ) * (∑ i ∈ range (n + 1), f i ^ 2) - 2 * (∑ i ∈ range (n + 1), f i * f (n - i)) =
      ∑ i ∈ range (n + 1), (f i - f (n - i)) ^ 2 := by
    have hr := sum_range_reflect (fun i => f i ^ 2) (n + 1); rw [Nat.add_sub_cancel] at hr
    rw [show (∑ i ∈ range (n + 1), (f i - f (n - i)) ^ 2) = ∑ i ∈ range (n + 1), (f i ^ 2 + f (n - i) ^ 2 - 2 * (f i * f (n - i))) from
      sum_congr rfl fun i _ => by ring, sum_sub_distrib, sum_add_distrib, ← mul_sum, hr]; ring
  have hmod : (∑ i ∈ range (n + 1), (f i - f (n - i)) ^ 2) ≡ 0 [ZMOD (p : ℤ) ^ 2] :=
    Int.ModEq.sum_zero fun i hi => by
      obtain ⟨q, hq⟩ := hd i hi; rw [hq, Int.modEq_zero_iff_dvd, mul_pow]; exact dvd_mul_right _ _
  rw [← hsum] at hmod
  have htwice := hmod.add (Int.ModEq.refl (2 * ∑ i ∈ range (n + 1), f i * f (n - i)))
  rw [sub_add_cancel, zero_add, ← hs, hconv] at htwice
  have hu2 : IsUnit (2 : Z p) := by
    simpa using (ZMod.isUnit_iff_coprime 2 (p ^ 2)).mpr
      (((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by have := hp.two_le; omega))).symm).pow_right 2)
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]
  apply hu2.mul_left_cancel
  have hh := (ZMod.intCast_eq_intCast_iff _ _ (p ^ 2)).mpr (by simpa only [Nat.cast_pow] using htwice)
  push_cast at hh ⊢; exact hh

private def moment (p m : ℕ) : ℤ := ∑ n ∈ range p, (2 * (n : ℤ) + 1 - m) * (n.choose m : ℤ) ^ 2

private lemma weighted_tel (p m : ℕ) :
    ((m : ℤ) + 1) * moment p m = ((p : ℤ) - m) ^ 2 * (p.choose m : ℤ) ^ 2 := by
  let g (n : ℕ) : ℤ := ((n : ℤ) - m) ^ 2 * (n.choose m : ℤ) ^ 2
  have hs (n : ℕ) : ((m : ℤ) + 1) * ((2 * (n : ℤ) + 1 - m) * (n.choose m : ℤ) ^ 2) = g (n + 1) - g n := by
    have h : (((n : ℤ) + 1) - m) * ((n + 1).choose m : ℤ) = ((n : ℤ) + 1) * (n.choose m : ℤ) := by
      by_cases hn : m ≤ n + 1
      · have ht : (n.choose m : ℤ) * ((n : ℤ) + 1) = ((n + 1).choose m : ℤ) * (((n : ℤ) + 1) - m) := by
          exact_mod_cast Nat.choose_mul_succ_eq n m
        linarith only [ht]
      · simp [Nat.choose_eq_zero_of_lt (by omega : n + 1 < m), Nat.choose_eq_zero_of_lt (by omega : n < m)]
    dsimp [g]; linear_combination -congrArg (fun x : ℤ => x ^ 2) h
  rw [moment, mul_sum, sum_congr rfl fun n _ => hs n, sum_range_sub]
  rcases eq_or_ne m 0 with rfl | hm
  · simp [g]
  · simp [g, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hm)]

theorem main : type_of% @OeisA179524.conjecture5 := by
  intro p inst hp2
  have hp : p.Prime := Fact.out
  let m := p / 2
  have ho : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have he : p = 2 * m + 1 := by dsimp [m]; omega
  have hm : 0 < m := by have := hp.two_le; omega
  have hsign : legendreSym p (-1) = (-1) ^ m := by
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_eq_neg_one_pow ho]
  have ha (n : ℕ) (hn : n < p) : OeisA179524.a n = ∑ j ∈ range (m + 1), C j * (n.choose (2 * j) : ℤ) ^ 2 := by
    unfold OeisA179524.a
    have h1 : ∀ j, (-4 : ℤ) ^ j * (n.choose j : ℤ) ^ 2 * ((n - j).choose j : ℤ) ^ 2 = C j * (n.choose (2 * j) : ℤ) ^ 2 := fun j => by
      have h : (n.choose j : ℤ) * ((n - j).choose j : ℤ) = (n.choose (2 * j) : ℤ) * ((2 * j).choose j : ℤ) := by
        exact_mod_cast (by simpa only [show 2 * j - j = j by omega] using (Nat.choose_mul (n := n) (k := 2 * j) (s := j) (by omega)).symm)
      unfold C; linear_combination (-4 : ℤ) ^ j * congrArg (fun x : ℤ => x ^ 2) h
    simp_rw [h1]
    calc (∑ j ∈ range (n + 1), C j * (n.choose (2 * j) : ℤ) ^ 2)
        = ∑ j ∈ range p, C j * (n.choose (2 * j) : ℤ) ^ 2 :=
          sum_subset (range_mono (by omega)) fun j hj hnj => by
            rw [mem_range] at hj hnj; simp [Nat.choose_eq_zero_of_lt (by omega : n < 2 * j)]
      _ = ∑ j ∈ range (m + 1), C j * (n.choose (2 * j) : ℤ) ^ 2 :=
          (sum_subset (range_mono (by omega)) fun j hj hnj => by
            rw [mem_range] at hj hnj; simp [Nat.choose_eq_zero_of_lt (by omega : n < 2 * j)]).symm
  have hsplit : (∑ n ∈ range p, (20 * (n : ℤ) + 17) * OeisA179524.a n) =
      10 * (∑ j ∈ range (m + 1), C j * moment p (2 * j)) +
      ∑ j ∈ range (m + 1), (20 * (j : ℤ) + 7) * C j * (∑ n ∈ range p, (n.choose (2 * j) : ℤ) ^ 2) := by
    calc _ = ∑ n ∈ range p, ∑ j ∈ range (m + 1), (20 * (n : ℤ) + 17) * (C j * (n.choose (2 * j) : ℤ) ^ 2) :=
          sum_congr rfl fun n hn => by rw [ha n (mem_range.mp hn), mul_sum]
      _ = ∑ j ∈ range (m + 1), (10 * (C j * moment p (2 * j)) +
            (20 * (j : ℤ) + 7) * C j * ∑ n ∈ range p, (n.choose (2 * j) : ℤ) ^ 2) := by
          rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
          simp only [moment, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun n _ => by push_cast; ring
      _ = _ := by rw [sum_add_distrib, ← mul_sum]
  have hC : (∑ j ∈ range (m + 1), C j * moment p (2 * j)) ≡ (p : ℤ) * (-1) ^ m [ZMOD (p : ℤ) ^ 2] := by
    have hlast : moment p (2 * m) = p := by
      have h := weighted_tel p (2 * m)
      have hc : p.choose (2 * m) = p := by
        rw [← Nat.choose_symm (by omega : 2 * m ≤ p), show p - 2 * m = 1 by omega, Nat.choose_one_right]
      rw [hc, show (p : ℤ) - (2 * m : ℕ) = 1 by rw [he]; push_cast; ring, one_pow, one_mul,
        show ((2 * m : ℕ) : ℤ) + 1 = p by rw [he]; push_cast; ring, pow_two] at h
      exact mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero) h
    have hz : (∑ j ∈ range m, C j * moment p (2 * j)) ≡ 0 [ZMOD (p : ℤ) ^ 2] := by
      refine Int.ModEq.sum_zero fun j hj => ?_
      have hj' := mem_range.mp hj
      have hmz : moment p (2 * j) ≡ 0 [ZMOD (p : ℤ) ^ 2] := by
        have hd : (p : ℤ) ^ 2 ∣ ((p : ℤ) - (2 * j : ℕ)) ^ 2 * (p.choose (2 * j) : ℤ) ^ 2 := by
          rcases eq_or_ne j 0 with rfl | hne
          · simp
          · obtain ⟨q, hq⟩ := hp.dvd_choose_self (by omega) (by omega : 2 * j < p)
            exact ⟨((p : ℤ) - (2 * j : ℕ)) ^ 2 * (q : ℤ) ^ 2, by rw [hq]; push_cast; ring⟩
        have h := hd.modEq_zero_int; rw [← weighted_tel] at h
        rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]
        have hu : IsUnit ((2 * j + 1 : ℕ) : Z p) := (ZMod.isUnit_iff_coprime _ _).mpr
          (((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm).pow_right 2)
        apply hu.mul_left_cancel
        have hh := (ZMod.intCast_eq_intCast_iff _ _ (p ^ 2)).mpr (by simpa only [Nat.cast_pow] using h)
        push_cast at hh ⊢; simpa using hh
      simpa only [mul_zero] using hmz.mul_left (C j)
    have hc : C m ≡ (-1) ^ m [ZMOD (p : ℤ)] := (ZMod.intCast_eq_intCast_iff _ _ p).mp
      (by simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one] using C_sign he)
    have hp' : C m * (p : ℤ) ≡ (p : ℤ) * (-1) ^ m [ZMOD (p : ℤ) ^ 2] := by
      rw [mul_comm]; simpa [pow_two] using hc.mul_left' (c := (p : ℤ))
    rw [sum_range_succ, hlast]; simpa only [zero_add] using hz.add hp'
  have hsq : (∑ j ∈ range (m + 1), (20 * (j : ℤ) + 7) * C j * (∑ n ∈ range p, (n.choose (2 * j) : ℤ) ^ 2)) ≡
      ∑ j ∈ range (m + 1), (20 * (j : ℤ) + 7) * V p j [ZMOD (p : ℤ) ^ 2] :=
    Int.ModEq.sum fun j hj => by
      unfold V; rw [← mul_assoc]
      exact (sum_choose_sq hp hp2 (by rw [mem_range] at hj; omega)).mul_left _
  rw [hsplit, hsign]
  convert (hC.mul_left 10).add (hsq.trans (weighted_V he hm)) using 1; ring

end OMA.A179524Short

theorem OMA.solution : type_of% @OeisA179524.conjecture5 := OMA.A179524Short.main
