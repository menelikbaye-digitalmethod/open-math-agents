import FormalConjectures.OEIS.«179537»
import Mathlib

/-!
Supercongruence `∑_{k < p} (42 k + 37) (-1)^k a_k ≡ p (21 (p/7) + 16) (mod p²)` (OEIS A179537 Conjecture 4).
Specialises the column-telescoping recurrences directly to `ZMod (p²)` and shares the binomial
identities and boundary-vanishing lemma across the unweighted and weighted sums.
-/

namespace Sun179537C4

open Finset

private abbrev Z (p : ℕ) := ZMod (p ^ 2)

private lemma chooseAcross {R : Type*} [CommRing R] (n m : ℕ) :
    ((m : R) + 1) * (n.choose (m + 1) : R) = ((n : R) - m) * (n.choose m : R) := by
  by_cases h : m ≤ n
  · have e := congrArg (fun t : ℕ => (t : R)) (Nat.choose_succ_right_eq n m)
    push_cast [h] at e; linear_combination e
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < m), Nat.choose_eq_zero_of_lt (by omega : n < m + 1)]

private lemma chooseUp {R : Type*} [CommRing R] (n m : ℕ) :
    ((n : R) + 1 - m) * ((n + 1).choose m : R) = ((n : R) + 1) * (n.choose m : R) := by
  by_cases h : m ≤ n + 1
  · have e := congrArg (fun t : ℕ => (t : R)) (Nat.choose_mul_succ_eq n m)
    push_cast [h] at e; linear_combination -e
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < m), Nat.choose_eq_zero_of_lt (by omega : n + 1 < m)]

private lemma chooseAcross2 {R : Type*} [CommRing R] (n m : ℕ) :
    ((m : R) + 1) * ((m : R) + 2) * (n.choose (m + 2) : R) =
      ((n : R) - m - 1) * ((n : R) - m) * (n.choose m : R) := by
  have c₁ := chooseAcross (R := R) n m; have c₂ := chooseAcross (R := R) n (m + 1); push_cast at c₂
  linear_combination ((m : R) + 1) * c₂ + ((n : R) - m - 1) * c₁

private lemma unitBelow {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : 0 < i) (h : i < p) :
    IsUnit (i : Z p) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).2 fun hd =>
    (Nat.not_le_of_gt h) (Nat.le_of_dvd hi hd)

private lemma bndZero {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (((p : Z p) - m) * (p.choose m : Z p)) ^ 2 = 0 := by
  have he := chooseUp (R := Z p) (p - 1) m
  rw [← Nat.cast_add_one, show p - 1 + 1 = p by have := hp.pos; omega] at he
  rw [he, mul_pow, show (p : Z p) ^ 2 = 0 from
    (Nat.cast_pow (α := Z p) p 2).symm.trans (ZMod.natCast_self (p ^ 2)), zero_mul]

private def altCol (p N m : ℕ) : Z p :=
  ∑ n ∈ range N, (-1 : Z p) ^ n * (n.choose m : Z p) ^ 2

private def wtCol (p N m : ℕ) : Z p :=
  ∑ n ∈ range N, (-1 : Z p) ^ n * (2 * (n : Z p) - m + 1) * (n.choose m : Z p) ^ 2

private lemma altTelescope (p N m : ℕ) :
    ((m : Z p) + 1) ^ 2 * ((m : Z p) + 2) *
        (4 * ((m : Z p) + 2) * altCol p N (m + 2) + ((m : Z p) + 1) * altCol p N m) =
      -(-1 : Z p) ^ N * (((N : Z p) - m) * (N.choose m : Z p)) ^ 2 *
        (2 * (N : Z p) ^ 2 - (6 * (m : Z p) + 8) * N + (5 * (m : Z p) + 8) * (m + 1)) := by
  induction N with
  | zero => cases m <;> simp [altCol, Nat.choose]
  | succ N ih =>
    simp only [altCol, sum_range_succ] at ih ⊢
    have hup := chooseUp (R := Z p) N m
    have hc := congrArg (fun t : Z p => t ^ 2) (chooseAcross2 (R := Z p) N m)
    push_cast; rw [hup, pow_succ (-1 : Z p)]
    linear_combination ih + 4 * (-1 : Z p) ^ N * hc

private lemma wtTelescope (p N m : ℕ) :
    ((m : Z p) + 1) * ((m : Z p) + 2) ^ 2 *
        (4 * ((m : Z p) + 1) * wtCol p N (m + 2) + ((m : Z p) + 2) * wtCol p N m) =
      -(-1 : Z p) ^ N * (((N : Z p) - m) * (N.choose m : Z p)) ^ 2 *
        (4 * (N : Z p) ^ 3 - (14 * (m : Z p) + 20) * N ^ 2 +
          (16 * (m : Z p) ^ 2 + 44 * m + 28) * N - (5 * (m : Z p) ^ 3 + 18 * m ^ 2 + 18 * m + 4)) := by
  induction N with
  | zero => cases m <;> simp [wtCol, Nat.choose]
  | succ N ih =>
    simp only [wtCol, sum_range_succ] at ih ⊢
    have hup := chooseUp (R := Z p) N m
    have hc := congrArg (fun t : Z p => t ^ 2) (chooseAcross2 (R := Z p) N m)
    push_cast at ih ⊢; rw [hup, pow_succ (-1 : Z p)]
    linear_combination ih + 4 * (-1 : Z p) ^ N * (2 * (N : Z p) - m - 1) * hc

private lemma altTransform {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ) (hj : 2 * j < p) :
    (-16 : Z p) ^ j * altCol p p (2 * j) = ((2 * j).choose j : Z p) := by
  induction j with
  | zero => simp [altCol, neg_one_geom_sum, Nat.not_even_iff_odd.mpr (hp.odd_of_ne_two hp2)]
  | succ j ih =>
    have u₁ := unitBelow hp (i := 2 * j + 1) (by omega) (by omega)
    have u₂ := unitBelow hp (i := 2 * j + 2) (by omega) (by omega)
    push_cast at u₁ u₂
    have hrec : 4 * ((2 * j : Z p) + 2) * altCol p p (2 * j + 2) +
        ((2 * j : Z p) + 1) * altCol p p (2 * j) = 0 := by
      apply ((u₁.pow 2).mul u₂).mul_left_cancel
      have ht := altTelescope p p (2 * j); have hb := bndZero hp (2 * j); push_cast at ht hb
      rw [mul_zero, ht, hb]; ring
    have hc := congrArg (fun t : ℕ => (t : Z p)) (Nat.succ_mul_centralBinom_succ j)
    simp only [Nat.centralBinom] at hc
    have hu := unitBelow hp (i := j + 1) (by omega) (by omega)
    push_cast at hu hc
    apply hu.mul_left_cancel
    rw [show 2 * (j + 1) = 2 * j + 2 by omega] at hc ⊢
    rw [pow_succ (-16 : Z p) j]
    linear_combination -2 * (-16 : Z p) ^ j * hrec + 2 * (2 * (j : Z p) + 1) * ih (by omega) - hc

private lemma wtTransform {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ) (hj : 2 * j < p) :
    ((2 * j).choose j : Z p) * wtCol p p (2 * j) = (p : Z p) * (-1) ^ j := by
  induction j with
  | zero =>
    have h0 : ∀ N, wtCol p N 0 = -(-1 : Z p) ^ N * N := fun N => by
      induction N with
      | zero => simp [wtCol]
      | succ k ih =>
        simp only [wtCol, sum_range_succ, Nat.cast_zero, sub_zero, Nat.choose_zero_right,
          Nat.cast_one, one_pow, mul_one] at ih ⊢
        rw [ih, pow_succ (-1 : Z p)]; push_cast; ring
    simp [h0, (hp.odd_of_ne_two hp2).neg_one_pow]
  | succ j ih =>
    have u₁ := unitBelow hp (i := 2 * j + 1) (by omega) (by omega)
    have u₂ := unitBelow hp (i := 2 * j + 2) (by omega) (by omega)
    push_cast at u₁ u₂
    have hrec : 4 * ((2 * j : Z p) + 1) * wtCol p p (2 * j + 2) +
        ((2 * j : Z p) + 2) * wtCol p p (2 * j) = 0 := by
      apply (u₁.mul (u₂.pow 2)).mul_left_cancel
      have ht := wtTelescope p p (2 * j); have hb := bndZero hp (2 * j); push_cast at ht hb
      rw [mul_zero, ht, hb]; ring
    have hc := congrArg (fun t : ℕ => (t : Z p)) (Nat.succ_mul_centralBinom_succ j)
    simp only [Nat.centralBinom] at hc
    have hu := unitBelow hp (i := j + 1) (by omega) (by omega)
    have h2 := unitBelow hp (i := 2) (by omega) (by have := hp.two_le; omega)
    push_cast at hu h2 hc
    apply (h2.mul hu).mul_left_cancel
    rw [show 2 * (j + 1) = 2 * j + 2 by omega] at hc ⊢
    rw [pow_succ (-1 : Z p)]
    linear_combination ((2 * j).choose j : Z p) * hrec +
      2 * wtCol p p (2 * j + 2) * hc - 2 * ((j : Z p) + 1) * ih (by omega)

private lemma half_congr (p : ℕ) [Fact p.Prime] :
    (∑ k ∈ range ((p - 1) / 2 + 1), (21 * (k : ℤ) + 8) * ((2 * k).choose k : ℤ) ^ 3) ≡
      8 * (p : ℤ) [ZMOD (p : ℤ) ^ 2] := by
  have hp : p.Prime := Fact.out
  let c (n k : ℕ) : ℤ := ((n + k).choose n : ℤ)
  have c_pascal (n k : ℕ) : c (n + 1) (k + 1) = c n (k + 1) + c (n + 1) k := by
    dsimp [c]; rw [show n + 1 + (k + 1) = (n + k + 1) + 1 by omega, Nat.choose_succ_succ]
    simp only [Nat.cast_add, show n + (k + 1) = n + k + 1 by omega, show n + 1 + k = n + k + 1 by omega]
  have c_ratio (n k : ℕ) : ((n : ℤ) + k + 1) * c n k = ((n : ℤ) + 1) * c (n + 1) k := by
    dsimp [c]; rw [show n + 1 + k = n + k + 1 by omega]
    exact_mod_cast (Nat.add_one_mul_choose_eq (n + k) n).trans (Nat.mul_comm _ _)
  have c_twice (n : ℕ) : c (n + 1) (n + 1) = 2 * c n (n + 1) := by
    have hs : c (n + 1) n = c n (n + 1) := by dsimp [c]; rw [Nat.choose_symm_add, Nat.add_comm]
    rw [c_pascal, hs]; ring
  have htel (n k : ℕ) :
      8 * (2 * ((n : ℤ) + 1) + 1) * (∑ i ∈ range k, c (n + 1) i ^ 2) -
        4 * ((n : ℤ) + 1) * (∑ i ∈ range k, c n i ^ 2) =
      4 * (2 * (k : ℤ) + 3 * ((n : ℤ) + 1)) * (c (n + 1) k - c n k) ^ 2 := by
    induction k with
    | zero => simp [c]
    | succ k ih =>
      rw [sum_range_succ, sum_range_succ, c_pascal]; push_cast
      linear_combination ih + (8 * c n k - 16 * c (n + 1) k) * c_ratio n k
  have hid : ∀ n, (∑ k ∈ range (n + 1), (21 * (k : ℤ) + 8) * c k k ^ 3) =
      4 * ((n : ℤ) + 1) * c (n + 1) (n + 1) * (∑ k ∈ range (n + 1), c n k ^ 2) := fun n => by
    induction n with
    | zero => norm_num [c]
    | succ n ih =>
      rw [sum_range_succ, ih]; push_cast
      have hs := htel n (n + 1); push_cast at hs
      have hstep : 8 * (2 * ((n : ℤ) + 1) + 1) * (∑ i ∈ range (n + 1 + 1), c (n + 1) i ^ 2) -
          4 * ((n : ℤ) + 1) * (∑ i ∈ range (n + 1), c n i ^ 2) =
          (21 * ((n : ℤ) + 1) + 8) * c (n + 1) (n + 1) ^ 2 := by
        rw [sum_range_succ]; rw [c_twice] at hs ⊢; linear_combination hs
      have hq : ((n : ℤ) + 1 + 1) * c (n + 1 + 1) (n + 1 + 1) =
          2 * (2 * ((n : ℤ) + 1) + 1) * c (n + 1) (n + 1) := by
        have hsy : c (n + 1) (n + 1 + 1) = c (n + 1 + 1) (n + 1) := by
          dsimp [c]; rw [Nat.choose_symm_add, Nat.add_comm]
        rw [c_twice, hsy]; have hr := c_ratio (n + 1) (n + 1); push_cast at hr; linear_combination -2 * hr
      linear_combination -c (n + 1) (n + 1) * hstep - 4 * (∑ k ∈ range (n + 1 + 1), c (n + 1) k ^ 2) * hq
  have hfull : (∑ k ∈ range p, (21 * (k : ℤ) + 8) * ((2 * k).choose k : ℤ) ^ 3) ≡ 8 * (p : ℤ) [ZMOD (p : ℤ) ^ 2] := by
    have hb : c p p ≡ 2 [ZMOD (p : ℤ)] := by
      simpa [c, Nat.mul_two] using Choose.choose_mul_mul_modEq_choose (p := p) (a := 2) (b := 1)
    have ht : (∑ k ∈ range p, c (p - 1) k ^ 2) ≡ 1 [ZMOD (p : ℤ)] := by
      have h := Int.sum_modEq_single (n := (p : ℤ)) (s := range p) (a := 0) (f := fun k => c (p - 1) k ^ 2)
        (by simp [hp.pos]) fun k hk hk0 => by
          rw [mem_range] at hk
          have hi : (p : ℤ) ∣ c (p - 1) k := by
            dsimp [c]; exact_mod_cast hp.dvd_choose (a := p - 1) (b := p - 1 + k) (by omega) (by omega) (by omega)
          exact Int.modEq_zero_iff_dvd.mpr (dvd_pow hi (by decide))
      simpa [c] using h
    have h' := ((hb.mul ht).mul_left 4).mul_left' (c := (p : ℤ))
    have he := hid (p - 1)
    rw [show p - 1 + 1 = p by have := hp.pos; omega, show ((p - 1 : ℕ) : ℤ) + 1 = p by have := hp.pos; omega] at he
    simpa only [← Nat.two_mul, c, mul_left_comm, mul_assoc, mul_one, pow_two] using
      (show (∑ k ∈ range p, (21 * (k : ℤ) + 8) * c k k ^ 3) ≡ 8 * (p : ℤ) [ZMOD (p : ℤ) ^ 2] by
        rw [he]; convert h' using 1 <;> ring)
  let f (k : ℕ) : ℤ := (21 * (k : ℤ) + 8) * ((2 * k).choose k : ℤ) ^ 3
  have htail : (∑ k ∈ Ico ((p - 1) / 2 + 1) p, f k) ≡ 0 [ZMOD (p : ℤ) ^ 2] := by
    refine Int.ModEq.sum_zero fun k hk => ?_
    obtain ⟨hk₁, hk₂⟩ := mem_Ico.mp hk
    obtain ⟨q, hq⟩ := hp.dvd_choose (a := k) (b := 2 * k) hk₂ (by omega) (by omega)
    exact Int.modEq_zero_iff_dvd.mpr ⟨(21 * (k : ℤ) + 8) * p * (q : ℤ) ^ 3, by simp only [f, hq, Nat.cast_mul]; ring⟩
  have hsplit := sum_range_add_sum_Ico f (show (p - 1) / 2 + 1 ≤ p by have := hp.pos; omega)
  exact ((by simpa using htail.add_left (∑ k ∈ range ((p - 1) / 2 + 1), f k) :
    (∑ k ∈ range ((p - 1) / 2 + 1), f k) + ∑ k ∈ Ico ((p - 1) / 2 + 1) p, f k ≡
      ∑ k ∈ range ((p - 1) / 2 + 1), f k [ZMOD (p : ℤ) ^ 2]).symm).trans (hsplit ▸ hfull)

private lemma centralBinom_sixteen (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    (∑ j ∈ range ((p - 1) / 2 + 1), (16 : ℤ) ^ j * ((2 * j).choose j : ℤ)) ≡
      legendreSym 7 p [ZMOD (p : ℤ)] := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp2 : p ≠ 2 := by omega
  have hodd := (Nat.Prime.mod_two_eq_one_iff_ne_two (p := p) Fact.out).2 hp2
  have hzero : 2 * ((p / 2 : ℕ) : ZMod p) + 1 = 0 := by
    simpa using congrArg (Nat.cast : ℕ → ZMod p) (show 2 * (p / 2) + 1 = p by omega)
  have hmod : ∀ j ≤ p / 2, (Nat.centralBinom j : ZMod p) = (-4 : ZMod p) ^ j * ((p / 2).choose j : ZMod p) := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj0 : ((j : ZMod p) + 1) ≠ 0 := by
        rw [← Nat.cast_one (R := ZMod p), ← Nat.cast_add, ne_eq, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      have hc := congrArg (fun t : ℕ => (t : ZMod p)) (Nat.succ_mul_centralBinom_succ j)
      have hb := congrArg (fun t : ℕ => (t : ZMod p)) (Nat.choose_succ_right_eq (p / 2) j)
      push_cast [Nat.cast_sub (by omega : j ≤ p / 2)] at hc hb
      rw [ih (by omega)] at hc
      apply mul_left_cancel₀ hj0; rw [pow_succ]
      linear_combination hc + (4 * (-4) ^ j) * hb + (2 * (-4) ^ j * ((p / 2).choose j : ZMod p)) * hzero
  rw [show (p - 1) / 2 = p / 2 by omega, ← ZMod.intCast_eq_intCast_iff]; push_cast
  have h3 : ((3 : ℤ) : ZMod p) ≠ 0 := by
    simpa only [Nat.cast_ofNat, Int.cast_ofNat] using
      (ZMod.natCast_eq_zero_iff 3 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega) : ¬ p ∣ 3)
  calc ∑ j ∈ range (p / 2 + 1), (16 : ZMod p) ^ j * ((2 * j).choose j : ZMod p)
      = ∑ j ∈ range (p / 2 + 1), (-64 : ZMod p) ^ j * ((p / 2).choose j : ZMod p) :=
        sum_congr rfl fun j hj => by
          rw [← Nat.centralBinom_eq_two_mul_choose, hmod j (Nat.le_of_lt_succ (mem_range.mp hj)),
            ← mul_assoc, ← mul_pow]; norm_num
    _ = (-63 : ZMod p) ^ (p / 2) := by
        simpa [show (-64 : ZMod p) + 1 = -63 by norm_num] using (add_pow (-64 : ZMod p) 1 (p / 2)).symm
    _ = legendreSym p (-63) := by simpa using (legendreSym.eq_pow p (-63)).symm
    _ = (legendreSym 7 p : ZMod p) := by
        rw [show (-63 : ℤ) = -7 * 3 ^ 2 by norm_num, legendreSym.mul, legendreSym.sq_one' p h3,
          mul_one, legendreSym.at_neg hp2 7, ZMod.χ₄_eq_neg_one_pow hodd,
          legendreSym.quadratic_reciprocity' (p := p) (q := 7) hp2 (by decide),
          mul_comm (p / 2) (7 / 2), pow_mul]
        norm_num

theorem main : type_of% @OeisA179537.conjecture4 := by
  intro p inst _hp7
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp : p.Prime := Fact.out
  by_cases h5 : 5 ≤ p
  · have hp2 : p ≠ 2 := by omega
    have hred : (∑ n ∈ range p, (42 * (n : ℤ) + 37) * (-1 : ℤ) ^ n * OeisA179537.a n) ≡
        2 * (∑ j ∈ range ((p - 1) / 2 + 1), (21 * (j : ℤ) + 8) * ((2 * j).choose j : ℤ) ^ 3) +
        (21 * (p : ℤ)) * (∑ j ∈ range ((p - 1) / 2 + 1), (16 : ℤ) ^ j * ((2 * j).choose j : ℤ))
          [ZMOD (p : ℤ) ^ 2] := by
      rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]; push_cast
      let f (j : ℕ) : Z p := (-16 : Z p) ^ j * ((2 * j).choose j : Z p) ^ 2
      have hrow (n : ℕ) (hn : n < p) : (OeisA179537.a n : Z p) =
          ∑ j ∈ range ((p - 1) / 2 + 1), f j * (n.choose (2 * j) : Z p) ^ 2 := by
        have h1 : (OeisA179537.a n : Z p) = ∑ j ∈ range p, f j * (n.choose (2 * j) : Z p) ^ 2 := by
          unfold OeisA179537.a; push_cast
          refine (sum_congr rfl fun j _ => ?_).trans (sum_subset (range_mono (by omega)) fun j _ hj => by
            simp [Nat.choose_eq_zero_of_lt (by rw [mem_range] at hj; omega : n < 2 * j)])
          have h := Nat.choose_mul (n := n) (k := 2 * j) (s := j) (by omega)
          rw [show 2 * j - j = j by omega] at h
          have e := congrArg (fun t : ℕ => (t : Z p)) h; push_cast at e
          dsimp only [f]; linear_combination -(-16 : Z p) ^ j * congrArg (fun t : Z p => t ^ 2) e
        rw [h1]; symm
        exact sum_subset (range_mono (by omega)) fun j _ hj => by
          simp [Nat.choose_eq_zero_of_lt (by rw [mem_range] at hj; omega : n < 2 * j)]
      calc ∑ n ∈ range p, (42 * (n : Z p) + 37) * (-1) ^ n * (OeisA179537.a n : Z p)
          = ∑ n ∈ range p, ∑ j ∈ range ((p - 1) / 2 + 1),
              ((42 * (n : Z p) + 37) * (-1) ^ n) * (f j * (n.choose (2 * j) : Z p) ^ 2) :=
            sum_congr rfl fun n hn => by rw [hrow n (mem_range.mp hn), mul_sum]
        _ = ∑ j ∈ range ((p - 1) / 2 + 1), f j *
              ∑ n ∈ range p, ((42 * (n : Z p) + 37) * (-1) ^ n) * (n.choose (2 * j) : Z p) ^ 2 := by
            rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [mul_sum]; exact sum_congr rfl fun n _ => by ring
        _ = _ := by
            rw [mul_sum, mul_sum, ← sum_add_distrib]
            refine sum_congr rfl fun j hj => ?_
            have hj' : 2 * j < p := by rw [mem_range] at hj; omega
            have he : (∑ n ∈ range p, ((42 * (n : Z p) + 37) * (-1) ^ n) * (n.choose (2 * j) : Z p) ^ 2) =
                21 * wtCol p p (2 * j) + (42 * (j : Z p) + 16) * altCol p p (2 * j) := by
              simp only [wtCol, altCol, mul_sum, ← sum_add_distrib]
              exact sum_congr rfl fun n _ => by push_cast; ring
            have hsign : (-16 : Z p) ^ j * (-1) ^ j = 16 ^ j := by rw [← mul_pow]; norm_num
            rw [he]; dsimp only [f]
            linear_combination 21 * ((2 * j).choose j : Z p) * (-16 : Z p) ^ j *
                wtTransform hp hp2 j hj' +
              (42 * (j : Z p) + 16) * ((2 * j).choose j : Z p) ^ 2 *
                altTransform hp hp2 j hj' +
              21 * ((2 * j).choose j : Z p) * (p : Z p) * hsign
    have hr := ((centralBinom_sixteen p h5).mul_left' (c := (p : ℤ))).mul_left 21
    rw [← sq] at hr; simp only [← mul_assoc] at hr
    have h := hred.trans (((half_congr p).mul_left 2).add hr)
    convert h using 1; ring
  · have h23 : p = 2 ∨ p = 3 := by
      have := hp.two_le; have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
      omega
    rcases h23 with rfl | rfl <;>
      norm_num [sum_range_succ, OeisA179537.a_0, OeisA179537.a_1, OeisA179537.a_2, Int.ModEq]

end Sun179537C4

theorem OMA.solution : type_of% @OeisA179537.conjecture4 := Sun179537C4.main
