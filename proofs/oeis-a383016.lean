import OMAStatements.S_oeis_a383016
import Mathlib

namespace OMA.A383016Proof

open OMA.S_oeis_a383016

private lemma valCount_one (n : ℕ) : valCount n 1 = 1 := by
  unfold valCount; simp

private lemma valCount_eq_zero_of_not_dvd {n d : ℕ} (hd : 2 ≤ d) (hnd : ¬ d ∣ n) :
    valCount n d = 0 := by
  unfold valCount
  rw [if_neg (by omega), dif_neg (fun h => hnd h.1)]

private lemma valCount_step {n d : ℕ} (hd : 2 ≤ d) (hn : 0 < n) (hdvd : d ∣ n) :
    valCount n d = 1 + valCount (n / d) d := by
  conv_lhs => unfold valCount
  rw [if_neg (by omega), dif_pos ⟨hdvd, hn⟩]

/-- For a prime `p` and `j >= 1`, `valCount (p ^ e) (p ^ j) = e / j`. -/
private lemma valCount_prime_pow {p : ℕ} (hp : Nat.Prime p) {j : ℕ} (hj : 1 ≤ j) :
    ∀ e : ℕ, valCount (p ^ e) (p ^ j) = e / j := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    have hpj : 2 ≤ p ^ j := by
      have hp2 : 2 ≤ p := hp.two_le
      calc 2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj
    by_cases hje : j ≤ e
    · have hdvd : p ^ j ∣ p ^ e := pow_dvd_pow p hje
      have hpos : 0 < p ^ e := pow_pos hp.pos e
      rw [valCount_step hpj hpos hdvd]
      have hdiv : p ^ e / p ^ j = p ^ (e - j) := by
        rw [Nat.pow_div hje hp.pos]
      rw [hdiv, ih (e - j) (by omega)]
      have hq : e / j = (e - j) / j + 1 := by
        rw [Nat.div_eq_sub_div (by omega) hje]
      omega
    · have hnd : ¬ p ^ j ∣ p ^ e := by
        intro h
        have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h
        omega
      rw [valCount_eq_zero_of_not_dvd hpj hnd]
      exact (Nat.div_eq_of_lt (by omega)).symm

private lemma a382883_one : a382883 1 = 1 := by
  unfold a382883; simp

private lemma a382883_eq_neg_sum {n : ℕ} (hn : 2 ≤ n) :
    a382883 n = -∑ d ∈ n.properDivisors, (valCount n d : ℤ) * a382883 d := by
  conv_lhs => unfold a382883
  rw [if_neg (by omega)]
  congr 1
  exact Finset.sum_attach n.properDivisors (fun d => (valCount n d : ℤ) * a382883 d)

/-- Key identity: for any prime `p` and `e >= 1`, `∑_{j=1..e} ⌊e/j⌋ * a382883(p^j) = -1`. -/
private lemma sum_floor_mul_a382883_prime_pow {p : ℕ} (hp : Nat.Prime p) {e : ℕ} (he : 1 ≤ e) :
    ∑ j ∈ Finset.Icc 1 e, ((e / j : ℕ) : ℤ) * a382883 (p ^ j) = -1 := by
  have hpe2 : 2 ≤ p ^ e := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  have hrec := a382883_eq_neg_sum hpe2
  have hdiv : (p ^ e).properDivisors = (Finset.range e).image (fun j => p ^ j) := by
    ext d
    simp only [Nat.mem_properDivisors, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hdvd, hlt⟩
      rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨j, hjle, rfl⟩
      refine ⟨j, ?_, rfl⟩
      by_contra hge
      have : j = e := by omega
      subst this; omega
    · rintro ⟨j, hjlt, rfl⟩
      exact ⟨pow_dvd_pow p (by omega), Nat.pow_lt_pow_right hp.one_lt hjlt⟩
  rw [hdiv, Finset.sum_image] at hrec
  · have hrange : Finset.range e = insert 0 (Finset.Icc 1 (e - 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)] at hrec
    simp only [pow_zero, valCount_one, Nat.cast_one, a382883_one, mul_one] at hrec
    have hsplit : Finset.Icc 1 e = insert e (Finset.Icc 1 (e - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega)]
    rw [Nat.div_self (by omega), Nat.cast_one, one_mul]
    have hcongr : ∑ j ∈ Finset.Icc 1 (e - 1), ((e / j : ℕ) : ℤ) * a382883 (p ^ j) =
        ∑ j ∈ Finset.Icc 1 (e - 1), (valCount (p ^ e) (p ^ j) : ℤ) * a382883 (p ^ j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [valCount_prime_pow hp hj1 e]
    rw [hcongr]
    linarith
  · intro a _ b _ hab
    exact Nat.pow_right_injective hp.two_le hab

/-- Floor-difference identity: `⌊e/j⌋ - ⌊(e-1)/j⌋ = 1` if `j ∣ e` and `0` otherwise. -/
private lemma div_sub_pred_div {e j : ℕ} (he : 1 ≤ e) (hj : 1 ≤ j) :
    ((e / j : ℕ) : ℤ) - (((e - 1) / j : ℕ) : ℤ) = if j ∣ e then 1 else 0 := by
  by_cases hdvd : j ∣ e
  · rw [if_pos hdvd]
    rcases hdvd with ⟨q, rfl⟩
    have hq : 1 ≤ q := by
      by_contra h0
      have : q = 0 := by omega
      subst this; omega
    have h1 : j * q / j = q := Nat.mul_div_right q (by omega)
    have h2 : (j * q - 1) / j = q - 1 := by
      have hrew : j * q - 1 = j * (q - 1) + (j - 1) := by
        have h1 := Nat.mul_sub_left_distrib j q 1
        have h2 : j ≤ j * q := Nat.le_mul_of_pos_right j hq
        omega
      rw [hrew, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    rw [h1, h2]
    omega
  · rw [if_neg hdvd]
    have hmod : 0 < e % j := by
      by_contra h0
      exact hdvd (Nat.dvd_of_mod_eq_zero (by omega))
    have hdiv : (e - 1) / j = e / j := by
      have h1 := Nat.div_add_mod e j
      have h2 : e - 1 = j * (e / j) + (e % j - 1) := by omega
      have hlt : e % j - 1 < j := by
        have := Nat.mod_lt e (by omega : 0 < j)
        omega
      rw [h2, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt, add_zero]
    rw [hdiv, sub_self]

/-- For every prime `p` and every `e >= 2`, `∑_{d ∣ e} a382883(p ^ d) = 0`. -/
private lemma sum_divisors_a382883_prime_pow {p : ℕ} (hp : Nat.Prime p) {e : ℕ} (he : 2 ≤ e) :
    ∑ d ∈ e.divisors, a382883 (p ^ d) = 0 := by
  have h1 := sum_floor_mul_a382883_prime_pow hp (by omega : 1 ≤ e)
  have h2 := sum_floor_mul_a382883_prime_pow hp (by omega : 1 ≤ e - 1)
  have hsplit : Finset.Icc 1 e = insert e (Finset.Icc 1 (e - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h2' : ∑ j ∈ Finset.Icc 1 e, (((e - 1) / j : ℕ) : ℤ) * a382883 (p ^ j) = -1 := by
    rw [hsplit, Finset.sum_insert (by simp; omega)]
    rw [Nat.div_eq_of_lt (by omega), Nat.cast_zero, zero_mul, zero_add]
    exact h2
  have hdiff : ∑ j ∈ Finset.Icc 1 e,
      (((e / j : ℕ) : ℤ) - (((e - 1) / j : ℕ) : ℤ)) * a382883 (p ^ j) = 0 := by
    have hsub : ∑ j ∈ Finset.Icc 1 e,
        (((e / j : ℕ) : ℤ) - (((e - 1) / j : ℕ) : ℤ)) * a382883 (p ^ j) =
        (∑ j ∈ Finset.Icc 1 e, ((e / j : ℕ) : ℤ) * a382883 (p ^ j)) -
        (∑ j ∈ Finset.Icc 1 e, (((e - 1) / j : ℕ) : ℤ) * a382883 (p ^ j)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsub, h1, h2']; ring
  have hsum_eq : ∑ j ∈ Finset.Icc 1 e,
      (((e / j : ℕ) : ℤ) - (((e - 1) / j : ℕ) : ℤ)) * a382883 (p ^ j) =
      ∑ d ∈ e.divisors, a382883 (p ^ d) := by
    have hcongr : ∑ j ∈ Finset.Icc 1 e,
        (((e / j : ℕ) : ℤ) - (((e - 1) / j : ℕ) : ℤ)) * a382883 (p ^ j) =
        ∑ j ∈ Finset.Icc 1 e, if j ∣ e then a382883 (p ^ j) else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [div_sub_pred_div (by omega) hj1]
      split_ifs <;> ring
    rw [hcongr, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, _⟩, hdvd⟩; exact ⟨hdvd, by omega⟩
    · rintro ⟨hdvd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega), Nat.le_of_dvd (by omega) hdvd⟩, hdvd⟩
  rw [← hsum_eq, hdiff]

/-- At `e = 1`, `a382883(p) = -1` for every prime `p`. -/
private lemma a382883_prime {p : ℕ} (hp : Nat.Prime p) : a382883 p = -1 := by
  have h := sum_floor_mul_a382883_prime_pow hp (e := 1) le_rfl
  simpa using h

/-- For primes `p` and `e`, `a382883 (p ^ e) = 1`. -/
private lemma a382883_prime_pow_prime {p e : ℕ} (hp : Nat.Prime p) (he : Nat.Prime e) :
    a382883 (p ^ e) = 1 := by
  have hsum := sum_divisors_a382883_prime_pow hp he.two_le
  rw [Nat.Prime.divisors he, Finset.sum_pair he.ne_one.symm, pow_one, a382883_prime hp] at hsum
  linarith

private lemma isA383016_of_isA053810 {k : ℕ} (hk : IsA053810 k) : IsA383016 k := by
  rcases hk with ⟨p, e, hp, he, rfl⟩
  refine ⟨?_, a382883_prime_pow_prime hp he⟩
  exact Nat.one_le_pow e p hp.pos

private lemma infinite_isA053810 : {k : ℕ | IsA053810 k}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n => (Nat.nth Nat.Prime n) ^ 2) ?_ ?_
  · intro a b hab
    have hpow : Nat.nth Nat.Prime a = Nat.nth Nat.Prime b := by
      nlinarith
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective hpow
  · intro n
    exact ⟨Nat.nth Nat.Prime n, 2, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n,
      Nat.prime_two, rfl⟩

private lemma infinite_isA383016 : {k : ℕ | IsA383016 k}.Infinite :=
  infinite_isA053810.mono fun _ hk => isA383016_of_isA053810 hk

theorem solve :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ n : ℕ, 1 ≤ n → 1 ≤ f n ∧ a383016 (f n) = a053810 n := by
  classical
  let f : ℕ → ℕ := fun n =>
    if n = 0 then 0 else Nat.count IsA383016 (Nat.nth IsA053810 (n - 1)) + 1
  have hmem : ∀ m : ℕ, IsA383016 (Nat.nth IsA053810 m) := fun m =>
    isA383016_of_isA053810 (Nat.nth_mem_of_infinite infinite_isA053810 m)
  refine ⟨f, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a = 0
    · subst ha
      simp only [f, ↓reduceIte, show b ≠ 0 by omega]
      omega
    · have hb : b ≠ 0 := by omega
      simp only [f, ha, hb, ↓reduceIte]
      have hlt : Nat.nth IsA053810 (a - 1) < Nat.nth IsA053810 (b - 1) :=
        Nat.nth_strictMono infinite_isA053810 (by omega)
      have hcnt : Nat.count IsA383016 (Nat.nth IsA053810 (a - 1)) <
          Nat.count IsA383016 (Nat.nth IsA053810 (b - 1)) :=
        Nat.count_strict_mono (hmem (a - 1)) hlt
      omega
  · intro n hn
    have hne : n ≠ 0 := by omega
    refine ⟨by simp only [f, hne, ↓reduceIte]; omega, ?_⟩
    simp only [f, a383016, a053810, hne, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    exact Nat.nth_count (hmem (n - 1))

end OMA.A383016Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a383016.main :=
  OMA.A383016Proof.solve
