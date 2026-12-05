import OMAReductions.R_oeis_a109326_R1
import Mathlib

/-!
# Lower bound for the greedy palindrome representation count (OEIS A109326)

We prove `OMA.R_oeis_a109326_R1.H2`: for every `n > 2` and every positive integer `m` with
`numPal m = n`, we have `(∑ k ∈ Finset.range (n - 2), 10 ^ (2 ^ k + 1)) + n - 82 ≤ m`.

The proof proceeds by induction on `n ≥ 3`:
1. Base case `n = 3`: `f 3 = 21`, and for all `0 < m < 21` a finite check gives `numPal m ≠ 3`.
2. Palindrome gap bound: for every `h ≥ 1` and `x < 10 ^ (2 * h + 1)`, reflecting the upper
   half of the base-10 digits of `x` (or decrementing the upper half by `1`) produces a palindrome
   `p ≤ x` with `x - p < 11 * 10 ^ (h - 1)`, so `step x < 11 * 10 ^ (h - 1)`.
3. Induction step (`n → n + 1`, `n ≥ 3`): if `numPal m = n + 1`, then `numPal (step m) = n`, so
   `11 * 10 ^ (h - 1) ≤ f n ≤ step m` where `h = 2 ^ (n - 3)`. The gap bound forces
   `10 ^ (2 * h + 1) ≤ m`, and since `step (10 ^ (2 * h + 1)) ≤ 1 < f n`, we must have
   `10 ^ (2 * h + 1) + 1 ≤ m`. Because `10 ^ (2 * h + 1) + 1` is a palindrome,
   `lp m ≥ 10 ^ (2 * h + 1) + 1`, yielding `m = lp m + step m ≥ (10 ^ (2 * h + 1) + 1) + f n = f (n + 1)`.
-/

open OMA.S_oeis_a109326

namespace A109326H2Proof

private def f (n : ℕ) : ℕ :=
  (∑ k ∈ Finset.range (n - 2), 10 ^ (2 ^ k + 1)) + n - 82

private lemma isPal_zero : IsPal 0 := by
  unfold IsPal
  simp

private lemma isPal_one : IsPal 1 := by
  unfold IsPal
  decide

private lemma lp_le (x : ℕ) : lp x ≤ x :=
  Nat.findGreatest_le x

private lemma le_lp_of_isPal {p x : ℕ} (hp : IsPal p) (hpx : p ≤ x) : p ≤ lp x :=
  Nat.le_findGreatest hpx hp

private lemma lp_pos {x : ℕ} (hx : 0 < x) : 0 < lp x := by
  have h1 : 1 ≤ lp x := le_lp_of_isPal isPal_one hx
  omega

private lemma step_lt {x : ℕ} (hx : 0 < x) : step x < x := by
  unfold step
  have hpos := lp_pos hx
  have hle := lp_le x
  omega

private lemma step_zero : step 0 = 0 := by
  unfold step
  have hle := lp_le 0
  omega

private lemma step_le_sub_of_isPal {p x : ℕ} (hp : IsPal p) (hpx : p ≤ x) : step x ≤ x - p := by
  unfold step
  have h := le_lp_of_isPal hp hpx
  omega

private lemma exists_iterate_step_eq_zero : ∀ m : ℕ, ∃ k : ℕ, step^[k] m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨0, rfl⟩
    · obtain ⟨k, hk⟩ := ih (step m) (step_lt hm)
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply, hk]

private lemma numPal_zero : numPal 0 = 0 := by
  unfold numPal
  have h0 : 0 ∈ {k : ℕ | step^[k] 0 = 0} := rfl
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)

private lemma numPal_eq_succ {m : ℕ} (hm : 0 < m) : numPal m = numPal (step m) + 1 := by
  unfold numPal
  set S := {k : ℕ | step^[k] m = 0}
  set T := {k : ℕ | step^[k] (step m) = 0}
  have hTne : T.Nonempty := exists_iterate_step_eq_zero (step m)
  have hSne : S.Nonempty := exists_iterate_step_eq_zero m
  have h1 : sInf S ≤ sInf T + 1 := by
    apply Nat.sInf_le
    show step^[sInf T + 1] m = 0
    rw [Function.iterate_succ_apply]
    exact Nat.sInf_mem hTne
  have hSpos : 0 < sInf S := by
    by_contra h0
    have hz : sInf S = 0 := by omega
    have hmem : 0 ∈ S := hz ▸ Nat.sInf_mem hSne
    change step^[0] m = 0 at hmem
    simp at hmem
    omega
  have h2 : sInf T ≤ sInf S - 1 := by
    apply Nat.sInf_le
    show step^[sInf S - 1] (step m) = 0
    have hmem := Nat.sInf_mem hSne
    have hsplit : sInf S = (sInf S - 1) + 1 := by omega
    change step^[sInf S] m = 0 at hmem
    rw [hsplit, Function.iterate_succ_apply] at hmem
    exact hmem
  omega

private lemma ofDigits_replicate_zero (k : ℕ) :
    Nat.ofDigits 10 (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate_succ, Nat.ofDigits, ih]

private lemma ofDigits_replicate_nine (k : ℕ) :
    Nat.ofDigits 10 (List.replicate k 9) = 10 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits, ih, pow_succ']
    have h1 : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by omega)
    omega

private lemma ofDigits_append_pow (l1 l2 : List ℕ) :
    Nat.ofDigits 10 (l1 ++ l2) = Nat.ofDigits 10 l1 + 10 ^ l1.length * Nat.ofDigits 10 l2 := by
  induction l1 with
  | nil => simp [Nat.ofDigits]
  | cons a t ih =>
    simp only [List.cons_append, Nat.ofDigits, List.length_cons, ih]
    ring

private lemma isPal_pow_add_one {d : ℕ} (hd : 1 ≤ d) : IsPal (10 ^ d + 1) := by
  let l : List ℕ := 1 :: (List.replicate (d - 1) 0 ++ [1])
  have hof : Nat.ofDigits 10 l = 10 ^ d + 1 := by
    dsimp [l]
    rw [Nat.ofDigits, ofDigits_append_pow, ofDigits_replicate_zero]
    simp [Nat.ofDigits]
    have hpow : 10 * 10 ^ (d - 1) = 10 ^ d := by
      conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    omega
  have hlt : ∀ x ∈ l, x < 10 := by
    intro x hx
    simp only [l, List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | ⟨_, rfl⟩ | rfl <;> omega
  have hlast : ∀ hne : l ≠ [], l.getLast hne ≠ 0 := by
    intro hne
    have hlast_eq : l.getLast hne = 1 := by
      dsimp [l]
      rw [List.getLast_cons (by simp)]
      rw [List.getLast_append_of_ne_nil _ (by simp)]
      simp
    rw [hlast_eq]
    omega
  have hdig : Nat.digits 10 (10 ^ d + 1) = l := by
    rw [← hof]
    exact Nat.digits_ofDigits 10 (by omega) l hlt hlast
  unfold IsPal
  rw [hdig]
  dsimp [l]
  simp [List.reverse_cons, List.reverse_append, List.reverse_replicate]

private lemma isPal_pow_sub_one {d : ℕ} (_hd : 1 ≤ d) : IsPal (10 ^ d - 1) := by
  let l : List ℕ := List.replicate d 9
  have hof : Nat.ofDigits 10 l = 10 ^ d - 1 := ofDigits_replicate_nine d
  have hlt : ∀ x ∈ l, x < 10 := by
    intro x hx
    simp only [l, List.mem_replicate] at hx
    omega
  have hlast : ∀ hne : l ≠ [], l.getLast hne ≠ 0 := by
    intro hne
    have hmem : l.getLast hne ∈ l := List.getLast_mem hne
    simp only [l, List.mem_replicate] at hmem
    rcases hmem with ⟨_, h9⟩
    rw [h9]
    omega
  have hdig : Nat.digits 10 (10 ^ d - 1) = l := by
    rw [← hof]
    exact Nat.digits_ofDigits 10 (by omega) l hlt hlast
  unfold IsPal
  rw [hdig]
  simp [l]

private lemma isPal_of_lt_ten {x : ℕ} (hx : x < 10) : IsPal x := by
  rcases Nat.eq_zero_or_pos x with rfl | hpos
  · exact isPal_zero
  · have hdig : Nat.digits 10 x = [x] := by
      have hof : Nat.ofDigits 10 [x] = x := by simp [Nat.ofDigits]
      rw [← hof]
      exact Nat.digits_ofDigits 10 (by omega) [x] (by simp; omega) (by simp; omega)
    unfold IsPal
    rw [hdig]
    simp

private def padDigits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, u => (u % 10) :: padDigits k (u / 10)

private def revN : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, u => (u % 10) * 10 ^ k + revN k (u / 10)

private lemma padDigits_length (k u : ℕ) : (padDigits k u).length = k := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => simp [padDigits, ih]

private lemma padDigits_lt (k u : ℕ) : ∀ x ∈ padDigits k u, x < 10 := by
  induction k generalizing u with
  | zero => intro x hx; simp [padDigits] at hx
  | succ k ih =>
    intro x hx
    simp only [padDigits, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.mod_lt u (by omega)
    · exact ih (u / 10) x hx

private lemma ofDigits_padDigits (k u : ℕ) :
    Nat.ofDigits 10 (padDigits k u) = u % 10 ^ k := by
  induction k generalizing u with
  | zero => simp [padDigits, Nat.mod_one]
  | succ k ih =>
    simp only [padDigits, Nat.ofDigits, Nat.cast_id, ih, pow_succ']
    have hdiv := Nat.div_add_mod (u / 10) (10 ^ k)
    have hdiv2 := Nat.div_add_mod u 10
    have hlt1 : u % 10 < 10 := Nat.mod_lt u (by omega)
    have hlt2 : (u / 10) % 10 ^ k < 10 ^ k := Nat.mod_lt _ (by positivity)
    have hu : u = (10 * 10 ^ k) * (u / 10 / 10 ^ k) + (u % 10 + 10 * ((u / 10) % 10 ^ k)) := by
      linarith
    have hlt : u % 10 + 10 * ((u / 10) % 10 ^ k) < 10 * 10 ^ k := by omega
    conv_rhs => rw [hu, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma ofDigits_padDigits_reverse (k u : ℕ) :
    Nat.ofDigits 10 (padDigits k u).reverse = revN k u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    simp only [padDigits, List.reverse_cons, ofDigits_append_pow, List.length_reverse,
      padDigits_length, ih, revN, Nat.ofDigits, Nat.cast_id, mul_zero, add_zero]
    ring

private lemma padDigits_getLast {k u : ℕ} (hk : 1 ≤ k) (hne : padDigits k u ≠ []) :
    (padDigits k u).getLast hne = u / 10 ^ (k - 1) % 10 := by
  induction k generalizing u with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [padDigits]
    · have hne' : padDigits k (u / 10) ≠ [] := by
        intro h
        have hlen := padDigits_length k (u / 10)
        rw [h] at hlen
        simp at hlen
        omega
      have hstep : (padDigits (k + 1) u).getLast hne = (padDigits k (u / 10)).getLast hne' := by
        simp [padDigits, List.getLast_cons hne']
      rw [hstep, ih hkpos hne', Nat.div_div_eq_div_mul]
      have hpow : 10 * 10 ^ (k - 1) = 10 ^ (k + 1 - 1) := by
        rw [Nat.add_sub_cancel]
        conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      rw [hpow]

private lemma revN_lt (k u : ℕ) : revN k u < 10 ^ k := by
  induction k generalizing u with
  | zero => simp [revN]
  | succ k ih =>
    simp only [revN, pow_succ']
    have hm : u % 10 ≤ 9 := by omega
    have hih := ih (u / 10)
    have hmul : (u % 10) * 10 ^ k ≤ 9 * 10 ^ k := Nat.mul_le_mul_right (10 ^ k) hm
    omega

private lemma revN_step_le {k a : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) :
    revN k a ≤ revN k (a - 1) + 10 ^ (k - 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega) with ⟨k', rfl⟩
  simp only [revN, Nat.succ_sub_one]
  by_cases hmod : a % 10 = 0
  · have hsub_mod : (a - 1) % 10 = 9 := by omega
    have hlt : revN k' (a / 10) < 10 ^ k' := revN_lt k' (a / 10)
    rw [hmod, hsub_mod]
    have h1 : 1 * 10 ^ k' ≤ 9 * 10 ^ k' := Nat.mul_le_mul_right (10 ^ k') (by omega)
    omega
  · have hsub_mod : (a - 1) % 10 = a % 10 - 1 := by omega
    have hsub_div : (a - 1) / 10 = a / 10 := by omega
    rw [hsub_mod, hsub_div]
    have hm : 1 ≤ a % 10 := by omega
    have hmul : (a % 10) * 10 ^ k' = (a % 10 - 1) * 10 ^ k' + 10 ^ k' := by
      have : a % 10 = (a % 10 - 1) + 1 := by omega
      conv_lhs => rw [this]
      ring
    omega

private lemma isPal_even {k A : ℕ} (hk : 1 ≤ k) (hlo : 10 ^ (k - 1) ≤ A) (hhi : A < 10 ^ k) :
    IsPal (A * 10 ^ k + revN k A) := by
  let l := (padDigits k A).reverse ++ padDigits k A
  have hof : Nat.ofDigits 10 l = A * 10 ^ k + revN k A := by
    dsimp [l]
    rw [ofDigits_append_pow, List.length_reverse, padDigits_length,
      ofDigits_padDigits_reverse, ofDigits_padDigits, Nat.mod_eq_of_lt hhi]
    ring
  have hlt : ∀ x ∈ l, x < 10 := by
    intro x hx
    simp only [l, List.mem_append, List.mem_reverse] at hx
    rcases hx with hx | hx <;> exact padDigits_lt k A x hx
  have hlast : ∀ hne : l ≠ [], l.getLast hne ≠ 0 := by
    intro hne
    have hne2 : padDigits k A ≠ [] := by
      intro h
      have hlen := padDigits_length k A
      rw [h] at hlen
      simp at hlen
      omega
    have hgl : l.getLast hne = (padDigits k A).getLast hne2 := by
      dsimp [l]
      exact List.getLast_append_of_ne_nil _ hne2
    rw [hgl, padDigits_getLast hk hne2]
    have hq_pos : 1 ≤ A / 10 ^ (k - 1) := (Nat.le_div_iff_mul_le (by positivity)).2 (by simpa using hlo)
    have hq_lt : A / 10 ^ (k - 1) < 10 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      have hpow : 10 * 10 ^ (k - 1) = 10 ^ k := by
        conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      omega
    rw [Nat.mod_eq_of_lt hq_lt]
    omega
  have hdig : Nat.digits 10 (A * 10 ^ k + revN k A) = l := by
    rw [← hof]
    exact Nat.digits_ofDigits 10 (by omega) l hlt hlast
  unfold IsPal
  rw [hdig]
  simp [l]

private lemma isPal_odd {k A : ℕ} (hk : 1 ≤ k) (hlo : 10 ^ k ≤ A) (hhi : A < 10 ^ (k + 1)) :
    IsPal (A * 10 ^ k + revN k (A / 10)) := by
  let u := A / 10
  let m := A % 10
  have hu_lo : 10 ^ (k - 1) ≤ u := by
    dsimp [u]
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hpow : 10 ^ (k - 1) * 10 = 10 ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    omega
  have hu_hi : u < 10 ^ k := by
    dsimp [u]
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have hpow : 10 ^ k * 10 = 10 ^ (k + 1) := by rw [pow_succ]
    omega
  let l := (padDigits k u).reverse ++ m :: padDigits k u
  have hof : Nat.ofDigits 10 l = A * 10 ^ k + revN k u := by
    dsimp [l]
    rw [ofDigits_append_pow, List.length_reverse, padDigits_length,
      ofDigits_padDigits_reverse, Nat.ofDigits, ofDigits_padDigits, Nat.mod_eq_of_lt hu_hi]
    have hA : m + 10 * u = A := by
      dsimp [m, u]
      omega
    simp only [Nat.cast_id]
    rw [hA]
    ring
  have hlt : ∀ x ∈ l, x < 10 := by
    intro x hx
    simp only [l, List.mem_append, List.mem_reverse, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact padDigits_lt k u x hx
    · exact Nat.mod_lt A (by omega)
    · exact padDigits_lt k u x hx
  have hlast : ∀ hne : l ≠ [], l.getLast hne ≠ 0 := by
    intro hne
    have hne2 : padDigits k u ≠ [] := by
      intro h
      have hlen := padDigits_length k u
      rw [h] at hlen
      simp at hlen
      omega
    have hgl : l.getLast hne = (padDigits k u).getLast hne2 := by
      dsimp [l]
      rw [List.getLast_append_of_ne_nil _ (by simp)]
      exact List.getLast_cons hne2
    rw [hgl, padDigits_getLast hk hne2]
    have hq_pos : 1 ≤ u / 10 ^ (k - 1) := (Nat.le_div_iff_mul_le (by positivity)).2 (by simpa using hu_lo)
    have hq_lt : u / 10 ^ (k - 1) < 10 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      have hpow : 10 * 10 ^ (k - 1) = 10 ^ k := by
        conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      omega
    rw [Nat.mod_eq_of_lt hq_lt]
    omega
  have hdig : Nat.digits 10 (A * 10 ^ k + revN k u) = l := by
    rw [← hof]
    exact Nat.digits_ofDigits 10 (by omega) l hlt hlast
  unfold IsPal
  rw [hdig]
  dsimp [l]
  simp [List.reverse_append, List.reverse_cons]

private lemma step_lt_of_lt_pow {h x : ℕ} (hh : 1 ≤ h) (hx : x < 10 ^ (2 * h + 1)) :
    step x < 11 * 10 ^ (h - 1) := by
  have h10pos : 1 ≤ 10 ^ (h - 1) := Nat.one_le_pow _ 10 (by omega)
  by_cases hx10 : x < 10
  · have hpal := isPal_of_lt_ten hx10
    have hst : step x = 0 := by
      have := step_le_sub_of_isPal hpal le_rfl
      omega
    omega
  · have hxpos : 0 < x := by omega
    set d := Nat.log 10 x
    have hd_ge1 : 1 ≤ d := by
      have := (Nat.le_log_iff_pow_le (by omega) (by omega : x ≠ 0)).2 (by omega : 10 ^ 1 ≤ x)
      exact this
    have hd_le : d ≤ 2 * h := by
      have hlt : d < 2 * h + 1 := (Nat.log_lt_iff_lt_pow (by omega) (by omega : x ≠ 0)).2 hx
      omega
    have hx_lo : 10 ^ d ≤ x := Nat.pow_log_le_self 10 (by omega)
    have hx_hi : x < 10 ^ (d + 1) := Nat.lt_pow_succ_log_self (by omega) x
    set L := d + 1
    set half := L / 2
    have hhalf_ge1 : 1 ≤ half := by omega
    have hhalf_le : half ≤ h := by omega
    have hpow_mono : 10 ^ (half - 1) ≤ 10 ^ (h - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow_half : 10 ^ half = 10 * 10 ^ (half - 1) := by
      conv_lhs => rw [show half = (half - 1) + 1 by omega, pow_succ']
    by_cases heq : x = 10 ^ d
    · have hpal : IsPal (10 ^ d - 1) := isPal_pow_sub_one hd_ge1
      have hst := step_le_sub_of_isPal hpal (by omega : 10 ^ d - 1 ≤ x)
      omega
    · set A := x / 10 ^ half
      have hAx_lo : A * 10 ^ half ≤ x := Nat.div_mul_le_self x (10 ^ half)
      have hAx_hi : x < A * 10 ^ half + 10 ^ half := by
        have hrem : A * 10 ^ half + x % 10 ^ half = x := by
          dsimp [A]
          rw [Nat.mul_comm]
          exact Nat.div_add_mod x (10 ^ half)
        have hmod := Nat.mod_lt x (by positivity : 0 < 10 ^ half)
        omega
      by_cases hpar : L % 2 = 0
      · have hL : L = 2 * half := by omega
        have hd_eq : d = 2 * half - 1 := by omega
        have hA_lo : 10 ^ (half - 1) ≤ A := by
          dsimp [A]
          rw [Nat.le_div_iff_mul_le (by positivity)]
          have hpow : 10 ^ (half - 1) * 10 ^ half = 10 ^ d := by
            rw [← pow_add, show half - 1 + half = d by omega]
          omega
        have hA_hi : A < 10 ^ half := by
          dsimp [A]
          rw [Nat.div_lt_iff_lt_mul (by positivity)]
          have hpow : 10 ^ half * 10 ^ half = 10 ^ (d + 1) := by
            rw [← pow_add, show half + half = d + 1 by omega]
          rw [hpow]
          exact hx_hi
        by_cases hA_min : A = 10 ^ (half - 1)
        · have hpal : IsPal (10 ^ d + 1) := isPal_pow_add_one hd_ge1
          have hst := step_le_sub_of_isPal hpal (by omega : 10 ^ d + 1 ≤ x)
          have hpow : A * 10 ^ half = 10 ^ d := by
            rw [hA_min, ← pow_add, show half - 1 + half = d by omega]
          omega
        · let P := A * 10 ^ half + revN half A
          have hP_pal : IsPal P := isPal_even hhalf_ge1 hA_lo hA_hi
          by_cases hPx : P ≤ x
          · have hst := step_le_sub_of_isPal hP_pal hPx
            have hrev_ge : 0 ≤ revN half A := Nat.zero_le _
            omega
          · let P' := (A - 1) * 10 ^ half + revN half (A - 1)
            have hP'_pal : IsPal P' := isPal_even hhalf_ge1 (by omega) (by omega)
            have hrev' : revN half (A - 1) < 10 ^ half := revN_lt half (A - 1)
            have hP'_le : P' ≤ x := by
              dsimp [P']
              have hmul : (A - 1) * 10 ^ half + 10 ^ half = A * 10 ^ half := by
                have : A = (A - 1) + 1 := by omega
                conv_rhs => rw [this]
                ring
              omega
            have hst := step_le_sub_of_isPal hP'_pal hP'_le
            have hrev_diff : revN half A ≤ revN half (A - 1) + 10 ^ (half - 1) :=
              revN_step_le hhalf_ge1 (by omega)
            have hmul : (A - 1) * 10 ^ half + 10 ^ half = A * 10 ^ half := by
              have : A = (A - 1) + 1 := by omega
              conv_rhs => rw [this]
              ring
            omega
      · have hL : L = 2 * half + 1 := by omega
        have hd_eq : d = 2 * half := by omega
        have hA_lo : 10 ^ half ≤ A := by
          dsimp [A]
          rw [Nat.le_div_iff_mul_le (by positivity)]
          have hpow : 10 ^ half * 10 ^ half = 10 ^ d := by
            rw [← pow_add, show half + half = d by omega]
          omega
        have hA_hi : A < 10 ^ (half + 1) := by
          dsimp [A]
          rw [Nat.div_lt_iff_lt_mul (by positivity)]
          have hpow : 10 ^ (half + 1) * 10 ^ half = 10 ^ (d + 1) := by
            rw [← pow_add, show half + 1 + half = d + 1 by omega]
          rw [hpow]
          exact hx_hi
        by_cases hA_min : A = 10 ^ half
        · have hpal : IsPal (10 ^ d + 1) := isPal_pow_add_one hd_ge1
          have hst := step_le_sub_of_isPal hpal (by omega : 10 ^ d + 1 ≤ x)
          have hpow : A * 10 ^ half = 10 ^ d := by
            rw [hA_min, ← pow_add, show half + half = d by omega]
          omega
        · let P := A * 10 ^ half + revN half (A / 10)
          have hP_pal : IsPal P := isPal_odd hhalf_ge1 hA_lo hA_hi
          by_cases hPx : P ≤ x
          · have hst := step_le_sub_of_isPal hP_pal hPx
            omega
          · let P' := (A - 1) * 10 ^ half + revN half ((A - 1) / 10)
            have hP'_pal : IsPal P' := isPal_odd hhalf_ge1 (by omega) (by omega)
            have hrev' : revN half ((A - 1) / 10) < 10 ^ half := revN_lt half ((A - 1) / 10)
            have hP'_le : P' ≤ x := by
              dsimp [P']
              have hmul : (A - 1) * 10 ^ half + 10 ^ half = A * 10 ^ half := by
                have : A = (A - 1) + 1 := by omega
                conv_rhs => rw [this]
                ring
              omega
            have hst := step_le_sub_of_isPal hP'_pal hP'_le
            have hrev_diff : revN half (A / 10) ≤ revN half ((A - 1) / 10) + 10 ^ (half - 1) := by
              by_cases hmod : A % 10 = 0
              · have hdiv_sub : (A - 1) / 10 = A / 10 - 1 := by omega
                have hdiv_pos : 1 ≤ A / 10 := by
                  have h10 : 10 ≤ 10 ^ half := by
                    calc 10 = 10 ^ 1 := by norm_num
                      _ ≤ 10 ^ half := Nat.pow_le_pow_right (by omega) hhalf_ge1
                  omega
                rw [hdiv_sub]
                exact revN_step_le hhalf_ge1 hdiv_pos
              · have hdiv_eq : (A - 1) / 10 = A / 10 := by omega
                rw [hdiv_eq]
                omega
            have hmul : (A - 1) * 10 ^ half + 10 ^ half = A * 10 ^ half := by
              have : A = (A - 1) + 1 := by omega
              conv_rhs => rw [this]
              ring
            omega

private lemma f_three : f 3 = 21 := by
  unfold f
  norm_num

private lemma sum_ge_100 {n : ℕ} (hn : 3 ≤ n) :
    100 ≤ ∑ k ∈ Finset.range (n - 2), 10 ^ (2 ^ k + 1) := by
  have h0 : 0 ∈ Finset.range (n - 2) := Finset.mem_range.2 (by omega)
  have hle := Finset.single_le_sum (f := fun k => 10 ^ (2 ^ k + 1)) (fun _ _ => Nat.zero_le _) h0
  simpa using hle

private lemma f_succ {n : ℕ} (hn : 3 ≤ n) :
    f (n + 1) = (10 ^ (2 ^ (n - 2) + 1) + 1) + f n := by
  unfold f
  have hsub : n + 1 - 2 = (n - 2) + 1 := by omega
  rw [hsub, Finset.sum_range_succ]
  have hge := sum_ge_100 hn
  generalize ∑ k ∈ Finset.range (n - 2), 10 ^ (2 ^ k + 1) = S at hge ⊢
  generalize 10 ^ (2 ^ (n - 2) + 1) = T
  omega

private lemma bound_le_f {n : ℕ} (hn : 3 ≤ n) :
    11 * 10 ^ (2 ^ (n - 3) - 1) ≤ f n := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hgt
  · rw [f_three]
    norm_num
  · have hmem : n - 3 ∈ Finset.range (n - 2) := Finset.mem_range.2 (by omega)
    have h0 : 0 ∈ Finset.range (n - 2) := Finset.mem_range.2 (by omega)
    have hne : (0 : ℕ) ≠ n - 3 := by omega
    have hpair : ({0, n - 3} : Finset ℕ) ⊆ Finset.range (n - 2) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact h0
      · exact hmem
    have hsum_ge :
        10 ^ (2 ^ 0 + 1) + 10 ^ (2 ^ (n - 3) + 1) ≤
          ∑ k ∈ Finset.range (n - 2), 10 ^ (2 ^ k + 1) := by
      calc 10 ^ (2 ^ 0 + 1) + 10 ^ (2 ^ (n - 3) + 1)
          = ∑ k ∈ ({0, n - 3} : Finset ℕ), 10 ^ (2 ^ k + 1) := by
            rw [Finset.sum_pair hne]
        _ ≤ ∑ k ∈ Finset.range (n - 2), 10 ^ (2 ^ k + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hpair fun _ _ _ => Nat.zero_le _
    set h := 2 ^ (n - 3)
    have hh : 1 ≤ h := Nat.one_le_pow _ 2 (by omega)
    have hpow : 10 ^ (h + 1) = 100 * 10 ^ (h - 1) := by
      have : h + 1 = (h - 1) + 2 := by omega
      rw [this, pow_add]
      ring
    unfold f
    norm_num at hsum_ge
    omega

private lemma step2_eq_zero_lt_21 :
    (List.range 21).all (fun m => decide (step (step m) = 0)) = true := by
  decide

private lemma numPal_le_two_of_lt_21 {m : ℕ} (hm : m < 21) : numPal m ≤ 2 := by
  have hall := step2_eq_zero_lt_21
  rw [List.all_eq_true] at hall
  have hmem : m ∈ List.range 21 := List.mem_range.2 hm
  have hdec := hall m hmem
  rw [decide_eq_true_eq] at hdec
  unfold numPal
  apply Nat.sInf_le
  show step^[2] m = 0
  simpa [Function.iterate_succ_apply] using hdec

private lemma f_le_of_numPal : ∀ n : ℕ, 3 ≤ n → ∀ m : ℕ, 0 < m → numPal m = n → f n ≤ m := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    intro m hm hnum
    rcases Nat.eq_or_lt_of_le (show 3 ≤ n + 1 from hn) with h3 | hgt
    · have : n = 2 := by omega
      subst this
      rw [f_three]
      by_contra hlt
      have hle2 := numPal_le_two_of_lt_21 (by omega : m < 21)
      omega
    · have hn3 : 3 ≤ n := by omega
      have hstep_num : numPal (step m) = n := by
        have h := numPal_eq_succ hm
        omega
      have hstep_pos : 0 < step m := by
        by_contra hz
        have h0 : step m = 0 := by omega
        rw [h0, numPal_zero] at hstep_num
        omega
      have hfn_le_step : f n ≤ step m := ih hn3 (step m) hstep_pos hstep_num
      set h' := 2 ^ (n - 3)
      have hh' : 1 ≤ h' := Nat.one_le_pow _ 2 (by omega)
      have hexp : 2 ^ (n - 2) = 2 * h' := by
        rw [show n - 2 = (n - 3) + 1 by omega, pow_succ']
      have hbound : 11 * 10 ^ (h' - 1) ≤ step m := le_trans (bound_le_f hn3) hfn_le_step
      have hm_ge_pow : 10 ^ (2 * h' + 1) ≤ m := by
        by_contra hlt
        have hst := step_lt_of_lt_pow hh' (by omega : m < 10 ^ (2 * h' + 1))
        omega
      have hm_ne_pow : m ≠ 10 ^ (2 * h' + 1) := by
        intro heq
        have hpal := isPal_pow_sub_one (show 1 ≤ 2 * h' + 1 by omega)
        have hst := step_le_sub_of_isPal hpal (by omega : 10 ^ (2 * h' + 1) - 1 ≤ m)
        have h10pos : 1 ≤ 10 ^ (h' - 1) := Nat.one_le_pow _ 10 (by omega)
        omega
      have hm_ge_pal : 10 ^ (2 * h' + 1) + 1 ≤ m := by omega
      have hlp_ge : 10 ^ (2 * h' + 1) + 1 ≤ lp m :=
        le_lp_of_isPal (isPal_pow_add_one (by omega)) hm_ge_pal
      have hm_split : lp m + step m = m := by
        unfold step
        have hle := lp_le m
        omega
      rw [f_succ hn3, hexp]
      omega

end A109326H2Proof

theorem OMA.solution : OMA.R_oeis_a109326_R1.H2 := by
  intro n hn m hm
  exact A109326H2Proof.f_le_of_numPal n (by omega) m hm.1 hm.2
