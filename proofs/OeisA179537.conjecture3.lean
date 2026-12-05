import FormalConjectures.OEIS.«179537»
import Mathlib

/-!
Supercongruence `n ∣ ∑_{k < n} (42 k + 37) (-1)^k a_k` (OEIS A179537 Conjecture 3).
Specialising the column telescoping identities directly to `ℤ` avoids redundant ring-generic
boilerplate and reuses the shared binomial identities across both the unweighted and weighted sums.
-/

namespace Sun179537

open Finset

private def altCol (N m : ℕ) : ℤ := ∑ n ∈ range N, (-1 : ℤ) ^ n * (n.choose m : ℤ) ^ 2

private def wtCol (N m : ℕ) : ℤ := ∑ n ∈ range N, (-1 : ℤ) ^ n * (2 * (n : ℤ) - m + 1) * (n.choose m : ℤ) ^ 2

private lemma chooseAcross (n m : ℕ) : ((m : ℤ) + 1) * (n.choose (m + 1) : ℤ) = ((n : ℤ) - m) * (n.choose m : ℤ) := by
  by_cases h : m ≤ n
  · have e : ((n.choose (m + 1) : ℤ) * ((m : ℤ) + 1)) = (n.choose m : ℤ) * ((n : ℤ) - m) := by
      have := congrArg (fun t : ℕ => (t : ℤ)) (Nat.choose_succ_right_eq n m); push_cast [h] at this; exact this
    linear_combination e
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < m), Nat.choose_eq_zero_of_lt (by omega : n < m + 1)]

private lemma chooseUp (n m : ℕ) : ((n : ℤ) + 1 - m) * ((n + 1).choose m : ℤ) = ((n : ℤ) + 1) * (n.choose m : ℤ) := by
  by_cases h : m ≤ n + 1
  · have e := congrArg (fun t : ℕ => (t : ℤ)) (Nat.choose_mul_succ_eq n m); push_cast [h] at e
    linear_combination -e
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < m), Nat.choose_eq_zero_of_lt (by omega : n + 1 < m)]

private lemma chooseAcross2 (n m : ℕ) :
    ((m : ℤ) + 1) * ((m : ℤ) + 2) * (n.choose (m + 2) : ℤ) = ((n : ℤ) - m - 1) * ((n : ℤ) - m) * (n.choose m : ℤ) := by
  have c1 := chooseAcross n m; have c2 := chooseAcross n (m + 1); push_cast at c2
  linear_combination ((m : ℤ) + 1) * c2 + ((n : ℤ) - m - 1) * c1

private lemma altTelescope (N m : ℕ) :
    ((m : ℤ) + 1) ^ 2 * ((m : ℤ) + 2) * (4 * ((m : ℤ) + 2) * altCol N (m + 2) + ((m : ℤ) + 1) * altCol N m) =
      -(-1 : ℤ) ^ N * (((N : ℤ) - m) * (N.choose m : ℤ)) ^ 2 *
        (2 * (N : ℤ) ^ 2 - (6 * (m : ℤ) + 8) * N + (5 * (m : ℤ) + 8) * (m + 1)) := by
  induction N with
  | zero => cases m <;> simp [altCol, Nat.choose]
  | succ N ih =>
    simp only [altCol, sum_range_succ] at ih ⊢
    have hup := chooseUp N m
    have hc := congrArg (fun t : ℤ => t ^ 2) (chooseAcross2 N m)
    push_cast; rw [hup, pow_succ]
    linear_combination ih + 4 * (-1 : ℤ) ^ N * hc

private lemma wtTelescope (N m : ℕ) :
    ((m : ℤ) + 1) * ((m : ℤ) + 2) ^ 2 * (4 * ((m : ℤ) + 1) * wtCol N (m + 2) + ((m : ℤ) + 2) * wtCol N m) =
      -(-1 : ℤ) ^ N * (((N : ℤ) - m) * (N.choose m : ℤ)) ^ 2 *
        (4 * (N : ℤ) ^ 3 - (14 * (m : ℤ) + 20) * N ^ 2 + (16 * (m : ℤ) ^ 2 + 44 * m + 28) * N -
          (5 * (m : ℤ) ^ 3 + 18 * m ^ 2 + 18 * m + 4)) := by
  induction N with
  | zero => cases m <;> simp [wtCol, Nat.choose]
  | succ N ih =>
    simp only [wtCol, sum_range_succ] at ih ⊢
    have hup := chooseUp N m
    have hc := congrArg (fun t : ℤ => t ^ 2) (chooseAcross2 N m)
    push_cast at ih ⊢; rw [hup, pow_succ (a := (-1 : ℤ))]
    linear_combination ih + 4 * (-1 : ℤ) ^ N * (2 * (N : ℤ) - m - 1) * hc

private lemma binom_rels {n : ℕ} (hn : 0 < n) (j : ℕ) :
    let D : ℤ := (n - 1).choose (2 * j)
    let T : ℤ := n.choose (2 * j + 1)
    let L : ℤ := (n + 1).choose (2 * j + 2)
    ((n : ℤ) - 2 * j) * (n.choose (2 * j) : ℤ) = n * D ∧
      (n : ℤ) * D = (2 * (j : ℤ) + 1) * T ∧
      ((n : ℤ) + 1) * T = (2 * (j : ℤ) + 2) * L := by
  have hp : n - 1 + 1 = n := by omega
  have hup : ((n : ℤ) - 2 * j) * (n.choose (2 * j) : ℤ) = n * ((n - 1).choose (2 * j) : ℤ) := by
    have h := chooseUp (n - 1) (2 * j); rw [hp] at h
    have nn : ((n - 1 : ℕ) : ℤ) + 1 = n := by omega
    push_cast at h; rwa [nn] at h
  have hT : (n : ℤ) * ((n - 1).choose (2 * j) : ℤ) = (2 * (j : ℤ) + 1) * (n.choose (2 * j + 1) : ℤ) := by
    have e := chooseAcross n (2 * j); push_cast at e; exact hup.symm.trans e.symm
  have hL : ((n : ℤ) + 1) * (n.choose (2 * j + 1) : ℤ) = (2 * (j : ℤ) + 2) * ((n + 1).choose (2 * j + 2) : ℤ) := by
    have e := congrArg (fun x : ℕ => (x : ℤ)) (Nat.add_one_mul_choose_eq (n := n) (k := 2 * j + 1))
    push_cast at e; linear_combination e
  exact ⟨hup, hT, hL⟩

private lemma bracket {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (n : ℤ) ∣ (2 * (j : ℤ) + 1) * altCol n (2 * j) + 8 * ((j : ℤ) + 1) * altCol n (2 * (j + 1)) := by
  obtain ⟨hup, hc, ht⟩ := binom_rels hn j
  set D : ℤ := ((n - 1).choose (2 * j) : ℤ); set T : ℤ := (n.choose (2 * j + 1) : ℤ); set L : ℤ := ((n + 1).choose (2 * j + 2) : ℤ)
  set r : ℤ := 2 * (j : ℤ) + 1; set s : ℤ := 2 * (j : ℤ) + 2
  set h : ℤ := 10 * (j : ℤ) + 8; set g : ℤ := 2 * (n : ℤ) - (12 * (j : ℤ) + 8); set e : ℤ := -(-1 : ℤ) ^ n
  set x : ℤ := r * altCol n (2 * j) + 8 * ((j : ℤ) + 1) * altCol n (2 * (j + 1))
  have hx : r ^ 2 * s * x = e * (n * D) ^ 2 * (r * h + n * g) := by
    have hb := altTelescope n (2 * j); push_cast at hb; rw [hup] at hb
    dsimp [x, r, s, h, g, e]; rw [show 2 * (j + 1) = 2 * j + 2 by omega]; linear_combination hb
  have hclr : ((n : ℤ) + 1) * n * D ^ 2 * (r * h + n * g) = r ^ 2 * s * (D * L * h + T * L * g) := by
    calc _ = ((n : ℤ) + 1) * (n * D) * (r * D * h + (n * D) * g) := by ring
      _ = ((n : ℤ) + 1) * (r * T) * (r * D * h + (r * T) * g) := by rw [hc]
      _ = (((n : ℤ) + 1) * T) * (r ^ 2 * (D * h + T * g)) := by ring
      _ = _ := by rw [ht]; ring
  have heq : ((n : ℤ) + 1) * x = n * (e * (D * L * h + T * L * g)) :=
    mul_left_cancel₀ (a := r ^ 2 * s) (by dsimp [r, s]; positivity) <| by
      calc r ^ 2 * s * (((n : ℤ) + 1) * x) = ((n : ℤ) + 1) * (r ^ 2 * s * x) := by ring
        _ = n * e * (((n : ℤ) + 1) * n * D ^ 2 * (r * h + n * g)) := by rw [hx]; ring
        _ = _ := by rw [hclr]; ring
  exact ⟨e * (D * L * h + T * L * g) - x, by linear_combination heq⟩

private lemma unweighted {n : ℕ} (hn : 0 < n) :
    (n : ℤ) ∣ ∑ j ∈ range n, (42 * (j : ℤ) + 16) * (-16 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * altCol n (2 * j) := by
  let c (a b : ℕ) : ℤ := ((a + b).choose a : ℤ)
  have c_pascal (a k : ℕ) : c (a + 1) (k + 1) = c a (k + 1) + c (a + 1) k := by
    dsimp [c]; rw [show a + 1 + (k + 1) = (a + k + 1) + 1 by omega, Nat.choose_succ_succ]
    simp only [Nat.cast_add, show a + (k + 1) = a + k + 1 by omega, show a + 1 + k = a + k + 1 by omega]
  have c_ratio (a k : ℕ) : ((a : ℤ) + k + 1) * c a k = ((a : ℤ) + 1) * c (a + 1) k := by
    dsimp [c]; rw [show a + 1 + k = a + k + 1 by omega]
    exact_mod_cast (Nat.add_one_mul_choose_eq (a + k) a).trans (Nat.mul_comm _ _)
  let b (j : ℕ) : ℤ := ∑ k ∈ range (j + 1), c j k ^ 2
  have coeff_step (j : ℕ) :
      (42 * ((j : ℤ) + 1) + 16) * ((2 * (j + 1)).choose (j + 1) : ℤ) ^ 2 =
        16 * (2 * ((j : ℤ) + 1) + 1) * b (j + 1) - 8 * ((j : ℤ) + 1) * b j := by
    have htel : ∀ k, 8 * (2 * ((j : ℤ) + 1) + 1) * (∑ i ∈ range k, c (j + 1) i ^ 2) -
        4 * ((j : ℤ) + 1) * (∑ i ∈ range k, c j i ^ 2) =
        4 * (2 * (k : ℤ) + 3 * ((j : ℤ) + 1)) * (c (j + 1) k - c j k) ^ 2 := fun k => by
      induction k with
      | zero => simp [c]
      | succ k ih =>
        rw [sum_range_succ, sum_range_succ, c_pascal]; push_cast
        linear_combination ih + (8 * c j k - 16 * c (j + 1) k) * c_ratio j k
    have h := htel (j + 1); push_cast at h
    have htw : c (j + 1) (j + 1) = 2 * c j (j + 1) := by
      have hsym : c (j + 1) j = c j (j + 1) := by dsimp [c]; rw [Nat.choose_symm_add, Nat.add_comm]
      rw [c_pascal, hsym]; ring
    dsimp [b]; rw [sum_range_succ]
    rw [show ((2 * (j + 1)).choose (j + 1) : ℤ) = c (j + 1) (j + 1) by dsimp [c]; congr 2; omega]
    rw [htw] at h ⊢; linear_combination -2 * h
  let term (j : ℕ) : ℤ := (42 * (j : ℤ) + 16) * (-16 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * altCol n (2 * j)
  let rem (m : ℕ) : ℤ := 8 * (m : ℤ) * (-16 : ℤ) ^ m * b (m - 1) * altCol n (2 * m)
  have habel : ∀ m, (n : ℤ) ∣ (∑ j ∈ range m, term j) - rem m := fun m => by
    induction m with
    | zero => simp [rem]
    | succ m ih =>
      have hd := dvd_mul_of_dvd_right (bracket hn m) (16 * (-16 : ℤ) ^ m * b m)
      have he : term m + rem m - rem (m + 1) =
          16 * (-16 : ℤ) ^ m * b m * ((2 * (m : ℤ) + 1) * altCol n (2 * m) + 8 * ((m : ℤ) + 1) * altCol n (2 * (m + 1))) := by
        cases m with
        | zero => norm_num [term, rem, b, c]; ring
        | succ j =>
          have h := coeff_step j
          simp only [term, rem, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ] at *
          linear_combination (-16 : ℤ) ^ j * (-16) * altCol n (2 * (j + 1)) * h
      rw [sum_range_succ, show (∑ j ∈ range m, term j) + term m - rem (m + 1) =
          ((∑ j ∈ range m, term j) - rem m) + (term m + rem m - rem (m + 1)) by ring, he]
      exact dvd_add ih hd
  have hrem : (n : ℤ) ∣ rem n := ⟨8 * (-16 : ℤ) ^ n * b (n - 1) * altCol n (2 * n), by simp [rem]; ring⟩
  simpa only [sub_add_cancel, term] using dvd_add (habel n) hrem

private lemma weighted {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (n : ℤ) ∣ ((2 * j).choose j : ℤ) * wtCol n (2 * j) := by
  induction j with
  | zero =>
    have h0 : ∀ m, wtCol m 0 = -(-1 : ℤ) ^ m * m := fun m => by
      induction m with
      | zero => simp [wtCol]
      | succ k ih =>
        simp only [wtCol, sum_range_succ, Nat.cast_zero, sub_zero, Nat.choose_zero_right,
          Nat.cast_one, one_pow, mul_one] at ih ⊢
        rw [ih, pow_succ]; push_cast; ring
    simp [h0]
  | succ j ih =>
    have hpair : (n : ℤ) ∣ 2 * (2 * (j : ℤ) + 1) * wtCol n (2 * j + 2) + ((j : ℤ) + 1) * wtCol n (2 * j) := by
      obtain ⟨hup, hT, hL⟩ := binom_rels hn j
      set D : ℤ := ((n - 1).choose (2 * j) : ℤ); set L : ℤ := ((n + 1).choose (2 * j + 2) : ℤ)
      set d : ℤ := 2 * (j : ℤ) + 1; set s : ℤ := 2 * (j : ℤ) + 2; set e : ℤ := -(-1 : ℤ) ^ n
      set h : ℤ := -(10 * (j : ℤ) ^ 2 + 8 * j + 1)
      set g : ℤ := 2 * (n : ℤ) ^ 2 - (14 * (j : ℤ) + 10) * n + 32 * (j : ℤ) ^ 2 + 44 * j + 14
      set z : ℤ := 2 * d * wtCol n (2 * j + 2) + ((j : ℤ) + 1) * wtCol n (2 * j)
      have hl : ((n : ℤ) + 1) * n * D = d * s * L := by
        dsimp [d, s]; linear_combination ((n : ℤ) + 1) * hT + (2 * (j : ℤ) + 1) * hL
      have ht : d * s ^ 2 * (2 * z) = e * (n * D) ^ 2 * (s * (2 * h) + n * (2 * g)) := by
        have ew := wtTelescope n (2 * j); push_cast at ew; rw [hup] at ew
        dsimp [z, d, s, e, h, g]; linear_combination ew
      let t := ((n : ℤ) + 1) * D * L * h + d * L ^ 2 * g
      have hw : (2 * d * s ^ 2) * (((n : ℤ) + 1) ^ 2 * z) = (2 * d * s ^ 2) * (n * e * t) := calc
        _ = ((n : ℤ) + 1) ^ 2 * (d * s ^ 2 * (2 * z)) := by ring
        _ = e * (((n : ℤ) + 1) * n * D) ^ 2 * (s * (2 * h) + n * (2 * g)) := by rw [ht]; ring
        _ = e * (d * s * L) ^ 2 * (s * (2 * h) + n * (2 * g)) := by rw [hl]
        _ = (2 * d * s ^ 2) * (n * e * t) := by dsimp [t]; linear_combination -2 * e * d * s ^ 2 * L * h * hl
      have he := mul_left_cancel₀ (by dsimp [d, s]; positivity : 2 * d * s ^ 2 ≠ 0) hw
      exact ⟨e * t - ((n : ℤ) + 2) * z, by linear_combination he⟩
    obtain ⟨v, hv⟩ := hpair
    obtain ⟨cat, hcat⟩ := Nat.succ_dvd_centralBinom j
    have h1 := congrArg (fun x : ℕ => (x : ℤ)) hcat.symm
    have h2 := congrArg (fun x : ℕ => (x : ℤ)) (Nat.succ_mul_centralBinom_succ j)
    simp only [Nat.centralBinom] at h1 h2; push_cast at h1 h2
    have h3 : ((2 * (j + 1)).choose (j + 1) : ℤ) = 2 * (2 * (j : ℤ) + 1) * cat :=
      mul_left_cancel₀ (by positivity : (j : ℤ) + 1 ≠ 0) (by linear_combination h2 - 2 * (2 * (j : ℤ) + 1) * h1)
    have hh : (n : ℤ) ∣ ((2 * (j + 1)).choose (j + 1) : ℤ) * wtCol n (2 * (j + 1)) +
        ((2 * j).choose j : ℤ) * wtCol n (2 * j) :=
      ⟨cat * v, by rw [h3, ← h1, show 2 * (j + 1) = 2 * j + 2 by omega]; linear_combination cat * hv⟩
    simpa using dvd_sub hh ih

theorem main : type_of% @OeisA179537.conjecture3 := by
  intro n hn
  have hsplit : ∑ k ∈ range n, (42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k =
      (∑ j ∈ range n, (42 * (j : ℤ) + 16) * (-16 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * altCol n (2 * j)) +
      ∑ j ∈ range n, 21 * (-16 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * wtCol n (2 * j) := by
    have hrow (k : ℕ) (hk : k < n) : (OeisA179537.a k : ℤ) =
        ∑ j ∈ range n, (-16 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * (k.choose (2 * j) : ℤ) ^ 2 := by
      unfold OeisA179537.a
      refine (sum_congr rfl fun j _ => ?_).trans (sum_subset (range_mono (by omega)) fun j _ hj => by
        simp [Nat.choose_eq_zero_of_lt (by rw [mem_range] at hj; omega : k < 2 * j)])
      have h := Nat.choose_mul (n := k) (k := 2 * j) (s := j) (by omega)
      rw [show 2 * j - j = j by omega] at h
      have e := congrArg (fun t : ℕ => (t : ℤ)) h; push_cast at e
      linear_combination -(-16 : ℤ) ^ j * congrArg (fun t : ℤ => t ^ 2) e
    calc _ = ∑ k ∈ range n, ∑ j ∈ range n, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k) *
              ((-16 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * (k.choose (2 * j) : ℤ) ^ 2) :=
          sum_congr rfl fun k hk => by rw [hrow k (mem_range.1 hk), mul_sum]
      _ = ∑ j ∈ range n, ∑ k ∈ range n, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k) *
              ((-16 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * (k.choose (2 * j) : ℤ) ^ 2) := sum_comm
      _ = _ := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun j _ => ?_
          simp only [altCol, wtCol, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun k _ => by push_cast; ring
  rw [hsplit]
  refine dvd_add (unweighted hn) (dvd_sum fun j _ => ?_)
  obtain ⟨t, ht⟩ := weighted hn j
  exact ⟨21 * (-16 : ℤ) ^ j * ((2 * j).choose j : ℤ) * t,
    by linear_combination 21 * (-16 : ℤ) ^ j * ((2 * j).choose j : ℤ) * ht⟩

end Sun179537

theorem OMA.solution : type_of% @OeisA179537.conjecture3 := Sun179537.main
