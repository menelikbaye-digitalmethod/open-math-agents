import OMAStatements.S_oeis_a350553
import Mathlib

/-!
# OEIS A350553: for every n some k and its arithmetic derivative both have binary weight n

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. n = 0: k = 0. For r >= 1 put c = 2^r - 1 and d = c'. (1) Residue lemma: every residue b modulo c is
represented by a positive integer z with exactly r binary ones, and z can be taken as large as
desired. Write b as a sum of fewer than r powers 2^e with 0 <= e < r (z = c if b = 0); while there
are fewer than r summands, replace one 2^e by two copies of 2^(e-1) (or, if e = 0, by two copies of
2^(r-1), which is the same modulo c); then make the r exponents distinct by adding r*i to the i-th
one, which does not change the residue; multiplying by 2^(rL) keeps weight and residue. (2) Choose
such z with z = 2d modulo c and z >= 2d + c, and k = (z - 2d)/c >= 1. Then m = c * 2^k has binary
weight r, and since c is odd, m' = 2^k * c' + c * k * 2^(k-1) = 2^(k-1) (2d + ck) = 2^(k-1) z, which
has binary weight r.
-/

open OMA.S_oeis_a350553

namespace OMA.A350553Proof

-- Binary shifts preserve weight, and a new highest bit increases it by one.

lemma wt_zero : wt 0 = 0 := by simp [wt]

lemma wt_step (x : ℕ) : wt x = x % 2 + wt (x / 2) := by
  by_cases hx : x = 0
  · subst x; simp [wt]
  · simp only [wt, Nat.digits_def' (by decide : 1 < 2) (Nat.pos_of_ne_zero hx),
      List.sum_cons]

lemma wt_two_mul (x : ℕ) : wt (2 * x) = wt x := by
  rw [wt_step (2 * x)]
  simp

lemma wt_odd (x : ℕ) : wt (2 * x + 1) = wt x + 1 := by
  rw [wt_step (2 * x + 1)]
  simp [Nat.add_div, Nat.add_mod, Nat.add_comm]

lemma wt_shift (a x : ℕ) : wt (2 ^ a * x) = wt x := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ', mul_assoc, wt_two_mul, ih]

lemma wt_high (e x : ℕ) (hx : x < 2 ^ e) : wt (2 ^ e + x) = wt x + 1 := by
  induction e generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    subst x
    simpa [wt_zero] using wt_odd 0
  | succ e ih =>
    have hp : 2 ^ (e + 1) = 2 * 2 ^ e := pow_succ' _ _
    have hq : x / 2 < 2 ^ e := by rw [hp] at hx; omega
    have hm : (2 ^ (e + 1) + x) % 2 = x % 2 := by rw [hp]; omega
    have hd : (2 ^ (e + 1) + x) / 2 = 2 ^ e + x / 2 := by rw [hp]; omega
    rw [wt_step (2 ^ (e + 1) + x), hm, hd, ih _ hq, wt_step x]
    omega

lemma wt_mersenne (r : ℕ) : wt (2 ^ r - 1) = r := by
  induction r with
  | zero => simp [wt_zero]
  | succ r ih =>
    have hp : 0 < (2 : ℕ) ^ r := by positivity
    have he : 2 ^ (r + 1) - 1 = 2 * (2 ^ r - 1) + 1 := by
      rw [pow_succ']; omega
    rw [he, wt_odd, ih]

def powerSum (l : List ℕ) : ℕ := (l.map fun e => 2 ^ e).sum

@[simp] lemma powerSum_nil : powerSum [] = 0 := rfl

@[simp] lemma powerSum_cons (e : ℕ) (l : List ℕ) :
    powerSum (e :: l) = 2 ^ e + powerSum l := rfl

lemma powerSum_succ (l : List ℕ) : powerSum (l.map Nat.succ) = 2 * powerSum l := by
  induction l with
  | nil => simp
  | cons e l ih => simp [ih, pow_succ', Nat.mul_add]

lemma binary_rep (r b : ℕ) (hb : b < 2 ^ r) :
    ∃ l : List ℕ, l.length ≤ r ∧ powerSum l = b := by
  induction r generalizing b with
  | zero =>
    have : b = 0 := by simpa using hb
    subst b
    exact ⟨[], by simp, rfl⟩
  | succ r ih =>
    have hq : b / 2 < 2 ^ r := by rw [pow_succ'] at hb; omega
    obtain ⟨l, hl, hs⟩ := ih (b / 2) hq
    by_cases he : b % 2 = 0
    · refine ⟨l.map Nat.succ, by simp; omega, ?_⟩
      rw [powerSum_succ, hs]
      omega
    · refine ⟨0 :: l.map Nat.succ, by simp; omega, ?_⟩
      simp only [powerSum_cons, pow_zero, powerSum_succ, hs]
      omega

lemma pow_mod (r : ℕ) : Nat.ModEq (2 ^ r - 1) (2 ^ r) 1 := by
  have hp : 1 ≤ (2 : ℕ) ^ r := Nat.succ_le_of_lt (by positivity)
  exact ((Nat.modEq_iff_dvd' hp).2 (dvd_refl (2 ^ r - 1))).symm

-- Splitting one summand increases the list length while preserving its residue.

lemma split_list (r : ℕ) (hr : 0 < r) (l : List ℕ) (hl : l ≠ []) :
    ∃ q : List ℕ, q.length = l.length + 1 ∧
      Nat.ModEq (2 ^ r - 1) (powerSum q) (powerSum l) := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons e l =>
    cases e with
    | zero =>
      refine ⟨(r - 1) :: (r - 1) :: l, by simp, ?_⟩
      have he : 2 ^ (r - 1) + 2 ^ (r - 1) = (2 : ℕ) ^ r := by
        have h : r - 1 + 1 = r := by omega
        rw [← two_mul, ← pow_succ', h]
      simpa only [powerSum_cons, pow_zero, ← Nat.add_assoc, he] using
        (pow_mod r).add_right (powerSum l)
    | succ e =>
      refine ⟨e :: e :: l, by simp, ?_⟩
      have he : powerSum (e :: e :: l) = powerSum ((e + 1) :: l) := by
        simp only [powerSum_cons, pow_succ']; omega
      rw [he]

lemma pad_list (r : ℕ) (hr : 0 < r) (t : ℕ) (l : List ℕ) (hl : l ≠ []) :
    ∃ q : List ℕ, q.length = l.length + t ∧
      Nat.ModEq (2 ^ r - 1) (powerSum q) (powerSum l) := by
  induction t generalizing l with
  | zero => exact ⟨l, by simp, Nat.ModEq.refl _⟩
  | succ t ih =>
    obtain ⟨q, hq, hm⟩ := split_list r hr l hl
    have hq0 : q ≠ [] := by intro h; subst q; simp at hq
    obtain ⟨s, hs, hn⟩ := ih q hq0
    exact ⟨s, by omega, hn.trans hm⟩

lemma separate_list (r : ℕ) (hr : 0 < r) (l : List ℕ) :
    ∃ z : ℕ, wt z = l.length ∧ Nat.ModEq (2 ^ r - 1) z (powerSum l) := by
  induction l with
  | nil => exact ⟨0, wt_zero, Nat.ModEq.refl _⟩
  | cons e l ih =>
    obtain ⟨z, hz, hm⟩ := ih
    -- This multiple of r puts the new bit above all the existing bits.
    let E := e + r * (z + 1)
    have hE : z < 2 ^ E := by
      have h : z ≤ E := by dsimp [E]; nlinarith
      exact lt_of_le_of_lt h (Nat.lt_two_pow_self)
    have hp : Nat.ModEq (2 ^ r - 1) (2 ^ E) (2 ^ e) := by
      simpa [E, pow_add, pow_mul] using ((pow_mod r).pow (z + 1)).mul_left (2 ^ e)
    refine ⟨2 ^ E + z, ?_, ?_⟩
    · rw [wt_high E z hE, hz]; simp
    · exact hp.add hm

lemma residue_weight (r : ℕ) (hr : 0 < r) (b B : ℕ) :
    ∃ z : ℕ, B ≤ z ∧ wt z = r ∧ Nat.ModEq (2 ^ r - 1) z b := by
  let c := 2 ^ r - 1
  have hp : r < (2 : ℕ) ^ r := Nat.lt_two_pow_self
  have hc : 0 < c := by dsimp [c]; omega
  let x := if b % c = 0 then c else b % c
  have hx0 : 0 < x := by
    dsimp [x]; split_ifs with h <;> omega
  have hx : x < 2 ^ r := by
    have hmod := Nat.mod_lt b hc
    dsimp [x]; split_ifs <;> dsimp [c] at * <;> omega
  have hxm : Nat.ModEq c x b := by
    dsimp [x]; split_ifs with h
    · change c % c = b % c; simp [h]
    · exact Nat.mod_modEq b c
  obtain ⟨l, hl, hs⟩ := binary_rep r x hx
  have hl0 : l ≠ [] := by intro h; subst l; simp at hs; omega
  obtain ⟨q, hq, hqm⟩ := pad_list r hr (r - l.length) l hl0
  have hql : q.length = r := by omega
  obtain ⟨z, hz, hzm⟩ := separate_list r hr q
  have hz0 : 0 < z := by
    by_contra h
    have : z = 0 := by omega
    subst z; rw [wt_zero, hql] at hz; omega
  have hzb : Nat.ModEq c z b := by
    apply (hzm.trans hqm).trans
    simpa [hs] using hxm
  refine ⟨2 ^ (r * B) * z, ?_, ?_, ?_⟩
  · have hB : B ≤ r * B := by nlinarith
    have hpow : B < 2 ^ (r * B) := lt_of_le_of_lt hB Nat.lt_two_pow_self
    nlinarith
  · rw [wt_shift, hz, hql]
  · have hm : Nat.ModEq c (2 ^ (r * B)) 1 := by
      simpa [pow_mul] using (pow_mod r).pow B
    simpa using hm.mul hzb

lemma deriv_mul (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    deriv (a * b) = b * deriv a + a * deriv b := by
  change (a * b).factorization.sum (fun p k => k * (a * b / p)) = _
  rw [Nat.factorization_mul ha hb, Finsupp.sum_add_index']
  · apply congrArg₂ (fun x y : ℕ => x + y)
    · change (∑ p ∈ a.primeFactors, a.factorization p * (a * b / p)) = _
      rw [OMA.S_oeis_a350553.deriv, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      have hd := Nat.dvd_of_mem_primeFactors hp
      rw [Nat.mul_comm a b, Nat.mul_div_assoc b hd]
      ring
    · change (∑ p ∈ b.primeFactors, b.factorization p * (a * b / p)) = _
      rw [OMA.S_oeis_a350553.deriv, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Nat.mul_div_assoc a (Nat.dvd_of_mem_primeFactors hp)]
      ring
  · intro p; simp
  · intro p x y; exact Nat.add_mul x y _

lemma deriv_two_pow (k : ℕ) (hk : 0 < k) :
    deriv (2 ^ k) = k * 2 ^ (k - 1) := by
  unfold OMA.S_oeis_a350553.deriv
  rw [Nat.primeFactors_prime_pow (by omega : k ≠ 0) Nat.prime_two,
    Finset.sum_singleton, Nat.factorization_pow_self Nat.prime_two]
  have he : 2 ^ k = 2 ^ (k - 1) * 2 := by
    rw [← pow_succ]; congr 1; omega
  rw [he, Nat.mul_div_cancel _ (by decide : 0 < 2)]

lemma positive_witness (r : ℕ) (hr : 0 < r) :
    ∃ m : ℕ, wt m = r ∧ wt (deriv m) = r := by
  let c := 2 ^ r - 1
  let d := OMA.S_oeis_a350553.deriv c
  have hp : r < (2 : ℕ) ^ r := Nat.lt_two_pow_self
  have hc : 0 < c := by dsimp [c]; omega
  obtain ⟨z, hzB, hzw, hzm⟩ := residue_weight r hr (2 * d) (2 * d + c)
  have hdz : 2 * d ≤ z := by omega
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_exists_eq_add hdz).1 hzm.symm
  have hk0 : 0 < k := by
    by_contra h
    have he : k = 0 := by omega
    rw [he, Nat.mul_zero, Nat.add_zero] at hk
    omega
  refine ⟨c * 2 ^ k, ?_, ?_⟩
  · rw [Nat.mul_comm, wt_shift]
    exact wt_mersenne r
  · have hd : OMA.S_oeis_a350553.deriv (c * 2 ^ k) = 2 ^ (k - 1) * z := by
      rw [deriv_mul c (2 ^ k) (by omega) (by positivity), deriv_two_pow k hk0]
      have he : 2 ^ k = 2 * 2 ^ (k - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [he, hk]
      change 2 * 2 ^ (k - 1) * d + c * (k * 2 ^ (k - 1)) =
        2 ^ (k - 1) * (2 * d + c * k)
      ring
    rw [hd, wt_shift]
    exact hzw

end OMA.A350553Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a350553.main := by
  intro n
  by_cases hn : n = 0
  · subst n
    exact ⟨0, by simp [OMA.S_oeis_a350553.wt], by
      simp [OMA.S_oeis_a350553.deriv, OMA.S_oeis_a350553.wt]⟩
  · exact OMA.A350553Proof.positive_witness n (Nat.pos_of_ne_zero hn)
