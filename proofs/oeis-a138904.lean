import OMAStatements.S_oeis_a138904
import Mathlib

namespace OMA.A138904Proof

open OMA.S_oeis_a138904

/-- A rotation is an iterate of the one-place rotation, so its fixed times
are exactly the multiples of the minimal period. -/
lemma period_exists (l : List ℕ) (hl : 0 < l.length) :
    ∃ p, 0 < p ∧ p ∣ l.length ∧ ∀ r, l.rotate r = l ↔ p ∣ r := by
  let step (w : List ℕ) := w.rotate 1
  have iter (r : ℕ) : step^[r] l = l.rotate r := by
    induction r with
    | zero => simp
    | succ r ih => rw [Function.iterate_succ_apply', ih]; exact List.rotate_rotate l r 1
  have fixed (r : ℕ) : l.rotate r = l ↔ Function.minimalPeriod step l ∣ r := by
    rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, ← iter]
    rfl
  have full : Function.IsPeriodicPt step l.length l := (iter _).trans (List.rotate_length l)
  exact ⟨_, full.minimalPeriod_pos hl, (fixed _).mp (List.rotate_length l), fixed⟩

lemma count_of_iff {l : List ℕ} {p : ℕ} (hp : 0 < p) (hpl : p ∣ l.length)
    (h : ∀ r, l.rotate r = l ↔ p ∣ r) :
    ((Finset.range l.length).filter (fun r => l.rotate r = l)).card = l.length / p := by
  simp_rw [h, ← Nat.modEq_zero_iff_dvd, ← Nat.count_eq_card_filter_range]
  simp [Nat.count_modEq_card _ hp, Nat.mod_eq_zero_of_dvd hpl]

lemma a_dvd (m n : ℕ) (hm : (Nat.digits 2 m).length = n) (hn : 1 ≤ n) : a m ∣ n := by
  obtain ⟨p, hp, hpl, h⟩ := period_exists (Nat.digits 2 m) (by omega)
  have : a m = (Nat.digits 2 m).length / p := count_of_iff hp hpl h
  rw [this, hm]
  rw [hm] at hpl
  exact Nat.div_dvd_of_dvd hpl

/-- The word with a one at every position `i` with `p ∣ i + 1`. -/
def word (n p : ℕ) : List ℕ := (List.range n).map (fun i => if p ∣ i + 1 then 1 else 0)

lemma word_length (n p : ℕ) : (word n p).length = n := by simp [word]

lemma word_getElem (n p k : ℕ) (hk : k < (word n p).length) :
    (word n p)[k] = if p ∣ k + 1 then 1 else 0 := by
  simp [word]

lemma word_rotate_iff (n p : ℕ) (hp : 0 < p) (hpn : p ∣ n) (hpn' : p ≤ n) (r : ℕ) :
    (word n p).rotate r = word n p ↔ p ∣ r := by
  -- Reducing a rotated index modulo n preserves its residue modulo p.
  have wrap (k : ℕ) : p ∣ (k + r) % n + 1 ↔ p ∣ (k + 1) + r := by
    have h : (k + r) % n ≡ k + r [MOD p] := Nat.mod_mod_of_dvd _ hpn
    simpa only [Nat.add_right_comm k r 1] using (h.add_right 1).dvd_iff dvd_rfl
  constructor
  · intro heq
    -- The marker at position p - 1 must be sent to another marker.
    have hk : p - 1 < ((word n p).rotate r).length := by
      rw [List.length_rotate, word_length]; omega
    have e := List.getElem_of_eq heq hk
    rw [List.getElem_rotate, word_getElem, word_getElem, word_length] at e
    simp only [wrap, show p - 1 + 1 = p by omega, dvd_rfl, if_true] at e
    by_contra hr
    simp [hr] at e
  · intro hr
    apply List.ext_getElem (by simp)
    intro k _ _
    rw [List.getElem_rotate, word_getElem, word_getElem, word_length]
    exact if_congr ((wrap k).trans (Nat.dvd_add_iff_left hr).symm) rfl rfl

lemma exists_of_dvd (n d : ℕ) (hn : 1 ≤ n) (hd : d ∣ n) :
    ∃ m : ℕ, (Nat.digits 2 m).length = n ∧ a m = d := by
  obtain ⟨p, hp⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hp0 : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hpn : p ∣ n := ⟨d, by rw [hp, Nat.mul_comm]⟩
  have hpn' : p ≤ n := Nat.le_of_dvd (by omega) hpn
  have hdig : Nat.digits 2 (Nat.ofDigits 2 (word n p)) = word n p := by
    apply Nat.digits_ofDigits 2 (by norm_num)
    · intro x hx
      simp only [word, List.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      split_ifs <;> norm_num
    · intro hne
      rw [List.getLast_eq_getElem, word_getElem, word_length]
      have : n - 1 + 1 = n := by omega
      rw [this, if_pos hpn]
      norm_num
  refine ⟨Nat.ofDigits 2 (word n p), by rw [hdig, word_length], ?_⟩
  unfold a
  rw [hdig]
  rw [count_of_iff hp0 (by rw [word_length]; exact hpn) (word_rotate_iff n p hp0 hpn hpn'),
    word_length, hp, Nat.mul_div_cancel _ hp0]

end OMA.A138904Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a138904.main := by
  intro n hn
  ext s
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact OMA.A138904Proof.a_dvd m n hm hn
  · intro hs
    exact OMA.A138904Proof.exists_of_dvd n s hn hs
