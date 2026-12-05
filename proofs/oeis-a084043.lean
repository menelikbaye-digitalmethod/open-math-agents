import OMAStatements.S_oeis_a084043
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Fintype.Pigeonhole

open OMA.S_oeis_a084043

namespace A084043Proof

private theorem decimal_period (n : ℕ) (hn : 0 < n) :
    ∃ k d : ℕ, 0 < d ∧ ∀ t : ℕ, 10 ^ k * 10 ^ (d * t) ≡ 10 ^ k [MOD n] := by
  let f (i : Fin (n + 1)) : Fin n := ⟨10 ^ i.val % n, Nat.mod_lt _ hn⟩
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hmod : (10 : ℕ) ^ i.val ≡ 10 ^ j.val [MOD n] := congrArg Fin.val he
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have step (k l : ℕ) (hlt : k < l) (hkl : 10 ^ l ≡ 10 ^ k [MOD n]) :
      ∃ k d : ℕ, 0 < d ∧ ∀ t : ℕ, 10 ^ k * 10 ^ (d * t) ≡ 10 ^ k [MOD n] := by
    let d := l - k
    have hd : 0 < d := by omega
    have hh : (10 : ℕ) ^ k * 10 ^ d ≡ 10 ^ k [MOD n] := by
      rw [← pow_add, show k + d = l by omega]
      exact hkl
    refine ⟨k, d, hd, fun t => ?_⟩
    induction t with
    | zero => simp [Nat.ModEq]
    | succ t ih =>
      rw [Nat.mul_succ, pow_add, ← mul_assoc]
      exact (ih.mul_right _).trans hh
  rcases lt_or_gt_of_ne hne with h | h
  · exact step _ _ h hmod.symm
  · exact step _ _ h hmod

private def copies (ae : List ℕ) : ℕ → List ℕ
  | 0 => []
  | t + 1 => ae ++ copies ae t

private theorem copies_append (ae : List ℕ) (t : ℕ) :
    copies ae t ++ ae = ae ++ copies ae t := by
  induction t with
  | zero => simp [copies]
  | succ t ih => simp only [copies, List.append_assoc, ih]

private theorem copies_palindrome {ae : List ℕ} (h : ae.reverse = ae) (t : ℕ) :
    (copies ae t).reverse = copies ae t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [copies, List.reverse_append, ih, h, copies_append]

private theorem copies_digits {ae : List ℕ} (h : ∀ a ∈ ae, a < 10) (t : ℕ) :
    ∀ a ∈ copies ae t, a < 10 := by
  induction t with
  | zero => simp [copies]
  | succ t ih =>
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h _ ha
    · exact ih _ ha

private theorem value_copies {ae : List ℕ} {n : ℕ}
    (h : 10 ^ ae.length * Nat.ofDigits 10 ae ≡ Nat.ofDigits 10 ae [MOD n]) (t : ℕ) :
    Nat.ofDigits 10 (copies ae t) ≡ t * Nat.ofDigits 10 ae [MOD n] := by
  induction t with
  | zero => simp [copies, Nat.ModEq]
  | succ t ih =>
    rw [copies, Nat.ofDigits_append, Nat.succ_mul]
    have hstep := (ih.mul_left (10 ^ ae.length)).trans (by
      simpa only [mul_left_comm] using h.mul_left t)
    simpa [add_comm] using (Nat.ModEq.refl (Nat.ofDigits 10 ae)).add hstep

private theorem last_nonzero_of_palindrome {ae : List ℕ} {a : ℕ} {tail : List ℕ}
    (hpal : ae.reverse = ae) (ah : ae = a :: tail) (ha : a ≠ 0) :
    ∀ h : ae ≠ [], ae.getLast h ≠ 0 := by
  have hlast : ae = tail.reverse ++ [a] := by
    rw [← hpal, ah, List.reverse_cons]
  intro h
  simp [hlast, ha]

set_option maxHeartbeats 2000000 in
private theorem exists_admissible (n : ℕ) (hn : 0 < n) (h10 : ¬ 10 ∣ n) :
    ∃ m, admissible n m := by
  obtain ⟨k, d, hd, hperiod⟩ := decimal_period n hn
  let aa := Nat.digits 10 n
  have hdigits : aa ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
  have hdigit : n % 10 ≠ 0 := fun h => h10 (Nat.dvd_of_mod_eq_zero h)
  have hdr : aa = n % 10 :: Nat.digits 10 (n / 10) :=
    Nat.digits_eq_cons_digits_div (by decide) hn.ne'
  let af := aa ++ List.replicate k 0
  let ak := af ++ aa
  let ag := 2 * ak.length
  let pad := d * (ag + 1) - ag
  let aj := List.replicate pad 0
  let ae := ak ++ aj ++ ak.reverse
  have hlength : ae.length = d * (ag + 1) := by
    have hw : ag ≤ d * (ag + 1) := by
      have h := Nat.mul_le_mul_right (ag + 1) (show 1 ≤ d by omega)
      omega
    have hp : ag + pad = d * (ag + 1) := Nat.add_sub_of_le hw
    simpa [ae, aj, ag, two_mul, add_assoc, add_left_comm, add_comm] using hp
  have hpal : ae.reverse = ae := by
    simp [ae, aj, List.append_assoc]
  have hleft : af ≠ [] := by simp [af, hdigits]
  have hhalf : ak ≠ [] := by simp [ak, hleft]
  have hlow : Nat.ofDigits 10 af = n := by
    simp [af, aa, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  let rest := aa ++ aj ++ ak.reverse
  have hword : ae = af ++ rest := by simp [ae, ak, rest, List.append_assoc]
  have hval : Nat.ofDigits 10 ae =
      n + 10 ^ k * (10 ^ aa.length * Nat.ofDigits 10 rest) := by
    rw [hword, Nat.ofDigits_append, hlow]
    simp only [af, List.length_append, List.length_replicate, pow_add]
    ring
  have hstable : 10 ^ ae.length * Nat.ofDigits 10 ae ≡ Nat.ofDigits 10 ae [MOD n] := by
    rw [hlength, hval, mul_add]
    let B := (10 : ℕ) ^ (d * (ag + 1))
    let C := (10 : ℕ) ^ aa.length * Nat.ofDigits 10 rest
    change B * n + B * (10 ^ k * C) ≡ n + 10 ^ k * C [MOD n]
    have hz : n ≡ 0 [MOD n] := by simp [Nat.ModEq]
    have hp : 10 ^ k * B * C ≡ 10 ^ k * C [MOD n] := (hperiod (ag + 1)).mul_right C
    rw [show B * (10 ^ k * C) = 10 ^ k * B * C by ac_rfl]
    exact ((hz.mul_left B).add hp).trans ((hz.add (Nat.ModEq.refl _)).symm)
  have hvalid : ∀ a ∈ ae, a < 10 := by
    intro a ha
    have hh : a ∈ aa ∨ a = 0 := by
      simp only [ae, ak, af, aj, List.mem_append, List.mem_reverse, List.mem_replicate] at ha
      tauto
    rcases hh with hh | rfl
    · exact Nat.digits_lt_base (by decide) hh
    · decide
  let full := copies ae n
  have hfull : full = ae ++ copies ae (n - 1) := by
    conv_lhs => unfold full; rw [show n = (n - 1) + 1 by omega]
    rfl
  have ah : ∃ tail, full = n % 10 :: tail := by
    rw [hfull, hword]
    simp only [af, hdr, List.cons_append]
    exact ⟨_, rfl⟩
  obtain ⟨tail, ah⟩ := ah
  have hrev : full.reverse = full := copies_palindrome hpal _
  let m := Nat.ofDigits 10 full
  have hmDigits : Nat.digits 10 m = full :=
    Nat.digits_ofDigits _ (by decide) _ (copies_digits hvalid _)
      (last_nonzero_of_palindrome hrev ah hdigit)
  have hmPos : 0 < m := by
    by_contra! h
    have hz : m = 0 := by omega
    rw [hz, Nat.digits_zero, ah] at hmDigits
    contradiction
  have hmMod : m ≡ 0 [MOD n] :=
    (value_copies hstable n).trans (by simp [Nat.ModEq])
  refine ⟨m, hmPos, Nat.dvd_of_mod_eq_zero hmMod, ?_, ?_⟩
  · rw [hmDigits, hrev]
  · refine ⟨af, aj ++ ak.reverse ++ copies ae (n - 1), hleft, ?_, ?_⟩
    · simp [hhalf]
    · rw [hmDigits, hfull]
      simp [ae, ak, aa, List.append_assoc]

private theorem not_admissible_of_dvd {n m : ℕ} (h : 10 ∣ n) : ¬ admissible n m := by
  rintro ⟨hm, hnm, hpal, -⟩
  have hmd := Nat.mod_eq_zero_of_dvd (h.trans hnm)
  have ah : Nat.digits 10 m = 0 :: Nat.digits 10 (m / 10) := by
    rw [Nat.digits_eq_cons_digits_div (by decide) hm.ne', hmd]
  have hnonzero := Nat.getLast_digit_ne_zero 10 hm.ne'
  have hz : Nat.digits 10 m = (Nat.digits 10 (m / 10)).reverse ++ [0] := by
    conv_lhs => rw [← hpal, ah, List.reverse_cons]
  exact hnonzero (by simp [hz])

end A084043Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a084043.main := by
  open Classical A084043Proof in
  intro n hn
  by_cases h : 10 ∣ n
  · have hnone : ¬ ∃ m, admissible n m := fun ⟨_, hm⟩ => not_admissible_of_dvd h hm
    simp [a, h, hnone]
  · have hex := exists_admissible n hn h
    have hpos := (Nat.find_spec hex).1
    simp [a, h, hex, hpos.ne']
