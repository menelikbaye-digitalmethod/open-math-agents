import OMAStatements.S_oeis_a323288
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A digit-place proof of Theorem 2.1 of Angelini, Blomberg, Neder,
Sigrist and Sloane, "Choix de Bruxelles": A New Operation on Positive Integers. -/

open Nat
open OMA.S_oeis_a323288

namespace BrusselsChoice


private theorem split_val (L M H : List ℕ) :
    Nat.ofDigits 10 (L ++ M ++ H) = Nat.ofDigits 10 L + (10 ^ L.length) * Nat.ofDigits 10 M + ((10 ^ L.length) * (10 ^ M.length)) * Nat.ofDigits 10 H := by
  simp only [Nat.ofDigits_append, List.length_append, pow_add]

private theorem output_val (L H : List ℕ) (t : ℕ) :
    Nat.ofDigits 10 (L ++ Nat.digits 10 t ++ H) = Nat.ofDigits 10 L + (10 ^ L.length) * t + ((10 ^ L.length) * (10 ^ (Nat.digits 10 t).length)) * Nat.ofDigits 10 H := by
  rw [split_val, Nat.ofDigits_digits]

private theorem split_digits {n : ℕ} {L M H : List ℕ}
    (eq : Nat.digits 10 n = L ++ M ++ H) : ∀ x ∈ M, x < 10 := by
  intro x hx
  apply Nat.digits_lt_base (by decide : 1 < 10)
  rw [eq]
  exact List.mem_append_left _ (List.mem_append_right _ hx)

private theorem expansion {M : List ℕ} (hM : M ≠ []) (hv : ∀ x ∈ M, x < 10) :
    (Nat.digits 10 (2 * Nat.ofDigits 10 M)).length ≤ M.length + 1 ∧
    (M.length < (Nat.digits 10 (2 * Nat.ofDigits 10 M)).length ↔ 5 ≤ M.getLast hM) := by
  have bound := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) hv
  have upper : (Nat.digits 10 (2 * Nat.ofDigits 10 M)).length ≤ M.length + 1 := by
    apply (Nat.digits_length_le_iff (by decide : 1 < 10) _).2
    rw [pow_succ]
    omega
  refine ⟨upper, ?_⟩
  rw [Nat.lt_digits_length_iff (by decide : 1 < 10)]
  let P := M.take (M.length - 1)
  let d := M.getLast hM
  have eq : P ++ [d] = M := List.take_append_getLast M hM
  have bp : Nat.ofDigits 10 P < (10 ^ P.length) := Nat.ofDigits_lt_base_pow_length (by decide) fun x hx =>
    hv x (by rw [← eq]; exact List.mem_append_left _ hx)
  have hpow : 10 ^ M.length = 10 * (10 ^ P.length) := by
    rw [← eq]
    simp [pow_succ, Nat.mul_comm]
  have hm : Nat.ofDigits 10 M = Nat.ofDigits 10 P + (10 ^ P.length) * d := by rw [← eq, Nat.ofDigits_append, Nat.ofDigits_singleton]
  rw [hpow, hm]
  constructor
  · intro h
    by_contra! hd
    have hd' : (10 ^ P.length) * d ≤ (10 ^ P.length) * 4 := Nat.mul_le_mul_left _ (by omega)
    omega
  · intro hd
    have hd' : (10 ^ P.length) * 5 ≤ (10 ^ P.length) * d := Nat.mul_le_mul_left _ hd
    omega

private theorem first_large_prefix {L P H Q : List ℕ} {d e : ℕ}
    (eq : L ++ d :: H = P ++ e :: Q) (hs : ∀ x ∈ L, x < 5) (he : 5 ≤ e) :
    L ++ [d] <+: P ++ [e] := by
  induction L generalizing P with
  | nil =>
    cases P with
    | nil =>
      have hde := (List.cons.inj (by simpa using eq)).1
      simp [hde]
    | cons b P =>
      have hdb : d = b := (List.cons.inj (by simpa using eq)).1
      simp [hdb]
  | cons a L ih =>
    cases P with
    | nil =>
      have hae : a = e := (List.cons.inj (by simpa using eq)).1
      have ha := hs a (by simp)
      omega
    | cons b P =>
      obtain ⟨hab, htail⟩ := List.cons.inj (by simpa using eq)
      simp only [List.cons_append, List.cons_prefix_cons, hab, true_and]
      exact ih htail (fun x hx => hs x (by simp [hx]))

private theorem v_mono_prefix {P Q : List ℕ} (h : P <+: Q) : Nat.ofDigits 10 P ≤ Nat.ofDigits 10 Q := by
  rcases h with ⟨R, rfl⟩
  rw [Nat.ofDigits_append]
  omega

private theorem candidate_upper {n z : ℕ} (hz : z ∈ step n) :
    z ≤ 2*n ∨ ∃ P d H, Nat.digits 10 n = P ++ d :: H ∧ 5 ≤ d ∧
      z + 8 * Nat.ofDigits 10 (P ++ [d]) ≤ 10 * n := by
  rcases hz with rfl | ⟨L, M, H, heq, hM, _, t, ht, rfl⟩
  · exact Or.inl (by omega)
  have hv := split_digits heq
  have hsplit : n = Nat.ofDigits 10 L + (10 ^ L.length) * Nat.ofDigits 10 M + ((10 ^ L.length) * (10 ^ M.length)) * Nat.ofDigits 10 H := by
    rw [← Nat.ofDigits_digits 10 n, heq, split_val]
  have ht2 : t ≤ 2 * Nat.ofDigits 10 M := by rcases ht with rfl | ⟨_, rfl⟩ <;> omega
  by_cases hlen : (Nat.digits 10 t).length ≤ M.length
  · left
    have hp : (10 ^ (Nat.digits 10 t).length) ≤ (10 ^ M.length) := Nat.pow_le_pow_right (by decide) hlen
    have h₁ := Nat.mul_le_mul_left ((10 ^ L.length)) ht2
    have h₂ := Nat.mul_le_mul_right (Nat.ofDigits 10 H) (Nat.mul_le_mul_left ((10 ^ L.length)) hp)
    rw [output_val]
    rw [Nat.mul_left_comm] at h₁
    omega
  · right
    have htEq : t = 2 * Nat.ofDigits 10 M := by
      rcases ht with h | ⟨_, hh⟩
      · exact h
      · exfalso
        apply hlen
        apply (Nat.digits_length_le_iff (by decide : 1 < 10) _).2
        have hh' := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) hv
        omega
    subst t
    obtain ⟨hub, hlarge⟩ := expansion hM hv
    have hlen' : (Nat.digits 10 (2 * Nat.ofDigits 10 M)).length = M.length + 1 := by omega
    let d := M.getLast hM
    let P := M.take (M.length - 1)
    have hp : P ++ [d] = M := List.take_append_getLast M hM
    refine ⟨L ++ P, d, H, ?_, hlarge.mp (by omega), ?_⟩
    · rw [← hp] at heq
      simpa [List.append_assoc] using heq
    · rw [output_val]
      rw [hlen', pow_succ, List.append_assoc, hp, Nat.ofDigits_append, hsplit]
      nlinarith [Nat.zero_le (Nat.ofDigits 10 L)]

private theorem whole_double {n : ℕ} (hn : 0 < n) : 2 * n ∈ step n := by
  have hM : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  right
  refine ⟨[], Nat.digits 10 n, [], by simp, hM, ?_, 2*n, ?_, by simp [Nat.ofDigits_digits]⟩
  · rw [List.getLast?_eq_some_getLast hM]
    simpa using Nat.getLast_digit_ne_zero 10 (by omega : n ≠ 0)
  · left
    rw [Nat.ofDigits_digits]

private theorem winning_prefix {n : ℕ} (L H : List ℕ) (d : ℕ)
    (heq : Nat.digits 10 n = L ++ d :: H) (hd : 5 ≤ d) :
    let s := Nat.ofDigits 10 (L ++ [d])
    let z := Nat.ofDigits 10 (Nat.digits 10 (2*s) ++ H)
    z ∈ step n ∧ z + 8*s = 10*n ∧ 2*n ≤ z := by
  let M := L ++ [d]
  have heq' : Nat.digits 10 n = [] ++ M ++ H := by simpa [M, List.append_assoc] using heq
  have hn' : n = Nat.ofDigits 10 M + 10 ^ M.length * Nat.ofDigits 10 H := by rw [← Nat.ofDigits_digits 10 n, heq']; simp [Nat.ofDigits_append]
  have hM : M ≠ [] := by simp [M]
  have hlast : M.getLast hM = d := by simp [M]
  have hlast' : M.getLast? ≠ some 0 := by rw [List.getLast?_eq_some_getLast hM, hlast]; simp; omega
  have hx := expansion hM (split_digits heq')
  have hl := hx.2.mpr (hlast ▸ hd)
  have hlen : (Nat.digits 10 (2 * Nat.ofDigits 10 M)).length = M.length + 1 := by omega
  change Nat.ofDigits 10 (Nat.digits 10 (2*Nat.ofDigits 10 M) ++ H) ∈ step n ∧
    Nat.ofDigits 10 (Nat.digits 10 (2*Nat.ofDigits 10 M) ++ H) + 8*Nat.ofDigits 10 M = 10*n ∧
    2*n ≤ Nat.ofDigits 10 (Nat.digits 10 (2*Nat.ofDigits 10 M) ++ H)
  refine ⟨Or.inr ⟨[], M, H, heq', hM, hlast', 2*Nat.ofDigits 10 M, Or.inl rfl, by simp⟩, ?_, ?_⟩
  · rw [Nat.ofDigits_append, Nat.ofDigits_digits, hlen, pow_succ, hn']
    ring
  · rw [Nat.ofDigits_append, Nat.ofDigits_digits, hlen, pow_succ, hn']
    have bound : 10 ^ M.length * 2 ≤ 10 ^ M.length * 10 :=
      Nat.mul_le_mul_left _ (by decide)
    calc
      2 * (Nat.ofDigits 10 M + 10 ^ M.length * Nat.ofDigits 10 H) = 2 * Nat.ofDigits 10 M + (10 ^ M.length * 2) * Nat.ofDigits 10 H := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right (Nat.ofDigits 10 H) bound) _

theorem brussels : type_of% @OMA.S_oeis_a323288.main := by
  intro n hn
  constructor
  · intro small
    apply IsGreatest.csSup_eq
    refine ⟨whole_double hn, ?_⟩
    intro z hz
    rcases candidate_upper hz with h | ⟨P,d,H,heq,hd,_⟩
    · exact h
    · have := small d (by rw [heq]; simp)
      omega
  · intro L H d heq small hd
    obtain ⟨hz, hzval, hzd⟩ := winning_prefix L H d heq hd
    apply IsGreatest.csSup_eq
    refine ⟨hz, ?_⟩
    intro z h
    rcases candidate_upper h with ht | ⟨P,e,Q,heq',he,ht⟩
    · exact ht.trans hzd
    · have hm := v_mono_prefix (first_large_prefix (heq.symm.trans heq') small he)
      omega

end BrusselsChoice

theorem OMA.solution : type_of% @OMA.S_oeis_a323288.main := BrusselsChoice.brussels
