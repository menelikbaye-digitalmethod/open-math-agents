import OMAStatements.S_oeis_a287674
import Mathlib

/-!
# A287674 = shifted A286749 (Mathar's conjecture, Dekking's form)

Proof sketch. Write the Fibonacci word as `f = 0 · τ(f)` with `τ(0) = 100`, `τ(1) = 10`
(finitely: `0 :: τ u = S² u ++ [0]`). Greedy deletion of `0100` on `0 · τ(w)` is a two-state
transducer `OL/OS` on the letters of `w`, with purely local rules. On the blocks
`ρ(0) = 001`, `ρ(1) = 01` it outputs `ψ(0) = 1001`, `ψ(1) = 1`, and `ψ = φ ∘ S`. Since
`01 · ρ(S v) = S³ v · 01`, this gives the exact finite identity
`del (S⁵ v ++ [0,1,0,0,1,0]) = 1 :: φ(S² v) ++ [0]`, i.e. `del(f) = 1 · φ(f)`. A prefix
lemma for `del` (only the last ≤ 3 letters can interact with what follows) plus length
bounds then transfer this identity to the finite prefixes used in the statement.
-/

namespace OMA.A287674H
open OMA.S_oeis_a287674

/-- the Fibonacci morphism on words -/
def S (w : List ℕ) : List ℕ := w.flatMap fibSigma

lemma S_nil : S [] = [] := rfl
lemma S_cons0 (r : List ℕ) : S (0 :: r) = 0 :: 1 :: S r := by simp [S, fibSigma]
lemma S_cons1 (x : ℕ) (hx : x ≠ 0) (r : List ℕ) : S (x :: r) = 0 :: S r := by
  cases x with
  | zero => exact absurd rfl hx
  | succ x => simp [S, fibSigma]
lemma S_append (u v : List ℕ) : S (u ++ v) = S u ++ S v := by simp [S]

lemma fib_succ (k : ℕ) : fib (k + 1) = S (fib k) := by
  rw [fib, Function.iterate_succ_apply']; rfl

/-- φ as a function -/
def P (w : List ℕ) : List ℕ := w.flatMap phi
lemma P_nil : P [] = [] := rfl
lemma P_cons0 (r : List ℕ) : P (0 :: r) = 1 :: P r := by simp [P, phi]
lemma P_cons1 (x : ℕ) (hx : x ≠ 0) (r : List ℕ) : P (x :: r) = 0 :: 0 :: 1 :: P r := by
  cases x with
  | zero => exact absurd rfl hx
  | succ x => simp [P, phi]
lemma P_append (u v : List ℕ) : P (u ++ v) = P u ++ P v := by simp [P]

def tau : List ℕ → List ℕ
  | [] => []
  | 0 :: r => 1 :: 0 :: 0 :: tau r
  | (_ + 1) :: r => 1 :: 0 :: tau r

def rho : List ℕ → List ℕ
  | [] => []
  | 0 :: r => 0 :: 0 :: 1 :: rho r
  | (_ + 1) :: r => 0 :: 1 :: rho r

lemma rho_append (u v : List ℕ) : rho (u ++ v) = rho u ++ rho v := by
  induction u with
  | nil => rfl
  | cons x u ih => cases x <;> simp [rho, ih]

def psi : List ℕ → List ℕ
  | [] => []
  | 0 :: r => 1 :: 0 :: 0 :: 1 :: psi r
  | (_ + 1) :: r => 1 :: psi r

/-- transducer outputs: `OL w = del (0 :: tau w)`, `OS w = del (tau w)` -/
def OL : List ℕ → List ℕ
  | [] => [0]
  | 0 :: r => OS r
  | (_ + 1) :: r => 0 :: 1 :: OL r
where OS : List ℕ → List ℕ
  | [] => []
  | 0 :: r => 1 :: 0 :: OL r
  | (_ + 1) :: r => 1 :: OL r

-- basic del steps
lemma del_0100 (r : List ℕ) : del (0 :: 1 :: 0 :: 0 :: r) = del r := by simp [del]
lemma del_1 (r : List ℕ) : del (1 :: r) = 1 :: del r := by simp [del]
lemma del_00 (r : List ℕ) : del (0 :: 0 :: r) = 0 :: del (0 :: r) := by simp [del]
lemma del_0101 (r : List ℕ) : del (0 :: 1 :: 0 :: 1 :: r) = 0 :: del (1 :: 0 :: 1 :: r) := by
  simp [del]
lemma del_010 : del [0, 1, 0] = [0, 1, 0] := by simp [del]
lemma del_0 : del [0] = [0] := by simp [del]

lemma OL_spec (w : List ℕ) : del (0 :: tau w) = OL w ∧ del (tau w) = OL.OS w := by
  induction w with
  | nil => exact ⟨del_0, by simp [tau, del, OL.OS]⟩
  | cons x r ih =>
    obtain ⟨ih1, ih2⟩ := ih
    cases x with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp only [tau, OL]; rw [del_0100, ih2]
      · simp only [tau, OL.OS]; rw [del_1, del_00, ih1]
    | succ x =>
      refine ⟨?_, ?_⟩
      · simp only [tau, OL]
        cases r with
        | nil => simp [tau, OL, del]
        | cons y r' =>
          cases y with
          | zero => simp only [tau]; rw [del_0101, del_1, ← ih1]; simp [tau]
          | succ y => simp only [tau]; rw [del_0101, del_1, ← ih1]; simp [tau]
      · simp only [tau, OL.OS]; rw [del_1, ih1]

lemma tau_S2 (u : List ℕ) : 0 :: tau u = S (S u) ++ [0] := by
  induction u with
  | nil => rfl
  | cons x r ih =>
    cases x with
    | zero => simp [tau, S_cons0, S_cons1, ih]
    | succ x => simp [tau, S_cons0, S_cons1, ih]

lemma OL_rho (v r : List ℕ) : OL (rho v ++ r) = psi v ++ OL r := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    cases x with
    | zero => simp [rho, psi, OL, OL.OS, ih]
    | succ x => simp [rho, psi, OL, OL.OS, ih]

lemma rho_S (v : List ℕ) : [0, 1] ++ rho (S v) = S (S (S v)) ++ [0, 1] := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    cases x with
    | zero =>
      simp only [S_cons0, S_cons1 1 one_ne_zero, rho, List.cons_append, List.nil_append,
        List.cons.injEq, true_and] at ih ⊢
      exact ih
    | succ x =>
      simp only [S_cons0, S_cons1 _ (Nat.succ_ne_zero x), S_cons1 1 one_ne_zero, rho,
        List.cons_append, List.nil_append, List.cons.injEq, true_and] at ih ⊢
      exact ih

lemma psi_P (v : List ℕ) : psi v = P (S v) := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    cases x with
    | zero => simp only [psi, S_cons0, P_cons0, P_cons1 1 one_ne_zero, ih]
    | succ x => simp only [psi, S_cons1 _ (Nat.succ_ne_zero x), P_cons0, ih]

/-- The key identity: `del (S⁵ v ++ [0,1,0,0,1,0]) = 1 :: P (S² v) ++ [0]`. -/
lemma key (v : List ℕ) :
    del (S (S (S (S (S v)))) ++ [0, 1, 0, 0, 1, 0]) = 1 :: P (S (S v)) ++ [0] := by
  have h1 : S (S (S (S (S v)))) ++ [0, 1, 0, 0, 1, 0] = 0 :: tau ([0, 1] ++ rho (S v)) := by
    rw [tau_S2, rho_S, S_append, S_append]
    simp [S_cons0, S_cons1, S_nil]
  rw [h1, (OL_spec _).1]
  have h2 : [0, 1] ++ rho (S v) = rho (1 :: S v) := rfl
  rw [h2, ← List.append_nil (rho _), OL_rho, psi_P, S_cons1 1 one_ne_zero, P_cons0]
  rfl


lemma del_cons (a b c d : ℕ) (r : List ℕ) (h : ¬ (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0)) :
    del (a :: b :: c :: d :: r) = a :: del (b :: c :: d :: r) := by
  obtain _ | a := a
  · obtain _ | _ | b := b
    · simp [del]
    · obtain _ | c := c
      · obtain _ | d := d
        · exact absurd ⟨rfl, rfl, rfl, rfl⟩ h
        · simp [del]
      · simp [del]
    · simp [del]
  · simp [del]

lemma del_short (u : List ℕ) (h : u.length ≤ 3) : (del u).length ≤ u.length := by
  match u, h with
  | [], _ => simp [del]
  | [a], _ => simp [del]
  | [a, b], _ => obtain _ | a := a <;> simp [del]
  | [a, b, c], _ =>
    obtain _ | a := a
    · obtain _ | _ | b := b <;> simp [del]
    · simp [del]

lemma length_del (u : List ℕ) : (del u).length ≤ u.length := by
  induction h : u.length using Nat.strong_induction_on generalizing u with
  | _ L ih =>
    match u with
    | a :: b :: c :: d :: u' =>
      by_cases hp : a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
        rw [del_0100]
        have := ih u'.length (by simp at h; omega) u' rfl
        simp at h ⊢; omega
      · rw [del_cons _ _ _ _ _ hp]
        have := ih (b :: c :: d :: u').length (by simp at h ⊢; omega) _ rfl
        simp at h this ⊢; omega
    | [] => subst h; exact del_short _ (by simp)
    | [a] => subst h; exact del_short _ (by simp)
    | [a, b] => subst h; exact del_short _ (by simp)
    | [a, b, c] => subst h; exact del_short _ (by simp)

lemma del_prefix (u v : List ℕ) : ∃ p r : List ℕ, r.length ≤ 3 ∧ del u = p ++ del r ∧
    del (u ++ v) = p ++ del (r ++ v) := by
  induction h : u.length using Nat.strong_induction_on generalizing u with
  | _ L ih =>
    match u with
    | a :: b :: c :: d :: u' =>
      by_cases hp : a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
        obtain ⟨p, r, hr, h1, h2⟩ := ih u'.length (by simp at h; omega) u' rfl
        refine ⟨p, r, hr, ?_, ?_⟩
        · rw [del_0100, h1]
        · rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, del_0100, h2]
      · obtain ⟨p, r, hr, h1, h2⟩ :=
          ih (b :: c :: d :: u').length (by simp at h ⊢; omega) _ rfl
        refine ⟨a :: p, r, hr, ?_, ?_⟩
        · rw [del_cons _ _ _ _ _ hp, h1]; rfl
        · rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append,
            del_cons _ _ _ _ _ hp]
          rw [List.cons_append, List.cons_append, List.cons_append] at h2
          rw [h2]; rfl
    | [] => exact ⟨[], [], by simp, by simp, by simp⟩
    | [a] => exact ⟨[], [a], by simp, by simp, by simp⟩
    | [a, b] => exact ⟨[], [a, b], by simp, by simp, by simp⟩
    | [a, b, c] => exact ⟨[], [a, b, c], by simp, by simp, by simp⟩

-- lengths and counts
lemma len_S (w : List ℕ) : (S w).length = w.length + w.count 0 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x with
    | zero => rw [S_cons0]; simp [ih]; omega
    | succ x => rw [S_cons1 _ (Nat.succ_ne_zero x)]; simp [ih]; omega

lemma count_S (w : List ℕ) : (S w).count 0 = w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x with
    | zero => rw [S_cons0]; simp [ih]
    | succ x => rw [S_cons1 _ (Nat.succ_ne_zero x)]; simp [ih]

lemma len_P (w : List ℕ) : (P w).length + 2 * w.count 0 = 3 * w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x with
    | zero => rw [P_cons0]; simp; omega
    | succ x => rw [P_cons1 _ (Nat.succ_ne_zero x)]; simp; omega

lemma count_le (w : List ℕ) : w.count 0 ≤ w.length := List.count_le_length

lemma count_fib (k : ℕ) : 1 ≤ (fib k).count 0 := by
  cases k with
  | zero => simp [fib]
  | succ k =>
    rw [fib_succ, count_S]
    have : (fib k).length ≠ 0 := by
      cases k with
      | zero => simp [fib]
      | succ k => rw [fib_succ, len_S]; have := count_fib k; omega
    omega

lemma len_fib (k : ℕ) : k + 1 ≤ (fib k).length := by
  induction k with
  | zero => simp [fib]
  | succ k ih =>
    rw [fib_succ, len_S]
    have := count_fib k
    omega

lemma S_prefix {u w : List ℕ} (h : u <+: w) : S u <+: S w := by
  obtain ⟨t, rfl⟩ := h
  rw [S_append]; exact List.prefix_append _ _

lemma fib_prefix1 (k : ℕ) : fib k <+: fib (k + 1) := by
  induction k with
  | zero => rw [fib_succ]; simp [fib, S, fibSigma]
  | succ k ih => rw [fib_succ, fib_succ (k + 1)]; exact S_prefix ih

lemma fib_prefix (k m : ℕ) : fib k <+: fib (k + m) := by
  induction m with
  | zero => exact List.prefix_refl _
  | succ m ih => exact ih.trans (fib_prefix1 _)

lemma getD_prefix {u w : List ℕ} (h : u <+: w) (i : ℕ) (hi : i < u.length) :
    u.getD i 0 = w.getD i 0 := by
  obtain ⟨t, rfl⟩ := h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

end OMA.A287674H

open OMA.A287674H OMA.S_oeis_a287674 in
theorem OMA.solution : type_of% @OMA.S_oeis_a287674.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk := key (fib (m + 2))
  simp only [← fib_succ] at hk
  -- hk : del (fib (m + 7) ++ T) = 1 :: P (fib (m + 4)) ++ [0]
  obtain ⟨p, r, hr, h1, h2⟩ := del_prefix (fib (m + 2 + 1 + 1 + 1 + 1 + 1)) [0, 1, 0, 0, 1, 0]
  rw [h2] at hk
  have hlenT := length_del (r ++ [0, 1, 0, 0, 1, 0])
  have hlen := congrArg List.length hk
  simp only [List.length_append, List.length_cons] at hlen hlenT
  -- length of P (fib (m+4))
  have hP := len_P (fib (m + 2 + 1 + 1))
  have hc : (fib (m + 2 + 1 + 1)).count 0 = (fib (m + 2 + 1)).length := by
    rw [fib_succ (m + 2 + 1), count_S]
  have hL : (fib (m + 2 + 1 + 1)).length = (fib (m + 2 + 1)).length + (fib (m + 2)).length := by
    rw [fib_succ (m + 2 + 1), len_S, fib_succ (m + 2), count_S]
  have hl1 := len_fib (m + 2)
  have hl2 := len_fib (m + 2 + 1)
  have hplen : m + 1 < p.length := by omega
  show (del (fib (m + 1 + 1 + 5))).getD (m + 1 + 1 - 1) 0 = ((fib (m + 1)).flatMap phi).getD (m + 1 - 1) 0
  simp only [show m + 1 + 1 + 5 = m + 2 + 1 + 1 + 1 + 1 + 1 by ring, Nat.add_sub_cancel]
  rw [h1, ← getD_prefix (List.prefix_append p _) _ hplen, getD_prefix (List.prefix_append p _) _ hplen, hk]
  change (P (fib (m + 2 + 1 + 1)) ++ [0]).getD m 0 = (P (fib (m + 1))).getD m 0
  have hPl : m < (P (fib (m + 1))).length := by
    have := len_P (fib (m + 1)); have := count_le (fib (m + 1)); have := len_fib (m + 1); omega
  have hpre : P (fib (m + 1)) <+: P (fib (m + 2 + 1 + 1)) := by
    obtain ⟨t, ht⟩ := fib_prefix (m + 1) 3
    rw [show m + 2 + 1 + 1 = m + 1 + 3 by ring, ← ht, P_append]; exact List.prefix_append _ _
  rw [← getD_prefix (hpre.trans (List.prefix_append _ _)) _ hPl]
