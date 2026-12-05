import OMAStatements.S_oeis_a141823

/-!
Zaremba's bound follows from constructive coverage of even and odd denominators
by bounded continuants. Starting from (a,1) with 2 ≤ a ≤ 5, each step
(x,y) ↦ (d*x+y,x) uses an integer 1 ≤ d ≤ 5. We prove that this produces a
coprime numerator, recovers the word in the Euclidean algorithm, and has
enough fuel in the catalogue's quotient function. The lower bound is proved
unconditionally by examining the last positive Euclidean quotient.
-/

namespace OMA.R_oeis_a141823_R1

open OMA.S_oeis_a141823

private theorem quots_zero (f a : ℕ) : quotsAux f a 0 = [] := by
  cases f <;> simp [quotsAux]

private theorem euclidean_lower (f a b : ℕ) (hf : b ≤ f) (hb : 0 < b) (hab : b < a) :
    2 ≤ (quotsAux f a b).foldr max 0 := by
  induction f generalizing a b with
  | zero => omega
  | succ f ih =>
    simp only [quotsAux, if_neg hb.ne', List.foldr_cons]
    by_cases hm : a % b = 0
    · have he : a / b * b = a := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)
      have hd : 2 ≤ a / b := by
        by_contra! h
        have hh : a / b ≤ 1 := by omega
        have hx := Nat.mul_le_mul_right b hh
        simp only [he, one_mul] at hx
        omega
      exact hd.trans (le_max_left _ _)
    · have hx : a % b < b := Nat.mod_lt a hb
      exact (ih b (a % b) (by omega) (Nat.pos_of_ne_zero hm) hx).trans (le_max_right _ _)

private theorem continuant_correct (last : ℕ) (hlo : 2 ≤ last) (hhi : last ≤ 5)
    (w : List ℕ) (hw : ∀ d ∈ w, 1 ≤ d ∧ d ≤ 5) :
    let q := w.foldr (fun d (q : ℕ × ℕ) => (d * q.1 + q.2, q.1)) (last, 1)
    0 < q.2 ∧ q.2 < q.1 ∧ Nat.Coprime q.2 q.1 ∧
      ∀ f : ℕ, q.2 ≤ f → (quotsAux f q.1 q.2).foldr max 0 ≤ 5 := by
  induction w with
  | nil =>
    change 0 < (1 : ℕ) ∧ 1 < last ∧ Nat.Coprime 1 last ∧
      (∀ f : ℕ, 1 ≤ f → (quotsAux f last 1).foldr max 0 ≤ 5)
    refine ⟨by decide, by omega, Nat.coprime_one_left _, ?_⟩
    intro f hf
    cases f with
    | zero => omega
    | succ f =>
      have hsingle : quotsAux (f + 1) last 1 = [last] := by
        rw [quotsAux, if_neg (by decide : (1 : ℕ) ≠ 0), Nat.div_one, Nat.mod_one, quots_zero]
      simpa [hsingle] using hhi
  | cons d w ih =>
    let q : ℕ × ℕ := w.foldr (fun d (q : ℕ × ℕ) => (d * q.1 + q.2, q.1)) (last, 1)
    have prev := ih (fun x hx => hw x (List.mem_cons_of_mem d hx))
    change 0 < q.2 ∧ q.2 < q.1 ∧ Nat.Coprime q.2 q.1 ∧
      (∀ f : ℕ, q.2 ≤ f → (quotsAux f q.1 q.2).foldr max 0 ≤ 5) at prev
    obtain ⟨hb, hba, hcp, hfold⟩ := prev
    obtain ⟨hd1, hd5⟩ := hw d (List.mem_cons_self ..)
    have ha : 0 < q.1 := by omega
    have hlarge : q.1 < d * q.1 + q.2 := by
      have hx : q.1 ≤ d * q.1 := by simpa using Nat.mul_le_mul_right q.1 hd1
      omega
    have hrem : (d * q.1 + q.2) % q.1 = q.2 := by
      exact Nat.mul_add_mod_of_lt hba
    have hquot : (d * q.1 + q.2) / q.1 = d := by
      rw [Nat.mul_comm d q.1, Nat.mul_add_div ha, Nat.div_eq_of_lt hba, add_zero]
    refine ⟨ha, hlarge, ?_, ?_⟩
    · change Nat.gcd q.1 (d * q.1 + q.2) = 1
      rw [Nat.gcd_rec q.1, hrem]
      exact hcp
    · intro f hf
      change (quotsAux f (d * q.1 + q.2) q.1).foldr max 0 ≤ 5
      cases f with
      | zero => change q.1 ≤ 0 at hf; omega
      | succ f =>
        change q.1 ≤ f + 1 at hf
        simp only [quotsAux, if_neg ha.ne', hquot, hrem, List.foldr_cons]
        exact max_le hd5 (hfold f (by omega))

/-- Constructive continuant coverage for the even denominators. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n % 2 = 0 → ∃ last : ℕ, 2 ≤ last ∧ last ≤ 5 ∧
    ∃ w : List ℕ, (∀ d ∈ w, 1 ≤ d ∧ d ≤ 5) ∧
      (w.foldr (fun d (q : ℕ × ℕ) => (d * q.1 + q.2, q.1)) (last, 1)).1 = n

/-- Constructive continuant coverage for the odd denominators. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n % 2 = 1 → ∃ last : ℕ, 2 ≤ last ∧ last ≤ 5 ∧
    ∃ w : List ℕ, (∀ d ∈ w, 1 ≤ d ∧ d ≤ 5) ∧
      (w.foldr (fun d (q : ℕ × ℕ) => (d * q.1 + q.2, q.1)) (last, 1)).1 = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a141823.main := by
  intro even odd n hn
  have hword : ∃ last : ℕ, 2 ≤ last ∧ last ≤ 5 ∧
      ∃ w : List ℕ, (∀ d ∈ w, 1 ≤ d ∧ d ≤ 5) ∧
        (w.foldr (fun d (q : ℕ × ℕ) => (d * q.1 + q.2, q.1)) (last, 1)).1 = n := by
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h
    · exact even n hn h
    · exact odd n hn h
  obtain ⟨last, hl, hh, w, hw, he⟩ := hword
  let q := w.foldr (fun d (s : ℕ × ℕ) => (d * s.1 + s.2, s.1)) (last, 1)
  have hq : q.1 = n := he
  obtain ⟨hp, ht, hc, hbound⟩ := continuant_correct last hl hh w hw
  have hm : (quots n q.2).foldr max 0 ∈
      {v | ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 = v} := by
    refine ⟨q.2, hp, ?_, ?_, rfl⟩
    · rw [← hq]
      exact ht
    · rw [← hq]
      exact hc
  constructor
  · exact le_csInf ⟨_, hm⟩ (by
      rintro v ⟨k, hk, hkn, _, rfl⟩
      exact euclidean_lower k n k le_rfl hk hkn)
  · refine (Nat.sInf_le hm).trans ?_
    rw [← hq]
    exact hbound q.2 le_rfl

end OMA.R_oeis_a141823_R1
