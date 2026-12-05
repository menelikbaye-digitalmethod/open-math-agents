import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3

/-! A shorter interval proof of the five-part inequality.
The interval method was introduced by @STARDUSTLC666; this version uses
existential edge tests and standard list quantification. Apache-2.0.
Credit for this revision: @science-prince. -/

namespace Pentagonal

abbrev Row := Fin 5 → ℕ
def good (a t : Row) : Prop := ∃ i,
  a i*a (i+1) + min (t i+t (i+1)+t (i+3)) (t (i+2)+t (i+4)) ≤ 25+t i*t (i+1)

def box (a l u : Row) : Bool := decide (∃ i : Fin 5,
  a i*a (i+1) + min (u i+u (i+1)+u (i+3)) (u (i+2)+u (i+4)) ≤ 25+l i*l (i+1))

def check (a l u : Row) : List (Fin 5) → Bool
  | [] => box a l u
  | i::s => box a l u || ((List.range (u i+1)).all fun x =>
      check a (Function.update l i x) (Function.update u i x) s)

lemma box_sound {a t l u : Row} (h : box a l u = true) (hl : l ≤ t) (hu : t ≤ u) :
    good a t := by
  obtain ⟨i, hi⟩ := of_decide_eq_true h
  refine ⟨i, ?_⟩
  exact (Nat.add_le_add_left (min_le_min
    (Nat.add_le_add (Nat.add_le_add (hu i) (hu (i+1))) (hu (i+3)))
    (Nat.add_le_add (hu (i+2)) (hu (i+4)))) _).trans
    (hi.trans (Nat.add_le_add_left (Nat.mul_le_mul (hl i) (hl (i+1))) _))

lemma sound (a t : Row) (s : List (Fin 5)) : ∀ l u,
    check a l u s = true → l ≤ t → t ≤ u → good a t := by
  induction s with
  | nil =>
    intro l u h hl hu
    exact box_sound (by simpa [check] using h) hl hu
  | cons i s ih =>
    intro l u h hl hu
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact box_sound h hl hu
    · apply ih (Function.update l i (t i)) (Function.update u i (t i))
        (List.all_eq_true.mp h (t i) (List.mem_range.mpr (Nat.lt_succ_of_le (hu i))) )
      · intro j
        by_cases e : j = i
        · simp [e]
        · rw [Function.update_of_ne e]
          exact hl j
      · intro j
        by_cases e : j = i
        · simp [e]
        · rw [Function.update_of_ne e]
          exact hu j

def through (p : ℕ → Bool) (n : ℕ) := (List.range (n+1)).all p
lemma at_le {p : ℕ → Bool} {n x : ℕ} (h : through p n = true) (hx : x ≤ n) :
    p x = true := List.all_eq_true.mp h x (List.mem_range.mpr (by omega))

def slice (m : ℕ) :=
  let r := 24-5*m
  through (fun b => through (fun c => through (fun d =>
    let a : Row := ![m,m+b,m+c,m+d,m+(r-b-c-d)]
    check a (fun _ => 0) a [0,1,2,3,4]) (r-b-c)) (r-b)) r

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma cert (m : ℕ) (hm : 1 ≤ m) (hm4 : m ≤ 4) : slice m = true := by
  interval_cases m <;> decide +kernel

lemma least (a t : Row) (ha : ∑ i, a i = 24) (ht : t ≤ a)
    (hm : ∀ i, a 0 ≤ a i) : good a t := by
  rw [Fin.sum_univ_five] at ha
  have h1 := hm 1; have h2 := hm 2; have h3 := hm 3; have h4 := hm 4
  by_cases h0 : a 0 = 0
  · refine ⟨0, ?_⟩
    calc
      a 0*a 1 + min (t 0+t 1+t 3) (t 2+t 4)
          = min (t 0+t 1+t 3) (t 2+t 4) := by simp [h0]
      _ ≤ t 2+t 4 := min_le_right _ _
      _ ≤ a 2+a 4 := Nat.add_le_add (ht 2) (ht 4)
      _ ≤ 24 := by omega
      _ ≤ 25 + t 0*t 1 := by omega
  · have hc := cert (a 0) (by omega) (by omega)
    have hb := at_le hc (show a 1-a 0 ≤ 24-5*a 0 by omega)
    have hd := at_le hb (show a 2-a 0 ≤ 24-5*a 0-(a 1-a 0) by omega)
    have he := at_le hd (show a 3-a 0 ≤ 24-5*a 0-(a 1-a 0)-(a 2-a 0) by omega)
    have row : (![a 0,a 0+(a 1-a 0),a 0+(a 2-a 0),a 0+(a 3-a 0),
        a 0+(24-5*a 0-(a 1-a 0)-(a 2-a 0)-(a 3-a 0))] : Row) = a := by
      funext i; fin_cases i <;> simp <;> omega
    change check _ (fun _ => 0) _ [0,1,2,3,4] = true at he
    rw [row] at he
    exact sound a t _ _ _ he (fun _ => Nat.zero_le _) ht

end Pentagonal

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R3.H1 := by
  intro a t ha ht
  obtain ⟨r, _, hr⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  let b (i : Fin 5) := a (r+i)
  have hb : ∑ i, b i = 24 :=
    (Fintype.sum_equiv (Equiv.addLeft r) b a (fun _ => rfl)).trans ha
  obtain ⟨i, hi⟩ := Pentagonal.least b (fun i => t (r+i)) hb
    (fun j => ht (r+j)) (fun j => by simpa [b] using hr (r+j) (Finset.mem_univ _))
  exact ⟨r+i, by simpa [b, add_assoc] using hi⟩
