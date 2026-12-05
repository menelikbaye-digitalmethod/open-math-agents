import OMAStatements.S_oeis_a341334

namespace OMA.S_oeis_a341334

def queue (k : ℕ) : List Bool := (run (3*k+2)).map Prod.fst

theorem visit_zero : visit 0 = true := rfl

theorem visit_one : visit 1 = false := rfl

theorem queue_zero : queue 0 = [true, false] := rfl

theorem ring_three (a b : Bool) (e : EdgeLabel) (tail : Ring) :
    step (step (step ((a, .f) :: (b, e) :: tail))) =
      setNextF (tail ++ [(a, .f), (b, .plain), (false, .plain)]) := by
  simp [step, List.append_assoc]

theorem ring_frame (k : ℕ) :
    ∃ a b e tail, run (3*k+2) = (a, .f) :: (b, e) :: tail := by
  induction k with
  | zero => exact ⟨true, false, .plain, [], rfl⟩
  | succ k ih =>
    obtain ⟨a, b, e, tail, h⟩ := ih
    have h' : 3 * (k + 1) + 2 = (3*k+2)+1+1+1 := by omega
    rw [h', run, run, run, h, ring_three]
    cases tail with
    | nil => exact ⟨a, b, .plain, [(false, .plain)], rfl⟩
    | cons v tail =>
      obtain ⟨v, ev⟩ := v
      cases tail with
      | nil => exact ⟨v, a, .f, [(b, .plain), (false, .plain)], rfl⟩
      | cons w l => exact ⟨v, w.1, w.2, l ++ _, rfl⟩

theorem visit_fresh (k : ℕ) : visit (3*k+4) = false := by
  obtain ⟨a, b, e, tail, h⟩ := ring_frame k
  rw [visit, run, run, h]
  rfl

theorem ring_map_f (r : Ring) : (setNextF r).map Prod.fst = r.map Prod.fst := by
  cases r with
  | nil => rfl
  | cons v tail => rfl

theorem queue_block (k : ℕ) :
    ∃ a b tail, queue k = a :: b :: tail ∧ visit (3*k+2) = a ∧
      visit (3*k+3) = b ∧ queue (k+1) = tail ++ [a,b,false] := by
  obtain ⟨a, b, e, tail, h⟩ := ring_frame k
  refine ⟨a, b, tail.map Prod.fst, ?_, ?_, ?_, ?_⟩
  · simp [queue, h]
  · simp [visit, h]
  · rw [visit, run, h]
    rfl
  · have h' : 3 * (k + 1) + 2 = (3*k+2)+1+1+1 := by omega
    rw [queue, h', run, run, run, h, ring_three, ring_map_f, List.map_append]
    rfl

section Fifo

variable (v : ℕ → Bool) (q : ℕ → List Bool)
  (hv0 : v 0 = true) (hv1 : v 1 = false)
  (hfresh : ∀ k, v (3*k+4) = false)
  (hq0 : q 0 = [true, false])
  (hblock : ∀ k, ∃ a b tail, q k = a :: b :: tail ∧
    v (3*k+2) = a ∧ v (3*k+3) = b ∧ q (k+1) = tail ++ [a,b,false])

include hv0 hv1 hfresh hq0 hblock

/-- The outstanding visits after block k have times 2k through 3k+1. -/
private theorem queue_of_visits (k : ℕ) :
    q k = (List.range' (2*k) (k+2)).map v := by
  induction k with
  | zero => simpa [List.range'_succ, hv0, hv1] using hq0
  | succ k ih =>
    obtain ⟨a,b,tail,hq,ha,hb,hnext⟩ := hblock k
    rw [hq] at ih
    simp only [List.range'_succ, List.map_cons, List.cons.injEq] at ih
    obtain ⟨_,_,htail⟩ := ih
    rw [hnext, htail, ← ha, ← hb, ← hfresh k]
    rw [show 2 * (k+1) = 2*k+1+1 by omega,
      show k+1+2 = k+3 by omega, ← List.range'_append_1, List.map_append]
    congr 1
    simp [List.range'_succ, show 2*k+1+1+k = 3*k+2 by omega,
      show 3*k+2+1 = 3*k+3 by omega, show 3*k+2+1+1 = 3*k+4 by omega]

theorem fifo_revisit (n : ℕ) : v (n + n/2 + 2) = v n := by
  let k := n/2
  have hi := queue_of_visits v q hv0 hv1 hfresh hq0 hblock k
  obtain ⟨a,b,tail,hq,ha,hb,_⟩ := hblock k
  rw [hq] at hi
  simp only [List.range'_succ, List.map_cons, List.cons.injEq] at hi
  obtain ⟨he,ho,_⟩ := hi
  have hk : n/2 = k := rfl
  rcases (show n=2*k ∨ n=2*k+1 by omega) with heven | hodd
  · calc
      v (n+n/2+2) = v (3*k+2) := congrArg v (by omega)
      _ = a := ha
      _ = v (2*k) := he
      _ = v n := congrArg v heven.symm
  · calc
      v (n+n/2+2) = v (3*k+3) := congrArg v (by omega)
      _ = b := hb
      _ = v (2*k+1) := ho
      _ = v n := congrArg v hodd.symm

end Fifo

/-- The one-prefix map carries precisely the previous occurrence's marker. -/
lemma positions_from_visits (v : ℕ → Bool) (h0 : v 0 = true) (h1 : v 1 = false)
    (fresh : ∀ k, v (3 * k + 4) = false)
    (repeatVisit : ∀ p, v (p + p / 2 + 2) = v p) (n : ℕ) :
    (∃ w : List Bool, false ∉ w ∧ wordPosition w = n) ↔ v n = true := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    induction w with
    | nil => exact h0
    | cons b w ih =>
      cases b with
      | false => simp at hw
      | true =>
        have h := ih (by simpa using hw)
        change v (3 * wordPosition w / 2 + 2) = true
        rw [show 3 * wordPosition w / 2 = wordPosition w + wordPosition w / 2 by omega,
          repeatVisit]
        exact h
  · induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hz : n = 0
      · exact ⟨[], by simp, hz.symm⟩
      by_cases hsingle : n = 1
      · simp [hsingle, h1] at hn
      by_cases hnew : n % 3 = 1
      · let k := (n - 4) / 3
        have he : n = 3 * k + 4 := by dsimp [k]; omega
        rw [he, fresh] at hn
        cases hn
      · let p := if n % 3 = 2 then 2 * ((n - 2) / 3) else 2 * ((n - 3) / 3) + 1
        have hp : p + p / 2 + 2 = n := by
          dsimp [p]
          split <;> omega
        have hprev : v p = true := by rw [← repeatVisit p, hp]; exact hn
        obtain ⟨w, hw, hpos⟩ := ih p (by omega) hprev
        refine ⟨true :: w, by simpa using hw, ?_⟩
        change 3 * wordPosition w / 2 + 2 = n
        rw [hpos]
        omega

/-- Including the empty input gives a counterexample to literal equality with
the one-based list of positions. -/
theorem zero_is_extra :
    visit 0 = true ∧ ¬ (∃ w : List Bool, w ≠ [] ∧ false ∉ w ∧ wordPosition w = 0) := by
  refine ⟨visit_zero, ?_⟩
  rintro ⟨w, hw, _, h⟩
  cases w with
  | nil => exact hw rfl
  | cons b t => cases b <;> simp [wordPosition] at h

end OMA.S_oeis_a341334

open OMA.S_oeis_a341334

theorem OMA.solution : type_of% @OMA.S_oeis_a341334.main := by
  intro n _
  exact positions_from_visits visit visit_zero visit_one visit_fresh
    (fifo_revisit visit queue visit_zero visit_one visit_fresh queue_zero queue_block) n
