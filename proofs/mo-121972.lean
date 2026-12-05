import OMAStatements.S_mo_121972
import Mathlib

open OMA.S_mo_121972

private theorem pick_max {m : ℕ} (f : Fin (m+1) → ℚ) (q : Fin (m+1)) :
    f q ≤ f (pick f) := by
  cases h : (List.finRange (m+1)).argmax f with
  | none =>
    have he := List.argmax_eq_none.mp h
    have hh := congrArg List.length he
    simp at hh
  | some r =>
    have hr := (List.argmax_eq_some_iff.mp h).2.1 q (by simp)
    simpa [pick, h] using hr

private theorem decode_spec {A : Type} {m : ℕ}
    (w : Fin (m+1) → A → Fin (m+1) → ℚ) (hw : ∀ p a q, 0 ≤ w p a q)
    (xs : List A) (p : Fin (m+1)) :
    (decode w xs p).2.length = xs.length ∧
    (decode w xs p).1 = pathProb w p xs (decode w xs p).2 ∧
    ∀ ys : List (Fin (m+1)), ys.length = xs.length →
      pathProb w p xs ys ≤ (decode w xs p).1 := by
  induction xs generalizing p with
  | nil =>
    simp only [decode, List.length_nil, pathProb, true_and]
    intro ys hy
    have := List.eq_nil_of_length_eq_zero hy
    subst ys
    exact le_rfl
  | cons a as ih =>
    let v := fun q => w p a q * (decode w as q).1
    let q := pick v
    change (q :: (decode w as q).2).length = (a :: as).length ∧
      v q = pathProb w p (a :: as) (q :: (decode w as q).2) ∧ _
    refine ⟨?_, ?_, ?_⟩
    · simpa using (ih q).1
    · change w p a q * (decode w as q).1 = w p a q * pathProb w q as (decode w as q).2
      rw [(ih q).2.1]
    · intro ys hy
      cases ys with
      | nil => simp at hy
      | cons r rs =>
        have hlen : rs.length = as.length := by simpa using hy
        change w p a r * pathProb w r as rs ≤ v q
        exact (mul_le_mul_of_nonneg_left ((ih r).2.2 rs hlen) (hw p a r)).trans
          (pick_max v r)

theorem OMA.solution : type_of% @OMA.S_mo_121972.main := by
  intro k m feature region fallback start training testTeacher testGrid
  dsimp only
  let data := training.map (encode feature region fallback)
  let w := weight start data
  let xs := testGrid.map (fun t => feature (history testTeacher t) t)
  have hn (p : Fin (m+1)) (a : Fin (k+1)) (q : Fin (m+1)) :
      0 < (count start data p a q : ℚ) + 1 := by positivity
  have hd (p : Fin (m+1)) (a : Fin (k+1)) :
      0 < ∑ q : Fin (m+1), ((count start data p a q : ℚ) + 1) := by
    exact Finset.sum_pos (fun q _ => hn p a q) Finset.univ_nonempty
  have hp (p : Fin (m+1)) (a : Fin (k+1)) (q : Fin (m+1)) : 0 < w p a q :=
    div_pos (hn p a q) (hd p a)
  have hs (p : Fin (m+1)) (a : Fin (k+1)) : ∑ q, w p a q = 1 := by
    simp only [w, weight, ← Finset.sum_div]
    exact div_self (ne_of_gt (hd p a))
  obtain ⟨hl, he, hmax⟩ := decode_spec w (fun p a q => (hp p a q).le) xs start
  have hxs : xs.length = testGrid.length := by simp [xs]
  refine ⟨hp, hs, hl.trans hxs, he, ?_⟩
  intro ys hy
  rw [← he]
  exact hmax ys (hy.trans hxs.symm)
