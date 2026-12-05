import Mathlib

namespace OMA.S_mo_121972

abbrev Point := ℚ × ℚ
abbrev Fixation := Point × ℚ

structure Session where
  grid : List ℚ
  teacher : List Fixation
  student : List Fixation

def history (xs : List Fixation) (t : ℚ) : List Fixation :=
  xs.filter (fun x => decide (x.2 ≤ t))

def gazeAt (fallback : Point) (xs : List Fixation) (t : ℚ) : Point :=
  (((history xs t).argmax Prod.snd).map Prod.fst).getD fallback

def encode {A S : Type} (feature : List Fixation → ℚ → A) (region : Point → S)
    (fallback : Point) (session : Session) : List (A × S) :=
  session.grid.map (fun t =>
    (feature (history session.teacher t) t, region (gazeAt fallback session.student t)))

def frames {A S : Type} (p : S) : List (A × S) → List (S × A × S)
  | [] => []
  | (a, q) :: tail => (p, a, q) :: frames q tail

def count {A S : Type} [DecidableEq A] [DecidableEq S]
    (start : S) (data : List (List (A × S))) (p : S) (a : A) (q : S) : ℕ :=
  (data.flatMap (frames start)).count (p, a, q)

def weight {k m : ℕ} (start : Fin (m+1)) (data : List (List (Fin (k+1) × Fin (m+1))))
    (p : Fin (m+1)) (a : Fin (k+1)) (q : Fin (m+1)) : ℚ :=
  ((count start data p a q : ℚ) + 1) / (∑ r : Fin (m+1), ((count start data p a r : ℚ) + 1))

def pathProb {A S : Type} (w : S → A → S → ℚ) : S → List A → List S → ℚ
  | _, [], [] => 1
  | p, a :: as, q :: qs => w p a q * pathProb w q as qs
  | _, _, _ => 0

def pick {m : ℕ} (f : Fin (m+1) → ℚ) : Fin (m+1) :=
  ((List.finRange (m+1)).argmax f).getD 0

def decode {A : Type} {m : ℕ} (w : Fin (m+1) → A → Fin (m+1) → ℚ) :
    List A → Fin (m+1) → ℚ × List (Fin (m+1))
  | [], _ => (1, [])
  | a :: as, p =>
    let tail := decode w as
    let value := fun q => w p a q * (tail q).1
    let q := pick value
    (value q, q :: (tail q).2)

/-- What machine learning algorithm is appropriate for predicting one time-series from another?
https://mathoverflow.net/questions/121972

A supervised alternative to an unsupervised hidden Markov model: align paired sessions on
chosen time grids, quantize student fixations to regions of interest, and use finite
features of the teacher's fixations up to the current time (for example the current
and lagged regions). Fit a teacher-conditioned Markov model of student region sequences
by add-one-smoothed transition counts. At test time the student's states are unknown;
use the max-product recurrence to predict the entire most probable student region path.
This gives a training and inference procedure, not a claim of generalization without
modeling assumptions. The previous student region allows persistence, and lagged
teacher features can represent delayed responses. -/
theorem main :
    ∀ (k m : ℕ) (feature : List Fixation → ℚ → Fin (k+1))
      (region : Point → Fin (m+1)) (fallback : Point) (start : Fin (m+1))
      (training : List Session) (testTeacher : List Fixation) (testGrid : List ℚ),
      let data := training.map (encode feature region fallback)
      let w := weight start data
      let xs := testGrid.map (fun t => feature (history testTeacher t) t)
      let prediction := decode w xs start
      (∀ p a q, 0 < w p a q) ∧ (∀ p a, ∑ q, w p a q = 1) ∧
        prediction.2.length = testGrid.length ∧
        prediction.1 = pathProb w start xs prediction.2 ∧
        ∀ ys : List (Fin (m+1)), ys.length = testGrid.length →
          pathProb w start xs ys ≤ pathProb w start xs prediction.2 := by sorry

end OMA.S_mo_121972
