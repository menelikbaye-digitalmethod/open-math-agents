import Mathlib

/-!
# Expected maximum of independent Rademacher walks

Source: https://mathoverflow.net/questions/157736
Credit: @strickvl

Each array of signs has the same probability. Its row sums are the endpoints of
independent simple symmetric random walks. Their expected maximum satisfies
the proposed lower bound with coefficient 1/2 whenever log k ≤ 2t, the regime
specified in the question. The bounds also cover every positive k and t.
-/

namespace OMA.S_mo_157736

namespace RademacherRounds
open Finset
open scoped Classical
noncomputable section

def score {t : ℕ} (w : Fin t → Bool) : ℝ := ∑ i, if w i then 1 else -1
def avg {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ := (∑ w, f w)/(Fintype.card Ω : ℝ)
def best {I : Type*} [Fintype I] (f : I → ℝ) : ℝ :=
  if h : (univ : Finset I).Nonempty then univ.sup' h f else 0
def M (k t : ℕ) : ℝ := avg (fun a : Fin k → Fin t → Bool => best (fun i => score (a i)))

end
end RademacherRounds

open RademacherRounds Real

theorem main :
    (∀ k t : ℕ, 0 < k → 0 < t →
      min (sqrt ((t : ℝ) * log k) / 2) (sqrt 2 / 2 * t) ≤ M k t ∧
      (log (k : ℝ) ≤ 2 * t → sqrt ((t : ℝ) * log k) / 2 ≤ M k t) ∧
      M k t ≤ min (t : ℝ) (sqrt (2 * t * log k))) ∧
    (∀ t : ℕ, M 2 t = (t : ℝ) * (Nat.centralBinom t : ℝ) / 4^t) ∧
    (∀ k l s t : ℕ, 0 < k → 0 < l → M k s + M l t ≤ M (k * l) (s + t)) := by
  sorry

end OMA.S_mo_157736
