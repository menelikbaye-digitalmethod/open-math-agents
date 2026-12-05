import Mathlib

namespace OMA.S_mo_207215

abbrev Sites (d : ℕ) := Fin d → ℤ
abbrev Law {d : ℕ} (Λ : Finset (Sites d)) := (Λ → Bool) → ℝ

noncomputable def mean {d : ℕ} {Λ : Finset (Sites d)} (p : Law Λ)
    (F : (Λ → Bool) → ℝ) : ℝ := ∑ x, p x * F x

def bit {ι : Type*} (x : ι → Bool) (i : ι) : ℝ := if x i then 1 else 0

noncomputable def separation {d : ℕ} (u v : Sites d) : ℝ :=
  Real.sqrt (∑ j, ((u j : ℝ) - v j) ^ 2)

noncomputable def block {d : ℕ} {Λ : Finset (Sites d)} (S : Finset Λ)
    (f : Λ → ℝ) (x : Λ → Bool) : ℝ := Real.exp (∑ i ∈ S, f i * bit x i)

noncomputable def low {ι : Type*} (S : Finset ι) (f : ι → ℝ) : ℝ :=
  Real.exp (∑ i ∈ S, min 0 (f i))

noncomputable def high {ι : Type*} (S : Finset ι) (f : ι → ℝ) : ℝ :=
  Real.exp (∑ i ∈ S, max 0 (f i))

theorem main : ∀ (d : ℕ) (Λ : Finset (Sites d)) (p : Law Λ) (c C : ℝ),
    (∀ x, 0 ≤ p x) → (∑ x, p x) = 1 → 0 < c → 0 < C →
    (∀ i j : Λ, mean p (fun x => bit x i * bit x j) -
      mean p (fun x => bit x i) * mean p (fun x => bit x j) ≤
      c * Real.exp (-C * separation i.val j.val)) →
    ∀ (f : Λ → ℝ) (S : Finset Λ),
      let T := Finset.univ \ S
      let a := mean p (block S f)
      let b := mean p (block T f)
      a * b - min ((a - low S f) * (b - low T f)) ((high S f - a) * (high T f - b))
        ≤ mean p (block Finset.univ f) := by
  sorry

end OMA.S_mo_207215
