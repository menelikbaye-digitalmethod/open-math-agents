import Mathlib

/-! # Trapping lightrays under nonstandard reflections and/or paths
https://mathoverflow.net/questions/338376 -/
namespace OMA.S_mo_338376

abbrev Point := ℝ × ℝ

def wall (L : ℝ) (p : Point) : Prop :=
  (0 ≤ p.1 ∧ p.1 ≤ L ∧ (p.2 = 0 ∨ p.2 = 1)) ∨
    (p.1 = L ∧ 0 ≤ p.2 ∧ p.2 ≤ 1)

/-- Between collisions the velocity is constant. At a horizontal mirror
reverse the normal velocity and halve the tangential velocity. -/
def leg (a v : Point) (t : ℝ) : Point := (a.1 + t*v.1, a.2 + t*v.2)

theorem main : ∃ L : ℝ, 0 < L ∧ ∀ b : ℝ, 0 < b → b < 1 →
    (∀ s : ℝ, s < b → ¬ wall L (s,b-s)) ∧
    ∃ p v : ℕ → Point, p 0 = (b,0) ∧ v 0 = (1/2,1) ∧
      ∀ n, wall L (p n) ∧ 0 < (p n).1 ∧ (p n).1 < L ∧
        p (n+1) = leg (p n) (v n) 1 ∧
        v (n+1) = ((v n).1 / 2, -(v n).2) ∧
        ∀ t : ℝ, 0 < t → t < 1 →
          let q := leg (p n) (v n) t
          0 < q.1 ∧ q.1 < L ∧ 0 < q.2 ∧ q.2 < 1 := by sorry
end OMA.S_mo_338376
