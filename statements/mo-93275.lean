import Mathlib

/-! Bijection between CM points and Orbits.
Source: https://mathoverflow.net/questions/93275 -/
namespace OMA.S_mo_93275
noncomputable section

/-- The Diophantine solutions, in specified middle-coefficient classes modulo 12.
The parameter `P` allows one to also impose primitivity if desired. -/
def Sol (n : ℕ) (R : Set ℤ) (P : Prop) : Set (ℤ × ℤ × ℤ) :=
  {t | 0 < t.1 ∧ 0 < t.2.2 ∧
    t.2.1^2 - 24*t.1*t.2.2 = 1 - 24*(n : ℤ) ∧ t.2.1 % 12 ∈ R ∧
    (P → ∀ m : ℤ, m ∣ 6*t.1 → m ∣ t.2.1 → m ∣ t.2.2 → IsUnit m)}

def root (n : ℕ) (t : ℤ × ℤ × ℤ) : ℂ :=
  ⟨-(t.2.1 : ℝ)/(12*(t.1 : ℝ)), Real.sqrt (24*(n : ℝ)-1)/(12*(t.1 : ℝ))⟩

/-- Positive definite forms of discriminant 1-24n at level 6. In particular,
`R = {1}` imposes the Bringmann–Ono convention b ≡ 1 (mod 12). -/
def Forms (n : ℕ) (R : Set ℤ) (P : Prop) :=
  {q : ℤ × ℤ × ℤ // 0 < q.1 ∧ q.2.1^2 - 4*q.1*q.2.2 = 1 - 24*(n : ℤ) ∧
    6 ∣ q.1 ∧ q.2.1 % 12 ∈ R ∧
    (P → ∀ m : ℤ, m ∣ q.1 → m ∣ q.2.1 → m ∣ q.2.2 → IsUnit m)}

def tau (n : ℕ) (q : ℤ × ℤ × ℤ) : ℂ :=
  ⟨-(q.2.1 : ℝ)/(2*(q.1 : ℝ)), Real.sqrt (24*(n : ℝ)-1)/(2*(q.1 : ℝ))⟩

/-- Union of the Möbius point orbits under Γ₀(6), expressed without choosing
representatives, either for the forms or for the stabilizer cosets. -/
def OrbitUnion (n : ℕ) (R : Set ℤ) (P : Prop) : Set ℂ :=
  {z | ∃ (q : Forms n R P) (a b c d : ℤ), a*d-b*c=1 ∧ 6 ∣ c ∧
    z = ((a : ℂ)*tau n q.val + (b : ℂ))/((c : ℂ)*tau n q.val + (d : ℂ))}

theorem main : ∀ (n : ℕ), 0 < n → ∀ (R : Set ℤ) (P : Prop),
    Set.BijOn (root n) (Sol n R P) (OrbitUnion n R P) := by sorry

end
end OMA.S_mo_93275
