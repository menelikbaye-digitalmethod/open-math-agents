import OMAStatements.S_oeis_a054860
import Mathlib

/-! The conditional formalization by Reams and Helfgott at calr3/ternary-goldbach,
commit 2301f04, supplies the analytic route. This split separates its two
explicit numerical inputs. A small binary window and 245 prime rungs give an
unconditional finite part. MechaNuggan observed the sorting step in the team notes. -/
namespace OMA.R_oeis_a054860_R1


theorem sorted_triple {N : ℕ} (t : (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p+q+r=N)) :
    ∃ x y z : ℕ, x.Prime ∧ y.Prime ∧ z.Prime ∧ x ≤ y ∧ y ≤ z ∧ x+y+z=N := by
  obtain ⟨p,q,r,hp,hq,hr,h⟩ := t
  rcases le_total p q with a|a
  · rcases le_total q r with b|b
    · exact ⟨p,q,r,hp,hq,hr,a,b,h⟩
    · rcases le_total p r with c|c
      · exact ⟨p,r,q,hp,hr,hq,c,b,by omega⟩
      · exact ⟨r,p,q,hr,hp,hq,c,a,by omega⟩
  · rcases le_total p r with b|b
    · exact ⟨q,p,r,hq,hp,hr,a,b,by omega⟩
    · rcases le_total q r with c|c
      · exact ⟨q,r,p,hq,hr,hp,c,b,by omega⟩
      · exact ⟨r,q,p,hr,hq,hp,c,a,by omega⟩

theorem count_iff (n : ℕ) : 0 < OMA.S_oeis_a054860.a n ↔ (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p+q+r=2*n+1) := by
  unfold OMA.S_oeis_a054860.a
  rw [Finset.card_pos]
  constructor
  · rintro ⟨⟨p,q,r⟩,mem⟩
    obtain ⟨_,hp,hq,hr,_,_,sum⟩ := Finset.mem_filter.mp mem
    exact ⟨p,q,r,hp,hq,hr,sum⟩
  · intro three
    obtain ⟨p,q,r,hp,hq,hr,pq,qr,sum⟩ := sorted_triple three
    refine ⟨⟨p,q,r⟩,Finset.mem_filter.mpr ⟨?_,hp,hq,hr,pq,qr,sum⟩⟩
    simp only [Finset.mem_product,Finset.mem_range]
    exact ⟨by omega,by omega,by omega⟩


def H1 : Prop :=
  (∀ m : ℕ, Even m → 4 ≤ m → m ≤ 4096 → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=m)) ∧
  (∀ n : ℕ, 2 < n → 2*n+1 ≤ 1000000 → 0 < OMA.S_oeis_a054860.a n)

/-- The remaining range of binary Goldbach in the computation of
Oliveira e Silva, Herzog and Pardi. -/
def H2 : Prop := ∀ m : ℕ, 4096 < m → m ≤ 4*10^18 → Even m → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=m)

/-- Platt's finite-height verification for primitive Dirichlet characters. -/
def H3 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    (Odd q → q ≤ 300000 → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      |ρ.im| ≤ 1e8 / q → ρ.re = 1 / 2) ∧
    (Even q → q ≤ 400000 → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      |ρ.im| ≤ max (1e8 / q : ℝ) (200 + 7.5e7 / q) → ρ.re = 1 / 2)

/-- Port the conditional analytic/numerical transfer above the locally verified
range. The external theorem is stated on arbitrary odd integers above five. -/
def H4 : Prop :=
  (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    (Odd q → q ≤ 300000 → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      |ρ.im| ≤ 1e8 / q → ρ.re = 1 / 2) ∧
    (Even q → q ≤ 400000 → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      |ρ.im| ≤ max (1e8 / q : ℝ) (200 + 7.5e7 / q) → ρ.re = 1 / 2)) →
  (∀ m : ℕ, Even m → 4 ≤ m → m ≤ 4*10^18 → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=m)) →
  ∀ N : ℕ, Odd N → 1000000 < N → (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p+q+r=N)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a054860.main := by
  intro small larger zeros transfer n low
  by_cases finite : 2*n+1 ≤ 1000000
  · exact small.2 n low finite
  apply (count_iff n).mpr
  apply transfer zeros _ (2*n+1) ⟨n,rfl⟩ (by omega)
  intro m even lowM highM
  by_cases base : m ≤ 4096
  · exact small.1 m even lowM base
  · exact larger m (by omega) highM even
end OMA.R_oeis_a054860_R1
