import Mathlib

/-!
# Leading eigenvalues of two planted symmetric random matrices

Source: https://mathoverflow.net/questions/291265

Independent [0,1]-valued edge variables of mean one half include the uniform
entries in the question. Planting a k-clique concentrates the largest
eigenvalue around n times the displayed clique limit. Uniformly scattering
m forced upper-triangular cells concentrates it around n(1+p)/2 with
p=m/binom(n,2). Both bounds have square-root fluctuation scale, uniformly in
the planted set. At equal cell counts the clique limit is larger. With the
literal k(k-1) distinct upper-triangular cells it is smaller whenever that
count is feasible.
-/

namespace OMA.S_mo_291265
open Matrix MeasureTheory ProbabilityTheory
abbrev Edge (n:ℕ) := {e:Finset (Fin n) // e.card=2}
def edge {n:ℕ} (i j:Fin n) (h:i≠j) : Edge n := ⟨{i,j},by simp [h]⟩
noncomputable def planted {n:ℕ} (s:Finset (Edge n)) (u:Edge n→ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if h:i=j then 1 else if edge i j h∈s then 1 else u (edge i j h)
noncomputable def clique {n:ℕ} (c:Finset (Fin n)) : Finset (Edge n) :=
  Finset.univ.filter (fun e => e.val⊆c)
noncomputable def largest {n:ℕ} (A:Matrix (Fin n) (Fin n) ℝ) :=
  sSup {r:ℝ | ∃ v:Fin n→ℝ,v≠0 ∧ r=dotProduct v (A.mulVec v)/dotProduct v v}
noncomputable def limitI (a:ℝ) := (1+a+Real.sqrt ((1-a)^2+4*a^2))/4
noncomputable def tailP {n:ℕ} {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (u:Edge n→Ω→ℝ) (s:Finset (Edge n)) (center t:ℝ) :=
  μ.real {w | t≤|largest (planted s (fun e => u e w))-center|}
noncomputable def permMask {n:ℕ} (s:Finset (Edge n)) (π:Equiv.Perm (Edge n)) :=
  Finset.univ.filter (fun e => π e∈s)

theorem main : (∀ (n:ℕ),2≤n → ∀ {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (u:Edge n→Ω→ℝ), iIndepFun u μ →
    (∀ e,Measurable (u e) ∧ (∀ w,u e w∈Set.Icc (0:ℝ) 1) ∧ ∫ w,u e w ∂μ = 1/2) →
    ∀ t:ℝ,0<t →
      (∀ c:Finset (Fin n),t*tailP μ u (clique c) (n*limitI (c.card/(n:ℝ))) t ≤ 8*Real.sqrt n+4) ∧
      (∀ s:Finset (Edge n),
        let p := (s.card:ℝ)/(n.choose 2:ℝ)
        t*((∑ π:Equiv.Perm (Edge n), tailP μ u (permMask s π) (n*(1+p)/2) t) /
          Fintype.card (Equiv.Perm (Edge n))) ≤ 8*Real.sqrt n+4)) ∧
    ∀ a:ℝ,0<a → a<1 → (1+a^2)/2 < limitI a ∧ limitI a < (1+2*a^2)/2 := by
  sorry

end OMA.S_mo_291265
