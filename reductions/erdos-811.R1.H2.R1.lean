import OMAReductions.R_erdos_811_R1
import Mathlib

open Finset Filter MeasureTheory OMA.S_erdos_811

namespace OMA.R_erdos_811_R1_H2_R1

def H1 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, n % 6 = 1 →
    ∀ c : Sym2 (Fin n) → Fin 6, Balanced c → (∀ f, ¬ RainbowC6 c f) →
    ∀ H : Finset (Fin 6), H.card = 3 → ∀ side : Fin n → Bool, ∀ flip : Bool,
      δ ≤ (∑ x : Fin n, (∑ y : Fin n,
        if (decide (c s(x,y) ∈ H) != (side x ^^ side y ^^ flip)) then (1:ℝ) else 0) / n) / n

def H2 : Prop := by
  classical
  exact
  ∀ δ:ℝ, 0<δ →
  (∀ N, ∃ n≥N, n%6=1 ∧ ∃ c:Sym2 (Fin n)→Fin 6, Balanced c ∧ (∀ f, ¬RainbowC6 c f) ∧
    ∀ J:Finset (Fin 6), J.card=3 → ∀ x:Fin n→Bool, ∀ b:Bool,
      δ≤(∑ i:Fin n,(∑ j:Fin n,if (decide (c s(i,j)∈J)!=(x i^^x j^^b)) then (1:ℝ) else 0)/n)/n) →
  let P := fun k : ℕ => (Fin k → Fin 6) → Set.Icc (0:ℝ) 1
  let M := fun k (p:P k) (b:(Fin k→Fin 6)→Bool) => ∑ q ∈ univ.filter (fun q => b q), (p q:ℝ)
  let π := fun k (p:P (k+1)) (q:Fin k→Fin 6) => (⟨min 1 (∑ i, (p (Fin.snoc q i):ℝ)),
    le_min zero_le_one (sum_nonneg fun i _ => (p (Fin.snoc q i)).2.1), min_le_left _ _⟩ : Set.Icc (0:ℝ) 1)
  let s := fun k (p:P k) (a b:Fin k) => univ.filter fun (i,j) => i<j ∧
    (0<M k p (fun q => decide (q a=i ∧ q b=j)) ∨ 0<M k p (fun q => decide (q a=j ∧ q b=i)))
  let C := fun e : Fin 6 × Fin 6 => ({e.1,e.2} : Finset (Fin 6))
  let D := fun (μ:∀ k, ProbabilityMeasure (P k)) k => (μ k:Measure (P k))
  ∃ (ε:ℝ) (μ:(k:ℕ) → ProbabilityMeasure (P k)), 0<ε ∧
  (∀ k, ∀ᵐ p ∂(D μ k), ∑ q, (p q:ℝ)=1) ∧
  (∀ k, ∀ᵐ p ∂(D μ k), ∀ a i, M k p (fun q => decide (q a=i))=1/6) ∧
  (∀ k, (D μ (k+1)).map (π k)=D μ k) ∧
  (∀ k (σ:Equiv.Perm (Fin k)), (D μ k).map (fun p q => p (q ∘ σ.symm))=D μ k) ∧
  (∀ k q i, ((D μ (k+1)).withDensity (fun p => ENNReal.ofReal (p (Fin.snoc q i):ℝ))).map (π k) = (D μ k).withDensity (fun p => ENNReal.ofReal ((p q:ℝ)/6))) ∧
  (∀ k (a:Fin k) (J:Finset (Fin 6)), J.card=3 → (D μ k).withDensity (fun _ => ENNReal.ofReal ε) ≤ ((D μ (k+1)).withDensity (fun p => ENNReal.ofReal (min (M _ p (fun q => decide (q a.castSucc∈J) == decide (q (Fin.last k)∈J))) (M _ p (fun q => decide (q a.castSucc∈J) != decide (q (Fin.last k)∈J)))))).map (π k)) ∧
  (∀ k q r, (∫ p, (p q:ℝ)*(p r:ℝ) ∂(D μ k)) = ∫ p, ∏ a, (p ![q a,r a]:ℝ) ∂(D μ 2)) ∧
  (∀ᵐ p ∂(D μ 3), ∀ e∈s 3 p 1 2, ∀ f∈s 3 p 2 0, ¬∃ g∈s 3 p 0 1, Disjoint (C e) (C f) ∧ Disjoint (C e) (C g) ∧ Disjoint (C f) (C g)) ∧
  (∀ i j, (∫ p, (p ![i,j]:ℝ) ∂(D μ 2))=1/36) ∧
  (D μ 2 {p | (∑ i, (p ![i,i]:ℝ))<1/6} ≠ 0)

def H3 : Prop := by
  classical
  exact
  let P := fun k : ℕ => (Fin k → Fin 6) → Set.Icc (0:ℝ) 1
  let M := fun k (p:P k) (b:(Fin k→Fin 6)→Bool) => ∑ q ∈ univ.filter (fun q => b q), (p q:ℝ)
  let π := fun k (p:P (k+1)) (q:Fin k→Fin 6) => (⟨min 1 (∑ i, (p (Fin.snoc q i):ℝ)),
    le_min zero_le_one (sum_nonneg fun i _ => (p (Fin.snoc q i)).2.1), min_le_left _ _⟩ : Set.Icc (0:ℝ) 1)
  let s := fun k (p:P k) (a b:Fin k) => univ.filter fun (i,j) => i<j ∧
    (0<M k p (fun q => decide (q a=i ∧ q b=j)) ∨ 0<M k p (fun q => decide (q a=j ∧ q b=i)))
  let C := fun e : Fin 6 × Fin 6 => ({e.1,e.2} : Finset (Fin 6))
  let D := fun (μ:∀ k, ProbabilityMeasure (P k)) k => (μ k:Measure (P k))
  ∀ (ε:ℝ) (μ:(k:ℕ) → ProbabilityMeasure (P k)), 0<ε →
  (∀ k, ∀ᵐ p ∂(D μ k), ∑ q, (p q:ℝ)=1) →
  (∀ k, ∀ᵐ p ∂(D μ k), ∀ a i, M k p (fun q => decide (q a=i))=1/6) →
  (∀ k, (D μ (k+1)).map (π k)=D μ k) →
  (∀ k (σ:Equiv.Perm (Fin k)), (D μ k).map (fun p q => p (q ∘ σ.symm))=D μ k) →
  (∀ k q i, ((D μ (k+1)).withDensity (fun p => ENNReal.ofReal (p (Fin.snoc q i):ℝ))).map (π k) = (D μ k).withDensity (fun p => ENNReal.ofReal ((p q:ℝ)/6))) →
  (∀ k (a:Fin k) (J:Finset (Fin 6)), J.card=3 → (D μ k).withDensity (fun _ => ENNReal.ofReal ε) ≤ ((D μ (k+1)).withDensity (fun p => ENNReal.ofReal (min (M _ p (fun q => decide (q a.castSucc∈J) == decide (q (Fin.last k)∈J))) (M _ p (fun q => decide (q a.castSucc∈J) != decide (q (Fin.last k)∈J)))))).map (π k)) →
  (∀ k q r, (∫ p, (p q:ℝ)*(p r:ℝ) ∂(D μ k)) = ∫ p, ∏ a, (p ![q a,r a]:ℝ) ∂(D μ 2)) →
  (∀ᵐ p ∂(D μ 3), ∀ e∈s 3 p 1 2, ∀ f∈s 3 p 2 0, ¬∃ g∈s 3 p 0 1, Disjoint (C e) (C f) ∧ Disjoint (C e) (C g) ∧ Disjoint (C f) (C g)) →
  (∀ i j, (∫ p, (p ![i,j]:ℝ) ∂(D μ 2))=1/36) →
  ¬ (D μ 2 {p | (∑ i, (p ![i,i]:ℝ))<1/6} ≠ 0)

theorem main : H1 → H2 → H3 → OMA.R_erdos_811_R1.H2 := by
  intro separated analytic support
  obtain ⟨δ,positive,N,separation⟩ := separated
  unfold OMA.R_erdos_811_R1.H2
  by_contra! no
  have infinite : ∀ N, ∃ n≥N, n%6=1 ∧ ∃ c:Sym2 (Fin n)→Fin 6,
      Balanced c ∧ (∀ f, ¬RainbowC6 c f) ∧ ∀ J:Finset (Fin 6), J.card=3 →
        ∀ x:Fin n→Bool, ∀ b:Bool,
          δ≤(∑ i:Fin n,(∑ j:Fin n,if (decide (c s(i,j)∈J)!=(x i^^x j^^b)) then (1:ℝ) else 0)/n)/n := by
    intro M
    obtain ⟨n,hn,mod,c,balanced,free⟩ := no (max M N)
    have mod6 : n % 6 = 1 := by
      rw [← Nat.mod_mod_of_dvd n (by decide : 6 ∣ 12),mod] <;> decide
    exact ⟨n,(le_max_left M N).trans hn,mod6,c,balanced,free,
      separation n ((le_max_right M N).trans hn) mod6 c balanced free⟩
  obtain ⟨ε,μ,hε,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,small⟩ := analytic δ positive infinite
  exact support ε μ hε h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ small

end OMA.R_erdos_811_R1_H2_R1
