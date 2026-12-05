import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1
/-! Opposite transversals through fourth-color points. A three-color choice of the real projective order
retains one third of the lines and rules out two or three hits for every genuine triangle. -/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R3
open EuclideanGeometry Finset
open scoped Classical

/-- Retain at least one third of the rainbow lines so that a genuine triangle has at most one opposite transversal through a fourth-color point. Flat triangles are assigned count zero. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (V : Fin 4 → Finset ℝ²), NonCollinearFor 5 (S : Set ℝ²) → (∀ i, V i ⊆ S) →
    (∀ i j, i≠j → Disjoint (V i) (V j)) →
    ∀ (A : Finset (AffineSubspace ℝ ℝ²)) (P : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²),
    (∀ L∈A, L∈linesWithPointsFor 4 (S : Set ℝ²) ∧
        (∀ i, P L i∈V i ∧ P L i∈L ∧ ((V i).filter fun p=>p∈L).card=1) ∧
        (∀ p∈S, ∀ q∈S, p∈L → q∈L → p≠q → p 0≠q 0 ∧ p 1≠q 1)) →
    ∃ B⊆A, A.card≤3*B.card ∧ ∀ L∈B, ∀ M∈B, ∀ N∈B,
      let x := P L 0
      let y := P L 1
      let w := P L 2
      let q := P M 0
      let z := P M 2
      let p := P N 1
      P M 1=y → P N 0=x → P N 2=z →
      ∀ t u v : ℝ, w=(1-t) • x+t • y → z=(1-u) • x+u • p → z=(1-v) • q+v • y →
      let D (a b h : ℝ²) := (b 0-a 0)*(h 1-a 1)-(b 1-a 1)*(h 0-a 0)
      let m : ℕ := if D x y z=0 then 0 else (if D p q (P L 3)=0 then 1 else 0)+
        (if D w p (P M 3)=0 then 1 else 0)+(if D q w (P N 3)=0 then 1 else 0)
      m≤1

/-- Extract bounded ratios for triangles with no fourth-point hits and for flat triangles. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0<ρ → ∃ k : ℕ, ∃ η : ℝ, 0<η ∧ ∃ n : ℕ,
  ∀ (S : Finset ℝ²) (V : Fin 4 → Finset ℝ²), n≤S.card → NonCollinearFor 5 (S : Set ℝ²) → (∀ i, V i ⊆ S) →
    (∀ i j, i≠j → Disjoint (V i) (V j)) →
    (∀ i, ρ*(S.card : ℝ)≤(V i).card) →
    ∀ (A : Finset (AffineSubspace ℝ ℝ²)) (P : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²),
    ρ*(S.card : ℝ)^2≤A.card → (∀ L∈A, L∈linesWithPointsFor 4 (S : Set ℝ²) ∧
        (∀ i, P L i∈V i ∧ P L i∈L ∧ ((V i).filter fun p=>p∈L).card=1) ∧
        (∀ p∈S, ∀ q∈S, p∈L → q∈L → p≠q → p 0≠q 0 ∧ p 1≠q 1)) →
    ∃ B⊆A, η*(S.card : ℝ)^2≤B.card ∧ ∃ K : Finset ℝˣ, K.card≤k ∧ ∀ L∈B, ∀ M∈B, ∀ N∈B,
      let x := P L 0
      let y := P L 1
      let w := P L 2
      let q := P M 0
      let z := P M 2
      let p := P N 1
      P M 1=y → P N 0=x → P N 2=z →
      ∀ t u v : ℝ, w=(1-t) • x+t • y → z=(1-u) • x+u • p → z=(1-v) • q+v • y →
      let D (a b h : ℝ²) := (b 0-a 0)*(h 1-a 1)-(b 1-a 1)*(h 0-a 0)
      let m : ℕ := if D x y z=0 then 0 else (if D p q (P L 3)=0 then 1 else 0)+
        (if D w p (P M 3)=0 then 1 else 0)+(if D q w (P N 3)=0 then 1 else 0)
      m=0 → ∃ a∈K, (a : ℝ)=(1-u)*(t/(1-t))/v

/-- Extract bounded ratios for genuine triangles with exactly one fourth-point hit. -/
def H3 : Prop :=
  ∀ ρ : ℝ, 0<ρ → ∃ k : ℕ, ∃ η : ℝ, 0<η ∧ ∃ n : ℕ,
  ∀ (S : Finset ℝ²) (V : Fin 4 → Finset ℝ²), n≤S.card → NonCollinearFor 5 (S : Set ℝ²) → (∀ i, V i ⊆ S) →
    (∀ i j, i≠j → Disjoint (V i) (V j)) →
    (∀ i, ρ*(S.card : ℝ)≤(V i).card) →
    ∀ (A : Finset (AffineSubspace ℝ ℝ²)) (P : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²),
    ρ*(S.card : ℝ)^2≤A.card → (∀ L∈A, L∈linesWithPointsFor 4 (S : Set ℝ²) ∧
        (∀ i, P L i∈V i ∧ P L i∈L ∧ ((V i).filter fun p=>p∈L).card=1) ∧
        (∀ p∈S, ∀ q∈S, p∈L → q∈L → p≠q → p 0≠q 0 ∧ p 1≠q 1)) →
    ∃ B⊆A, η*(S.card : ℝ)^2≤B.card ∧ ∃ K : Finset ℝˣ, K.card≤k ∧ ∀ L∈B, ∀ M∈B, ∀ N∈B,
      let x := P L 0
      let y := P L 1
      let w := P L 2
      let q := P M 0
      let z := P M 2
      let p := P N 1
      P M 1=y → P N 0=x → P N 2=z →
      ∀ t u v : ℝ, w=(1-t) • x+t • y → z=(1-u) • x+u • p → z=(1-v) • q+v • y →
      let D (a b h : ℝ²) := (b 0-a 0)*(h 1-a 1)-(b 1-a 1)*(h 0-a 0)
      let m : ℕ := if D x y z=0 then 0 else (if D p q (P L 3)=0 then 1 else 0)+
        (if D w p (P M 3)=0 then 1 else 0)+(if D q w (P N 3)=0 then 1 else 0)
      m=1 → ∃ a∈K, (a : ℝ)=(1-u)*(t/(1-t))/v

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1.H3 := by
  intro small zero one ρ hρ
  have pos : 0<ρ/3 := by linarith
  obtain ⟨k,ε,hε,n₀,Z⟩ := zero (ρ/3) pos
  let θ := min (ρ/3) ε
  have hθ : 0<θ := lt_min pos hε
  obtain ⟨k',η,hη,n₁,O⟩ := one θ hθ
  refine ⟨k+k',η,hη,max n₀ n₁,?_⟩
  intro S sn col V0 V1 V2 V3 v0 v1 v2 v3 h01 h02 h03 h12 h13 h23 d0 d1 d2 d3 A bound rain axes
  let V : Fin 4 → Finset ℝ² := ![V0,V1,V2,V3]
  have inc (i : Fin 4) : V i⊆S := by fin_cases i <;> assumption
  have dis (i j : Fin 4) (ne : i≠j) : Disjoint (V i) (V j) := by
    fin_cases i <;> fin_cases j <;> first | exact False.elim (ne rfl) | assumption | apply Disjoint.symm;assumption
  have dense (i : Fin 4) : ρ*(S.card : ℝ)≤(V i).card := by fin_cases i <;> assumption
  have uniq {L} (hl : L∈A) (i : Fin 4) : ((V i).filter fun p=>p∈L).card=1 := by
    obtain ⟨_,c0,c1,c2,c3⟩ := rain L hl
    fin_cases i <;> assumption
  let P (L : AffineSubspace ℝ ℝ²) (i : Fin 4) : ℝ² :=
    if h : ∃ x, x∈V i ∧ x∈L then Classical.choose h else 0
  have picked {L} (hl : L∈A) (i : Fin 4) : P L i∈V i ∧ P L i∈L := by
    obtain ⟨p,hp⟩ := card_pos.mp (show 0<((V i).filter fun p=>p∈L).card by rw [uniq hl]; decide)
    have ex : ∃p,p∈V i ∧ p∈L := ⟨p,mem_filter.mp hp⟩
    simpa only [P,dif_pos ex] using Classical.choose_spec ex
  have isPoint {L} (hl : L∈A) {i : Fin 4} {p : ℝ²} (pv : p∈V i) (pl : p∈L) : P L i=p := by
    obtain ⟨r,rr⟩ := card_eq_one.mp (uniq hl i)
    have p₁ := mem_filter.mpr (picked hl i)
    have p₂ := mem_filter.mpr ⟨pv,pl⟩
    rw [rr,mem_singleton] at p₁ p₂
    exact p₁.trans p₂.symm
  have good (L) (hl : L∈A) := And.intro (rain L hl).1
    (And.intro (fun i => And.intro (picked hl i).1 (And.intro (picked hl i).2 (uniq hl i))) (axes L hl))
  obtain ⟨B,BA,mass,sparse⟩ := small S V col inc dis A P good
  have nonnegative : 0≤(S.card : ℝ) := by positivity
  have third (i : Fin 4) : (ρ/3)*(S.card : ℝ)≤(V i).card :=
    (mul_le_mul_of_nonneg_right (by linarith : ρ/3≤ρ) nonnegative).trans (dense i)
  have bm : (ρ/3)*(S.card : ℝ)^2≤B.card := by
    have h : (A.card : ℝ)≤3*(B.card : ℝ) := by exact_mod_cast mass
    linarith
  obtain ⟨E,EB,em,K,km,zeros⟩ := Z S V ((le_max_left ..).trans sn) col inc dis third B P bm
    (fun L l=>good L (BA l))
  have thetaV (i : Fin 4) : θ*(S.card : ℝ)≤(V i).card :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) nonnegative).trans (third i)
  have thetaE : θ*(S.card : ℝ)^2≤E.card :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans em
  obtain ⟨F,FE,fm,K',km',ones⟩ := O S V ((le_max_right ..).trans sn) col inc dis thetaV E P thetaE
    (fun L l=>good L (BA (EB l)))
  have FB := FE.trans EB
  have FA := FB.trans BA
  refine ⟨F,FA,fm,K∪K',(card_union_le _ _).trans (Nat.add_le_add km km'),?_⟩
  intro L l N n M m x hx y hy z hz w hw p hp q hq xl yl wl xn pn zn qm ym zm t u v wt zu zv
  have xl' := isPoint (FA l) (i:=0) hx xl
  have yl' := isPoint (FA l) (i:=1) hy yl
  have wl' := isPoint (FA l) (i:=2) hw wl
  have xn' := isPoint (FA n) (i:=0) hx xn
  have pn' := isPoint (FA n) (i:=1) hp pn
  have zn' := isPoint (FA n) (i:=2) hz zn
  have qm' := isPoint (FA m) (i:=0) hq qm
  have ym' := isPoint (FA m) (i:=1) hy ym
  have zm' := isPoint (FA m) (i:=2) hz zm
  have base := sparse L (FB l) M (FB m) N (FB n)
  have noHits := zeros L (FE l) M (FE m) N (FE n)
  have oneHit := ones L l M m N n
  simp only [xl',yl',wl',xn',pn',zn',qm',ym',zm',true_implies] at base noHits oneHit
  specialize base t u v wt zu zv
  specialize noHits t u v wt zu zv
  specialize oneHit t u v wt zu zv
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp base with h|h
  · obtain ⟨a,ak,ar⟩ := noHits h
    exact ⟨a,mem_union_left _ ak,ar⟩
  · obtain ⟨a,ak,ar⟩ := oneHit h
    exact ⟨a,mem_union_right _ ak,ar⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R3
