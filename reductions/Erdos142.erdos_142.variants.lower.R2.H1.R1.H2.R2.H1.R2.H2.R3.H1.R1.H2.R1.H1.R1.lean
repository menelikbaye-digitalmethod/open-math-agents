import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1
import Mathlib

/-!
Two triples with the same positive difference are determined by their starts and their
difference. Count these incidences in two orders. All differences of low multiplicity,
all pairs of starts with low common multiplicity, and the diagonal together cost at
most three times the target budget. The two remaining estimates concern distinct starts
that simultaneously have many common differences and lie on a popular difference.

For interlaced triples the two supports lie in one interval of length at most four
times the difference, where the parent's interval-density assumption is available.
Separated triples are supported on disjoint intervals, equivalently a triple in the
intersection of the set with a distant translate. Both estimates concern only these
residual configurations. Their sum recovers the parent with constant 3 + K₁ + K₂.

The low-difference cutoff was recorded in desk notes 364059–364082. The low-codegree
cutoff adapts @sarrazola’s bounded-common-step idea in note 351974 to the variable
energy scale. The argument below proves both cutoffs.
-/
-- Credit: @AlfredMelson
namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1_H1_R1

open Finset
open scoped Classical BigOperators

/-- Residual pairs with overlapping progression intervals. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    N < A.card ^ 3 →
    4 * N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    N * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
    N ^ 2 ≤ 4 * A.card ^ 3 →
    (rothNumberNat N)^2 < A.card*N →
    (N : ℝ) * Real.exp (-8*Real.sqrt (Real.log N)) < (A.card : ℝ) →
    let D := Icc 1 N
    let T (d : ℕ) := A.filter (fun x => x+d ∈ A ∧ x+2*d ∈ A)
    let E := ∑ t ∈ Icc 2 (2*N), (A.filter (fun a => ∃ b ∈ A, a+b=t)).card^3
    let B := A ×ˢ A
    let w := fun d (p : ℕ × ℕ) => if p.1 ∈ T d ∧ p.2 ∈ T d then (1 : ℕ) else 0
    let common := fun p => ∑ d ∈ D, w d p
    let core := fun d p => N*E < A.card^5 * (T d).card ∧
      N*E < A.card^5 * common p ∧ p.1 ≠ p.2
    let near := fun d (p : ℕ × ℕ) => p.1 ≤ p.2+2*d ∧ p.2 ≤ p.1+2*d
    A.card^5 ≤ N*E →
      A.card^3*(∑ d ∈ D, ∑ p ∈ B, if core d p ∧ near d p then w d p else 0) ≤ K*(N*E)

/-- Residual pairs with disjoint progression intervals. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    N < A.card ^ 3 →
    4 * N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    N * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
    N ^ 2 ≤ 4 * A.card ^ 3 →
    (rothNumberNat N)^2 < A.card*N →
    (N : ℝ) * Real.exp (-8*Real.sqrt (Real.log N)) < (A.card : ℝ) →
    let D := Icc 1 N
    let T (d : ℕ) := A.filter (fun x => x+d ∈ A ∧ x+2*d ∈ A)
    let E := ∑ t ∈ Icc 2 (2*N), (A.filter (fun a => ∃ b ∈ A, a+b=t)).card^3
    let B := A ×ˢ A
    let w := fun d (p : ℕ × ℕ) => if p.1 ∈ T d ∧ p.2 ∈ T d then (1 : ℕ) else 0
    let common := fun p => ∑ d ∈ D, w d p
    let core := fun d p => N*E < A.card^5 * (T d).card ∧
      N*E < A.card^5 * common p ∧ p.1 ≠ p.2
    let near := fun d (p : ℕ × ℕ) => p.1 ≤ p.2+2*d ∧ p.2 ≤ p.1+2*d
    A.card^5 ≤ N*E →
      A.card^3*(∑ d ∈ D, ∑ p ∈ B, if core d p ∧ ¬ near d p then w d p else 0) ≤ K*(N*E)


lemma pay {ι : Type*} (I : Finset ι) (m C : ℕ) (cost volume : ι → ℕ)
    (localBound : ∀ i ∈ I, m^5 * cost i ≤ C * volume i)
    (total : ∑ i ∈ I, volume i ≤ m^2) : m^3 * (∑ i ∈ I, cost i) ≤ C := by
  by_cases h : m = 0
  · simp [h]
  have hcost := Finset.sum_le_sum localBound
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hcost
  have hcancel : (m^3 * (∑ i ∈ I, cost i)) * m^2 ≤ C*m^2 := by
    calc
      _ = m^5*(∑ i ∈ I, cost i) := by ring
      _ ≤ C * (∑ i ∈ I, volume i) := hcost
      _ ≤ C*m^2 := Nat.mul_le_mul_left C total
  exact Nat.le_of_mul_le_mul_right hcancel (by positivity)

lemma prune (A D : Finset ℕ) (T : ℕ → Finset ℕ) (C : ℕ)
    (sub : ∀ d ∈ D, T d ⊆ A)
    (volume : ∑ d ∈ D, (T d).card ≤ A.card^2)
    (scale : A.card^5 ≤ C) :
    let B := A ×ˢ A
    let w := fun d (p : ℕ × ℕ) => if p.1 ∈ T d ∧ p.2 ∈ T d then (1 : ℕ) else 0
    let common := fun p => ∑ d ∈ D, w d p
    let core := fun d p => C < A.card^5 * (T d).card ∧
      C < A.card^5 * common p ∧ p.1 ≠ p.2
    let near := fun d (p : ℕ × ℕ) => p.1 ≤ p.2+2*d ∧ p.2 ≤ p.1+2*d
    A.card^3 * (∑ d ∈ D, (T d).card^2) ≤ 3*C +
      A.card^3 * (∑ d ∈ D, ∑ p ∈ B, if core d p ∧ near d p then w d p else 0) +
      A.card^3 * (∑ d ∈ D, ∑ p ∈ B, if core d p ∧ ¬ near d p then w d p else 0) := by
  intro B w common core near
  let lowD := fun d => A.card^5*(T d).card ≤ C
  let lowP := fun p => A.card^5*common p ≤ C
  let row := fun d => if lowD d then (T d).card^2 else 0
  let columnCost := fun p => if lowP p then common p else 0
  have rowId (d) (hd : d ∈ D) : ∑ p ∈ B, w d p = (T d).card^2 := by
    change (∑ p ∈ A ×ˢ A, if p.1 ∈ T d ∧ p.2 ∈ T d then 1 else 0) = _
    rw [Finset.sum_boole]
    have same : ((A ×ˢ A).filter (fun p => p.1 ∈ T d ∧ p.2 ∈ T d)) = T d ×ˢ T d := by
      ext p
      simp only [mem_filter, mem_product]
      constructor
      · exact And.right
      · exact fun hp => ⟨⟨sub d hd hp.1, sub d hd hp.2⟩,hp⟩
    rw [same, card_product, sq]
    rfl
  have diagId (d) (hd : d ∈ D) :
      (∑ p ∈ B, if p.1 = p.2 then w d p else 0) = (T d).card := by
    have reform (p : ℕ×ℕ) : (if p.1 = p.2 then w d p else 0) =
        if (p.1 = p.2 ∧ p.1 ∈ T d) then (1 : ℕ) else 0 := by
      rcases p with ⟨x,y⟩
      by_cases eq : x = y <;> simp [w, eq]
    simp_rw [reform]
    rw [Finset.sum_boole]
    have same : B.filter (fun p => p.1 = p.2 ∧ p.1 ∈ T d) = (T d).diag := by
      ext ⟨x,y⟩
      simp only [B, mem_product, mem_diag, mem_filter]
      constructor
      · rintro ⟨_,rfl,hx⟩
        simp [hx]
      · intro h
        obtain ⟨hx,he⟩ := h
        subst y
        have ha := sub d hd hx
        simp [ha, hx]
    rw [same, diag_card]
    rfl
  have payD : A.card^3*(∑ d ∈ D, row d) ≤ C := by
    apply pay D A.card C row (fun d => (T d).card) _ volume
    intro d hd
    by_cases h : lowD d
    · have hh := Nat.mul_le_mul_right (T d).card h
      simpa [row, h, sq, Nat.mul_assoc] using hh
    · simp [row,h]
  have payP : A.card^3*(∑ p ∈ B, columnCost p) ≤ C := by
    apply pay B A.card C columnCost (fun _ => 1)
    · intro p hp
      by_cases h : lowP p
      · simp only [columnCost,if_pos h,Nat.mul_one]
        exact h
      · simp [columnCost,h]
    · simp [B, sq]
  have payDiag : A.card^3*(∑ d ∈ D, (T d).card) ≤ C := by
    calc
      _ ≤ A.card^3*A.card^2 := Nat.mul_le_mul_left _ volume
      _ = A.card^5 := by ring
      _ ≤ C := scale
  have cover (d) (p : ℕ × ℕ) : w d p ≤
      (if lowD d then w d p else 0) + (if lowP p then w d p else 0) +
      (if p.1=p.2 then w d p else 0) +
      (if core d p ∧ near d p then w d p else 0) +
      (if core d p ∧ ¬ near d p then w d p else 0) := by
    by_cases hr : lowD d
    · simp [hr]
      omega
    by_cases hc : lowP p
    · simp [hc]
      omega
    have hg : C < A.card^5 * (T d).card := Nat.lt_of_not_ge hr
    have hj : C < A.card^5 * common p := Nat.lt_of_not_ge hc
    by_cases he : p.1 = p.2
    · simp [hr,hc,he]
      omega
    · by_cases hn : near d p <;> simp [core,hg,hj,he,hn,hr,hc]
  have acc := Finset.sum_le_sum (s := D) (fun d _ => Finset.sum_le_sum
    (s := B) (fun p _ => cover d p))
  simp only [Finset.sum_add_distrib] at acc
  have rows : (∑ d ∈ D, ∑ p ∈ B, if lowD d then w d p else 0) = ∑ d ∈ D, row d := by
    apply Finset.sum_congr rfl
    intro d hd
    by_cases h : lowD d <;> simp [row,h,rowId d hd]
  have cols : (∑ d ∈ D, ∑ p ∈ B, if lowP p then w d p else 0) = ∑ p ∈ B, columnCost p := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h : lowP p <;> simp [columnCost,h,common]
  rw [rows, cols, Finset.sum_congr rfl diagId, Finset.sum_congr rfl rowId] at acc
  have weighted := Nat.mul_le_mul_left (A.card^3) acc
  simp only [Nat.mul_add] at weighted
  omega

lemma triple_volume (A : Finset ℕ) (N : ℕ) :
    (∑ d ∈ Icc 1 N, (A.filter (fun x => x+d ∈ A ∧ x+2*d ∈ A)).card) ≤ A.card^2 := by
  let T := fun d => A.filter (fun x => x+d ∈ A ∧ x+2*d ∈ A)
  let P := (Icc 1 N).sigma T
  let f (p : (d : ℕ) × ℕ) : ℕ×ℕ := (p.2, p.2 + p.1)
  have inj : Function.Injective f := by
    rintro ⟨d,x⟩ ⟨e,y⟩ he
    have hx := congrArg Prod.fst he
    have hs := congrArg Prod.snd he
    dsimp [f] at hx hs
    subst y
    have : d = e := by omega
    subst e
    rfl
  have sub : P.image f ⊆ A ×ˢ A := by
    intro p hp
    obtain ⟨⟨d,x⟩,h,rfl⟩ := mem_image.mp hp
    obtain ⟨_, hx⟩ := mem_sigma.mp h
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hx
    exact mem_product.mpr ⟨h1,h2⟩
  have v := card_le_card sub
  rw [card_image_of_injective _ inj, card_product] at v
  simpa [P,T,card_sigma,sq] using v

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1.H1 := by
  rintro ⟨K₁,h₁⟩ ⟨K₂,h₂⟩
  refine ⟨3+K₁+K₂, ?_⟩
  intro N A hN sub free localDensity hSize hTriples hSumset hCube hRoth hBehrend
  let D := Icc 1 N
  let T (d : ℕ) := A.filter (fun x => x+d ∈ A ∧ x+2*d ∈ A)
  let E := ∑ t ∈ Icc 2 (2*N), (A.filter (fun a => ∃ b ∈ A, a+b=t)).card^3
  change A.card^5 ≤ N*E → A.card^3*(∑ d ∈ D, (T d).card*(T d).card) ≤ (3+K₁+K₂)*N*E
  intro scale
  have bounds := prune A D T (N*E) (fun d _ => filter_subset _ _) (triple_volume A N) scale
  have close := h₁ N A hN sub free localDensity hSize hTriples hSumset hCube hRoth hBehrend scale
  have apart := h₂ N A hN sub free localDensity hSize hTriples hSumset hCube hRoth hBehrend scale
  let B := A ×ˢ A
  let w := fun d (p : ℕ×ℕ) => if p.1 ∈ T d ∧ p.2 ∈ T d then (1 : ℕ) else 0
  let common := fun p => ∑ d ∈ D, w d p
  let core := fun d p => N*E < A.card^5*(T d).card ∧ N*E < A.card^5*common p ∧ p.1 ≠ p.2
  let near := fun d (p : ℕ×ℕ) => p.1 ≤ p.2+2*d ∧ p.2 ≤ p.1+2*d
  let C₁ := ∑ d ∈ D, ∑ p ∈ B, if core d p ∧ near d p then w d p else 0
  let C₂ := ∑ d ∈ D, ∑ p ∈ B, if core d p ∧ ¬ near d p then w d p else 0
  change A.card^3*(∑ d ∈ D, (T d).card^2) ≤ 3*(N*E)+A.card^3*C₁+A.card^3*C₂ at bounds
  change A.card^3*C₁ ≤ K₁*(N*E) at close
  change A.card^3*C₂ ≤ K₂*(N*E) at apart
  calc
    _ = A.card^3*(∑ d ∈ D, (T d).card^2) := by simp only [sq]
    _ ≤ _ := bounds
    _ ≤ 3*(N*E)+K₁*(N*E)+K₂*(N*E) := by omega
    _ = _ := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1_H1_R1
