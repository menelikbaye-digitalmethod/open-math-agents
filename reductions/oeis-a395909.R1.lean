import OMAStatements.S_oeis_a395909

/-!
Luschny’s classification reduces to a sharp numerical upper bound and rigidity at equality.
The first obligation is the classical Wichmann lower bound. A separate Lean proof uses
successor transformations adapted from Saarela and Vanhatalo, Theorem 18,
https://doi.org/10.37236/13806 (arXiv:2408.16335).
-/

namespace OMA.R_oeis_a395909_R1
open OMA.S_oeis_a395909
namespace Capacity
theorem length_bound {L : ℕ} {M : Finset ℕ} (h : IsComplete L M) : L ≤ M.card * M.card := by
  have sub : Finset.Icc 1 L ⊆ (M ×ˢ M).image (fun p : ℕ × ℕ => p.2 - p.1) := by
    intro d hd
    obtain ⟨a, ha, b, hb, hab⟩ := h.2.2.2 d hd
    exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, by simp; omega⟩
  have hh := (Finset.card_le_card sub).trans Finset.card_image_le
  simpa using hh

theorem extend {L : ℕ} {M : Finset ℕ} (h : IsComplete L M) :
    IsComplete (L + 1) (insert (L + 1) M) ∧ (insert (L+1) M).card = M.card + 1 := by
  have fresh : L+1 ∉ M := fun hh => by have := h.2.2.1 _ hh; omega
  refine ⟨⟨Finset.mem_insert_of_mem h.1, Finset.mem_insert_self _ _, ?_, ?_⟩,
    Finset.card_insert_of_notMem fresh⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h'
    · exact le_rfl
    · exact (h.2.2.1 x h').trans (by omega)
  · intro d hd
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hd
    by_cases eq : d = L+1
    · exact ⟨0, Finset.mem_insert_of_mem h.1, L+1, Finset.mem_insert_self _ _, by omega⟩
    · obtain ⟨a,ha,b,hb,h'⟩ := h.2.2.2 d (Finset.mem_Icc.mpr ⟨hlo, by omega⟩)
      exact ⟨a,Finset.mem_insert_of_mem ha,b,Finset.mem_insert_of_mem hb,h'⟩

/-- From any feasible length, find a weakly longer optimal ruler which uses the whole budget. -/
theorem optimal_above {L k : ℕ} {M : Finset ℕ} (h : IsComplete L M) (hc : M.card ≤ k) :
    ∃ D ≥ L, ∃ N : Finset ℕ, N.card = k ∧ IsOptimal D N := by
  classical
  let good := (Finset.range (k*k+1)).filter (fun d => ∃ N : Finset ℕ, IsComplete d N ∧ N.card ≤ k)
  have mem {d : ℕ} {N : Finset ℕ} (hd : IsComplete d N) (hb : N.card ≤ k) : d ∈ good := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((length_bound hd).trans (Nat.mul_le_mul hb hb))), N, hd, hb⟩
  have hg : good.Nonempty := ⟨L, mem h hc⟩
  let D := good.max' hg
  have hD : D ∈ good := Finset.max'_mem _ _
  obtain ⟨N, hn, hnk⟩ := (Finset.mem_filter.mp hD).2
  have leD {d : ℕ} {P : Finset ℕ} (hp : IsComplete d P) (ht : P.card ≤ k) : d ≤ D :=
    Finset.le_max' _ _ (mem hp ht)
  have need (P : Finset ℕ) (hp : IsComplete D P) : k ≤ P.card := by
    by_contra! hl
    obtain ⟨he, hec⟩ := extend hp
    have hb := leD he (by omega)
    omega
  have exactk := le_antisymm hnk (need N hn)
  refine ⟨D, leD h hc, N, exactk, ⟨hn, fun P hp => exactk ▸ need P hp⟩, ?_⟩
  intro d hd P hp eq
  have hb := leD hp.1 (by omega)
  omega

theorem optimal_dominates {L d : ℕ} {M P : Finset ℕ} (hm : IsOptimal L M)
    (hp : IsComplete d P) (hk : P.card ≤ M.card) : d ≤ L := by
  by_contra! h
  obtain ⟨D,hD,N,he,ho⟩ := optimal_above hp hk
  exact hm.2 D (by omega) N ho.1 he
end Capacity

/-- Wichmann's lower bound, for every choice of the two construction parameters. -/
def H1 : Prop := ∀ r s : ℕ, 1 ≤ r → ∃ M : Finset ℕ,
  OMA.S_oeis_a395909.IsComplete ((4*r+3)*(r+s+1)+r) M ∧ M.card ≤ 4*r+s+3

/-- Bound every ruler by the longest Wichmann length at its mark budget. -/
def H2 : Prop := ∀ k : ℕ, 15 ≤ k → ∀ L : ℕ, ∀ M : Finset ℕ,
  OMA.S_oeis_a395909.IsComplete L M → M.card = k →
    let r := (k-1)/6
    let s := k-4*r-3
    L ≤ (4*r+3)*(r+s+1)+r

/-- Classify only the rulers tied at this one explicit length for each mark count. -/
def H3 : Prop := ∀ k : ℕ, 15 ≤ k → ∀ M : Finset ℕ, M.card = k →
    let i := (k-1)/6
    let j := k-4*i-3
    let L := (4*i+3)*(i+j+1)+i
    OMA.S_oeis_a395909.IsComplete L M → ∃ r s : ℕ, (4*r+3)*(r+s+1)+r = L ∧
      (M = OMA.S_oeis_a395909.marksOf (OMA.S_oeis_a395909.wichSegs r s) ∨
       M = (OMA.S_oeis_a395909.marksOf (OMA.S_oeis_a395909.wichSegs r s)).image (fun x => L-x))

private theorem closed_length {r s k : ℕ} (hc : 4*r+s+3=k) :
    3*((4*(r:ℤ)+3)*(r+s+1)+r)+(6*(r:ℤ)+4-k)^2 = (k:ℤ)^2+k-2 := by
  subst k; push_cast; ring

/-- This is the largest length furnished by any Wichmann parameter pair at the given budget. -/
theorem longest_wichmann {r s k : ℕ} (hk : 15 ≤ k) (hc : 4*r+s+3=k) :
    let t := (k-1)/6
    let z := k-4*t-3
    (4*r+3)*(r+s+1)+r ≤ (4*t+3)*(t+z+1)+t := by
  let t := (k-1)/6
  let z := k-4*t-3
  have e : -(3:ℤ) ≤ 6*(t:ℤ)+4-k ∧ 6*(t:ℤ)+4-k ≤ 3 := by dsimp [t]; omega
  have ht := closed_length (r:=t) (s:=z) (k:=k) (by dsimp [z,t]; omega)
  have hl := closed_length hc
  change (4*r+3)*(r+s+1)+r ≤ (4*t+3)*(t+z+1)+t
  zify
  rcases lt_trichotomy r t with lt | eq | gt
  · have h₁ : 0 ≤ (6*(t:ℤ)+4-k)-(6*(r:ℤ)+4-k) := by omega
    have h₂ : 0 ≤ -(6*(t:ℤ)+4-k)-(6*(r:ℤ)+4-k) := by omega
    nlinarith [mul_nonneg h₁ h₂]
  · rw [eq] at hl ⊢; linarith
  · have h₁ : 0 ≤ (6*(r:ℤ)+4-k)-(6*(t:ℤ)+4-k) := by omega
    have h₂ : 0 ≤ (6*(r:ℤ)+4-k)+(6*(t:ℤ)+4-k) := by omega
    nlinarith [mul_nonneg h₁ h₂]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a395909.main := by
  intro hl hu he L M ho hk
  have hi : 15 ≤ M.card := by omega
  let r := (M.card-1)/6
  let s := M.card-4*r-3
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hbudget : 4*r+s+3=M.card := by dsimp [s,r]; omega
  obtain ⟨P,hP,hc⟩ := hl r s hr
  have hlen := le_antisymm (hu _ hi _ M ho.1.1 rfl)
    (Capacity.optimal_dominates ho hP (hc.trans hbudget.le))
  subst L
  obtain ⟨i,j,_,eq⟩ := he _ hi M rfl ho.1.1
  exact ⟨i,j,eq⟩
end OMA.R_oeis_a395909_R1
