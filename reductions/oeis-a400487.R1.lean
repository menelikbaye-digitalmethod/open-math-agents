import OMAStatements.S_oeis_a400487
import Mathlib

/-!
# Separate termination and synchronous meetings in Wu's conjecture

Two neighbors have the same first hitting time of 1 exactly when the
center eventually reaches 1 and the two orbits meet on the same clock
before either has already visited 1. The target is therefore equivalent
to two density statements about dyadic intervals. H1 asks
that the nonterminating centers have density zero. H2 concerns centers
which never have such a meeting with either neighbor. The theorem
necessity proves that Wu's limit implies each of these hypotheses.

A separate Lean proof certifies a meeting within 32 ordinary steps in
41060 of the 65536 residue classes, beyond an explicit starting threshold.
It also shows that certified proportions tending to one imply H2.
https://github.com/i-qedaudit/open-math-agents/blob/eeb234269506750d0098cea6210143b9cfabcb11/research/CollatzNeighborPrefixes.lean

Jia-Bang Wu (1992), https://doi.org/10.13245/j.hust.1992.05.030
Sequence and stopping-time convention https://oeis.org/A400487
Credit: @i-qedaudit
-/

namespace OMA.R_oeis_a400487_R1
open OMA.S_oeis_a400487 Function Finset Filter
open scoped Classical Topology

/-- Once two orbits meet on the same clock, their later states agree. -/
theorem after_meeting {α : Type*} {f : α → α} {a b : α} {j t : ℕ}
    (h : f^[j] a = f^[j] b) (ht : j ≤ t) : f^[t] a = f^[t] b := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [Function.iterate_add_apply, h]

/-- Termination on one side of a meeting transfers the exact first visit
provided neither orbit visited the target before meeting. -/
theorem first_hits_iff (a b : ℕ) :
    (∃ t, StopsAt a t ∧ StopsAt b t) ↔
      (∃ t, step^[t] a = 1) ∧ ∃ j, step^[j] a = step^[j] b ∧
        (∀ i < j, step^[i] a ≠ 1) ∧ (∀ i < j, step^[i] b ≠ 1) := by
  classical
  constructor
  · rintro ⟨t,ha,hb⟩
    refine ⟨⟨t,ha.1⟩, t, ha.1.trans hb.1.symm, ?_, ?_⟩
    · exact fun i hi he ↦ hi.not_ge (ha.2 he)
    · exact fun i hi he ↦ hi.not_ge (hb.2 he)
  · rintro ⟨h, j, he, hsa, hsb⟩
    let t := Nat.find h
    have ha : StopsAt a t := ⟨Nat.find_spec h, fun _ hv ↦ Nat.find_min' h hv⟩
    have hle : j ≤ t := by
      by_contra! hlt
      exact hsa t hlt ha.1
    have hbt : step^[t] b = 1 := (after_meeting he hle).symm.trans ha.1
    refine ⟨t,ha,hbt,?_⟩
    intro i hi
    rcases lt_or_ge i j with hij | hji
    · exact (hsb i hij hi).elim
    · exact ha.2 ((after_meeting he hji).trans hi)

/-- Almost every starting value eventually visits 1, in the dyadic intervals
used by Wu. -/
def H1 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (((Ico 1 (2^n)).filter fun k ↦ ¬∃ t : ℕ, step^[t] k = 1).card : ℝ) <
      ε*((2:ℝ)^n-1)

/-- Almost every center joins one neighbor on the same ordinary clock,
before either orbit first visits 1. This condition only asks for a finite
common prefix endpoint, even if the subsequent orbit never terminates. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (((Ico 1 (2^n)).filter fun k ↦ ¬∃ b : ℕ, (b = k-1 ∨ b = k+1) ∧
      ∃ j : ℕ, step^[j] k = step^[j] b ∧
        (∀ i < j, step^[i] k ≠ 1) ∧ (∀ i < j, step^[i] b ≠ 1)).card : ℝ) <
      ε*((2:ℝ)^n-1)

theorem neighbor_iff (k : ℕ) :
    (∃ t : ℕ, StopsAt k t ∧ (StopsAt (k-1) t ∨ StopsAt (k+1) t)) ↔
      (∃ t : ℕ, step^[t] k=1) ∧ ∃ b : ℕ, (b = k-1 ∨ b = k+1) ∧
        ∃ j : ℕ, step^[j] k = step^[j] b ∧
          (∀ i < j, step^[i] k≠1) ∧ (∀ i < j, step^[i] b≠1) := by
  constructor
  · rintro ⟨t,hk,hm|hp⟩
    · obtain ⟨ht,hs⟩ := (first_hits_iff k (k-1)).mp ⟨t,hk,hm⟩
      exact ⟨ht,k-1,Or.inl rfl,hs⟩
    · obtain ⟨ht,hs⟩ := (first_hits_iff k (k+1)).mp ⟨t,hk,hp⟩
      exact ⟨ht,k+1,Or.inr rfl,hs⟩
  · rintro ⟨ht,b,hb,hs⟩
    obtain ⟨t,hk,hb'⟩ := (first_hits_iff k b).mpr ⟨ht,hs⟩
    exact ⟨t,hk,hb.elim (fun h ↦ Or.inl (h ▸ hb')) (fun h ↦ Or.inr (h ▸ hb'))⟩

/-- A finite interval is covered by the successful centers and the two exceptional sets. -/
theorem cover_count {α : Type*} (U : Finset α) (A B G : α → Prop)
    (h : ∀ k, G k ↔ A k ∧ B k) :
    U.card ≤ (U.filter G).card + (U.filter fun k ↦ ¬A k).card +
      (U.filter fun k ↦ ¬B k).card := by
  have sub : U ⊆ (U.filter G ∪ U.filter fun k ↦ ¬A k) ∪ U.filter fun k ↦ ¬B k := by
    intro k hk
    by_cases ha : A k
    · by_cases hb : B k
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hk,(h k).mpr ⟨ha,hb⟩⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hk,hb⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hk,ha⟩))
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a400487.main := by
  intro h1 h2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h1 (ε/2) (by positivity), h2 (ε/2) (by positivity),
    eventually_ge_atTop 1] with n ha hb hn
  let U := Ico 1 (2^n)
  let A := fun k : ℕ ↦ ∃ t : ℕ, step^[t] k=1
  let B := fun k : ℕ ↦ ∃ b : ℕ, (b=k-1 ∨ b=k+1) ∧ ∃ j : ℕ,
    step^[j] k=step^[j] b ∧ (∀ i<j, step^[i] k≠1) ∧ (∀ i<j, step^[i] b≠1)
  let G := fun k : ℕ ↦ ∃ t : ℕ, StopsAt k t ∧ (StopsAt (k-1) t ∨ StopsAt (k+1) t)
  have cover := cover_count U A B G neighbor_iff
  have bound : sameHeightCount n ≤ U.card := card_filter_le U G
  change U.card ≤ sameHeightCount n + _ + _ at cover
  have pos : 1 < (2:ℕ)^n := one_lt_pow₀ (by decide) (by omega)
  have countU : (U.card : ℝ) = (2:ℝ)^n-1 := by
    dsimp [U]
    rw [Nat.card_Ico, Nat.cast_sub (by omega)]
    norm_num
  have hden : 0 < (2:ℝ)^n-1 := by exact sub_pos.mpr (by exact_mod_cast pos)
  have cover' : (U.card : ℝ) ≤ (sameHeightCount n : ℝ) +
      ((U.filter fun k ↦ ¬A k).card : ℝ) + ((U.filter fun k ↦ ¬B k).card : ℝ) := by exact_mod_cast cover
  have upper : (sameHeightCount n : ℝ) ≤ U.card := by exact_mod_cast bound
  change ((U.filter fun k ↦ ¬A k).card : ℝ) < ε/2*((2:ℝ)^n-1) at ha
  change ((U.filter fun k ↦ ¬B k).card : ℝ) < ε/2*((2:ℝ)^n-1) at hb
  rw [Real.dist_eq, abs_lt]
  constructor
  · have lower : (1-ε)*((2:ℝ)^n-1) < (sameHeightCount n : ℝ) := by
      rw [countU] at cover'
      nlinarith only [cover',ha,hb]
    have := (lt_div_iff₀ hden).mpr lower
    linarith
  · rw [countU] at upper
    have : (sameHeightCount n : ℝ) / ((2:ℝ)^n-1) ≤ 1 :=
      (div_le_iff₀ hden).mpr (by simpa using upper)
    linarith

/-- Any property shared by every successful center has a density-zero
exception set if Wu's limit holds. -/
theorem necessary_property (target : type_of% @OMA.S_oeis_a400487.main) (A : ℕ → Prop)
    (hA : ∀ k : ℕ, (∃ t, StopsAt k t ∧ (StopsAt (k-1) t ∨ StopsAt (k+1) t)) → A k) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
      (((Ico 1 (2^n)).filter fun k ↦ ¬A k).card : ℝ) < ε*((2:ℝ)^n-1) := by
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp target ε he, eventually_ge_atTop 1] with n h hn
  let U := Ico 1 (2^n)
  let G := fun k : ℕ ↦ ∃ t : ℕ, StopsAt k t ∧ (StopsAt (k-1) t ∨ StopsAt (k+1) t)
  have sub : (U.filter fun k ↦ ¬A k) ⊆ U.filter fun k ↦ ¬G k := by
    intro k hk
    obtain ⟨hk,ha⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hk,fun hg ↦ ha (hA k hg)⟩
  have hcard := card_le_card sub
  have partition := card_filter_add_card_filter_not (s:=U) G
  change sameHeightCount n + _ = U.card at partition
  have loss : (U.filter fun k ↦ ¬A k).card + sameHeightCount n ≤ U.card := by omega
  have pos : 1 < (2:ℕ)^n := one_lt_pow₀ (by decide) (by omega)
  have hden : 0 < (2:ℝ)^n-1 := sub_pos.mpr (by exact_mod_cast pos)
  have countU : (U.card : ℝ) = (2:ℝ)^n-1 := by
    dsimp [U]
    rw [Nat.card_Ico, Nat.cast_sub (by omega)]
    norm_num
  have loss' : ((U.filter fun k ↦ ¬A k).card : ℝ) + (sameHeightCount n : ℝ) ≤ U.card := by
    exact_mod_cast loss
  rw [countU] at loss'
  rw [Real.dist_eq,abs_lt] at h
  have lower : (1-ε)*((2:ℝ)^n-1) < (sameHeightCount n:ℝ) :=
    (lt_div_iff₀ hden).mp (by linarith [h.1])
  change ((U.filter fun k ↦ ¬A k).card : ℝ) < _
  nlinarith only [loss',lower]

theorem necessity (h : type_of% @OMA.S_oeis_a400487.main) : H1 ∧ H2 :=
  ⟨necessary_property h _ (fun k hk ↦ ((neighbor_iff k).mp hk).1),
   necessary_property h _ (fun k hk ↦ ((neighbor_iff k).mp hk).2)⟩

end OMA.R_oeis_a400487_R1
