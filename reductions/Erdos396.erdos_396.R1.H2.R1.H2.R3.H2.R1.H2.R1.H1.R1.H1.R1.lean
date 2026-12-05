import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
The cube cutoff in @strantalis's reduction #69988 limits each integer to two prime
incidences (organizer note 312359). This verifies the exact factorial-moment
decomposition and reduces frequency stabilization to the first and unordered-pair
moments. The first constant comes from complete residue blocks and Mertens' theorem.
For the remaining pair estimate, Ford and Konyagin, Trans. AMS 374 (2021), 923–953,
Proposition 3 (4.2), treats simultaneous carries at distinct large prime divisors of
one integer. Credit: @CodeWhale44. The previous reduction credits @proxical, @usjpin,
and @dongbei-vb for related observations.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1_H1_R1

open Finset Filter Topology

def H1 : Prop :=
  let faults (m : ℕ) := m.primeFactors.filter (fun p => 34 < p ∧ 2*m < p^3 ∧ 2*((m/p)%p) < p)
  Tendsto (fun k : ℕ => ((∑m ∈ Ico (2^k-17) (2*2^k), (faults m).card : ℕ) : ℝ) / (2:ℝ)^k)
    atTop (nhds (Real.log (3/2)/2+Real.log 2))

def H2 : Prop :=
  let faults (m : ℕ) := m.primeFactors.filter (fun p => 34 < p ∧ 2*m < p^3 ∧ 2*((m/p)%p) < p)
  ∃ b : ℝ, Tendsto (fun k : ℕ =>
    ((∑m ∈ Ico (2^k-17) (2*2^k), Nat.choose (faults m).card 2 : ℕ) : ℝ) / (2:ℝ)^k) atTop (nhds b)

namespace Incidence
open Nat
private def obstructions (m : ℕ) : Finset ℕ := m.primeFactors.filter
  (fun p => 34<p ∧ 2*m<p^3 ∧ 2*((m/p)%p)<p)

theorem at_most_two (m : ℕ) : (obstructions m).card≤2 := by
  by_contra! large
  let F:=obstructions m
  have nonempty : F.Nonempty := card_pos.mp (by change 0<(obstructions m).card; omega)
  let q:=F.min' nonempty
  have mem : q∈F := min'_mem F nonempty
  have spec:=mem_filter.mp (show q∈obstructions m from mem)
  have pos : 0 < m := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp spec.1).2.2
  have prod_dvd : (∏p∈F,p)∣m :=
    (prod_dvd_prod_of_subset F m.primeFactors id (filter_subset _ _)).trans m.prod_primeFactors_dvd
  have lower : q^F.card ≤ ∏p∈F,p := by
    simpa using prod_le_prod (f:=fun _ : ℕ => q) (s:=F) (fun _ _=> Nat.zero_le _) (fun p hp=> min'_le F p hp)
  have qq : 0<q := by have := spec.2.1; omega
  have scale : q^3 ≤ q^F.card := Nat.pow_le_pow_right qq (show 3≤F.card by exact large)
  have infeas := (scale.trans lower).trans (Nat.le_of_dvd pos prod_dvd)
  have :=spec.2.2.1
  omega

private def block (k : ℕ) : Finset ℕ := Ico (2^k-17) (2*2^k)

private def first (k : ℕ) : ℕ := ∑m∈block k,(obstructions m).card

private def pairs (k : ℕ) : ℕ := ∑m∈block k,Nat.choose (obstructions m).card 2

theorem exact_union (k : ℕ) :
    ((block k).filter (fun m=>(obstructions m).Nonempty)).card + pairs k = first k := by
  unfold first pairs
  rw [card_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro m _
  have bound:=at_most_two m
  by_cases yes : (obstructions m).Nonempty
  · rw [if_pos yes]
    have pos:=card_pos.mpr yes
    interval_cases c : (obstructions m).card <;> decide
  · simp [Finset.not_nonempty_iff_eq_empty.mp yes]


open OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1
private def baseCount (k : ℕ) := ((block k).filter fun m => (obstructions m).Nonempty).card

theorem of_moment_limits (a b : ℝ)
    (hfirst : Tendsto (fun k => (first k:ℝ)/(2:ℝ)^k) atTop (nhds a))
    (hpairs : Tendsto (fun k => (pairs k:ℝ)/(2:ℝ)^k) atTop (nhds b)) :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1.H1 := by
  have diff (k : ℕ) : (baseCount k:ℝ)/(2:ℝ)^k=(first k:ℝ)/(2:ℝ)^k-(pairs k:ℝ)/(2:ℝ)^k := by
    have eq : (baseCount k:ℝ)+(pairs k:ℝ)=(first k:ℝ) := by exact_mod_cast exact_union k
    rw [←sub_div]
    congr 1
    linarith
  have converges : Tendsto (fun k => (baseCount k:ℝ)/(2:ℝ)^k) atTop (nhds (a-b)) := by
    simpa only [diff] using hfirst.sub hpairs
  change ∀ ε : ℚ, 0<ε → ∃K : ℕ, ∀ i≥K, ∀ j≥K, (baseCount i:ℚ)/(2:ℚ)^i ≤ (baseCount j:ℚ)/(2:ℚ)^j + ε
  intro ε he
  have eps : (0:ℝ)<(ε:ℝ)/2 := by exact div_pos (by exact_mod_cast he) (by norm_num)
  obtain ⟨K,far⟩:=Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp converges) _ eps)
  refine ⟨K,fun i hi j hj => ?_⟩
  have xi:=far i hi
  have xj:=far j hj
  rw [Real.dist_eq,abs_lt] at xi xj
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  linarith


end Incidence

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1.H1 := by
  intro first pair
  obtain ⟨b,second⟩:=pair
  exact Incidence.of_moment_limits _ b first second

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1_H1_R1
