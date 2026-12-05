import OMAStatements.S_oeis_a367832
import Mathlib.NumberTheory.Rayleigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# OEIS A367832

The two shifted complementary Beatty partitions identify the jump destinations
and determine the lexicographically earliest sequence. A second partition tracks
the mex recurrence of the companion triples.
-/

namespace OMA.A367832

/-- The positive-index ceiling Beatty sequence, shifted to zero-based indices. -/
noncomputable def upperBeatty (r : ℝ) (k : ℕ) : ℕ := ⌈((k + 1 : ℕ) : ℝ) * r⌉₊

/-- The one-shifted floor Beatty sequence, including its zero index. -/
noncomputable def lowerBeatty (r : ℝ) (k : ℕ) : ℕ := ⌊(k : ℝ) * r⌋₊ + 1

private theorem upper_cast {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    (upperBeatty r k : ℤ) = ⌈((k + 1 : ℕ) : ℝ) * r⌉ := by
  exact Int.natCast_ceil_eq_ceil (by positivity)

private theorem lower_cast {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    (lowerBeatty r k : ℤ) - 1 = ⌊(k : ℝ) * r⌋ := by
  unfold lowerBeatty
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Int.natCast_floor_eq_floor (by positivity)]

private theorem upper_range_iff {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    n ∈ Set.range (upperBeatty r) ↔
      (n : ℤ)-1 ∈ {beattySeq' r j | j > 0} := by
  constructor
  · rintro ⟨k,rfl⟩
    refine ⟨(k : ℤ)+1,by omega,?_⟩
    rw [upper_cast hr, beattySeq']
    push_cast; rfl
  · rintro ⟨j,hj,h⟩
    let k := j.toNat-1
    have hk : k+1=j.toNat := Nat.sub_add_cancel (by omega)
    have hjc : ((j.toNat:ℕ):ℤ)=j := Int.toNat_of_nonneg hj.le
    refine ⟨k,?_⟩
    have hcast : ((k+1:ℕ):ℝ)=(j:ℝ) := by rw [hk]; exact_mod_cast hjc
    have he : (upperBeatty r k : ℤ)=n := by
      rw [upper_cast hr,hcast]
      simp only [beattySeq'] at h
      omega
    exact_mod_cast he

private theorem lower_range_iff {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : 1 < n) :
    n ∈ Set.range (lowerBeatty r) ↔
      (n : ℤ)-1 ∈ {beattySeq r j | j > 0} := by
  constructor
  · rintro ⟨k,rfl⟩
    have hk : 0 < k := by
      by_contra h
      have he : k=0 := by omega
      simp [he,lowerBeatty] at hn
    refine ⟨(k:ℤ),by exact_mod_cast hk,?_⟩
    simpa [beattySeq] using (lower_cast hr k).symm
  · rintro ⟨j,hj,h⟩
    have hjc : ((j.toNat:ℕ):ℤ)=j := Int.toNat_of_nonneg hj.le
    have hcast : (j.toNat:ℝ)=(j:ℝ) := by exact_mod_cast hjc
    refine ⟨j.toNat,?_⟩
    have he := lower_cast hr j.toNat
    rw [hcast] at he
    simp only [beattySeq] at h
    have he' : (lowerBeatty r j.toNat : ℤ)=n := by omega
    exact_mod_cast he'

/-- Shifted ceiling and floor Beatty sequences for conjugate slopes partition the positive naturals. -/
theorem shifted_beatty_complement {r s : ℝ} (h : r.HolderConjugate s) (n : ℕ) :
    n ∈ Set.range (lowerBeatty s) ↔ 0 < n ∧ n ∉ Set.range (upperBeatty r) := by
  rcases n with _ | n
  · have hn : 0 ∉ Set.range (lowerBeatty s) := by
      rintro ⟨k,hk⟩
      unfold lowerBeatty at hk
      omega
    simp [hn]
  rcases n with _ | n
  · have hmem : 1 ∈ Set.range (lowerBeatty s) := ⟨0,by simp [lowerBeatty]⟩
    have hnot : 1 ∉ Set.range (upperBeatty r) := by
      rintro ⟨k,hk⟩
      have hc : (1 : ℝ) ≤ ((k+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hge : (1 : ℝ) < ((k+1 : ℕ) : ℝ)*r :=
        one_lt_mul_of_le_of_lt hc h.lt
      exact ((Nat.lt_ceil.mpr (by simpa using hge : (↑(1 : ℕ) : ℝ) < ((k+1 : ℕ) : ℝ)*r)).ne' hk).elim
    simp [hmem,hnot]
  · let n' := n+2
    have hn : 1 < n' := by dsimp [n']; omega
    have he := Set.ext_iff.mp (beattySeq'_symmDiff_beattySeq_pos h) ((n':ℤ)-1)
    have hpos : (n':ℤ)-1 ∈ {j : ℤ | 0 < j} := by change 0 < (n':ℤ)-1; omega
    have hp := he.mpr hpos
    rw [Set.mem_symmDiff,← upper_range_iff h.nonneg,← lower_range_iff h.symm.nonneg hn] at hp
    change n' ∈ Set.range (lowerBeatty s) ↔ 0 < n' ∧ n' ∉ Set.range (upperBeatty r)
    have hn' : 0 < n' := by omega
    tauto

theorem upperBeatty_strictMono {r : ℝ} (hr : 1 < r) : StrictMono (upperBeatty r) := by
  intro i j hij
  have hgap : (((i+1 : ℕ) : ℝ) + 1) ≤ ((j+1 : ℕ) : ℝ) := by
    exact_mod_cast (show (i+1)+1 ≤ j+1 by omega)
  have hm := mul_le_mul_of_nonneg_right hgap (by linarith : 0 ≤ r)
  rw [add_mul,one_mul] at hm
  have hstep : ((i+1 : ℕ) : ℝ)*r+1 ≤ ((j+1 : ℕ) : ℝ)*r := by linarith
  have hn : 0 ≤ ((i+1 : ℕ) : ℝ)*r := by positivity
  have he := Nat.ceil_mono hstep
  rw [Nat.ceil_add_one hn] at he
  exact he

theorem lowerBeatty_strictMono {r : ℝ} (hr : 1 < r) : StrictMono (lowerBeatty r) := by
  intro i j hij
  have hgap : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (show i+1 ≤ j by omega)
  have hm := mul_le_mul_of_nonneg_right hgap (by linarith : 0 ≤ r)
  rw [add_mul,one_mul] at hm
  have hstep : (i:ℝ)*r+1 ≤ (j:ℝ)*r := by linarith
  have hn : 0 ≤ (i:ℝ)*r := by positivity
  have he := Nat.floor_mono hstep
  rw [Nat.floor_add_one hn] at he
  unfold lowerBeatty
  omega

theorem lowerBeatty_step_le_two {r : ℝ} (hr : 1 < r) (h₂ : r < 2) (i : ℕ) :
    lowerBeatty r (i+1) ≤ lowerBeatty r i+2 := by
  have hx : (((i+1 : ℕ) : ℝ)*r) ≤ (i:ℝ)*r+2 := by push_cast; linarith
  have hn : 0 ≤ (i:ℝ)*r := by positivity
  have he := Nat.floor_mono hx
  have hfloor : ⌊(i:ℝ)*r+2⌋₊=⌊(i:ℝ)*r⌋₊+2 := by
    simpa using (Nat.floor_add_natCast (n := 2) hn)
  rw [hfloor] at he
  unfold lowerBeatty
  omega

end OMA.A367832

namespace OMA.A367832

private noncomputable abbrev s := Real.sqrt 2

private theorem s_squared : s^2 = 2 := Real.sq_sqrt (by positivity)
private theorem s_gt_one : 1 < s := by
  have h := Real.sqrt_nonneg (2 : ℝ)
  nlinarith [s_squared]
private theorem s_lt_two : s < 2 := by
  have h := Real.sqrt_nonneg (2 : ℝ)
  nlinarith [s_squared]

private theorem root_conj : s.HolderConjugate (2+s) := by
  apply (Real.holderConjugate_iff_eq_conjExponent s_gt_one).2
  have hpos : 0 < s-1 := sub_pos.mpr s_gt_one
  apply (eq_div_iff hpos.ne').mpr
  nlinarith [s_squared]

private theorem mate_conj : (1+s).HolderConjugate (1+s/2) := by
  apply (Real.holderConjugate_iff_eq_conjExponent (show 1 < 1+s by linarith [s_gt_one])).2
  have hpos : 0 < (1+s)-1 := by linarith [s_gt_one]
  apply (eq_div_iff hpos.ne').mpr
  nlinarith [s_squared]

/-- The indices which are reached by a positive jump from an earlier index. -/
noncomputable def target (m : ℕ) : ℕ := upperBeatty s m

/-- The earlier unreached indices, in increasing order. -/
noncomputable def root (j : ℕ) : ℕ := lowerBeatty (2+s) j

/-- A reached index's destination when its jump length is its one-based target rank. -/
noncomputable def child (m : ℕ) : ℕ := target m+(m+1)

/-- The destination paired with the j-th unreached index. -/
noncomputable def mate (j : ℕ) : ℕ := lowerBeatty (1+s/2) (2*j+1)

theorem target_pos (m : ℕ) : 0 < target m := by
  change 1 ≤ ⌈((m+1:ℕ):ℝ)*s⌉₊
  apply Nat.one_le_ceil_iff.mpr
  exact mul_pos (by positivity) (zero_lt_one.trans s_gt_one)

theorem root_pos (j : ℕ) : 0 < root j := by unfold root lowerBeatty; omega

theorem root_not_target (n : ℕ) :
    n ∈ Set.range root ↔ 0 < n ∧ n ∉ Set.range target :=
  shifted_beatty_complement root_conj n

theorem target_strictMono : StrictMono target := upperBeatty_strictMono s_gt_one

theorem root_strictMono : StrictMono root :=
  lowerBeatty_strictMono (by linarith [s_gt_one])

theorem child_strictMono : StrictMono child := by
  intro m n h
  have he := target_strictMono h
  unfold child
  omega

private theorem child_eq_upper (m : ℕ) : child m = upperBeatty (1+s) m := by
  unfold child target upperBeatty
  have hnon : 0 ≤ ((m+1:ℕ):ℝ)*s := mul_nonneg (Nat.cast_nonneg _) (by linarith [s_gt_one])
  have he : ((m+1:ℕ):ℝ)*(1+s) = ((m+1:ℕ):ℝ)*s + ((m+1:ℕ):ℝ) := by ring
  rw [he,Nat.ceil_add_natCast hnon]

private theorem root_from_pair (j : ℕ) : lowerBeatty (1+s/2) (2*j) = root j := by
  have he : ((2*j:ℕ):ℝ)*(1+s/2) = (j:ℝ)*(2+s) := by push_cast; ring
  unfold root lowerBeatty
  rw [he]

theorem mate_strictMono : StrictMono mate := by
  intro i j h
  exact lowerBeatty_strictMono (by linarith [s_gt_one] : 1 < 1+s/2) (by omega : 2*i+1<2*j+1)

theorem root_lt_mate (j : ℕ) : root j < mate j := by
  rw [← root_from_pair]
  exact lowerBeatty_strictMono (by linarith [s_gt_one] : 1 < 1+s/2) (Nat.lt_succ_self _)

private theorem mate_near_root (j : ℕ) : mate j ≤ root j+2 := by
  rw [← root_from_pair]
  exact lowerBeatty_step_le_two (by linarith [s_gt_one]) (by linarith [s_lt_two]) _

private theorem child_partition (n : ℕ) :
    n ∈ Set.range (lowerBeatty (1+s/2)) ↔ 0 < n ∧ n ∉ Set.range child := by
  have he : child = upperBeatty (1+s) := funext child_eq_upper
  rw [he]
  exact shifted_beatty_complement mate_conj n

theorem mate_not_child (j : ℕ) : mate j ∉ Set.range child :=
  ((child_partition _).1 ⟨2*j+1,rfl⟩).2

theorem mate_in_target (j : ℕ) : mate j ∈ Set.range target := by
  have hn : 0 < mate j := (root_pos j).trans (root_lt_mate j)
  by_contra h
  obtain ⟨k,hk⟩ := (root_not_target _).2 ⟨hn,h⟩
  rw [← root_from_pair] at hk
  have hEq : 2*k=2*j+1 := (lowerBeatty_strictMono (by linarith [s_gt_one])).injective hk
  omega

theorem child_in_target (m : ℕ) : child m ∈ Set.range target := by
  by_contra h
  have hn : 0 < child m := by unfold child; omega
  obtain ⟨k,hk⟩ := (root_not_target _).2 ⟨hn,h⟩
  have hlow : child m ∈ Set.range (lowerBeatty (1+s/2)) :=
    ⟨2*k,(root_from_pair k).trans hk⟩
  exact ((child_partition _).1 hlow).2 ⟨m,rfl⟩

theorem target_partition {n : ℕ} (hn : n ∈ Set.range target) :
    n ∈ Set.range child ∨ n ∈ Set.range mate := by
  by_cases hd : n ∈ Set.range child
  · exact Or.inl hd
  obtain ⟨m,hm⟩ := hn
  have hpos : 0 < n := hm ▸ target_pos m
  obtain ⟨k,hk⟩ := (child_partition _).2 ⟨hpos,hd⟩
  have hcases : k=2*(k/2) ∨ k=2*(k/2)+1 := by omega
  rcases hcases with he | he
  · rw [he,root_from_pair] at hk
    exact False.elim (((root_not_target _).1 ⟨_,hk⟩).2 ⟨m,hm⟩)
  · rw [he] at hk
    exact Or.inr ⟨k/2,hk⟩

/-- Any site between a root and its mate is already reached by an earlier target. -/
theorem between_root_mate {j x : ℕ} (hlo : root j < x) (hhi : x < mate j) :
    ∃ m, child m=x ∧ target m < root j := by
  have hmono := lowerBeatty_strictMono (by linarith [s_gt_one] : 1 < 1+s/2)
  have hxChild : x ∈ Set.range child := by
    by_contra h
    obtain ⟨k,hk⟩ := (child_partition _).2 ⟨(root_pos j).trans hlo,h⟩
    have hki : 2*j < k := hmono.lt_iff_lt.mp (by rwa [root_from_pair,hk])
    have hkj : k < 2*j+1 := hmono.lt_iff_lt.mp (by rw [hk]; exact hhi)
    omega
  obtain ⟨m,hm⟩ := hxChild
  have hcap := mate_near_root j
  have ht : target m ≤ root j := by unfold child at hm; omega
  have htne : target m ≠ root j := by
    intro he
    exact ((root_not_target _).1 ⟨j,rfl⟩).2 ⟨m,he⟩
  exact ⟨m,hm,lt_of_le_of_ne ht htne⟩

theorem mate_closed (j : ℕ) :
    mate j = ⌊((j+1:ℕ):ℝ)*(1+s)-s/2⌋₊+(j+1) := by
  let z := ((j+1:ℕ):ℝ)*(1+s)-s/2
  have hn : 0 ≤ z := by
    have hu : (1:ℝ) ≤ ((j+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos j
    have htmp := mul_le_mul_of_nonneg_right hu (by linarith [s_gt_one] : 0 ≤ 1+s)
    dsimp [z]
    linarith [s_gt_one]
  have he : ((2*j+1:ℕ):ℝ)*(1+s/2) = z+(j:ℝ) := by
    dsimp [z]
    push_cast
    ring
  unfold mate lowerBeatty
  rw [he,Nat.floor_add_natCast hn]
  change ⌊z⌋₊+j+1=⌊z⌋₊+(j+1)
  omega

/-- The target rank of the mate is the first entry of the companion triple. -/
theorem mate_rank (j : ℕ) :
    ∃ m, target m = mate j ∧ m+1 = ⌊((j+1:ℕ):ℝ)*(1+s)-s/2⌋₊ := by
  let u := ((j+1:ℕ):ℝ)
  let z := u*(1+s)-s/2
  let A := ⌊z⌋₊
  have hu : 1 ≤ u := by
    dsimp [u]
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le j))
  have hz : 1 ≤ z := by
    have hm := mul_le_mul_of_nonneg_right hu (by linarith [s_gt_one] : 0 ≤ 1+s)
    dsimp [z]
    linarith [s_gt_one]
  have hA : 1 ≤ A := Nat.le_floor (by simpa only [Nat.cast_one] using hz)
  have hAc : (A:ℝ) ≤ z := Nat.floor_le (by linarith)
  have hAs : z < (A:ℝ)+1 := Nat.lt_floor_add_one _
  have hM : (mate j : ℝ)=(A:ℝ)+u := by rw [mate_closed,Nat.cast_add]
  have hmul : (s-1)*z=u-(1-s/2) := by
    have he : (s-1)*(1+s)=1 := by nlinarith [s_squared]
    calc
      _ = u*((s-1)*(1+s)) - (s-1)*s/2 := by dsimp [z]; ring
      _ = _ := by rw [he]; nlinarith [s_squared]
  have hp : 0 < s-1 := sub_pos.mpr s_gt_one
  have haHi := mul_le_mul_of_nonneg_left hAc hp.le
  have haLo := mul_lt_mul_of_pos_left hAs hp
  rw [hmul] at haHi haLo
  have hupper : (A:ℝ)*s ≤ (mate j : ℝ) := by rw [hM]; nlinarith [s_lt_two]
  have hlower : (mate j : ℝ)-1 < (A:ℝ)*s := by rw [hM]; nlinarith [s_lt_two]
  refine ⟨A-1,?_,Nat.sub_add_cancel hA⟩
  unfold target upperBeatty
  rw [Nat.sub_add_cancel hA]
  have hm : 1 ≤ mate j := (root_pos j).trans (root_lt_mate j)
  refine (Nat.ceil_eq_iff (by omega : mate j ≠ 0)).mpr ⟨?_,hupper⟩
  rw [Nat.cast_sub hm,Nat.cast_one]
  exact hlower

end OMA.A367832

namespace OMA.A367832

open OMA.S_oeis_a367832

/-- The destination of a jump is a child for a target and a mate for a root. -/
noncomputable def jump (n : ℕ) : ℕ := by
  classical
  exact if h : n ∈ Set.range target then child (Classical.choose h)
    else if h : n ∈ Set.range root then mate (Classical.choose h) else 0

theorem jump_target (m : ℕ) : jump (target m) = child m := by
  classical
  unfold jump
  rw [dif_pos (show target m ∈ Set.range target from ⟨m,rfl⟩)]
  congr 1
  exact target_strictMono.injective (Classical.choose_spec
    (show target m ∈ Set.range target from ⟨m,rfl⟩))

theorem jump_root (j : ℕ) : jump (root j) = mate j := by
  classical
  have hnot := ((root_not_target _).1 ⟨j,rfl⟩).2
  unfold jump
  rw [dif_neg hnot, dif_pos (show root j ∈ Set.range root from ⟨j,rfl⟩)]
  congr 1
  exact root_strictMono.injective (Classical.choose_spec
    (show root j ∈ Set.range root from ⟨j,rfl⟩))

private theorem site_partition {n : ℕ} (hn : 0 < n) :
    n ∈ Set.range target ∨ n ∈ Set.range root := by
  by_cases ht : n ∈ Set.range target
  · exact Or.inl ht
  · exact Or.inr ((root_not_target n).2 ⟨hn,ht⟩)

theorem jump_gt {n : ℕ} (hn : 0 < n) : n < jump n := by
  rcases site_partition hn with ⟨m,rfl⟩ | ⟨j,rfl⟩
  · rw [jump_target,child]
    omega
  · rw [jump_root]
    exact root_lt_mate j

theorem jump_in_target {n : ℕ} (hn : 0 < n) : jump n ∈ Set.range target := by
  rcases site_partition hn with ⟨m,rfl⟩ | ⟨j,rfl⟩
  · rw [jump_target]
    exact child_in_target m
  · rw [jump_root]
    exact mate_in_target j

theorem jump_onto_target {n : ℕ} (hn : n ∈ Set.range target) :
    ∃ i, 0 < i ∧ jump i=n := by
  rcases target_partition hn with ⟨m,hm⟩ | ⟨j,hj⟩
  · exact ⟨target m,target_pos m,(jump_target m).trans hm⟩
  · exact ⟨root j,root_pos j,(jump_root j).trans hj⟩

private theorem jump_injective {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (he : jump i=jump j) : i=j := by
  rcases site_partition hi with ⟨u,rfl⟩ | ⟨u,rfl⟩
  · rcases site_partition hj with ⟨v,rfl⟩ | ⟨v,rfl⟩
    · rw [jump_target,jump_target] at he
      rw [child_strictMono.injective he]
    · rw [jump_target,jump_root] at he
      exact (mate_not_child v ⟨u,he⟩).elim
  · rcases site_partition hj with ⟨v,rfl⟩ |⟨v,rfl⟩
    · rw [jump_root,jump_target] at he
      exact (mate_not_child u ⟨v,he.symm⟩).elim
    · rw [jump_root,jump_root] at he
      rw [mate_strictMono.injective he]

noncomputable def canonical (n : ℕ) : ℕ := jump n-n

theorem canonical_add {n : ℕ} (hn : 0 < n) : n+canonical n=jump n := by
  have h := jump_gt hn
  unfold canonical
  omega

theorem canonical_target (m : ℕ) : canonical (target m)=m+1 := by
  rw [canonical,jump_target,child]
  omega

private theorem canonical_valid : Valid canonical := by
  constructor
  · intro n hn
    have := jump_gt hn
    unfold canonical
    omega
  · intro i j hi hj he
    rw [canonical_add hi,canonical_add hj] at he
    obtain ⟨u,hu⟩ := jump_in_target hi
    obtain ⟨v,hv⟩ := jump_in_target hj
    rw [← hu,← hv,canonical_target,canonical_target] at he
    have huv : u=v := by omega
    exact jump_injective hi hj (hu.symm.trans (huv.symm ▸ hv))

/-- The canonical positive sequence is the least valid continuation at each index. -/
private theorem canonical_le {n : ℕ} (hn : 1 ≤ n) {b : ℕ → ℕ} (hb : Valid b)
    (hp : ∀ i, 1 ≤ i → i < n → b i=canonical i) : canonical n ≤ b n := by
  rcases site_partition hn with ⟨m,rfl⟩ | ⟨j,rfl⟩
  · rw [canonical_target]
    by_contra hneg
    have hPos := hb.1 (target m) (target_pos m)
    let k := b (target m)-1
    have hk : k+1=b (target m) := Nat.sub_add_cancel hPos
    have hkm : Nat.lt k m := by
      change k+1 ≤ m
      rw [hk]
      exact Nat.le_of_lt_succ (lt_of_not_ge hneg)
    have hlt := target_strictMono hkm
    obtain ⟨i,his,hi⟩ := jump_onto_target (show target m ∈ Set.range target from ⟨m,rfl⟩)
    obtain ⟨j,hjs,hj⟩ := jump_onto_target (show target k ∈ Set.range target from ⟨k,rfl⟩)
    have hiBefore : i < target m := hi ▸ jump_gt his
    have hjBefore : j < target k := hj ▸ jump_gt hjs
    have hiDest : i+b i=target m := by rw [hp i his hiBefore,canonical_add his,hi]
    have hjDest : j+b j=target k := by rw [hp j hjs (hjBefore.trans hlt),canonical_add hjs,hj]
    have hkval : b (target k)=k+1 := (hp _ (target_pos k) hlt).trans (canonical_target k)
    have he : i=j := hb.2 i j his hjs (by rw [hiDest,hjDest,hkval,hk])
    rw [he,hjDest] at hiDest
    exact hlt.ne hiDest
  · by_contra hneg
    have hPos := hb.1 (root j) (root_pos j)
    have hsum : root j+canonical (root j)=mate j :=
      (canonical_add (root_pos j)).trans (jump_root j)
    let x := root j+b (root j)
    have hlo : root j < x := by dsimp [x]; omega
    have hhi : x < mate j := by dsimp [x]; omega
    obtain ⟨m,hm,hprev⟩ := between_root_mate hlo hhi
    have he : target m+b (target m)=x := by
      rw [hp _ (target_pos m) hprev,canonical_add (target_pos m),jump_target,hm]
    have hbad := hb.2 (target m) (root j) (target_pos m) (root_pos j)
      (congrArg b he)
    exact hprev.ne hbad

theorem eq_canonical {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ) (hn : 1 ≤ n) :
    a n=canonical n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hmin : IsLeast {v : ℕ | ∃ f, Valid f ∧
        (∀ i, 1 ≤ i → i < n → f i=a i) ∧ f n=v} (canonical n) := by
      refine ⟨⟨canonical,canonical_valid,fun i hi hlt => (ih i hlt hi).symm,rfl⟩,?_⟩
      rintro v ⟨f,hf,hpref,he⟩
      rw [← he]
      exact canonical_le hn hf (fun i hi hlt => (hpref i hi hlt).trans (ih i hlt hi))
    rw [ha n hn]
    exact (isLeast_csInf ⟨canonical n,hmin.1⟩).unique hmin

private theorem nth_strictMono_range {f : ℕ → ℕ} (hf : StrictMono f) (k : ℕ) :
    Nat.nth (fun x => x ∈ Set.range f) k=f k := by
  let p := fun x => x ∈ Set.range f
  have hinf : (Set.ofPred p).Infinite := Set.infinite_range_of_injective hf.injective
  have hAll (n : ℕ) : n ∈ {n : ℕ | ∀ h : (Set.ofPred p).Finite, n < h.toFinset.card} :=
    fun h => (hinf h).elim
  have he := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := p) f
    (fun x hx => by obtain ⟨i,hi⟩ := hx; exact ⟨i,hAll i,hi⟩)
    (fun i _ => ⟨i,rfl⟩) (hf.strictMonoOn _)
  exact (he (hAll k)).symm

theorem col1_eq_root {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ) :
    col1 a n=root (n-1) := by
  have hp : (fun x : ℕ => 1 ≤ x ∧ ∀ m, 1 ≤ m → a m+m≠x) =
      (fun x : ℕ => x ∈ Set.range root) := by
    funext x
    apply propext
    rw [root_not_target]
    constructor
    · rintro ⟨hx,hu⟩
      refine ⟨hx,?_⟩
      intro ht
      obtain ⟨i,hi,he⟩ := jump_onto_target ht
      have e : a i+i=x := by rw [eq_canonical ha i hi,add_comm,canonical_add hi,he]
      exact hu i hi e
    · rintro ⟨hx,ht⟩
      refine ⟨hx,?_⟩
      intro i hi he
      rw [eq_canonical ha i hi,add_comm,canonical_add hi] at he
      exact ht (he ▸ jump_in_target hi)
  rw [col1,hp,nth_strictMono_range root_strictMono]

end OMA.A367832

namespace OMA.A367832

open OMA.S_oeis_a367832

private noncomputable def tripRaw (j : ℕ) : ℝ :=
  ((j + 1 : ℕ) : ℝ) * (1 + Real.sqrt 2) - Real.sqrt 2 / 2

noncomputable def companionA (j : ℕ) : ℕ :=
  ⌊((j + 1 : ℕ) : ℝ) * (1 + Real.sqrt 2) - Real.sqrt 2 / 2⌋₊

private noncomputable def companionThird (j : ℕ) : ℕ := 2 * companionA j + j + 1

private theorem trip_sqrt_bounds : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs := Real.sqrt_nonneg (2 : ℝ)
  constructor
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hs]
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hs]

private theorem tripRaw_nonneg (j : ℕ) : 0 ≤ tripRaw j := by
  obtain ⟨hlo, hhi⟩ := trip_sqrt_bounds
  have hj : 1 ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos j)
  have hp := mul_le_mul_of_nonneg_right hj (show 0 ≤ 1 + Real.sqrt 2 by linarith)
  unfold tripRaw
  linarith

private theorem tripRaw_irrational (j : ℕ) : Irrational (tripRaw j) := by
  let q : ℚ := ((j + 1 : ℕ) : ℚ) - 1 / 2
  have hq : q ≠ 0 := by
    have hj : 1 ≤ ((j + 1 : ℕ) : ℚ) := by exact_mod_cast (Nat.succ_pos j)
    dsimp [q]
    linarith
  have h := (irrational_sqrt_two.ratCast_mul hq).natCast_add (j + 1)
  convert h using 1
  norm_num [tripRaw, q]
  ring

private theorem tripRaw_bounds (j : ℕ) :
    (companionA j : ℝ) < tripRaw j ∧ tripRaw j < (companionA j : ℝ) + 1 := by
  change (⌊tripRaw j⌋₊ : ℝ) < tripRaw j ∧ tripRaw j < (⌊tripRaw j⌋₊ : ℝ) + 1
  exact ⟨lt_of_le_of_ne (Nat.floor_le (tripRaw_nonneg j))
    ((tripRaw_irrational j).ne_nat _).symm, Nat.lt_floor_add_one _⟩

private theorem tripRaw_succ (j : ℕ) :
    tripRaw (j + 1) = tripRaw j + 1 + Real.sqrt 2 := by
  simp only [tripRaw, Nat.cast_add, Nat.cast_one]
  ring

private theorem companionA_zero : companionA 0 = 1 := by
  obtain ⟨hlo, hhi⟩ := trip_sqrt_bounds
  change ⌊tripRaw 0⌋₊ = 1
  apply (Nat.floor_eq_iff (tripRaw_nonneg 0)).2
  norm_num [tripRaw]
  constructor <;> linarith

private theorem companion_gap (j : ℕ) :
    companionA j + 2 ≤ companionA (j + 1) ∧ companionA (j + 1) ≤ companionA j + 3 := by
  obtain ⟨hslo, hshi⟩ := trip_sqrt_bounds
  obtain ⟨hl, hu⟩ := tripRaw_bounds j
  obtain ⟨hl', hu'⟩ := tripRaw_bounds (j + 1)
  rw [tripRaw_succ] at hl' hu'
  have h1 : (companionA j : ℝ) + 1 < (companionA (j + 1) : ℝ) := by linarith
  have h2 : (companionA (j + 1) : ℝ) < (companionA j : ℝ) + 4 := by linarith
  have h1' : companionA j + 1 < companionA (j + 1) := by exact_mod_cast h1
  have h2' : companionA (j + 1) < companionA j + 4 := by exact_mod_cast h2
  omega

private theorem companion_lower (j : ℕ) : 2 * j + 1 ≤ companionA j := by
  induction j with
  | zero => simp [companionA_zero]
  | succ j ih => have h := (companion_gap j).1; omega

private theorem companion_mono : StrictMono companionA :=
  strictMono_nat_of_lt_succ fun j => by have h := (companion_gap j).1; omega

/-- The third entry occupies the one gap between two consecutive pairs. -/
private theorem companion_third_gap (j : ℕ) :
    companionA (companionA j - 1) + 2 = companionThird j ∧
      companionA (companionA j - 1 + 1) = companionThird j + 1 := by
  let v := companionA j
  let i := v - 1
  let t := tripRaw j - (v : ℝ)
  have hv : 0 < v := by have h := companion_lower j; dsimp [v]; omega
  have hi : i + 1 = v := by dsimp [i]; omega
  have hi' : ((i + 1 : ℕ) : ℝ) = (v : ℝ) := by exact_mod_cast hi
  obtain ⟨hlo, hhi⟩ := tripRaw_bounds j
  have ht0 : 0 < t := by dsimp [t, v]; linarith
  have ht1 : t < 1 := by dsimp [t, v]; linarith
  have hc : 2 ≤ companionThird j := by dsimp [companionThird, v] at *; omega
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  obtain ⟨hslo, hshi⟩ := trip_sqrt_bounds
  have hraw : tripRaw i = (companionThird j : ℝ) - 1 - (Real.sqrt 2 - 1) * t := by
    unfold tripRaw
    rw [hi']
    dsimp [companionThird, t, tripRaw, v]
    push_cast
    linear_combination ((j : ℝ) + 1 / 2) * hsq
  have hd : 0 < Real.sqrt 2 - 1 := by linarith
  have hprod0 : 0 < (Real.sqrt 2 - 1) * t := mul_pos hd ht0
  have hprod1 : (Real.sqrt 2 - 1) * t < Real.sqrt 2 - 1 := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ht1 hd
  have ha : companionA i = companionThird j - 2 := by
    change ⌊tripRaw i⌋₊ = companionThird j - 2
    apply (Nat.floor_eq_iff (tripRaw_nonneg i)).2
    rw [Nat.cast_sub hc, hraw]
    push_cast
    constructor <;> linarith
  have hb : companionA (i + 1) = companionThird j + 1 := by
    change ⌊tripRaw (i + 1)⌋₊ = companionThird j + 1
    apply (Nat.floor_eq_iff (tripRaw_nonneg (i + 1))).2
    rw [tripRaw_succ, hraw]
    push_cast
    constructor <;> linarith
  exact ⟨by change companionA i + 2 = companionThird j; omega, hb⟩

private theorem tripRaw_inverse (i : ℕ) :
    (1 + Real.sqrt 2) * (tripRaw i - 2 * ((i + 1 : ℕ) : ℝ) + 1) =
      ((i + 1 : ℕ) : ℝ) + Real.sqrt 2 / 2 := by
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  unfold tripRaw
  linear_combination (((i + 1 : ℕ) : ℝ) - 1 / 2) * hsq

/-- Every pair gap of size three comes from one of the third entries. -/
private theorem companion_big_gap {i : ℕ} (hgap : companionA (i + 1) = companionA i + 3) :
    ∃ j, companionA j = i + 1 := by
  let j := companionA i + 1 - 2 * (i + 1)
  have hsub : 2 * (i + 1) ≤ companionA i + 1 := by have h := companion_lower i; omega
  have hj : ((j + 1 : ℕ) : ℝ) = (companionA i : ℝ) - 2 * ((i + 1 : ℕ) : ℝ) + 2 := by
    dsimp only [j]
    rw [Nat.cast_add, Nat.cast_sub hsub]
    push_cast
    ring
  obtain ⟨hl, hu⟩ := tripRaw_bounds i
  obtain ⟨hl', hu'⟩ := tripRaw_bounds (i + 1)
  have hcast : (companionA (i + 1) : ℝ) = (companionA i : ℝ) + 3 := by exact_mod_cast hgap
  have hv : ((i + 1 + 1 : ℕ) : ℝ) = ((i + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have h1 : tripRaw i - 2 * ((i + 1 : ℕ) : ℝ) + 1 < ((j + 1 : ℕ) : ℝ) := by
    rw [hj]
    linarith
  have h2 : ((j + 1 : ℕ) : ℝ) < tripRaw (i + 1) - 2 * ((i + 1 + 1 : ℕ) : ℝ) + 1 := by
    rw [hj, hv]
    rw [hcast] at hl'
    linarith
  have hs := Real.sqrt_nonneg (2 : ℝ)
  have hpos : 0 < 1 + Real.sqrt 2 := by linarith
  have hm1 := mul_lt_mul_of_pos_left h1 hpos
  have hm2 := mul_lt_mul_of_pos_left h2 hpos
  rw [tripRaw_inverse] at hm1
  rw [tripRaw_inverse, hv] at hm2
  refine ⟨j, ?_⟩
  change ⌊tripRaw j⌋₊ = i + 1
  apply (Nat.floor_eq_iff (tripRaw_nonneg j)).2
  unfold tripRaw
  constructor <;> linarith

private def InCompanionRow (j x : ℕ) : Prop :=
  x = companionA j ∨ x = companionA j + 1 ∨ x = companionThird j

private theorem companion_row_lower {j x : ℕ} (h : InCompanionRow j x) :
    companionA j ≤ x := by
  rcases h with h | h | h
  · omega
  · omega
  · unfold companionThird at h
    omega

private theorem companion_covers (x : ℕ) (hx : 0 < x) :
    ∃ j, InCompanionRow j x := by
  classical
  have hex : ∃ q, x < companionA q := ⟨x, by have h := companion_lower x; omega⟩
  have hfind := Nat.find_spec hex
  have hpos : 0 < Nat.find hex := by
    by_contra! h
    have hz : Nat.find hex = 0 := by omega
    rw [hz, companionA_zero] at hfind
    omega
  let i := Nat.find hex - 1
  have hi : i + 1 = Nat.find hex := by dsimp [i]; omega
  have hl : companionA i ≤ x := by
    exact le_of_not_gt (Nat.find_min hex (show i < Nat.find hex by omega))
  have hu : x < companionA (i + 1) := by rwa [hi]
  by_cases ha : x = companionA i
  · exact ⟨i, Or.inl ha⟩
  by_cases hb : x = companionA i + 1
  · exact ⟨i, Or.inr (Or.inl hb)⟩
  have hgap := (companion_gap i).2
  obtain ⟨j, hj⟩ := companion_big_gap (show companionA (i + 1) = companionA i + 3 by omega)
  have hh := (companion_third_gap j).1
  have he : companionA j - 1 = i := by omega
  rw [he] at hh
  exact ⟨j, Or.inr (Or.inr (by omega))⟩

private theorem companion_pairs_disjoint (i j : ℕ) : companionA i ≠ companionA j + 1 := by
  rcases lt_or_ge j i with h | h
  · have h1 := companion_mono.monotone (show j + 1 ≤ i by omega)
    have h2 := (companion_gap j).1
    omega
  · have h1 := companion_mono.monotone h
    omega

private theorem companion_third_disjoint (i j : ℕ) :
    companionThird i ≠ companionA j ∧ companionThird i ≠ companionA j + 1 := by
  set k := companionA i - 1
  have hk := companion_third_gap i
  change companionA k + 2 = companionThird i ∧ companionA (k + 1) = companionThird i + 1 at hk
  rcases le_or_gt j k with h | h
  · have h' := companion_mono.monotone h
    omega
  · have h' := companion_mono.monotone (show k + 1 ≤ j by omega)
    omega

private theorem companion_pair_new {n i : ℕ} (hi : i < n) :
    ¬ InCompanionRow i (companionA n) ∧ ¬ InCompanionRow i (companionA n + 1) := by
  have hm := companion_mono hi
  constructor
  · rintro (h | h | h)
    · omega
    · exact companion_pairs_disjoint n i h
    · exact (companion_third_disjoint i n).1 h.symm
  · rintro (h | h | h)
    · exact companion_pairs_disjoint i n h.symm
    · omega
    · exact (companion_third_disjoint i n).2 h.symm

private noncomputable def companionRow (j : ℕ) : ℕ × ℕ × ℕ :=
  (companionA j, companionA j + 1, companionThird j)

private noncomputable def companionRows (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).reverse.map companionRow

private theorem companionRows_succ (n : ℕ) :
    companionRows (n + 1) = companionRow n :: companionRows n := by
  simp [companionRows, List.range_succ, List.reverse_append]

private theorem companion_mem_used {n x : ℕ} :
    x ∈ (companionRows n).flatMap (fun t => [t.1, t.2.1, t.2.2]) ↔
      ∃ i < n, InCompanionRow i x := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨t, ht, hx⟩
    change t ∈ ((List.range n).reverse.map companionRow) at ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    exact ⟨i, by simpa using hi, by simpa [companionRow, InCompanionRow] using hx⟩
  · rintro ⟨i, hi, hx⟩
    refine ⟨companionRow i, ?_, ?_⟩
    · change companionRow i ∈ ((List.range n).reverse.map companionRow)
      exact List.mem_map.mpr ⟨i, by simpa using hi, rfl⟩
    · simpa [companionRow, InCompanionRow] using hx

private theorem companion_mex_eq {L : List ℕ} {x : ℕ}
    (hx : 0 < x) (hxL : x ∉ L) (hprev : ∀ y, 0 < y → y < x → y ∈ L) : mex L = x := by
  let s : Set ℕ := {y | 0 < y ∧ y ∉ L}
  have hx' : x ∈ s := ⟨hx, hxL⟩
  change sInf s = x
  refine le_antisymm (Nat.sInf_le hx') (le_of_not_gt ?_)
  intro h
  have hmem : sInf s ∈ s := Nat.sInf_mem ⟨x, hx'⟩
  exact hmem.2 (hprev _ hmem.1 h)

private theorem companion_mexes (n : ℕ) :
    let L := (companionRows n).flatMap (fun t => [t.1, t.2.1, t.2.2])
    mex L = companionA n ∧ mex (companionA n :: L) = companionA n + 1 := by
  dsimp only
  have ha := companion_lower n
  have hbelow (x : ℕ) (hx : 0 < x) (hxn : x < companionA n) :
      ∃ i < n, InCompanionRow i x := by
    obtain ⟨i, hi⟩ := companion_covers x hx
    exact ⟨i, companion_mono.lt_iff_lt.mp ((companion_row_lower hi).trans_lt hxn), hi⟩
  constructor
  · apply companion_mex_eq (by omega)
    · intro h
      obtain ⟨i, hi, hx⟩ := companion_mem_used.mp h
      exact (companion_pair_new hi).1 hx
    · intro x hx hxn
      exact companion_mem_used.mpr (hbelow x hx hxn)
  · apply companion_mex_eq (by omega)
    · intro h
      rcases List.mem_cons.mp h with h | h
      · omega
      obtain ⟨i, hi, hx⟩ := companion_mem_used.mp h
      exact (companion_pair_new hi).2 hx
    · intro x hx hxn
      by_cases h : x = companionA n
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons.mpr (Or.inr (companion_mem_used.mpr (hbelow x hx (by omega))))

private theorem companion_trip (n : ℕ) : trip n = companionRows (n + 1) := by
  induction n with
  | zero =>
    simp [trip, companionRows, companionRow, companionThird, companionA_zero]
  | succ n ih =>
    rw [trip, ih, companionRows_succ (n + 1)]
    obtain ⟨ha, hb⟩ := companion_mexes (n + 1)
    rw [ha, hb]
    have hthird : n + 1 + companionA (n + 1) + (companionA (n + 1) + 1) =
        companionThird (n + 1) := by
      unfold companionThird
      omega
    simp only [companionRow, hthird]

theorem companion_C (j : ℕ) : C j = 2 * companionA j + j + 1 := by
  rw [C, companion_trip, companionRows_succ]
  rfl

end OMA.A367832

namespace OMA.A367832

open OMA.S_oeis_a367832

theorem two_jumps {a : ℕ → ℕ} (ha : IsLexEarliest a) (j : ℕ) :
    a (a (root j)+root j)+(a (root j)+root j)=C j := by
  have hfirst : a (root j)+root j=mate j := by
    calc
      a (root j)+root j = root j+canonical (root j) := by
        rw [eq_canonical ha _ (root_pos j), Nat.add_comm]
      _ = jump (root j) := canonical_add (root_pos j)
      _ = mate j := jump_root j
  obtain ⟨m,hm,hr⟩ := mate_rank j
  have hmpos : 0 < mate j := hm ▸ target_pos m
  have hh : m+1=companionA j := hr
  have hclosed : mate j=companionA j+(j+1) := mate_closed j
  rw [hfirst,companion_C]
  calc
    a (mate j)+mate j = mate j+canonical (mate j) := by
      rw [eq_canonical ha _ hmpos, Nat.add_comm]
    _ = jump (mate j) := canonical_add hmpos
    _ = child m := by rw [← hm,jump_target]
    _ = 2*companionA j+j+1 := by unfold child; omega

end OMA.A367832

open OMA.S_oeis_a367832 OMA.A367832 in
theorem OMA.solution : type_of% @OMA.S_oeis_a367832.main := by
  intro a ha n hn
  change a (a (col1 a n)+col1 a n)+(a (col1 a n)+col1 a n)=C (n-1)
  rw [col1_eq_root ha n]
  exact two_jumps ha (n-1)
