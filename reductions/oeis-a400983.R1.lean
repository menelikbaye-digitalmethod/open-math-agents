import OMAStatements.S_oeis_a400983
import Mathlib

/-!
# Finite residue criteria for Gao's logarithmic Collatz clock

On the shell 2^d ≤ m < 2^(d+1), Gao allows exactly d ordinary Collatz moves.
Equality at any earlier clock persists to clock d. An affine estimate proves
that equality there forces the two trajectories to have used the same number
of odd steps. Translation by 2^d then makes the test depend only on the
endpoint and odd-step count for r and r+1, where r=m-2^d.

The shell count splits the missed starting numbers on each shell into
two disjoint finite sets of residues. The first has unequal odd-step counts.
The second has equal counts and different affine offsets. Their proportions
both tending to zero is necessary and sufficient for Gao's conjecture.

A companion Lean proof identifies the full natural density with the supremum
of the finite proportions, and proves that accelerated certificates give lower bounds.
https://github.com/i-qedaudit/open-math-agents/blob/cb517262148135149d5f8f9b57e6503a3367a3db/research/GaoClockDensity.lean

G.-G. Gao (1993), https://doi.org/10.1016/0012-365X(93)90240-T .
The ordinary logarithmic clock used here is recorded in Lagarias, entry 68
of https://arxiv.org/abs/math/0309224 and https://oeis.org/A400983 .
For the related accelerated-step residue sequence see https://oeis.org/A398792 .
Credit: @i-qedaudit
-/

namespace OMA.R_oeis_a400983_R1
open OMA.S_oeis_a400983 Function Finset Filter
open scoped Classical Topology

/-- Unequal odd-step counts have vanishing frequency among residues. -/
def H1 : Prop :=
  let o := fun d r : ℕ ↦ ∑ i ∈ range d, collatz^[i] r % 2
  ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop,
    (((range (2^d)).filter fun r ↦ o d r ≠ o d (r+1)).card : ℝ) < ε*(2:ℝ)^d

/-- Equal slopes with different affine offsets have vanishing frequency. -/
def H2 : Prop :=
  let o := fun d r : ℕ ↦ ∑ i ∈ range d, collatz^[i] r % 2
  ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop,
    (((range (2^d)).filter fun r ↦ o d r = o d (r+1) ∧
        collatz^[d] r ≠ collatz^[d] (r+1)).card : ℝ) < ε*(2:ℝ)^d

/-- A logarithmic-clock meeting is equivalent to matching the complete
ordinary-step profiles of the two bottom representatives. -/
theorem finite_shell_test (profile : ℕ → ℕ → ℕ × ℕ)
    (pzero : ∀ m, profile 0 m=(m,0))
    (psucc : ∀ d m, profile (d+1) m =
      ((profile d (collatz m)).1, (profile d (collatz m)).2+m%2))
    (depth r₀ : ℕ) (hr₀ : r₀ < 2^depth) :
    2^depth+r₀ ∈ GaoSet ↔ profile depth r₀=profile depth (r₀+1) := by
  have endpoint (d m : ℕ) : (profile d m).1 = collatz^[d] m := by
    induction d generalizing m with
    | zero => rw [pzero]; rfl
    | succ d ih => rw [psucc]; exact ih (collatz m)

  have step_lift (r q : ℕ) : collatz (2*q+r) = 6^(r%2)*q+collatz r := by
    have hp : (2*q+r)%2=r%2 := by omega
    by_cases he : r%2=0
    · simp only [collatz,hp,he,if_pos,pow_zero,one_mul]
      omega
    · have ho : r%2=1 := by omega
      simp [collatz,hp,ho]
      omega

  have prefix_lift (d r q : ℕ) :
      profile d (2^d*q+r) = (6^(profile d r).2*q+(profile d r).1,(profile d r).2) := by
    induction d generalizing r q with
    | zero => simp [pzero]
    | succ d ih =>
      have split : 2^(d+1)*q+r = 2*(2^d*q)+r := by ring
      have hp : (2^(d+1)*q+r)%2=r%2 := by rw [split]; omega
      have hs : collatz (2^(d+1)*q+r) = 2^d*(6^(r%2)*q)+collatz r := by
        rw [split,step_lift]
        ring
      simp only [psucc]
      rw [hs,ih,hp]
      simp [pow_add,mul_assoc]

  have step_bounds (m B : ℕ) (hB : 0<B) :
      6^(m%2)*m ≤ 2*collatz m ∧ 2*(collatz m+B) ≤ 6^(m%2)*(m+2*B) := by
    by_cases he : m%2=0
    · simp only [collatz,he,if_pos,pow_zero,one_mul]
      omega
    · have ho : m%2=1 := by omega
      simp only [collatz,ho,show ¬(1:ℕ)=0 by decide,if_false,pow_one]
      omega


  have scaled_bounds (d m : ℕ) :
      6^(profile d m).2*m ≤ 2^d*(profile d m).1 ∧
      2^d*(profile d m).1 ≤ 6^(profile d m).2*(m+2^d) := by
    induction d generalizing m with
    | zero => simp [pzero]
    | succ d ih =>
      let A := 6^(profile d (collatz m)).2
      let E := (profile d (collatz m)).1
      obtain ⟨lo,hi⟩ := ih (collatz m)
      obtain ⟨slo,shi⟩ := step_bounds m (2^d) (Nat.two_pow_pos _)
      change A*collatz m ≤ 2^d*E at lo
      change 2^d*E ≤ A*(collatz m+2^d) at hi
      rw [psucc]
      change 6^((profile d (collatz m)).2+m%2)*m ≤ 2^(d+1)*E ∧
        2^(d+1)*E ≤ 6^((profile d (collatz m)).2+m%2)*(m+2^(d+1))
      rw [pow_add,pow_succ]
      change A*6^(m%2)*m ≤ 2^d*2*E ∧ 2^d*2*E ≤ A*6^(m%2)*(m+2^d*2)
      constructor
      · calc
          _ = A*(6^(m%2)*m) := by ring
          _ ≤ A*(2*collatz m) := Nat.mul_le_mul_left A slo
          _ = 2*(A*collatz m) := by ring
          _ ≤ 2*(2^d*E) := Nat.mul_le_mul_left 2 lo
          _ = _ := by ring
      · calc
          _ = 2*(2^d*E) := by ring
          _ ≤ 2*(A*(collatz m+2^d)) := Nat.mul_le_mul_left 2 hi
          _ = A*(2*(collatz m+2^d)) := by ring
          _ ≤ A*(6^(m%2)*(m+2*2^d)) := Nat.mul_le_mul_left A shi
          _ = _ := by ring

  have separate_scales {a b u v B : ℕ} (hab : a<b) (h : v+B<6*u) :
      6^a*(v+B)<6^b*u := by
    calc
      _ < 6^a*(6*u) := Nat.mul_lt_mul_of_pos_left h (pow_pos (by decide) _)
      _ = 6^(a+1)*u := by ring
      _ ≤ _ := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide) hab)


  have equal_odds_of_meeting {d m : ℕ} (hbig : 2^d ≤ m)
      (h : (profile d m).1=(profile d (m+1)).1) :
      (profile d m).2=(profile d (m+1)).2 := by
    obtain ⟨lo,hi⟩ := scaled_bounds d m
    obtain ⟨lo',hi'⟩ := scaled_bounds d (m+1)
    have hm : 0 < m := (Nat.two_pow_pos d).trans_le hbig
    rw [← h] at lo' hi'
    rcases lt_trichotomy (profile d m).2 (profile d (m+1)).2 with ha|he|hb
    · exact ((lo'.trans hi).not_gt (separate_scales ha (by omega))).elim
    · exact he
    · exact ((lo.trans hi').not_gt (separate_scales hb (by omega))).elim
  have after_meeting {f : ℕ → ℕ} {a b : ℕ} {j t : ℕ}
      (h : f^[j] a = f^[j] b) (ht : j ≤ t) : f^[t] a = f^[t] b := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le' ht
    simp only [Function.iterate_add_apply,h]

  have shell_membership {d m : ℕ} (hl : 2^d ≤ m) (hh : m < 2^(d+1)) :
      m ∈ GaoSet ↔ profile d m = profile d (m+1) := by
    have hm : 0 < m := (Nat.two_pow_pos d).trans_le hl
    have hg : Nat.log 2 m = d := (Nat.log_eq_iff (Or.inr ⟨by decide,hm.ne'⟩)).2 ⟨hl,hh⟩
    constructor
    · rintro ⟨_,j,_,hj,h⟩
      rw [hg] at hj
      have e : (profile d m).1=(profile d (m+1)).1 := by
        simpa only [endpoint] using after_meeting h hj
      exact Prod.ext e (equal_odds_of_meeting hl e)
    · intro h
      have hd : 0 < d := by
        by_contra! hd
        have hz : d=0 := by omega
        rw [hz,pzero,pzero] at h
        exact (Nat.lt_succ_self m).ne (congrArg Prod.fst h)
      refine ⟨hm,d,hd,hg.ge,?_⟩
      simpa only [endpoint] using congrArg Prod.fst h

  have translate_iff (d r q : ℕ) :
      profile d (2^d*q+r) = profile d (2^d*q+r+1) ↔ profile d r=profile d (r+1) := by
    change profile d (2^d*q+r) = profile d (2^d*q+(r+1)) ↔ _
    simp only [prefix_lift,Prod.mk.injEq]
    constructor
    · rintro ⟨e,o⟩
      rw [o] at e
      exact Prod.ext (Nat.add_left_cancel e) o
    · intro h
      simp [h]


  have residue_iff {d r : ℕ} (hr : r < 2^d) :
      2^d+r ∈ GaoSet ↔ profile d r=profile d (r+1) := by
    have h : 2^(d+1) = 2^d+2^d := by ring
    rw [shell_membership (Nat.le_add_right _ _) (by omega : 2^d+r < 2^(d+1))]
    simpa only [mul_one] using translate_iff d r 1
  exact residue_iff hr₀

/-- An exact split of each dyadic shell gives necessary and sufficient
finite counting conditions for natural density one on all prefixes. -/
theorem density_of_shell_counts (a b : ℕ → ℕ)
    (split : ∀ d : ℕ, ((Ico (2^d) (2^(d+1))).filter fun m ↦ m ∉ GaoSet).card = a d+b d) :
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (a d:ℝ) < ε*(2:ℝ)^d) ∧
     (∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (b d:ℝ) < ε*(2:ℝ)^d)) ↔
        type_of% @OMA.S_oeis_a400983.main := by
  let badShell := fun d : ℕ ↦ (Ico (2^d) (2^(d+1))).filter fun m ↦ m ∉ GaoSet
  have shell_count : ∀ d, (badShell d).card = a d+b d := split
  let before := fun N : ℕ ↦ ((Ico 1 N).filter fun m ↦ m ∉ GaoSet).card
  let good := fun N : ℕ ↦ (GaoSet ∩ Set.Icc 1 N).ncard
  let RarePrefix := ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (before (N+1):ℝ) < ε*N
  let rareA := ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (a d:ℝ) < ε*(2:ℝ)^d
  let rareB := ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (b d:ℝ) < ε*(2:ℝ)^d
  have before_mono : Monotone before := by
    intro n m h
    apply card_le_card
    intro x hx
    obtain ⟨hi,hx⟩ := mem_filter.mp hx
    obtain ⟨lo,high⟩ := mem_Ico.mp hi
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,high.trans_le h⟩,hx⟩

  have partition_prefix (N : ℕ) : good N+before (N+1)=N := by
    let U := Ico 1 (N+1)
    have eq : GaoSet ∩ Set.Icc 1 N = ↑(U.filter fun m ↦ m ∈ GaoSet) := by
      ext m
      simp only [Set.mem_inter_iff,Set.mem_Icc,Finset.mem_coe,mem_filter,U,mem_Ico]
      constructor
      · rintro ⟨hg,hl,hh⟩
        exact ⟨⟨hl,by omega⟩,hg⟩
      · rintro ⟨⟨hl,hh⟩,hg⟩
        exact ⟨hg,hl,by omega⟩
    have part := card_filter_add_card_filter_not (s:=U) (fun m ↦ m ∈ GaoSet)
    simpa only [good,eq,Set.ncard_coe_finset,before,U,Nat.card_Ico,Nat.add_sub_cancel]
      using part

  have before_succ (d : ℕ) :
      before (2^(d+1)) = before (2^d)+(badShell d).card := by
    have h₁ : 1 ≤ 2^d := Nat.two_pow_pos _
    have h₂ : (2:ℕ)^d ≤ 2^(d+1) := Nat.pow_le_pow_right (by decide) (by omega)
    let A := (Ico 1 (2^d)).filter fun m ↦ m ∉ GaoSet
    have dj : Disjoint A (badShell d) := by
      apply disjoint_left.mpr
      intro m ha hb
      exact ((mem_Ico.mp (mem_filter.mp ha).1).2).not_ge ((mem_Ico.mp (mem_filter.mp hb).1).1)
    unfold before
    rw [← Finset.Ico_union_Ico_eq_Ico h₁ h₂,filter_union]
    exact card_union_of_disjoint dj

  have distance (N : ℕ) (hn : 0 < N) :
      dist ((good N:ℝ)/N) 1 = (before (N+1):ℝ)/N := by
    have h : (good N:ℝ)+before (N+1)=N := by exact_mod_cast partition_prefix N
    have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
    have e : (good N:ℝ)/N + (before (N+1):ℝ)/N = 1 := by
      rw [← add_div,h,div_self hn'.ne']
    have b : 0 ≤ (before (N+1):ℝ)/N := by positivity
    rw [Real.dist_eq,abs_of_nonpos (by linarith : (good N:ℝ)/N-1 ≤ 0)]
    linarith

  have density_iff : (type_of% @OMA.S_oeis_a400983.main) ↔ RarePrefix := by
    constructor
    · intro h ε he
      filter_upwards [Metric.tendsto_nhds.mp h ε he,eventually_ge_atTop 1] with n h hn
      change dist ((good n:ℝ)/n) 1 < ε at h
      rw [distance n hn] at h
      exact (div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp h
    · intro h
      apply Metric.tendsto_nhds.mpr
      intro ε he
      filter_upwards [h ε he,eventually_ge_atTop 1] with n h hn
      change dist ((good n:ℝ)/n) 1 < ε
      rw [distance n hn]
      exact (div_lt_iff₀ (Nat.cast_pos.mpr hn)).mpr h
  have sum_shells {η : ℝ} (hη : 0 ≤ η) {D : ℕ}
      (h : ∀ d, D ≤ d → ((badShell d).card : ℝ) ≤ η*(2:ℝ)^d)
      {d : ℕ} (hd : D ≤ d) :
      (before (2^d):ℝ) ≤ before (2^D)+η*(2:ℝ)^d := by
    induction d, hd using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (mul_nonneg hη (by positivity))
    | succ d hd ih =>
      rw [before_succ,Nat.cast_add,pow_succ]
      linarith [h d hd]

  have rare_of_shells (h₁ : rareA) (h₂ : rareB) : RarePrefix := by
    intro ε he
    obtain ⟨D,hs⟩ : ∃ D : ℕ, ∀ d, D ≤ d → ((badShell d).card:ℝ) ≤ (ε/4)*(2:ℝ)^d := by
      apply eventually_atTop.mp
      filter_upwards [h₁ (ε/8) (by positivity),h₂ (ε/8) (by positivity)] with d ha hb
      rw [shell_count,Nat.cast_add]
      linarith
    obtain ⟨K,hK⟩ := exists_nat_gt (2*(before (2^D):ℝ)/ε)
    filter_upwards [eventually_ge_atTop (max K (2^D))] with n hn
    let d := Nat.log 2 n
    have hDn : 2^D ≤ n := (le_max_right _ _).trans hn
    have hn' : 0 < n := (Nat.two_pow_pos D).trans_le hDn
    have hd : D ≤ d := Nat.le_log_of_pow_le (by decide) hDn
    have lower : 2^d ≤ n := Nat.pow_log_le_self 2 hn'.ne'
    have upper : n < 2^(d+1) := Nat.lt_pow_succ_log_self (by decide) n
    have inc : (before (n+1):ℝ) ≤ before (2^(d+1)) := by exact_mod_cast before_mono upper
    have acc := sum_shells (show 0 ≤ ε/4 by positivity) hs (d:=d+1) (by omega)
    have ld : (2:ℝ)^d ≤ n := by exact_mod_cast lower
    have sa : (ε/4)*(2:ℝ)^(d+1) ≤ (ε/4)*(2*n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [pow_succ]; linarith
    have hk : (K:ℝ) ≤ n := by exact_mod_cast (le_max_left K (2^D)).trans hn
    have fixed := (div_lt_iff₀ he).mp (hK.trans_le hk)
    nlinarith only [inc,acc,sa,fixed]

  have sufficient : rareA → rareB → type_of% @OMA.S_oeis_a400983.main := by
    intro ha hb
    exact density_iff.mpr (rare_of_shells ha hb)

  have shell_necessary (h : RarePrefix) (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ d : ℕ in atTop, ((badShell d).card : ℝ) < ε*(2:ℝ)^d := by
    obtain ⟨D,hD⟩ := eventually_atTop.mp (h (ε/2) (by positivity))
    filter_upwards [eventually_ge_atTop D] with d hd
    have hpow : D ≤ 2^(d+1) := hd.trans (by have h : d+1 < 2^(d+1) := Nat.lt_two_pow_self; omega)
    have acc := hD (2^(d+1)) hpow
    have incl : (badShell d).card ≤ before (2^(d+1)+1) := by
      apply card_le_card
      intro m hm
      obtain ⟨hi,hm⟩ := mem_filter.mp hm
      obtain ⟨lo,hi⟩ := mem_Ico.mp hi
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(Nat.two_pow_pos d).trans_le lo,by omega⟩,hm⟩
    have incl' : ((badShell d).card:ℝ) ≤ before (2^(d+1)+1) := by exact_mod_cast incl
    calc
      _ < (ε/2)*((2^(d+1):ℕ):ℝ) := incl'.trans_lt acc
      _ = _ := by push_cast; ring

  have necessity (h : type_of% @OMA.S_oeis_a400983.main) : rareA ∧ rareB := by
    have rare := density_iff.mp h
    constructor <;> intro ε he <;> filter_upwards [shell_necessary rare ε he] with d hd <;>
      rw [shell_count,Nat.cast_add] at hd <;> linarith only [hd,
        Nat.cast_nonneg (α:=ℝ) (a d),Nat.cast_nonneg (α:=ℝ) (b d)]
  exact ⟨fun h ↦ sufficient h.1 h.2,necessity⟩

/-- The original conjecture is equivalent to the two finite residue conditions. -/
theorem criterion : (H1 ∧ H2) ↔ type_of% @OMA.S_oeis_a400983.main := by
  let profile := fun d m : ℕ ↦ (collatz^[d] m, ∑ i ∈ range d, collatz^[i] m % 2)
  have pzero : ∀ m,profile 0 m=(m,0) := by simp [profile]
  have psucc : ∀ d m,profile (d+1) m =
      ((profile d (collatz m)).1,(profile d (collatz m)).2+m%2) := by
    intro d m
    simp [profile,Finset.sum_range_succ',Function.iterate_succ_apply]
  have residue_iff {d r : ℕ} (hr : r < 2^d) :
      2^d+r ∈ GaoSet ↔ profile d r=profile d (r+1) := finite_shell_test profile pzero psucc d r hr
  let unequalOdds := fun d : ℕ ↦ (range (2^d)).filter fun r ↦ (profile d r).2 ≠ (profile d (r+1)).2
  let unequalOffsets := fun d : ℕ ↦ (range (2^d)).filter fun r ↦
    (profile d r).2=(profile d (r+1)).2 ∧ (profile d r).1 ≠ (profile d (r+1)).1
  let badResidues := fun d : ℕ ↦ (range (2^d)).filter fun r ↦ profile d r ≠ profile d (r+1)
  let badShell := fun d : ℕ ↦ (Ico (2^d) (2^(d+1))).filter fun m ↦ m ∉ GaoSet
  have split_residues (d : ℕ) :
      (badResidues d).card = (unequalOdds d).card+(unequalOffsets d).card := by
    have eq : badResidues d = unequalOdds d ∪ unequalOffsets d := by
      ext r
      simp only [badResidues,unequalOdds,unequalOffsets,mem_filter,mem_union,ne_eq,Prod.ext_iff]
      tauto
    have dj : Disjoint (unequalOdds d) (unequalOffsets d) := by
      apply Finset.disjoint_left.mpr
      intro r h₁ h₂
      exact (mem_filter.mp h₁).2 (mem_filter.mp h₂).2.1
    rw [eq,card_union_of_disjoint dj]

  have shell_image (d : ℕ) : badShell d = (badResidues d).image (2^d+·) := by
    ext m
    have ht : 2^(d+1) = 2^d+2^d := by ring
    simp only [badShell,badResidues,mem_filter,mem_Ico,mem_image,mem_range]
    constructor
    · rintro ⟨⟨hl,hh⟩,h⟩
      let r := m-2^d
      have hr : r < 2^d := by dsimp [r]; omega
      have he : 2^d+r=m := by dsimp [r]; omega
      exact ⟨r,⟨hr,fun eq ↦ h (he ▸ (residue_iff hr).2 eq)⟩,he⟩
    · rintro ⟨r,⟨hr,hn⟩,rfl⟩
      exact ⟨⟨by omega,by omega⟩,fun h ↦ hn ((residue_iff hr).1 h)⟩

  have shell_count (d : ℕ) :
      (badShell d).card = (unequalOdds d).card+(unequalOffsets d).card := by
    rw [shell_image,Finset.card_image_of_injective _ (fun _ _ he ↦ Nat.add_left_cancel he),split_residues]
  exact density_of_shell_counts (fun d ↦ (unequalOdds d).card) (fun d ↦ (unequalOffsets d).card) shell_count

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a400983.main :=
  fun h₁ h₂ ↦ criterion.mp ⟨h₁,h₂⟩

end OMA.R_oeis_a400983_R1
