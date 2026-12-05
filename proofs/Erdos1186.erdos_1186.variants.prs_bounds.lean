import FormalConjectures.ErdosProblems.«1186»
import Mathlib.Topology.Order.LiminfLimsup

/-!
Use the twelve-block coloring for the upper bound and bound the mixed
pairs for the lower bound, as in Theorems 4 and 5 of Parrilo, Robertson,
and Saracino, arXiv:math/0609532. At sizes 1096q every coarse block has
even width. The lower estimate retains the errors of order n.
-/

-- Credit: @dk8827 (original full Lean proof, merged in PR 3344).
-- The compressed positive semidefinite certificate uses the two invariant
-- subspaces of index reversal. The colouring and counting proofs are from
-- the original solution of the Parrilo–Robertson–Saracino bounds.

open Finset Filter Erdos1186
open scoped BigOperators Classical

namespace OMA.R_Erdos1186_erdos_1186_variants_prs_bounds_R1

/-- The finite count for the twelve-block coloring. -/
def H1 : Prop :=
  ∀ q : ℕ, 0 < q →
    let c := fun x : ℕ =>
      let b := (x - 1) / (2 * q)
      b < 28 || (34 ≤ b && b < 62) || (99 ≤ b && b < 158) ||
      (274 ≤ b && b < 390) || (449 ≤ b && b < 486) ||
      (514 ≤ b && b < 520)
    monoCount 3 (1096 * q) c ≤ 64116 * q ^ 2

/-- The mixed-pair inequality from the 128-block certificate. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (c : ℕ → Bool),
    let X := ((Icc 1 n ×ˢ Icc 1 n).filter
      (fun p => c p.1 ≠ c p.2 ∧ p.1 + 1 ≤ 2 * p.2 ∧ 2 * p.2 ≤ p.1 + n)).card
    (X : ℝ) ≤ (4469 / 16384 : ℝ) * (n : ℝ) ^ 2 + C * n

/-- Count ordered progressions by their three mixed pairs, and bound
oppositely colored endpoints of equal parity. -/
def H3 : Prop :=
  ∀ (n : ℕ) (c : ℕ → Bool),
    let X := ((Icc 1 n ×ˢ Icc 1 n).filter
      (fun p => c p.1 ≠ c p.2 ∧ p.1 + 1 ≤ 2 * p.2 ∧ 2 * p.2 ≤ p.1 + n)).card
    (n : ℝ) ^ 2 / 2 ≤
      2 * (monoCount 3 n c : ℝ) + n + X + ((n : ℝ) + 1) ^ 2 / 8

private theorem mono_le_sq (n k : ℕ) (c : ℕ → Bool) : monoCount k n c ≤ n ^ 2 := by
  unfold monoCount
  have h := card_filter_le (s := Icc 1 n ×ˢ Icc 1 n)
    (fun p : ℕ × ℕ => p.1 + (k - 1) * p.2 ≤ n ∧ ∀ i < k, c (p.1 + i * p.2) = c p.1)
  simpa only [card_product, Nat.card_Icc, Nat.add_sub_cancel, pow_two] using h

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → H3 → type_of% @Erdos1186.erdos_1186.variants.prs_bounds := by
  rintro upper ⟨C, hC, mixed⟩ decomp
  let F (n : ℕ) := (minMonoCount 3 n : ℝ) / (n : ℝ) ^ 2
  change (1675 : ℝ) / 32768 ≤ liminf F atTop ∧ liminf F atTop ≤ (117 : ℝ) / 2192
  have hF₀ : IsBoundedUnder (· ≥ ·) atTop F := isBoundedUnder_of_eventually_ge
    (a := 0) (Eventually.of_forall fun n => by dsimp only [F]; positivity)
  have hF₁ : IsBoundedUnder (· ≤ ·) atTop F := by
    apply isBoundedUnder_of_eventually_le (a := 1)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have h := (minMonoCount_le 3 n (fun _ => true)).trans (mono_le_sq n 3 (fun _ => true))
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    apply (div_le_iff₀ (sq_pos_of_pos hp)).2
    norm_num
    exact_mod_cast h
  constructor
  · apply le_of_forall_lt_imp_le_of_dense
    intro x hx
    apply le_liminf_of_le hF₁.isCoboundedUnder_ge
    let d := (1675 : ℝ) / 32768 - x
    have hd : 0 < d := sub_pos.2 hx
    obtain ⟨N, hnN⟩ := exists_nat_gt ((C + 2) / d)
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn₀ : 1 ≤ n := (le_max_right _ _).trans hn
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn₀
    have hnpos : (0 : ℝ) < n := zero_lt_one.trans_le hnr
    have hne : Set.Nonempty {m : ℕ | ∃ c : ℕ → Bool, monoCount 3 n c = m} :=
      ⟨_, ⟨fun _ => true, rfl⟩⟩
    obtain ⟨c, hc⟩ : ∃ c : ℕ → Bool, monoCount 3 n c = minMonoCount 3 n :=
      csInf_mem hne
    have h1 := mixed n c
    have h2 := decomp n c
    dsimp only at h1 h2
    rw [hc] at h2
    have herror : (n : ℝ) + ((n : ℝ) + 1) ^ 2 / 8 ≤ (n : ℝ) ^ 2 / 8 + 2 * n := by
      nlinarith only [hnr]
    have hD : C + 2 ≤ d * (n : ℝ) := by
      have h := (div_le_iff₀ hd).1 (hnN.le.trans
        (show (N : ℝ) ≤ n by exact_mod_cast ((le_max_left N 1).trans hn)))
      simpa only [mul_comm] using h
    have he := mul_le_mul_of_nonneg_right hD hnpos.le
    apply (le_div_iff₀ (sq_pos_of_pos hnpos)).2
    dsimp only [d] at he
    have hrem := mul_nonneg (sub_nonneg.2 hx.le) (sq_nonneg (n : ℝ))
    nlinarith only [h1, h2, herror, he, hrem]
  · apply liminf_le_of_frequently_le _ hF₀
    rw [frequently_atTop]
    intro N
    let q := max 1 N
    have hq : 0 < q := zero_lt_one.trans_le (le_max_left 1 N)
    refine ⟨1096 * q, ?_, ?_⟩
    · have h := le_max_right 1 N
      dsimp only [q]
      omega
    · let c := fun x : ℕ =>
        let b := (x - 1) / (2 * q)
        b < 28 || (34 ≤ b && b < 62) || (99 ≤ b && b < 158) ||
        (274 ≤ b && b < 390) || (449 ≤ b && b < 486) ||
        (514 ≤ b && b < 520)
      have h := (minMonoCount_le 3 (1096 * q) c).trans (upper q hq)
      have hn : (0 : ℝ) < ((1096 * q : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (by decide : 0 < 1096) hq
      apply (div_le_iff₀ (sq_pos_of_pos hn)).2
      push_cast
      have h' : (minMonoCount 3 (1096 * q) : ℝ) ≤ 64116 * (q : ℝ) ^ 2 := by exact_mod_cast h
      nlinarith only [h']

end OMA.R_Erdos1186_erdos_1186_variants_prs_bounds_R1

open Finset
open scoped BigOperators

namespace OMA.PRSColorCoefficients

def color (b : ℕ) : Bool :=
  b < 28 || (34 ≤ b && b < 62) || (99 ≤ b && b < 158) ||
  (274 ≤ b && b < 390) || (449 ≤ b && b < 486) ||
  (514 ≤ b && b < 520)

def same (i j m : ℕ) : Bool := (color i == color j) && (color i == color m)

def weight (i j : ℕ) : ℕ :=
  if j < i then 0 else if i = j then 1 else
  if (i + j) % 2 = 0 then 2 * (same i j ((i + j) / 2)).toNat
  else (same i j ((i + j) / 2)).toNat + (same i j ((i + j) / 2 + 1)).toNat

def row (i : ℕ) : ℕ := ((List.range 548).map (weight i)).sum

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem chunk_0 : ((List.range' 0 32).map row).sum = 4793 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem chunk_1 : ((List.range' 32 32).map row).sum = 2544 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem chunk_2 : ((List.range' 64 32).map row).sum = 7424 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem chunk_3 : ((List.range' 96 32).map row).sum = 5771 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem chunk_4 : ((List.range' 128 32).map row).sum = 3940 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem chunk_5 : ((List.range' 160 32).map row).sum = 6272 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem chunk_6 : ((List.range' 192 32).map row).sum = 4224 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem chunk_7 : ((List.range' 224 32).map row).sum = 2752 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem chunk_8 : ((List.range' 256 32).map row).sum = 5468 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem chunk_9 : ((List.range' 288 32).map row).sum = 7196 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem chunk_10 : ((List.range' 320 32).map row).sum = 3577 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem chunk_11 : ((List.range' 352 32).map row).sum = 1444 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem chunk_12 : ((List.range' 384 32).map row).sum = 2984 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem chunk_13 : ((List.range' 416 32).map row).sum = 1664 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem chunk_14 : ((List.range' 448 32).map row).sum = 1455 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem chunk_15 : ((List.range' 480 32).map row).sum = 1700 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem chunk_16 : ((List.range' 512 32).map row).sum = 892 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem chunk_17 : ((List.range' 544 4).map row).sum = 16 := by
  decide +kernel

private theorem sum_range_list (n : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ range n, f j) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp

theorem coefficient : (∑ p ∈ range 548 ×ˢ range 548, weight p.1 p.2) = 64116 := by
  rw [sum_product]
  simp only [sum_range_list _ (weight _)]
  change (∑ i ∈ range 548, row i) = _
  rw [sum_range_list]
  have hsplit : List.range 548 =
     List.range' 0 32 ++
     List.range' 32 32 ++
     List.range' 64 32 ++
     List.range' 96 32 ++
     List.range' 128 32 ++
     List.range' 160 32 ++
     List.range' 192 32 ++
     List.range' 224 32 ++
     List.range' 256 32 ++
     List.range' 288 32 ++
     List.range' 320 32 ++
     List.range' 352 32 ++
     List.range' 384 32 ++
     List.range' 416 32 ++
     List.range' 448 32 ++
     List.range' 480 32 ++
     List.range' 512 32 ++
     List.range' 544 4 := by decide +kernel
  rw [hsplit]
  simp only [List.map_append, List.sum_append, chunk_0, chunk_1, chunk_2, chunk_3, chunk_4, chunk_5, chunk_6, chunk_7, chunk_8, chunk_9, chunk_10, chunk_11, chunk_12, chunk_13, chunk_14, chunk_15, chunk_16, chunk_17]

end OMA.PRSColorCoefficients

namespace OMA.PRSBlockCount

def offsets (q : ℕ) : Finset (ℕ × ℕ) :=
  ((range (2 * q)) ×ˢ (range (2 * q))).filter (fun p => (p.1 + p.2) % 2 = 0)

theorem mem_offsets {q : ℕ} {p : ℕ × ℕ} :
    p ∈ offsets q ↔ p.1 < 2 * q ∧ p.2 < 2 * q ∧ (p.1 + p.2) % 2 = 0 := by
  simp only [offsets, mem_filter, mem_product, mem_range, and_assoc]

theorem offsets_bound (q : ℕ) : (offsets q).card ≤ 2 * q ^ 2 := by
  let T := range 2 ×ˢ (range q ×ˢ range q)
  have hc : T.card = 2 * q ^ 2 := by simp [T, card_product, pow_two]
  rw [← hc]
  apply card_le_card_of_injOn (fun x : ℕ × ℕ => (x.1 % 2, x.1 / 2, x.2 / 2))
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb, hpar⟩ := mem_offsets.1 hab
    change a < 2 * q at ha
    change b < 2 * q at hb
    change (a % 2, a / 2, b / 2) ∈ T
    have haq : a / 2 < q := by omega
    have hbq : b / 2 < q := by omega
    exact mem_product.2 ⟨mem_range.2 (Nat.mod_lt _ (by decide)),
      mem_product.2 ⟨mem_range.2 haq, mem_range.2 hbq⟩⟩
  · rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
    obtain ⟨ha, hb, hpab⟩ := mem_offsets.1 hab
    obtain ⟨hc, hd, hpcd⟩ := mem_offsets.1 hcd
    have hm := congrArg Prod.fst h
    have hq₁ := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h
    have hq₂ := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) h
    apply Prod.ext <;> dsimp only at hm hq₁ hq₂ ⊢ <;> omega

private theorem half_bound (q : ℕ) (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ × ℕ)
    (hsub : S ⊆ offsets q) (himage : S.image f ⊆ offsets q)
    (hinj : Set.InjOn f S) (hdis : Disjoint S (S.image f)) : S.card ≤ q ^ 2 := by
  have h := (card_le_card (union_subset hsub himage)).trans (offsets_bound q)
  rw [card_union_of_disjoint hdis, card_image_of_injOn hinj] at h
  omega

theorem diagonal_bound (q : ℕ) :
    ((offsets q).filter fun p => p.1 < p.2).card ≤ q ^ 2 := by
  classical
  apply half_bound q _ Prod.swap (filter_subset _ _)
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
    obtain ⟨h₁, h₂, h₃⟩ := mem_offsets.1 (mem_filter.1 hp).1
    exact mem_offsets.2 ⟨h₂, h₁, by rwa [add_comm]⟩
  · exact Prod.swap_injective.injOn
  · apply disjoint_left.2
    intro x hx hy
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
    exact (not_lt_of_gt (mem_filter.1 hp).2) (mem_filter.1 hx).2

private def reflect (q : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  (2 * q - 1 - x.1, 2 * q - 1 - x.2)

private theorem reflect_mem (q : ℕ) {x : ℕ × ℕ} (hx : x ∈ offsets q) :
    reflect q x ∈ offsets q := by
  obtain ⟨h₁, h₂, hp⟩ := mem_offsets.1 hx
  apply mem_offsets.2
  dsimp only [reflect]
  exact ⟨by omega, by omega, by omega⟩

private theorem reflect_inj (q : ℕ) : Set.InjOn (reflect q) (offsets q : Set (ℕ × ℕ)) := by
  intro x hx y hy he
  obtain ⟨h₁, h₂, hp⟩ := mem_offsets.1 hx
  obtain ⟨h₃, h₄, hp'⟩ := mem_offsets.1 hy
  have ha := congrArg Prod.fst he
  have hb := congrArg Prod.snd he
  apply Prod.ext <;> dsimp only [reflect] at ha hb <;> omega

theorem lower_offsets_bound (q : ℕ) :
    ((offsets q).filter fun p => p.1 + p.2 < 2 * q).card ≤ q ^ 2 := by
  classical
  apply half_bound q _ (reflect q) (filter_subset _ _)
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
    exact reflect_mem q (mem_filter.1 hp).1
  · exact (reflect_inj q).mono (fun p hp => (mem_filter.1 hp).1)
  · apply disjoint_left.2
    intro x hx hy
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
    have hlo := (mem_filter.1 hp).2
    have hhi := (mem_filter.1 hx).2
    obtain ⟨hp₁, hp₂, hpar⟩ := mem_offsets.1 (mem_filter.1 hp).1
    dsimp only [reflect] at hhi
    omega

theorem upper_offsets_bound (q : ℕ) :
    ((offsets q).filter fun p => 2 * q ≤ p.1 + p.2).card ≤ q ^ 2 := by
  classical
  apply half_bound q _ (reflect q) (filter_subset _ _)
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
    exact reflect_mem q (mem_filter.1 hp).1
  · exact (reflect_inj q).mono (fun p hp => (mem_filter.1 hp).1)
  · apply disjoint_left.2
    intro x hx hy
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
    have hlo := (mem_filter.1 hp).2
    have hhi := (mem_filter.1 hx).2
    obtain ⟨hp₁, hp₂, hpar⟩ := mem_offsets.1 (mem_filter.1 hp).1
    dsimp only [reflect] at hhi
    omega

end OMA.PRSBlockCount

namespace OMA.PRSUpper

open PRSColorCoefficients PRSBlockCount

private def allowed (q i j : ℕ) : Finset (ℕ × ℕ) :=
  if j < i then ∅ else if i = j then (offsets q).filter (fun p => p.1 < p.2)
  else if (i + j) % 2 = 0 then
    if same i j ((i + j) / 2) then offsets q else ∅
  else
    (if same i j ((i + j) / 2) then (offsets q).filter (fun p => p.1 + p.2 < 2*q) else ∅) ∪
    (if same i j ((i + j) / 2 + 1) then (offsets q).filter (fun p => 2*q ≤ p.1 + p.2) else ∅)

private theorem allowed_bound (q i j : ℕ) : (allowed q i j).card ≤ weight i j * q ^ 2 := by
  by_cases hji : j < i
  · simp [allowed, weight, hji]
  by_cases hij : i = j
  · simpa only [allowed, weight, if_neg hji, if_pos hij, one_mul] using diagonal_bound q
  by_cases hmod : (i + j) % 2 = 0
  · simp only [allowed, weight, if_neg hji, if_neg hij, if_pos hmod]
    cases hb : same i j ((i + j) / 2)
    · simp
    · simpa [hb] using offsets_bound q
  · simp only [allowed, weight, if_neg hji, if_neg hij, if_neg hmod]
    refine (card_union_le _ _).trans ?_
    rw [add_mul]
    apply Nat.add_le_add
    · cases hb : same i j ((i + j) / 2)
      · simp
      · simpa [hb] using lower_offsets_bound q
    · cases hb : same i j ((i + j) / 2 + 1)
      · simp
      · simpa [hb] using upper_offsets_bound q

private theorem midpoint (q x y z : ℕ) (hq : 0 < q) (hz : 2*z = x+y) :
    let L := 2*q
    let i := x/L
    let j := y/L
    z/L = (i+j)/2 +
      (if (i+j)%2 = 1 ∧ L ≤ x%L+y%L then 1 else 0) := by
  dsimp only
  let L := 2*q
  let i := x/L
  let j := y/L
  let m := (i+j)/2
  let r := (i+j)%2
  let s := x%L
  let t := y%L
  have hL : 0 < L := by omega
  change z/L = m + (if r = 1 ∧ L ≤ s+t then 1 else 0)
  have hs : s < L := Nat.mod_lt _ hL
  have ht : t < L := Nat.mod_lt _ hL
  have hx : s+L*i = x := Nat.mod_add_div _ _
  have hy : t+L*j = y := Nat.mod_add_div _ _
  have hij : i+j = 2*m+r := by omega
  have he : L*i+L*j = 2*(L*m)+L*r := by
    calc
      _ = L*(i+j) := by ring
      _ = _ := by rw [hij]; ring
  have he' : z = (L*r+s+t)/2 + L*m := by omega
  rw [he', Nat.add_mul_div_left _ _ hL, add_comm]
  congr 1
  by_cases hr : r = 0
  · simp only [hr, zero_ne_one, false_and, if_false, mul_zero, zero_add]
    exact Nat.div_eq_of_lt (by omega)
  · have hr₁ : r = 1 := by omega
    rw [hr₁, mul_one]
    by_cases hlo : s+t < L
    · simp only [true_and, not_le.2 hlo, if_false]
      exact Nat.div_eq_of_lt (by omega)
    · simp only [true_and, le_of_not_gt hlo, if_true]
      apply (Nat.div_eq_iff hL).2
      simp only [one_mul]
      omega

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4000 in
theorem upper (q : ℕ) (hq : 0 < q) :
    let c := fun x : ℕ =>
      let b := (x - 1) / (2 * q)
      b < 28 || (34 ≤ b && b < 62) || (99 ≤ b && b < 158) ||
      (274 ≤ b && b < 390) || (449 ≤ b && b < 486) ||
      (514 ≤ b && b < 520)
    Erdos1186.monoCount 3 (1096 * q) c ≤ 64116 * q ^ 2 := by
  let L := 2*q
  let n := 1096*q
  have hL : 0 < L := by omega
  have hn : n = 548*L := by dsimp only [n, L]; ring
  let c (x : ℕ) := color ((x-1)/L)
  let (p : ℕ × ℕ) : Decidable (∀ i < 3, c (p.1+i*p.2) = c p.1) :=
    Nat.decidableBallLT 3 (fun i _ => c (p.1+i*p.2) = c p.1)
  let A := ((Icc 1 n ×ˢ Icc 1 n).filter fun p : ℕ × ℕ =>
    p.1 + (3 - 1) * p.2 ≤ n ∧ ∀ i < 3, c (p.1+i*p.2) = c p.1)
  change A.card ≤ _
  let x (p : ℕ × ℕ) := p.1 - 1
  let y (p : ℕ × ℕ) := p.1 + 2*p.2 - 1
  let z (p : ℕ × ℕ) := p.1 + p.2 - 1
  let key (p : ℕ × ℕ) := (x p / L, y p / L)
  let fine (p : ℕ × ℕ) := (x p % L, y p % L)
  have facts (p : ℕ × ℕ) (hp : p ∈ A) :
      1 ≤ p.1 ∧ 1 ≤ p.2 ∧ x p < y p ∧ y p < n ∧
      y p = x p + 2*p.2 ∧ 2*z p = x p + y p ∧
      c (p.1 + p.2) = c p.1 ∧ c (p.1+2*p.2) = c p.1 := by
    obtain ⟨hp', hlast, hcol⟩ := mem_filter.1 hp
    obtain ⟨h₁, h₂⟩ := mem_product.1 hp'
    have ha := (mem_Icc.1 h₁).1
    have hd := (mem_Icc.1 h₂).1
    have hA := hcol 1 (by decide)
    have hB := hcol 2 (by decide)
    change p.1 + 2 * p.2 ≤ n at hlast
    simp only [one_mul] at hA
    constructor
    · exact ha
    constructor
    · exact hd
    dsimp only [x, y, z]
    exact ⟨by omega, by omega, by omega, by omega, hA, hB⟩
  generalize hblocks : 548 = blocks
  have hnb : n = blocks * L := hn.trans (congrArg (fun b => b * L) hblocks)
  let T := range blocks ×ˢ range blocks
  have hmap (p : ℕ × ℕ) (hp : p ∈ A) : key p ∈ T := by
    have h := facts p hp
    have hxy : x p < y p := h.2.2.1
    have hyn : y p < blocks * L := hnb ▸ h.2.2.2.1
    change (x p / L, y p / L) ∈ T
    have hiy : y p / L < blocks := (Nat.div_lt_iff_lt_mul hL).2 hyn
    have hix : x p / L < blocks := (Nat.div_lt_iff_lt_mul hL).2 (hxy.trans hyn)
    exact mem_product.2 ⟨mem_range.2 hix, mem_range.2 hiy⟩
  have hfiber (k : ℕ × ℕ) : (A.filter (fun p => key p = k)).card ≤ weight k.1 k.2 * q ^ 2 := by
    refine (card_le_card_of_injOn fine ?_ ?_).trans (allowed_bound q k.1 k.2)
    · intro p hp
      obtain ⟨hpA, hpk⟩ := mem_filter.1 hp
      obtain ⟨ha, hd, hxy, hyn, hy, hz, hc₁, hc₂⟩ := facts p hpA
      have hki : x p / L = k.1 := congrArg Prod.fst hpk
      have hkj : y p / L = k.2 := congrArg Prod.snd hpk
      have hkij : k.1 ≤ k.2 := by simpa only [hki, hkj] using (Nat.div_le_div_right hxy.le : x p / L ≤ y p / L)
      have hxmod : x p % L + L*k.1 = x p := by rw [← hki]; exact Nat.mod_add_div _ _
      have hymod : y p % L + L*k.2 = y p := by rw [← hkj]; exact Nat.mod_add_div _ _
      have ht : fine p ∈ offsets q := by
        apply mem_offsets.2
        exact ⟨Nat.mod_lt _ hL, Nat.mod_lt _ hL, by
          change (x p % L + y p % L) % 2 = 0
          have h₁ : (L*k.1) % 2 = 0 := by dsimp only [L]; rw [mul_assoc]; simp
          have h₂ : (L*k.2) % 2 = 0 := by dsimp only [L]; rw [mul_assoc]; simp
          omega⟩
      have hmid := midpoint q (x p) (y p) (z p) hq hz
      dsimp only at hmid
      change z p / L = (x p/L+y p/L)/2 +
        (if (x p/L+y p/L)%2=1 ∧ L ≤ x p%L+y p%L then 1 else 0) at hmid
      rw [hki, hkj] at hmid
      change color (z p / L) = color (x p / L) at hc₁
      change color (y p / L) = color (x p / L) at hc₂
      rw [hki, hmid] at hc₁
      rw [hki, hkj] at hc₂
      have hsame (m : ℕ) (hm : color m = color k.1) : same k.1 k.2 m = true := by
        simp [same, hc₂, hm]
      unfold allowed
      rw [if_neg (not_lt_of_ge hkij)]
      by_cases hdiag : k.1 = k.2
      · rw [if_pos hdiag]
        refine mem_filter.2 ⟨ht, ?_⟩
        change x p % L < y p % L
        rw [hdiag] at hxmod
        omega
      rw [if_neg hdiag]
      by_cases heven : (k.1 + k.2) % 2 = 0
      · rw [if_pos heven]
        have hc : color ((k.1+k.2)/2) = color k.1 := by simpa [heven] using hc₁
        rw [hsame _ hc, if_pos rfl]
        exact ht
      · rw [if_neg heven]
        have hodd : (k.1+k.2)%2 = 1 := by omega
        by_cases hlo : x p % L + y p % L < L
        · have hc : color ((k.1+k.2)/2) = color k.1 := by
            simpa [hodd, not_le.2 hlo] using hc₁
          apply mem_union_left
          rw [hsame _ hc, if_pos rfl]
          exact mem_filter.2 ⟨ht, hlo⟩
        · have hc : color ((k.1+k.2)/2+1) = color k.1 := by
            simpa [hodd, le_of_not_gt hlo] using hc₁
          apply mem_union_right
          rw [hsame _ hc, if_pos rfl]
          exact mem_filter.2 ⟨ht, le_of_not_gt hlo⟩
    · intro p hp r hr h
      obtain ⟨hpA, hpK⟩ := mem_filter.1 hp
      obtain ⟨hrA, hrK⟩ := mem_filter.1 hr
      have hkey := hpK.trans hrK.symm
      have hs := congrArg Prod.fst h
      have ht := congrArg Prod.snd h
      have hi := congrArg Prod.fst hkey
      have hj := congrArg Prod.snd hkey
      have hex : x p = x r := by
        change x p % L = x r % L at hs
        change x p / L = x r / L at hi
        rw [← Nat.mod_add_div (x p) L, ← Nat.mod_add_div (x r) L, hs, hi]
      have hey : y p = y r := by
        change y p % L = y r % L at ht
        change y p / L = y r / L at hj
        rw [← Nat.mod_add_div (y p) L, ← Nat.mod_add_div (y r) L, ht, hj]
      obtain ⟨hpa, hpd, _, _, hYp, _, _, _⟩ := facts p hpA
      obtain ⟨hra, hrd, _, _, hYr, _, _, _⟩ := facts r hrA
      apply Prod.ext
      · dsimp only [x] at hex
        omega
      · omega
  calc
    A.card = ∑ k ∈ T, (A.filter (fun p => key p = k)).card := card_eq_sum_card_fiberwise (f := key) (s := A) (t := T) (fun _ hp => hmap _ hp)
    _ ≤ ∑ k ∈ T, weight k.1 k.2 * q ^ 2 := sum_le_sum (fun k _ => hfiber k)
    _ = (∑ k ∈ T, weight k.1 k.2) * q ^ 2 := (sum_mul ..).symm
    _ = _ := by rw [show T = range 548 ×ˢ range 548 by simp only [T, ← hblocks], coefficient]

end OMA.PRSUpper

open Finset
open scoped BigOperators

namespace OMA.PRSOrderedProgressions

private theorem rectangular_opposites (P : Finset ℕ) (c : ℕ → Bool) :
    ((((P ×ˢ P).filter fun p : ℕ × ℕ => c p.1 ≠ c p.2).card : ℝ)) ≤ (P.card : ℝ)^2/2 := by
  let R := P.filter fun x => c x = true
  let B := P.filter fun x => c x = false
  have hd : Disjoint R B := by
    apply disjoint_left.2
    intro x hx hr
    have h₁ := (mem_filter.1 hx).2
    have h₂ := (mem_filter.1 hr).2
    simp [h₁] at h₂
  have hP : R ∪ B = P := by
    ext x
    simp only [mem_union, R, B, mem_filter]
    cases c x <;> simp
  have hsum : R.card + B.card = P.card := by rw [← card_union_of_disjoint hd, hP]
  have hsumr : (R.card : ℝ) + B.card = P.card := by exact_mod_cast hsum
  have hset : ((P ×ˢ P).filter fun p : ℕ × ℕ => c p.1 ≠ c p.2) =
      (R ×ˢ B) ∪ (B ×ˢ R) := by
    ext p
    rcases p with ⟨a,b⟩
    simp only [mem_filter, mem_product, R, B, mem_union]
    cases c a <;> cases c b <;> simp
  rw [hset]
  have hu := card_union_le (R ×ˢ B) (B ×ˢ R)
  rw [card_product, card_product] at hu
  have hur : (↑((R ×ˢ B) ∪ (B ×ˢ R)).card : ℝ) ≤
      (R.card : ℝ) * B.card + (B.card : ℝ) * R.card := by exact_mod_cast hu
  rw [← hsumr]
  nlinarith only [hur, sq_nonneg ((R.card : ℝ) - B.card)]

private theorem parity_bound (n e : ℕ) :
    ((Icc 1 n).filter fun a : ℕ => a % 2 = e).card ≤ (n+1)/2 := by
  rw [← card_range ((n+1)/2)]
  apply card_le_card_of_injOn (fun a : ℕ => (a-1)/2)
  · intro a ha
    have ha' := mem_Icc.1 (mem_filter.1 ha).1
    change (a-1)/2 ∈ range ((n+1)/2)
    exact mem_range.2 (by omega)
  · intro a ha b hb he
    obtain ⟨ha', hpa⟩ := mem_filter.1 ha
    obtain ⟨hb', hpb⟩ := mem_filter.1 hb
    have ha'' := (mem_Icc.1 ha').1
    have hb'' := (mem_Icc.1 hb').1
    change (a-1)/2 = (b-1)/2 at he
    omega

set_option maxHeartbeats 1600000 in
theorem mixed_decomposition (n : ℕ) (c : ℕ → Bool) :
    let X := ((Icc 1 n ×ˢ Icc 1 n).filter
      (fun p => c p.1 ≠ c p.2 ∧ p.1 + 1 ≤ 2 * p.2 ∧ 2 * p.2 ≤ p.1 + n)).card
    (n : ℝ) ^ 2 / 2 ≤
      2 * (Erdos1186.monoCount 3 n c : ℝ) + n + X + ((n : ℝ) + 1) ^ 2 / 8 := by
  classical
  let P := Icc 1 n
  let E := P.filter fun a : ℕ => a % 2 = 0
  let O := P.filter fun a : ℕ => a % 2 = 1
  let T := (P ×ˢ P).filter fun p : ℕ × ℕ => (p.1 + p.2) % 2 = 0
  let md (p : ℕ × ℕ) := (p.1 + p.2)/2
  let M := T.filter fun p => c p.1 = c (md p) ∧ c (md p) = c p.2
  let XY := T.filter fun p => c p.1 ≠ c (md p)
  let YZ := T.filter fun p => c (md p) ≠ c p.2
  let XZ := T.filter fun p => c p.1 ≠ c p.2
  let X := (P ×ˢ P).filter
    (fun p : ℕ × ℕ => c p.1 ≠ c p.2 ∧ p.1 + 1 ≤ 2 * p.2 ∧ 2 * p.2 ≤ p.1 + n)
  change _ ≤ 2 * (Erdos1186.monoCount 3 n c : ℝ) + n + (X.card : ℝ) + _
  have hP : P.card = n := by simp [P, Nat.card_Icc]
  have hsplit : E ∪ O = P := by
    ext a
    simp only [E, O, mem_union, mem_filter, ← and_or_left]
    exact and_iff_left_of_imp (fun _ => by omega)
  have hdis : Disjoint E O := by
    apply disjoint_left.2
    intro a ha hb
    have h₁ := (mem_filter.1 ha).2
    have h₂ := (mem_filter.1 hb).2
    omega
  have hEO : E.card + O.card = n := by rw [← card_union_of_disjoint hdis, hsplit, hP]
  have hEOr : (E.card : ℝ) + O.card = n := by exact_mod_cast hEO
  have hT : T = (E ×ˢ E) ∪ (O ×ˢ O) := by
    ext p
    simp only [T, E, O, mem_filter, mem_product, mem_union]
    constructor
    · rintro ⟨⟨h1,h2⟩,h⟩
      by_cases hp : p.1 % 2 = 0
      · exact Or.inl ⟨⟨h1,hp⟩, h2, by omega⟩
      · exact Or.inr ⟨⟨h1,by omega⟩, h2, by omega⟩
    · rintro (⟨⟨h1,hp⟩,h2,hq⟩ | ⟨⟨h1,hp⟩,h2,hq⟩)
      all_goals exact ⟨⟨h1,h2⟩, by omega⟩
  have hTcard : T.card = E.card * E.card + O.card * O.card := by
    rw [hT, card_union_of_disjoint, card_product, card_product]
    apply disjoint_left.2
    intro p hp hq
    exact disjoint_left.1 hdis (mem_product.1 hp).1 (mem_product.1 hq).1
  have hTcardr : (T.card : ℝ) = (E.card : ℝ)^2 + (O.card : ℝ)^2 := by
    exact_mod_cast (by simpa only [pow_two] using hTcard)
  have hlow : (n : ℝ)^2 ≤ 2 * (T.card : ℝ) := by
    rw [← hEOr, hTcardr]
    nlinarith only [sq_nonneg ((E.card : ℝ) - O.card)]
  have hs (p : ℕ × ℕ) (hp : p ∈ T) :
      p.1 ∈ P ∧ p.2 ∈ P ∧ 2 * md p = p.1 + p.2 := by
    obtain ⟨h₁,h₂⟩ := mem_product.1 (mem_filter.1 hp).1
    have hp' := (mem_filter.1 hp).2
    exact ⟨h₁,h₂,by dsimp only [md]; omega⟩
  have hmixedXY : XY.card ≤ X.card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1, md p))
    · intro p hp
      obtain ⟨h₁,h₂,hEq⟩ := hs p (mem_filter.1 hp).1
      have hb := mem_Icc.1 h₁
      have hc := mem_Icc.1 h₂
      change (p.1, md p) ∈ X
      have hm : md p ∈ P := mem_Icc.2 ⟨by omega, by omega⟩
      have hleft : p.1 + 1 ≤ 2 * md p := by omega
      have hright : 2 * md p ≤ p.1 + n := by omega
      exact mem_filter.2 ⟨mem_product.2 ⟨h₁, hm⟩, (mem_filter.1 hp).2, hleft, hright⟩
    · intro p hp q hq he
      change (p.1, md p) = (q.1, md q) at he
      have he₁ : p.1 = q.1 := (Prod.mk.inj he).1
      have he₂ : md p = md q := (Prod.mk.inj he).2
      have h₁ := (hs p (mem_filter.1 hp).1).2.2
      have h₂ := (hs q (mem_filter.1 hq).1).2.2
      exact Prod.ext he₁ (by omega)
  have hswapT (p : ℕ × ℕ) (hp : p ∈ T) : p.swap ∈ T := by
    obtain ⟨h₁,h₂⟩ := mem_product.1 (mem_filter.1 hp).1
    have h₃ := (mem_filter.1 hp).2
    exact mem_filter.2 ⟨mem_product.2 ⟨h₂,h₁⟩, by simpa [add_comm] using h₃⟩
  have hswapm (p : ℕ × ℕ) : md p.swap = md p := by simp [md, add_comm]
  have hmixedYZ : YZ.card ≤ X.card := by
    apply le_trans _ hmixedXY
    apply card_le_card_of_injOn Prod.swap _ Prod.swap_injective.injOn
    intro p hp
    refine mem_filter.2 ⟨hswapT p (mem_filter.1 hp).1, ?_⟩
    rw [hswapm]
    exact (mem_filter.1 hp).2.symm
  have hpar (G : Finset ℕ) (e : ℕ) (hG : G = P.filter (fun x => x % 2 = e)) :
      (G.card : ℝ) ≤ ((n : ℝ)+1)/2 := by
    rw [hG]
    have h := parity_bound n e
    have hn := Nat.div_mul_le_self (n+1) 2
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    exact_mod_cast (Nat.mul_le_mul_right 2 h).trans hn
  have he := hpar E 0 rfl
  have ho := hpar O 1 rfl
  have hXZ : (XZ.card : ℝ) ≤ ((n : ℝ)+1)^2/4 := by
    let re (G : Finset ℕ) := (G ×ˢ G).filter fun p : ℕ × ℕ => c p.1 ≠ c p.2
    have hset : XZ = re E ∪ re O := by
      change T.filter _ = _
      rw [hT, filter_union]
    have hc := card_union_le (re E) (re O)
    rw [← hset] at hc
    have hcr : (XZ.card : ℝ) ≤ (re E).card + (re O).card := by exact_mod_cast hc
    have hse : (E.card : ℝ)^2 ≤ (((n : ℝ)+1)/2)^2 := pow_le_pow_left₀ (by positivity) he _
    have hso : (O.card : ℝ)^2 ≤ (((n : ℝ)+1)/2)^2 := pow_le_pow_left₀ (by positivity) ho _
    linarith only [hcr, rectangular_opposites E c, rectangular_opposites O c, hse, hso]
  let D := M.filter fun p => p.1 = p.2
  let L := M.filter fun p => p.1 < p.2
  let U := M.filter fun p => p.2 < p.1
  have hDLU : M ⊆ (D ∪ L) ∪ U := by
    intro p hp
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hp,h⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hp,h⟩))
    · exact mem_union_right _ (mem_filter.2 ⟨hp,h⟩)
  have hD : D.card ≤ n := by
    rw [← hP]
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (hs p (mem_filter.1 (mem_filter.1 hp).1).1).1
    · intro p hp q hq he
      have h₁ := (mem_filter.1 hp).2
      have h₂ := (mem_filter.1 hq).2
      exact Prod.ext he (by omega)
  have hswapM (p : ℕ × ℕ) (hp : p ∈ M) : p.swap ∈ M := by
    have h := (mem_filter.1 hp).2
    refine mem_filter.2 ⟨hswapT p (mem_filter.1 hp).1, ?_⟩
    rw [hswapm]
    exact ⟨h.2.symm,h.1.symm⟩
  have hU : U.card ≤ L.card := by
    apply card_le_card_of_injOn Prod.swap _ Prod.swap_injective.injOn
    intro p hp
    exact mem_filter.2 ⟨hswapM p (mem_filter.1 hp).1, (mem_filter.1 hp).2⟩
  have hL : L.card ≤ Erdos1186.monoCount 3 n c := by
    unfold Erdos1186.monoCount
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1, (p.2 - p.1)/2))
    · intro p hp
      obtain ⟨hpM, hpLt⟩ := mem_filter.1 hp
      obtain ⟨hpT, hcp, hcq⟩ := mem_filter.1 hpM
      obtain ⟨ha, hb, hmid⟩ := hs p hpT
      have ha' := mem_Icc.1 ha
      have hb' := mem_Icc.1 hb
      let d := (p.2-p.1)/2
      have hde : p.1+2*d = p.2 := by dsimp only [d]; omega
      have hdh : p.1+d = md p := by omega
      have hd : d ∈ P := mem_Icc.2 ⟨by omega, by omega⟩
      have hlast : p.1 + (3 - 1) * d ≤ n := by omega
      refine mem_filter.2 ⟨mem_product.2 ⟨ha,hd⟩, hlast, ?_⟩
      intro i hi
      change c (p.1+i*d) = c p.1
      interval_cases i
      · simp
      · rw [one_mul, hdh]
        exact hcp.symm
      · rw [hde]
        exact (hcp.trans hcq).symm
    · intro p hp q hq he
      change (p.1, (p.2-p.1)/2) = (q.1, (q.2-q.1)/2) at he
      have h₁ : p.1 = q.1 := (Prod.mk.inj he).1
      have h₂ : (p.2-p.1)/2 = (q.2-q.1)/2 := (Prod.mk.inj he).2
      have h₃ := (mem_filter.1 hp).2
      have h₄ := (mem_filter.1 hq).2
      have h₅ := (hs p (mem_filter.1 (mem_filter.1 hp).1).1).2.2
      have h₆ := (hs q (mem_filter.1 (mem_filter.1 hq).1).1).2.2
      exact Prod.ext h₁ (by omega)
  have hM : M.card ≤ 2 * Erdos1186.monoCount 3 n c + n := by
    have h₁ := card_le_card hDLU
    have h₂ := card_union_le D L
    have h₃ := card_union_le (D ∪ L) U
    omega
  have hidentity : 2 * M.card + XY.card + YZ.card + XZ.card = 2 * T.card := by
    rw [card_eq_sum_ones T]
    simp only [M, XY, YZ, XZ, card_filter, mul_sum, ← sum_add_distrib, mul_one]
    apply sum_congr rfl
    intro p _
    cases c p.1 <;> cases c (md p) <;> cases c p.2 <;> decide
  have hidenr : 2 * (M.card : ℝ) + XY.card + YZ.card + XZ.card = 2 * T.card := by
    exact_mod_cast hidentity
  have hMr : (M.card : ℝ) ≤ 2 * (Erdos1186.monoCount 3 n c : ℝ) + n := by exact_mod_cast hM
  have hXYr : (XY.card : ℝ) ≤ X.card := by exact_mod_cast hmixedXY
  have hYZr : (YZ.card : ℝ) ≤ X.card := by exact_mod_cast hmixedYZ
  linarith only [hidenr, hMr, hXYr, hYZr, hXZ, hlow]

end OMA.PRSOrderedProgressions

open Finset
open scoped BigOperators

namespace OMA.PRSBoxBound

private def count (n : ℕ) (c : ℕ → Bool) : ℕ :=
  ((Icc 1 n ×ˢ Icc 1 n).filter
    (fun p => c p.1 ≠ c p.2 ∧ p.1 + 1 ≤ 2 * p.2 ∧ 2 * p.2 ≤ p.1 + n)).card

private theorem count_mono {n m : ℕ} (hn : n ≤ m) (c : ℕ → Bool) :
    count n c ≤ count m c := by
  apply card_le_card
  intro p hp
  obtain ⟨ht, hdiff, hlo, hhi⟩ := mem_filter.1 hp
  obtain ⟨hp₁, hp₂⟩ := mem_product.1 ht
  rw [mem_Icc] at hp₁ hp₂
  exact mem_filter.2 ⟨mem_product.2 ⟨mem_Icc.2 ⟨hp₁.1, hp₁.2.trans hn⟩,
    mem_Icc.2 ⟨hp₂.1, hp₂.2.trans hn⟩⟩, hdiff, hlo,
    hhi.trans (Nat.add_le_add_left hn _)⟩

private theorem count_cells_nat :
    (∑ i : Fin 128, ∑ j : Fin 128,
      if j.val ≤ 2*i.val ∧ 2*i.val < j.val+128 then 1 else 0 : ℕ) = 8192 := by
  have he (i : Fin 128) : (∑ j : Fin 128, if j.val ≤ 2*i.val ∧ 2*i.val < j.val+128
      then 1 else 0 : ℕ) +
      (∑ j : Fin 128, if j.val ≤ 2*((i+64 : Fin 128).val) ∧
        2*((i+64 : Fin 128).val) < j.val+128 then 1 else 0 : ℕ) = 128 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ : Fin 128, (1 : ℕ) := by
        apply sum_congr rfl
        intro j _
        have hi := i.isLt
        have hj := j.isLt
        have hval : (i + 64 : Fin 128).val = (i.val+64)%128 := rfl
        rw [hval]
        by_cases h : i.val < 64
        · rw [Nat.mod_eq_of_lt (by omega : i.val + 64 < 128)]
          split_ifs <;> omega
        · rw [Nat.mod_eq_sub_mod (by omega : 128 ≤ i.val + 64),
            Nat.mod_eq_of_lt (by omega : i.val + 64 - 128 < 128)]
          split_ifs <;> omega
      _ = 128 := by simp
  let f (i : Fin 128) := ∑ j : Fin 128,
    if j.val ≤ 2*i.val ∧ 2*i.val < j.val+128 then (1 : ℕ) else 0
  have hperm : (∑ i, f (i+64)) = ∑ i, f i := by
    exact Fintype.sum_equiv (Equiv.addRight (64 : Fin 128)) (fun i => f (i+64)) f (fun _ => rfl)
  have h := calc
    (∑ i, f i) + (∑ i, f i) = (∑ i, f i) + (∑ i, f (i+64)) := by rw [hperm]
    _ = ∑ i, (f i + f (i+64)) := (sum_add_distrib ..).symm
    _ = ∑ _ : Fin 128, (128 : ℕ) := sum_congr rfl (fun i _ => he i)
    _ = 16384 := by simp
  change (∑ i, f i) = 8192
  omega

set_option maxHeartbeats 1300000 in
theorem all_sizes
    (boxes : ∀ (q : ℕ) (c : ℕ → Bool), 0 < q →
      ∃ x : Fin 128 → ℝ, (∀ i, |x i| ≤ 2*(q : ℝ)) ∧
      (count (256*q) c : ℝ) ≤
        32*(2*(q : ℝ))^2 + ∑ i, ∑ j,
          if j.val ≤ 2*i.val ∧ 2*i.val < j.val+128
          then ((2*(q : ℝ))^2 - x i*x j)/2 else 0)
    (quad : ∀ (Q : ℝ) (x : Fin 128 → ℝ), 0 ≤ Q → (∀ i, |x i| ≤ Q) →
      -682*Q^2 ≤ ∑ i, ∑ j,
        if j.val ≤ 2*i.val ∧ 2*i.val < j.val+128 then x i*x j else 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (c : ℕ → Bool),
    (count n c : ℝ) ≤ (4469 / 16384 : ℝ) * (n : ℝ) ^ 2 + C * n := by
  refine ⟨18000, by norm_num, ?_⟩
  intro n c
  by_cases hn : n = 0
  · subst n
    simp [count]
  let q := (n+255)/256
  let m := 256*q
  have hq : 0 < q := by dsimp only [q]; omega
  have hnm : n ≤ m := by dsimp only [q,m]; omega
  have hmn : m ≤ n + 255 := by dsimp only [q,m]; omega
  obtain ⟨x, hx, hb⟩ := boxes q c hq
  let Q := 2*(q : ℝ)
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hquad := quad Q x hQ hx
  change (count m c : ℝ) ≤ 32*Q^2 + ∑ i : Fin 128, ∑ j : Fin 128,
    if j.val ≤ 2*i.val ∧ 2*i.val < j.val+128 then (Q^2-x i*x j)/2 else 0 at hb
  have hsum : (∑ i : Fin 128, ∑ j : Fin 128,
      if j.val ≤ 2*i.val ∧ 2*i.val < j.val+128 then (1 : ℝ) else 0) = 8192 := by
    exact_mod_cast count_cells_nat
  have he (i j : Fin 128) : (if j.val ≤ 2*i.val ∧ 2*i.val < j.val+128
      then (Q^2-x i*x j)/2 else 0) =
      (Q^2/2)*(if j.val ≤ 2*i.val ∧ 2*i.val < j.val+128 then 1 else 0) -
      (1/2 : ℝ)*(if j.val ≤ 2*i.val ∧ 2*i.val < j.val+128 then x i*x j else 0) := by
    split_ifs <;> ring
  simp only [he, sum_sub_distrib, ← mul_sum, hsum] at hb
  have hbound : (count m c : ℝ) ≤ 4469*Q^2 := by linarith only [hb,hquad]
  have hmQ : (m : ℝ) = 128*Q := by dsimp only [m,Q]; push_cast; ring
  have hc : (count n c : ℝ) ≤ count m c := by exact_mod_cast count_mono hnm c
  have hmr : (m : ℝ) ≤ (n : ℝ)+255 := by exact_mod_cast hmn
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hsq : (m : ℝ)^2 ≤ ((n : ℝ)+255)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hmr 2
  have herror : (4469 / 16384 : ℝ)*((n : ℝ)+255)^2 ≤
      (4469 / 16384 : ℝ)*(n : ℝ)^2 + 18000*n := by nlinarith only [hnr]
  calc
    (count n c : ℝ) ≤ (count m c : ℝ) := hc
    _ ≤ 4469*Q^2 := hbound
    _ = (4469/16384 : ℝ)*(m : ℝ)^2 := by rw [hmQ]; ring
    _ ≤ (4469/16384 : ℝ)*((n : ℝ)+255)^2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ ≤ _ := herror

end OMA.PRSBoxBound

open Finset
open scoped BigOperators

namespace OMA.PRSTriangular

def below (q : ℕ) : Finset (ℕ × ℕ) :=
  ((range (2*q) ×ˢ range (2*q)).filter (fun p => 2*p.2 < p.1))

def above (q : ℕ) : Finset (ℕ × ℕ) :=
  ((range (2*q) ×ˢ range (2*q)).filter (fun p => p.1 + 2*q ≤ 2*p.2))

private def key (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 % 2 = 0 then (p.2, p.1 / 2) else (p.1 / 2, p.2)

private theorem key_facts {q : ℕ} {p : ℕ × ℕ} (hp : p ∈ below q) :
    (key p).1 < q ∧ (key p).2 < q ∧
    ((key p).1 < (key p).2 ↔ p.1 % 2 = 0) := by
  obtain ⟨hp', hp₀⟩ := mem_filter.1 hp
  obtain ⟨h₁,h₂⟩ := mem_product.1 hp'
  have h₁' := mem_range.1 h₁
  have h₂' := mem_range.1 h₂
  unfold key
  by_cases h : p.1 % 2 = 0
  · rw [if_pos h]
    change p.2 < q ∧ p.1 / 2 < q ∧ (p.2 < p.1 / 2 ↔ p.1 % 2 = 0)
    omega
  · rw [if_neg h]
    change p.1 / 2 < q ∧ p.2 < q ∧ (p.1 / 2 < p.2 ↔ p.1 % 2 = 0)
    omega

theorem below_card (q : ℕ) : (below q).card ≤ q^2 := by
  have hT : (range q ×ˢ range q).card = q^2 := by simp [pow_two]
  rw [← hT]
  apply card_le_card_of_injOn key
  · intro p hp
    obtain ⟨h₁,h₂,_⟩ := key_facts hp
    exact mem_product.2 ⟨mem_range.2 h₁, mem_range.2 h₂⟩
  · intro p hp r hr he
    have hpar : p.1 % 2 = 0 ↔ r.1 % 2 = 0 := by
      rw [← (key_facts hp).2.2, ← (key_facts hr).2.2, he]
    by_cases h : p.1 % 2 = 0
    · have h' := hpar.1 h
      simp only [key, if_pos h, if_pos h', Prod.mk.injEq] at he
      exact Prod.ext (by omega) he.1
    · have h' : r.1 % 2 ≠ 0 := fun e => h (hpar.2 e)
      simp only [key, if_neg h, if_neg h', Prod.mk.injEq] at he
      exact Prod.ext (by omega) he.2

private def reflect (q : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (2*q-1-p.1, 2*q-1-p.2)

theorem above_card (q : ℕ) : (above q).card ≤ q^2 := by
  refine (card_le_card_of_injOn (reflect q) ?_ ?_).trans (below_card q)
  · intro p hp
    obtain ⟨h, hs⟩ := mem_filter.1 hp
    obtain ⟨h₁,h₂⟩ := mem_product.1 h
    have he₁ := mem_range.1 h₁
    have he₂ := mem_range.1 h₂
    change p.1 + 2*q ≤ 2*p.2 at hs
    unfold reflect
    have h₁' : 2*q-1-p.1 < 2*q := by omega
    have h₂' : 2*q-1-p.2 < 2*q := by omega
    have h₃' : 2*(2*q-1-p.2) < 2*q-1-p.1 := by omega
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 h₁', mem_range.2 h₂'⟩, h₃'⟩
  · intro p hp r hr he
    obtain ⟨hp₁,hp₂⟩ := mem_product.1 (mem_filter.1 hp).1
    obtain ⟨hr₁,hr₂⟩ := mem_product.1 (mem_filter.1 hr).1
    have hp₁' := mem_range.1 hp₁
    have hp₂' := mem_range.1 hp₂
    have hr₁' := mem_range.1 hr₁
    have hr₂' := mem_range.1 hr₂
    have he₁ : 2*q-1-p.1 = 2*q-1-r.1 := congrArg Prod.fst he
    have he₂ : 2*q-1-p.2 = 2*q-1-r.2 := congrArg Prod.snd he
    exact Prod.ext (by omega) (by omega)

end OMA.PRSTriangular

namespace OMA.PRSBoxGeometry

open PRSTriangular

private def directed (i j : Fin 128) : Prop :=
  j.val ≤ 2*i.val ∧ 2*i.val < j.val+128

private def boundary (k : Fin 128 × Fin 128) : Prop :=
  k.1.val = 2*k.2.val + 1 ∨ 2*k.2.val = k.1.val + 128

private instance (k : Fin 128 × Fin 128) : Decidable (boundary k) := by
  unfold boundary
  infer_instance

set_option maxRecDepth 10000 in
private theorem boundary_card :
    ((univ : Finset (Fin 128 × Fin 128)).filter boundary).card ≤ 128 := by
  classical
  calc
    _ ≤ (univ : Finset (Fin 128)).card := by
      apply card_le_card_of_injOn (fun k : Fin 128 × Fin 128 => k.2)
      · intro k hk
        exact mem_univ k.2
      · intro k hk l hl h
        have hk' : boundary k := (mem_filter.1 hk).2
        have hl' : boundary l := (mem_filter.1 hl).2
        unfold boundary at hk' hl'
        have hk₁ := k.1.isLt
        have hl₁ := l.1.isLt
        have he : k.2.val = l.2.val := congrArg Fin.val h
        apply Prod.ext _ h
        apply Fin.ext
        rcases hk' with hk' | hk' <;> rcases hl' with hl' | hl' <;> omega
    _ = 128 := by simp

private theorem quot_geometry (q i j r s : ℕ) (hq : 0 < q)
    (hr : r < 2*q) (hs : s < 2*q)
    (hlo : i*(2*q)+r ≤ 2*(j*(2*q)+s))
    (hhi : 2*(j*(2*q)+s) < i*(2*q)+r+128*(2*q)) :
    (i ≤ 2*j ∧ 2*j < i+128) ∨
      (i = 2*j+1 ∧ r+2*q ≤ 2*s) ∨
      (2*j = i+128 ∧ 2*s < r) := by
  let Q := 2*q
  have hQ : 0 < Q := by omega
  have hmul : 2*(j*Q+s) = (2*j)*Q+2*s := by ring
  change i*Q+r ≤ 2*(j*Q+s) at hlo
  change 2*(j*Q+s) < i*Q+r+128*Q at hhi
  rw [hmul] at hlo hhi
  by_cases low : 2*j < i
  · have hli : i ≤ 2*j+1 := by
      by_contra! hn
      have hm : (2*j+2)*Q ≤ i*Q := Nat.mul_le_mul_right Q (by omega)
      rw [add_mul] at hm
      omega
    have he : i = 2*j+1 := by omega
    rw [he, add_mul, one_mul] at hlo
    exact Or.inr (Or.inl ⟨he, by omega⟩)
  by_cases high : i+128 ≤ 2*j
  · have hji : 2*j ≤ i+128 := by
      by_contra! hn
      have hm : (i+128+1)*Q ≤ (2*j)*Q := Nat.mul_le_mul_right Q (by omega)
      simp only [add_mul, one_mul] at hm
      omega
    have he : 2*j = i+128 := by omega
    rw [he, add_mul] at hhi
    exact Or.inr (Or.inr ⟨he, by omega⟩)
  exact Or.inl ⟨by omega, by omega⟩

private theorem imbalance (P : Finset ℕ) (c : ℕ → Bool) :
    let R := P.filter fun x => c x = true
    let B := P.filter fun x => c x = false
    R.card + B.card = P.card := by
  dsimp only
  simp [← card_filter_add_card_filter_not (s := P) (p := fun x => c x = true)]

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8000 in
theorem box_geometry (q : ℕ) (c : ℕ → Bool) (hq : 0 < q) :
    let X := ((Icc 1 (256*q) ×ˢ Icc 1 (256*q)).filter
      (fun p => c p.1 ≠ c p.2 ∧ p.1 + 1 ≤ 2*p.2 ∧ 2*p.2 ≤ p.1+256*q)).card
    ∃ x : Fin 128 → ℝ, (∀ i, |x i| ≤ 2*(q : ℝ)) ∧
    (X : ℝ) ≤ 32 * (2*(q : ℝ))^2 + ∑ i, ∑ j,
      if j.val ≤ 2*i.val ∧ 2*i.val < j.val+128 then ((2*(q : ℝ))^2-x i*x j)/2 else 0 := by
  classical
  dsimp only
  let Q := 2*q
  let N := 256*q
  have hQ : 0 < Q := by omega
  have hN : N = 128*Q := by omega
  let X : Finset (ℕ × ℕ) := (Icc 1 N ×ˢ Icc 1 N).filter
      (fun p => c p.1 ≠ c p.2 ∧ p.1 + 1 ≤ 2*p.2 ∧ 2*p.2 ≤ p.1+N)
  let key (p : ℕ × ℕ) : Fin 128 × Fin 128 :=
    (⟨((p.1-1)/Q)%128, Nat.mod_lt _ (by decide)⟩,
      ⟨((p.2-1)/Q)%128, Nat.mod_lt _ (by decide)⟩)
  let fine (p : ℕ × ℕ) : ℕ × ℕ := ((p.1-1)%Q, (p.2-1)%Q)
  let fiber (k : Fin 128 × Fin 128) := X.filter (fun p => key p = k)
  let R (i : Fin 128) := (range Q).filter (fun r => c (i.val*Q+r+1) = true)
  let B (i : Fin 128) := (range Q).filter (fun r => c (i.val*Q+r+1) = false)
  let C (k : Fin 128 × Fin 128) := (R k.1 ×ˢ B k.2) ∪ (B k.1 ×ˢ R k.2)
  let x (i : Fin 128) : ℝ := (R i).card - (B i).card
  have hsum (i : Fin 128) : (R i).card + (B i).card = Q := by
    simpa [R,B] using imbalance (range Q) (fun r => c (i.val*Q+r+1))
  have hsumr (i : Fin 128) : ((R i).card : ℝ) + (B i).card = Q := by exact_mod_cast hsum i
  have hQr : (Q : ℝ) = 2*(q : ℝ) := by exact_mod_cast rfl
  have hx (i : Fin 128) : |x i| ≤ (Q : ℝ) := by
    have ha : 0 ≤ ((R i).card : ℝ) := by positivity
    have hb : 0 ≤ ((B i).card : ℝ) := by positivity
    change |((R i).card : ℝ) - (B i).card| ≤ _
    rw [abs_le]
    constructor <;> linarith only [hsumr i, ha, hb]
  refine ⟨x, fun i => hQr ▸ hx i, ?_⟩
  change (X.card : ℝ) ≤ 32*(2*(q : ℝ))^2 + _
  have facts (k : Fin 128 × Fin 128) (p : ℕ × ℕ) (hp : p ∈ fiber k) :
      p.1 = k.1.val*Q+(fine p).1+1 ∧ p.2 = k.2.val*Q+(fine p).2+1 ∧
      (fine p).1 < Q ∧ (fine p).2 < Q ∧ fine p ∈ C k ∧
      (directed k.2 k.1 ∨
        (k.1.val = 2*k.2.val+1 ∧ fine p ∈ above q) ∨
        (2*k.2.val = k.1.val+128 ∧ fine p ∈ below q)) := by
    obtain ⟨hpX,hpk⟩ := mem_filter.1 hp
    obtain ⟨hpI, hpC, hpL, hpH⟩ := mem_filter.1 hpX
    obtain ⟨hp₁,hp₂⟩ := mem_product.1 hpI
    have hp₁' := mem_Icc.1 hp₁
    have hp₂' := mem_Icc.1 hp₂
    have h₁ : (p.1-1)/Q < 128 := (Nat.div_lt_iff_lt_mul hQ).2 (by omega)
    have h₂ : (p.2-1)/Q < 128 := (Nat.div_lt_iff_lt_mul hQ).2 (by omega)
    have hkey₁ : ((p.1-1)/Q)%128 = k.1.val := congrArg (fun k => k.1.val) hpk
    have hkey₂ : ((p.2-1)/Q)%128 = k.2.val := congrArg (fun k => k.2.val) hpk
    rw [Nat.mod_eq_of_lt h₁] at hkey₁
    rw [Nat.mod_eq_of_lt h₂] at hkey₂
    have hr : (fine p).1 < Q := Nat.mod_lt _ hQ
    have hs : (fine p).2 < Q := Nat.mod_lt _ hQ
    have h₃ : (fine p).1 + Q*k.1.val = p.1-1 := by rw [← hkey₁]; exact Nat.mod_add_div _ _
    have h₄ : (fine p).2 + Q*k.2.val = p.2-1 := by rw [← hkey₂]; exact Nat.mod_add_div _ _
    rw [mul_comm Q] at h₃ h₄
    have he₁ : p.1 = k.1.val*Q+(fine p).1+1 := by omega
    have he₂ : p.2 = k.2.val*Q+(fine p).2+1 := by omega
    refine ⟨he₁,he₂,hr,hs,?_,?_⟩
    · cases hcr : c p.1 <;> cases hcs : c p.2
      · exact (hpC (hcr.trans hcs.symm)).elim
      · exact mem_union_right _ (mem_product.2
            ⟨mem_filter.2 ⟨mem_range.2 hr, he₁ ▸ hcr⟩, mem_filter.2 ⟨mem_range.2 hs, he₂ ▸ hcs⟩⟩)
      · exact mem_union_left _ (mem_product.2
            ⟨mem_filter.2 ⟨mem_range.2 hr, he₁ ▸ hcr⟩, mem_filter.2 ⟨mem_range.2 hs, he₂ ▸ hcs⟩⟩)
      · exact (hpC (hcr.trans hcs.symm)).elim
    · change p.1 + 1 ≤ 2*p.2 at hpL
      change 2*p.2 ≤ p.1+N at hpH
      have hlo : k.1.val*Q+(fine p).1 ≤ 2*(k.2.val*Q+(fine p).2) := by omega
      have hhi : 2*(k.2.val*Q+(fine p).2) < k.1.val*Q+(fine p).1+128*Q := by omega
      rcases quot_geometry q k.1.val k.2.val (fine p).1 (fine p).2 hq hr hs hlo hhi with
        h | ⟨he,h⟩ | ⟨he,h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨he,mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 hr, mem_range.2 hs⟩,h⟩⟩)
      · exact Or.inr (Or.inr ⟨he,mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 hr, mem_range.2 hs⟩,h⟩⟩)
  have hinj (k : Fin 128 × Fin 128) : (fiber k : Set (ℕ × ℕ)).InjOn fine := by
    intro p hp r hr h
    have he₁ : (fine p).1 = (fine r).1 := congrArg Prod.fst h
    have he₂ : (fine p).2 = (fine r).2 := congrArg Prod.snd h
    have hp₁ := (facts k p hp).1
    have hp₂ := (facts k p hp).2.1
    have hr₁ := (facts k r hr).1
    have hr₂ := (facts k r hr).2.1
    exact Prod.ext (by omega) (by omega)
  let interior (k : Fin 128 × Fin 128) : ℝ :=
    if directed k.2 k.1 then ((Q : ℝ)^2-x k.1*x k.2)/2 else 0
  let border (k : Fin 128 × Fin 128) : ℝ :=
    if boundary k then (q : ℝ)^2 else 0
  have hcell (k : Fin 128 × Fin 128) : (fiber k).card ≤ interior k+border k := by
    have hb₀ : 0 ≤ border k := by unfold border; split_ifs <;> positivity
    by_cases hi : directed k.2 k.1
    · apply (le_add_of_nonneg_right hb₀).trans' 
      have hsub : (fiber k).card ≤ (C k).card :=
        card_le_card_of_injOn fine (fun p hp => (facts k p hp).2.2.2.2.1) (hinj k)
      have hcard : (C k).card ≤ (R k.1).card*(B k.2).card + (B k.1).card*(R k.2).card := by
        simpa only [C,card_product] using card_union_le (R k.1 ×ˢ B k.2) (B k.1 ×ˢ R k.2)
      have hreal : ((fiber k).card : ℝ) ≤
          (R k.1).card*(B k.2).card + (B k.1).card*(R k.2).card := by
        exact_mod_cast hsub.trans hcard
      unfold interior
      rw [if_pos hi]
      change _ ≤ ((Q : ℝ)^2 - (((R k.1).card : ℝ)-(B k.1).card) *
        (((R k.2).card : ℝ)-(B k.2).card))/2
      have hp := congrArg₂ (· * ·) (hsumr k.1) (hsumr k.2)
      nlinarith only [hreal,hp]
    · unfold interior border
      rw [if_neg hi,zero_add]
      by_cases he : k.1.val = 2*k.2.val+1
      · rw [if_pos (show boundary k from Or.inl he)]
        have hsub : (fiber k).card ≤ (above q).card := by
          apply card_le_card_of_injOn fine _ (hinj k)
          intro p hp
          rcases (facts k p hp).2.2.2.2.2 with h | h | h
          · exact (hi h).elim
          · exact h.2
          · omega
        exact_mod_cast hsub.trans (above_card q)
      · by_cases hf : 2*k.2.val = k.1.val+128
        · rw [if_pos (show boundary k from Or.inr hf)]
          have hsub : (fiber k).card ≤ (below q).card := by
            apply card_le_card_of_injOn fine _ (hinj k)
            intro p hp
            rcases (facts k p hp).2.2.2.2.2 with h | h | h
            · exact (hi h).elim
            · exact (he h.1).elim
            · exact h.2
          exact_mod_cast hsub.trans (below_card q)
        · rw [if_neg (show ¬boundary k from not_or.2 ⟨he,hf⟩)]
          have hempty : fiber k = ∅ := by
            apply eq_empty_iff_forall_notMem.2
            intro p hp
            rcases (facts k p hp).2.2.2.2.2 with h | h | h
            · exact hi h
            · exact he h.1
            · exact hf h.1
          simp [hempty]
  have hfibers : X.card = ∑ k, (fiber k).card := by
    exact card_eq_sum_card_fiberwise (f := key) (s := X) (t := univ) (fun _ _ => mem_univ _)
  have hreal : (X.card : ℝ) = ∑ k, ((fiber k).card : ℝ) := by exact_mod_cast hfibers
  have hborder : (∑ k, border k) ≤ 128*(q : ℝ)^2 := by
    have hc : (((univ : Finset (Fin 128 × Fin 128)).filter boundary).card : ℝ) ≤ 128 := by
      exact_mod_cast boundary_card
    unfold border
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have hinterior : (∑ k, interior k) = ∑ i : Fin 128, ∑ j : Fin 128,
      if j.val ≤ 2*i.val ∧ 2*i.val < j.val+128 then ((2*(q : ℝ))^2-x i*x j)/2 else 0 := by
    rw [Fintype.sum_prod_type, sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [interior, directed, hQr, mul_comm (x j) (x i)]
  calc
    (X.card : ℝ) = ∑ k, ((fiber k).card : ℝ) := hreal
    _ ≤ ∑ k, (interior k+border k) := sum_le_sum (fun k _ => hcell k)
    _ = (∑ k, border k) + ∑ k, interior k := by rw [sum_add_distrib, add_comm]
    _ ≤ _ := by rw [hinterior]; exact add_le_add (by nlinarith only [hborder]) le_rfl

end OMA.PRSBoxGeometry

open Finset
open scoped BigOperators

namespace OMA.PRSGram

private theorem nonnegative_of_entry_bound {m : ℕ} (R : Fin m → Fin m → ℝ)
    (B : ℝ) (hB : 0 ≤ B)
    (hd : ∀ i, (m : ℝ)*B ≤ R i i)
    (ho : ∀ i j, i ≠ j → |R i j| ≤ B)
    (x : Fin m → ℝ) :
    0 ≤ ∑ i, ∑ j, R i j * x i * x j := by
  have hentry (i j : Fin m) :
      (if i = j then (m : ℝ)*B * (x i ^ 2) else 0) -
          B * (x i ^ 2 + x j ^ 2) / 2 ≤ R i j * x i * x j := by
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      have h := mul_le_mul_of_nonneg_right (hd i) (sq_nonneg (x i))
      have hb := mul_nonneg hB (sq_nonneg (x i))
      linear_combination h + hb
    · rw [if_neg hij, zero_sub]
      have hm : -(B * |x i * x j|) ≤ R i j * (x i * x j) :=
        calc
          _ = -(B * |x i * x j|) := rfl
          _ ≤ -(|R i j| * |x i * x j|) :=
            neg_le_neg (mul_le_mul_of_nonneg_right (ho i j hij) (abs_nonneg _))
          _ = -|R i j * (x i * x j)| := by rw [abs_mul (R i j) (x i * x j)]
          _ ≤ _ := neg_abs_le _
      have hsq : 2 * |x i * x j| ≤ x i^2+x j^2 := by
        have h : |x i * x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
          apply abs_le.2
          constructor
          · linarith only [sq_nonneg (x i + x j)]
          · linarith only [sq_nonneg (x i - x j)]
        linarith only [h]
      have hb := mul_le_mul_of_nonneg_left hsq hB
      nlinarith only [hm, hb]
  have ha := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin m))) =>
    sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin m))) => hentry i j
  have hconst : ∑ i : Fin m, ∑ j : Fin m,
      B * (x i ^ 2 + x j ^ 2) / 2 =
      ∑ i : Fin m, (m : ℝ) * B * x i^2 := by
    have he (i j : Fin m) : B * (x i^2 + x j^2) / 2 =
        (B/2)*x i^2 + (B/2)*x j^2 := by ring
    simp_rw [he, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intros
    ring
  have hdiag : (∑ i : Fin m, ∑ j : Fin m,
      if i = j then (m : ℝ)*B*x i^2 else 0) =
      ∑ i : Fin m, (m : ℝ)*B*x i^2 := by simp
  have hzero : (∑ i : Fin m, ∑ j : Fin m,
      ((if i = j then (m : ℝ)*B * (x i ^ 2) else 0) -
          B * (x i ^ 2 + x j ^ 2) / 2)) = 0 := by
    simp only [sum_sub_distrib, hdiag, hconst, sub_self]
  rw [hzero] at ha
  exact ha

private theorem gram (m : ℕ) (g : Fin m → Fin m → ℝ) (x : Fin m → ℝ) :
    (∑ i, ∑ j, (∑ k, g i k * g j k) * x i * x j) =
      ∑ k, (∑ i, g i k * x i)^2 := by
  simp only [sum_mul]
  have he (i j k : Fin m) : g i k * g j k * x i * x j = (g i k*x i)*(g j k*x j) := by ring
  simp_rw [he]
  calc
    _ = ∑ i, ∑ k, ∑ j, (g i k*x i)*(g j k*x j) := by
      apply sum_congr rfl
      intro i _
      exact sum_comm
    _ = ∑ k, ∑ i, ∑ j, (g i k*x i)*(g j k*x j) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro k _
      rw [pow_two, sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]

theorem nonnegative {m : ℕ} (A g R : Fin m → Fin m → ℝ)
    (S B : ℝ) (hS : 0 < S) (hB : 0 ≤ B)
    (hd : ∀ i, (m : ℝ)*B ≤ R i i)
    (ho : ∀ i j, i ≠ j → |R i j| ≤ B)
    (hA : ∀ i j, S * A i j = (∑ k, g i k * g j k) + R i j)
    (x : Fin m → ℝ) :
    0 ≤ ∑ i, ∑ j, A i j * x i * x j := by
  apply nonneg_of_mul_nonneg_right _ hS
  have he (i j : Fin m) : S * (A i j * x i * x j) =
      (∑ k, g i k * g j k) * x i * x j + R i j * x i * x j := by
    calc
      _ = (S * A i j) * x i * x j := by ring
      _ = _ := by rw [hA, add_mul, add_mul]
  simp_rw [mul_sum, he, sum_add_distrib, gram]
  exact add_nonneg (sum_nonneg fun i _ => sq_nonneg _) (nonnegative_of_entry_bound R B hB hd ho x)

end OMA.PRSGram

namespace OMA.PRSReflection

open Finset

abbrev left {n : ℕ} (i : Fin n) : Fin (n + n) := i.castAdd n

abbrev rev {n : ℕ} (i : Fin n) : Fin (n + n) := (left i).rev

private theorem sum_halves {n : ℕ} (f : Fin (n + n) → ℝ) :
    ∑ i, f i = (∑ i : Fin n, f (left i)) + ∑ i : Fin n, f (rev i) := by
  rw [Fin.sum_univ_add]
  congr 1
  apply Fintype.sum_equiv Fin.revPerm
  intro i
  simp [rev, left, Fin.rev_castAdd]

theorem nonnegative {n : ℕ} (A : Fin (n + n) → Fin (n + n) → ℝ)
    (hdiag : ∀ i j, A (rev i) (rev j) = A (left i) (left j))
    (hcross : ∀ i j, A (rev i) (left j) = A (left i) (rev j))
    (hplus : ∀ y : Fin n → ℝ, 0 ≤ ∑ i, ∑ j,
      (A (left i) (left j) + A (left i) (rev j)) * y i * y j)
    (hminus : ∀ y : Fin n → ℝ, 0 ≤ ∑ i, ∑ j,
      (A (left i) (left j) - A (left i) (rev j)) * y i * y j)
    (x : Fin (n + n) → ℝ) : 0 ≤ ∑ i, ∑ j, A i j * x i * x j := by
  let u (i : Fin n) := x (left i) + x (rev i)
  let v (i : Fin n) := x (left i) - x (rev i)
  have h : 2 * (∑ i, ∑ j, A i j * x i * x j) =
      (∑ i, ∑ j, (A (left i) (left j) + A (left i) (rev j)) * u i * u j) +
       ∑ i, ∑ j, (A (left i) (left j) - A (left i) (rev j)) * v i * v j := by
    simp only [sum_halves (n := n), ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hdiag, hcross]
    dsimp [u, v]
    ring
  linarith only [hplus u, hminus v, h]

end OMA.PRSReflection

namespace OMA.PRSGramData

private def correction : List ℕ :=
  let half :=
    [27, 22, 14, 14, 13, 11, 5, 2, 9, 14, 20, 24, 26, 29, 28, 26,
     26, 26, 26, 25, 24, 23, 23, 21, 22, 21, 27, 30, 37, 41, 48, 50,
     54, 53, 53, 53, 53, 55, 59, 65, 70, 76, 79, 83, 84, 86, 84, 81,
     74, 69, 61, 53, 49, 50, 56, 61, 66, 65, 61, 51, 46, 46, 41, 37]
  half ++ half.reverse

def directed (i j : ℕ) : Bool :=
  decide (j ≤ 2*i ∧ 2*i < j + 128)

def entry (i j : ℕ) : ℤ :=
  4 * ((directed i j).toNat + (directed j i).toNat) +
    if i = j then ((correction[i]?.getD 0 : ℕ) : ℤ) else 0

private theorem correction_reflect :
    ∀ i : Fin 128, correction[i.rev.val]?.getD 0 = correction[i.val]?.getD 0 := by
  decide +kernel

private theorem entry_reflect (i j : Fin 128) :
    entry i.rev.val j.rev.val = entry i.val j.val := by
  have direction (a b : Fin 128) : directed a.rev.val b.rev.val = directed a.val b.val := by
    simp only [directed, Fin.val_rev, decide_eq_decide]
    omega
  have diagonal : i.rev.val = j.rev.val ↔ i.val = j.val := by
    simp only [Fin.val_rev]
    omega
  simp only [entry, direction, diagonal, correction_reflect]

def reversalBlock (positive : Bool) (i j : Fin 64) : ℤ :=
  entry i.val j.val + (if positive then entry i.val (127 - j.val)
    else -entry i.val (127 - j.val))

-- Lower-triangular integer factors, stored up to each diagonal entry.
private def evenFactor0 : List (List ℤ) := [
  [29550],
  [3384, 27144],
  [3384, 6946, 22103],
  [3384, 3262, 7505, 21675],
  [3384, 3262, 7505, 5609, 20331],
  [3384, 3262, 2981, 7176, 5670, 18937],
  [3384, 3262, 2981, 7176, 5670, 4509, 13722],
  [3384, 3262, 2981, 2562, 6943, 5876, 6178, 9476],
  [3384, 3262, 2981, 2562, 6943, 5876, 6178, 4386, 15670],
  [3384, 3262, 2981, 2562, 2025, 7348, 7726, 6067, 1971, 18767],
  [3384, 3262, 2981, 2562, 2025, 7348, 7726, 6067, 1971, 212,
   22409],
  [3384, 3262, 2981, 2562, 2025, 2068, 9461, 8210, 2667, 799,
   662, 24232],
  [3384, 3262, 2981, 2562, 2025, 2068, 9461, 8210, 2667, 799,
   662, -455, 25239],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 12961, 4210, 2101,
   1740, 538, 527, 26055],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 12961, 4210, 2101,
   1740, 538, 527, -1703, 25514],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 7164, 5203,
   4308, 3616, 3537, 2523, 2745, 25600]
]

private def evenFactor16 : List (List ℤ) := [
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 7164, 5203,
   4308, 3616, 3537, 2523, 2745, 278, 25598],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 5873,
   4863, 4281, 4188, 3437, 3739, 1454, 1438, 25830],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 5873,
   4863, 4281, 4188, 3437, 3739, 1454, 1438, 734, 25820],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   4913, 4456, 4358, 3856, 4195, 2390, 2364, 1654, 1607, 25570],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   4913, 4456, 4358, 3856, 4195, 2390, 2364, 1654, 1607, 1196,
   25047],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 4578, 4477, 4149, 4514, 3044, 3011, 2296, 2232, 1713,
   1667, 24552],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 4578, 4477, 4149, 4514, 3044, 3011, 2296, 2232, 1713,
   1667, 1204, 24522],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 4403, 4236, 4608, 3619, 3580, 2903, 2822, 2234,
   2174, 1633, 1554, 23448],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 4403, 4236, 4608, 3619, 3580, 2903, 2822, 2234,
   2174, 1633, 1554, 1133, 23948],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 4316, 4695, 4149, 4104, 3463, 3366, 2714,
   2642, 2028, 1931, 1408, 1312, 23267],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 4316, 4695, 4149, 4104, 3463, 3366, 2714,
   2642, 2028, 1931, 1408, 1312, 778, 26282],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 4439, 4555, 4506, 3966, 3855, 3197,
   3111, 2467, 2349, 1758, 1638, 1031, 882, 27560],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 4439, 4555, 4506, 3966, 3855, 3197,
   3111, 2467, 2349, 1758, 1638, 1031, 882, 412, 30568],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 520, 4975, 4921, 4486, 4361, 3697,
   3597, 2922, 2783, 2122, 1977, 1293, 1106, 509, 452, 31969],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 520, 4975, 4921, 4486, 4361, 3697,
   3597, 2922, 2783, 2122, 1977, 1293, 1106, 509, 452, -38,
   34598],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 520, 1069, 4964, 4704, 4572, 4030,
   3922, 3317, 3158, 2551, 2378, 1729, 1479, 865, 768, 266,
   246, 35349]
]

private def evenFactor32 : List (List ℤ) := [
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 520, 1069, 4964, 4704, 4572, 4030,
   3922, 3317, 3158, 2551, 2378, 1729, 1479, 865, 768, 266,
   246, 38, 36736],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 520, 1069, 1057, 4921, 4783, 4364,
   4247, 3711, 3533, 2981, 2778, 2165, 1853, 1221, 1084, 570,
   528, 271, 260, 36386],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 520, 1069, 1057, 4921, 4783, 4364,
   4247, 3711, 3533, 2981, 2778, 2165, 1853, 1221, 1084, 570,
   528, 271, 260, 20, 36386],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 520, 1069, 1057, 1050, 4893, 4608,
   4484, 4030, 3837, 3360, 3131, 2574, 2203, 1581, 1404, 902,
   834, 554, 533, 275, 274, 36412],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 520, 1069, 1057, 1050, 4893, 4608,
   4484, 4030, 3837, 3360, 3131, 2574, 2203, 1581, 1404, 902,
   834, 554, 533, 275, 274, 73, 36412],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 520, 1069, 1057, 1050, 1020, 4851,
   4721, 4349, 4141, 3739, 3484, 2983, 2553, 1942, 1725, 1234,
   1142, 838, 805, 529, 529, 295, 294, 37085],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 520, 1069, 1057, 1050, 1020, 4851,
   4721, 4349, 4141, 3739, 3484, 2983, 2553, 1942, 1725, 1234,
   1142, 838, 805, 529, 529, 295, 294, 56, 38409],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 520, 1069, 1057, 1050, 1020, 940,
   4908, 4609, 4388, 4059, 3783, 3339, 2857, 2269, 2015, 1546,
   1430, 1125, 1081, 807, 807, 561, 560, 301, 290, 40331],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 520, 1069, 1057, 1050, 1020, 940,
   4908, 4609, 4388, 4059, 3783, 3339, 2857, 2269, 2015, 1546,
   1430, 1125, 1081, 807, 807, 561, 560, 301, 290, 84,
   41852],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 520, 1069, 1057, 1050, 1020, 940,
   915, 4880, 4646, 4394, 4094, 3709, 3174, 2610, 2318, 1871,
   1731, 1423, 1368, 1097, 1097, 838, 836, 557, 537, 299,
   287, 43602],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 520, 1069, 1057, 1050, 1020, 940,
   915, 4880, 4646, 4394, 4094, 3709, 3174, 2610, 2318, 1871,
   1731, 1423, 1368, 1097, 1097, 838, 836, 557, 537, 299,
   287, 68, 44454],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 520, 1069, 1057, 1050, 1020, 940,
   915, 807, 4846, 4664, 4346, 4017, 3437, 2905, 2580, 2162,
   2000, 1708, 1642, 1390, 1389, 1134, 1132, 847, 817, 558,
   536, 2591, 4786, 47418],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 520, 1069, 1057, 1050, 1020, 940,
   915, 807, 4846, 4664, 4346, 4017, 3437, 2905, 2580, 2162,
   2000, 1708, 1642, 1390, 1389, 1134, 1132, 847, 817, 3037,
   2921, 2558, 4754, 3645, 47366],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 520, 1069, 1057, 1050, 1020, 940,
   915, 807, 768, 4934, 4598, 4325, 3701, 3201, 2842, 2454,
   2270, 1993, 1915, 1682, 1682, 1431, 1428, 3834, 3696, 3257,
   3132, 5014, 4910, 3601, 3007, 47303],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 520, 1069, 1057, 1050, 1020, 940,
   915, 807, 768, 4934, 4598, 4325, 3701, 3201, 2842, 2454,
   2270, 1993, 1915, 1682, 1682, 4177, 4169, 3790, 3654, 3181,
   3059, 4911, 4809, 3489, 2911, 1777, 46461],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 520, 1069, 1057, 1050, 1020, 940,
   915, 807, 768, 670, 4800, 4572, 3912, 3445, 3059, 2700,
   2498, 2252, 2164, 4714, 4711, 4439, 4430, 4027, 3882, 3368,
   5628, 5037, 4933, 3540, 2818, 1613, 1115, 44957]
]

private def evenFactor48 : List (List ℤ) := [
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 520, 1069, 1057, 1050, 1020, 940,
   915, 807, 768, 670, 4800, 4572, 3912, 3445, 3059, 2700,
   2498, 5081, 4884, 4673, 4671, 4357, 4348, 3907, 3766, 3222,
   5488, 4869, 4768, 3383, 2688, 1485, 997, -180, 42643],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 520, 1069, 1057, 1050, 1020, 940,
   915, 807, 768, 670, 624, 4807, 4113, 3677, 3266, 6063,
   5609, 5285, 5080, 4853, 4850, 4506, 4497, 4020, 3876, 5773,
   5552, 4886, 4785, 3352, 2523, 1275, 778, -466, -1018, 40244],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 520, 1069, 1057, 1050, 1020, 940,
   915, 807, 768, 670, 624, 4807, 4113, 7306, 6489, 5960,
   5514, 5127, 4928, 4641, 4638, 4237, 4228, 3704, 3571, 5444,
   5235, 4548, 4454, 3070, 2294, 1089, 623, -599, -1149, -2714,
   37099],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 520, 1069, 1057, 1050, 1020, 940,
   915, 807, 768, 670, 624, 4807, 7918, 7184, 6380, 5832,
   5395, 4975, 4782, 4460, 4458, 4029, 4021, 3476, 5955, 5202,
   5002, 4298, 4209, 2856, 2121, 800, 363, -844, -1391, -2965,
   -4234, 33421],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 520, 1069, 1057, 1050, 1020, 940,
   915, 807, 768, 4934, 4598, 4325, 7506, 6707, 5957, 5350,
   4950, 4469, 4295, 3907, 3905, 3435, 3428, 2862, 5363, 4626,
   4448, 3761, 3683, 2449, 1802, 600, 231, -448, -924, -1907,
   -2980, -4570, 32570],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 520, 1069, 1057, 1050, 1020, 940,
   915, 4880, 4646, 4394, 4094, 3709, 3174, 6238, 5540, 4896,
   4529, 4051, 3894, 3502, 3500, 3050, 3044, 5205, 5018, 4312,
   4146, 3487, 3415, 2623, 1994, 1065, 732, 117, -270, -1113,
   -1977, -2798, -2969, 33813],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 520, 1069, 1057, 1050, 1020, 4851,
   4721, 4349, 4141, 3739, 3484, 2983, 2553, 5570, 4947, 4259,
   3940, 3466, 3331, 2934, 2933, 2507, 2502, 4704, 4535, 4289,
   4125, 3888, 3807, 2942, 2292, 1391, 1118, 562, 276, -444,
   -1097, -1608, -1596, -1822, 36536],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 520, 1069, 1057, 4921, 4783, 4364,
   4247, 3711, 3533, 2981, 2778, 2165, 1853, 1221, 4356, 3652,
   3379, 2985, 2870, 2542, 2541, 2635, 5376, 5316, 5125, 4870,
   4683, 4436, 4344, 3343, 2605, 1568, 1122, 535, 329, -372,
   -491, -806, -514, -821, -904, 38113],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 478, 520, 4975, 4921, 4486, 4361, 3697,
   3597, 2922, 2783, 2122, 1977, 1293, 1106, 509, 3724, 3044,
   2816, 2956, 2841, 3021, 3019, 3140, 5880, 5830, 5621, 5316,
   5112, 4818, 4718, 3582, 2781, 1604, 1102, 355, 155, -573,
   -565, -832, -293, -560, -600, -1768, 39262],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 451, 441, 4316, 4695, 4149, 4104, 3463, 3366, 2714,
   2642, 2028, 1931, 1408, 1312, 778, 666, 820, 728, 3991,
   3692, 3809, 3661, 3833, 3831, 6626, 6612, 6453, 6221, 5773,
   5551, 5125, 5019, 3703, 2847, 1466, 722, -264, -591, -1651,
   -1514, -1964, -1192, -1188, -826, -1858, -2910, 37676],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 544,
   451, 4578, 4477, 4149, 4514, 3044, 3011, 2296, 2232, 1713,
   1667, 1204, 1146, 1550, 1444, 1765, 1510, 1694, 1504, 4799,
   4439, 4417, 4246, 4295, 4292, 6926, 6912, 6586, 6349, 5750,
   5530, 4965, 4863, 3464, 2628, 1138, 363, -712, -1145, -2402,
   -2529, -3321, -2628, -2164, -1290, -1836, -2673, -5503, 35030],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 2408, 782, 5873,
   4863, 4281, 4188, 3437, 3739, 1454, 1438, 734, 714, 1578,
   1536, 2068, 1969, 2454, 2287, 2653, 2270, 2338, 2076, 2152,
   4881, 4648, 4467, 4318, 7064, 6725, 6711, 6172, 5950, 5314,
   5110, 4513, 4419, 3167, 2397, 1041, 287, -866, -1347, -2348,
   -2598, -3477, -3023, -2587, -1533, -1508, -1966, -4568, -7533, 30043],
  [3384, 3262, 2981, 2562, 2025, 2068, 2174, 12961, 4210, 2101,
   1740, 538, 527, -1703, -1853, 2935, 2903, 3635, 3533, 3490,
   3396, 3176, 3024, 2538, 2365, 1828, 1564, 680, 604, -124,
   2776, 2735, 2629, 2633, 5380, 5434, 5424, 5310, 5119, 4831,
   4646, 4369, 4278, 3274, 2545, 1500, 885, 96, -98, -513,
   -260, -499, -82, -351, -383, -1361, -1997, -2404, -2810, -4346,
   29665],
  [3384, 3262, 2981, 2562, 2025, 7348, 7726, 6067, 1971, 212,
   176, 607, 594, 1460, 1588, 3259, 3224, 3202, 3112, 2579,
   2510, 1989, 1894, 1484, 1383, 953, 816, 569, 505, 305,
   283, 3265, 3138, 6028, 6025, 6085, 6073, 5946, 5732, 5338,
   5134, 4759, 4660, 3457, 2664, 1405, 721, -471, -749, -1224,
   -1009, -1354, -643, -678, -444, -1500, -2503, -4131, -5134, -6654,
   -6915, 27796],
  [3384, 3262, 2981, 7176, 5670, 4509, 4740, 5856, 1902, 1605,
   1329, 1225, 1198, 1099, 1196, 2461, 2434, 2418, 2350, 2237,
   2176, 1974, 1879, 1677, 1563, 1319, 1128, 858, 762, 546,
   505, 3390, 3259, 6058, 6055, 6017, 6005, 5782, 5574, 5142,
   4944, 4534, 4440, 3275, 2515, 1285, 609, -566, -872, -1372,
   -1244, -1678, -1051, -997, -601, -1383, -2199, -3809, -5111, -7290,
   -6790, -12048, 22876],
  [3384, 6946, 6348, 5456, 4311, 4403, 4629, 5127, 1666, 1159,
   960, 960, 939, 1017, 1107, 2275, 2251, 2236, 2173, 2003,
   1949, 1719, 1636, 1426, 1328, 1084, 928, 697, 619, 434,
   401, 467, 5893, 5976, 5973, 5942, 5930, 5717, 5511, 5080,
   4885, 4476, 4384, 3224, 2474, 1250, 582, -592, -875, -1372,
   -1224, -1635, -972, -907, -512, -1316, -2136, -3751, -4984, -6986,
   -6378, -11694, -20663, 1855]
]

private def evenFactor : List (List ℤ) :=
  evenFactor0 ++ evenFactor16 ++ evenFactor32 ++ evenFactor48

private def oddFactor0 : List (List ℤ) := [
  [5916048],
  [676127, 5435299],
  [676127, 1387753, 4429065],
  [676127, 651823, 1498800, 4344100],
  [676127, 651823, 1498800, 1121424, 4075980],
  [676127, 651823, 595675, 1433020, 1133018, 3798092],
  [676127, 651823, 595675, 1433020, 1133018, 901999, 2758967],
  [676127, 651823, 595675, 512231, 1386355, 1173839, 1232181, 1918919],
  [676127, 651823, 595675, 512231, 1386355, 1173839, 1232181, 876859, 3148550],
  [676127, 651823, 595675, 512231, 404995, 1466591, 1539483, 1209452, 400286, 3767290],
  [676127, 651823, 595675, 512231, 404995, 1466591, 1539483, 1209452, 400286, 51190,
   4493312],
  [676127, 651823, 595675, 512231, 404995, 413430, 1883797, 1632598, 540333, 169752,
   140390, 4859105],
  [676127, 651823, 595675, 512231, 404995, 413430, 1883797, 1632598, 540333, 169752,
   140390, -80000, 5060089],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 2563559, 848448, 430598,
   356118, 119672, 116811, 5229265],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 2563559, 848448, 430598,
   356118, 119672, 116811, -316376, 5122999],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 1428976, 1038126,
   858561, 719745, 702536, 500268, 541540, 5131831]
]

private def oddFactor16 : List (List ℤ) := [
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 1428976, 1038126,
   858561, 719745, 702536, 500268, 541540, 65487, 5131413],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 1173113,
   970199, 853075, 832679, 681719, 737960, 298326, 294543, 5176759],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 1173113,
   970199, 853075, 832679, 681719, 737960, 298326, 294543, 154384, 5174456],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   982295, 889819, 868544, 766683, 829934, 483038, 476913, 335581, 325718, 5122789],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   982295, 889819, 868544, 766683, 829934, 483038, 476913, 335581, 325718, 242707,
   5018372],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 915539, 893649, 826158, 894315, 612336, 604571, 462419, 448828, 345138,
   335627, 4918836],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 915539, 893649, 826158, 894315, 612336, 604571, 462419, 448828, 345138,
   335627, 243009, 4912829],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 880634, 845288, 915023, 725522, 716322, 581814, 564715, 447848,
   435507, 327970, 312148, 4698259],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 880634, 845288, 915023, 725522, 716322, 581814, 564715, 447848,
   435507, 327970, 312148, 228598, 4798060],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 862946, 934138, 830001, 819476, 692026, 671687, 542658,
   527704, 406396, 386791, 283484, 264081, 4662547],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 862946, 934138, 830001, 819476, 692026, 671687, 542658,
   527704, 406396, 386791, 283484, 264081, 158651, 5264425],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 886899, 909553, 898020, 790438, 767207, 637458,
   619892, 492993, 469211, 353275, 329095, 209577, 179300, 5520746],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 886899, 909553, 898020, 790438, 767207, 637458,
   619892, 492993, 469211, 353275, 329095, 209577, 179300, 86765, 6121365],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 106107, 991947, 979369, 892365, 866138, 735643,
   715371, 582684, 554574, 425558, 396431, 262321, 224425, 107620, 95535, 6402836],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 106107, 991947, 979369, 892365, 866138, 735643,
   715371, 582684, 554574, 425558, 396431, 262321, 224425, 107620, 95535, -517,
   6927937],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 106107, 212498, 989316, 936717, 909187, 802570,
   780454, 661259, 629359, 510874, 475908, 348645, 298278, 177805, 157838, 59296,
   54806, 7077322]
]

private def oddFactor32 : List (List ℤ) := [
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 106107, 212498, 989316, 936717, 909187, 802570,
   780454, 661259, 629359, 510874, 475908, 348645, 298278, 177805, 157838, 59296,
   54806, 12557, 7354477],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 106107, 212498, 209804, 981069, 952235, 869497,
   845537, 739834, 704143, 596190, 555384, 434969, 372131, 247989, 220142, 119110,
   110091, 58414, 56113, 7284033],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 106107, 212498, 209804, 981069, 952235, 869497,
   845537, 739834, 704143, 596190, 555384, 434969, 372131, 247989, 220142, 119110,
   110091, 58414, 56113, 7895, 7284029],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 106107, 212498, 209804, 208385, 975289, 918648,
   893333, 803660, 764890, 671498, 625538, 516046, 441495, 319179, 283338, 184382,
   170420, 114228, 109728, 58111, 58048, 7288824],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 106107, 212498, 209804, 208385, 975289, 918648,
   893333, 803660, 764890, 671498, 625538, 516046, 441495, 319179, 283338, 184382,
   170420, 114228, 109728, 58111, 58048, 17470, 7288803],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 106107, 212498, 209804, 208385, 202261, 967799,
   941130, 867486, 825637, 746806, 695692, 597124, 510860, 390369, 346534, 249654,
   230750, 170041, 163343, 108325, 108208, 61423, 61276, 7422948],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 106107, 212498, 209804, 208385, 202261, 967799,
   941130, 867486, 825637, 746806, 695692, 597124, 510860, 390369, 346534, 249654,
   230750, 170041, 163343, 108325, 108208, 61423, 61276, 13544, 7687651],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 106107, 212498, 209804, 208385, 202261, 186974,
   978893, 919697, 875330, 810789, 755295, 667788, 571316, 455109, 404003, 311188,
   287625, 226606, 217679, 163274, 163097, 114025, 113752, 62175, 59925, 8071546],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 106107, 212498, 209804, 208385, 202261, 186974,
   978893, 919697, 875330, 810789, 755295, 667788, 571316, 455109, 404003, 311188,
   287625, 226606, 217679, 163274, 163097, 114025, 113752, 62175, 59925, 18612,
   8375530],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 106107, 212498, 209804, 208385, 202261, 186974,
   181822, 974084, 927093, 877438, 817383, 741397, 634290, 522545, 463867, 375286,
   346869, 285527, 274279, 220511, 220272, 168818, 168414, 112833, 108749, 61244,
   58885, 8725382],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 106107, 212498, 209804, 208385, 202261, 186974,
   181822, 974084, 927093, 877438, 817383, 741397, 634290, 522545, 463867, 375286,
   346869, 285527, 274279, 220511, 220272, 168818, 168414, 112833, 108749, 61244,
   58885, 15205, 8895620],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 106107, 212498, 209804, 208385, 202261, 186974,
   181822, 160883, 967317, 931533, 867775, 802797, 686820, 581242, 515973, 432971,
   400186, 341865, 328398, 278408, 278106, 227501, 226957, 170419, 164251, 112661,
   108322, -397664, -839034, 8622465],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 106107, 212498, 209804, 208385, 202261, 186974,
   181822, 160883, 967317, 931533, 867775, 802797, 686820, 581242, 515973, 432971,
   400186, 341865, 328398, 278408, 278106, 227501, 226957, 170419, 164251, -382907,
   -368159, -390970, -832479, -990101, 8609594],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 106107, 212498, 209804, 208385, 202261, 186974,
   181822, 160883, 153122, 985627, 918167, 864197, 739350, 639938, 568078, 490655,
   453503, 398204, 382518, 336305, 335940, 286184, 285499, -310864, -299613, -323483,
   -311024, -790506, -774026, -939026, -1083046, 8644409],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 106107, 212498, 209804, 208385, 202261, 186974,
   181822, 160883, 153122, 985627, 918167, 864197, 739350, 639938, 568078, 490655,
   453503, 398204, 382518, 336305, 335940, -262601, -261972, -301804, -290880, -308150,
   -296281, -769754, -753707, -907933, -1046664, -1254538, 8450174],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 106107, 212498, 209804, 208385, 202261, 186974,
   181822, 160883, 153122, 134248, 958730, 913664, 781671, 688748, 611407, 539753,
   498883, 449757, 432040, -156621, -156451, -193540, -193076, -223533, -215443, -227915,
   -696718, -685195, -670911, -801281, -945259, -1119321, -1323900, 8245887]
]

private def oddFactor48 : List (List ℤ) := [
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 106107, 212498, 209804, 208385, 202261, 186974,
   181822, 160883, 153122, 134248, 958730, 913664, 781671, 688748, 611407, 539753,
   498883, -115429, -110882, -147906, -147746, -176648, -176225, -199172, -191963, -198596,
   -668528, -651729, -638143, -756580, -892154, -1049750, -1240919, -1473641, 7739094],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 106107, 212498, 209804, 208385, 202261, 186974,
   181822, 160883, 153122, 134248, 125059, 960882, 822067, 735339, 652766, -38104,
   -35219, -56513, -54287, -75448, -75366, -90363, -90146, -102093, -98397, -596288,
   -573321, -550452, -538977, -631190, -769934, -888922, -1042457, -1223479, -1506212, 7470316],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 106107, 212498, 209804, 208385, 202261, 186974,
   181822, 160883, 153122, 134248, 125059, 960882, 822067, 10800, 9587, -16330,
   -15093, -24305, -23347, -32499, -32464, -36309, -36222, -38884, -37477, -530736,
   -510294, -483348, -473272, -548530, -670485, -762507, -888779, -1034500, -1270057, -1482114,
   6980660],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 106107, 212498, 209804, 208385, 202261, 186974,
   181822, 160883, 153122, 134248, 125059, -754919, 113958, 98932, 87823, 76137,
   70372, 84668, 81332, 96288, 96184, 111488, 111221, 122824, -401936, -367949,
   -353777, -321704, -314998, -353494, -434942, -496676, -561095, -627722, -755422, -856133,
   -994314, 6743104],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 106107, 212498, 209804, 208385, 202261, 186974,
   181822, 160883, 153122, -717131, -668048, -658234, 196675, 194333, 172511, 172101,
   159069, 185431, 178126, 206174, 205951, 229375, 228826, 244797, -284378, -253561,
   -243794, -214915, -210435, -231123, -285807, -312279, -332066, -439973, -514561, -663324,
   -765355, -911450, 6445891],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 106107, 212498, 209804, 208385, 202261, 186974,
   181822, -652317, -620849, -608943, -567264, -535434, -458082, 336403, 298627, 313360,
   289633, 328620, 315674, 358028, 357640, 388124, 387195, -133621, -128785, -102084,
   -98152, -73428, -71897, -148864, -177402, -280841, -276401, -347983, -383639, -480349,
   -525302, -727986, -961564, 6462992],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 106107, 212498, 209804, 208385, 202261, -593850,
   -577486, -545720, -519393, -478310, -445573, -391161, -334652, 468579, 415961, 438993,
   405752, 444105, 426611, 470213, 469704, 495519, 494333, -34333, -33090, -97817,
   -94050, -153106, -149914, -243398, -282355, -391819, -391528, -461353, -506985, -598505,
   -643003, -786440, -994746, -1281112, 6669375],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 106107, 212498, 209804, -564299, -547714, -495549,
   -481893, -418067, -397899, -327694, -305265, -229006, -195922, -113581, 552623, 581562,
   537526, 573520, 550927, 594362, 593718, 528846, -21207, -86464, -83335, -140802,
   -135379, -187674, -183762, -273044, -320164, -431401, -468436, -519327, -558319, -617226,
   -705674, -781766, -936500, -1164618, -1586857, 6838366],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, 98020, 106107, -566951, -559761, -475595, -461617, -361694,
   -351727, -260917, -248330, -157062, -146312, -56358, -48216, 26788, 677229, 701189,
   648095, 578280, 555500, 498368, 497828, 428071, -121741, -188717, -181887, -229213,
   -220385, -263165, -257679, -348380, -413954, -539545, -606615, -676695, -749197, -802892,
   -892980, -879740, -970721, -1131970, -1558082, -2061556, 6786170],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, 92342, 90134, -666906, -721925, -405005, -399869, -275255, -267165, -168709,
   -164060, -84629, -80547, -14988, -13962, 47312, 40477, -32159, -28548, 535662,
   495102, 440401, 423052, 378085, 377675, -217120, -216600, -254145, -244946, -260316,
   -250290, -263711, -258214, -319810, -385500, -486517, -592524, -649207, -732509, -778107,
   -924560, -853336, -871317, -924839, -1242886, -1642812, -2381040, 6632066],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, 111342,
   92083, -730855, -713381, -630118, -682102, -187339, -184964, -45648, -44307, 28811,
   28017, 78758, 74959, -42542, -39630, -147081, -125833, -203091, -180285, 378741,
   350063, 322415, 309714, 288587, 288274, -275211, -274553, -279637, -269516, -255598,
   -245754, -232354, -227510, -258467, -316536, -386271, -483255, -528419, -599971, -641817,
   -791458, -791147, -808679, -821805, -1037507, -1344954, -1925139, -2641500, 6138213],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, 479052, 158549, -950429,
   -786033, -668391, -652411, -485679, -525747, 126670, 125064, 262387, 254675, 54473,
   52972, -93098, -88607, -221000, -205874, -321033, -274655, -328320, -291452, -338564,
   264444, 288804, 277428, 305230, -244247, -203621, -203133, -157105, -151419, -124072,
   -119293, -93922, -91964, -103342, -128982, -161432, -213348, -257982, -274754, -340424,
   -463296, -552621, -620044, -674652, -777707, -904931, -1189882, -1688950, -2558531, 5526016],
  [676127, 651823, 595675, 512231, 404995, 413430, 433979, -1605455, -531349, -207915,
   -171951, 65012, 63457, 512416, 554689, -151752, -149827, -296710, -287990, -313338,
   -304704, -306057, -291292, -237481, -221227, -163243, -139660, -11575, -10275, 95895,
   666006, 654331, 628555, 627944, 78117, 43718, 43613, 8562, 8252, -30824,
   -29637, -65361, -63999, -116023, -132854, -190319, -215881, -241861, -206524, -218799,
   -269155, -338346, -447599, -607315, -834600, -1083734, -1444034, -1596283, -2055761, -2566945,
   4438344],
  [676127, 651823, 595675, 512231, 404995, -639730, -671526, -251347, -83187, 171493,
   141830, 56086, 54745, -101329, -109689, -221479, -218671, -217405, -211015, -138192,
   -134384, -74915, -71301, -30447, -28363, 10543, 9020, 14637, 12993, 17769,
   16423, 563877, 541664, -26859, -26830, -54198, -54068, -79244, -76376, -90213,
   -86738, -99187, -97119, -125232, -149663, -191176, -228914, -277179, -260731, -305406,
   -359570, -337445, -355080, -391334, -537353, -718989, -1034765, -1309934, -1718730, -2002359,
   -3793298, 4073151],
  [676127, 651823, 595675, -408558, -323027, -75138, -78873, -205510, -68017, -103350,
   -85473, -64887, -63336, -29986, -32460, -64569, -63751, -63269, -61409, -70518,
   -68575, -71314, -67874, -67260, -62656, -59791, -51153, -40894, -36302, -28113,
   -25985, 540246, 518964, -32079, -32044, -40267, -40171, -47005, -45304, -51584,
   -49598, -55221, -54070, -72338, -86395, -112819, -136198, -172452, -135860, -169717,
   -209672, -224322, -253910, -295556, -387430, -497263, -684076, -858988, -1167564, -1481400,
   -2715039, -4901786, 1356962],
  [676127, -84107, -76862, -66095, -52258, -53347, -55998, -61814, -20458, -14367,
   -11882, -11915, -11630, -12648, -13691, -27420, -27072, -26889, -26099, -24126,
   -23461, -20759, -19758, -17322, -16137, -13288, -11368, -8672, -7698, -5529,
   -5110, -5863, -5632, -6442, -6435, -7520, -7502, -8337, -8035, -8586,
   -8256, -8739, -8557, -10936, -13147, -16865, -20544, -25753, -32406, -39812,
   -49054, -50754, -55647, -61130, -77840, -97893, -136555, -175038, -239388, -301441,
   -549778, -1011743, -5909847, 152429]
]

private def oddFactor : List (List ℤ) :=
  oddFactor0 ++ oddFactor16 ++ oddFactor32 ++ oddFactor48

private def blockScale (positive : Bool) : ℤ :=
  if positive then 25000000 else 1000000000000

private def blockBound (positive : Bool) : ℤ :=
  if positive then 24000 else 4400000

private def factorRow (positive : Bool) (i : Fin 64) : List ℤ :=
  let rows := if positive then evenFactor else oddFactor
  (rows[i.val]?.getD []).take 64

private def blockFactor (positive : Bool) (i k : Fin 64) : ℤ :=
  (factorRow positive i)[k.val]?.getD 0

private def blockDot (positive : Bool) (i j : Fin 64) : ℤ :=
  ((factorRow positive i).zipWith (· * ·) (factorRow positive j)).sum

private def blockResidual (positive : Bool) (i j : Fin 64) : ℤ :=
  blockScale positive * reversalBlock positive i j - blockDot positive i j

private theorem dot_eq_sum (n : ℕ) (u v : List ℤ) (hu : u.length ≤ n) (hv : v.length ≤ n) :
    (u.zipWith (· * ·) v).sum = ∑ k : Fin n, (u[k.val]?.getD 0) * (v[k.val]?.getD 0) := by
  induction n generalizing u v with
  | zero =>
    simp [List.length_eq_zero_iff.1 (Nat.eq_zero_of_le_zero hu),
      List.length_eq_zero_iff.1 (Nat.eq_zero_of_le_zero hv)]
  | succ n ih =>
    cases u with
    | nil => simp
    | cons a u =>
      cases v with
      | nil => simp
      | cons b v =>
        simp only [List.length_cons, Nat.succ_le_succ_iff] at hu hv
        simp only [List.zipWith_cons_cons, List.sum_cons, Fin.sum_univ_succ, Fin.val_zero,
          Fin.val_succ, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          ih u v hu hv]

private theorem blockDot_eq (positive : Bool) (i j : Fin 64) :
    blockDot positive i j = ∑ k : Fin 64, blockFactor positive i k * blockFactor positive j k := by
  exact dot_eq_sum 64 _ _ (List.length_take_le _ _) (List.length_take_le _ _)

private theorem blockResidual_comm (positive : Bool) (i j : Fin 64) :
    blockResidual positive i j = blockResidual positive j i := by
  have hab : entry i.val j.val = entry j.val i.val := by
    by_cases h : i.val = j.val
    · simp only [h]
    · simp only [entry, if_neg h, if_neg (Ne.symm h), add_zero,
        add_comm ((directed i.val j.val).toNat : ℤ)]
  have hdir (a b : Fin 64) : directed a.val (127 - b.val) = directed (127 - a.val) b.val := by
    unfold directed
    apply Bool.decide_congr
    have ha := a.isLt
    have hb := b.isLt
    omega
  have hcross : entry i.val (127 - j.val) = entry j.val (127 - i.val) := by
    have hi := i.isLt
    have hj := j.isLt
    rw [entry, entry, if_neg (by omega), if_neg (by omega), hdir i j, ← hdir j i]
    simp only [add_comm]
  unfold blockResidual reversalBlock blockDot
  rw [hab, hcross, List.zipWith_comm_of_comm mul_comm]

private def checkRow (positive : Bool) (i : Fin 64) : Bool :=
  decide (64 * blockBound positive ≤ blockResidual positive i i) &&
    ((List.finRange 64).take i.val).all fun j =>
      decide (|blockResidual positive i j| ≤ blockBound positive)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
private theorem blockRows_checked (positive : Bool) :
    (List.finRange 64).all (checkRow positive) = true := by
  cases positive <;> decide +kernel

private theorem row_checked (positive : Bool) (i : Fin 64) : checkRow positive i = true :=
  List.all_eq_true.1 (blockRows_checked positive) i (List.mem_finRange i)

private theorem diagonal_bound (positive : Bool) (i : Fin 64) :
    64 * blockBound positive ≤ blockResidual positive i i := by
  have h := row_checked positive i
  simp only [checkRow, Bool.and_eq_true] at h
  exact of_decide_eq_true h.1

private theorem off_diagonal_bound (positive : Bool) (i j : Fin 64) (hij : i ≠ j) :
    |blockResidual positive i j| ≤ blockBound positive := by
  have lower (a b : Fin 64) (hb : b < a) : |blockResidual positive a b| ≤ blockBound positive := by
    have hmem : b ∈ (List.finRange 64).take a.val := by
      apply List.mem_take_iff_getElem.2
      exact ⟨b.val, by simpa [Nat.lt_min, b.isLt] using hb, by simp⟩
    have h := row_checked positive a
    simp only [checkRow, Bool.and_eq_true] at h
    exact of_decide_eq_true (List.all_eq_true.1 h.2 b hmem)
  rcases lt_or_gt_of_ne hij with h | h
  · rw [blockResidual_comm positive i j]
    exact lower j i h
  · exact lower i j h

theorem reversalBlock_nonnegative (positive : Bool) (y : Fin 64 → ℝ) :
    0 ≤ ∑ i, ∑ j, (reversalBlock positive i j : ℝ) * y i * y j := by
  apply OMA.PRSGram.nonnegative (g := fun i j => (blockFactor positive i j : ℝ))
    (R := fun i j => (blockResidual positive i j : ℝ))
    (S := (blockScale positive : ℝ)) (B := (blockBound positive : ℝ))
  · cases positive <;> norm_num [blockScale]
  · cases positive <;> norm_num [blockBound]
  · intro i
    exact_mod_cast diagonal_bound positive i
  · intro i j hij
    exact_mod_cast off_diagonal_bound positive i j hij
  · intro i j
    have h := sub_add_cancel (blockScale positive * reversalBlock positive i j)
      (blockDot positive i j)
    rw [add_comm, ← blockResidual, blockDot_eq] at h
    exact_mod_cast h.symm

private def correctionAt (i : Fin 128) : ℤ := correction[i.val]?.getD 0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 11000 in
private theorem correction_sum : (∑ i : Fin 128, correctionAt i) = 5456 := by
  decide +kernel

private theorem correction_nonneg (i : Fin 128) : 0 ≤ correctionAt i := by
  exact Int.natCast_nonneg _

private theorem gram_certificate (x : Fin 128 → ℝ) :
    0 ≤ ∑ i, ∑ j, (entry i.val j.val : ℝ) * x i * x j := by
  have index (i : Fin 64) : (OMA.PRSReflection.rev i).val = 127 - i.val := by
    change 128 - (i.val + 1) = 127 - i.val
    omega
  apply OMA.PRSReflection.nonnegative (n := 64) (fun i j => (entry i.val j.val : ℝ))
    (fun i j => by exact_mod_cast entry_reflect (i.castAdd 64) (j.castAdd 64)) ?_ ?_ ?_ x
  · intro i j
    have h := entry_reflect (i.castAdd 64) (j.castAdd 64).rev
    simpa only [Fin.rev_rev] using congrArg (fun z : ℤ => (z : ℝ)) h
  · intro y
    simpa only [reversalBlock, if_true, Int.cast_add, OMA.PRSReflection.left,
      Fin.val_castAdd, index] using reversalBlock_nonnegative true y
  · intro y
    simpa only [reversalBlock, Bool.false_eq_true, if_false, Int.cast_add, Int.cast_neg,
      sub_eq_add_neg, OMA.PRSReflection.left, Fin.val_castAdd, index] using
      reversalBlock_nonnegative false y

private theorem entry_eq (i j : Fin 128) :
    (entry i.val j.val : ℝ) =
    4 * ((if j.val ≤ 2*i.val ∧ 2*i.val < j.val+128 then (1 : ℝ) else 0) +
        (if i.val ≤ 2*j.val ∧ 2*j.val < i.val+128 then 1 else 0)) +
      (if i = j then (correctionAt i : ℝ) else 0) := by
  have hd (a b : ℕ) : (directed a b).toNat =
      if b ≤ 2*a ∧ 2*a < b+128 then 1 else 0 := by
    unfold directed
    by_cases hb : b ≤ 2*a ∧ 2*a < b+128
    · rw [decide_eq_true hb, if_pos hb]
      rfl
    · rw [decide_eq_false hb, if_neg hb]
      rfl
  unfold entry correctionAt
  rw [hd i.val j.val, hd j.val i.val]
  push_cast
  by_cases h : i = j
  · subst j
    simp only [if_true]
  · have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp only [if_neg hv, if_neg h]

private theorem expanded (x : Fin 128 → ℝ) :
    (∑ i, ∑ j, (entry i.val j.val : ℝ) * x i*x j) =
    8*(∑ i, ∑ j, if j.val ≤ 2*i.val ∧ 2*i.val < j.val+128 then x i*x j else 0) +
      ∑ i, (correctionAt i : ℝ)*x i^2 := by
  have hentry (i j : Fin 128) :
      (entry i.val j.val : ℝ)*x i*x j =
        4*((if j.val ≤ 2*i.val ∧ 2*i.val < j.val+128 then x i*x j else 0) +
          (if i.val ≤ 2*j.val ∧ 2*j.val < i.val+128 then x j*x i else 0)) +
        (if i = j then (correctionAt i : ℝ)*x i^2 else 0) := by
    rw [entry_eq]
    by_cases hij : i = j
    · subst j
      simp only [if_true]
      split_ifs <;> ring
    · simp only [if_neg hij]
      split_ifs <;> ring
  simp_rw [hentry, sum_add_distrib, ← mul_sum]
  have hs : (∑ i : Fin 128, ∑ j : Fin 128,
      if i.val ≤ 2*j.val ∧ 2*j.val < i.val+128 then x j*x i else 0) =
      ∑ i : Fin 128, ∑ j : Fin 128,
      if j.val ≤ 2*i.val ∧ 2*i.val < j.val+128 then x i*x j else 0 := sum_comm
  simp only [sum_add_distrib, hs]
  simp only [Fintype.sum_ite_eq]
  ring

theorem vector_bound (Q : ℝ) (x : Fin 128 → ℝ) (_hQ : 0 ≤ Q) (hx : ∀ i, |x i| ≤ Q) :
    -682*Q^2 ≤ ∑ i, ∑ j,
      if j.val ≤ 2*i.val ∧ 2*i.val < j.val+128 then x i*x j else 0 := by
  have h := gram_certificate x
  rw [expanded] at h
  have hterm (i : Fin 128) : (correctionAt i : ℝ)*x i^2 ≤ (correctionAt i : ℝ)*Q^2 := by
    have hi := abs_le.1 (hx i)
    have hs : x i^2 ≤ Q^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.2 hi.2) (by linarith only [hi.1] : 0 ≤ Q+x i)]
    exact mul_le_mul_of_nonneg_left hs (by exact_mod_cast correction_nonneg i)
  have hsum : (∑ i : Fin 128, (correctionAt i : ℝ)) = 5456 := by exact_mod_cast correction_sum
  have hu : (∑ i : Fin 128, (correctionAt i : ℝ)*x i^2) ≤ 5456*Q^2 := by
    rw [← hsum, sum_mul]
    exact sum_le_sum (fun i _ => hterm i)
  linarith only [h,hu]

end OMA.PRSGramData

theorem OMA.solution : type_of% @Erdos1186.erdos_1186.variants.prs_bounds :=
  OMA.R_Erdos1186_erdos_1186_variants_prs_bounds_R1.main
    OMA.PRSUpper.upper
    (OMA.PRSBoxBound.all_sizes OMA.PRSBoxGeometry.box_geometry OMA.PRSGramData.vector_bound)
    OMA.PRSOrderedProgressions.mixed_decomposition
