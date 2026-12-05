import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R2

-- Reduction Erdos30.erdos_30.variants.O_one.R2.H2.R1 of step Erdos30.erdos_30.variants.O_one.R2.H2
-- Credit: @Lexovian

/-!
# Stride-6 square cofinality, pure-`ℕ` Erdős–Turán `< 3t/4` half-capacity, and quartile splitting

The target step `OMA.R_Erdos30_erdos_30_variants_O_one_R2.H2` asks for `k : ℕ` such that every
Sidon subset `A ⊆ Finset.Icc 1 (t^2)` of cardinality `m` satisfies `m ≤ t + k`.

Inside this reduction we prove unconditionally in pure natural-number arithmetic (`0` `Real` casts):
1. **Pure-`ℕ` Erdős–Turán sliding-window inequality** (`erdos_turan_nat`):
   `w * A.card^2 ≤ (L + w) * (w + A.card)` for every Sidon `A ⊆ Finset.Icc 1 L` and `w ≥ 1`.
2. **Universal `< 3t/4` half-interval Sidon capacity at squares** (`square_half_lt_three_quarters`):
   for every `t ≥ 900` and **every** Sidon subset `A ⊆ Finset.Icc 1 (t^2)` (regardless of `A.card`),
   applying `erdos_turan_nat` at `w = t * Nat.sqrt t` proves both
   `4 * (A.filter (· ≤ t^2 / 2)).card < 3 * t` and
   `4 * (A.filter (t^2 / 2 < ·)).card < 3 * t`.
3. **Stride-6 square cofinality** (`main`): rounding any `t` up to `6 * (t / 6 + 1) ≤ t + 6`
   reduces all `t` to multiples `t = 6 * s` (`s ≥ 150`) and `A.card > 6 * s`.

This splits `OMA.R_Erdos30_erdos_30_variants_O_one_R2.H2` cleanly on `t = 6 * s` (`s ≥ 150`) with
certified `< 3t/4` half-capacities into:
- `H1`: Boundary-weighted Sidon subsets of `[1, (6 * s)^2]` (at most `A.card / 2` marks in the
  central half `((6 * s)^2 / 4, 3 * (6 * s)^2 / 4]`).
- `H2`: Interior-weighted Sidon subsets of `[1, (6 * s)^2]` (strictly more than `A.card / 2` marks
  in the central half `((6 * s)^2 / 4, 3 * (6 * s)^2 / 4]`).
-/

namespace OMA.R_Erdos30_erdos_30_variants_O_one_R2_H2_R1

/-- Boundary-weighted Sidon subsets of `[1, (6 * s)^2]` (`s ≥ 150`) with certified `< 9s/2`
half-capacities satisfy `m ≤ 6 * s + k`. -/
def H1 : Prop :=
  ∃ k : ℕ, ∀ s m : ℕ, 150 ≤ s → 6 * s < m →
    (∃ A : Finset ℕ, A ⊆ Finset.Icc 1 ((6 * s) ^ 2) ∧ IsSidon (A : Set ℕ) ∧ A.card = m ∧
      2 * (A.filter (· ≤ (6 * s) ^ 2 / 2)).card < 9 * s ∧
      2 * (A.filter ((6 * s) ^ 2 / 2 < ·)).card < 9 * s ∧
      (A.filter (fun x ↦ (6 * s) ^ 2 / 4 < x ∧ x ≤ 3 * (6 * s) ^ 2 / 4)).card ≤ m / 2) →
    m ≤ 6 * s + k

/-- Interior-weighted Sidon subsets of `[1, (6 * s)^2]` (`s ≥ 150`) with certified `< 9s/2`
half-capacities satisfy `m ≤ 6 * s + k`. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ s m : ℕ, 150 ≤ s → 6 * s < m →
    (∃ A : Finset ℕ, A ⊆ Finset.Icc 1 ((6 * s) ^ 2) ∧ IsSidon (A : Set ℕ) ∧ A.card = m ∧
      2 * (A.filter (· ≤ (6 * s) ^ 2 / 2)).card < 9 * s ∧
      2 * (A.filter ((6 * s) ^ 2 / 2 < ·)).card < 9 * s ∧
      m / 2 < (A.filter (fun x ↦ (6 * s) ^ 2 / 4 < x ∧ x ≤ 3 * (6 * s) ^ 2 / 4)).card) →
    m ≤ 6 * s + k

section Proof

private lemma nat_cauchy_schwarz {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, (f x) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    rcases eq_or_ne s.card 0 with h0 | hpos
    · rw [Finset.card_eq_zero.mp h0]
      simp
    · zify at ih ⊢
      set n : ℤ := (s.card : ℤ)
      set S : ℤ := ∑ x ∈ s, (f x : ℤ)
      set Q : ℤ := ∑ x ∈ s, (f x : ℤ) ^ 2
      set v : ℤ := (f a : ℤ)
      have hn : 0 < n := by dsimp [n]; omega
      have hprod : 0 ≤ n * ((n + 1) * (v ^ 2 + Q) - (v + S) ^ 2) := by
        have h1 : 0 ≤ (n * v - S) ^ 2 := sq_nonneg (n * v - S)
        have h2 : 0 ≤ (n + 1) * (n * Q - S ^ 2) :=
          mul_nonneg (by omega) (sub_nonneg.mpr ih)
        have hid : n * ((n + 1) * (v ^ 2 + Q) - (v + S) ^ 2) =
            (n * v - S) ^ 2 + (n + 1) * (n * Q - S ^ 2) := by ring
        linarith
      by_contra hlt
      push Not at hlt
      have hneg : n * ((n + 1) * (v ^ 2 + Q) - (v + S) ^ 2) < 0 :=
        mul_neg_of_pos_of_neg hn (by linarith)
      linarith

private lemma two_mul_sum_range (w : ℕ) :
    2 * ∑ k ∈ Finset.range w, k = w * (w - 1) := by
  induction w with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rcases n with _ | n
    · simp
    · simp [Nat.mul_add, Nat.add_mul]
      ring

private lemma erdos_turan_nat (L w : ℕ) (hw : 1 ≤ w) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 L) (hSid : IsSidon (A : Set ℕ)) :
    w * A.card ^ 2 ≤ (L + w) * (w + A.card) := by
  let J : Finset ℕ := Finset.Icc 1 (L + w)
  let win (x j : ℕ) : Prop := j < x + w ∧ x ≤ j
  let cnt (j : ℕ) : ℕ := (A.filter (fun x ↦ win x j)).card
  have hJ_card : J.card = L + w := by simp [J]
  have hsum1 : ∑ j ∈ J, cnt j = w * A.card := by
    calc
      ∑ j ∈ J, cnt j
          = ∑ j ∈ J, ∑ x ∈ A, (if win x j then 1 else 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp only [cnt]
            rw [Finset.card_filter]
      _ = ∑ x ∈ A, ∑ j ∈ J, (if win x j then 1 else 0) := Finset.sum_comm
      _ = ∑ x ∈ A, w := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hxI := Finset.mem_Icc.mp (hA hx)
            rw [← Finset.card_filter]
            have hfilt : J.filter (fun j ↦ win x j) = Finset.Ico x (x + w) := by
              ext j
              simp only [J, win, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
              omega
            rw [hfilt, Nat.card_Ico]
            omega
      _ = w * A.card := by simp [mul_comm]
  have hpair_card (p : ℕ × ℕ) (hp : p ∈ A ×ˢ A) :
      (J.filter (fun j ↦ win p.1 j ∧ win p.2 j)).card ≤
        (if p.1 = p.2 then w else 0) +
        (if p.1 < p.2 ∧ p.2 - p.1 < w then w - (p.2 - p.1) else 0) +
        (if p.2 < p.1 ∧ p.1 - p.2 < w then w - (p.1 - p.2) else 0) := by
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hxI := Finset.mem_Icc.mp (hA hp1)
    have hyI := Finset.mem_Icc.mp (hA hp2)
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · by_cases hdiff : p.2 - p.1 < w
      · have hsub : J.filter (fun j ↦ win p.1 j ∧ win p.2 j) ⊆ Finset.Ico p.2 (p.1 + w) := by
          intro j hj
          simp only [J, win, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hj ⊢
          omega
        have hc := (Finset.card_le_card hsub).trans_eq (Nat.card_Ico p.2 (p.1 + w))
        have h1 : p.1 ≠ p.2 := ne_of_lt hlt
        have h2 : ¬ (p.2 < p.1 ∧ p.1 - p.2 < w) := fun h ↦ not_lt_of_gt hlt h.1
        rw [if_neg h1, if_pos ⟨hlt, hdiff⟩, if_neg h2]
        omega
      · have hemp : J.filter (fun j ↦ win p.1 j ∧ win p.2 j) = ∅ := by
          ext j
          simp only [J, win, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
          omega
        rw [hemp, Finset.card_empty]
        omega
    · have hsub : J.filter (fun j ↦ win p.1 j ∧ win p.2 j) ⊆ Finset.Ico p.1 (p.1 + w) := by
        intro j hj
        simp only [J, win, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hj ⊢
        omega
      have hc := (Finset.card_le_card hsub).trans_eq (Nat.card_Ico p.1 (p.1 + w))
      have h2 : ¬ (p.1 < p.2 ∧ p.2 - p.1 < w) := by rw [heq]; simp
      have h3 : ¬ (p.2 < p.1 ∧ p.1 - p.2 < w) := by rw [heq]; simp
      rw [if_pos heq, if_neg h2, if_neg h3]
      omega
    · by_cases hdiff : p.1 - p.2 < w
      · have hsub : J.filter (fun j ↦ win p.1 j ∧ win p.2 j) ⊆ Finset.Ico p.1 (p.2 + w) := by
          intro j hj
          simp only [J, win, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hj ⊢
          omega
        have hc := (Finset.card_le_card hsub).trans_eq (Nat.card_Ico p.1 (p.2 + w))
        have h1 : p.1 ≠ p.2 := ne_of_gt hgt
        have h2 : ¬ (p.1 < p.2 ∧ p.2 - p.1 < w) := fun h ↦ not_lt_of_gt hgt h.1
        rw [if_neg h1, if_neg h2, if_pos ⟨hgt, hdiff⟩]
        omega
      · have hemp : J.filter (fun j ↦ win p.1 j ∧ win p.2 j) = ∅ := by
          ext j
          simp only [J, win, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
          omega
        rw [hemp, Finset.card_empty]
        omega
  have hdiag_sum : ∑ p ∈ A ×ˢ A, (if p.1 = p.2 then w else 0) = w * A.card := by
    rw [Finset.sum_product]
    have hinner (x : ℕ) (hx : x ∈ A) : ∑ y ∈ A, (if x = y then w else 0) = w := by
      simp [hx]
    rw [Finset.sum_congr rfl hinner]
    simp [mul_comm]
  let P_lt := (A ×ˢ A).filter (fun p ↦ p.1 < p.2 ∧ p.2 - p.1 < w)
  have hlt_sum : ∑ p ∈ P_lt, (w - (p.2 - p.1)) ≤ ∑ k ∈ Finset.range w, k := by
    let g : ℕ × ℕ → ℕ := fun p ↦ w - (p.2 - p.1)
    have hinj : Set.InjOn g (P_lt : Set (ℕ × ℕ)) := by
      intro p hp q hq heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
      obtain ⟨⟨hp1, hp2⟩, hplt, hpdiff⟩ := hp
      obtain ⟨⟨hq1, hq2⟩, hqlt, hqdiff⟩ := hq
      have hsum_eq : p.2 + q.1 = q.2 + p.1 := by dsimp [g] at heq; omega
      rcases hSid p.2 hp2 q.2 hq2 q.1 hq1 p.1 hp1 hsum_eq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext h2.symm h1
      · omega
    have hsub : P_lt.image g ⊆ Finset.range w := by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_range]
      dsimp [g]
      omega
    calc
      ∑ p ∈ P_lt, g p = ∑ k ∈ P_lt.image g, k :=
        (Finset.sum_image (f := fun k : ℕ ↦ k) hinj).symm
      _ ≤ ∑ k ∈ Finset.range w, k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
  let P_gt := (A ×ˢ A).filter (fun p ↦ p.2 < p.1 ∧ p.1 - p.2 < w)
  have hgt_sum : ∑ p ∈ P_gt, (w - (p.1 - p.2)) ≤ ∑ k ∈ Finset.range w, k := by
    let g' : ℕ × ℕ → ℕ := fun p ↦ w - (p.1 - p.2)
    have hinj : Set.InjOn g' (P_gt : Set (ℕ × ℕ)) := by
      intro p hp q hq heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
      obtain ⟨⟨hp1, hp2⟩, hpgt, hpdiff⟩ := hp
      obtain ⟨⟨hq1, hq2⟩, hqgt, hqdiff⟩ := hq
      have hsum_eq : p.1 + q.2 = q.1 + p.2 := by dsimp [g'] at heq; omega
      rcases hSid p.1 hp1 q.1 hq1 q.2 hq2 p.2 hp2 hsum_eq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext h1 h2.symm
      · omega
    have hsub : P_gt.image g' ⊆ Finset.range w := by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_range]
      dsimp [g']
      omega
    calc
      ∑ p ∈ P_gt, g' p = ∑ k ∈ P_gt.image g', k :=
        (Finset.sum_image (f := fun k : ℕ ↦ k) hinj).symm
      _ ≤ ∑ k ∈ Finset.range w, k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
  have hcnt_sq (j : ℕ) : cnt j ^ 2 =
      ∑ p ∈ A ×ˢ A, (if win p.1 j ∧ win p.2 j then 1 else 0) := by
    have hprod : ((A.filter (fun x ↦ win x j)) ×ˢ (A.filter (fun x ↦ win x j))) =
        (A ×ˢ A).filter (fun p ↦ win p.1 j ∧ win p.2 j) := by
      ext ⟨x, y⟩
      simp [Finset.mem_product, Finset.mem_filter, and_assoc, and_left_comm]
    rw [sq, ← Finset.card_product, hprod, Finset.card_filter]
  have hsum2 : ∑ j ∈ J, cnt j ^ 2 ≤ w * (w + A.card) := by
    have hswap : ∑ j ∈ J, cnt j ^ 2 =
        ∑ p ∈ A ×ˢ A, (J.filter (fun j ↦ win p.1 j ∧ win p.2 j)).card := by
      calc
        ∑ j ∈ J, cnt j ^ 2
            = ∑ j ∈ J, ∑ p ∈ A ×ˢ A, (if win p.1 j ∧ win p.2 j then 1 else 0) :=
              Finset.sum_congr rfl fun j _ ↦ hcnt_sq j
        _ = ∑ p ∈ A ×ˢ A, ∑ j ∈ J, (if win p.1 j ∧ win p.2 j then 1 else 0) :=
              Finset.sum_comm
        _ = ∑ p ∈ A ×ˢ A, (J.filter (fun j ↦ win p.1 j ∧ win p.2 j)).card := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [Finset.card_filter]
    have hle_split : ∑ p ∈ A ×ˢ A, (J.filter (fun j ↦ win p.1 j ∧ win p.2 j)).card ≤
        (∑ p ∈ A ×ˢ A, (if p.1 = p.2 then w else 0)) +
        (∑ p ∈ P_lt, (w - (p.2 - p.1))) +
        (∑ p ∈ P_gt, (w - (p.1 - p.2))) := by
      have h1 := Finset.sum_le_sum hpair_card
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
      rw [← Finset.sum_filter (s := A ×ˢ A) (p := fun p ↦ p.1 < p.2 ∧ p.2 - p.1 < w),
        ← Finset.sum_filter (s := A ×ˢ A) (p := fun p ↦ p.2 < p.1 ∧ p.1 - p.2 < w)] at h1
      exact h1
    have hrange := two_mul_sum_range w
    have hsub_w : w * (w - 1) ≤ w * w := Nat.mul_le_mul_left w (Nat.sub_le w 1)
    rw [hswap]
    linarith
  have hcs := nat_cauchy_schwarz J cnt
  rw [hsum1, hJ_card] at hcs
  have hmul : w * (w * A.card ^ 2) ≤ w * ((L + w) * (w + A.card)) := by
    calc
      w * (w * A.card ^ 2) = (w * A.card) ^ 2 := by ring
      _ ≤ (L + w) * ∑ j ∈ J, cnt j ^ 2 := hcs
      _ ≤ (L + w) * (w * (w + A.card)) := Nat.mul_le_mul_left (L + w) hsum2
      _ = w * ((L + w) * (w + A.card)) := by ring
  exact (Nat.mul_le_mul_left_iff (by omega : 0 < w)).mp hmul

private lemma half_sub_three_quarters {L s : ℕ} (hs : 150 ≤ s) (hL : L ≤ 18 * s ^ 2)
    {S : Finset ℕ} (hS_sub : S ⊆ Finset.Icc 1 L) (hS_sid : IsSidon (S : Set ℕ)) :
    2 * S.card < 9 * s := by
  by_contra hge
  push Not at hge
  obtain ⟨B, hBS, hB_card⟩ := Finset.exists_subset_card_eq (show (9 * s + 1) / 2 ≤ S.card by omega)
  have hB_sub : B ⊆ Finset.Icc 1 L := hBS.trans hS_sub
  have hB_sid : IsSidon (B : Set ℕ) := Set.IsSidon.subset hS_sid (fun _ hx ↦ hBS hx)
  let r : ℕ := Nat.sqrt s
  have hr12 : 12 ≤ r := Nat.le_sqrt.mpr (by omega)
  have hr_sq : r ^ 2 ≤ s := Nat.sqrt_le' s
  let w : ℕ := 6 * s * r
  have hw : 1 ≤ w := by dsimp [w]; nlinarith
  have het := erdos_turan_nat L w hw B hB_sub hB_sid
  have h2B_lo : 9 * s ≤ 2 * B.card := by omega
  have hB_hi : B.card ≤ 5 * s := by omega
  have hlhs : 486 * (s ^ 3 * r) ≤ 4 * (w * B.card ^ 2) := by
    have hsq : 81 * s ^ 2 ≤ 4 * B.card ^ 2 := by nlinarith
    have hm := Nat.mul_le_mul_left w hsq
    dsimp [w] at hm ⊢
    linarith [show 6 * s * r * (81 * s ^ 2) = 486 * (s ^ 3 * r) by ring,
      show 6 * s * r * (4 * B.card ^ 2) = 4 * (6 * s * r * B.card ^ 2) by ring]
  have hrhs : 4 * ((L + w) * (w + B.card)) ≤
      432 * (s ^ 3 * r) + 360 * s ^ 3 + 144 * (s ^ 2 * r ^ 2) + 120 * (s ^ 2 * r) := by
    have h1 : L + w ≤ 18 * s ^ 2 + 6 * s * r := by dsimp [w]; omega
    have h2 : w + B.card ≤ 6 * s * r + 5 * s := by dsimp [w]; omega
    have hm := Nat.mul_le_mul_left 4 (Nat.mul_le_mul h1 h2)
    linarith [show 4 * ((18 * s ^ 2 + 6 * s * r) * (6 * s * r + 5 * s)) =
      432 * (s ^ 3 * r) + 360 * s ^ 3 + 144 * (s ^ 2 * r ^ 2) + 120 * (s ^ 2 * r) by ring]
  have hcomb : 486 * (s ^ 3 * r) ≤
      432 * (s ^ 3 * r) + 360 * s ^ 3 + 144 * (s ^ 2 * r ^ 2) + 120 * (s ^ 2 * r) :=
    hlhs.trans ((Nat.mul_le_mul_left 4 het).trans hrhs)
  have hw_deg4 : 12 * s ^ 3 ≤ s ^ 3 * r := by
    simpa [mul_comm] using Nat.mul_le_mul_left (s ^ 3) hr12
  have hw_r2 : s ^ 2 * r ^ 2 ≤ s ^ 3 := by
    have hm := Nat.mul_le_mul_left (s ^ 2) hr_sq
    linarith [show s ^ 2 * s = s ^ 3 by ring]
  have hw_lt : 120 * (s ^ 2 * r) < 144 * s ^ 3 := by
    have h120r : 120 * r < 144 * s := by nlinarith
    have hm := Nat.mul_lt_mul_of_pos_left h120r (show 0 < s ^ 2 by positivity)
    linarith [show s ^ 2 * (120 * r) = 120 * (s ^ 2 * r) by ring,
      show s ^ 2 * (144 * s) = 144 * s ^ 3 by ring]
  linarith

private lemma square_half_lt_three_quarters {s : ℕ} (hs : 150 ≤ s)
    {A : Finset ℕ} (hA_sub : A ⊆ Finset.Icc 1 ((6 * s) ^ 2)) (hA_sid : IsSidon (A : Set ℕ)) :
    2 * (A.filter (· ≤ (6 * s) ^ 2 / 2)).card < 9 * s ∧
      2 * (A.filter ((6 * s) ^ 2 / 2 < ·)).card < 9 * s := by
  have hhalf_eq : (6 * s) ^ 2 / 2 = 18 * s ^ 2 := by
    have : (6 * s) ^ 2 = 2 * (18 * s ^ 2) := by ring
    omega
  have hrem_eq : (6 * s) ^ 2 - (6 * s) ^ 2 / 2 = 18 * s ^ 2 := by
    have : (6 * s) ^ 2 = 36 * s ^ 2 := by ring
    omega
  constructor
  · let A_L := A.filter (· ≤ (6 * s) ^ 2 / 2)
    have hsubL : A_L ⊆ Finset.Icc 1 ((6 * s) ^ 2 / 2) := by
      intro x hx
      obtain ⟨hxA, hxle⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA_sub hxA)).1, hxle⟩
    have hsidL : IsSidon (A_L : Set ℕ) :=
      Set.IsSidon.subset hA_sid (fun _ hx ↦ (Finset.mem_filter.mp hx).1)
    exact half_sub_three_quarters hs hhalf_eq.le hsubL hsidL
  · let M : ℕ := (6 * s) ^ 2
    let A_R := A.filter (M / 2 < ·)
    let rev : ℕ → ℕ := fun x ↦ M + 1 - x
    let S := A_R.image rev
    have hinj : Set.InjOn rev (A_R : Set ℕ) := by
      intro x hx y hy heq
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      have hxI := Finset.mem_Icc.mp (hA_sub hx.1)
      have hyI := Finset.mem_Icc.mp (hA_sub hy.1)
      dsimp [rev, M] at hxI hyI heq
      omega
    have hS_sub : S ⊆ Finset.Icc 1 (M - M / 2) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hxA, hxgt⟩ := Finset.mem_filter.mp hx
      have hxI := Finset.mem_Icc.mp (hA_sub hxA)
      dsimp [rev, M] at hxI ⊢
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hS_sid : IsSidon (S : Set ℕ) := by
      intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hsum
      simp only [S, Finset.mem_coe, Finset.mem_image] at ha₁ hb₁ ha₂ hb₂
      obtain ⟨x₁, hx₁, rfl⟩ := ha₁
      obtain ⟨y₁, hy₁, rfl⟩ := hb₁
      obtain ⟨x₂, hx₂, rfl⟩ := ha₂
      obtain ⟨y₂, hy₂, rfl⟩ := hb₂
      have hx₁A := (Finset.mem_filter.mp hx₁).1
      have hy₁A := (Finset.mem_filter.mp hy₁).1
      have hx₂A := (Finset.mem_filter.mp hx₂).1
      have hy₂A := (Finset.mem_filter.mp hy₂).1
      have hx₁M := (Finset.mem_Icc.mp (hA_sub hx₁A)).2
      have hy₁M := (Finset.mem_Icc.mp (hA_sub hy₁A)).2
      have hx₂M := (Finset.mem_Icc.mp (hA_sub hx₂A)).2
      have hy₂M := (Finset.mem_Icc.mp (hA_sub hy₂A)).2
      have hxy : x₁ + x₂ = y₁ + y₂ := by dsimp [rev, M] at hx₁M hy₁M hx₂M hy₂M hsum; omega
      rcases hA_sid x₁ hx₁A y₁ hy₁A x₂ hx₂A y₂ hy₂A hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    have hS_card : S.card = A_R.card := Finset.card_image_of_injOn hinj
    rw [show (6 * s) ^ 2 / 2 = M / 2 from rfl, ← hS_card]
    exact half_sub_three_quarters hs hrem_eq.le hS_sub hS_sid

end Proof

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_variants_O_one_R2.H2 := by
  rintro ⟨k₁, h1⟩ ⟨k₂, h2⟩
  let k : ℕ := max (max k₁ k₂ + 6) (900 ^ 2)
  refine ⟨k, fun t m ⟨A, hA_sub, hA_sid, hA_card⟩ ↦ ?_⟩
  let s : ℕ := t / 6 + 1
  have ht_le : t ≤ 6 * s := by dsimp [s]; omega
  have hs_hi : 6 * s ≤ t + 6 := by dsimp [s]; omega
  by_cases hs150 : s < 150
  · have ht900 : t ≤ 900 := by dsimp [s] at hs150; omega
    have hm_le_t2 : m ≤ t ^ 2 := by
      rw [← hA_card]
      exact (Finset.card_le_card hA_sub).trans_eq (by simp)
    have ht2_le : t ^ 2 ≤ 900 ^ 2 := Nat.pow_le_pow_left ht900 2
    have hk900 : 900 ^ 2 ≤ k := le_max_right _ _
    exact hm_le_t2.trans (ht2_le.trans (hk900.trans (Nat.le_add_left k t)))
  · push Not at hs150
    by_cases hm_le : m ≤ 6 * s
    · have hk6 : 6 ≤ k :=
        (Nat.le_add_left 6 (max k₁ k₂)).trans (le_max_left _ _)
      calc
        m ≤ 6 * s := hm_le
        _ ≤ t + 6 := hs_hi
        _ ≤ t + k := Nat.add_le_add_left hk6 t
    · push Not at hm_le
      have hA_sub6 : A ⊆ Finset.Icc 1 ((6 * s) ^ 2) :=
        hA_sub.trans (Finset.Icc_subset_Icc_right (Nat.pow_le_pow_left ht_le 2))
      obtain ⟨hcapL, hcapR⟩ := square_half_lt_three_quarters hs150 hA_sub6 hA_sid
      by_cases hmid :
          (A.filter (fun x ↦ (6 * s) ^ 2 / 4 < x ∧ x ≤ 3 * (6 * s) ^ 2 / 4)).card ≤ m / 2
      · have hb := h1 s m hs150 hm_le ⟨A, hA_sub6, hA_sid, hA_card, hcapL, hcapR, hmid⟩
        have hk₁ : k₁ + 6 ≤ k :=
          (Nat.add_le_add_right (le_max_left k₁ k₂) 6).trans (le_max_left _ _)
        calc
          m ≤ 6 * s + k₁ := hb
          _ ≤ (t + 6) + k₁ := Nat.add_le_add_right hs_hi k₁
          _ = t + (k₁ + 6) := by ring
          _ ≤ t + k := Nat.add_le_add_left hk₁ t
      · push Not at hmid
        have hb := h2 s m hs150 hm_le ⟨A, hA_sub6, hA_sid, hA_card, hcapL, hcapR, hmid⟩
        have hk₂ : k₂ + 6 ≤ k :=
          (Nat.add_le_add_right (le_max_right k₁ k₂) 6).trans (le_max_left _ _)
        calc
          m ≤ 6 * s + k₂ := hb
          _ ≤ (t + 6) + k₂ := Nat.add_le_add_right hs_hi k₂
          _ = t + (k₂ + 6) := by ring
          _ ≤ t + k := Nat.add_le_add_left hk₂ t

end OMA.R_Erdos30_erdos_30_variants_O_one_R2_H2_R1
