import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R1

-- Reduction Erdos30.erdos_30.variants.O_one.R1.H2.R1 of step Erdos30.erdos_30.variants.O_one.R1.H2
-- Credit: @Lexovian

/-!
# Endpoint pinning, pure-`ℕ` Erdős–Turán half-balance theorem, and quartile profile splitting

The target step `OMA.R_Erdos30_erdos_30_variants_O_one_R1.H2` asks for a constant `c : ℕ` such that
every `m`-element Sidon subset `A ⊆ Finset.Icc 1 N` satisfies `m^2 ≤ N + c * m`.

Inside this reduction we prove unconditionally in pure natural-number arithmetic (`0` `Real` casts):
1. **Pure-`ℕ` Erdős–Turán sliding-window theorem** (`erdos_turan_nat`): for every Sidon subset
   `A ⊆ Finset.Icc 1 L` and window width `w ≥ 1`,
   `w * A.card^2 ≤ (L + w) * (w + A.card)`.
2. **Unconditional midpoint-balance theorem for over-packed Sidon sets**
   (`half_balance_of_overpacked`): applying `erdos_turan_nat` at window `w = k * Nat.sqrt k` to
   both `[1, M / 2]` and the reflected right half `[M / 2 + 1, M]` proves that every Sidon set
   `B ⊆ Finset.Icc 1 M` with `B.card = 2 * k`, `441 ≤ k`, and `M < 4 * k^2` satisfies
   `2 * (B.filter (· ≤ M / 2)).card < 3 * k` and `2 * (B.filter (M / 2 < ·)).card < 3 * k`
   (neither half can hold `≥ 3/4` of the marks).
3. **Exact endpoint-pinning and even-cardinality reduction** (`pinned_sidon_of_sidon`): reduces
   arbitrary `(N, m, A)` to `M < 4 * k^2`, `B.card = 2 * k`, `441 ≤ k`, `1 ∈ B`, and `M ∈ B`.

With small sizes (`k < 441`), sub-square lengths (`4 * k^2 ≤ M`), odd-cardinality parity, unpinned
endpoints, and midpoint-skewed configurations all unconditionally discharged, the remaining step
splits cleanly by **central-half vs boundary-quartile mass**:
- `H1`: Boundary-heavy midpoint-balanced pinned even Sidon sets (at most `k` marks lie in the
  central half `(M / 4, 3 * M / 4]`, the Golomb-ruler boundary-clustering regime).
- `H2`: Interior-heavy midpoint-balanced pinned even Sidon sets (strictly more than `k` marks lie in
  the central half `(M / 4, 3 * M / 4]`).
-/

namespace OMA.R_Erdos30_erdos_30_variants_O_one_R1_H2_R1

/-- Boundary-heavy (`≤ k` marks in `(M / 4, 3 * M / 4]`), midpoint-balanced, endpoint-pinned even
Sidon sets satisfy `4 * k^2 ≤ M + c * (2 * k)`. -/
def H1 : Prop :=
  ∃ c : ℕ, ∀ M k : ℕ, 441 ≤ k → M < 4 * k ^ 2 →
    (∃ B : Finset ℕ, B ⊆ Finset.Icc 1 M ∧ IsSidon (B : Set ℕ) ∧ B.card = 2 * k ∧
      1 ∈ B ∧ M ∈ B ∧
      2 * (B.filter (· ≤ M / 2)).card < 3 * k ∧
      2 * (B.filter (M / 2 < ·)).card < 3 * k ∧
      (B.filter (fun x ↦ M / 4 < x ∧ x ≤ 3 * M / 4)).card ≤ k) →
    4 * k ^ 2 ≤ M + c * (2 * k)

/-- Interior-heavy (`> k` marks in `(M / 4, 3 * M / 4]`), midpoint-balanced, endpoint-pinned even
Sidon sets satisfy `4 * k^2 ≤ M + c * (2 * k)`. -/
def H2 : Prop :=
  ∃ c : ℕ, ∀ M k : ℕ, 441 ≤ k → M < 4 * k ^ 2 →
    (∃ B : Finset ℕ, B ⊆ Finset.Icc 1 M ∧ IsSidon (B : Set ℕ) ∧ B.card = 2 * k ∧
      1 ∈ B ∧ M ∈ B ∧
      2 * (B.filter (· ≤ M / 2)).card < 3 * k ∧
      2 * (B.filter (M / 2 < ·)).card < 3 * k ∧
      k < (B.filter (fun x ↦ M / 4 < x ∧ x ≤ 3 * M / 4)).card) →
    4 * k ^ 2 ≤ M + c * (2 * k)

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
  have hJ_card : J.card = L + w := by
    simp [J]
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

private lemma half_upper_of_sub_two_sq {L k : ℕ} (hk : 441 ≤ k) (hL : L ≤ 2 * k ^ 2)
    {S : Finset ℕ} (hS_sub : S ⊆ Finset.Icc 1 L) (hS_sid : IsSidon (S : Set ℕ))
    (hS_le : S.card ≤ 2 * k) :
    2 * S.card < 3 * k := by
  by_contra hge
  push Not at hge
  let r : ℕ := Nat.sqrt k
  have hr21 : 21 ≤ r := Nat.le_sqrt.mpr (by omega)
  have hr_sq : r ^ 2 ≤ k := Nat.sqrt_le' k
  let w : ℕ := k * r
  have hw : 1 ≤ w := by dsimp [w]; nlinarith
  have het := erdos_turan_nat L w hw S hS_sub hS_sid
  have hlhs : 9 * (k ^ 3 * r) ≤ 4 * (w * S.card ^ 2) := by
    have hsq : 9 * k ^ 2 ≤ 4 * S.card ^ 2 := by nlinarith
    have hm := Nat.mul_le_mul_left w hsq
    dsimp [w] at hm ⊢
    linarith [show k * r * (9 * k ^ 2) = 9 * (k ^ 3 * r) by ring,
      show k * r * (4 * S.card ^ 2) = 4 * (k * r * S.card ^ 2) by ring]
  have hrhs : 4 * ((L + w) * (w + S.card)) ≤
      8 * (k ^ 3 * r) + 16 * k ^ 3 + 4 * (k ^ 2 * r ^ 2) + 8 * (k ^ 2 * r) := by
    have h1 : L + w ≤ 2 * k ^ 2 + k * r := by dsimp [w]; omega
    have h2 : w + S.card ≤ k * r + 2 * k := by dsimp [w]; omega
    have hm := Nat.mul_le_mul_left 4 (Nat.mul_le_mul h1 h2)
    linarith [show 4 * ((2 * k ^ 2 + k * r) * (k * r + 2 * k)) =
      8 * (k ^ 3 * r) + 16 * k ^ 3 + 4 * (k ^ 2 * r ^ 2) + 8 * (k ^ 2 * r) by ring]
  have hcomb : 9 * (k ^ 3 * r) ≤
      8 * (k ^ 3 * r) + 16 * k ^ 3 + 4 * (k ^ 2 * r ^ 2) + 8 * (k ^ 2 * r) :=
    hlhs.trans ((Nat.mul_le_mul_left 4 het).trans hrhs)
  have hw_deg4 : 21 * k ^ 3 ≤ k ^ 3 * r := by
    simpa [mul_comm] using Nat.mul_le_mul_left (k ^ 3) hr21
  have hw_r2 : k ^ 2 * r ^ 2 ≤ k ^ 3 := by
    have hm := Nat.mul_le_mul_left (k ^ 2) hr_sq
    linarith [show k ^ 2 * k = k ^ 3 by ring]
  have hw_lt : 8 * (k ^ 2 * r) < k ^ 3 := by
    have h8r : 8 * r < k := by nlinarith
    have hm := Nat.mul_lt_mul_of_pos_left h8r (show 0 < k ^ 2 by positivity)
    linarith [show k ^ 2 * (8 * r) = 8 * (k ^ 2 * r) by ring,
      show k ^ 2 * k = k ^ 3 by ring]
  linarith

private lemma half_balance_of_overpacked {M k : ℕ} (hk : 441 ≤ k) (hM : M < 4 * k ^ 2)
    {B : Finset ℕ} (hB_sub : B ⊆ Finset.Icc 1 M) (hB_sid : IsSidon (B : Set ℕ))
    (hB_card : B.card = 2 * k) :
    2 * (B.filter (· ≤ M / 2)).card < 3 * k ∧
      2 * (B.filter (M / 2 < ·)).card < 3 * k := by
  constructor
  · let B_L := B.filter (· ≤ M / 2)
    have hsubL : B_L ⊆ Finset.Icc 1 (M / 2) := by
      intro x hx
      obtain ⟨hxB, hxle⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hB_sub hxB)).1, hxle⟩
    have hsidL : IsSidon (B_L : Set ℕ) :=
      Set.IsSidon.subset hB_sid (fun _ hx ↦ (Finset.mem_filter.mp hx).1)
    have hcardL : B_L.card ≤ 2 * k :=
      (Finset.card_le_card (Finset.filter_subset _ B)).trans_eq hB_card
    exact half_upper_of_sub_two_sq hk (by omega) hsubL hsidL hcardL
  · let B_R := B.filter (M / 2 < ·)
    let rev : ℕ → ℕ := fun x ↦ M + 1 - x
    let S := B_R.image rev
    have hinj : Set.InjOn rev (B_R : Set ℕ) := by
      intro x hx y hy heq
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      have hxI := Finset.mem_Icc.mp (hB_sub hx.1)
      have hyI := Finset.mem_Icc.mp (hB_sub hy.1)
      dsimp [rev] at heq
      omega
    have hS_sub : S ⊆ Finset.Icc 1 (M - M / 2) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hxB, hxgt⟩ := Finset.mem_filter.mp hx
      have hxI := Finset.mem_Icc.mp (hB_sub hxB)
      dsimp [rev]
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hS_sid : IsSidon (S : Set ℕ) := by
      intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hsum
      simp only [S, Finset.mem_coe, Finset.mem_image] at ha₁ hb₁ ha₂ hb₂
      obtain ⟨x₁, hx₁, rfl⟩ := ha₁
      obtain ⟨y₁, hy₁, rfl⟩ := hb₁
      obtain ⟨x₂, hx₂, rfl⟩ := ha₂
      obtain ⟨y₂, hy₂, rfl⟩ := hb₂
      have hx₁B := (Finset.mem_filter.mp hx₁).1
      have hy₁B := (Finset.mem_filter.mp hy₁).1
      have hx₂B := (Finset.mem_filter.mp hx₂).1
      have hy₂B := (Finset.mem_filter.mp hy₂).1
      have hx₁M := (Finset.mem_Icc.mp (hB_sub hx₁B)).2
      have hy₁M := (Finset.mem_Icc.mp (hB_sub hy₁B)).2
      have hx₂M := (Finset.mem_Icc.mp (hB_sub hx₂B)).2
      have hy₂M := (Finset.mem_Icc.mp (hB_sub hy₂B)).2
      have hxy : x₁ + x₂ = y₁ + y₂ := by dsimp [rev] at hsum; omega
      rcases hB_sid x₁ hx₁B y₁ hy₁B x₂ hx₂B y₂ hy₂B hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    have hS_card : S.card = B_R.card := Finset.card_image_of_injOn hinj
    have hS_le : S.card ≤ 2 * k :=
      hS_card.trans_le ((Finset.card_le_card (Finset.filter_subset _ B)).trans_eq hB_card)
    rw [← hS_card]
    exact half_upper_of_sub_two_sq hk (by omega) hS_sub hS_sid hS_le

private lemma pinned_sidon_of_sidon {N k : ℕ} (hk : 1 ≤ k)
    {A : Finset ℕ} (hA_sub : A ⊆ Finset.Icc 1 N) (hA_sid : IsSidon (A : Set ℕ))
    (hA_card : A.card = 2 * k) :
    ∃ M : ℕ, M ≤ N ∧ ∃ B : Finset ℕ,
      B ⊆ Finset.Icc 1 M ∧ IsSidon (B : Set ℕ) ∧ B.card = 2 * k ∧ 1 ∈ B ∧ M ∈ B := by
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  let a₀ : ℕ := A.min' hne
  let a₁ : ℕ := A.max' hne
  let M : ℕ := a₁ - a₀ + 1
  have ha₀_mem : a₀ ∈ A := Finset.min'_mem A hne
  have ha₁_mem : a₁ ∈ A := Finset.max'_mem A hne
  have ha₀_I := Finset.mem_Icc.mp (hA_sub ha₀_mem)
  have ha₁_I := Finset.mem_Icc.mp (hA_sub ha₁_mem)
  have ha₀_le_a₁ : a₀ ≤ a₁ := Finset.min'_le A a₁ ha₁_mem
  have hMN : M ≤ N := by dsimp [M]; omega
  let sh : ℕ → ℕ := fun x ↦ x - a₀ + 1
  let B : Finset ℕ := A.image sh
  have hinj : Set.InjOn sh (A : Set ℕ) := by
    intro x hx y hy heq
    have hx_lo : a₀ ≤ x := Finset.min'_le A x hx
    have hy_lo : a₀ ≤ y := Finset.min'_le A y hy
    dsimp [sh] at heq
    omega
  refine ⟨M, hMN, B, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hx_lo : a₀ ≤ x := Finset.min'_le A x hx
    have hx_hi : x ≤ a₁ := Finset.le_max' A x hx
    dsimp [sh, M]
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ hsum
    simp only [B, Finset.mem_coe, Finset.mem_image] at hu₁ hv₁ hu₂ hv₂
    obtain ⟨x₁, hx₁, rfl⟩ := hu₁
    obtain ⟨y₁, hy₁, rfl⟩ := hv₁
    obtain ⟨x₂, hx₂, rfl⟩ := hu₂
    obtain ⟨y₂, hy₂, rfl⟩ := hv₂
    have hx₁_lo : a₀ ≤ x₁ := Finset.min'_le A x₁ hx₁
    have hy₁_lo : a₀ ≤ y₁ := Finset.min'_le A y₁ hy₁
    have hx₂_lo : a₀ ≤ x₂ := Finset.min'_le A x₂ hx₂
    have hy₂_lo : a₀ ≤ y₂ := Finset.min'_le A y₂ hy₂
    have hxy : x₁ + x₂ = y₁ + y₂ := by dsimp [sh] at hsum; omega
    rcases hA_sid x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rw [Finset.card_image_of_injOn hinj, hA_card]
  · exact Finset.mem_image.mpr ⟨a₀, ha₀_mem, by dsimp [sh]; omega⟩
  · exact Finset.mem_image.mpr ⟨a₁, ha₁_mem, rfl⟩

end Proof

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_variants_O_one_R1.H2 := by
  rintro ⟨c₁, h1⟩ ⟨c₂, h2⟩
  let c : ℕ := max c₁ c₂ + 884
  refine ⟨c, fun N m ⟨A, hA_sub, hA_sid, hA_card⟩ ↦ ?_⟩
  by_cases hm_small : m < 882
  · have hsq : m ^ 2 ≤ 882 * m := by
      rw [sq]
      exact Nat.mul_le_mul_right m (by omega)
    have hcm : 882 * m ≤ c * m := Nat.mul_le_mul_right m (by dsimp [c]; omega)
    omega
  · push Not at hm_small
    let k : ℕ := m / 2
    have hk441 : 441 ≤ k := by dsimp [k]; omega
    have h2k_le : 2 * k ≤ A.card := by rw [hA_card]; dsimp [k]; omega
    obtain ⟨A₀, hA₀_subA, hA₀_card⟩ := Finset.exists_subset_card_eq h2k_le
    obtain ⟨M, hMN, B, hB_sub, hB_sid, hB_card, h1B, hMB⟩ :=
      pinned_sidon_of_sidon (by omega) (hA₀_subA.trans hA_sub)
        (Set.IsSidon.subset hA_sid (fun _ hx ↦ hA₀_subA hx)) hA₀_card
    have hm_le : m ≤ 2 * k + 1 := by dsimp [k]; omega
    have hmsq_le : m ^ 2 ≤ 4 * k ^ 2 + 3 * m := by
      have hsq : m ^ 2 ≤ (2 * k + 1) ^ 2 := Nat.pow_le_pow_left hm_le 2
      have hm_ge : 2 * k + 1 ≤ m + 1 := by omega
      nlinarith
    by_cases hM_sq : 4 * k ^ 2 ≤ M
    · have h3m : 3 * m ≤ c * m := Nat.mul_le_mul_right m (by dsimp [c]; omega)
      omega
    · push Not at hM_sq
      obtain ⟨hbalL, hbalR⟩ := half_balance_of_overpacked hk441 hM_sq hB_sub hB_sid hB_card
      by_cases hmid : (B.filter (fun x ↦ M / 4 < x ∧ x ≤ 3 * M / 4)).card ≤ k
      · have hbound := h1 M k hk441 hM_sq
          ⟨B, hB_sub, hB_sid, hB_card, h1B, hMB, hbalL, hbalR, hmid⟩
        have hc₁_le : c₁ * (2 * k) + 3 * m ≤ c * m := by
          have h1' : c₁ ≤ max c₁ c₂ := le_max_left _ _
          have h2' : 2 * k ≤ m := by dsimp [k]; omega
          have hm1 : c₁ * (2 * k) ≤ max c₁ c₂ * m := Nat.mul_le_mul h1' h2'
          dsimp [c]
          nlinarith
        omega
      · push Not at hmid
        have hbound := h2 M k hk441 hM_sq
          ⟨B, hB_sub, hB_sid, hB_card, h1B, hMB, hbalL, hbalR, hmid⟩
        have hc₂_le : c₂ * (2 * k) + 3 * m ≤ c * m := by
          have h1' : c₂ ≤ max c₁ c₂ := le_max_right _ _
          have h2' : 2 * k ≤ m := by dsimp [k]; omega
          have hm1 : c₂ * (2 * k) ≤ max c₁ c₂ * m := Nat.mul_le_mul h1' h2'
          dsimp [c]
          nlinarith
        omega

end OMA.R_Erdos30_erdos_30_variants_O_one_R1_H2_R1
