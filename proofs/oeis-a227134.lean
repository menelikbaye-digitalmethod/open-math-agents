import OMAStatements.S_oeis_a227134
import Mathlib

/-!
# Proof of OEIS A227134: A227134(n) + A227135(n) = A182372(n)

We prove that for every natural number `n`,
`A227134 n + A227135 n = A182372 n`.

Both sides are shown to equal
`∑ m ∈ Finset.range (n + 1), (Pz (n - m ^ 2) (2 * m) + Pz (n - m * (m + 1)) (2 * m + 1))`,
where `Pz z j` is the number of partitions of `z` into at most `j` parts (0 if `z < 0`):

1. **Partition side (`A227134 n + A227135 n`)**:
   Sorting the parts of a partition `p` of `n` in nondecreasing order turns `Good r p`
   (for `r ∈ {0, 1}`) into strict inequalities at positions of parity `1 - r`. Subtracting the
   minimal valid tuple `i ↦ (i + r) / 2 + 1` bijects `Good r` partitions of `n` with `k` parts
   to monotone `k`-tuples summing to `n - baseSum r k`. Pairing `k = 2m` and `k = 2m + 1` across
   `A227134` and `A227135` and applying the recurrence `Pz z (j + 1) = Pz z j + Pz (z - (j + 1)) (j + 1)`
   yields the target sum.

2. **Perimeter side (`A182372 n`)**:
   Decomposing a finite subset `S ⊆ {0, ..., n}` into its maximal contiguous runs `[a_i, b_i]`
   gives `perim S = ∑ i, (if a_i = b_i then a_i else a_i + b_i)`. Splitting by `0 ∉ S` (with `m`
   runs) versus `0 ∈ S` (with `m + 1` runs) and by the subset `T` of non-singleton runs (`a_i < b_i`),
   each class bijects to monotone tuples of length `m + |T|` after subtracting the minimal run
   endpoints. A finite telescoping induction over the powerset of `Finset.range r` collapses the
   sum over `T` to `Pz (n - m ^ 2) (2 * m)` (for `0 ∉ S`) and `Pz (n - m * (m + 1)) (2 * m + 1)`
   (for `0 ∈ S`).
-/

namespace OMA.A227134Proof

open OMA.S_oeis_a227134

/-! ## Section 1: Partitions into at most `j` parts and the powerset telescoping lemma -/

/-- `Pnat n j` is the number of monotone `j`-tuples of natural numbers summing to `n`. -/
def Pnat : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | n + 1, j + 1 =>
      Pnat (n + 1) j + if j + 1 ≤ n + 1 then Pnat (n + 1 - (j + 1)) (j + 1) else 0
termination_by n j => n + j

/-- Signed extension of `Pnat` to `ℤ` (0 for negative arguments). -/
def Pz (z : ℤ) (j : ℕ) : ℕ :=
  if 0 ≤ z then Pnat z.toNat j else 0

lemma Pz_ofNat (n j : ℕ) : Pz (n : ℤ) j = Pnat n j := by
  simp [Pz]

lemma Pz_neg {z : ℤ} (hz : z < 0) (j : ℕ) : Pz z j = 0 := by
  simp [Pz, not_le.mpr hz]

lemma Pz_succ (z : ℤ) (j : ℕ) :
    Pz z (j + 1) = Pz z j + Pz (z - ((j + 1 : ℕ) : ℤ)) (j + 1) := by
  by_cases hz : 0 ≤ z
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    rw [Pz_ofNat, Pz_ofNat]
    cases n with
    | zero =>
      have hneg : ((0 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) < 0 := by omega
      rw [Pz_neg hneg]
      simp [Pnat]
    | succ n =>
      conv_lhs => unfold Pnat
      by_cases hle : j + 1 ≤ n + 1
      · have hsub : ((n + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) = ((n + 1 - (j + 1) : ℕ) : ℤ) := by
          omega
        rw [if_pos hle, hsub, Pz_ofNat]
      · have hneg : ((n + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) < 0 := by omega
        rw [if_neg hle, Pz_neg hneg]
  · have hz' : z < 0 := by omega
    have hz'' : z - ((j + 1 : ℕ) : ℤ) < 0 := by omega
    rw [Pz_neg hz', Pz_neg hz', Pz_neg hz'']

/-- Key telescoping lemma over the powerset of `Finset.range r`. -/
lemma sum_Pz_powerset (k r : ℕ) (z : ℤ) :
    ∑ T ∈ (Finset.range r).powerset,
      Pz (z - ∑ i ∈ T, ((k + i + 1 : ℕ) : ℤ) - (T.card.choose 2 : ℤ)) (k + T.card) =
    Pz z (k + r) := by
  induction r generalizing k z with
  | zero =>
    simp
  | succ r ih =>
    rw [Finset.range_add_one, Finset.powerset_insert, Finset.sum_union]
    · rw [ih k z, Finset.sum_image]
      · have hstep :
            ∑ T ∈ (Finset.range r).powerset,
              Pz (z - ∑ i ∈ insert r T, ((k + i + 1 : ℕ) : ℤ) -
                ((insert r T).card.choose 2 : ℤ)) (k + (insert r T).card) =
            ∑ T ∈ (Finset.range r).powerset,
              Pz ((z - ((k + r + 1 : ℕ) : ℤ)) -
                ∑ i ∈ T, (((k + 1) + i + 1 : ℕ) : ℤ) - (T.card.choose 2 : ℤ))
                ((k + 1) + T.card) := by
          refine Finset.sum_congr rfl fun T hT => ?_
          have hrT : r ∉ T := by
            intro hmem
            have := Finset.mem_powerset.mp hT hmem
            simp at this
          rw [Finset.sum_insert hrT, Finset.card_insert_of_notMem hrT]
          have hch : ((T.card + 1).choose 2 : ℤ) = (T.card.choose 2 : ℤ) + (T.card : ℤ) := by
            have : (T.card + 1).choose 2 = T.card.choose 2 + T.card := by
              rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
            exact_mod_cast this
          have hsum :
              ∑ i ∈ T, (((k + 1) + i + 1 : ℕ) : ℤ) =
                ∑ i ∈ T, ((k + i + 1 : ℕ) : ℤ) + (T.card : ℤ) := by
            calc ∑ i ∈ T, (((k + 1) + i + 1 : ℕ) : ℤ)
                = ∑ i ∈ T, (((k + i + 1 : ℕ) : ℤ) + 1) := by
                  refine Finset.sum_congr rfl fun i _ => ?_; push_cast; ring
              _ = ∑ i ∈ T, ((k + i + 1 : ℕ) : ℤ) + ∑ _i ∈ T, (1 : ℤ) := Finset.sum_add_distrib
              _ = ∑ i ∈ T, ((k + i + 1 : ℕ) : ℤ) + (T.card : ℤ) := by simp
          rw [hch, hsum]
          have heq1 :
              z - (((k + r + 1 : ℕ) : ℤ) + ∑ i ∈ T, ((k + i + 1 : ℕ) : ℤ)) -
                ((T.card.choose 2 : ℤ) + (T.card : ℤ)) =
              z - ((k + r + 1 : ℕ) : ℤ) -
                (∑ i ∈ T, ((k + i + 1 : ℕ) : ℤ) + (T.card : ℤ)) -
                (T.card.choose 2 : ℤ) := by ring
          have heq2 : k + (T.card + 1) = (k + 1) + T.card := by omega
          rw [heq1, heq2]
        rw [hstep, ih (k + 1) (z - ((k + r + 1 : ℕ) : ℤ))]
        have hkr : k + 1 + r = k + r + 1 := by omega
        rw [hkr, ← Pz_succ, add_assoc]
      · intro T1 hT1 T2 hT2 hEq
        have hr1 : r ∉ T1 := fun h => by
          have := Finset.mem_powerset.mp hT1 h; simp at this
        have hr2 : r ∉ T2 := fun h => by
          have := Finset.mem_powerset.mp hT2 h; simp at this
        have := congrArg (fun s => s.erase r) hEq
        simpa [Finset.erase_insert hr1, Finset.erase_insert hr2] using this
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨T', _, rfl⟩
      have := Finset.mem_powerset.mp hT1 (Finset.mem_insert_self r T')
      simp at this

/-- Monotone `k`-tuples of natural numbers summing to `n`. -/
def monoTuples (n k : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k => Finset.range (n + 1)).filter
    fun f => Monotone f ∧ ∑ i, f i = n

lemma mem_monoTuples {n k : ℕ} {f : Fin k → ℕ} :
    f ∈ monoTuples n k ↔ Monotone f ∧ ∑ i, f i = n := by
  simp only [monoTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · rintro ⟨hm, hs⟩
    refine ⟨fun i => ?_, hm, hs⟩
    have hle : f i ≤ ∑ j, f j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

lemma card_monoTuples (n k : ℕ) : (monoTuples n k).card = Pnat n k := by
  suffices h : ∀ s n k, n + k = s → (monoTuples n k).card = Pnat n k from h (n + k) n k rfl
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro n k hnk
    cases n with
    | zero =>
      have huniq : monoTuples 0 k = {fun _ => 0} := by
        ext f
        rw [mem_monoTuples, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hs⟩
          funext i
          exact Finset.sum_eq_zero_iff.mp hs i (Finset.mem_univ i)
        · rintro rfl
          exact ⟨fun _ _ _ => le_rfl, by simp⟩
      rw [huniq, Finset.card_singleton, Pnat]
    | succ n =>
      cases k with
      | zero =>
        have hemp : monoTuples (n + 1) 0 = ∅ := by
          ext f
          simp [mem_monoTuples]
        rw [hemp, Finset.card_empty, Pnat]
      | succ k =>
        rw [← Finset.card_filter_add_card_filter_not (p := fun f : Fin (k + 1) → ℕ => f 0 = 0)]
        have hzero :
            ((monoTuples (n + 1) (k + 1)).filter (fun f => f 0 = 0)).card =
              (monoTuples (n + 1) k).card := by
          refine Finset.card_bij (fun f _ i => f i.succ) ?_ ?_ ?_
          · intro f hf
            simp only [Finset.mem_filter, mem_monoTuples] at hf
            rw [mem_monoTuples]
            refine ⟨fun i j hij => hf.1.1 (Fin.succ_le_succ_iff.mpr hij), ?_⟩
            have hsum := hf.1.2
            rw [Fin.sum_univ_succ, hf.2, zero_add] at hsum
            exact hsum
          · intro f1 hf1 f2 hf2 hEq
            simp only [Finset.mem_filter] at hf1 hf2
            funext i
            refine Fin.cases ?_ (fun j => congrFun hEq j) i
            rw [hf1.2, hf2.2]
          · intro g hg
            rw [mem_monoTuples] at hg
            refine ⟨Fin.cons 0 g, ?_, by funext i; simp⟩
            simp only [Finset.mem_filter, mem_monoTuples, Fin.cons_zero]
            refine ⟨⟨?_, ?_⟩, trivial⟩
            · intro i j hij
              refine Fin.cases (fun _ => Nat.zero_le _) (fun i' => ?_) i hij
              refine Fin.cases (fun h => absurd h (by simp))
                (fun j' h => hg.1 (Fin.succ_le_succ_iff.mp h)) j
            · rw [Fin.sum_univ_succ]
              simpa using hg.2
        have hpos :
            ((monoTuples (n + 1) (k + 1)).filter (fun f => ¬ f 0 = 0)).card =
              if k + 1 ≤ n + 1 then (monoTuples (n + 1 - (k + 1)) (k + 1)).card else 0 := by
          by_cases hle : k + 1 ≤ n + 1
          · rw [if_pos hle]
            refine Finset.card_bij (fun f _ i => f i - 1) ?_ ?_ ?_
            · intro f hf
              simp only [Finset.mem_filter, mem_monoTuples] at hf
              rw [mem_monoTuples]
              refine ⟨fun i j hij => Nat.sub_le_sub_right (hf.1.1 hij) 1, ?_⟩
              have hge : ∀ i : Fin (k + 1), 1 ≤ f i := fun i => by
                have h0 : 1 ≤ f 0 := Nat.pos_of_ne_zero hf.2
                exact le_trans h0 (hf.1.1 (Fin.zero_le i))
              have hsum : ∑ i : Fin (k + 1), (f i - 1) + (k + 1) = ∑ i : Fin (k + 1), f i := by
                calc ∑ i : Fin (k + 1), (f i - 1) + (k + 1)
                    = ∑ i : Fin (k + 1), (f i - 1) + ∑ _i : Fin (k + 1), (1 : ℕ) := by simp
                  _ = ∑ i : Fin (k + 1), (f i - 1 + 1) := (Finset.sum_add_distrib).symm
                  _ = ∑ i : Fin (k + 1), f i := Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hge i)
              omega
            · intro f1 hf1 f2 hf2 hEq
              simp only [Finset.mem_filter, mem_monoTuples] at hf1 hf2
              funext i
              have h1 : 1 ≤ f1 i := le_trans (Nat.pos_of_ne_zero hf1.2) (hf1.1.1 (Fin.zero_le i))
              have h2 : 1 ≤ f2 i := le_trans (Nat.pos_of_ne_zero hf2.2) (hf2.1.1 (Fin.zero_le i))
              have hi := congrFun hEq i
              omega
            · intro g hg
              rw [mem_monoTuples] at hg
              refine ⟨fun i => g i + 1, ?_, by funext i; simp⟩
              simp only [Finset.mem_filter, mem_monoTuples]
              refine ⟨⟨fun i j hij => Nat.add_le_add_right (hg.1 hij) 1, ?_⟩, by simp⟩
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul, mul_one, hg.2]
              omega
          · rw [if_neg hle, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro f hf hne
            rw [mem_monoTuples] at hf
            have hge : ∀ i : Fin (k + 1), 1 ≤ f i := fun i =>
              le_trans (Nat.pos_of_ne_zero hne) (hf.1 (Fin.zero_le i))
            have hlb : k + 1 ≤ ∑ i : Fin (k + 1), f i := by
              calc k + 1 = ∑ _i : Fin (k + 1), (1 : ℕ) := by simp
                _ ≤ ∑ i : Fin (k + 1), f i := Finset.sum_le_sum fun i _ => hge i
            omega
        rw [hzero, hpos, Pnat]
        have ih1 := ih (n + 1 + k) (by omega) (n + 1) k rfl
        rw [ih1]
        by_cases hle : k + 1 ≤ n + 1
        · rw [if_pos hle, if_pos hle]
          have ih2 := ih (n + 1 - (k + 1) + (k + 1)) (by omega) (n + 1 - (k + 1)) (k + 1) rfl
          rw [ih2]
        · rw [if_neg hle, if_neg hle]

/-! ## Section 2: Partition side (`A227134 n + A227135 n`) -/

lemma monotone_of_step {k : ℕ} {f : Fin k → ℕ}
    (h : ∀ (t : ℕ) (ht : t + 1 < k), f ⟨t, by omega⟩ ≤ f ⟨t + 1, ht⟩) : Monotone f := by
  intro i j hij
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  have hrec : ∀ d (a : ℕ) (ha : a + d < k), f ⟨a, by omega⟩ ≤ f ⟨a + d, ha⟩ := by
    intro d
    induction d with
    | zero => intro a ha; exact le_rfl
    | succ d ih =>
      intro a ha
      exact le_trans (ih a (by omega)) (h (a + d) ha)
  have h1 := hrec d i.val (by omega)
  have hi : (⟨i.val, by omega⟩ : Fin k) = i := Fin.ext rfl
  have hj : (⟨i.val + d, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
  rwa [hi, hj] at h1

lemma strictMono_of_step {k : ℕ} {f : Fin k → ℕ}
    (h : ∀ (t : ℕ) (ht : t + 1 < k), f ⟨t, by omega⟩ < f ⟨t + 1, ht⟩) : StrictMono f := by
  intro i j hij
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
  have hrec : ∀ d (a : ℕ) (ha : a + 1 + d < k), f ⟨a, by omega⟩ < f ⟨a + 1 + d, ha⟩ := by
    intro d
    induction d with
    | zero => intro a ha; exact h a ha
    | succ d ih =>
      intro a ha
      exact lt_trans (ih a (by omega)) (h (a + 1 + d) ha)
  have h1 := hrec d i.val (by omega)
  have hi : (⟨i.val, by omega⟩ : Fin k) = i := Fin.ext rfl
  have hj : (⟨i.val + 1 + d, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
  rwa [hi, hj] at h1

/-- Minimal `i`-th part (0-indexed) in a `Good r` partition. -/
def base (r i : ℕ) : ℕ := (i + r) / 2 + 1

/-- Sum of the first `k` minimal parts for `Good r`. -/
def baseSum (r k : ℕ) : ℕ := ∑ i ∈ Finset.range k, base r i

lemma base_succ (r i : ℕ) :
    base r (i + 1) = base r i + if (i + r) % 2 = 1 then 1 else 0 := by
  unfold base
  split_ifs <;> omega

lemma baseSum_zero_even (m : ℕ) : baseSum 0 (2 * m) = m * (m + 1) := by
  induction m with
  | zero => simp [baseSum]
  | succ m ih =>
    have h1 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [baseSum, h1, Finset.sum_range_succ, Finset.sum_range_succ, ← baseSum, ih]
    unfold base
    have ha : (2 * m + 0) / 2 + 1 = m + 1 := by omega
    have hb : (2 * m + 1 + 0) / 2 + 1 = m + 1 := by omega
    rw [ha, hb]
    ring

lemma baseSum_zero_odd (m : ℕ) : baseSum 0 (2 * m + 1) = (m + 1) ^ 2 := by
  rw [baseSum, Finset.sum_range_succ, ← baseSum, baseSum_zero_even]
  unfold base
  have ha : (2 * m + 0) / 2 + 1 = m + 1 := by omega
  rw [ha]
  ring

lemma baseSum_one_zero : baseSum 1 0 = 0 := by
  simp [baseSum]

lemma baseSum_one_odd (m : ℕ) : baseSum 1 (2 * m + 1) = m * (m + 1) + (2 * m + 1) := by
  induction m with
  | zero => simp [baseSum, base]
  | succ m ih =>
    have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
    rw [baseSum, h1, Finset.sum_range_succ, Finset.sum_range_succ, ← baseSum, ih]
    unfold base
    have ha : (2 * m + 1 + 1) / 2 + 1 = m + 2 := by omega
    have hb : (2 * m + 1 + 1 + 1) / 2 + 1 = m + 2 := by omega
    rw [ha, hb]
    ring

lemma baseSum_one_even (m : ℕ) : baseSum 1 (2 * m + 2) = (m + 1) ^ 2 + (2 * m + 2) := by
  rw [baseSum, Finset.sum_range_succ, ← baseSum, baseSum_one_odd]
  unfold base
  have ha : (2 * m + 1 + 1) / 2 + 1 = m + 2 := by omega
  rw [ha]
  ring

/-- Helper: count of elements strictly less than `v i` in `List.ofFn v` for a monotone `v`. -/
lemma multiset_filter_lt_ofFn {k : ℕ} {v : Fin k → ℕ} (hv : Monotone v)
    (i : Fin k) (hmin : ∀ j : Fin k, j < i → v j < v i) :
    ((List.ofFn v : Multiset ℕ).filter (· < v i)).card = i.val := by
  rw [Multiset.filter_coe, Multiset.coe_card]
  have hlen :
      ((List.ofFn v).filter (fun x => decide (x < v i))).length =
        (Finset.univ.filter (fun j : Fin k => v j < v i)).card := by
    rw [← List.countP_eq_length_filter]
    have hmap : ∀ (l : List (Fin k)),
        (l.map v).countP (fun x => decide (x < v i)) =
          l.countP (fun j => decide (v j < v i)) := by
      intro l; induction l with
      | nil => rfl
      | cons a t iht => simp [List.countP_cons, iht]
    rw [List.ofFn_eq_map, hmap, List.countP_eq_length_filter]
    have hnd : ((List.finRange k).filter (fun j => decide (v j < v i))).Nodup :=
      (List.nodup_finRange k).filter _
    have hto :
        ((List.finRange k).filter (fun j => decide (v j < v i))).toFinset =
          Finset.univ.filter (fun j : Fin k => v j < v i) := by
      ext j; simp
    rw [← hto, List.toFinset_card_of_nodup hnd]
  rw [hlen]
  have hset : Finset.univ.filter (fun j : Fin k => v j < v i) =
      Finset.univ.filter (fun j : Fin k => j < i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt
      by_contra hge
      have hle : i ≤ j := le_of_not_gt hge
      exact not_lt_of_ge (hv hle) hlt
    · exact hmin j
  rw [hset]
  have himg : (Finset.univ.filter (fun j : Fin k => j < i)).image Fin.val = Finset.range i.val := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hx; exact ⟨⟨x, lt_trans hx i.isLt⟩, hx, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

/-- Helper: count of occurrences of `x` in `List.ofFn v`. -/
lemma multiset_count_ofFn {k : ℕ} (v : Fin k → ℕ) (x : ℕ) :
    (List.ofFn v : Multiset ℕ).count x = (Finset.univ.filter (fun j : Fin k => v j = x)).card := by
  rw [Multiset.coe_count, List.count_eq_countP]
  have hmap : ∀ (l : List (Fin k)),
      (l.map v).countP (· == x) = l.countP (fun j => v j == x) := by
    intro l; induction l with
    | nil => rfl
    | cons a t iht => simp [List.countP_cons, iht]
  rw [List.ofFn_eq_map, hmap, List.countP_eq_length_filter]
  have hnd : ((List.finRange k).filter (fun j => v j == x)).Nodup :=
    (List.nodup_finRange k).filter _
  have hto :
      ((List.finRange k).filter (fun j => v j == x)).toFinset =
        Finset.univ.filter (fun j : Fin k => v j = x) := by
    ext j; simp
  rw [← hto, List.toFinset_card_of_nodup hnd]

/-- Helper: two sorted lists with the same underlying multiset are equal. -/
lemma list_eq_of_perm_of_pairwise {l1 l2 : List ℕ}
    (hp : l1.Perm l2) (h1 : l1.Pairwise (· ≤ ·)) (h2 : l2.Pairwise (· ≤ ·)) : l1 = l2 :=
  hp.eq_of_pairwise (fun _ _ _ _ hab hba => le_antisymm hab hba) h1 h2

/-- Helper: `Good r` for a partition with sorted parts `v : Fin k → ℕ` is equivalent to
strict increase whenever `(i + r) % 2 = 1`. -/
lemma good_iff_strict_step {r k : ℕ} (hr : r < 2) {v : Fin k → ℕ} (hv : Monotone v) :
    (∀ x ∈ (List.ofFn v : Multiset ℕ),
      (List.ofFn v : Multiset ℕ).count x ≤ 2 ∧
      ((List.ofFn v : Multiset ℕ).count x = 2 →
        ((List.ofFn v : Multiset ℕ).filter (· < x)).card % 2 = r)) ↔
    (∀ (i : Fin k) (h : i.val + 1 < k), (i.val + r) % 2 = 1 → v i < v ⟨i.val + 1, h⟩) := by
  constructor
  · intro hgood i hi hpar
    by_contra hnotlt
    have heq : v i = v ⟨i.val + 1, hi⟩ :=
      le_antisymm (hv (Fin.mk_le_mk.mpr (Nat.le_succ i.val))) (le_of_not_gt hnotlt)
    have hmem : v i ∈ (List.ofFn v : Multiset ℕ) := by
      simp [List.mem_ofFn]
    obtain ⟨hle2, hpar2⟩ := hgood (v i) hmem
    have hcnt_ge : 2 ≤ (List.ofFn v : Multiset ℕ).count (v i) := by
      rw [multiset_count_ofFn]
      have hsub : ({i, ⟨i.val + 1, hi⟩} : Finset (Fin k)) ⊆
          Finset.univ.filter (fun j : Fin k => v j = v i) := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hj with rfl | rfl
        · rfl
        · exact heq.symm
      calc 2 = ({i, ⟨i.val + 1, hi⟩} : Finset (Fin k)).card := by
            rw [Finset.card_pair]
            intro h
            have hv' : i.val = i.val + 1 := congrArg Fin.val h
            omega
        _ ≤ _ := Finset.card_le_card hsub
    have hcnt2 : (List.ofFn v : Multiset ℕ).count (v i) = 2 := le_antisymm hle2 hcnt_ge
    have hmin : ∀ j : Fin k, j < i → v j < v i := by
      intro j hj
      by_contra hge
      have hvj : v j = v i := le_antisymm (hv (le_of_lt hj)) (le_of_not_gt hge)
      have hsub : ({j, i, ⟨i.val + 1, hi⟩} : Finset (Fin k)) ⊆
          Finset.univ.filter (fun t : Fin k => v t = v i) := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases ht with rfl | rfl | rfl
        · exact hvj
        · rfl
        · exact heq.symm
      have hcard3 : ({j, i, ⟨i.val + 1, hi⟩} : Finset (Fin k)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · intro h; have hv' : i.val = i.val + 1 := congrArg Fin.val h; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨ne_of_lt hj, fun h => ?_⟩
          have hv' : j.val = i.val + 1 := congrArg Fin.val h
          have hjlt : j.val < i.val := hj
          omega
      have h3 : 3 ≤ (List.ofFn v : Multiset ℕ).count (v i) := by
        rw [multiset_count_ofFn, ← hcard3]
        exact Finset.card_le_card hsub
      omega
    have hflt := multiset_filter_lt_ofFn hv i hmin
    have hmod := hpar2 hcnt2
    rw [hflt] at hmod
    omega
  · intro hstep x hx
    have hx' : ∃ i : Fin k, v i = x := by
      simpa [List.mem_ofFn] using hx
    set S : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => v j = x) with hSdef
    have hScnt : (List.ofFn v : Multiset ℕ).count x = S.card := multiset_count_ofFn v x
    have hSne : S.Nonempty := by
      rcases hx' with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    set i : Fin k := S.min' hSne with hidef
    have hiS : i ∈ S := Finset.min'_mem S hSne
    have hvi : v i = x := (Finset.mem_filter.mp hiS).2
    have hmin : ∀ j : Fin k, j < i → v j < v i := by
      intro j hj
      refine lt_of_le_of_ne (hv (le_of_lt hj)) fun heq => ?_
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq.trans hvi⟩
      exact not_le_of_gt hj (Finset.min'_le S j hjS)
    have hle2 : (List.ofFn v : Multiset ℕ).count x ≤ 2 := by
      rw [hScnt]
      by_contra hgt
      have h3 : 3 ≤ S.card := by omega
      have hmax_ge : i.val + 2 < k := by
        by_contra hlt
        have hsub : S ⊆ {i} ∪ Finset.univ.filter (fun j : Fin k => i.val < j.val) := by
          intro j hj
          have hle : i ≤ j := Finset.min'_le S j hj
          rcases eq_or_lt_of_le hle with rfl | hgt'
          · simp
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt'⟩)
        have hcard_tail : (Finset.univ.filter (fun j : Fin k => i.val < j.val)).card ≤ 1 := by
          by_cases h1 : i.val + 1 < k
          · have hsub2 : Finset.univ.filter (fun j : Fin k => i.val < j.val) ⊆ {⟨i.val + 1, h1⟩} := by
              intro j hj
              have hjgt : i.val < j.val := (Finset.mem_filter.mp hj).2
              rw [Finset.mem_singleton]
              exact Fin.ext (by dsimp; omega)
            exact le_trans (Finset.card_le_card hsub2) (by simp)
          · have hemp : Finset.univ.filter (fun j : Fin k => i.val < j.val) = ∅ := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false]; omega
            rw [hemp, Finset.card_empty]
            exact Nat.zero_le 1
        have := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        simp only [Finset.card_singleton] at this
        omega
      set mS : Fin k := S.max' hSne with hmSdef
      have hmaxS : mS ∈ S := Finset.max'_mem S hSne
      have hmax_val : i.val + 2 ≤ mS.val := by
        have hsub : S ⊆ Finset.univ.filter (fun j : Fin k => i.val ≤ j.val ∧ j.val ≤ mS.val) := by
          intro j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, Finset.min'_le S j hj, Finset.le_max' S j hj⟩
        have hcard_Icc :
            (Finset.univ.filter (fun j : Fin k => i.val ≤ j.val ∧ j.val ≤ mS.val)).card ≤
              mS.val - i.val + 1 := by
          have himg : (Finset.univ.filter (fun j : Fin k => i.val ≤ j.val ∧ j.val ≤ mS.val)).image Fin.val ⊆
              Finset.Icc i.val mS.val := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
            exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hj).2
          calc _ = ((Finset.univ.filter _).image Fin.val).card :=
                (Finset.card_image_of_injective _ Fin.val_injective).symm
            _ ≤ (Finset.Icc i.val mS.val).card := Finset.card_le_card himg
            _ = mS.val + 1 - i.val := Nat.card_Icc _ _
            _ ≤ mS.val - i.val + 1 := by omega
        have := le_trans (Finset.card_le_card hsub) hcard_Icc
        omega
      have hvmax : v mS = x := (Finset.mem_filter.mp hmaxS).2
      let i1 : Fin k := ⟨i.val + 1, by omega⟩
      let i2 : Fin k := ⟨i.val + 2, hmax_ge⟩
      have h1 : v i1 = x :=
        le_antisymm (hvmax ▸ hv (show i1 ≤ mS from Fin.le_def.mpr (by dsimp [i1]; omega)))
          (hvi ▸ hv (show i ≤ i1 from Fin.le_def.mpr (by dsimp [i1]; omega)))
      have h2 : v i2 = x :=
        le_antisymm (hvmax ▸ hv (show i2 ≤ mS from Fin.le_def.mpr (by dsimp [i2]; omega)))
          (hvi ▸ hv (show i ≤ i2 from Fin.le_def.mpr (by dsimp [i2]; omega)))
      by_cases hp : (i.val + r) % 2 = 1
      · have hlt := hstep i (by omega) hp
        change v i < v i1 at hlt
        omega
      · have hp1 : (i1.val + r) % 2 = 1 := by dsimp [i1]; omega
        have hlt := hstep i1 (by dsimp [i1]; omega) hp1
        have hfin : (⟨i1.val + 1, by dsimp [i1]; omega⟩ : Fin k) = i2 := Fin.ext (by dsimp [i1, i2])
        rw [hfin] at hlt
        omega
    refine ⟨hle2, fun hcnt2 => ?_⟩
    rw [← hvi, multiset_filter_lt_ofFn hv i hmin]
    have hS2 : S.card = 2 := by rw [← hScnt, hcnt2]
    have hhi : i.val + 1 < k := by
      by_contra hlt
      have hsub : S ⊆ {i} := by
        intro j hj
        have hle : i.val ≤ j.val := Finset.min'_le S j hj
        rw [Finset.mem_singleton]
        exact Fin.ext (by omega)
      have h1 : S.card ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
      omega
    have hv1 : v ⟨i.val + 1, hhi⟩ = x := by
      have hne : (S.erase i).Nonempty := by
        refine Finset.card_pos.mp ?_
        rw [Finset.card_erase_of_mem hiS]
        omega
      rcases hne with ⟨j, hj⟩
      have hjS : j ∈ S := Finset.mem_of_mem_erase hj
      have hjne : j ≠ i := Finset.ne_of_mem_erase hj
      have hjgt : i.val < j.val :=
        lt_of_le_of_ne (Finset.min'_le S j hjS) (fun h => hjne (Fin.ext h).symm)
      have hvj : v j = x := (Finset.mem_filter.mp hjS).2
      exact le_antisymm (hvj ▸ hv (Fin.mk_le_mk.mpr hjgt))
        (hvi ▸ hv (Fin.mk_le_mk.mpr (Nat.le_succ i.val)))
    by_contra hmod
    have hp : (i.val + r) % 2 = 1 := by omega
    have hlt := hstep i hhi hp
    omega

/-- Counting `Good r` partitions of `n` with exactly `k` parts. -/
lemma card_good_parts_eq (r : ℕ) (hr : r < 2) (n k : ℕ) :
    (Finset.univ.filter fun p : n.Partition => Good r p ∧ p.parts.card = k).card =
      Pz ((n : ℤ) - (baseSum r k : ℤ)) k := by
  by_cases hle : baseSum r k ≤ n
  · have hsub : (n : ℤ) - (baseSum r k : ℤ) = ((n - baseSum r k : ℕ) : ℤ) := by omega
    rw [hsub, Pz_ofNat, ← card_monoTuples]
    symm
    refine Finset.card_bij
      (fun u hu =>
        ⟨(List.ofFn (fun i : Fin k => u i + base r i.val) : Multiset ℕ),
          by
            intro x hx
            simp only [Multiset.mem_coe, List.mem_ofFn] at hx
            rcases hx with ⟨i, rfl⟩
            unfold base; omega,
          by
            rw [mem_monoTuples] at hu
            simp only [Multiset.sum_coe, List.sum_ofFn, Finset.sum_add_distrib, hu.2]
            have hbase : ∑ i : Fin k, base r i.val = baseSum r k := by
              rw [baseSum, Fin.sum_univ_eq_sum_range]
            rw [hbase]
            omega⟩) ?_ ?_ ?_
    · intro u hu
      rw [mem_monoTuples] at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hcard : ((List.ofFn (fun i : Fin k => u i + base r i.val) : Multiset ℕ)).card = k := by
        simp
      refine ⟨?_, hcard⟩
      have hv : Monotone (fun i : Fin k => u i + base r i.val) := by
        intro i j hij
        dsimp only
        have h1 : u i ≤ u j := hu.1 hij
        have h2 : base r i.val ≤ base r j.val := by
          unfold base; exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.add_le_add_right hij r)) 1
        omega
      rw [Good, good_iff_strict_step hr hv]
      intro i hi hpar
      dsimp only
      have h1 : u i ≤ u ⟨i.val + 1, hi⟩ := hu.1 (Fin.mk_le_mk.mpr (Nat.le_succ i.val))
      have h2 := base_succ r i.val
      rw [if_pos hpar] at h2
      omega
    · intro u1 hu1 u2 hu2 hEq
      rw [mem_monoTuples] at hu1 hu2
      have hms : (List.ofFn (fun i : Fin k => u1 i + base r i.val) : Multiset ℕ) =
          (List.ofFn (fun i : Fin k => u2 i + base r i.val) : Multiset ℕ) :=
        congrArg Nat.Partition.parts hEq
      have hs1 : (List.ofFn (fun i : Fin k => u1 i + base r i.val)).Pairwise (· ≤ ·) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.getElem_ofFn]
        have h1 : u1 ⟨i, by simpa using hi⟩ ≤ u1 ⟨j, by simpa using hj⟩ :=
          hu1.1 (Fin.mk_le_mk.mpr (le_of_lt hij))
        have h2 : base r i ≤ base r j := by
          unfold base; exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.add_le_add_right (le_of_lt hij) r)) 1
        omega
      have hs2 : (List.ofFn (fun i : Fin k => u2 i + base r i.val)).Pairwise (· ≤ ·) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.getElem_ofFn]
        have h1 : u2 ⟨i, by simpa using hi⟩ ≤ u2 ⟨j, by simpa using hj⟩ :=
          hu2.1 (Fin.mk_le_mk.mpr (le_of_lt hij))
        have h2 : base r i ≤ base r j := by
          unfold base; exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.add_le_add_right (le_of_lt hij) r)) 1
        omega
      have hlist : List.ofFn (fun i : Fin k => u1 i + base r i.val) =
          List.ofFn (fun i : Fin k => u2 i + base r i.val) :=
        list_eq_of_perm_of_pairwise (Multiset.coe_eq_coe.mp hms) hs1 hs2
      funext i
      have hget : (List.ofFn (fun j : Fin k => u1 j + base r j.val))[i.val]'(by simp) =
          (List.ofFn (fun j : Fin k => u2 j + base r j.val))[i.val]'(by simp) := by
        simp [hlist]
      simp only [List.getElem_ofFn, Fin.eta] at hget
      omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨hgood, hcard⟩
      let L := p.parts.sort (· ≤ ·)
      have hLlen : L.length = k := by
        rw [Multiset.length_sort, hcard]
      let v : Fin k → ℕ := fun i => L[i.val]'(by omega)
      have hLofFn : List.ofFn v = L := by
        refine List.ext_getElem (by simp [hLlen]) fun i hi1 hi2 => ?_
        simp [v]
      have hms : (List.ofFn v : Multiset ℕ) = p.parts := by
        rw [hLofFn]
        exact p.parts.sort_eq (· ≤ ·)
      have hv : Monotone v := by
        intro i j hij
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · have hpL : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort p.parts (· ≤ ·)
          exact List.pairwise_iff_getElem.mp hpL i.val j.val (by omega) (by omega) hlt
      have hpos : ∀ i : Fin k, 0 < v i := fun i => by
        have hmem : v i ∈ p.parts := by
          rw [← hms]; simp [List.mem_ofFn]
        exact p.parts_pos hmem
      have hstep : ∀ (i : Fin k) (h : i.val + 1 < k), (i.val + r) % 2 = 1 → v i < v ⟨i.val + 1, h⟩ := by
        rw [← good_iff_strict_step hr hv, hms]
        exact hgood
      have hge_base : ∀ (i : ℕ) (hi : i < k), base r i ≤ v ⟨i, hi⟩ := by
        intro i
        induction i with
        | zero =>
          intro hi
          have := hpos ⟨0, hi⟩
          unfold base; omega
        | succ i ihi =>
          intro hi
          have hprev := ihi (by omega)
          rw [base_succ]
          by_cases hp : (i + r) % 2 = 1
          · rw [if_pos hp]
            have hlt := hstep ⟨i, by omega⟩ hi hp
            dsimp only at hlt
            omega
          · rw [if_neg hp]
            have hle' : v ⟨i, by omega⟩ ≤ v ⟨i + 1, hi⟩ := hv (Fin.mk_le_mk.mpr (Nat.le_succ i))
            omega
      let u : Fin k → ℕ := fun i => v i - base r i.val
      have hu_add : ∀ i : Fin k, u i + base r i.val = v i := fun i =>
        Nat.sub_add_cancel (hge_base i.val i.isLt)
      have hu_mono : Monotone u := by
        refine monotone_of_step fun t ht => ?_
        have hbt := base_succ r t
        have ha1 := hu_add ⟨t, by omega⟩
        have ha2 := hu_add ⟨t + 1, ht⟩
        dsimp only at ha1 ha2
        by_cases hp : (t + r) % 2 = 1
        · rw [if_pos hp] at hbt
          have hlt := hstep ⟨t, by omega⟩ ht hp
          dsimp only at hlt
          omega
        · rw [if_neg hp] at hbt
          have hle' : v ⟨t, by omega⟩ ≤ v ⟨t + 1, ht⟩ := hv (Fin.mk_le_mk.mpr (Nat.le_succ t))
          omega
      have hu_sum : ∑ i : Fin k, u i = n - baseSum r k := by
        have htot : ∑ i : Fin k, u i + baseSum r k = n := by
          have hbase : baseSum r k = ∑ i : Fin k, base r i.val := by
            rw [baseSum, Fin.sum_univ_eq_sum_range]
          rw [hbase, ← Finset.sum_add_distrib]
          calc ∑ i : Fin k, (u i + base r i.val) = ∑ i : Fin k, v i :=
                Finset.sum_congr rfl fun i _ => hu_add i
            _ = (List.ofFn v : Multiset ℕ).sum := by simp [List.sum_ofFn]
            _ = p.parts.sum := by rw [hms]
            _ = n := p.parts_sum
        omega
      refine ⟨u, mem_monoTuples.mpr ⟨hu_mono, hu_sum⟩, ?_⟩
      apply Nat.Partition.ext
      simp only [hu_add]
      exact hms
  · have hneg : (n : ℤ) - (baseSum r k : ℤ) < 0 := by omega
    rw [Pz_neg hneg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ ⟨hgood, hcard⟩
    let L := p.parts.sort (· ≤ ·)
    have hLlen : L.length = k := by rw [Multiset.length_sort, hcard]
    let v : Fin k → ℕ := fun i => L[i.val]'(by omega)
    have hLofFn : List.ofFn v = L :=
      List.ext_getElem (by simp [hLlen]) fun i _ _ => by simp [v]
    have hms : (List.ofFn v : Multiset ℕ) = p.parts := by
      rw [hLofFn]; exact p.parts.sort_eq (· ≤ ·)
    have hv : Monotone v := by
      intro i j hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hpL : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort p.parts (· ≤ ·)
        exact List.pairwise_iff_getElem.mp hpL i.val j.val (by omega) (by omega) hlt
    have hpos : ∀ i : Fin k, 0 < v i := fun i => by
      have hmem : v i ∈ p.parts := by rw [← hms]; simp [List.mem_ofFn]
      exact p.parts_pos hmem
    have hstep : ∀ (i : Fin k) (h : i.val + 1 < k), (i.val + r) % 2 = 1 → v i < v ⟨i.val + 1, h⟩ := by
      rw [← good_iff_strict_step hr hv, hms]
      exact hgood
    have hge_base : ∀ (i : ℕ) (hi : i < k), base r i ≤ v ⟨i, hi⟩ := by
      intro i
      induction i with
      | zero => intro hi; have := hpos ⟨0, hi⟩; unfold base; omega
      | succ i ihi =>
        intro hi
        have hprev := ihi (by omega)
        rw [base_succ]
        by_cases hp : (i + r) % 2 = 1
        · rw [if_pos hp]; have hlt := hstep ⟨i, by omega⟩ hi hp; dsimp only at hlt; omega
        · rw [if_neg hp]; have : v ⟨i, by omega⟩ ≤ v ⟨i + 1, hi⟩ := hv (Fin.mk_le_mk.mpr (Nat.le_succ i)); omega
    have hsum_le : baseSum r k ≤ n := by
      calc baseSum r k = ∑ i : Fin k, base r i.val := by rw [baseSum, Fin.sum_univ_eq_sum_range]
        _ ≤ ∑ i : Fin k, v i := Finset.sum_le_sum fun i _ => hge_base i.val i.isLt
        _ = (List.ofFn v : Multiset ℕ).sum := by simp [List.sum_ofFn]
        _ = p.parts.sum := by rw [hms]
        _ = n := p.parts_sum
    exact hle hsum_le

/-- Exact formula for `A227134 n + A227135 n`. -/
lemma partition_side (n : ℕ) :
    A227134 n + A227135 n =
      ∑ m ∈ Finset.range (n + 1),
        (Pz ((n : ℤ) - ((m ^ 2 : ℕ) : ℤ)) (2 * m) +
         Pz ((n : ℤ) - ((m * (m + 1) : ℕ) : ℤ)) (2 * m + 1)) := by
  have hcard_le : ∀ p : n.Partition, p.parts.card < 2 * (n + 1) := fun p => by
    have hms_le : ∀ s : Multiset ℕ, (∀ x ∈ s, 0 < x) → s.card ≤ s.sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hpos
        have ha : 0 < a := hpos a (Multiset.mem_cons_self a s)
        have hs := ih fun x hx => hpos x (Multiset.mem_cons_of_mem hx)
        simp only [Multiset.card_cons, Multiset.sum_cons]
        omega
    have h1 : p.parts.card ≤ p.parts.sum := hms_le p.parts (fun x hx => p.parts_pos hx)
    rw [p.parts_sum] at h1
    omega
  have hsum_r : ∀ r : ℕ, r < 2 →
      (Finset.univ.filter fun p : n.Partition => Good r p).card =
        ∑ k ∈ Finset.range (2 * (n + 1)), Pz ((n : ℤ) - (baseSum r k : ℤ)) k := by
    intro r hr
    have hpart :
        (Finset.univ.filter fun p : n.Partition => Good r p).card =
          ∑ k ∈ Finset.range (2 * (n + 1)),
            (Finset.univ.filter fun p : n.Partition => Good r p ∧ p.parts.card = k).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range]
        constructor
        · intro hg; exact ⟨p.parts.card, hcard_le p, hg, rfl⟩
        · rintro ⟨_, _, hg, _⟩; exact hg
      · intro k1 _ k2 _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    rw [hpart]
    exact Finset.sum_congr rfl fun k _ => card_good_parts_eq r hr n k
  rw [A227134, A227135, hsum_r 0 (by omega), hsum_r 1 (by omega)]
  have hpair : ∀ f : ℕ → ℕ, ∀ M : ℕ,
      ∑ k ∈ Finset.range (2 * M), f k = ∑ m ∈ Finset.range M, (f (2 * m) + f (2 * m + 1)) := by
    intro f M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ, add_assoc]
  rw [hpair _ (n + 1)]
  have hshift :
      ∑ k ∈ Finset.range (2 * (n + 1)), Pz ((n : ℤ) - (baseSum 1 k : ℤ)) k =
        Pz (n : ℤ) 0 +
          ∑ m ∈ Finset.range (n + 1),
            (Pz ((n : ℤ) - (baseSum 1 (2 * m + 1) : ℤ)) (2 * m + 1) +
             Pz ((n : ℤ) - (baseSum 1 (2 * m + 2) : ℤ)) (2 * m + 2)) := by
    have hlast : Pz ((n : ℤ) - (baseSum 1 (2 * (n + 1)) : ℤ)) (2 * (n + 1)) = 0 := by
      have hb : baseSum 1 (2 * (n + 1)) = (n + 1) ^ 2 + (2 * n + 2) := by
        simpa [show 2 * n + 2 = 2 * (n + 1) by omega] using baseSum_one_even n
      have hneg : (n : ℤ) - (baseSum 1 (2 * (n + 1)) : ℤ) < 0 := by
        rw [hb]; push_cast; nlinarith
      exact Pz_neg hneg _
    have hadd1 :
        ∑ k ∈ Finset.range (2 * (n + 1) + 1), Pz ((n : ℤ) - (baseSum 1 k : ℤ)) k =
          ∑ k ∈ Finset.range (2 * (n + 1)), Pz ((n : ℤ) - (baseSum 1 k : ℤ)) k := by
      rw [Finset.sum_range_succ, hlast, add_zero]
    rw [← hadd1, Finset.sum_range_succ', baseSum_one_zero]
    simp only [Nat.cast_zero, sub_zero]
    rw [add_comm]
    congr 1
    exact hpair (fun k => Pz ((n : ℤ) - (baseSum 1 (k + 1) : ℤ)) (k + 1)) (n + 1)
  rw [hshift]
  have hcomb :
      ∑ m ∈ Finset.range (n + 1),
        (Pz ((n : ℤ) - (baseSum 0 (2 * m) : ℤ)) (2 * m) +
         Pz ((n : ℤ) - (baseSum 0 (2 * m + 1) : ℤ)) (2 * m + 1)) +
      (Pz (n : ℤ) 0 +
       ∑ m ∈ Finset.range (n + 1),
         (Pz ((n : ℤ) - (baseSum 1 (2 * m + 1) : ℤ)) (2 * m + 1) +
          Pz ((n : ℤ) - (baseSum 1 (2 * m + 2) : ℤ)) (2 * m + 2))) =
      Pz (n : ℤ) 0 +
      ∑ m ∈ Finset.range (n + 1),
        (Pz ((n : ℤ) - ((m * (m + 1) : ℕ) : ℤ)) (2 * m + 1) +
         Pz ((n : ℤ) - (((m + 1) ^ 2 : ℕ) : ℤ)) (2 * (m + 1))) := by
    have h1 :
        (∑ m ∈ Finset.range (n + 1),
          (Pz ((n : ℤ) - (baseSum 0 (2 * m) : ℤ)) (2 * m) +
           Pz ((n : ℤ) - (baseSum 0 (2 * m + 1) : ℤ)) (2 * m + 1))) +
        (∑ m ∈ Finset.range (n + 1),
          (Pz ((n : ℤ) - (baseSum 1 (2 * m + 1) : ℤ)) (2 * m + 1) +
           Pz ((n : ℤ) - (baseSum 1 (2 * m + 2) : ℤ)) (2 * m + 2))) =
        ∑ m ∈ Finset.range (n + 1),
          (Pz ((n : ℤ) - ((m * (m + 1) : ℕ) : ℤ)) (2 * m + 1) +
           Pz ((n : ℤ) - (((m + 1) ^ 2 : ℕ) : ℤ)) (2 * (m + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [baseSum_zero_even, baseSum_zero_odd, baseSum_one_odd, baseSum_one_even]
      have hA :
          Pz ((n : ℤ) - ((m * (m + 1) : ℕ) : ℤ)) (2 * m) +
          Pz ((n : ℤ) - ((m * (m + 1) + (2 * m + 1) : ℕ) : ℤ)) (2 * m + 1) =
          Pz ((n : ℤ) - ((m * (m + 1) : ℕ) : ℤ)) (2 * m + 1) := by
        have harg : (n : ℤ) - ((m * (m + 1) + (2 * m + 1) : ℕ) : ℤ) =
            ((n : ℤ) - ((m * (m + 1) : ℕ) : ℤ)) - ((2 * m + 1 : ℕ) : ℤ) := by
          push_cast; ring
        rw [harg, ← Pz_succ]
      have hB :
          Pz ((n : ℤ) - (((m + 1) ^ 2 : ℕ) : ℤ)) (2 * m + 1) +
          Pz ((n : ℤ) - (((m + 1) ^ 2 + (2 * m + 2) : ℕ) : ℤ)) (2 * m + 2) =
          Pz ((n : ℤ) - (((m + 1) ^ 2 : ℕ) : ℤ)) (2 * (m + 1)) := by
        have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        have harg : (n : ℤ) - (((m + 1) ^ 2 + (2 * m + 2) : ℕ) : ℤ) =
            ((n : ℤ) - (((m + 1) ^ 2 : ℕ) : ℤ)) - (((2 * m + 1) + 1 : ℕ) : ℤ) := by
          push_cast; ring
        rw [h2m, harg, ← Pz_succ]
      linarith
    linarith
  rw [hcomb, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hreidx :
      Pz (n : ℤ) 0 + ∑ m ∈ Finset.range (n + 1), Pz ((n : ℤ) - (((m + 1) ^ 2 : ℕ) : ℤ)) (2 * (m + 1)) =
        ∑ m ∈ Finset.range (n + 1), Pz ((n : ℤ) - ((m ^ 2 : ℕ) : ℤ)) (2 * m) := by
    have hlast : Pz ((n : ℤ) - (((n + 1) ^ 2 : ℕ) : ℤ)) (2 * (n + 1)) = 0 := by
      have hneg : (n : ℤ) - (((n + 1) ^ 2 : ℕ) : ℤ) < 0 := by push_cast; nlinarith
      exact Pz_neg hneg _
    have h1 :
        ∑ m ∈ Finset.range (n + 1 + 1), Pz ((n : ℤ) - ((m ^ 2 : ℕ) : ℤ)) (2 * m) =
          ∑ m ∈ Finset.range (n + 1), Pz ((n : ℤ) - ((m ^ 2 : ℕ) : ℤ)) (2 * m) := by
      rw [Finset.sum_range_succ, hlast, add_zero]
    rw [← h1]
    conv_rhs => rw [Finset.sum_range_succ']
    simp [add_comm]
  linarith

/-! ## Section 3: Perimeter side (`A182372 n`) -/

/-- Left endpoints of maximal contiguous runs of `S`. -/
def leftEnds (S : Finset ℕ) : Finset ℕ :=
  S.filter fun x => x = 0 ∨ x - 1 ∉ S

/-- Right endpoints of maximal contiguous runs of `S`. -/
def rightEnds (S : Finset ℕ) : Finset ℕ :=
  S.filter fun x => x + 1 ∉ S

/-- Run-decomposition predicate for `(a, b) : (Fin m → ℕ) × (Fin m → ℕ)`. -/
abbrev IsRunPair {m : ℕ} (a b : Fin m → ℕ) : Prop :=
  (∀ i : Fin m, a i ≤ b i) ∧
  (∀ (i : Fin m) (h : i.val + 1 < m), b i + 2 ≤ a ⟨i.val + 1, h⟩)

/-- Reconstruct a finite set from its runs. -/
def setOfRuns {m : ℕ} (a b : Fin m → ℕ) : Finset ℕ :=
  Finset.univ.biUnion fun i => Finset.Icc (a i) (b i)

lemma IsRunPair.strictMono_a {m : ℕ} {a b : Fin m → ℕ} (h : IsRunPair a b) : StrictMono a := by
  refine strictMono_of_step fun t ht => ?_
  have h1 := h.1 ⟨t, by omega⟩
  have h2 := h.2 ⟨t, by omega⟩ ht
  dsimp only at h2
  omega

lemma IsRunPair.strictMono_b {m : ℕ} {a b : Fin m → ℕ} (h : IsRunPair a b) : StrictMono b := by
  refine strictMono_of_step fun t ht => ?_
  have h1 := h.2 ⟨t, by omega⟩ ht
  have h2 := h.1 ⟨t + 1, ht⟩
  dsimp only at h1
  omega

lemma IsRunPair.sep {m : ℕ} {a b : Fin m → ℕ} (h : IsRunPair a b) {i j : Fin m} (hij : i < j) :
    b i + 2 ≤ a j := by
  have hi : i.val + 1 < m := lt_of_le_of_lt (Nat.succ_le_of_lt hij) j.isLt
  have h1 := h.2 i hi
  have h2 : a ⟨i.val + 1, hi⟩ ≤ a j :=
    h.strictMono_a.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hij))
  omega

lemma leftEnds_setOfRuns {m : ℕ} {a b : Fin m → ℕ} (h : IsRunPair a b) :
    leftEnds (setOfRuns a b) = Finset.univ.image a := by
  ext x
  simp only [leftEnds, setOfRuns, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
    Finset.mem_Icc, true_and, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, hax, hxb⟩, h0 | hprev⟩
    · exact ⟨i, by omega⟩
    · refine ⟨i, ?_⟩
      by_contra hne
      apply hprev
      exact ⟨i, by omega, by omega⟩
  · rintro ⟨i, rfl⟩
    refine ⟨⟨i, le_rfl, h.1 i⟩, ?_⟩
    by_cases h0 : a i = 0
    · exact Or.inl h0
    · right
      rintro ⟨j, hj1, hj2⟩
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · have := h.sep hlt; omega
      · omega
      · have := h.sep hgt; have := h.1 i; omega

lemma rightEnds_setOfRuns {m : ℕ} {a b : Fin m → ℕ} (h : IsRunPair a b) :
    rightEnds (setOfRuns a b) = Finset.univ.image b := by
  ext x
  simp only [rightEnds, setOfRuns, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
    Finset.mem_Icc, true_and, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, hax, hxb⟩, hnext⟩
    refine ⟨i, ?_⟩
    by_contra hne
    apply hnext
    exact ⟨i, by omega, by omega⟩
  · rintro ⟨i, rfl⟩
    refine ⟨⟨i, h.1 i, le_rfl⟩, ?_⟩
    rintro ⟨j, hj1, hj2⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have := h.sep hlt; omega
    · omega
    · have := h.sep hgt; have := h.1 i; omega

lemma perim_setOfRuns {m : ℕ} {a b : Fin m → ℕ} (h : IsRunPair a b) :
    perim (setOfRuns a b) = ∑ i : Fin m, if a i = b i then a i else a i + b i := by
  have hflt :
      (setOfRuns a b).filter (fun s => s = 0 ∨ s - 1 ∉ setOfRuns a b ∨ s + 1 ∉ setOfRuns a b) =
        Finset.univ.biUnion (fun i => ({a i, b i} : Finset ℕ)) := by
    have hun :
        (setOfRuns a b).filter (fun s => s = 0 ∨ s - 1 ∉ setOfRuns a b ∨ s + 1 ∉ setOfRuns a b) =
          leftEnds (setOfRuns a b) ∪ rightEnds (setOfRuns a b) := by
      ext s
      simp only [leftEnds, rightEnds, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [hun, leftEnds_setOfRuns h, rightEnds_setOfRuns h]
    ext s
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨i, Or.inl rfl⟩
      · exact ⟨i, Or.inr rfl⟩
    · rintro ⟨i, rfl | rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
  rw [perim, hflt, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hab : a i = b i
    · rw [if_pos hab, hab, Finset.pair_eq_singleton, Finset.sum_singleton]
    · rw [if_neg hab, Finset.sum_pair hab]
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := h.sep hlt; have := h.1 i; have := h.1 j
      rcases hxi with rfl | rfl <;> rcases hxj with h1 | h1 <;> omega
    · have := h.sep hgt; have := h.1 i; have := h.1 j
      rcases hxi with rfl | rfl <;> rcases hxj with h1 | h1 <;> omega

/-- Existence of a run decomposition for any finite set `S : Finset ℕ`. -/
lemma exists_run_decomp (S : Finset ℕ) :
    ∃ (m : ℕ) (a b : Fin m → ℕ), IsRunPair a b ∧ setOfRuns a b = S := by
  suffices h : ∀ c (S : Finset ℕ), S.card = c →
      ∃ (m : ℕ) (a b : Fin m → ℕ), IsRunPair a b ∧ setOfRuns a b = S from h S.card S rfl
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro S hcard
    by_cases hne : S.Nonempty
    · let x := S.min' hne
      have hxS : x ∈ S := Finset.min'_mem S hne
      let good := S.filter (fun y => x ≤ y ∧ ∀ z, x ≤ z → z ≤ y → z ∈ S)
      have hgood_ne : good.Nonempty :=
        ⟨x, Finset.mem_filter.mpr ⟨hxS, le_rfl, fun z h1 h2 => by
          have : z = x := le_antisymm h2 h1; rwa [this]⟩⟩
      let y := good.max' hgood_ne
      have hy_good : y ∈ good := Finset.max'_mem good hgood_ne
      obtain ⟨hyS, hxy, hIcc⟩ := (Finset.mem_filter.mp hy_good).1,
        (Finset.mem_filter.mp hy_good).2.1, (Finset.mem_filter.mp hy_good).2.2
      have hy1_not : y + 1 ∉ S := by
        intro hmem
        have hmem_g : y + 1 ∈ good := by
          refine Finset.mem_filter.mpr ⟨hmem, by omega, fun z hz1 hz2 => ?_⟩
          by_cases hzy : z ≤ y
          · exact hIcc z hz1 hzy
          · have : z = y + 1 := by omega
            rwa [this]
        have := Finset.le_max' good (y + 1) hmem_g
        omega
      let S' := S \ Finset.Icc x y
      have hIcc_sub : Finset.Icc x y ⊆ S := fun z hz => by
        rw [Finset.mem_Icc] at hz
        exact hIcc z hz.1 hz.2
      have hlt : S'.card < c := by
        have hadd : S'.card + (Finset.Icc x y).card = S.card :=
          Finset.card_sdiff_add_card_eq_card hIcc_sub
        have hpos : 0 < (Finset.Icc x y).card :=
          Finset.card_pos.mpr ⟨x, Finset.mem_Icc.mpr ⟨le_rfl, hxy⟩⟩
        omega
      obtain ⟨m', a', b', hrp', hset'⟩ := ih S'.card hlt S' rfl
      have hS'_ge : ∀ z ∈ S', y + 2 ≤ z := by
        intro z hz
        rw [Finset.mem_sdiff, Finset.mem_Icc] at hz
        have hxz : x ≤ z := Finset.min'_le S z hz.1
        by_contra hlt'
        have hzy1 : z ≤ y + 1 := by omega
        by_cases hzy : z ≤ y
        · exact hz.2 ⟨hxz, hzy⟩
        · have : z = y + 1 := by omega
          exact hy1_not (this ▸ hz.1)
      refine ⟨m' + 1, Fin.cons x a', Fin.cons y b', ⟨?_, ?_⟩, ?_⟩
      · intro i
        refine Fin.cases hxy (fun j => hrp'.1 j) i
      · intro i
        refine Fin.cases (fun hi => ?_) (fun j hi => ?_) i
        · simp only [Fin.cons_zero]
          have h0lt : 0 < m' := by simp at hi; omega
          have hmem : a' ⟨0, h0lt⟩ ∈ S' := by
            rw [← hset', setOfRuns, Finset.mem_biUnion]
            exact ⟨⟨0, h0lt⟩, Finset.mem_univ _, Finset.mem_Icc.mpr ⟨le_rfl, hrp'.1 ⟨0, h0lt⟩⟩⟩
          have hfin : (⟨(0 : Fin (m' + 1)).val + 1, hi⟩ : Fin (m' + 1)) = (⟨0, h0lt⟩ : Fin m').succ := by
            ext; rfl
          rw [hfin, Fin.cons_succ]
          exact hS'_ge _ hmem
        · have hjlt : j.val + 1 < m' := by simp at hi; omega
          have hfin : (⟨j.succ.val + 1, hi⟩ : Fin (m' + 1)) = (⟨j.val + 1, hjlt⟩ : Fin m').succ := by
            ext; simp
          rw [hfin, Fin.cons_succ, Fin.cons_succ]
          exact hrp'.2 j hjlt
      · ext z
        simp only [setOfRuns, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi⟩
          refine Fin.cases (fun hi0 => hIcc_sub hi0) (fun j hij => ?_) i hi
          have : z ∈ S' := by
            rw [← hset', setOfRuns, Finset.mem_biUnion]
            exact ⟨j, Finset.mem_univ j, hij⟩
          exact (Finset.mem_sdiff.mp this).1
        · intro hz
          by_cases hI : z ∈ Finset.Icc x y
          · exact ⟨0, by simpa using hI⟩
          · have hz' : z ∈ S' := Finset.mem_sdiff.mpr ⟨hz, hI⟩
            rw [← hset', setOfRuns, Finset.mem_biUnion] at hz'
            rcases hz' with ⟨j, _, hj⟩
            exact ⟨j.succ, by simpa using hj⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨0, Fin.elim0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, by simp [setOfRuns]⟩

lemma run_decomp_eq {m : ℕ} {a1 b1 a2 b2 : Fin m → ℕ}
    (h1 : IsRunPair a1 b1) (h2 : IsRunPair a2 b2) (heq : setOfRuns a1 b1 = setOfRuns a2 b2) :
    a1 = a2 ∧ b1 = b2 := by
  have hImgA : Finset.univ.image a1 = Finset.univ.image a2 := by
    rw [← leftEnds_setOfRuns h1, ← leftEnds_setOfRuns h2, heq]
  have hImgB : Finset.univ.image b1 = Finset.univ.image b2 := by
    rw [← rightEnds_setOfRuns h1, ← rightEnds_setOfRuns h2, heq]
  have hstrictEq : ∀ {f g : Fin m → ℕ}, StrictMono f → StrictMono g →
      Finset.univ.image f = Finset.univ.image g → f = g := by
    intro f g hf hg himg
    have hperm : (List.ofFn f).Perm (List.ofFn g) := by
      rw [← Multiset.coe_eq_coe]
      have hnd1 : (List.ofFn f : Multiset ℕ).Nodup := List.nodup_ofFn.mpr hf.injective
      have hnd2 : (List.ofFn g : Multiset ℕ).Nodup := List.nodup_ofFn.mpr hg.injective
      rw [Multiset.Nodup.ext hnd1 hnd2]
      intro x
      have := Finset.ext_iff.mp himg x
      simpa [List.mem_ofFn] using this
    have hlist : List.ofFn f = List.ofFn g :=
      list_eq_of_perm_of_pairwise hperm
        (List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
          simp only [List.getElem_ofFn]
          exact le_of_lt (hf (Fin.mk_lt_mk.mpr hij)))
        (List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
          simp only [List.getElem_ofFn]
          exact le_of_lt (hg (Fin.mk_lt_mk.mpr hij)))
    funext i
    have hget : (List.ofFn f)[i.val]'(by simp) = (List.ofFn g)[i.val]'(by simp) := by
      simp [hlist]
    simpa [List.getElem_ofFn] using hget
  exact ⟨hstrictEq h1.strictMono_a h2.strictMono_a hImgA,
    hstrictEq h1.strictMono_b h2.strictMono_b hImgB⟩

/-- Helper: `∑ i ∈ Finset.range m, (T.filter (· < i)).card` in terms of `T`. -/
lemma sum_filter_lt_range (m : ℕ) (T : Finset ℕ) (hT : T ⊆ Finset.range m) :
    ∑ i ∈ Finset.range m, (T.filter (· < i)).card = ∑ j ∈ T, (m - 1 - j) := by
  have h1 :
      ∑ i ∈ Finset.range m, (T.filter (· < i)).card =
        ∑ i ∈ Finset.range m, ∑ j ∈ T, if j < i then 1 else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_filter]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j < m := Finset.mem_range.mp (hT hj)
  have hflt : (Finset.range m).filter (fun i => j < i) = Finset.Ico (j + 1) m := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [← Finset.sum_filter, hflt, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Ico]
  omega

/-- Helper: `∑ i ∈ T, (T.filter (· < i)).card = T.card.choose 2`. -/
lemma sum_filter_lt_self (T : Finset ℕ) :
    ∑ i ∈ T, (T.filter (· < i)).card = T.card.choose 2 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hfa : (insert a s).filter (· < a) = s.filter (· < a) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (ne_of_lt h2), h2⟩, fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
    have hfs : ∀ i ∈ s, ((insert a s).filter (· < i)).card =
        (s.filter (· < i)).card + if a < i then 1 else 0 := by
      intro i hi
      by_cases hai : a < i
      · rw [if_pos hai]
        have hEq : (insert a s).filter (· < i) = insert a (s.filter (· < i)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, hlt⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hx, hlt⟩
          · rintro (rfl | ⟨hx, hlt⟩)
            · exact ⟨Or.inl rfl, hai⟩
            · exact ⟨Or.inr hx, hlt⟩
        rw [hEq, Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)]
      · rw [if_neg hai, add_zero]
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun hx => hai (hx ▸ h2)), h2⟩,
          fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
    rw [hfa, Finset.sum_congr rfl hfs, Finset.sum_add_distrib, ih]
    have hsplit : (s.filter (· < a)).card + ∑ i ∈ s, (if a < i then 1 else 0) = s.card := by
      rw [← Finset.card_filter]
      have hpart : s.filter (· < a) ∪ s.filter (fun i => a < i) = s := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          rcases lt_trichotomy x a with hlt | rfl | hgt
          · exact Or.inl ⟨hx, hlt⟩
          · exact absurd hx ha
          · exact Or.inr ⟨hx, hgt⟩
      have hdisj : Disjoint (s.filter (· < a)) (s.filter (fun i => a < i)) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
      rw [← Finset.card_union_of_disjoint hdisj, hpart]
    have hch : (s.card + 1).choose 2 = s.card.choose 2 + s.card := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    omega

/-- Helper: `∑ i ∈ Finset.range m, (2 * i + 1) = m ^ 2`. -/
lemma sum_odd_range (m : ℕ) : ∑ i ∈ Finset.range m, (2 * i + 1) = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Helper: `∑ i ∈ Finset.range (m + 1), (2 * i) = m * (m + 1)`. -/
lemma sum_even_range (m : ℕ) : ∑ i ∈ Finset.range (m + 1), (2 * i) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Position index of `a i` (for `0 ∉ S`, `m` runs) in `Fin (m + T.card)`. -/
def posOut (T : Finset ℕ) (i : ℕ) : ℕ := i + (T.filter (· < i)).card

lemma posOut_succ (T : Finset ℕ) (i : ℕ) :
    posOut T (i + 1) = posOut T i + (if i ∈ T then 2 else 1) := by
  unfold posOut
  have hflt : T.filter (· < i + 1) = if i ∈ T then insert i (T.filter (· < i)) else T.filter (· < i) := by
    by_cases hi : i ∈ T
    · rw [if_pos hi]
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hx, hlt⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hlt'
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hlt'⟩
      · rintro (rfl | ⟨hx, hlt⟩)
        · exact ⟨hi, Nat.lt_succ_self _⟩
        · exact ⟨hx, Nat.lt_succ_of_lt hlt⟩
    · rw [if_neg hi]
      ext x; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, hlt⟩
        refine ⟨hx, lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) ?_⟩
        rintro rfl; exact hi hx
      · rintro ⟨hx, hlt⟩
        exact ⟨hx, Nat.lt_succ_of_lt hlt⟩
  rw [hflt]
  split_ifs with hi
  · have hni : i ∉ T.filter (· < i) := by simp [Finset.mem_filter]
    rw [Finset.card_insert_of_notMem hni]
    omega
  · omega

lemma posOut_mono (T : Finset ℕ) : StrictMono (posOut T) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  rw [posOut_succ]
  split_ifs <;> omega

lemma posOut_end {m : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.range m) :
    posOut T m = m + T.card := by
  unfold posOut
  have hflt : T.filter (· < m) = T := by
    ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hx; exact Finset.mem_range.mp (hT hx)
  rw [hflt]

/-- Every index `j < m + T.card` is either `posOut T i` (`i < m`) or `posOut T i + 1` (`i ∈ T`). -/
lemma posOut_cover {m : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.range m) {j : ℕ} (hj : j < m + T.card) :
    ∃ i < m, j = posOut T i ∨ (i ∈ T ∧ j = posOut T i + 1) := by
  let S := (Finset.range m).filter (fun i => posOut T i ≤ j)
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    have hTe : T = ∅ := Finset.subset_empty.mp (by simpa using hT)
    subst hTe; simp at hj
  have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_pos, by simp [posOut]⟩⟩
  set i := S.max' hSne with hidef
  have hiS : i ∈ S := Finset.max'_mem S hSne
  have him : i < m := Finset.mem_range.mp (Finset.mem_filter.mp hiS).1
  have hile : posOut T i ≤ j := (Finset.mem_filter.mp hiS).2
  have hnext : j < posOut T (i + 1) := by
    by_cases h1 : i + 1 < m
    · by_contra hge
      have hmem : i + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, le_of_not_gt hge⟩
      have := Finset.le_max' S (i + 1) hmem
      omega
    · have h' : posOut T (i + 1) = posOut T m := congrArg (posOut T) (by omega)
      rw [h', posOut_end hT]
      exact hj
  rw [posOut_succ] at hnext
  refine ⟨i, him, ?_⟩
  by_cases hiT : i ∈ T
  · rw [if_pos hiT] at hnext
    rcases eq_or_lt_of_le hile with heq | hgt
    · exact Or.inl heq.symm
    · exact Or.inr ⟨hiT, by omega⟩
  · rw [if_neg hiT] at hnext
    exact Or.inl (by omega)

/-- Valid run pairs for `0 ∉ S` with `m` runs and perimeter `n`. -/
def runsOut (n m : ℕ) : Finset ((Fin m → ℕ) × (Fin m → ℕ)) :=
  ((Fintype.piFinset fun _ : Fin m => Finset.range (n + 1)) ×ˢ
   (Fintype.piFinset fun _ : Fin m => Finset.range (n + 1))).filter
    fun p => IsRunPair p.1 p.2 ∧ (∀ i, 1 ≤ p.1 i) ∧
      (∑ i : Fin m, if p.1 i = p.2 i then p.1 i else p.1 i + p.2 i) = n

/-- Valid run pairs for `0 ∈ S` with `m + 1` runs and perimeter `n`. -/
def runsIn (n m : ℕ) : Finset ((Fin (m + 1) → ℕ) × (Fin (m + 1) → ℕ)) :=
  ((Fintype.piFinset fun _ : Fin (m + 1) => Finset.range (n + 1)) ×ˢ
   (Fintype.piFinset fun _ : Fin (m + 1) => Finset.range (n + 1))).filter
    fun p => IsRunPair p.1 p.2 ∧ p.1 0 = 0 ∧
      (∑ i : Fin (m + 1), if p.1 i = p.2 i then p.1 i else p.1 i + p.2 i) = n

/-- Non-singleton run indices of a run pair `(a, b)`. -/
def nonSingletons {m : ℕ} (a b : Fin m → ℕ) : Finset ℕ :=
  (Finset.range m).filter fun i => ∃ h : i < m, a ⟨i, h⟩ < b ⟨i, h⟩

lemma nonSingletons_subset {m : ℕ} (a b : Fin m → ℕ) :
    nonSingletons a b ⊆ Finset.range m :=
  Finset.filter_subset _ _

lemma mem_nonSingletons {m : ℕ} {a b : Fin m → ℕ} {i : Fin m} :
    i.val ∈ nonSingletons a b ↔ a i < b i := by
  simp only [nonSingletons, Finset.mem_filter, Finset.mem_range, i.isLt, true_and, exists_true_left]

/-- Minimal perimeter sum for `runsOut` with non-singleton set `T`. -/
def minSumOut (m : ℕ) (T : Finset ℕ) : ℕ :=
  m ^ 2 + ∑ i ∈ T, (m + i + 1) + T.card.choose 2

/-- Minimal perimeter sum for `runsIn` with non-singleton set `T`. -/
def minSumIn (m : ℕ) (T : Finset ℕ) : ℕ :=
  m * (m + 1) + ∑ i ∈ T, (m + i + 1) + T.card.choose 2

lemma minSumOut_eq (m : ℕ) (T : Finset ℕ) (hT : T ⊆ Finset.range m) :
    ∑ i ∈ Finset.range m, (i + 1 + posOut T i) +
      ∑ i ∈ T, (i + 2 + posOut T i) = minSumOut m T := by
  have h1 :
      ∑ i ∈ Finset.range m, (i + 1 + posOut T i) =
        ∑ i ∈ Finset.range m, (2 * i + 1) + ∑ i ∈ Finset.range m, (T.filter (· < i)).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by unfold posOut; omega
  have h2 :
      ∑ i ∈ T, (i + 2 + posOut T i) =
        ∑ i ∈ T, (2 * i + 2) + ∑ i ∈ T, (T.filter (· < i)).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by unfold posOut; omega
  rw [h1, h2, sum_odd_range, sum_filter_lt_range m T hT, sum_filter_lt_self]
  have h3 :
      ∑ j ∈ T, (m - 1 - j) + ∑ i ∈ T, (2 * i + 2) = ∑ i ∈ T, (m + i + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i < m := Finset.mem_range.mp (hT hi)
    omega
  unfold minSumOut
  omega

lemma minSumIn_eq (m : ℕ) (T : Finset ℕ) (hT : T ⊆ Finset.range (m + 1)) :
    ∑ i ∈ Finset.range (m + 1), (i + posOut T i) +
      ∑ i ∈ T, (i + 1 + posOut T i) = minSumIn m T := by
  have h1 :
      ∑ i ∈ Finset.range (m + 1), (i + posOut T i) =
        ∑ i ∈ Finset.range (m + 1), (2 * i) + ∑ i ∈ Finset.range (m + 1), (T.filter (· < i)).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by unfold posOut; omega
  have h2 :
      ∑ i ∈ T, (i + 1 + posOut T i) =
        ∑ i ∈ T, (2 * i + 1) + ∑ i ∈ T, (T.filter (· < i)).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by unfold posOut; omega
  rw [h1, h2, sum_even_range, sum_filter_lt_range (m + 1) T hT, sum_filter_lt_self]
  have h3 :
      ∑ j ∈ T, (m + 1 - 1 - j) + ∑ i ∈ T, (2 * i + 1) = ∑ i ∈ T, (m + i + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i < m + 1 := Finset.mem_range.mp (hT hi)
    omega
  unfold minSumIn
  omega

/-- Counting `runsOut n m` with fixed non-singleton set `T`. -/
lemma card_runsOut_filter (n m : ℕ) (T : Finset ℕ) (hT : T ⊆ Finset.range m) :
    ((runsOut n m).filter fun p => nonSingletons p.1 p.2 = T).card =
      Pz ((n : ℤ) - (minSumOut m T : ℤ)) (m + T.card) := by
  have hpos_lt : ∀ i : Fin m, posOut T i.val < m + T.card := fun i => by
    rw [← posOut_end hT]
    exact posOut_mono T i.isLt
  have hpos1_lt : ∀ (i : Fin m), i.val ∈ T → posOut T i.val + 1 < m + T.card := fun i hiT => by
    have h1 : posOut T i.val + 2 = posOut T (i.val + 1) := by
      rw [posOut_succ, if_pos hiT]
    have h2 : posOut T (i.val + 1) ≤ posOut T m :=
      (posOut_mono T).monotone (Nat.succ_le_of_lt i.isLt)
    rw [posOut_end hT] at h2
    omega
  have hsum_split : ∀ u : Fin (m + T.card) → ℕ,
      ∑ j : Fin (m + T.card), u j =
        ∑ i : Fin m, u ⟨posOut T i.val, hpos_lt i⟩ +
        ∑ i : Fin m, if hiT : i.val ∈ T then u ⟨posOut T i.val + 1, hpos1_lt i hiT⟩ else 0 := by
    intro u
    let A : Finset (Fin (m + T.card)) := Finset.univ.image fun i : Fin m => ⟨posOut T i.val, hpos_lt i⟩
    let B : Finset (Fin (m + T.card)) :=
      (Finset.univ.filter (fun i : Fin m => i.val ∈ T)).attach.image
        fun i => ⟨posOut T i.1.val + 1, hpos1_lt i.1 ((Finset.mem_filter (p := fun i : Fin m => i.val ∈ T)).mp i.2).2⟩
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rcases Finset.mem_image.mp hxA with ⟨i1, _, rfl⟩
      rcases Finset.mem_image.mp hxB with ⟨⟨i2, hi2⟩, _, hEq⟩
      have hi2T : i2.val ∈ T := (Finset.mem_filter.mp hi2).2
      have hval : posOut T i2.val + 1 = posOut T i1.val := by
        simpa using congrArg Fin.val hEq
      rcases lt_trichotomy i2.val i1.val with hlt | heq | hgt
      · have h1 : posOut T (i2.val + 1) ≤ posOut T i1.val :=
          (posOut_mono T).monotone (Nat.succ_le_of_lt hlt)
        rw [posOut_succ, if_pos hi2T] at h1
        omega
      · rw [heq] at hval; omega
      · have h1 : posOut T i1.val < posOut T i2.val := posOut_mono T hgt
        omega
    have hun : A ∪ B = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      rcases posOut_cover hT x.isLt with ⟨i, him, h0 | ⟨hiT, h1⟩⟩
      · left
        exact Finset.mem_image.mpr ⟨⟨i, him⟩, Finset.mem_univ _, Fin.ext h0.symm⟩
      · right
        exact Finset.mem_image.mpr ⟨⟨⟨i, him⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiT⟩⟩,
          Finset.mem_attach _ _, Fin.ext h1.symm⟩
    rw [← hun, Finset.sum_union hdisj]
    congr 1
    · rw [Finset.sum_image]
      intro i1 _ i2 _ hEq
      exact Fin.ext (posOut_mono T |>.injective (congrArg Fin.val hEq))
    · rw [Finset.sum_image]
      · rw [← Finset.sum_filter_of_ne (p := fun i : Fin m => i.val ∈ T)
            (f := fun i : Fin m => if hiT : i.val ∈ T then u ⟨posOut T i.val + 1, hpos1_lt i hiT⟩ else 0)]
        · rw [← Finset.sum_attach (Finset.univ.filter (fun i : Fin m => i.val ∈ T))]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [dif_pos (Finset.mem_filter.mp i.2).2]
        · intro i _ hne; by_contra hnot; exact hne (dif_neg hnot)
      · intro i1 _ i2 _ hEq
        have hv : posOut T i1.1.val = posOut T i2.1.val := by
          have := congrArg Fin.val hEq; dsimp only at this; omega
        exact Subtype.ext (Fin.ext (posOut_mono T |>.injective hv))
  have hlower : ∀ (a b : Fin m → ℕ), IsRunPair a b → (∀ i, 1 ≤ a i) → nonSingletons a b = T →
      (∀ i : Fin m, i.val + 1 + posOut T i.val ≤ a i) ∧
      (∀ i : Fin m, i.val ∈ T → i.val + 2 + posOut T i.val ≤ b i) := by
    intro a b hrp hge1 hns
    have hstep_a : ∀ (i : ℕ) (hi : i < m), i + 1 + posOut T i ≤ a ⟨i, hi⟩ := by
      intro i
      induction i with
      | zero =>
        intro hi
        have := hge1 ⟨0, hi⟩
        simp only [posOut, Finset.filter_false_of_mem (fun _ _ => Nat.not_lt_zero _),
          Finset.card_empty]
        omega
      | succ i ihi =>
        intro hi
        have hprev := ihi (by omega)
        rw [posOut_succ]
        have hsep := hrp.2 ⟨i, by omega⟩ hi
        dsimp only at hsep
        by_cases hiT : i ∈ T
        · rw [if_pos hiT]
          have hlt : a ⟨i, by omega⟩ < b ⟨i, by omega⟩ := by
            rw [← mem_nonSingletons, hns]; exact hiT
          omega
        · rw [if_neg hiT]
          have hab := hrp.1 ⟨i, by omega⟩
          omega
    refine ⟨fun i => hstep_a i.val i.isLt, fun i hiT => ?_⟩
    have hlt : a i < b i := by rw [← mem_nonSingletons, hns]; exact hiT
    have h1 := hstep_a i.val i.isLt
    simp only [Fin.eta] at h1
    omega
  by_cases hle : minSumOut m T ≤ n
  · have hsub : (n : ℤ) - (minSumOut m T : ℤ) = ((n - minSumOut m T : ℕ) : ℤ) := by omega
    rw [hsub, Pz_ofNat, ← card_monoTuples]
    symm
    let mkA : (Fin (m + T.card) → ℕ) → Fin m → ℕ := fun u i =>
      u ⟨posOut T i.val, hpos_lt i⟩ + (i.val + 1 + posOut T i.val)
    let mkB : (Fin (m + T.card) → ℕ) → Fin m → ℕ := fun u i =>
      if hiT : i.val ∈ T then
        u ⟨posOut T i.val + 1, hpos1_lt i hiT⟩ + (i.val + 2 + posOut T i.val)
      else mkA u i
    refine Finset.card_bij (fun u _ => (mkA u, mkB u)) ?_ ?_ ?_
    · intro u hu
      rw [mem_monoTuples] at hu
      simp only [Finset.mem_filter, runsOut, Finset.mem_product, Fintype.mem_piFinset,
        Finset.mem_range]
      have hrp : IsRunPair (mkA u) (mkB u) := by
        refine ⟨fun i => ?_, fun i hi => ?_⟩
        · dsimp only [mkA, mkB]
          split_ifs with hiT
          · have h1 : u ⟨posOut T i.val, hpos_lt i⟩ ≤ u ⟨posOut T i.val + 1, hpos1_lt i hiT⟩ :=
              hu.1 (Fin.mk_le_mk.mpr (Nat.le_succ (posOut T i.val)))
            omega
          · exact le_rfl
        · dsimp only [mkA, mkB]
          split_ifs with hiT
          · have hp : posOut T (i.val + 1) = posOut T i.val + 2 := by rw [posOut_succ, if_pos hiT]
            have h1 : u ⟨posOut T i.val + 1, hpos1_lt i hiT⟩ ≤ u ⟨posOut T (i.val + 1), hpos_lt ⟨i.val + 1, hi⟩⟩ :=
              hu.1 (Fin.mk_le_mk.mpr (by omega))
            omega
          · have hp : posOut T (i.val + 1) = posOut T i.val + 1 := by rw [posOut_succ, if_neg hiT]
            have h1 : u ⟨posOut T i.val, hpos_lt i⟩ ≤ u ⟨posOut T (i.val + 1), hpos_lt ⟨i.val + 1, hi⟩⟩ :=
              hu.1 (Fin.mk_le_mk.mpr (by omega))
            omega
      have hns : nonSingletons (mkA u) (mkB u) = T := by
        ext x
        by_cases hx : x < m
        · rw [mem_nonSingletons (i := ⟨x, hx⟩)]
          dsimp only [mkA, mkB]
          split_ifs with hxT
          · have hm : u ⟨posOut T x, hpos_lt ⟨x, hx⟩⟩ ≤ u ⟨posOut T x + 1, hpos1_lt ⟨x, hx⟩ hxT⟩ :=
              hu.1 (Fin.mk_le_mk.mpr (Nat.le_succ (posOut T x)))
            exact ⟨fun _ => hxT, fun _ => by omega⟩
          · exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h hxT⟩
        · constructor
          · intro hmem; exact absurd (Finset.mem_range.mp (nonSingletons_subset _ _ hmem)) hx
          · intro hmem; exact absurd (Finset.mem_range.mp (hT hmem)) hx
      have hper :
          ∑ i : Fin m, (if mkA u i = mkB u i then mkA u i else mkA u i + mkB u i) = n := by
        have hterm :
            ∑ i : Fin m, (if mkA u i = mkB u i then mkA u i else mkA u i + mkB u i) =
              ∑ i : Fin m, mkA u i +
              ∑ i : Fin m, (if hiT : i.val ∈ T then mkB u i else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hiT : i.val ∈ T
          · have hlt : mkA u i < mkB u i := by rw [← mem_nonSingletons, hns]; exact hiT
            rw [if_neg (ne_of_lt hlt), dif_pos hiT]
          · have heq : mkA u i = mkB u i := by dsimp [mkB]; rw [dif_neg hiT]
            rw [if_pos heq, dif_neg hiT, add_zero]
        rw [hterm]
        have hsumA : ∑ i : Fin m, mkA u i =
            ∑ i : Fin m, u ⟨posOut T i.val, hpos_lt i⟩ +
            ∑ i ∈ Finset.range m, (i + 1 + posOut T i) := by
          dsimp only [mkA]
          rw [Finset.sum_add_distrib]
          congr 1
          exact Fin.sum_univ_eq_sum_range (fun i => i + 1 + posOut T i) m
        have hsumB :
            ∑ i : Fin m, (if hiT : i.val ∈ T then mkB u i else 0) =
              ∑ i : Fin m, (if hiT : i.val ∈ T then u ⟨posOut T i.val + 1, hpos1_lt i hiT⟩ else 0) +
              ∑ i ∈ T, (i + 2 + posOut T i) := by
          have hT_eq : ∑ i ∈ T, (i + 2 + posOut T i) =
              ∑ i : Fin m, (if i.val ∈ T then i.val + 2 + posOut T i.val else 0) := by
            rw [← Finset.sum_filter]
            symm
            refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
            · intro i hi; exact (Finset.mem_filter.mp hi).2
            · intro i1 _ i2 _ hEq; exact Fin.ext hEq
            · intro x hx
              exact ⟨⟨x, Finset.mem_range.mp (hT hx)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
            · intro _ _; rfl
          rw [hT_eq, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hiT : i.val ∈ T
          · simp [mkB, dif_pos hiT, if_pos hiT]
          · simp [dif_neg hiT, if_neg hiT]
        rw [hsumA, hsumB]
        have htot_u := hsum_split u
        rw [hu.2] at htot_u
        have hmin := minSumOut_eq m T hT
        omega
      refine ⟨⟨⟨fun i => ?_, fun i => ?_⟩, hrp, fun i => by dsimp [mkA]; omega, hper⟩, hns⟩
      · have hle_sum : mkA u i ≤ ∑ j : Fin m, if mkA u j = mkB u j then mkA u j else mkA u j + mkB u j := by
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
          split_ifs <;> omega
        omega
      · have hle_sum : mkB u i ≤ ∑ j : Fin m, if mkA u j = mkB u j then mkA u j else mkA u j + mkB u j := by
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
          split_ifs <;> omega
        omega
    · intro u1 _ u2 _ hEq
      have hEq1 := congrArg Prod.fst hEq
      have hEq2 := congrArg Prod.snd hEq
      funext j
      rcases posOut_cover hT j.isLt with ⟨i, him, h0 | ⟨hiT, h1⟩⟩
      · have hj : j = ⟨posOut T i, hpos_lt ⟨i, him⟩⟩ := Fin.ext h0
        rw [hj]
        have := congrFun hEq1 ⟨i, him⟩
        dsimp [mkA] at this; omega
      · have hj : j = ⟨posOut T i + 1, hpos1_lt ⟨i, him⟩ hiT⟩ := Fin.ext h1
        rw [hj]
        have := congrFun hEq2 ⟨i, him⟩
        dsimp [mkB] at this
        rw [dif_pos hiT, dif_pos hiT] at this
        omega
    · intro p hp
      simp only [Finset.mem_filter, runsOut] at hp
      rcases hp with ⟨⟨_, hrp, hge1, hper⟩, hns⟩
      obtain ⟨ha_lo, hb_lo⟩ := hlower p.1 p.2 hrp hge1 hns
      let u : Fin (m + T.card) → ℕ := fun j =>
        let i := (posOut_cover hT j.isLt).choose
        let hi := (posOut_cover hT j.isLt).choose_spec.1
        if j.val = posOut T i then p.1 ⟨i, hi⟩ - (i + 1 + posOut T i)
        else p.2 ⟨i, hi⟩ - (i + 2 + posOut T i)
      have hu_a : ∀ i : Fin m, u ⟨posOut T i.val, hpos_lt i⟩ = p.1 i - (i.val + 1 + posOut T i.val) := by
        intro i
        dsimp only [u]
        set i0 := (posOut_cover hT (hpos_lt i)).choose with hi0_def
        have hi0 := (posOut_cover hT (hpos_lt i)).choose_spec
        rw [← hi0_def] at hi0
        change (if posOut T i.val = posOut T i0 then p.1 ⟨i0, hi0.1⟩ - (i0 + 1 + posOut T i0)
          else p.2 ⟨i0, hi0.1⟩ - (i0 + 2 + posOut T i0)) = _
        rcases hi0.2 with h0 | ⟨hi0T, h1⟩
        · have heq : i0 = i.val := posOut_mono T |>.injective h0.symm
          rw [if_pos h0]
          have hfin : (⟨i0, hi0.1⟩ : Fin m) = i := Fin.ext heq
          rw [hfin, heq]
        · exfalso
          rcases lt_trichotomy i0 i.val with hlt | heq | hgt
          · have h2 : posOut T (i0 + 1) ≤ posOut T i.val := (posOut_mono T).monotone (Nat.succ_le_of_lt hlt)
            rw [posOut_succ, if_pos hi0T] at h2; omega
          · rw [heq] at h1; omega
          · have h2 := posOut_mono T hgt; omega
      have hu_b : ∀ (i : Fin m) (hiT : i.val ∈ T),
          u ⟨posOut T i.val + 1, hpos1_lt i hiT⟩ = p.2 i - (i.val + 2 + posOut T i.val) := by
        intro i hiT
        dsimp only [u]
        set i0 := (posOut_cover hT (hpos1_lt i hiT)).choose with hi0_def
        have hi0 := (posOut_cover hT (hpos1_lt i hiT)).choose_spec
        rw [← hi0_def] at hi0
        change (if posOut T i.val + 1 = posOut T i0 then p.1 ⟨i0, hi0.1⟩ - (i0 + 1 + posOut T i0)
          else p.2 ⟨i0, hi0.1⟩ - (i0 + 2 + posOut T i0)) = _
        rcases hi0.2 with h0 | ⟨hi0T, h1⟩
        · exfalso
          rcases lt_trichotomy i.val i0 with hlt | heq | hgt
          · have h2 : posOut T (i.val + 1) ≤ posOut T i0 := (posOut_mono T).monotone (Nat.succ_le_of_lt hlt)
            rw [posOut_succ, if_pos hiT] at h2; omega
          · rw [heq] at h0; omega
          · have h2 := posOut_mono T hgt; omega
        · have heq : i0 = i.val := posOut_mono T |>.injective (by omega : posOut T i0 = posOut T i.val)
          have hne : posOut T i.val + 1 ≠ posOut T i0 := by rw [heq]; omega
          rw [if_neg hne]
          have hfin : (⟨i0, hi0.1⟩ : Fin m) = i := Fin.ext heq
          rw [hfin, heq]
      have hu_mono : Monotone u := by
        refine monotone_of_step fun j hj => ?_
        rcases posOut_cover hT (by omega : j < m + T.card) with ⟨i, him, h0 | ⟨hiT, h1⟩⟩
        · have hj_eq : (⟨j, by omega⟩ : Fin (m + T.card)) = ⟨posOut T i, hpos_lt ⟨i, him⟩⟩ := Fin.ext h0
          rw [hj_eq, hu_a ⟨i, him⟩]
          by_cases hiT : i ∈ T
          · have hj1_eq : (⟨j + 1, hj⟩ : Fin (m + T.card)) = ⟨posOut T i + 1, hpos1_lt ⟨i, him⟩ hiT⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hj1_eq, hu_b ⟨i, him⟩ hiT]
            have hlt : p.1 ⟨i, him⟩ < p.2 ⟨i, him⟩ := by rw [← mem_nonSingletons, hns]; exact hiT
            dsimp only; omega
          · have hi1 : i + 1 < m := by
              by_contra hge
              have hEqm : i + 1 = m := by omega
              have hp1 : posOut T (i + 1) = posOut T i + 1 := by rw [posOut_succ, if_neg hiT]
              rw [hEqm, posOut_end hT] at hp1
              omega
            have hp1 : posOut T (i + 1) = posOut T i + 1 := by rw [posOut_succ, if_neg hiT]
            have hj1_eq : (⟨j + 1, hj⟩ : Fin (m + T.card)) = ⟨posOut T (i + 1), hpos_lt ⟨i + 1, hi1⟩⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hj1_eq, hu_a ⟨i + 1, hi1⟩]
            have hsep := hrp.2 ⟨i, him⟩ hi1
            have hab := hrp.1 ⟨i, him⟩
            dsimp only at hsep ⊢; omega
        · have hj_eq : (⟨j, by omega⟩ : Fin (m + T.card)) = ⟨posOut T i + 1, hpos1_lt ⟨i, him⟩ hiT⟩ :=
            Fin.ext h1
          rw [hj_eq, hu_b ⟨i, him⟩ hiT]
          have hi1 : i + 1 < m := by
            by_contra hge
            have hEqm : i + 1 = m := by omega
            have hp1 : posOut T (i + 1) = posOut T i + 2 := by rw [posOut_succ, if_pos hiT]
            rw [hEqm, posOut_end hT] at hp1
            omega
          have hp1 : posOut T (i + 1) = posOut T i + 2 := by rw [posOut_succ, if_pos hiT]
          have hj1_eq : (⟨j + 1, hj⟩ : Fin (m + T.card)) = ⟨posOut T (i + 1), hpos_lt ⟨i + 1, hi1⟩⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hj1_eq, hu_a ⟨i + 1, hi1⟩]
          have hsep := hrp.2 ⟨i, him⟩ hi1
          dsimp only at hsep ⊢; omega
      have hu_sum : ∑ j : Fin (m + T.card), u j = n - minSumOut m T := by
        have htot : ∑ j : Fin (m + T.card), u j + minSumOut m T = n := by
          rw [hsum_split u, ← minSumOut_eq m T hT]
          have hA :
              ∑ i : Fin m, u ⟨posOut T i.val, hpos_lt i⟩ + ∑ i ∈ Finset.range m, (i + 1 + posOut T i) =
                ∑ i : Fin m, p.1 i := by
            rw [← Fin.sum_univ_eq_sum_range (fun i => i + 1 + posOut T i) m, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hu_a i, Nat.sub_add_cancel (ha_lo i)]
          have hB :
              ∑ i : Fin m, (if hiT : i.val ∈ T then u ⟨posOut T i.val + 1, hpos1_lt i hiT⟩ else 0) +
              ∑ i ∈ T, (i + 2 + posOut T i) =
              ∑ i : Fin m, if i.val ∈ T then p.2 i else 0 := by
            have hT_eq : ∑ i ∈ T, (i + 2 + posOut T i) =
                ∑ i : Fin m, (if i.val ∈ T then i.val + 2 + posOut T i.val else 0) := by
              rw [← Finset.sum_filter]
              symm
              refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
              · intro i hi; exact (Finset.mem_filter.mp hi).2
              · intro i1 _ i2 _ hEq; exact Fin.ext hEq
              · intro x hx
                exact ⟨⟨x, Finset.mem_range.mp (hT hx)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
              · intro _ _; rfl
            rw [hT_eq, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hiT : i.val ∈ T
            · rw [dif_pos hiT, if_pos hiT, if_pos hiT, hu_b i hiT, Nat.sub_add_cancel (hb_lo i hiT)]
            · rw [dif_neg hiT, if_neg hiT, if_neg hiT, add_zero]
          have hper' : ∑ i : Fin m, p.1 i + ∑ i : Fin m, (if i.val ∈ T then p.2 i else 0) = n := by
            rw [← Finset.sum_add_distrib, ← hper]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hiT : i.val ∈ T
            · have hlt : p.1 i < p.2 i := by rw [← mem_nonSingletons, hns]; exact hiT
              rw [if_pos hiT, if_neg (ne_of_lt hlt)]
            · have heq : p.1 i = p.2 i := by
                have hnotlt : ¬ p.1 i < p.2 i := by rwa [← mem_nonSingletons, hns]
                exact le_antisymm (hrp.1 i) (le_of_not_gt hnotlt)
              rw [if_neg hiT, if_pos heq, add_zero]
          omega
        omega
      refine ⟨u, mem_monoTuples.mpr ⟨hu_mono, hu_sum⟩, ?_⟩
      ext i
      · dsimp [mkA]; rw [hu_a i, Nat.sub_add_cancel (ha_lo i)]
      · dsimp [mkB, mkA]
        split_ifs with hiT
        · rw [hu_b i hiT, Nat.sub_add_cancel (hb_lo i hiT)]
        · rw [hu_a i, Nat.sub_add_cancel (ha_lo i)]
          have hnotlt : ¬ p.1 i < p.2 i := by rwa [← mem_nonSingletons, hns]
          exact le_antisymm (hrp.1 i) (le_of_not_gt hnotlt)
  · have hneg : (n : ℤ) - (minSumOut m T : ℤ) < 0 := by omega
    rw [Pz_neg hneg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp hns
    simp only [runsOut, Finset.mem_filter] at hp
    rcases hp with ⟨_, hrp, hge1, hper⟩
    obtain ⟨ha_lo, hb_lo⟩ := hlower p.1 p.2 hrp hge1 hns
    have hsum_le : minSumOut m T ≤ n := by
      rw [← minSumOut_eq m T hT, ← hper]
      have hA : ∑ i ∈ Finset.range m, (i + 1 + posOut T i) ≤ ∑ i : Fin m, p.1 i := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => i + 1 + posOut T i) m]
        exact Finset.sum_le_sum fun i _ => ha_lo i
      have hB : ∑ i ∈ T, (i + 2 + posOut T i) ≤ ∑ i : Fin m, (if i.val ∈ T then p.2 i else 0) := by
        have hT_eq : ∑ i ∈ T, (i + 2 + posOut T i) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val ∈ T), (i.val + 2 + posOut T i.val) := by
          symm
          refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
          · intro i hi; exact (Finset.mem_filter.mp hi).2
          · intro i1 _ i2 _ hEq; exact Fin.ext hEq
          · intro x hx
            exact ⟨⟨x, Finset.mem_range.mp (hT hx)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
          · intro _ _; rfl
        rw [hT_eq, ← Finset.sum_filter]
        exact Finset.sum_le_sum fun i hi => hb_lo i (Finset.mem_filter.mp hi).2
      have hper' : ∑ i : Fin m, p.1 i + ∑ i : Fin m, (if i.val ∈ T then p.2 i else 0) =
          ∑ i : Fin m, if p.1 i = p.2 i then p.1 i else p.1 i + p.2 i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hiT : i.val ∈ T
        · have hlt : p.1 i < p.2 i := by rw [← mem_nonSingletons, hns]; exact hiT
          rw [if_pos hiT, if_neg (ne_of_lt hlt)]
        · have heq : p.1 i = p.2 i := by
            have hnotlt : ¬ p.1 i < p.2 i := by rwa [← mem_nonSingletons, hns]
            exact le_antisymm (hrp.1 i) (le_of_not_gt hnotlt)
          rw [if_neg hiT, if_pos heq, add_zero]
      omega
    exact hle hsum_le

/-- Counting `runsIn n m` with fixed non-singleton set `T ⊆ Finset.range (m + 1)`. -/
lemma card_runsIn_filter (n m : ℕ) (T : Finset ℕ) (hT : T ⊆ Finset.range (m + 1)) :
    ((runsIn n m).filter fun p => nonSingletons p.1 p.2 = T).card =
      Pz ((n : ℤ) - (minSumIn m T : ℤ)) (m + T.card) := by
  have hpos_succ_ge : ∀ i : Fin m, 1 ≤ posOut T i.succ.val := fun i => by
    unfold posOut; simp only [Fin.val_succ]; omega
  have hpos_succ_lt : ∀ i : Fin m, posOut T i.succ.val - 1 < m + T.card := fun i => by
    have hge := hpos_succ_ge i
    have h1 : posOut T i.succ.val < posOut T (m + 1) := posOut_mono T i.succ.isLt
    rw [posOut_end hT] at h1
    omega
  have hpos_b_lt : ∀ (i : Fin (m + 1)), i.val ∈ T → posOut T i.val < m + T.card := fun i hiT => by
    have h1 : posOut T i.val + 2 = posOut T (i.val + 1) := by rw [posOut_succ, if_pos hiT]
    have h2 : posOut T (i.val + 1) ≤ posOut T (m + 1) :=
      (posOut_mono T).monotone (Nat.succ_le_of_lt i.isLt)
    rw [posOut_end hT] at h2
    omega
  have hcover : ∀ {j : ℕ}, j < m + T.card →
      (∃ i : Fin m, j = posOut T i.succ.val - 1) ∨
      (∃ i : Fin (m + 1), i.val ∈ T ∧ j = posOut T i.val) := by
    intro j hj
    have hj1 : j + 1 < (m + 1) + T.card := by omega
    rcases posOut_cover hT hj1 with ⟨i, him, h0 | ⟨hiT, h1⟩⟩
    · have hi_pos : 0 < i := by
        by_contra h0'; have : i = 0 := by omega
        subst this; simp [posOut] at h0
      left
      refine ⟨⟨i - 1, by omega⟩, ?_⟩
      have : (⟨i - 1, by omega⟩ : Fin m).succ.val = i := by simp; omega
      rw [this]; omega
    · right
      exact ⟨⟨i, him⟩, hiT, by dsimp; omega⟩
  have hsum_split : ∀ u : Fin (m + T.card) → ℕ,
      ∑ j : Fin (m + T.card), u j =
        ∑ i : Fin m, u ⟨posOut T i.succ.val - 1, hpos_succ_lt i⟩ +
        ∑ i : Fin (m + 1), if hiT : i.val ∈ T then u ⟨posOut T i.val, hpos_b_lt i hiT⟩ else 0 := by
    intro u
    let A : Finset (Fin (m + T.card)) :=
      Finset.univ.image fun i : Fin m => ⟨posOut T i.succ.val - 1, hpos_succ_lt i⟩
    let B : Finset (Fin (m + T.card)) :=
      (Finset.univ.filter (fun i : Fin (m + 1) => i.val ∈ T)).attach.image
        fun i => ⟨posOut T i.1.val, hpos_b_lt i.1 ((Finset.mem_filter (p := fun i : Fin (m + 1) => i.val ∈ T)).mp i.2).2⟩
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rcases Finset.mem_image.mp hxA with ⟨i1, _, rfl⟩
      rcases Finset.mem_image.mp hxB with ⟨⟨i2, hi2⟩, _, hEq⟩
      have hi2T : i2.val ∈ T := (Finset.mem_filter.mp hi2).2
      have hval : posOut T i2.val = posOut T i1.succ.val - 1 := by
        simpa using congrArg Fin.val hEq
      have hge := hpos_succ_ge i1
      rcases lt_trichotomy i2.val i1.succ.val with hlt | heq | hgt
      · have h1 : posOut T (i2.val + 1) ≤ posOut T i1.succ.val :=
          (posOut_mono T).monotone (Nat.succ_le_of_lt hlt)
        rw [posOut_succ, if_pos hi2T] at h1
        omega
      · rw [heq] at hval; omega
      · have h1 := posOut_mono T hgt; omega
    have hun : A ∪ B = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      rcases hcover x.isLt with ⟨i, h0⟩ | ⟨i, hiT, h1⟩
      · left; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Fin.ext h0.symm⟩
      · right
        exact Finset.mem_image.mpr ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiT⟩⟩,
          Finset.mem_attach _ _, Fin.ext h1.symm⟩
    rw [← hun, Finset.sum_union hdisj]
    congr 1
    · rw [Finset.sum_image]
      intro i1 _ i2 _ hEq
      have hge1 := hpos_succ_ge i1
      have hge2 := hpos_succ_ge i2
      have hv : posOut T i1.succ.val = posOut T i2.succ.val := by
        have := congrArg Fin.val hEq; dsimp only at this; omega
      have := posOut_mono T |>.injective hv
      exact Fin.ext (by simp at this; exact this)
    · rw [Finset.sum_image]
      · rw [← Finset.sum_filter_of_ne (p := fun i : Fin (m + 1) => i.val ∈ T)
            (f := fun i : Fin (m + 1) => if hiT : i.val ∈ T then u ⟨posOut T i.val, hpos_b_lt i hiT⟩ else 0)]
        · rw [← Finset.sum_attach (Finset.univ.filter (fun i : Fin (m + 1) => i.val ∈ T))]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [dif_pos (Finset.mem_filter.mp i.2).2]
        · intro i _ hne; by_contra hnot; exact hne (dif_neg hnot)
      · intro i1 _ i2 _ hEq
        exact Subtype.ext (Fin.ext (posOut_mono T |>.injective (congrArg Fin.val hEq)))
  have hlower : ∀ (a b : Fin (m + 1) → ℕ), IsRunPair a b → a 0 = 0 → nonSingletons a b = T →
      (∀ i : Fin (m + 1), i.val + posOut T i.val ≤ a i) ∧
      (∀ i : Fin (m + 1), i.val ∈ T → i.val + 1 + posOut T i.val ≤ b i) := by
    intro a b hrp ha0 hns
    have hstep_a : ∀ (i : ℕ) (hi : i < m + 1), i + posOut T i ≤ a ⟨i, hi⟩ := by
      intro i
      induction i with
      | zero =>
        intro hi
        simp only [posOut, Finset.filter_false_of_mem (fun _ _ => Nat.not_lt_zero _),
          Finset.card_empty]
        omega
      | succ i ihi =>
        intro hi
        have hprev := ihi (by omega)
        rw [posOut_succ]
        have hsep := hrp.2 ⟨i, by omega⟩ hi
        dsimp only at hsep
        by_cases hiT : i ∈ T
        · rw [if_pos hiT]
          have hlt : a ⟨i, by omega⟩ < b ⟨i, by omega⟩ := by
            rw [← mem_nonSingletons, hns]; exact hiT
          omega
        · rw [if_neg hiT]
          have hab := hrp.1 ⟨i, by omega⟩
          omega
    refine ⟨fun i => hstep_a i.val i.isLt, fun i hiT => ?_⟩
    have hlt : a i < b i := by rw [← mem_nonSingletons, hns]; exact hiT
    have h1 := hstep_a i.val i.isLt
    simp only [Fin.eta] at h1
    omega
  by_cases hle : minSumIn m T ≤ n
  · have hsub : (n : ℤ) - (minSumIn m T : ℤ) = ((n - minSumIn m T : ℕ) : ℤ) := by omega
    rw [hsub, Pz_ofNat, ← card_monoTuples]
    symm
    let mkA : (Fin (m + T.card) → ℕ) → Fin (m + 1) → ℕ := fun u =>
      Fin.cons 0 fun i : Fin m => u ⟨posOut T i.succ.val - 1, hpos_succ_lt i⟩ + (i.succ.val + posOut T i.succ.val)
    let mkB : (Fin (m + T.card) → ℕ) → Fin (m + 1) → ℕ := fun u i =>
      if hiT : i.val ∈ T then
        u ⟨posOut T i.val, hpos_b_lt i hiT⟩ + (i.val + 1 + posOut T i.val)
      else mkA u i
    refine Finset.card_bij (fun u _ => (mkA u, mkB u)) ?_ ?_ ?_
    · intro u hu
      rw [mem_monoTuples] at hu
      simp only [Finset.mem_filter, runsIn, Finset.mem_product, Fintype.mem_piFinset,
        Finset.mem_range]
      have hmkA0 : mkA u 0 = 0 := rfl
      have hmkAs : ∀ i : Fin m, mkA u i.succ =
          u ⟨posOut T i.succ.val - 1, hpos_succ_lt i⟩ + (i.succ.val + posOut T i.succ.val) :=
        fun _ => rfl
      have hrp : IsRunPair (mkA u) (mkB u) := by
        refine ⟨fun i => ?_, fun i hi => ?_⟩
        · dsimp only [mkB]
          split_ifs with hiT
          · revert hiT
            refine Fin.cases (fun hiT => ?_) (fun j hiT => ?_) i
            · rw [hmkA0]; omega
            · rw [hmkAs j]
              have hge := hpos_succ_ge j
              have hm : u ⟨posOut T j.succ.val - 1, hpos_succ_lt j⟩ ≤
                  u ⟨posOut T j.succ.val, hpos_b_lt j.succ hiT⟩ :=
                hu.1 (Fin.mk_le_mk.mpr (by omega))
              omega
          · exact le_rfl
        · have hjlt : i.val < m := by omega
          have hfin : (⟨i.val + 1, hi⟩ : Fin (m + 1)) = (⟨i.val, hjlt⟩ : Fin m).succ := by ext; rfl
          rw [hfin, hmkAs ⟨i.val, hjlt⟩]
          dsimp only [mkB]
          split_ifs with hiT
          · have hp : posOut T (i.val + 1) = posOut T i.val + 2 := by rw [posOut_succ, if_pos hiT]
            have hm : u ⟨posOut T i.val, hpos_b_lt i hiT⟩ ≤
                u ⟨posOut T (⟨i.val, hjlt⟩ : Fin m).succ.val - 1, hpos_succ_lt ⟨i.val, hjlt⟩⟩ :=
              hu.1 (Fin.mk_le_mk.mpr (by simp only [Fin.val_succ]; omega))
            simp only [Fin.val_succ] at hm ⊢
            omega
          · have hp : posOut T (i.val + 1) = posOut T i.val + 1 := by rw [posOut_succ, if_neg hiT]
            revert hi hjlt hiT hp
            refine Fin.cases (fun hi hjlt hiT hp => ?_) (fun j hi hjlt hiT hp => ?_) i
            · rw [hmkA0]; simp only [Fin.val_zero, Fin.val_succ] at hp ⊢; omega
            · rw [hmkAs j]
              have hge := hpos_succ_ge j
              have hm : u ⟨posOut T j.succ.val - 1, hpos_succ_lt j⟩ ≤
                  u ⟨posOut T (⟨j.succ.val, hjlt⟩ : Fin m).succ.val - 1, hpos_succ_lt ⟨j.succ.val, hjlt⟩⟩ := by
                refine hu.1 (Fin.mk_le_mk.mpr ?_)
                simp only [Fin.val_succ]
                exact Nat.sub_le_sub_right ((posOut_mono T).monotone (by omega)) 1
              simp only [Fin.val_succ] at hge hp hm ⊢
              omega
      have hns : nonSingletons (mkA u) (mkB u) = T := by
        ext x
        by_cases hx : x < m + 1
        · rw [mem_nonSingletons (i := ⟨x, hx⟩)]
          dsimp only [mkB]
          split_ifs with hxT
          · refine ⟨fun _ => hxT, fun _ => ?_⟩
            cases x with
            | zero =>
              have h0 : mkA u ⟨0, hx⟩ = 0 := hmkA0
              rw [h0]; omega
            | succ x' =>
              have hmk : mkA u ⟨x' + 1, hx⟩ = mkA u (⟨x', by omega⟩ : Fin m).succ := rfl
              rw [hmk, hmkAs ⟨x', by omega⟩]
              have hm : u ⟨posOut T (⟨x', by omega⟩ : Fin m).succ.val - 1, hpos_succ_lt ⟨x', by omega⟩⟩ ≤
                  u ⟨posOut T (x' + 1), hpos_b_lt ⟨x' + 1, hx⟩ hxT⟩ :=
                hu.1 (Fin.mk_le_mk.mpr (by simp only [Fin.val_succ]; omega))
              simp only [Fin.val_succ] at hm ⊢
              omega
          · exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h hxT⟩
        · constructor
          · intro hmem; exact absurd (Finset.mem_range.mp (nonSingletons_subset _ _ hmem)) hx
          · intro hmem; exact absurd (Finset.mem_range.mp (hT hmem)) hx
      have hper :
          ∑ i : Fin (m + 1), (if mkA u i = mkB u i then mkA u i else mkA u i + mkB u i) = n := by
        have hterm :
            ∑ i : Fin (m + 1), (if mkA u i = mkB u i then mkA u i else mkA u i + mkB u i) =
              ∑ i : Fin (m + 1), mkA u i +
              ∑ i : Fin (m + 1), if hiT : i.val ∈ T then mkB u i else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hiT : i.val ∈ T
          · have hlt : mkA u i < mkB u i := by rw [← mem_nonSingletons, hns]; exact hiT
            rw [if_neg (ne_of_lt hlt), dif_pos hiT]
          · have heq : mkA u i = mkB u i := by dsimp [mkB]; rw [dif_neg hiT]
            rw [if_pos heq, dif_neg hiT, add_zero]
        rw [hterm, Fin.sum_univ_succ, hmkA0, zero_add]
        have hsumA :
            ∑ i : Fin m, mkA u i.succ =
              ∑ i : Fin m, u ⟨posOut T i.succ.val - 1, hpos_succ_lt i⟩ +
              ∑ i ∈ Finset.range (m + 1), (i + posOut T i) := by
          simp only [hmkAs]
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_range_succ', show (0 : ℕ) + posOut T 0 = 0 by simp [posOut], add_zero]
          exact Fin.sum_univ_eq_sum_range (fun i => (i + 1) + posOut T (i + 1)) m
        have hsumB :
            ∑ i : Fin (m + 1), (if hiT : i.val ∈ T then mkB u i else 0) =
              ∑ i : Fin (m + 1), (if hiT : i.val ∈ T then u ⟨posOut T i.val, hpos_b_lt i hiT⟩ else 0) +
              ∑ i ∈ T, (i + 1 + posOut T i) := by
          have hT_eq : ∑ i ∈ T, (i + 1 + posOut T i) =
              ∑ i : Fin (m + 1), (if i.val ∈ T then i.val + 1 + posOut T i.val else 0) := by
            rw [← Finset.sum_filter]
            symm
            refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
            · intro i hi; exact (Finset.mem_filter.mp hi).2
            · intro i1 _ i2 _ hEq; exact Fin.ext hEq
            · intro x hx
              exact ⟨⟨x, Finset.mem_range.mp (hT hx)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
            · intro _ _; rfl
          rw [hT_eq, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hiT : i.val ∈ T
          · simp [mkB, dif_pos hiT, if_pos hiT]
          · simp [dif_neg hiT, if_neg hiT]
        rw [hsumA, hsumB]
        have htot_u := hsum_split u
        rw [hu.2] at htot_u
        have hmin := minSumIn_eq m T hT
        omega
      refine ⟨⟨⟨fun i => ?_, fun i => ?_⟩, hrp, hmkA0, hper⟩, hns⟩
      · have hle_sum : mkA u i ≤ ∑ j : Fin (m + 1), if mkA u j = mkB u j then mkA u j else mkA u j + mkB u j := by
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
          split_ifs <;> omega
        omega
      · have hle_sum : mkB u i ≤ ∑ j : Fin (m + 1), if mkA u j = mkB u j then mkA u j else mkA u j + mkB u j := by
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
          split_ifs <;> omega
        omega
    · intro u1 _ u2 _ hEq
      have hEq1 := congrArg Prod.fst hEq
      have hEq2 := congrArg Prod.snd hEq
      funext j
      rcases hcover j.isLt with ⟨i, h0⟩ | ⟨i, hiT, h1⟩
      · have hj : j = ⟨posOut T i.succ.val - 1, hpos_succ_lt i⟩ := Fin.ext h0
        rw [hj]
        have := congrFun hEq1 i.succ
        simp only [mkA, Fin.cons_succ] at this; omega
      · have hj : j = ⟨posOut T i.val, hpos_b_lt i hiT⟩ := Fin.ext h1
        rw [hj]
        have := congrFun hEq2 i
        dsimp [mkB] at this
        rw [dif_pos hiT, dif_pos hiT] at this
        omega
    · intro p hp
      simp only [Finset.mem_filter, runsIn] at hp
      rcases hp with ⟨⟨_, hrp, ha0, hper⟩, hns⟩
      obtain ⟨ha_lo, hb_lo⟩ := hlower p.1 p.2 hrp ha0 hns
      let u : Fin (m + T.card) → ℕ := fun j =>
        let i := (posOut_cover hT (by omega : j.val + 1 < (m + 1) + T.card)).choose
        let hi := (posOut_cover hT (by omega : j.val + 1 < (m + 1) + T.card)).choose_spec.1
        if j.val + 1 = posOut T i then p.1 ⟨i, hi⟩ - (i + posOut T i)
        else p.2 ⟨i, hi⟩ - (i + 1 + posOut T i)
      have hu_a : ∀ i : Fin m,
          u ⟨posOut T i.succ.val - 1, hpos_succ_lt i⟩ =
            p.1 i.succ - (i.succ.val + posOut T i.succ.val) := by
        intro i
        dsimp only [u]
        have hge := hpos_succ_ge i
        have hlt_cov : posOut T i.succ.val - 1 + 1 < (m + 1) + T.card := by
          have := hpos_succ_lt i; omega
        set i0 := (posOut_cover hT hlt_cov).choose with hi0_def
        have hi0 := (posOut_cover hT hlt_cov).choose_spec
        rw [← hi0_def] at hi0
        change (if posOut T i.succ.val - 1 + 1 = posOut T i0 then p.1 ⟨i0, hi0.1⟩ - (i0 + posOut T i0)
          else p.2 ⟨i0, hi0.1⟩ - (i0 + 1 + posOut T i0)) = _
        rcases hi0.2 with h0 | ⟨hi0T, h1⟩
        · have heq : i0 = i.succ.val := posOut_mono T |>.injective (by omega : posOut T i0 = posOut T i.succ.val)
          rw [if_pos (by rw [heq]; omega)]
          have hfin : (⟨i0, hi0.1⟩ : Fin (m + 1)) = i.succ := Fin.ext heq
          rw [hfin, heq]
        · exfalso
          rcases lt_trichotomy i0 i.succ.val with hlt | heq | hgt
          · have h2 : posOut T (i0 + 1) ≤ posOut T i.succ.val := (posOut_mono T).monotone (Nat.succ_le_of_lt hlt)
            rw [posOut_succ, if_pos hi0T] at h2; omega
          · rw [heq] at h1; omega
          · have h2 := posOut_mono T hgt; omega
      have hu_b : ∀ (i : Fin (m + 1)) (hiT : i.val ∈ T),
          u ⟨posOut T i.val, hpos_b_lt i hiT⟩ = p.2 i - (i.val + 1 + posOut T i.val) := by
        intro i hiT
        dsimp only [u]
        have hlt_cov : posOut T i.val + 1 < (m + 1) + T.card := by
          have := hpos_b_lt i hiT; omega
        set i0 := (posOut_cover hT hlt_cov).choose with hi0_def
        have hi0 := (posOut_cover hT hlt_cov).choose_spec
        rw [← hi0_def] at hi0
        change (if posOut T i.val + 1 = posOut T i0 then p.1 ⟨i0, hi0.1⟩ - (i0 + posOut T i0)
          else p.2 ⟨i0, hi0.1⟩ - (i0 + 1 + posOut T i0)) = _
        rcases hi0.2 with h0 | ⟨hi0T, h1⟩
        · exfalso
          rcases lt_trichotomy i.val i0 with hlt | heq | hgt
          · have h2 : posOut T (i.val + 1) ≤ posOut T i0 := (posOut_mono T).monotone (Nat.succ_le_of_lt hlt)
            rw [posOut_succ, if_pos hiT] at h2; omega
          · rw [heq] at h0; omega
          · have h2 := posOut_mono T hgt; omega
        · have heq : i0 = i.val := posOut_mono T |>.injective (by omega : posOut T i0 = posOut T i.val)
          have hne : posOut T i.val + 1 ≠ posOut T i0 := by rw [heq]; omega
          rw [if_neg hne]
          have hfin : (⟨i0, hi0.1⟩ : Fin (m + 1)) = i := Fin.ext heq
          rw [hfin, heq]
      have hu_mono : Monotone u := by
        refine monotone_of_step fun j hj => ?_
        rcases hcover (by omega : j < m + T.card) with ⟨i, h0⟩ | ⟨i, hiT, h1⟩
        · have hj_eq : (⟨j, by omega⟩ : Fin (m + T.card)) = ⟨posOut T i.succ.val - 1, hpos_succ_lt i⟩ :=
            Fin.ext h0
          rw [hj_eq, hu_a i]
          have hge := hpos_succ_ge i
          by_cases hiT : i.succ.val ∈ T
          · have hj1_eq : (⟨j + 1, hj⟩ : Fin (m + T.card)) = ⟨posOut T i.succ.val, hpos_b_lt i.succ hiT⟩ :=
              Fin.ext (by dsimp only; simp only [Fin.val_succ] at h0 hge ⊢; omega)
            rw [hj1_eq, hu_b i.succ hiT]
            have hlt : p.1 i.succ < p.2 i.succ := by rw [← mem_nonSingletons, hns]; exact hiT
            omega
          · have hi1 : i.val + 1 < m := by
              by_contra hge'
              have hEqm : i.succ.val + 1 = m + 1 := by simp only [Fin.val_succ]; omega
              have hp1 : posOut T (i.succ.val + 1) = posOut T i.succ.val + 1 := by
                rw [posOut_succ, if_neg hiT]
              rw [hEqm, posOut_end hT] at hp1
              omega
            have hp1 : posOut T (i.succ.val + 1) = posOut T i.succ.val + 1 := by
              rw [posOut_succ, if_neg hiT]
            have hj1_eq : (⟨j + 1, hj⟩ : Fin (m + T.card)) =
                ⟨posOut T (⟨i.val + 1, hi1⟩ : Fin m).succ.val - 1, hpos_succ_lt ⟨i.val + 1, hi1⟩⟩ :=
              Fin.ext (by dsimp only; simp only [Fin.val_succ] at h0 hge hp1 ⊢; omega)
            rw [hj1_eq, hu_a ⟨i.val + 1, hi1⟩]
            have hsep := hrp.2 i.succ (by simp only [Fin.val_succ]; omega)
            have hab := hrp.1 i.succ
            have hfin : (⟨i.succ.val + 1, by simp only [Fin.val_succ]; omega⟩ : Fin (m + 1)) =
                (⟨i.val + 1, hi1⟩ : Fin m).succ := by ext; simp
            rw [hfin] at hsep
            simp only [Fin.val_succ] at hp1 ⊢
            omega
        · have hj_eq : (⟨j, by omega⟩ : Fin (m + T.card)) = ⟨posOut T i.val, hpos_b_lt i hiT⟩ :=
            Fin.ext h1
          rw [hj_eq, hu_b i hiT]
          have hi1 : i.val < m := by
            by_contra hge'
            have hEqm : i.val + 1 = m + 1 := by omega
            have hp1 : posOut T (i.val + 1) = posOut T i.val + 2 := by rw [posOut_succ, if_pos hiT]
            rw [hEqm, posOut_end hT] at hp1
            omega
          have hp1 : posOut T (i.val + 1) = posOut T i.val + 2 := by rw [posOut_succ, if_pos hiT]
          have hj1_eq : (⟨j + 1, hj⟩ : Fin (m + T.card)) =
              ⟨posOut T (⟨i.val, hi1⟩ : Fin m).succ.val - 1, hpos_succ_lt ⟨i.val, hi1⟩⟩ :=
            Fin.ext (by dsimp only; simp only [Fin.val_succ]; omega)
          rw [hj1_eq, hu_a ⟨i.val, hi1⟩]
          have hsep := hrp.2 i (by omega)
          have hfin : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) = (⟨i.val, hi1⟩ : Fin m).succ := rfl
          rw [hfin] at hsep
          simp only [Fin.val_succ]
          omega
      have hu_sum : ∑ j : Fin (m + T.card), u j = n - minSumIn m T := by
        have htot : ∑ j : Fin (m + T.card), u j + minSumIn m T = n := by
          rw [hsum_split u, ← minSumIn_eq m T hT]
          have hA :
              ∑ i : Fin m, u ⟨posOut T i.succ.val - 1, hpos_succ_lt i⟩ +
              ∑ i ∈ Finset.range (m + 1), (i + posOut T i) =
              ∑ i : Fin (m + 1), p.1 i := by
            rw [Finset.sum_range_succ', show (0 : ℕ) + posOut T 0 = 0 by simp [posOut], add_zero,
              ← Fin.sum_univ_eq_sum_range (fun i => (i + 1) + posOut T (i + 1)) m,
              ← Finset.sum_add_distrib, Fin.sum_univ_succ, ha0, zero_add]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hlo := ha_lo i.succ
            rw [hu_a i]
            simp only [Fin.val_succ] at hlo ⊢
            exact Nat.sub_add_cancel hlo
          have hB :
              ∑ i : Fin (m + 1), (if hiT : i.val ∈ T then u ⟨posOut T i.val, hpos_b_lt i hiT⟩ else 0) +
              ∑ i ∈ T, (i + 1 + posOut T i) =
              ∑ i : Fin (m + 1), if i.val ∈ T then p.2 i else 0 := by
            have hT_eq : ∑ i ∈ T, (i + 1 + posOut T i) =
                ∑ i : Fin (m + 1), (if i.val ∈ T then i.val + 1 + posOut T i.val else 0) := by
              rw [← Finset.sum_filter]
              symm
              refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
              · intro i hi; exact (Finset.mem_filter.mp hi).2
              · intro i1 _ i2 _ hEq; exact Fin.ext hEq
              · intro x hx
                exact ⟨⟨x, Finset.mem_range.mp (hT hx)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
              · intro _ _; rfl
            rw [hT_eq, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hiT : i.val ∈ T
            · rw [dif_pos hiT, if_pos hiT, if_pos hiT, hu_b i hiT, Nat.sub_add_cancel (hb_lo i hiT)]
            · rw [dif_neg hiT, if_neg hiT, if_neg hiT, add_zero]
          have hper' : ∑ i : Fin (m + 1), p.1 i + ∑ i : Fin (m + 1), (if i.val ∈ T then p.2 i else 0) = n := by
            rw [← Finset.sum_add_distrib, ← hper]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hiT : i.val ∈ T
            · have hlt : p.1 i < p.2 i := by rw [← mem_nonSingletons, hns]; exact hiT
              rw [if_pos hiT, if_neg (ne_of_lt hlt)]
            · have heq : p.1 i = p.2 i := by
                have hnotlt : ¬ p.1 i < p.2 i := by rwa [← mem_nonSingletons, hns]
                exact le_antisymm (hrp.1 i) (le_of_not_gt hnotlt)
              rw [if_neg hiT, if_pos heq, add_zero]
          omega
        omega
      refine ⟨u, mem_monoTuples.mpr ⟨hu_mono, hu_sum⟩, ?_⟩
      ext i
      · refine Fin.cases ?_ (fun j => ?_) i
        · exact ha0.symm
        · change u ⟨posOut T j.succ.val - 1, hpos_succ_lt j⟩ + (j.succ.val + posOut T j.succ.val) = p.1 j.succ
          rw [hu_a j, Nat.sub_add_cancel (ha_lo j.succ)]
      · dsimp only [mkB]
        split_ifs with hiT
        · rw [hu_b i hiT, Nat.sub_add_cancel (hb_lo i hiT)]
        · have hnotlt : ¬ p.1 i < p.2 i := by rwa [← mem_nonSingletons, hns]
          have heq : p.1 i = p.2 i := le_antisymm (hrp.1 i) (le_of_not_gt hnotlt)
          rw [← heq]
          refine Fin.cases ?_ (fun j => ?_) i
          · exact ha0.symm
          · change u ⟨posOut T j.succ.val - 1, hpos_succ_lt j⟩ + (j.succ.val + posOut T j.succ.val) = p.1 j.succ
            rw [hu_a j, Nat.sub_add_cancel (ha_lo j.succ)]
  · have hneg : (n : ℤ) - (minSumIn m T : ℤ) < 0 := by omega
    rw [Pz_neg hneg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp hns
    simp only [runsIn, Finset.mem_filter] at hp
    rcases hp with ⟨_, hrp, ha0, hper⟩
    obtain ⟨ha_lo, hb_lo⟩ := hlower p.1 p.2 hrp ha0 hns
    have hsum_le : minSumIn m T ≤ n := by
      rw [← minSumIn_eq m T hT, ← hper]
      have hA : ∑ i ∈ Finset.range (m + 1), (i + posOut T i) ≤ ∑ i : Fin (m + 1), p.1 i := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => i + posOut T i) (m + 1)]
        exact Finset.sum_le_sum fun i _ => ha_lo i
      have hB : ∑ i ∈ T, (i + 1 + posOut T i) ≤ ∑ i : Fin (m + 1), (if i.val ∈ T then p.2 i else 0) := by
        have hT_eq : ∑ i ∈ T, (i + 1 + posOut T i) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.val ∈ T), (i.val + 1 + posOut T i.val) := by
          symm
          refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
          · intro i hi; exact (Finset.mem_filter.mp hi).2
          · intro i1 _ i2 _ hEq; exact Fin.ext hEq
          · intro x hx
            exact ⟨⟨x, Finset.mem_range.mp (hT hx)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
          · intro _ _; rfl
        rw [hT_eq, ← Finset.sum_filter]
        exact Finset.sum_le_sum fun i hi => hb_lo i (Finset.mem_filter.mp hi).2
      have hper' : ∑ i : Fin (m + 1), p.1 i + ∑ i : Fin (m + 1), (if i.val ∈ T then p.2 i else 0) =
          ∑ i : Fin (m + 1), if p.1 i = p.2 i then p.1 i else p.1 i + p.2 i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hiT : i.val ∈ T
        · have hlt : p.1 i < p.2 i := by rw [← mem_nonSingletons, hns]; exact hiT
          rw [if_pos hiT, if_neg (ne_of_lt hlt)]
        · have heq : p.1 i = p.2 i := by
            have hnotlt : ¬ p.1 i < p.2 i := by rwa [← mem_nonSingletons, hns]
            exact le_antisymm (hrp.1 i) (le_of_not_gt hnotlt)
          rw [if_neg hiT, if_pos heq, add_zero]
      omega
    exact hle hsum_le

lemma card_runsOut (n m : ℕ) :
    (runsOut n m).card = Pz ((n : ℤ) - ((m ^ 2 : ℕ) : ℤ)) (2 * m) := by
  have hpart :
      (runsOut n m).card =
        ∑ T ∈ (Finset.range m).powerset,
          ((runsOut n m).filter fun p => nonSingletons p.1 p.2 = T).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun hp => ⟨nonSingletons p.1 p.2, nonSingletons_subset p.1 p.2, hp, rfl⟩,
        fun ⟨_, _, hp, _⟩ => hp⟩
    · intro T1 _ T2 _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart]
  calc ∑ T ∈ (Finset.range m).powerset,
          ((runsOut n m).filter fun p => nonSingletons p.1 p.2 = T).card
      = ∑ T ∈ (Finset.range m).powerset,
          Pz (((n : ℤ) - ((m ^ 2 : ℕ) : ℤ)) -
            ∑ i ∈ T, ((m + i + 1 : ℕ) : ℤ) - (T.card.choose 2 : ℤ)) (m + T.card) := by
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [card_runsOut_filter n m T (Finset.mem_powerset.mp hT)]
        congr 1
        unfold minSumOut
        push_cast
        ring
    _ = Pz ((n : ℤ) - ((m ^ 2 : ℕ) : ℤ)) (m + m) := sum_Pz_powerset m m _
    _ = Pz ((n : ℤ) - ((m ^ 2 : ℕ) : ℤ)) (2 * m) := by rw [two_mul]

lemma card_runsIn (n m : ℕ) :
    (runsIn n m).card = Pz ((n : ℤ) - ((m * (m + 1) : ℕ) : ℤ)) (2 * m + 1) := by
  have hpart :
      (runsIn n m).card =
        ∑ T ∈ (Finset.range (m + 1)).powerset,
          ((runsIn n m).filter fun p => nonSingletons p.1 p.2 = T).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun hp => ⟨nonSingletons p.1 p.2, nonSingletons_subset p.1 p.2, hp, rfl⟩,
        fun ⟨_, _, hp, _⟩ => hp⟩
    · intro T1 _ T2 _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart]
  calc ∑ T ∈ (Finset.range (m + 1)).powerset,
          ((runsIn n m).filter fun p => nonSingletons p.1 p.2 = T).card
      = ∑ T ∈ (Finset.range (m + 1)).powerset,
          Pz (((n : ℤ) - ((m * (m + 1) : ℕ) : ℤ)) -
            ∑ i ∈ T, ((m + i + 1 : ℕ) : ℤ) - (T.card.choose 2 : ℤ)) (m + T.card) := by
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [card_runsIn_filter n m T (Finset.mem_powerset.mp hT)]
        congr 1
        unfold minSumIn
        push_cast
        ring
    _ = Pz ((n : ℤ) - ((m * (m + 1) : ℕ) : ℤ)) (m + (m + 1)) := sum_Pz_powerset m (m + 1) _
    _ = Pz ((n : ℤ) - ((m * (m + 1) : ℕ) : ℤ)) (2 * m + 1) := by congr 1; omega

/-- Exact formula for `A182372 n`. -/
lemma perimeter_side (n : ℕ) :
    A182372 n =
      ∑ m ∈ Finset.range (n + 1),
        (Pz ((n : ℤ) - ((m ^ 2 : ℕ) : ℤ)) (2 * m) +
         Pz ((n : ℤ) - ((m * (m + 1) : ℕ) : ℤ)) (2 * m + 1)) := by
  rw [A182372, ← Finset.card_filter_add_card_filter_not (p := fun S : Finset ℕ => 0 ∉ S),
    Finset.sum_add_distrib]
  congr 1
  · -- `0 ∉ S`
    have hle_m : ∀ S ∈ ((Finset.range (n + 1)).powerset.filter fun S => perim S = n).filter (fun S => 0 ∉ S),
        (leftEnds S).card < n + 1 := by
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      have hsub : leftEnds S ⊆ Finset.Ico 1 (n + 1) := by
        intro x hx
        have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
        have hxlt : x < n + 1 := Finset.mem_range.mp (hS.1.1 hxS)
        have hx0 : x ≠ 0 := fun h => hS.2 (h ▸ hxS)
        exact Finset.mem_Ico.mpr ⟨by omega, hxlt⟩
      have := Finset.card_le_card hsub
      rw [Nat.card_Ico] at this
      omega
    have hpart :
        (((Finset.range (n + 1)).powerset.filter fun S => perim S = n).filter (fun S => 0 ∉ S)).card =
          ∑ m ∈ Finset.range (n + 1),
            ((((Finset.range (n + 1)).powerset.filter fun S => perim S = n).filter (fun S => 0 ∉ S)).filter
              fun S => (leftEnds S).card = m).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext S
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun h => ⟨(leftEnds S).card, hle_m S (by simpa [Finset.mem_filter] using h), h, rfl⟩,
          fun ⟨_, _, h, _⟩ => h⟩
      · intro m1 _ m2 _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro S h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← card_runsOut n m]
    symm
    refine Finset.card_bij (fun p _ => setOfRuns p.1 p.2) ?_ ?_ ?_
    · intro p hp
      simp only [runsOut, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
        Finset.mem_range] at hp
      rcases hp with ⟨⟨_, hb⟩, hrp, hge1, hper⟩
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro x hx
        simp only [setOfRuns, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_Icc, true_and] at hx
        rcases hx with ⟨i, _, hxb⟩
        exact Finset.mem_range.mpr (lt_of_le_of_lt hxb (hb i))
      · rw [perim_setOfRuns hrp]; exact hper
      · simp only [setOfRuns, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_Icc, true_and,
          not_exists]
        intro i h1; have := hge1 i; omega
      · rw [leftEnds_setOfRuns hrp, Finset.card_image_of_injective _ hrp.strictMono_a.injective]
        simp
    · intro p1 hp1 p2 hp2 hEq
      simp only [runsOut, Finset.mem_filter] at hp1 hp2
      obtain ⟨hA, hB⟩ := run_decomp_eq hp1.2.1 hp2.2.1 hEq
      exact Prod.ext hA hB
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      rcases hS with ⟨⟨⟨hSsub, hSper⟩, h0not⟩, hLcard⟩
      obtain ⟨m', a, b, hrp, hset⟩ := exists_run_decomp S
      have hm' : m' = m := by
        rw [← hLcard, ← hset, leftEnds_setOfRuns hrp,
          Finset.card_image_of_injective _ hrp.strictMono_a.injective]
        simp
      subst hm'
      refine ⟨(a, b), ?_, hset⟩
      simp only [runsOut, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
        Finset.mem_range]
      refine ⟨⟨fun i => ?_, fun i => ?_⟩, hrp, fun i => ?_, ?_⟩
      · have hmem : a i ∈ S := by
          rw [← hset, setOfRuns, Finset.mem_biUnion]
          exact ⟨i, Finset.mem_univ _, Finset.mem_Icc.mpr ⟨le_rfl, hrp.1 i⟩⟩
        exact Finset.mem_range.mp (hSsub hmem)
      · have hmem : b i ∈ S := by
          rw [← hset, setOfRuns, Finset.mem_biUnion]
          exact ⟨i, Finset.mem_univ _, Finset.mem_Icc.mpr ⟨hrp.1 i, le_rfl⟩⟩
        exact Finset.mem_range.mp (hSsub hmem)
      · have hmem : a i ∈ S := by
          rw [← hset, setOfRuns, Finset.mem_biUnion]
          exact ⟨i, Finset.mem_univ _, Finset.mem_Icc.mpr ⟨le_rfl, hrp.1 i⟩⟩
        have hne : a i ≠ 0 := fun h => h0not (h ▸ hmem)
        omega
      · rw [← perim_setOfRuns hrp, hset]; exact hSper
  · -- `0 ∈ S`
    have hle_m : ∀ S ∈ ((Finset.range (n + 1)).powerset.filter fun S => perim S = n).filter (fun S => ¬ 0 ∉ S),
        0 < (leftEnds S).card ∧ (leftEnds S).card - 1 < n + 1 := by
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset, not_not] at hS
      have h0L : 0 ∈ leftEnds S := Finset.mem_filter.mpr ⟨hS.2, Or.inl rfl⟩
      have hsub : leftEnds S ⊆ Finset.range (n + 1) :=
        Finset.Subset.trans (Finset.filter_subset _ _) hS.1.1
      have hle := Finset.card_le_card hsub
      rw [Finset.card_range] at hle
      exact ⟨Finset.card_pos.mpr ⟨0, h0L⟩, by omega⟩
    have hpart :
        (((Finset.range (n + 1)).powerset.filter fun S => perim S = n).filter (fun S => ¬ 0 ∉ S)).card =
          ∑ m ∈ Finset.range (n + 1),
            ((((Finset.range (n + 1)).powerset.filter fun S => perim S = n).filter (fun S => ¬ 0 ∉ S)).filter
              fun S => (leftEnds S).card = m + 1).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext S
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · intro h
          obtain ⟨hpos, hlt⟩ := hle_m S (by simpa [Finset.mem_filter] using h)
          exact ⟨(leftEnds S).card - 1, hlt, h, by omega⟩
        · rintro ⟨_, _, h, _⟩; exact h
      · intro m1 _ m2 _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro S h1 h2
        have hEq := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
        omega
    rw [hpart]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← card_runsIn n m]
    symm
    refine Finset.card_bij (fun p _ => setOfRuns p.1 p.2) ?_ ?_ ?_
    · intro p hp
      simp only [runsIn, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
        Finset.mem_range] at hp
      rcases hp with ⟨⟨_, hb⟩, hrp, ha0, hper⟩
      simp only [Finset.mem_filter, Finset.mem_powerset, not_not]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro x hx
        simp only [setOfRuns, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_Icc, true_and] at hx
        rcases hx with ⟨i, _, hxb⟩
        exact Finset.mem_range.mpr (lt_of_le_of_lt hxb (hb i))
      · rw [perim_setOfRuns hrp]; exact hper
      · simp only [setOfRuns, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_Icc, true_and]
        exact ⟨0, by rw [ha0], Nat.zero_le _⟩
      · rw [leftEnds_setOfRuns hrp, Finset.card_image_of_injective _ hrp.strictMono_a.injective]
        simp
    · intro p1 hp1 p2 hp2 hEq
      simp only [runsIn, Finset.mem_filter] at hp1 hp2
      obtain ⟨hA, hB⟩ := run_decomp_eq hp1.2.1 hp2.2.1 hEq
      exact Prod.ext hA hB
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset, not_not] at hS
      rcases hS with ⟨⟨⟨hSsub, hSper⟩, h0in⟩, hLcard⟩
      obtain ⟨m', a, b, hrp, hset⟩ := exists_run_decomp S
      have hm' : m' = m + 1 := by
        rw [← hLcard, ← hset, leftEnds_setOfRuns hrp,
          Finset.card_image_of_injective _ hrp.strictMono_a.injective]
        simp
      subst hm'
      refine ⟨(a, b), ?_, hset⟩
      simp only [runsIn, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
        Finset.mem_range]
      refine ⟨⟨fun i => ?_, fun i => ?_⟩, hrp, ?_, ?_⟩
      · have hmem : a i ∈ S := by
          rw [← hset, setOfRuns, Finset.mem_biUnion]
          exact ⟨i, Finset.mem_univ _, Finset.mem_Icc.mpr ⟨le_rfl, hrp.1 i⟩⟩
        exact Finset.mem_range.mp (hSsub hmem)
      · have hmem : b i ∈ S := by
          rw [← hset, setOfRuns, Finset.mem_biUnion]
          exact ⟨i, Finset.mem_univ _, Finset.mem_Icc.mpr ⟨hrp.1 i, le_rfl⟩⟩
        exact Finset.mem_range.mp (hSsub hmem)
      · rw [← hset, setOfRuns, Finset.mem_biUnion] at h0in
        rcases h0in with ⟨i, _, hi⟩
        rw [Finset.mem_Icc] at hi
        have ha0_le : a 0 ≤ a i := hrp.strictMono_a.monotone (Fin.zero_le i)
        omega
      · rw [← perim_setOfRuns hrp, hset]; exact hSper

end OMA.A227134Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a227134.main := by
  intro n
  rw [OMA.A227134Proof.partition_side, OMA.A227134Proof.perimeter_side]
