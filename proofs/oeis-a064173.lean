import OMAStatements.S_oeis_a064173
namespace OMA.P_oeis_a064173

open OMA.S_oeis_a064173

/-- Number of partitions of `n` with rank ≥ `m` (`p.parts.card + m ≤ maxPart p` and `p.parts ≠ 0`). -/
private def rankGeCount (m n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition n)).filter
    (fun p => p.parts ≠ 0 ∧ p.parts.card + m ≤ maxPart p)).card

private lemma maxPart_le_iff {n : ℕ} (p : Nat.Partition n) (M : ℕ) :
    maxPart p ≤ M ↔ ∀ x ∈ p.parts, x ≤ M := by
  unfold maxPart
  induction p.parts using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      simp only [Multiset.fold_cons_left, max_le_iff, Multiset.mem_cons, forall_eq_or_imp, ih]

private lemma mem_of_maxPart_pos {n : ℕ} (p : Nat.Partition n) (h : 0 < maxPart p) :
    maxPart p ∈ p.parts := by
  have hgen : ∀ s : Multiset ℕ, 0 < s.fold max 0 → s.fold max 0 ∈ s := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
        intro hs
        simp only [Multiset.fold_cons_left, Multiset.mem_cons] at hs ⊢
        rcases le_total a (s.fold max 0) with hle | hle
        · rw [max_eq_right hle] at hs ⊢
          exact Or.inr (ih hs)
        · rw [max_eq_left hle]
          exact Or.inl rfl
  exact hgen p.parts h

private lemma maxPart_pos_of_ne_zero {n : ℕ} (p : Nat.Partition n) (h : p.parts ≠ 0) :
    0 < maxPart p := by
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h
  have hxpos : 0 < x := p.parts_pos hx
  have hxle : x ≤ maxPart p := (maxPart_le_iff p (maxPart p)).mp le_rfl x hx
  omega

private lemma maxPart_le_n {n : ℕ} (p : Nat.Partition n) : maxPart p ≤ n := by
  rw [maxPart_le_iff]
  intro x hx
  have hle := Multiset.le_sum_of_mem hx
  rw [p.parts_sum] at hle
  exact hle

private lemma rankGeCount_one_eq_posRankCount (n : ℕ) :
    rankGeCount 1 n = posRankCount n := by
  unfold rankGeCount posRankCount
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro ⟨_, h⟩; omega
  · intro h
    refine ⟨?_, by omega⟩
    intro hemp
    have h0 : maxPart p = 0 := by simp [maxPart, hemp]
    omega

private lemma rankGeCount_eq_zero_of_lt (m n : ℕ) (h : n ≤ m) :
    rankGeCount m n = 0 := by
  unfold rankGeCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ ⟨hne, hrank⟩
  have hcard : 1 ≤ p.parts.card := Multiset.card_pos.mpr hne
  have hmax : maxPart p ≤ n := maxPart_le_n p
  omega

/-- Dyson's 1944 forward map `ψ`:
Given `p : Nat.Partition n` with `p.parts ≠ 0` and `p.parts.card + m ≤ maxPart p`,
remove one copy of `maxPart p`, add `1` to every remaining part, and append
`maxPart p - m - p.parts.card` copies of `1`.
This produces a partition `q : Nat.Partition (n - m - 1)` with `maxPart q ≤ q.parts.card + m + 2`. -/
private def dysonFwd {m n : ℕ} (p : Nat.Partition n)
    (hne : p.parts ≠ 0) (hrank : p.parts.card + m ≤ maxPart p) :
    Nat.Partition (n - m - 1) where
  parts :=
    (p.parts.erase (maxPart p)).map (· + 1) +
      Multiset.replicate (maxPart p - m - p.parts.card) 1
  parts_pos := by
    intro x hx
    rw [Multiset.mem_add] at hx
    rcases hx with hx | hx
    · rw [Multiset.mem_map] at hx
      rcases hx with ⟨y, _, rfl⟩; omega
    · rw [Multiset.mem_replicate] at hx
      omega
  parts_sum := by
    have hmem : maxPart p ∈ p.parts := mem_of_maxPart_pos p (maxPart_pos_of_ne_zero p hne)
    have herase_sum : (p.parts.erase (maxPart p)).sum + maxPart p = n := by
      have h := Multiset.cons_erase hmem
      have hs := congrArg Multiset.sum h
      rw [Multiset.sum_cons, p.parts_sum] at hs
      omega
    have herase_card : (p.parts.erase (maxPart p)).card + 1 = p.parts.card := by
      have h := Multiset.cons_erase hmem
      have hc := congrArg Multiset.card h
      rw [Multiset.card_cons] at hc
      omega
    have hmap_sum : ((p.parts.erase (maxPart p)).map (· + 1)).sum =
        (p.parts.erase (maxPart p)).sum + (p.parts.erase (maxPart p)).card := by
      induction (p.parts.erase (maxPart p)) using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]; omega
    rw [Multiset.sum_add, hmap_sum, Multiset.sum_replicate, smul_eq_mul, mul_one]
    have hmax_le : maxPart p ≤ n := maxPart_le_n p
    have hcard_pos : 1 ≤ p.parts.card := Multiset.card_pos.mpr hne
    omega

private lemma dysonFwd_card {m n : ℕ} (p : Nat.Partition n)
    (hne : p.parts ≠ 0) (hrank : p.parts.card + m ≤ maxPart p) :
    (dysonFwd p hne hrank).parts.card = maxPart p - m - 1 := by
  have hmem : maxPart p ∈ p.parts := mem_of_maxPart_pos p (maxPart_pos_of_ne_zero p hne)
  have herase_card : (p.parts.erase (maxPart p)).card + 1 = p.parts.card := by
    have h := Multiset.cons_erase hmem
    have hc := congrArg Multiset.card h
    rw [Multiset.card_cons] at hc
    omega
  simp only [dysonFwd, Multiset.card_add, Multiset.card_map, Multiset.card_replicate]
  have hcard_pos : 1 ≤ p.parts.card := Multiset.card_pos.mpr hne
  omega

private lemma dysonFwd_maxPart_le {m n : ℕ} (p : Nat.Partition n)
    (hne : p.parts ≠ 0) (hrank : p.parts.card + m ≤ maxPart p) :
    maxPart (dysonFwd p hne hrank) ≤ (dysonFwd p hne hrank).parts.card + m + 2 := by
  rw [dysonFwd_card, maxPart_le_iff]
  intro x hx
  simp only [dysonFwd, Multiset.mem_add, Multiset.mem_map, Multiset.mem_replicate] at hx
  have hcard_pos : 1 ≤ p.parts.card := Multiset.card_pos.mpr hne
  rcases hx with ⟨y, hy, rfl⟩ | ⟨_, rfl⟩
  · have hy_mem : y ∈ p.parts := Multiset.mem_of_mem_erase hy
    have hyle : y ≤ maxPart p := (maxPart_le_iff p (maxPart p)).mp le_rfl y hy_mem
    omega
  · omega

/-- Dyson's 1944 inverse map `ψ⁻¹`:
Given `q : Nat.Partition (n - m - 1)` with `m + 1 ≤ n` and `maxPart q ≤ q.parts.card + m + 2`,
subtract `1` from each part of `q` (dropping zeros) and insert `q.parts.card + m + 1`. -/
private def dysonBwd {m n : ℕ} (hmn : m + 1 ≤ n) (q : Nat.Partition (n - m - 1)) :
    Nat.Partition n where
  parts := (q.parts.card + m + 1) ::ₘ (q.parts.filter (1 < ·)).map (· - 1)
  parts_pos := by
    intro x hx
    rw [Multiset.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · rw [Multiset.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      rw [Multiset.mem_filter] at hy
      omega
  parts_sum := by
    have hgen : ∀ s : Multiset ℕ, (∀ x ∈ s, 1 ≤ x) →
        ((s.filter (1 < ·)).map (· - 1)).sum + s.card = s.sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
          intro hpos
          have ha : 1 ≤ a := hpos a (Multiset.mem_cons_self a s)
          have ih' := ih (fun x hx => hpos x (Multiset.mem_cons_of_mem hx))
          by_cases ha1 : 1 < a
          · rw [Multiset.filter_cons_of_pos s ha1, Multiset.map_cons, Multiset.sum_cons,
                Multiset.card_cons, Multiset.sum_cons]
            have ha2 : a - 1 + 1 = a := by omega
            calc (a - 1) + (Multiset.map (fun x => x - 1) (Multiset.filter (1 < ·) s)).sum + (s.card + 1)
                = (a - 1 + 1) + ((Multiset.map (fun x => x - 1) (Multiset.filter (1 < ·) s)).sum + s.card) := by ring
              _ = a + s.sum := by rw [ha2, ih']
          · rw [Multiset.filter_cons_of_neg s ha1, Multiset.card_cons, Multiset.sum_cons]
            have ha2 : a = 1 := by omega
            calc (Multiset.map (fun x => x - 1) (Multiset.filter (1 < ·) s)).sum + (s.card + 1)
                = 1 + ((Multiset.map (fun x => x - 1) (Multiset.filter (1 < ·) s)).sum + s.card) := by ring
              _ = a + s.sum := by rw [ih', ha2]
    have hsplit := hgen q.parts (fun x hx => q.parts_pos hx)
    rw [q.parts_sum] at hsplit
    rw [Multiset.sum_cons]
    omega

private lemma dysonBwd_maxPart {m n : ℕ} (hmn : m + 1 ≤ n) (q : Nat.Partition (n - m - 1))
    (hle : maxPart q ≤ q.parts.card + m + 2) :
    maxPart (dysonBwd hmn q) = q.parts.card + m + 1 := by
  have hmem : q.parts.card + m + 1 ∈ (dysonBwd hmn q).parts := Multiset.mem_cons_self _ _
  have hge : q.parts.card + m + 1 ≤ maxPart (dysonBwd hmn q) :=
    (maxPart_le_iff _ _).mp le_rfl _ hmem
  have hle' : maxPart (dysonBwd hmn q) ≤ q.parts.card + m + 1 := by
    rw [maxPart_le_iff]
    intro x hx
    simp only [dysonBwd, Multiset.mem_cons, Multiset.mem_map, Multiset.mem_filter] at hx
    rcases hx with rfl | ⟨y, ⟨hy, _⟩, rfl⟩
    · exact le_rfl
    · have hyle : y ≤ maxPart q := (maxPart_le_iff q (maxPart q)).mp le_rfl y hy
      omega
  omega

private lemma dysonBwd_rank {m n : ℕ} (hmn : m + 1 ≤ n) (q : Nat.Partition (n - m - 1))
    (hle : maxPart q ≤ q.parts.card + m + 2) :
    (dysonBwd hmn q).parts ≠ 0 ∧ (dysonBwd hmn q).parts.card + m ≤ maxPart (dysonBwd hmn q) := by
  refine ⟨by simp [dysonBwd], ?_⟩
  rw [dysonBwd_maxPart hmn q hle]
  simp only [dysonBwd, Multiset.card_cons, Multiset.card_map]
  have hflt : (q.parts.filter (1 < ·)).card ≤ q.parts.card :=
    Multiset.card_le_card (Multiset.filter_le _ _)
  omega

private lemma dysonBwd_dysonFwd {m n : ℕ} (hmn : m + 1 ≤ n) (p : Nat.Partition n)
    (hne : p.parts ≠ 0) (hrank : p.parts.card + m ≤ maxPart p) :
    dysonBwd hmn (dysonFwd p hne hrank) = p := by
  apply Nat.Partition.ext
  simp only [dysonBwd, dysonFwd_card]
  have hcard_pos : 1 ≤ p.parts.card := Multiset.card_pos.mpr hne
  have htop : maxPart p - m - 1 + m + 1 = maxPart p := by omega
  rw [htop]
  have hflt : ((dysonFwd p hne hrank).parts.filter (1 < ·)).map (· - 1) =
      p.parts.erase (maxPart p) := by
    simp only [dysonFwd, Multiset.filter_add]
    have hrep0 : (Multiset.replicate (maxPart p - m - p.parts.card) 1).filter (1 < ·) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro x hx; rw [Multiset.mem_replicate] at hx; omega
    have hmap_all : ((p.parts.erase (maxPart p)).map (· + 1)).filter (1 < ·) =
        (p.parts.erase (maxPart p)).map (· + 1) := by
      rw [Multiset.filter_eq_self]
      intro x hx; rw [Multiset.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      have hypos : 0 < y := p.parts_pos (Multiset.mem_of_mem_erase hy)
      omega
    rw [hrep0, add_zero, hmap_all, Multiset.map_map]
    simp only [Function.comp_def, Nat.add_sub_cancel]
    exact Multiset.map_id _
  rw [hflt]
  exact Multiset.cons_erase (mem_of_maxPart_pos p (maxPart_pos_of_ne_zero p hne))

private lemma dysonFwd_dysonBwd {m n : ℕ} (hmn : m + 1 ≤ n) (q : Nat.Partition (n - m - 1))
    (hle : maxPart q ≤ q.parts.card + m + 2) :
    dysonFwd (dysonBwd hmn q) (dysonBwd_rank hmn q hle).1 (dysonBwd_rank hmn q hle).2 = q := by
  apply Nat.Partition.ext
  simp only [dysonFwd, dysonBwd_maxPart hmn q hle]
  have herase : (dysonBwd hmn q).parts.erase (q.parts.card + m + 1) =
      (q.parts.filter (1 < ·)).map (· - 1) := by
    simp only [dysonBwd, Multiset.erase_cons_head]
  have hcard : (dysonBwd hmn q).parts.card = (q.parts.filter (1 < ·)).card + 1 := by
    simp only [dysonBwd, Multiset.card_cons, Multiset.card_map]
  rw [herase, hcard, Multiset.map_map]
  have hmap1 : (q.parts.filter (1 < ·)).map ((· + 1) ∘ (· - 1)) = q.parts.filter (1 < ·) := by
    conv_rhs => rw [← Multiset.map_id (q.parts.filter (1 < ·))]
    apply Multiset.map_congr rfl
    intro x hx; rw [Multiset.mem_filter] at hx; dsimp only [Function.comp_def, id_eq]; omega
  rw [hmap1]
  have hflt_le : (q.parts.filter (1 < ·)).card ≤ q.parts.card :=
    Multiset.card_le_card (Multiset.filter_le _ _)
  have hcnt : q.parts.card + m + 1 - m - ((q.parts.filter (1 < ·)).card + 1) =
      (q.parts.filter (fun x => ¬ (1 < x))).card := by
    have hsum := congrArg Multiset.card (Multiset.filter_add_not (1 < ·) q.parts)
    rw [Multiset.card_add] at hsum
    omega
  rw [hcnt]
  have hones : Multiset.replicate (q.parts.filter (fun x => ¬ (1 < x))).card 1 =
      q.parts.filter (fun x => ¬ (1 < x)) := by
    symm
    rw [Multiset.eq_replicate]
    refine ⟨rfl, fun x hx => ?_⟩
    rw [Multiset.mem_filter] at hx
    have hxpos : 1 ≤ x := q.parts_pos hx.1
    omega
  rw [hones]
  exact Multiset.filter_add_not (1 < ·) q.parts

/-- Key Dyson recurrence: for `m + 1 ≤ n`,
`rankGeCount m n + rankGeCount (m + 3) (n - m - 1) = Fintype.card (Nat.Partition (n - m - 1))`. -/
private lemma rankGeCount_recurrence (m n : ℕ) (hmn : m + 1 ≤ n) :
    rankGeCount m n + rankGeCount (m + 3) (n - m - 1) = Fintype.card (Nat.Partition (n - m - 1)) := by
  -- First, rankGeCount m n = #{q : Nat.Partition (n - m - 1) | maxPart q ≤ q.parts.card + m + 2}!
  have hbij : rankGeCount m n =
      ((Finset.univ : Finset (Nat.Partition (n - m - 1))).filter
        (fun q => maxPart q ≤ q.parts.card + m + 2)).card := by
    unfold rankGeCount
    refine Finset.card_bij
      (fun p hp => dysonFwd p (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2)
      ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact dysonFwd_maxPart_le p (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
    · intro p1 hp1 p2 hp2 heq
      have h1 := dysonBwd_dysonFwd hmn p1 (Finset.mem_filter.mp hp1).2.1 (Finset.mem_filter.mp hp1).2.2
      have h2 := dysonBwd_dysonFwd hmn p2 (Finset.mem_filter.mp hp2).2.1 (Finset.mem_filter.mp hp2).2.2
      rw [← h1, ← h2, heq]
    · intro q hq
      have hle : maxPart q ≤ q.parts.card + m + 2 := (Finset.mem_filter.mp hq).2
      refine ⟨dysonBwd hmn q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, dysonBwd_rank hmn q hle⟩,
        dysonFwd_dysonBwd hmn q hle⟩
  rw [hbij]
  -- Complement of `{maxPart q ≤ q.parts.card + m + 2}` is `{q.parts ≠ 0 ∧ q.parts.card + (m + 3) ≤ maxPart q}`!
  have hcompl :
      ((Finset.univ : Finset (Nat.Partition (n - m - 1))).filter
        (fun q => ¬ (maxPart q ≤ q.parts.card + m + 2))) =
      ((Finset.univ : Finset (Nat.Partition (n - m - 1))).filter
        (fun q => q.parts ≠ 0 ∧ q.parts.card + (m + 3) ≤ maxPart q)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨?_, by omega⟩
      intro hemp
      have h0 : maxPart q = 0 := by simp [maxPart, hemp]
      omega
    · intro ⟨_, h⟩; omega
  unfold rankGeCount
  rw [← hcompl, Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-- Unrolling `rankGeCount_recurrence` gives the exact signed pentagonal sum! -/
private lemma rankGeCount_eq_signed_sum (m n : ℕ) :
    (rankGeCount m n : ℚ) =
      ∑ k ∈ Finset.Icc 1 (n + 1),
        if k * (3 * k - 1) / 2 + k * m ≤ n then
          (-1 : ℚ) ^ (k - 1) *
            (Fintype.card (Nat.Partition (n - (k * (3 * k - 1) / 2 + k * m))) : ℚ)
        else 0 := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
      by_cases hmn : m + 1 ≤ n
      · have hrec := rankGeCount_recurrence m n hmn
        have hrecQ : (rankGeCount m n : ℚ) =
            (Fintype.card (Nat.Partition (n - m - 1)) : ℚ) - (rankGeCount (m + 3) (n - m - 1) : ℚ) := by
          have : (rankGeCount m n : ℚ) + (rankGeCount (m + 3) (n - m - 1) : ℚ) =
              (Fintype.card (Nat.Partition (n - m - 1)) : ℚ) := by exact_mod_cast hrec
          linarith
        rw [hrecQ, ih (n - m - 1) (by omega) (m + 3)]
        -- Split k = 1 off the RHS sum (Icc 1 (n + 1) = insert 1 (Icc 2 (n + 1)))!
        have hIcc : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hk1 : 1 * (3 * 1 - 1) / 2 + 1 * m = m + 1 := by omega
        have hk1_le : 1 * (3 * 1 - 1) / 2 + 1 * m ≤ n := by omega
        rw [if_pos hk1_le, hk1, show n - (m + 1) = n - m - 1 by omega]
        simp only [Nat.sub_self, pow_zero, one_mul]
        -- Now match `- ∑ j ∈ Icc 1 (n - m - 1 + 1), ...` with `∑ k ∈ Icc 2 (n + 1), ...` via k = j + 1!
        rw [sub_eq_add_neg]
        congr 1
        rw [← Finset.sum_neg_distrib]
        -- Extend Icc 1 (n - m) to Icc 1 n (extra terms vanish since j*(3j-1)/2 + j*(m+3) > n - m - 1)!
        have hsub : Finset.Icc 1 (n - m - 1 + 1) ⊆ Finset.Icc 1 n := by
          intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        rw [Finset.sum_subset hsub]
        · refine Finset.sum_nbij (fun j => j + 1) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
          · intro a _ b _ hab; dsimp only at hab; omega
          · intro k hk; simp only [Finset.mem_coe, Finset.mem_Icc] at hk
            exact ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
          · intro j hj
            simp only [Finset.mem_Icc] at hj
            have hpen : (j + 1) * (3 * (j + 1) - 1) / 2 + (j + 1) * m =
                (j * (3 * j - 1) / 2 + j * (m + 3)) + (m + 1) := by
              have h1 : 2 ∣ j * (3 * j - 1) := by
                rcases Nat.even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
                · exact ⟨t * (3 * (t + t) - 1), by ring⟩
                · refine ⟨(2 * t + 1) * (3 * t + 1), ?_⟩
                  have : 3 * (2 * t + 1) - 1 = 2 * (3 * t + 1) := by omega
                  rw [this]; ring
              have h2 : 2 ∣ (j + 1) * (3 * (j + 1) - 1) := by
                rcases Nat.even_or_odd (j + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
                · rw [ht]; exact ⟨t * (3 * (t + t) - 1), by ring⟩
                · rw [ht]; refine ⟨(2 * t + 1) * (3 * t + 1), ?_⟩
                  have : 3 * (2 * t + 1) - 1 = 2 * (3 * t + 1) := by omega
                  rw [this]; ring
              rcases h1 with ⟨c1, hc1⟩
              rcases h2 with ⟨c2, hc2⟩
              have h3 : (j + 1) * (3 * (j + 1) - 1) = j * (3 * j - 1) + 6 * j + 2 := by
                have hj1 : 1 ≤ 3 * j := by omega
                have hj2 : 1 ≤ 3 * (j + 1) := by omega
                zify [hj1, hj2]; ring
              have h4 : j * (m + 3) + (m + 1) = (j + 1) * m + 3 * j + 1 := by ring
              omega
            rw [hpen]
            by_cases hle : j * (3 * j - 1) / 2 + j * (m + 3) ≤ n - m - 1
            · have hpow : (-1 : ℚ) ^ (j + 1 - 1) = -((-1 : ℚ) ^ (j - 1)) := by
                rw [show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ]; ring
              rw [if_pos hle, if_pos (by omega : j * (3 * j - 1) / 2 + j * (m + 3) + (m + 1) ≤ n),
                  show n - m - 1 - (j * (3 * j - 1) / 2 + j * (m + 3)) =
                    n - (j * (3 * j - 1) / 2 + j * (m + 3) + (m + 1)) by omega, hpow]
              ring
            · rw [if_neg hle, if_neg (by omega : ¬ (j * (3 * j - 1) / 2 + j * (m + 3) + (m + 1) ≤ n)), neg_zero]
        · intro j hj hnot
          simp only [Finset.mem_Icc] at hj hnot
          have hgt : n - m - 1 < j * (3 * j - 1) / 2 + j * (m + 3) := by
            have hj_ge : n - m - 1 + 1 < j := by omega
            have h1 : j ≤ j * (m + 3) := Nat.le_mul_of_pos_right j (by omega)
            omega
          rw [if_neg (by omega), neg_zero]
      · rw [rankGeCount_eq_zero_of_lt m n (by omega), Nat.cast_zero]
        symm
        apply Finset.sum_eq_zero; intro k hk
        simp only [Finset.mem_Icc] at hk
        have hgt : n < k * (3 * k - 1) / 2 + k * m := by
          have h1 : 1 ≤ k * (3 * k - 1) / 2 := by
            have hk3 : 2 ≤ 3 * k - 1 := by omega
            have : 2 ≤ k * (3 * k - 1) := by nlinarith
            omega
          have h2 : m ≤ k * m := Nat.le_mul_of_pos_left m (by omega)
          omega
        rw [if_neg (by omega)]

end OMA.P_oeis_a064173

theorem OMA.solution : type_of% @OMA.S_oeis_a064173.main := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_mk, ← OMA.P_oeis_a064173.rankGeCount_one_eq_posRankCount n,
      OMA.P_oeis_a064173.rankGeCount_eq_signed_sum 1 n,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i OMA.S_oeis_a064173.partitionGF *
          PowerSeries.coeff j OMA.S_oeis_a064173.pentPosSeries) n]
  simp only [OMA.S_oeis_a064173.partitionGF, OMA.S_oeis_a064173.pentPosSeries, PowerSeries.coeff_mk]
  -- Swap sum over i ∈ range (n+1) and k ∈ Icc 1 (n - i)!
  have hRHS :
      ∑ i ∈ Finset.range (n + 1),
        (Fintype.card (Nat.Partition i) : ℚ) *
          (∑ k ∈ Finset.Icc 1 (n - i), if k * (3 * k + 1) / 2 = n - i then (-1 : ℚ) ^ k * (-1) else 0) =
      ∑ k ∈ Finset.Icc 1 (n + 1),
        if k * (3 * k + 1) / 2 ≤ n then
          (-1 : ℚ) ^ (k - 1) * (Fintype.card (Nat.Partition (n - k * (3 * k + 1) / 2)) : ℚ)
        else 0 := by
    have hext : ∀ i ∈ Finset.range (n + 1),
        (∑ k ∈ Finset.Icc 1 (n - i), if k * (3 * k + 1) / 2 = n - i then (-1 : ℚ) ^ k * (-1) else 0) =
        (∑ k ∈ Finset.Icc 1 (n + 1), if k * (3 * k + 1) / 2 = n - i then (-1 : ℚ) ^ k * (-1) else 0) := by
      intro i _
      apply Finset.sum_subset (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega)
      intro k hk hnot
      simp only [Finset.mem_Icc] at hk hnot
      have hgt : n - i < k * (3 * k + 1) / 2 := by
        have : n - i < k := by omega
        have : 2 * k ≤ k * (3 * k + 1) := by nlinarith
        omega
      rw [if_neg (by omega)]
    rw [Finset.sum_congr rfl fun i hi => by rw [hext i hi, Finset.mul_sum], Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k hk
    simp only [Finset.mem_Icc] at hk
    by_cases hle : k * (3 * k + 1) / 2 ≤ n
    · rw [if_pos hle, Finset.sum_eq_single (n - k * (3 * k + 1) / 2)]
      · have hpow : (-1 : ℚ) ^ k * (-1) = (-1 : ℚ) ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          ring
        rw [if_pos (by omega : k * (3 * k + 1) / 2 = n - (n - k * (3 * k + 1) / 2)), hpow]
        ring
      · intro i hi hne
        simp only [Finset.mem_range] at hi
        rw [if_neg (by omega), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [if_neg hle]
      apply Finset.sum_eq_zero; intro i _
      rw [if_neg (by omega), mul_zero]
  rw [hRHS]
  apply Finset.sum_congr rfl; intro k hk
  simp only [Finset.mem_Icc] at hk
  have hpen : k * (3 * k - 1) / 2 + k * 1 = k * (3 * k + 1) / 2 := by
    have h1 : 2 ∣ k * (3 * k - 1) := by
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (3 * (t + t) - 1), by ring⟩
      · refine ⟨(2 * t + 1) * (3 * t + 1), ?_⟩
        have : 3 * (2 * t + 1) - 1 = 2 * (3 * t + 1) := by omega
        rw [this]; ring
    have h2 : 2 ∣ k * (3 * k + 1) := by
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (3 * (t + t) + 1), by ring⟩
      · refine ⟨(2 * t + 1) * (3 * t + 2), ?_⟩
        have : 3 * (2 * t + 1) + 1 = 2 * (3 * t + 2) := by omega
        rw [this]; ring
    rcases h1 with ⟨c1, hc1⟩
    rcases h2 with ⟨c2, hc2⟩
    have h3 : k * (3 * k + 1) = k * (3 * k - 1) + 2 * k := by
      have hk1 : 1 ≤ 3 * k := by omega
      zify [hk1]; ring
    omega
  rw [hpen]
