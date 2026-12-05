import OMAStatements.S_oeis_a165125
import Mathlib

namespace OMA_A165125

open OMA.S_oeis_a165125 PowerSeries

/-! ### Section 1: List sorting, two-ended difference decomposition, and Kaprekar digit formula -/

private lemma head_eq_of_eq {α : Type*} {l1 l2 : List α} (h : l1 = l2) (h1 : l1 ≠ []) :
    l1.head h1 = l2.head (h ▸ h1) := by
  subst h; rfl

private lemma getLast_eq_of_eq {α : Type*} {l1 l2 : List α} (h : l1 = l2) (h1 : l1 ≠ []) :
    l1.getLast h1 = l2.getLast (h ▸ h1) := by
  subst h; rfl

private lemma pairwise_ge_of_le_reverse {l : List ℕ} (h : l.Pairwise (· ≤ ·)) :
    l.reverse.Pairwise (· ≥ ·) := by
  rw [List.pairwise_reverse]
  exact h

private lemma insertionSort_ge_eq_reverse_le (l : List ℕ) :
    l.insertionSort (· ≥ ·) = (l.insertionSort (· ≤ ·)).reverse := by
  apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h2 h1)
  · exact List.pairwise_insertionSort (· ≥ ·) l
  · exact pairwise_ge_of_le_reverse (List.pairwise_insertionSort (· ≤ ·) l)
  · exact (List.perm_insertionSort (· ≥ ·) l).trans
      ((List.perm_insertionSort (· ≤ ·) l).symm.trans (List.reverse_perm _).symm)

private lemma list_eq_head_mid_last {α : Type*} (l : List α) (hl : 2 ≤ l.length) :
    ∃ a mid b, l = a :: (mid ++ [b]) ∧ mid.length + 2 = l.length := by
  cases l with
  | nil => simp at hl
  | cons a t =>
    have ht : t ≠ [] := by
      intro h; subst h; simp at hl
    refine ⟨a, t.dropLast, t.getLast ht, ?_, ?_⟩
    · rw [List.dropLast_append_getLast ht]
    · simp only [List.length_cons, List.length_dropLast] at hl ⊢
      omega

private def deltas (l : List ℕ) : List ℕ :=
  List.zipWith (· - ·) (l.take (l.length / 2)) (l.reverse.take (l.length / 2))

private lemma length_deltas (l : List ℕ) : (deltas l).length = l.length / 2 := by
  simp [deltas]; omega

private lemma deltas_nil : deltas [] = [] := by simp [deltas]

private lemma deltas_singleton (a : ℕ) : deltas [a] = [] := by simp [deltas]

private lemma deltas_cons_append_singleton (a b : ℕ) (mid : List ℕ) :
    deltas (a :: (mid ++ [b])) = (a - b) :: deltas mid := by
  unfold deltas
  have hlen : (a :: (mid ++ [b])).length / 2 = mid.length / 2 + 1 := by
    simp; omega
  rw [hlen]
  have h1 : (a :: (mid ++ [b])).take (mid.length / 2 + 1) = a :: mid.take (mid.length / 2) := by
    rw [List.take_succ_cons, List.take_append_of_le_length (by omega)]
  have hrev : (a :: (mid ++ [b])).reverse = b :: (mid.reverse ++ [a]) := by
    simp [List.reverse_append]
  have h2 : (a :: (mid ++ [b])).reverse.take (mid.length / 2 + 1) =
      b :: mid.reverse.take (mid.length / 2) := by
    rw [hrev, List.take_succ_cons, List.take_append_of_le_length (by simp; omega)]
  rw [h1, h2, List.zipWith_cons_cons]

private lemma pairwise_ge_cons_append_singleton {a b : ℕ} {mid : List ℕ}
    (h : (a :: (mid ++ [b])).Pairwise (· ≥ ·)) :
    mid.Pairwise (· ≥ ·) ∧ (∀ x ∈ mid, x ≤ a) ∧ (∀ x ∈ mid, b ≤ x) ∧ b ≤ a := by
  rw [List.pairwise_cons] at h
  rcases h with ⟨ha, hmb⟩
  rw [List.pairwise_append] at hmb
  rcases hmb with ⟨hmid, _, hrel⟩
  refine ⟨hmid, fun x hx => ha x (List.mem_append_left _ hx),
    fun x hx => hrel x hx b (List.mem_singleton_self b),
    ha b (List.mem_append_right _ (List.mem_singleton_self b))⟩

private lemma deltas_mem_le_of_mem_le {l : List ℕ} {B : ℕ} (hB : ∀ x ∈ l, x ≤ B) :
    ∀ d ∈ deltas l, d ≤ B := by
  intro d hd
  unfold deltas at hd
  rw [List.mem_iff_getElem] at hd
  rcases hd with ⟨i, hi, rfl⟩
  simp only [List.getElem_zipWith, List.getElem_take]
  have hi' : i < l.length := by
    simp only [List.length_zipWith, List.length_take, List.length_reverse] at hi
    omega
  have := hB l[i] (List.getElem_mem hi')
  omega

private lemma pairwise_deltas (l : List ℕ) (h : l.Pairwise (· ≥ ·)) :
    (deltas l).Pairwise (· ≥ ·) := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h len ih =>
    by_cases h2 : 2 ≤ len
    · obtain ⟨a, mid, b, rfl, hlen⟩ := list_eq_head_mid_last l (hn ▸ h2)
      obtain ⟨hmid, hxa, hbx, _⟩ := pairwise_ge_cons_append_singleton h
      rw [deltas_cons_append_singleton, List.pairwise_cons]
      refine ⟨?_, ih mid.length (by omega) mid hmid rfl⟩
      intro d hd
      unfold deltas at hd
      rw [List.mem_iff_getElem] at hd
      rcases hd with ⟨i, hi, rfl⟩
      simp only [List.getElem_zipWith, List.getElem_take]
      have hi1 : i < mid.length := by
        simp only [List.length_zipWith, List.length_take, List.length_reverse] at hi
        omega
      have hi2 : i < mid.reverse.length := by simpa using hi1
      have h1 : mid[i] ≤ a := hxa _ (List.getElem_mem hi1)
      have h2' : b ≤ mid.reverse[i] := hbx _ (List.mem_reverse.mp (List.getElem_mem hi2))
      omega
    · rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
      · simp [deltas_nil]
      · simp [deltas_singleton]
      · simp at hn; omega

private lemma count_deltas_le_count_bot (l : List ℕ) (lo : ℕ)
    (hlo : ∀ x ∈ l, lo ≤ x) (hhi : ∀ x ∈ l, x ≤ 8) :
    (deltas l).count (8 - lo) ≤ l.count lo := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h len ih =>
    by_cases h2 : 2 ≤ len
    · obtain ⟨a, mid, b, rfl, hlen⟩ := list_eq_head_mid_last l (hn ▸ h2)
      rw [deltas_cons_append_singleton, List.count_cons]
      have hmid_lo : ∀ x ∈ mid, lo ≤ x := fun x hx =>
        hlo x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
      have hmid_hi : ∀ x ∈ mid, x ≤ 8 := fun x hx =>
        hhi x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
      have hrec := ih mid.length (by omega) mid hmid_lo hmid_hi rfl
      have ha_hi : a ≤ 8 := hhi a List.mem_cons_self
      have hb_lo : lo ≤ b :=
        hlo b (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self b)))
      have hb_hi : b ≤ 8 :=
        hhi b (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self b)))
      have hcnt : (a :: (mid ++ [b])).count lo =
          mid.count lo + (if a = lo then 1 else 0) + (if b = lo then 1 else 0) := by
        rw [List.count_cons, List.count_append, List.count_singleton]
        simp only [beq_iff_eq]
        split_ifs <;> omega
      rw [hcnt]
      simp only [beq_iff_eq]
      split_ifs <;> omega
    · rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
      · simp [deltas_nil]
      · simp [deltas_singleton]
      · simp at hn; omega

private def diffVal : List ℕ → ℕ → ℕ
  | [], _ => 0
  | d :: rest, len => d * (9 ^ (len - 1) - 1) + 9 * diffVal rest (len - 2)

private lemma diffVal_replicate_zero (k len : ℕ) :
    diffVal (List.replicate k 0) len = 0 := by
  induction k generalizing len with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, diffVal, ih]

private lemma diffVal_append_replicate_zero (p : List ℕ) (k len : ℕ) :
    diffVal (p ++ List.replicate k 0) len = diffVal p len := by
  induction p generalizing len with
  | nil => simp [diffVal_replicate_zero, diffVal]
  | cons d rest ih => simp [diffVal, ih]

private lemma ofDigits_le_and_sub_reverse (desc : List ℕ) (h : desc.Pairwise (· ≥ ·)) :
    Nat.ofDigits 9 desc ≤ Nat.ofDigits 9 desc.reverse ∧
    Nat.ofDigits 9 desc.reverse - Nat.ofDigits 9 desc = diffVal (deltas desc) desc.length := by
  induction hn : desc.length using Nat.strong_induction_on generalizing desc with
  | h len ih =>
    by_cases h2 : 2 ≤ len
    · obtain ⟨a, mid, b, rfl, hlen⟩ := list_eq_head_mid_last desc (hn ▸ h2)
      obtain ⟨hmid, _, _, hba⟩ := pairwise_ge_cons_append_singleton h
      obtain ⟨hle, hsub⟩ := ih mid.length (by omega) mid hmid rfl
      have hd1 : Nat.ofDigits 9 (a :: (mid ++ [b])) =
          a + 9 * Nat.ofDigits 9 mid + 9 ^ (mid.length + 1) * b := by
        rw [Nat.ofDigits_cons, Nat.ofDigits_append]
        simp only [Nat.ofDigits_singleton]
        ring
      have hrev : (a :: (mid ++ [b])).reverse = b :: (mid.reverse ++ [a]) := by
        simp [List.reverse_append]
      have hd2 : Nat.ofDigits 9 (a :: (mid ++ [b])).reverse =
          b + 9 * Nat.ofDigits 9 mid.reverse + 9 ^ (mid.length + 1) * a := by
        rw [hrev, Nat.ofDigits_cons, Nat.ofDigits_append]
        simp only [Nat.ofDigits_singleton, List.length_reverse]
        ring
      have hpow : 1 ≤ 9 ^ (mid.length + 1) := Nat.one_le_pow _ _ (by norm_num)
      have hlen1 : len - 1 = mid.length + 1 := by omega
      have hlen2 : len - 2 = mid.length := by omega
      rw [deltas_cons_append_singleton, diffVal, hlen1, hlen2, hd1, hd2]
      have hle' : a + 9 * Nat.ofDigits 9 mid + 9 ^ (mid.length + 1) * b ≤
          b + 9 * Nat.ofDigits 9 mid.reverse + 9 ^ (mid.length + 1) * a := by
        have h1 : 9 * Nat.ofDigits 9 mid ≤ 9 * Nat.ofDigits 9 mid.reverse := by omega
        have h2' : a + 9 ^ (mid.length + 1) * b ≤ b + 9 ^ (mid.length + 1) * a := by
          zify [hpow]
          have hpowZ : (1 : ℤ) ≤ (9 : ℤ) ^ (mid.length + 1) := by exact_mod_cast hpow
          have : (0 : ℤ) ≤ ((a : ℤ) - b) * ((9 : ℤ) ^ (mid.length + 1) - 1) := by
            apply mul_nonneg <;> linarith
          linarith
        omega
      refine ⟨hle', ?_⟩
      zify [hle', hle, hba, hpow] at hsub ⊢
      linarith
    · rcases desc with _ | ⟨a, _ | ⟨b, t⟩⟩
      · simp [deltas_nil, diffVal]
      · simp [deltas_singleton, diffVal]
      · simp at hn; omega

private lemma kap_eq_diffVal (x : ℕ) :
    kap x = diffVal (deltas ((Nat.digits 9 x).insertionSort (· ≥ ·))) (Nat.digits 9 x).length := by
  unfold kap
  have hrev := insertionSort_ge_eq_reverse_le (Nat.digits 9 x)
  have hle : (Nat.digits 9 x).insertionSort (· ≤ ·) =
      ((Nat.digits 9 x).insertionSort (· ≥ ·)).reverse := by
    rw [hrev, List.reverse_reverse]
  rw [hle]
  have hpair := List.pairwise_insertionSort (· ≥ ·) (Nat.digits 9 x)
  have hsub := (ofDigits_le_and_sub_reverse _ hpair).2
  have hlen : ((Nat.digits 9 x).insertionSort (· ≥ ·)).length = (Nat.digits 9 x).length :=
    (List.perm_insertionSort (· ≥ ·) (Nat.digits 9 x)).length_eq
  rw [hsub, hlen]

private lemma ofDigits_replicate_eight (z : ℕ) :
    Nat.ofDigits 9 (List.replicate z 8) = 9 ^ z - 1 := by
  induction z with
  | zero => rfl
  | succ z ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih]
    have h1 : 1 ≤ 9 ^ z := Nat.one_le_pow _ _ (by norm_num)
    zify [h1, Nat.one_le_pow (z + 1) 9 (by norm_num)]
    ring

private def kapDigits : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a :: rest, z =>
      (9 - a) :: rest.map (8 - ·) ++ List.replicate z 8 ++
        ((a :: rest).reverse.head (by simp) - 1) :: (a :: rest).reverse.tail

private lemma length_kapDigits (p : List ℕ) (hp : p ≠ []) (z : ℕ) :
    (kapDigits p z).length = 2 * p.length + z := by
  cases p with
  | nil => exact absurd rfl hp
  | cons a rest =>
    simp [kapDigits]
    omega

private lemma kapDigits_lt_nine (p : List ℕ) (h1 : ∀ d ∈ p, 1 ≤ d ∧ d ≤ 8) (z : ℕ) :
    ∀ d ∈ kapDigits p z, d < 9 := by
  cases p with
  | nil => simp [kapDigits]
  | cons a rest =>
    have ha := h1 a List.mem_cons_self
    have hrest : ∀ d ∈ rest, 1 ≤ d ∧ d ≤ 8 := fun d hd => h1 d (List.mem_cons_of_mem _ hd)
    intro d hd
    simp only [kapDigits, List.mem_append, List.mem_cons, List.mem_map, List.mem_replicate] at hd
    rcases hd with ((rfl | ⟨x, hx, rfl⟩) | ⟨_, rfl⟩) | (rfl | htail)
    · omega
    · have := hrest x hx; omega
    · omega
    · have hmem : (a :: rest).reverse.head (by simp) ∈ a :: rest :=
        List.mem_reverse.mp (List.head_mem (by simp))
      have := h1 _ hmem; omega
    · have hmem : d ∈ a :: rest :=
        List.mem_reverse.mp (List.mem_of_mem_tail htail)
      have := h1 d hmem; omega

private lemma kapDigits_getLast_ne_zero (p : List ℕ) (h2 : 2 ≤ p.length)
    (h1 : ∀ d ∈ p, 1 ≤ d ∧ d ≤ 8) (z : ℕ) :
    (kapDigits p z).getLast (by
      rw [← List.length_pos_iff, length_kapDigits p (by intro h; simp [h] at h2)]; omega) ≠ 0 := by
  rcases p with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at h2
  · simp at h2
  · have ha := h1 a List.mem_cons_self
    have hrev : (a :: b :: t).reverse = (b :: t).reverse ++ [a] := by simp
    have htail : (a :: b :: t).reverse.tail = (b :: t).reverse.tail ++ [a] := by
      rw [hrev, List.tail_append_of_ne_nil (by simp)]
    let pref : List ℕ :=
      (9 - a) :: (b :: t).map (8 - ·) ++ List.replicate z 8 ++
        ((a :: b :: t).reverse.head (by simp) - 1) :: (b :: t).reverse.tail
    have hkeq : kapDigits (a :: b :: t) z = pref ++ [a] := by
      simp only [kapDigits, pref, htail, List.cons_append, List.append_assoc]
    have hlast : (kapDigits (a :: b :: t) z).getLast
        (by rw [hkeq]; simp) = a := by
      rw [getLast_eq_of_eq hkeq]
      rw [List.getLast_append_of_ne_nil _ (by simp)]
      rfl
    rw [hlast]
    omega

private lemma ofDigits_kapDigits (p : List ℕ) (hp : p ≠ [])
    (h1 : ∀ d ∈ p, 1 ≤ d ∧ d ≤ 8) (z : ℕ) :
    Nat.ofDigits 9 (kapDigits p z) = diffVal p (2 * p.length + z) := by
  induction p with
  | nil => exact absurd rfl hp
  | cons a rest ih =>
    cases rest with
    | nil =>
      have ha := h1 a List.mem_cons_self
      have ha9 : a ≤ 9 := by omega
      simp only [kapDigits, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.head_cons, List.tail_cons, List.cons_append, List.length_singleton, diffVal]
      rw [Nat.ofDigits_cons, Nat.ofDigits_append, ofDigits_replicate_eight]
      simp only [Nat.ofDigits_singleton, List.length_replicate]
      have hpow : 1 ≤ 9 ^ z := Nat.one_le_pow _ _ (by norm_num)
      have hexp : 2 * 1 + z - 1 = z + 1 := by omega
      rw [hexp]
      zify [ha.1, ha9, hpow, Nat.one_le_pow (z + 1) 9 (by norm_num)]
      ring
    | cons b t =>
      have ha := h1 a List.mem_cons_self
      have hb := h1 b (List.mem_cons_of_mem _ List.mem_cons_self)
      have ha9 : a ≤ 9 := by omega
      have hb9 : b ≤ 9 := by omega
      have hbt : ∀ d ∈ b :: t, 1 ≤ d ∧ d ≤ 8 := fun d hd => h1 d (List.mem_cons_of_mem _ hd)
      have hih := ih (by simp) hbt
      let tailPart : List ℕ :=
        t.map (8 - ·) ++ List.replicate z 8 ++
          ((b :: t).reverse.head (by simp) - 1) :: (b :: t).reverse.tail
      have hkap_bt : kapDigits (b :: t) z = (9 - b) :: tailPart := by
        simp [kapDigits, tailPart, List.append_assoc]
      have hrev_abt : (a :: b :: t).reverse = (b :: t).reverse ++ [a] := by
        simp [List.reverse_cons]
      have hhead_abt : (a :: b :: t).reverse.head (by simp) = (b :: t).reverse.head (by simp) := by
        rw [head_eq_of_eq hrev_abt]
        exact List.head_append_of_ne_nil (by simp)
      have htail_abt : (a :: b :: t).reverse.tail = (b :: t).reverse.tail ++ [a] := by
        rw [hrev_abt, List.tail_append_of_ne_nil (by simp)]
      have hkap_abt : kapDigits (a :: b :: t) z = (9 - a) :: (8 - b) :: (tailPart ++ [a]) := by
        simp only [kapDigits, hhead_abt, htail_abt, tailPart, List.map_cons, List.cons_append,
          List.append_assoc]
      have htlen : tailPart.length + 2 = 2 * (a :: b :: t).length + z - 1 := by
        have hlen_bt := length_kapDigits (b :: t) (by simp) z
        rw [hkap_bt, List.length_cons] at hlen_bt
        simp only [List.length_cons] at hlen_bt ⊢
        omega
      rw [hkap_abt, Nat.ofDigits_cons, Nat.ofDigits_cons, Nat.ofDigits_append,
        Nat.ofDigits_singleton]
      rw [hkap_bt, Nat.ofDigits_cons] at hih
      rw [diffVal]
      have hlen2 : 2 * (a :: b :: t).length + z - 2 = 2 * (b :: t).length + z := by
        simp; omega
      rw [hlen2, ← hih, ← htlen]
      have hpow : 1 ≤ 9 ^ (tailPart.length + 2) := Nat.one_le_pow _ _ (by norm_num)
      zify [ha.1, ha9, hb.1, hb.2, hb9, hpow]
      ring

private lemma count_kapDigits (p : List ℕ) (hp : p ≠ []) (z v : ℕ)
    (h1 : ∀ d ∈ p, 1 ≤ d ∧ d ≤ 8) :
    (kapDigits p z).count v + (if v = p.getLast hp then 1 else 0) +
      (if v = 8 - p.head hp then 1 else 0) =
    p.count v + (p.map (8 - ·)).count v + (if v = 8 then z else 0) +
      (if v = p.getLast hp - 1 then 1 else 0) + (if v = 9 - p.head hp then 1 else 0) := by
  cases p with
  | nil => exact absurd rfl hp
  | cons a rest =>
    have hhead : (a :: rest).head hp = a := rfl
    have hlast : (a :: rest).getLast hp = (a :: rest).reverse.head (by simp) := by
      rw [List.head_reverse]
    rw [hhead, hlast]
    set L := (a :: rest).reverse.head (by simp)
    have hrev_eq : (a :: rest).reverse = L :: (a :: rest).reverse.tail :=
      (List.cons_head_tail (by simp)).symm
    have hcnt_p : (a :: rest).count v =
        (a :: rest).reverse.tail.count v + (if v = L then 1 else 0) := by
      conv_lhs => rw [← List.count_reverse, hrev_eq]
      rw [List.count_cons]
      simp only [beq_iff_eq]
      split_ifs <;> omega
    have hcnt_map : ((a :: rest).map (8 - ·)).count v =
        (rest.map (8 - ·)).count v + (if v = 8 - a then 1 else 0) := by
      rw [List.map_cons, List.count_cons]
      simp only [beq_iff_eq]
      split_ifs <;> omega
    conv_rhs => rw [hcnt_p, hcnt_map]
    simp only [kapDigits, List.cons_append, List.count_cons, List.count_append,
      List.count_replicate, beq_iff_eq]
    change (((rest.map (8 - ·)).count v + (if 8 = v then z else 0) +
        ((a :: rest).reverse.tail.count v + (if L - 1 = v then 1 else 0)) +
        (if 9 - a = v then 1 else 0)) + (if v = L then 1 else 0)) +
        (if v = 8 - a then 1 else 0) = _
    split_ifs <;> omega

private lemma count_map_eight_sub (p : List ℕ) (h1 : ∀ d ∈ p, 1 ≤ d ∧ d ≤ 8) (v : ℕ) :
    (p.map (8 - ·)).count v = if v ≤ 7 then p.count (8 - v) else 0 := by
  induction p with
  | nil => simp
  | cons a rest ih =>
    have ha := h1 a List.mem_cons_self
    have hih := ih (fun d hd => h1 d (List.mem_cons_of_mem _ hd))
    rw [List.map_cons, List.count_cons, List.count_cons, hih]
    by_cases hv : v ≤ 7
    · simp only [hv, ↓reduceIte]
      have hiff : (8 - a == v) = (a == 8 - v) := by
        by_cases h : a = 8 - v <;> simp [h] <;> omega
      rw [hiff]
    · simp only [hv, ↓reduceIte, beq_iff_eq]
      have hne : 8 - a ≠ v := by omega
      simp [hne]

/-! ### Section 2: Replicate-block representation of sorted digit and difference lists -/

private def descFromCounts (c : ℕ → ℕ) : List ℕ :=
  List.replicate (c 8) 8 ++ List.replicate (c 7) 7 ++ List.replicate (c 6) 6 ++
  List.replicate (c 5) 5 ++ List.replicate (c 4) 4 ++ List.replicate (c 3) 3 ++
  List.replicate (c 2) 2 ++ List.replicate (c 1) 1 ++ List.replicate (c 0) 0

private def posFromCounts (t : ℕ → ℕ) : List ℕ :=
  List.replicate (t 8) 8 ++ List.replicate (t 7) 7 ++ List.replicate (t 6) 6 ++
  List.replicate (t 5) 5 ++ List.replicate (t 4) 4 ++ List.replicate (t 3) 3 ++
  List.replicate (t 2) 2 ++ List.replicate (t 1) 1

private lemma pairwise_replicate_ge (k v : ℕ) : (List.replicate k v).Pairwise (· ≥ ·) := by
  rw [List.pairwise_replicate]
  exact Or.inr (le_refl v)

private lemma pairwise_append_ge {l1 l2 : List ℕ}
    (h1 : l1.Pairwise (· ≥ ·)) (h2 : l2.Pairwise (· ≥ ·))
    (h12 : ∀ a ∈ l1, ∀ b ∈ l2, a ≥ b) : (l1 ++ l2).Pairwise (· ≥ ·) :=
  List.pairwise_append.mpr ⟨h1, h2, h12⟩

private lemma pairwise_descFromCounts (c : ℕ → ℕ) :
    (descFromCounts c).Pairwise (· ≥ ·) := by
  unfold descFromCounts
  repeat (first
    | apply pairwise_append_ge
    | exact pairwise_replicate_ge _ _
    | (intro a ha b hb; simp only [List.mem_append, List.mem_replicate] at ha hb; omega))

private lemma pairwise_posFromCounts (t : ℕ → ℕ) :
    (posFromCounts t).Pairwise (· ≥ ·) := by
  unfold posFromCounts
  repeat (first
    | apply pairwise_append_ge
    | exact pairwise_replicate_ge _ _
    | (intro a ha b hb; simp only [List.mem_append, List.mem_replicate] at ha hb; omega))

private lemma count_descFromCounts (c : ℕ → ℕ) (v : ℕ) :
    (descFromCounts c).count v = if v ≤ 8 then c v else 0 := by
  unfold descFromCounts
  simp only [List.count_append, List.count_replicate, beq_iff_eq]
  by_cases hv : v ≤ 8
  · interval_cases v <;> simp
  · simp only [hv, ↓reduceIte]
    split_ifs <;> omega

private lemma count_posFromCounts (t : ℕ → ℕ) (v : ℕ) :
    (posFromCounts t).count v = if 1 ≤ v ∧ v ≤ 8 then t v else 0 := by
  unfold posFromCounts
  simp only [List.count_append, List.count_replicate, beq_iff_eq]
  by_cases hv : 1 ≤ v ∧ v ≤ 8
  · rcases hv with ⟨h1, h8⟩
    interval_cases v <;> simp
  · simp only [hv, ↓reduceIte]
    split_ifs <;> omega

private lemma mem_posFromCounts (t : ℕ → ℕ) :
    ∀ d ∈ posFromCounts t, 1 ≤ d ∧ d ≤ 8 := by
  intro d hd
  unfold posFromCounts at hd
  simp only [List.mem_append, List.mem_replicate] at hd
  omega

private lemma length_posFromCounts (t : ℕ → ℕ) :
    (posFromCounts t).length = t 8 + t 7 + t 6 + t 5 + t 4 + t 3 + t 2 + t 1 := by
  simp [posFromCounts]; omega

private lemma desc_eq_descFromCounts (desc : List ℕ) (hsort : desc.Pairwise (· ≥ ·))
    (hlt : ∀ d ∈ desc, d < 9) :
    desc = descFromCounts (fun v => desc.count v) := by
  apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h2 h1) hsort
    (pairwise_descFromCounts _)
  rw [List.perm_iff_count]
  intro v
  rw [count_descFromCounts]
  by_cases hv : v ≤ 8
  · simp [hv]
  · simp only [hv, ↓reduceIte]
    rw [List.count_eq_zero]
    intro hmem
    have := hlt v hmem
    omega

private lemma sorted_eq_pos_append_zeros (d : List ℕ) (hsort : d.Pairwise (· ≥ ·))
    (h8 : ∀ x ∈ d, x ≤ 8) :
    d = posFromCounts (fun k => d.count k) ++ List.replicate (d.count 0) 0 := by
  apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h2 h1) hsort
  · apply pairwise_append_ge (pairwise_posFromCounts _) (pairwise_replicate_ge _ _)
    intro a ha b hb
    simp only [List.mem_replicate] at hb
    omega
  · rw [List.perm_iff_count]
    intro v
    rw [List.count_append, count_posFromCounts, List.count_replicate]
    simp only [beq_iff_eq]
    by_cases hv0 : v = 0
    · subst hv0; simp
    · have h0v : ¬ (0 = v) := by omega
      by_cases hv : 1 ≤ v ∧ v ≤ 8
      · simp [hv, h0v]
      · simp only [hv, h0v, ↓reduceIte, add_zero]
        rw [List.count_eq_zero]
        intro hmem
        have := h8 v hmem
        omega

private lemma zipWith_replicate_replicate {α β γ : Type*} (f : α → β → γ)
    (k : ℕ) (a : α) (b : β) :
    List.zipWith f (List.replicate k a) (List.replicate k b) = List.replicate k (f a b) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

private lemma replicate_add_eq (a b x : ℕ) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x :=
  List.replicate_add a b x

private lemma zipWith_append_eq {α β γ : Type*} (f : α → β → γ)
    {l1 l1' : List α} {l2 l2' : List β} (h : l1.length = l2.length) :
    List.zipWith f (l1 ++ l1') (l2 ++ l2') = List.zipWith f l1 l2 ++ List.zipWith f l1' l2' :=
  List.zipWith_append h

private lemma deltas_eq_zipWith_half (A B C : List ℕ) (hAB : A.length = B.length)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x = y) :
    deltas (A ++ C ++ B.reverse) =
      List.zipWith (· - ·) A B ++ List.replicate (C.length / 2) 0 := by
  unfold deltas
  have hlen : (A ++ C ++ B.reverse).length / 2 = A.length + C.length / 2 := by
    simp [hAB]; omega
  rw [hlen]
  have ht1 : (A ++ C ++ B.reverse).take (A.length + C.length / 2) =
      A ++ C.take (C.length / 2) := by
    rw [List.take_append_of_le_length (by simp; omega)]
    rw [List.take_add, List.take_left, List.drop_left]
  have hrev : (A ++ C ++ B.reverse).reverse = B ++ C.reverse ++ A.reverse := by
    simp [List.reverse_append, List.append_assoc]
  have ht2 : (A ++ C ++ B.reverse).reverse.take (A.length + C.length / 2) =
      B ++ C.reverse.take (C.length / 2) := by
    rw [hrev, List.take_append_of_le_length (by simp [hAB]; omega)]
    rw [hAB, List.take_add, List.take_left, List.drop_left]
  rw [ht1, ht2, List.zipWith_append hAB]
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    simp only [List.getElem_zipWith, List.getElem_take, List.getElem_replicate]
    have hiC : i < C.length := by simp at hi2; omega
    have hiCr : i < C.reverse.length := by simpa using hiC
    have heq := hC C[i] (List.getElem_mem hiC)
      C.reverse[i] (List.mem_reverse.mp (List.getElem_mem hiCr))
    omega

private lemma ofDigits_ge_pow_of_getLast_ne_zero (L : List ℕ) (hL : L ≠ [])
    (hlast : L.getLast hL ≠ 0) :
    9 ^ (L.length - 1) ≤ Nat.ofDigits 9 L := by
  have heq : L = L.dropLast ++ [L.getLast hL] := (List.dropLast_append_getLast hL).symm
  conv_rhs => rw [heq]
  rw [Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_dropLast]
  have : 1 ≤ L.getLast hL := Nat.pos_of_ne_zero hlast
  calc 9 ^ (L.length - 1) = 9 ^ (L.length - 1) * 1 := (mul_one _).symm
    _ ≤ 9 ^ (L.length - 1) * L.getLast hL := Nat.mul_le_mul_left _ this
    _ ≤ Nat.ofDigits 9 L.dropLast + 9 ^ (L.length - 1) * L.getLast hL := Nat.le_add_left _ _

private lemma getLast_ne_zero_of_ge_pow (L : List ℕ) (hL : L ≠ [])
    (hlt : ∀ d ∈ L, d < 9) (hge : 9 ^ (L.length - 1) ≤ Nat.ofDigits 9 L) :
    L.getLast hL ≠ 0 := by
  intro h0
  have heq : L = L.dropLast ++ [L.getLast hL] := (List.dropLast_append_getLast hL).symm
  have hof : Nat.ofDigits 9 L = Nat.ofDigits 9 L.dropLast := by
    conv_lhs => rw [heq]
    rw [h0, Nat.ofDigits_append, Nat.ofDigits_singleton, mul_zero, add_zero]
  rw [hof] at hge
  have hlt' : Nat.ofDigits 9 L.dropLast < 9 ^ L.dropLast.length :=
    Nat.ofDigits_lt_base_pow_length (by norm_num) (fun d hd => hlt d (List.dropLast_subset L hd))
  rw [List.length_dropLast] at hlt'
  omega

private lemma length_digits_of_bounds {n x : ℕ} (hn : 2 ≤ n)
    (hlo : 9 ^ (n - 1) ≤ x) (hhi : x < 9 ^ n) :
    (Nat.digits 9 x).length = n := by
  have hx : x ≠ 0 := by
    have : 1 ≤ 9 ^ (n - 1) := Nat.one_le_pow _ _ (by norm_num)
    omega
  rw [Nat.length_digits 9 x (by norm_num) hx]
  have h1 : n - 1 ≤ Nat.log 9 x := Nat.le_log_of_pow_le (by norm_num) hlo
  have h2 : Nat.log 9 x < n := Nat.log_lt_of_lt_pow hx hhi
  omega

/-! ### Section 3: Fixed-point digit-count equations and proof of L + M = 9 -/

private lemma head_desc_eq_max {desc : List ℕ} (hne : desc ≠ []) (hsort : desc.Pairwise (· ≥ ·)) :
    desc.count (desc.head hne) ≥ 1 ∧ ∀ v, desc.head hne < v → desc.count v = 0 := by
  constructor
  · exact List.count_pos_iff.mpr (List.head_mem hne)
  · intro v hv
    rw [List.count_eq_zero]
    intro hmem
    cases desc with
    | nil => exact absurd rfl hne
    | cons a t =>
      simp only [List.head_cons] at hv
      rw [List.pairwise_cons] at hsort
      rcases List.mem_cons.mp hmem with rfl | ht
      · omega
      · have := hsort.1 v ht; omega

private lemma getLast_desc_eq_min {desc : List ℕ} (hne : desc ≠ [])
    (hsort : desc.Pairwise (· ≥ ·)) :
    desc.count (desc.getLast hne) ≥ 1 ∧ ∀ v, v < desc.getLast hne → desc.count v = 0 := by
  constructor
  · exact List.count_pos_iff.mpr (List.getLast_mem hne)
  · intro v hv
    rw [List.count_eq_zero]
    intro hmem
    have hmem_rev : v ∈ desc.reverse := List.mem_reverse.mpr hmem
    have hne_rev : desc.reverse ≠ [] := by simp [hne]
    have hlast_eq : desc.getLast hne = desc.reverse.head hne_rev :=
      (List.head_reverse hne_rev).symm
    rw [hlast_eq] at hv
    have hsort_rev : desc.reverse.Pairwise (· ≤ ·) := List.pairwise_reverse.mpr hsort
    cases hr : desc.reverse with
    | nil => exact absurd hr hne_rev
    | cons b t =>
      have hhd : desc.reverse.head hne_rev = b := by
        rw [head_eq_of_eq hr]; rfl
      rw [hhd] at hv
      rw [hr] at hmem_rev hsort_rev
      rw [List.pairwise_cons] at hsort_rev
      rcases List.mem_cons.mp hmem_rev with rfl | ht
      · omega
      · have := hsort_rev.1 v ht; omega

private lemma head_deltas_eq {desc : List ℕ} (h2 : 2 ≤ desc.length) :
    (deltas desc).head (by rw [← List.length_pos_iff, length_deltas]; omega) =
      desc.head (by intro h; simp [h] at h2) - desc.getLast (by intro h; simp [h] at h2) := by
  obtain ⟨a, mid, b, rfl, _⟩ := list_eq_head_mid_last desc h2
  have heq : deltas (a :: (mid ++ [b])) = (a - b) :: deltas mid := deltas_cons_append_singleton a b mid
  rw [head_eq_of_eq heq]
  simp

private lemma L_add_M_eq_nine {desc p : List ℕ} {z : ℕ}
    (h2 : 2 ≤ desc.length)
    (hsort : desc.Pairwise (· ≥ ·))
    (hlt : ∀ d ∈ desc, d < 9)
    (hp_ne : p ≠ [])
    (hp_def : p = posFromCounts (fun k => (deltas desc).count k))
    (hcnt_eq : ∀ v, desc.count v = (kapDigits p z).count v) :
    p.getLast hp_ne + p.head hp_ne = 9 := by
  set t : ℕ → ℕ := fun k => (deltas desc).count k
  set c : ℕ → ℕ := fun v => desc.count v
  set L := p.getLast hp_ne
  set M := p.head hp_ne
  have hp_sort : p.Pairwise (· ≥ ·) := hp_def ▸ pairwise_posFromCounts t
  have hp18 : ∀ d ∈ p, 1 ≤ d ∧ d ≤ 8 := hp_def ▸ mem_posFromCounts t
  have hp_cnt : ∀ v, p.count v = if 1 ≤ v ∧ v ≤ 8 then t v else 0 := by
    intro v; rw [hp_def, count_posFromCounts]
  have hLM_bounds : 1 ≤ L ∧ L ≤ M ∧ M ≤ 8 := by
    have hL := hp18 L (List.getLast_mem hp_ne)
    have hM := hp18 M (List.head_mem hp_ne)
    have hLM : L ≤ M := by
      cases hp : p with
      | nil => exact absurd hp hp_ne
      | cons a rest =>
        have hM' : M = a := by
          change p.head hp_ne = a
          rw [head_eq_of_eq hp]; rfl
        rw [hp, List.pairwise_cons] at hp_sort
        by_cases hr : rest = []
        · subst hr
          have hL' : L = a := by
            change p.getLast hp_ne = a
            rw [getLast_eq_of_eq hp]; rfl
          omega
        · have hLmem : L ∈ rest := by
            have hL' : L = rest.getLast hr := by
              change p.getLast hp_ne = rest.getLast hr
              rw [getLast_eq_of_eq hp]
              exact List.getLast_cons hr
            rw [hL']; exact List.getLast_mem hr
          rw [hM']; exact hp_sort.1 L hLmem
    exact ⟨hL.1, hLM, hM.2⟩
  have htL : 1 ≤ t L := by
    have : 1 ≤ p.count L := List.count_pos_iff.mpr (List.getLast_mem hp_ne)
    rw [hp_cnt L] at this
    simpa [hLM_bounds.1, le_trans hLM_bounds.2.1 hLM_bounds.2.2] using this
  have htM : 1 ≤ t M := by
    have : 1 ≤ p.count M := List.count_pos_iff.mpr (List.head_mem hp_ne)
    rw [hp_cnt M] at this
    simpa [le_trans hLM_bounds.1 hLM_bounds.2.1, hLM_bounds.2.2] using this
  have ht_zero_lo : ∀ k, 1 ≤ k → k < L → t k = 0 := by
    intro k hk1 hkL
    have h0 : p.count k = 0 := (getLast_desc_eq_min hp_ne hp_sort).2 k hkL
    rw [hp_cnt k] at h0
    have hk8 : k ≤ 8 := by omega
    simpa [hk1, hk8] using h0
  have ht_zero_hi : ∀ k, M < k → k ≤ 8 → t k = 0 := by
    intro k hkM hk8
    have h0 : p.count k = 0 := (head_desc_eq_max hp_ne hp_sort).2 k hkM
    rw [hp_cnt k] at h0
    have hk1 : 1 ≤ k := by omega
    simpa [hk1, hk8] using h0
  have hbor : ∀ v, c v + (if v = L then 1 else 0) + (if v = 8 - M then 1 else 0) =
      (if 1 ≤ v ∧ v ≤ 8 then t v else 0) +
      (if v ≤ 7 then (if 1 ≤ 8 - v ∧ 8 - v ≤ 8 then t (8 - v) else 0) else 0) +
      (if v = 8 then z else 0) +
      (if v = L - 1 then 1 else 0) + (if v = 9 - M then 1 else 0) := by
    intro v
    have h := count_kapDigits p hp_ne z v hp18
    rw [← hcnt_eq v, count_map_eight_sub p hp18 v, hp_cnt v] at h
    simpa [c, L, M, hp_cnt] using h
  have hdesc_ne : desc ≠ [] := by intro h; simp [h] at h2
  set d_max := desc.head hdesc_ne
  set d_min := desc.getLast hdesc_ne
  have hd_max : c d_max ≥ 1 ∧ ∀ v, d_max < v → c v = 0 := head_desc_eq_max hdesc_ne hsort
  have hd_min : c d_min ≥ 1 ∧ ∀ v, v < d_min → c v = 0 := getLast_desc_eq_min hdesc_ne hsort
  have hM_eq : M = d_max - d_min := by
    have hd_sort := pairwise_deltas desc hsort
    have hd8 : ∀ x ∈ deltas desc, x ≤ 8 :=
      deltas_mem_le_of_mem_le (fun x hx => Nat.le_of_lt_succ (hlt x hx))
    have hsplit := sorted_eq_pos_append_zeros (deltas desc) hd_sort hd8
    rw [← hp_def] at hsplit
    have hhd : (deltas desc).head (by rw [← List.length_pos_iff, length_deltas]; omega) = M := by
      rw [head_eq_of_eq hsplit]
      exact List.head_append_of_ne_nil hp_ne
    rw [← hhd, head_deltas_eq h2]
  have hd_max_le8 : d_max ≤ 8 := Nat.le_of_lt_succ (hlt d_max (List.head_mem hdesc_ne))
  have hd_min_le : d_min ≤ d_max := by
    by_contra hlt'
    have h0 := hd_max.2 d_min (by omega)
    have hpos := hd_min.1
    omega
  by_contra hne9
  rcases lt_or_gt_of_ne hne9 with hlt9 | hgt9
  · -- Case L + M < 9
    have hc_Lm1 : 1 ≤ c (L - 1) := by
      have hb := hbor (L - 1)
      have h1 : L - 1 ≠ L := by omega
      have h2' : L - 1 ≠ 8 - M := by omega
      simp only [h1, h2', ↓reduceIte, add_zero] at hb
      omega
    have hdmin_le : d_min ≤ L - 1 := by
      by_contra hgt
      have h0 := hd_min.2 (L - 1) (by omega)
      omega
    have hdmax_lt8 : d_max < 8 := by omega
    have hc8 : c 8 = 0 := hd_max.2 8 hdmax_lt8
    have hz0_t8_M2 : z = 0 ∧ t 8 = 0 ∧ 2 ≤ M := by
      have hb := hbor 8
      have h8L : (8 : ℕ) ≠ L := by omega
      have h8M : (8 : ℕ) ≠ 8 - M := by omega
      have h8Lm1 : (8 : ℕ) ≠ L - 1 := by omega
      simp only [hc8, h8L, h8M, h8Lm1, ↓reduceIte] at hb
      have h18 : (1 : ℕ) ≤ 8 ∧ (8 : ℕ) ≤ 8 := by omega
      have h7 : ¬ ((8 : ℕ) ≤ 7) := by omega
      simp only [h18, and_self, h7, ↓reduceIte] at hb
      by_cases hM1 : M = 1
      · rw [hM1] at hb; simp at hb
      · have h89 : (8 : ℕ) ≠ 9 - M := by omega
        simp only [h89, ↓reduceIte] at hb
        omega
    have hc_9mM : 1 ≤ c (9 - M) := by
      have hb := hbor (9 - M)
      have h1 : 9 - M ≠ L := by omega
      have h2' : 9 - M ≠ 8 - M := by omega
      simp only [h1, h2', ↓reduceIte, add_zero] at hb
      omega
    have h9mM_le : 9 - M ≤ d_max := by
      by_contra hgt
      have h0 := hd_max.2 (9 - M) (by omega)
      omega
    have hL2M : 10 ≤ L + 2 * M := by omega
    have hLM_cases : (L = 1 ∧ M = 7) ∨ (L = 2 ∧ M = 5) := by
      have h9cases : (L = 1 ∧ M = 5) ∨ (L = 1 ∧ M = 6) ∨ (L = 1 ∧ M = 7) ∨
          (L = 2 ∧ M = 4) ∨ (L = 2 ∧ M = 5) ∨ (L = 2 ∧ M = 6) ∨
          (L = 3 ∧ M = 4) ∨ (L = 3 ∧ M = 5) ∨ (L = 4 ∧ M = 4) := by omega
      rcases h9cases with ⟨hL, hM⟩ | ⟨hL, hM⟩ | ⟨hL, hM⟩ | ⟨hL, hM⟩ | ⟨hL, hM⟩ |
          ⟨hL, hM⟩ | ⟨hL, hM⟩ | ⟨hL, hM⟩ | ⟨hL, hM⟩
      · -- (1, 5)
        have hb7 := hbor 7
        have ht70 := ht_zero_hi 7 (by omega) (by omega)
        simp [hL, hM, ht70] at hb7
        have hc7 : 1 ≤ c 7 := by rw [hL] at htL; omega
        have h0 := hd_max.2 7 (by omega); omega
      · -- (1, 6)
        have hb7 := hbor 7
        have ht70 := ht_zero_hi 7 (by omega) (by omega)
        simp [hL, hM, ht70] at hb7
        have hc7 : 1 ≤ c 7 := by rw [hL] at htL; omega
        have h0 := hd_max.2 7 (by omega); omega
      · left; exact ⟨hL, hM⟩
      · -- (2, 4)
        have hb6 := hbor 6
        have ht60 := ht_zero_hi 6 (by omega) (by omega)
        simp [hL, hM, ht60] at hb6
        have hc6 : 1 ≤ c 6 := by rw [hL] at htL; omega
        have h0 := hd_max.2 6 (by omega); omega
      · right; exact ⟨hL, hM⟩
      · -- (2, 6)
        have hb0 := hbor 0; have hb7 := hbor 7
        have ht10 := ht_zero_lo 1 (by omega) (by omega)
        have ht70 := ht_zero_hi 7 (by omega) (by omega)
        simp [hL, hM, hz0_t8_M2.2.1] at hb0
        simp [hL, hM, ht10, ht70] at hb7
        have hdmin1 : 1 ≤ d_min := by
          by_contra h0; have h0' : d_min = 0 := by omega
          have hpos := hd_min.1; rw [h0'] at hpos; omega
        have hdmax6 : d_max ≤ 6 := by
          by_contra h7; have h7' : d_max = 7 := by omega
          have hpos := hd_max.1; rw [h7'] at hpos; omega
        omega
      · -- (3, 4)
        have ht10 := ht_zero_lo 1 (by omega) (by omega)
        have ht20 := ht_zero_lo 2 (by omega) (by omega)
        have ht60 := ht_zero_hi 6 (by omega) (by omega)
        have ht70 := ht_zero_hi 7 (by omega) (by omega)
        have hb0 := hbor 0; have hb1 := hbor 1; have hb6 := hbor 6; have hb7 := hbor 7
        simp [hL, hM, hz0_t8_M2.2.1] at hb0
        simp [hL, hM, ht10, ht70] at hb1 hb7
        simp [hL, hM, ht20, ht60] at hb6
        have hdmin2 : 2 ≤ d_min := by
          by_contra h; have : d_min = 0 ∨ d_min = 1 := by omega
          rcases this with h0 | h1
          · have hpos := hd_min.1; rw [h0] at hpos; omega
          · have hpos := hd_min.1; rw [h1] at hpos; omega
        have hdmax5 : d_max ≤ 5 := by
          by_contra h; have : d_max = 6 ∨ d_max = 7 := by omega
          rcases this with h6 | h7
          · have hpos := hd_max.1; rw [h6] at hpos; omega
          · have hpos := hd_max.1; rw [h7] at hpos; omega
        omega
      · -- (3, 5)
        have ht10 := ht_zero_lo 1 (by omega) (by omega)
        have ht20 := ht_zero_lo 2 (by omega) (by omega)
        have ht60 := ht_zero_hi 6 (by omega) (by omega)
        have ht70 := ht_zero_hi 7 (by omega) (by omega)
        have hb0 := hbor 0; have hb1 := hbor 1; have hb6 := hbor 6; have hb7 := hbor 7
        simp [hL, hM, hz0_t8_M2.2.1] at hb0
        simp [hL, hM, ht10, ht70] at hb1 hb7
        simp [hL, hM, ht20, ht60] at hb6
        have hdmin2 : 2 ≤ d_min := by
          by_contra h; have : d_min = 0 ∨ d_min = 1 := by omega
          rcases this with h0 | h1
          · have hpos := hd_min.1; rw [h0] at hpos; omega
          · have hpos := hd_min.1; rw [h1] at hpos; omega
        have hdmax5 : d_max ≤ 5 := by
          by_contra h; have : d_max = 6 ∨ d_max = 7 := by omega
          rcases this with h6 | h7
          · have hpos := hd_max.1; rw [h6] at hpos; omega
          · have hpos := hd_max.1; rw [h7] at hpos; omega
        omega
      · -- (4, 4)
        have ht10 := ht_zero_lo 1 (by omega) (by omega)
        have ht20 := ht_zero_lo 2 (by omega) (by omega)
        have ht60 := ht_zero_hi 6 (by omega) (by omega)
        have ht70 := ht_zero_hi 7 (by omega) (by omega)
        have hb0 := hbor 0; have hb1 := hbor 1; have hb2 := hbor 2
        have hb6 := hbor 6; have hb7 := hbor 7
        simp [hL, hM, hz0_t8_M2.2.1] at hb0
        simp [hL, hM, ht10, ht70] at hb1 hb7
        simp [hL, hM, ht20, ht60] at hb2 hb6
        have hdmin3 : 3 ≤ d_min := by
          by_contra h; have : d_min = 0 ∨ d_min = 1 ∨ d_min = 2 := by omega
          rcases this with h0 | h1 | h2
          · have hpos := hd_min.1; rw [h0] at hpos; omega
          · have hpos := hd_min.1; rw [h1] at hpos; omega
          · have hpos := hd_min.1; rw [h2] at hpos; omega
        have hdmax5 : d_max ≤ 5 := by
          by_contra h; have : d_max = 6 ∨ d_max = 7 := by omega
          rcases this with h6 | h7
          · have hpos := hd_max.1; rw [h6] at hpos; omega
          · have hpos := hd_max.1; rw [h7] at hpos; omega
        omega
    have hdesc_eq : desc = descFromCounts c := desc_eq_descFromCounts desc hsort hlt
    rcases hLM_cases with ⟨hL1, hM7⟩ | ⟨hL2, hM5⟩
    · have ht80 := hz0_t8_M2.2.1
      have hc0 : c 0 = 1 := by have hb := hbor 0; simp [hL1, hM7, ht80] at hb; omega
      have hc1 : c 1 + 2 = t 1 + t 7 := by have hb := hbor 1; simp [hL1, hM7] at hb; omega
      have hc2 : c 2 = t 2 + t 6 + 1 := by have hb := hbor 2; simp [hL1, hM7] at hb; omega
      have hc3 : c 3 = t 3 + t 5 := by have hb := hbor 3; simp [hL1, hM7] at hb; omega
      have hc4 : c 4 = 2 * t 4 := by have hb := hbor 4; simp [hL1, hM7] at hb; omega
      have hc5 : c 5 = t 3 + t 5 := by have hb := hbor 5; simp [hL1, hM7] at hb; omega
      have hc6 : c 6 = t 2 + t 6 := by have hb := hbor 6; simp [hL1, hM7] at hb; omega
      have hc7 : c 7 = t 1 + t 7 := by have hb := hbor 7; simp [hL1, hM7] at hb; omega
      let A : List ℕ :=
        List.replicate 1 7 ++ List.replicate (c 1) 7 ++ List.replicate 1 7 ++
        List.replicate (t 2 + t 6) 6 ++ List.replicate (t 3 + t 5) 5
      let B : List ℕ :=
        List.replicate 1 0 ++ List.replicate (c 1) 1 ++ List.replicate 1 2 ++
        List.replicate (t 2 + t 6) 2 ++ List.replicate (t 3 + t 5) 3
      let C : List ℕ := List.replicate (2 * t 4) 4
      have hdesc_split : desc = A ++ C ++ B.reverse := by
        rw [hdesc_eq]
        unfold descFromCounts
        rw [hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc0]
        have h7eq : List.replicate (t 1 + t 7) 7 =
            List.replicate 1 7 ++ List.replicate (c 1) 7 ++ List.replicate 1 7 := by
          rw [← replicate_add_eq, ← replicate_add_eq]; congr 1; omega
        have h2eq : List.replicate (t 2 + t 6 + 1) 2 =
            List.replicate (t 2 + t 6) 2 ++ List.replicate 1 2 := replicate_add_eq (t 2 + t 6) 1 2
        rw [h7eq, h2eq]
        simp only [A, B, C, List.replicate_zero, List.nil_append, List.reverse_append,
          List.reverse_replicate, List.append_assoc]
      have hAB : A.length = B.length := by simp [A, B]
      have hdel := deltas_eq_zipWith_half A B C hAB (fun x hx y hy => by
        simp [C] at hx hy; omega)
      rw [← hdesc_split] at hdel
      have hzip : List.zipWith (· - ·) A B =
          List.replicate 1 7 ++ List.replicate (c 1) 6 ++ List.replicate 1 5 ++
          List.replicate (t 2 + t 6) 4 ++ List.replicate (t 3 + t 5) 2 := by
        simp only [A, B, List.append_assoc]
        repeat (first
          | (rw [zipWith_append_eq _ (by simp)])
          | rw [zipWith_replicate_replicate])
      rw [hzip] at hdel
      have ht1_zero : t 1 = 0 := by
        change (deltas desc).count 1 = 0
        rw [hdel]
        simp [List.count_append, List.count_replicate]
      rw [hL1] at htL
      omega
    · have ht80 := hz0_t8_M2.2.1
      have ht10 := ht_zero_lo 1 (by omega) (by omega)
      have ht60 := ht_zero_hi 6 (by omega) (by omega)
      have ht70 := ht_zero_hi 7 (by omega) (by omega)
      have hc0 : c 0 = 0 := by have hb := hbor 0; simp [hL2, hM5, ht80] at hb; omega
      have hc1 : c 1 = 1 := by have hb := hbor 1; simp [hL2, hM5, ht10, ht70] at hb; omega
      have hc2 : c 2 + 1 = t 2 := by have hb := hbor 2; simp [hL2, hM5, ht60] at hb; omega
      have hc3 : c 3 + 1 = t 3 + t 5 := by have hb := hbor 3; simp [hL2, hM5] at hb; omega
      have hc4 : c 4 = 2 * t 4 + 1 := by have hb := hbor 4; simp [hL2, hM5] at hb; omega
      have hc5 : c 5 = t 3 + t 5 := by have hb := hbor 5; simp [hL2, hM5] at hb; omega
      have hc6 : c 6 = t 2 := by have hb := hbor 6; simp [hL2, hM5, ht60] at hb; omega
      have hc7 : c 7 = 0 := by have hb := hbor 7; simp [hL2, hM5, ht10, ht70] at hb; omega
      let A : List ℕ :=
        List.replicate 1 6 ++ List.replicate (c 2) 6 ++
        List.replicate (c 3) 5 ++ List.replicate 1 5
      let B : List ℕ :=
        List.replicate 1 1 ++ List.replicate (c 2) 2 ++
        List.replicate (c 3) 3 ++ List.replicate 1 4
      let C : List ℕ := List.replicate (2 * t 4) 4
      have hdesc_split : desc = A ++ C ++ B.reverse := by
        rw [hdesc_eq]
        unfold descFromCounts
        rw [hc8, hc7, hc6, hc5, hc4, hc1, hc0]
        have h6eq : List.replicate (t 2) 6 = List.replicate 1 6 ++ List.replicate (c 2) 6 := by
          rw [← replicate_add_eq]; congr 1; omega
        have h5eq : List.replicate (t 3 + t 5) 5 = List.replicate (c 3) 5 ++ List.replicate 1 5 := by
          rw [← replicate_add_eq]; congr 1; omega
        have h4eq : List.replicate (2 * t 4 + 1) 4 = List.replicate (2 * t 4) 4 ++ List.replicate 1 4 :=
          replicate_add_eq (2 * t 4) 1 4
        rw [h6eq, h5eq, h4eq]
        simp only [A, B, C, List.replicate_zero, List.nil_append, List.append_nil,
          List.reverse_append, List.reverse_replicate, List.append_assoc]
      have hAB : A.length = B.length := by simp [A, B]
      have hdel := deltas_eq_zipWith_half A B C hAB (fun x hx y hy => by
        simp [C] at hx hy; omega)
      rw [← hdesc_split] at hdel
      have hzip : List.zipWith (· - ·) A B =
          List.replicate 1 5 ++ List.replicate (c 2) 4 ++
          List.replicate (c 3) 2 ++ List.replicate 1 1 := by
        simp only [A, B, List.append_assoc]
        repeat (first
          | (rw [zipWith_append_eq _ (by simp)])
          | rw [zipWith_replicate_replicate])
      rw [hzip] at hdel
      have ht1_pos : 1 ≤ t 1 := by
        change 1 ≤ (deltas desc).count 1
        rw [hdel]
        simp [List.count_append, List.count_replicate]
      omega
  · -- Case L + M > 9
    have hlo : ∀ x ∈ desc, 8 - M ≤ x := by
      intro x hx
      by_contra hlt_x
      have hpos : 1 ≤ c x := List.count_pos_iff.mpr hx
      have hb := hbor x
      have hxL : x ≠ L := by omega
      have hxLm1 : x ≠ L - 1 := by omega
      have hx8M : x ≠ 8 - M := by omega
      have hx9M : x ≠ 9 - M := by omega
      have hx8 : x ≠ 8 := by omega
      have htx : (if 1 ≤ x ∧ x ≤ 8 then t x else 0) = 0 := by
        split_ifs with h18
        · exact ht_zero_lo x h18.1 (by omega)
        · rfl
      have ht8x : (if x ≤ 7 then (if 1 ≤ 8 - x ∧ 8 - x ≤ 8 then t (8 - x) else 0) else 0) = 0 := by
        split_ifs with h7 h18
        · exact ht_zero_hi (8 - x) (by omega) (by omega)
        · rfl
        · rfl
      simp only [hxL, hxLm1, hx8M, hx9M, hx8, ↓reduceIte, htx, ht8x] at hb
      omega
    have hc_8mM : c (8 - M) + 1 = t M := by
      have hb := hbor (8 - M)
      have h1 : 8 - M ≠ L := by omega
      have h2' : 8 - M ≠ L - 1 := by omega
      have h3 : 8 - M ≠ 9 - M := by omega
      have h4 : 8 - M ≠ 8 := by omega
      have h5 : 8 - M ≤ 7 := by omega
      have h6 : 8 - (8 - M) = M := by omega
      have htx : (if 1 ≤ 8 - M ∧ 8 - M ≤ 8 then t (8 - M) else 0) = 0 := by
        split_ifs with h18
        · exact ht_zero_lo (8 - M) h18.1 (by omega)
        · rfl
      simp only [h1, h2', h3, h4, h5, h6, ↓reduceIte, htx] at hb
      have hM18 : 1 ≤ M ∧ M ≤ 8 := by omega
      simp only [hM18, and_self, ↓reduceIte] at hb
      omega
    have hle := count_deltas_le_count_bot desc (8 - M) hlo
      (fun x hx => Nat.le_of_lt_succ (hlt x hx))
    have h88 : 8 - (8 - M) = M := by omega
    rw [h88] at hle
    change t M ≤ c (8 - M) at hle
    omega

/-! ### Section 4: Exact three-family classification under L + M = 9 -/

private def tFam1 (a b k : ℕ) : ℕ :=
  if k = 8 then b else if 1 ≤ k ∧ k ≤ 7 then a else 0

private def tFam2 (a b k : ℕ) : ℕ :=
  if k = 7 ∨ k = 5 ∨ k = 2 then a else if k = 6 then b else if k = 3 then a + b else 0

private def tFam3 (a b k : ℕ) : ℕ :=
  if k = 6 ∨ k = 3 then a else if k = 5 then b else 0

private lemma shift_bound_of_symm_desc {desc U P : List ℕ} {z cnt d_mid : ℕ}
    (hU : U = P ++ List.replicate cnt d_mid)
    (hd : d_mid < 8) (hcnt : 1 ≤ cnt)
    (hP : ∀ x ∈ P, d_mid < x)
    (hdesc : desc = List.replicate z 8 ++ U ++ U.reverse.map (8 - ·))
    (hdel_zero : ∀ i, U.length ≤ i → i < desc.length / 2 → (deltas desc)[i]! = 0) :
    z ≤ cnt := by
  by_cases hz0 : z = 0
  · omega
  · set K := U.length
    have hK_eq : K = P.length + cnt := by simp [K, hU]
    have hK_pos : 1 ≤ K := by omega
    have hlen : desc.length = 2 * K + z := by
      rw [hdesc]; simp [K]; omega
    have hK_lt : K < desc.length := by omega
    have hKz_lt : K + z - 1 < desc.length := by omega
    have hval_last : desc[K + z - 1] = d_mid := by
      have h1 : desc[K + z - 1] = (List.replicate z 8 ++ U)[K + z - 1]'(by simp [K]; omega) := by
        simp only [hdesc]
        rw [List.getElem_append_left (by simp [K]; omega)]
      rw [h1, List.getElem_append_right (by simp; omega)]
      simp only [List.length_replicate]
      have hidx : K + z - 1 - z = P.length + (cnt - 1) := by omega
      have hUelem : U[K + z - 1 - z]'(by omega) =
          (P ++ List.replicate cnt d_mid)[P.length + (cnt - 1)]'(by simp; omega) := by
        simp only [hU, hidx]
      rw [hUelem, List.getElem_append_right (by omega)]
      simp
    have hle_mid : desc[K] ≤ d_mid := by
      rw [← hval_last]
      by_cases hz1 : z = 1
      · exact le_of_eq (by congr 1; omega)
      · have hK_half : K < desc.length / 2 := by omega
        have h0 := hdel_zero K (le_refl K) hK_half
        have hget : (deltas desc)[K]! = (deltas desc)[K]'(by rw [length_deltas]; exact hK_half) := by
          rw [getElem!_pos]
        rw [hget] at h0
        simp only [deltas, List.getElem_zipWith, List.getElem_take, List.getElem_reverse] at h0
        have hidx : desc.length - 1 - K = K + z - 1 := by omega
        simp only [hidx] at h0
        omega
    have hz_le_K : z ≤ K := by
      by_contra hlt_K
      have h1 : desc[K] = (List.replicate z 8 ++ U)[K]'(by simp [K]; omega) := by
        simp only [hdesc]
        rw [List.getElem_append_left (by simp [K]; omega)]
      rw [h1, List.getElem_append_left (by simp; omega), List.getElem_replicate] at hle_mid
      omega
    have hUKz : U[K - z]'(by omega) ≤ d_mid := by
      have h1 : desc[K] = (List.replicate z 8 ++ U)[K]'(by simp [K]; omega) := by
        simp only [hdesc]
        rw [List.getElem_append_left (by simp [K]; omega)]
      rw [h1, List.getElem_append_right (by simp; omega)] at hle_mid
      simpa using hle_mid
    have hPle : P.length ≤ K - z := by
      by_contra hlt_P
      have hmem : P[K - z]'(by omega) ∈ P := List.getElem_mem (by omega)
      have hgt := hP _ hmem
      have hEq : U[K - z]'(by omega) = P[K - z]'(by omega) := by
        simp only [hU]
        rw [List.getElem_append_left (by omega)]
      omega
    omega

private lemma zipWith_add_sub_eight_mem_ge {A B : List ℕ} {loA loB : ℕ}
    (hA : ∀ x ∈ A, loA ≤ x) (hB : ∀ y ∈ B, loB ≤ y) :
    ∀ d ∈ List.zipWith (fun a b => a + b - 8) A B, loA + loB - 8 ≤ d := by
  intro d hd
  rw [List.mem_iff_getElem] at hd
  rcases hd with ⟨i, hi, rfl⟩
  simp only [List.getElem_zipWith]
  simp only [List.length_zipWith] at hi
  have ha := hA A[i] (List.getElem_mem (lt_of_lt_of_le hi (min_le_left _ _)))
  have hb := hB B[i] (List.getElem_mem (lt_of_lt_of_le hi (min_le_right _ _)))
  omega

private lemma zipWith_add_sub_eight_count_eq_zero_of_lt {A B : List ℕ} {hiA hiB k : ℕ}
    (hA : ∀ x ∈ A, x ≤ hiA) (hB : ∀ y ∈ B, y ≤ hiB) (hk : hiA + hiB - 8 < k) :
    (List.zipWith (fun a b => a + b - 8) A B).count k = 0 := by
  rw [List.count_eq_zero]
  intro hmem
  rw [List.mem_iff_getElem] at hmem
  rcases hmem with ⟨i, hi, hEq⟩
  simp only [List.getElem_zipWith] at hEq
  simp only [List.length_zipWith] at hi
  have ha := hA A[i] (List.getElem_mem (lt_of_lt_of_le hi (min_le_left _ _)))
  have hb := hB B[i] (List.getElem_mem (lt_of_lt_of_le hi (min_le_right _ _)))
  omega

private lemma zipWith_add_sub_eight_count_eq_zero_of_gt {A B : List ℕ} {loA loB k : ℕ}
    (hA : ∀ x ∈ A, loA ≤ x) (hB : ∀ y ∈ B, loB ≤ y) (hk : k < loA + loB - 8) :
    (List.zipWith (fun a b => a + b - 8) A B).count k = 0 := by
  rw [List.count_eq_zero]
  intro hmem
  have := zipWith_add_sub_eight_mem_ge hA hB k hmem
  omega

-- Reusable helper for zipping two 2-block replicate lists: a^m ++ b^k vs b^k ++ c^m!
private lemma zipWith_two_blocks_le (f : ℕ → ℕ → ℕ) {m k a b c : ℕ} (h : m ≤ k) :
    List.zipWith f (List.replicate m a ++ List.replicate k b)
      (List.replicate k b ++ List.replicate m c) =
    List.replicate m (f a b) ++ List.replicate (k - m) (f b b) ++ List.replicate m (f b c) := by
  have h1 : List.replicate m a ++ List.replicate k b =
      (List.replicate m a ++ List.replicate (k - m) b) ++ List.replicate m b := by
    rw [List.append_assoc, ← replicate_add_eq]; congr 2; omega
  have h2 : List.replicate k b ++ List.replicate m c =
      (List.replicate m b ++ List.replicate (k - m) b) ++ List.replicate m c := by
    rw [← replicate_add_eq]; congr 2; omega
  rw [h1, h2, zipWith_append_eq _ (by simp), zipWith_append_eq _ (by simp),
    zipWith_replicate_replicate, zipWith_replicate_replicate, zipWith_replicate_replicate]

private lemma zipWith_two_blocks_ge (f : ℕ → ℕ → ℕ) {m k a b c : ℕ} (h : k ≤ m) :
    List.zipWith f (List.replicate m a ++ List.replicate k b)
      (List.replicate k b ++ List.replicate m c) =
    List.replicate k (f a b) ++ List.replicate (m - k) (f a c) ++ List.replicate k (f b c) := by
  have h1 : List.replicate m a ++ List.replicate k b =
      (List.replicate k a ++ List.replicate (m - k) a) ++ List.replicate k b := by
    rw [← replicate_add_eq]; congr 2; omega
  have h2 : List.replicate k b ++ List.replicate m c =
      (List.replicate k b ++ List.replicate (m - k) c) ++ List.replicate k c := by
    rw [List.append_assoc, ← replicate_add_eq]; congr 2; omega
  rw [h1, h2, zipWith_append_eq _ (by simp), zipWith_append_eq _ (by simp),
    zipWith_replicate_replicate, zipWith_replicate_replicate, zipWith_replicate_replicate]

private lemma classify_fixed_point_counts {desc p : List ℕ} {z : ℕ}
    (h2 : 2 ≤ desc.length)
    (hsort : desc.Pairwise (· ≥ ·))
    (hlt : ∀ d ∈ desc, d < 9)
    (hp_ne : p ≠ [])
    (hp_def : p = posFromCounts (fun k => (deltas desc).count k))
    (hz_def : desc.length = 2 * p.length + z)
    (hcnt_eq : ∀ v, desc.count v = (kapDigits p z).count v) :
    (∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ z = a ∧
      (∀ k, 1 ≤ k → k ≤ 8 → (deltas desc).count k = tFam1 a b k)) ∨
    (∃ a b, 1 ≤ a ∧ z = a + b ∧
      (∀ k, 1 ≤ k → k ≤ 8 → (deltas desc).count k = tFam2 a b k)) ∨
    (∃ a b, 1 ≤ a ∧ z = a + b ∧
      (∀ k, 1 ≤ k → k ≤ 8 → (deltas desc).count k = tFam3 a b k)) := by
  set t : ℕ → ℕ := fun k => (deltas desc).count k
  set c : ℕ → ℕ := fun v => desc.count v
  set L := p.getLast hp_ne
  set M := p.head hp_ne
  have hL9 : L + M = 9 := L_add_M_eq_nine h2 hsort hlt hp_ne hp_def hcnt_eq
  have hp18 : ∀ d ∈ p, 1 ≤ d ∧ d ≤ 8 := hp_def ▸ mem_posFromCounts t
  have hp_cnt : ∀ v, p.count v = if 1 ≤ v ∧ v ≤ 8 then t v else 0 := by
    intro v; rw [hp_def, count_posFromCounts]
  have hp_sort : p.Pairwise (· ≥ ·) := hp_def ▸ pairwise_posFromCounts t
  have hLM_bounds : 1 ≤ L ∧ L ≤ M ∧ M ≤ 8 := by
    have hL := hp18 L (List.getLast_mem hp_ne)
    have hM := hp18 M (List.head_mem hp_ne)
    have hLM : L ≤ M := by
      cases hp : p with
      | nil => exact absurd hp hp_ne
      | cons a rest =>
        have hM' : M = a := by
          change p.head hp_ne = a
          rw [head_eq_of_eq hp]; rfl
        rw [hp, List.pairwise_cons] at hp_sort
        by_cases hr : rest = []
        · subst hr
          have hL' : L = a := by
            change p.getLast hp_ne = a
            rw [getLast_eq_of_eq hp]; rfl
          omega
        · have hLmem : L ∈ rest := by
            have hL' : L = rest.getLast hr := by
              change p.getLast hp_ne = rest.getLast hr
              rw [getLast_eq_of_eq hp]
              exact List.getLast_cons hr
            rw [hL']; exact List.getLast_mem hr
          rw [hM']; exact hp_sort.1 L hLmem
    exact ⟨hL.1, hLM, hM.2⟩
  have htL : 1 ≤ t L := by
    have : 1 ≤ p.count L := List.count_pos_iff.mpr (List.getLast_mem hp_ne)
    rw [hp_cnt L] at this
    simpa [hLM_bounds.1, le_trans hLM_bounds.2.1 hLM_bounds.2.2] using this
  have htM : 1 ≤ t M := by
    have : 1 ≤ p.count M := List.count_pos_iff.mpr (List.head_mem hp_ne)
    rw [hp_cnt M] at this
    simpa [le_trans hLM_bounds.1 hLM_bounds.2.1, hLM_bounds.2.2] using this
  have ht_zero_lo : ∀ k, 1 ≤ k → k < L → t k = 0 := by
    intro k hk1 hkL
    have h0 : p.count k = 0 := (getLast_desc_eq_min hp_ne hp_sort).2 k hkL
    rw [hp_cnt k] at h0
    have hk8 : k ≤ 8 := by omega
    simpa [hk1, hk8] using h0
  have ht_zero_hi : ∀ k, M < k → k ≤ 8 → t k = 0 := by
    intro k hkM hk8
    have h0 : p.count k = 0 := (head_desc_eq_max hp_ne hp_sort).2 k hkM
    rw [hp_cnt k] at h0
    have hk1 : 1 ≤ k := by omega
    simpa [hk1, hk8] using h0
  have hbor : ∀ v, c v =
      (if 1 ≤ v ∧ v ≤ 8 then t v else 0) +
      (if v ≤ 7 then (if 1 ≤ 8 - v ∧ 8 - v ≤ 8 then t (8 - v) else 0) else 0) +
      (if v = 8 then z else 0) := by
    intro v
    have h := count_kapDigits p hp_ne z v hp18
    rw [← hcnt_eq v, count_map_eight_sub p hp18 v, hp_cnt v] at h
    have hL1 : L - 1 = 8 - M := by omega
    have hM1 : 9 - M = L := by omega
    change c v + (if v = L then 1 else 0) + (if v = 8 - M then 1 else 0) = _ at h
    simp only [hp_cnt] at h
    rw [hL1, hM1] at h
    omega
  have hc0 : c 0 = t 8 := by have := hbor 0; simp at this; omega
  have hc1 : c 1 = t 1 + t 7 := by have := hbor 1; simp at this; omega
  have hc2 : c 2 = t 2 + t 6 := by have := hbor 2; simp at this; omega
  have hc3 : c 3 = t 3 + t 5 := by have := hbor 3; simp at this; omega
  have hc4 : c 4 = 2 * t 4 := by have := hbor 4; simp at this; omega
  have hc5 : c 5 = c 3 := by have := hbor 5; simp at this; omega
  have hc6 : c 6 = c 2 := by have := hbor 6; simp at this; omega
  have hc7 : c 7 = c 1 := by have := hbor 7; simp at this; omega
  have hc8 : c 8 = c 0 + z := by have := hbor 8; simp at this; omega
  let V : List ℕ :=
    List.replicate (c 1) 7 ++ List.replicate (c 2) 6 ++
    List.replicate (c 3) 5 ++ List.replicate (t 4) 4
  let U : List ℕ := List.replicate (c 0) 8 ++ V
  have hU_len : U.length = p.length := by
    rw [hp_def, length_posFromCounts]
    simp only [U, V, List.length_append, List.length_replicate]
    omega
  have hdesc_symm : desc = List.replicate z 8 ++ U ++ U.reverse.map (8 - ·) := by
    have hdesc_c : desc = descFromCounts c := desc_eq_descFromCounts desc hsort hlt
    rw [hdesc_c]
    unfold descFromCounts
    rw [hc8, hc7, hc6, hc5, hc4]
    have h8split : List.replicate (c 0 + z) 8 = List.replicate z 8 ++ List.replicate (c 0) 8 := by
      rw [Nat.add_comm, replicate_add_eq]
    have h4split : List.replicate (2 * t 4) 4 = List.replicate (t 4) 4 ++ List.replicate (t 4) 4 := by
      rw [two_mul, replicate_add_eq]
    rw [h8split, h4split]
    simp only [U, V, List.reverse_append, List.reverse_replicate, List.map_append,
      List.map_replicate, List.append_assoc]
  have hdel_split : deltas desc = p ++ List.replicate (t 0) 0 := by
    have hd_sort := pairwise_deltas desc hsort
    have hd8 : ∀ x ∈ deltas desc, x ≤ 8 :=
      deltas_mem_le_of_mem_le (fun x hx => Nat.le_of_lt_succ (hlt x hx))
    have h := sorted_eq_pos_append_zeros (deltas desc) hd_sort hd8
    rwa [← hp_def] at h
  have hdel_zero : ∀ i, U.length ≤ i → i < desc.length / 2 → (deltas desc)[i]! = 0 := by
    intro i hi1 hi2
    have hi_del : i < (deltas desc).length := by rw [length_deltas]; exact hi2
    rw [getElem!_pos _ i hi_del]
    simp only [hdel_split]
    rw [List.getElem_append_right (by rw [← hU_len]; exact hi1), List.getElem_replicate]
  have hp_zip : p = List.replicate (c 0) 8 ++
      List.zipWith (fun a b => a + b - 8) ((List.replicate z 8 ++ V).take V.length) V := by
    have hK_le : p.length ≤ (deltas desc).length := by
      rw [hdel_split, List.length_append]; omega
    have htake_p : (deltas desc).take p.length = p := by
      rw [hdel_split, List.take_left]
    rw [← htake_p]
    unfold deltas
    have htake_zip : ∀ (A B : List ℕ) (k : ℕ),
        (List.zipWith (· - ·) A B).take k = List.zipWith (· - ·) (A.take k) (B.take k) := by
      intro A B k
      induction k generalizing A B with
      | zero => simp
      | succ k ih =>
        cases A <;> cases B <;> simp [ih]
    rw [htake_zip, List.take_take, List.take_take]
    have hmin : min p.length (desc.length / 2) = p.length := by
      rw [length_deltas] at hK_le; omega
    rw [hmin]
    have htop : desc.take p.length = (List.replicate z 8 ++ U).take p.length := by
      rw [hdesc_symm, List.take_append_of_le_length (by simp [hU_len])]
    have hrev_desc : desc.reverse = U.map (8 - ·) ++ U.reverse ++ List.replicate z 8 := by
      rw [hdesc_symm]
      simp [List.reverse_append, List.reverse_replicate, List.map_reverse, List.append_assoc]
    have hbot : desc.reverse.take p.length = U.map (8 - ·) := by
      rw [hrev_desc, List.append_assoc, List.take_append_of_le_length (by simp [hU_len])]
      rw [← hU_len]
      have : (U.map (8 - ·)).length = U.length := by simp
      rw [← this, List.take_length]
    rw [htop, hbot]
    have htop_eq : (List.replicate z 8 ++ U).take p.length =
        List.replicate (c 0) 8 ++ (List.replicate z 8 ++ V).take V.length := by
      have hcomm : List.replicate z 8 ++ U =
          List.replicate (c 0) 8 ++ (List.replicate z 8 ++ V) := by
        simp only [U, ← List.append_assoc]
        congr 1
        rw [← replicate_add_eq, Nat.add_comm, replicate_add_eq]
      rw [hcomm, ← hU_len]
      have hUlen' : U.length = c 0 + V.length := by simp [U]
      rw [hUlen', List.take_add, List.take_left' (by simp), List.drop_left' (by simp)]
    have hbot_eq : U.map (8 - ·) = List.replicate (c 0) 0 ++ V.map (8 - ·) := by
      simp [U, List.map_append, List.map_replicate]
    rw [htop_eq, hbot_eq, zipWith_append_eq _ (by simp), zipWith_replicate_replicate]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_zipWith, List.getElem_map]
      simp only [List.length_zipWith, List.length_map] at hi1
      set x := V[i]'(lt_of_lt_of_le hi1 (min_le_right _ _))
      have hx_mem : x ∈ V := List.getElem_mem _
      have hVb : 4 ≤ x ∧ x ≤ 7 := by
        simp only [V, List.mem_append, List.mem_replicate] at hx_mem
        rcases hx_mem with (((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) <;> omega
      set T := (List.replicate z 8 ++ V).take V.length
      set y := T[i]'(lt_of_lt_of_le hi1 (min_le_left _ _))
      have hy_mem : y ∈ List.replicate z 8 ++ V := List.mem_of_mem_take (List.getElem_mem _)
      have hTa : 4 ≤ y := by
        simp only [V, List.mem_append, List.mem_replicate] at hy_mem
        rcases hy_mem with ⟨_, h⟩ | (((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) <;> omega
      omega
  have ht_zip : ∀ k, 1 ≤ k → k ≤ 7 →
      t k = (List.zipWith (fun a b => a + b - 8)
        ((List.replicate z 8 ++ V).take V.length) V).count k := by
    intro k hk1 hk7
    have h := congrArg (List.count k) hp_zip
    rw [hp_cnt k, List.count_append, List.count_replicate] at h
    have hk8 : k ≤ 8 := by omega
    have hkne8 : ¬ (8 = k) := by omega
    simpa [hk1, hk8, hkne8] using h
  -- Split into the 3 clean cases on (t 4, c 3)
  by_cases ht4 : t 4 = 0
  · by_cases hc3_0 : c 3 = 0
    · -- Case A: t 4 = 0 and c 3 = 0 -> impossible
      have hV6 : ∀ x ∈ V, 6 ≤ x := by
        intro x hx
        simp only [V, ht4, hc3_0, List.replicate_zero, List.append_nil, List.mem_append,
          List.mem_replicate] at hx
        rcases hx with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      have hT6 : ∀ x ∈ (List.replicate z 8 ++ V).take V.length, 6 ≤ x := by
        intro x hx
        rcases List.mem_append.mp (List.mem_of_mem_take hx) with h8 | hV
        · simp only [List.mem_replicate] at h8; omega
        · exact hV6 x hV
      have ht1 : t 1 = 0 := by
        rw [ht_zip 1 (by omega) (by omega)]
        exact zipWith_add_sub_eight_count_eq_zero_of_gt hT6 hV6 (by omega)
      have ht2 : t 2 = 0 := by
        rw [ht_zip 2 (by omega) (by omega)]
        exact zipWith_add_sub_eight_count_eq_zero_of_gt hT6 hV6 (by omega)
      have ht3 : t 3 = 0 := by
        rw [ht_zip 3 (by omega) (by omega)]
        exact zipWith_add_sub_eight_count_eq_zero_of_gt hT6 hV6 (by omega)
      have hLle4 : L ≤ 4 := by omega
      interval_cases L <;> omega
    · -- Case B: t 4 = 0 and c 3 >= 1 (d_mid = 5)
      have hc3_pos : 1 ≤ c 3 := by omega
      let P5 : List ℕ :=
        List.replicate (c 0) 8 ++ List.replicate (c 1) 7 ++ List.replicate (c 2) 6
      have hU5 : U = P5 ++ List.replicate (c 3) 5 := by
        simp [U, V, P5, ht4, List.append_assoc]
      have hz_le_c3 : z ≤ c 3 :=
        shift_bound_of_symm_desc hU5 (by omega) hc3_pos (fun x hx => by
          simp only [P5, List.mem_append, List.mem_replicate] at hx
          rcases hx with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> omega)
          hdesc_symm hdel_zero
      have hV5 : V = List.replicate (c 1) 7 ++ List.replicate (c 2) 6 ++ List.replicate (c 3) 5 := by
        simp [V, ht4]
      have hTop5 : (List.replicate z 8 ++ V).take V.length =
          List.replicate z 8 ++ List.replicate (c 1) 7 ++ List.replicate (c 2) 6 ++
          List.replicate (c 3 - z) 5 := by
        have hV5' : V = List.replicate (c 1) 7 ++ List.replicate (c 2) 6 ++
            List.replicate (c 3 - z) 5 ++ List.replicate z 5 := by
          rw [hV5, List.append_assoc, List.append_assoc, ← replicate_add_eq]
          have : c 3 - z + z = c 3 := by omega
          rw [this, List.append_assoc]
        have hlen_pre : (List.replicate z 8 ++ List.replicate (c 1) 7 ++
            List.replicate (c 2) 6 ++ List.replicate (c 3 - z) 5).length = V.length := by
          rw [hV5]; simp; omega
        rw [← hlen_pre]
        conv_lhs => rw [hV5']
        have hassoc : List.replicate z 8 ++ (List.replicate (c 1) 7 ++ List.replicate (c 2) 6 ++
            List.replicate (c 3 - z) 5 ++ List.replicate z 5) =
            (List.replicate z 8 ++ List.replicate (c 1) 7 ++ List.replicate (c 2) 6 ++
            List.replicate (c 3 - z) 5) ++ List.replicate z 5 := by
          simp [List.append_assoc]
        rw [hassoc, List.take_left]
      have ht1 : t 1 = 0 := by
        rw [ht_zip 1 (by omega) (by omega), hTop5, hV5]
        apply zipWith_add_sub_eight_count_eq_zero_of_gt (loA := 5) (loB := 5)
        · intro x hx; simp only [List.mem_append, List.mem_replicate] at hx
          rcases hx with ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩ <;> omega
        · intro x hx; simp only [List.mem_append, List.mem_replicate] at hx
          rcases hx with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> omega
        · omega
      have hLM_23 : (L = 3 ∧ M = 6) ∨ (L = 2 ∧ M = 7) := by
        have hLle4 : L ≤ 4 := by omega
        interval_cases L <;> omega
      rcases hLM_23 with ⟨hL3, hM6⟩ | ⟨hL2, hM7⟩
      · -- Subcase (L = 3, M = 6) -> Family 3
        have ht2 : t 2 = 0 := ht_zero_lo 2 (by omega) (by omega)
        have ht7 : t 7 = 0 := ht_zero_hi 7 (by omega) (by omega)
        have ht8 : t 8 = 0 := ht_zero_hi 8 (by omega) (by omega)
        have hc1_0 : c 1 = 0 := by omega
        have hTop3 : (List.replicate z 8 ++ V).take V.length =
            (List.replicate z 8 ++ List.replicate (c 2) 6) ++ List.replicate (c 3 - z) 5 := by
          rw [hTop5, hc1_0]; simp [List.append_assoc]
        have hV3 : V = (List.replicate (c 2) 6 ++ List.replicate z 5) ++
            List.replicate (c 3 - z) 5 := by
          rw [hV5, hc1_0]
          have : c 3 = z + (c 3 - z) := by omega
          conv_lhs => rw [this, replicate_add_eq]
          simp [List.append_assoc]
        have hzip3 : List.zipWith (fun a b => a + b - 8)
            ((List.replicate z 8 ++ V).take V.length) V =
            List.zipWith (fun a b => a + b - 8)
              (List.replicate z 8 ++ List.replicate (c 2) 6)
              (List.replicate (c 2) 6 ++ List.replicate z 5) ++
            List.replicate (c 3 - z) 2 := by
          rw [hTop3, hV3, zipWith_append_eq _ (by simp; omega), zipWith_replicate_replicate]
        have hz_eq_c3 : z = c 3 := by
          have h := ht_zip 2 (by omega) (by omega)
          rw [hzip3, List.count_append, List.count_replicate] at h
          simp only [beq_iff_eq, ↓reduceIte] at h
          omega
        have hc2_le : c 2 ≤ c 3 := by
          by_contra hlt_c3
          have h4 := ht_zip 4 (by omega) (by omega)
          rw [hzip3, hz_eq_c3, Nat.sub_self, List.replicate_zero, List.append_nil,
            zipWith_two_blocks_le _ (by omega)] at h4
          simp only [List.count_append, List.count_replicate, beq_iff_eq] at h4
          norm_num at h4
          omega
        have hzip3_final : List.zipWith (fun a b => a + b - 8)
            ((List.replicate z 8 ++ V).take V.length) V =
            List.replicate (c 2) 6 ++ List.replicate (c 3 - c 2) 5 ++
            List.replicate (c 2) 3 := by
          rw [hzip3, hz_eq_c3, Nat.sub_self, List.replicate_zero, List.append_nil,
            zipWith_two_blocks_ge _ hc2_le]
        have ht3_eq : t 3 = c 2 := by
          rw [ht_zip 3 (by omega) (by omega), hzip3_final]
          simp [List.count_append, List.count_replicate]
        have ht6_eq : t 6 = c 2 := by
          rw [ht_zip 6 (by omega) (by omega), hzip3_final]
          simp [List.count_append, List.count_replicate]
        have ht5_eq : t 5 = c 3 - c 2 := by
          rw [ht_zip 5 (by omega) (by omega), hzip3_final]
          simp [List.count_append, List.count_replicate]
        right; right
        refine ⟨t 6, t 5, by rw [← hM6]; exact htM, by omega, ?_⟩
        intro k hk1 hk8
        change t k = tFam3 (t 6) (t 5) k
        interval_cases k <;> simp [tFam3] <;> omega
      · -- Subcase (L = 2, M = 7) -> Family 2
        have ht8 : t 8 = 0 := ht_zero_hi 8 (by omega) (by omega)
        have hc1_eq : c 1 = t 7 := by omega
        have ht7_pos : 1 ≤ t 7 := by rw [← hM7]; exact htM
        have hTop2 : (List.replicate z 8 ++ V).take V.length =
            (List.replicate z 8 ++ List.replicate (t 7) 7 ++ List.replicate (c 2) 6) ++
            List.replicate (c 3 - z) 5 := by
          rw [hTop5, hc1_eq]
        have hV2 : V = (List.replicate (t 7) 7 ++ List.replicate (c 2) 6 ++
            List.replicate z 5) ++ List.replicate (c 3 - z) 5 := by
          rw [hV5, hc1_eq]
          have : c 3 = z + (c 3 - z) := by omega
          conv_lhs => rw [this, replicate_add_eq]
          simp [List.append_assoc]
        have hzip2 : List.zipWith (fun a b => a + b - 8)
            ((List.replicate z 8 ++ V).take V.length) V =
            List.zipWith (fun a b => a + b - 8)
              (List.replicate z 8 ++ List.replicate (t 7) 7 ++ List.replicate (c 2) 6)
              (List.replicate (t 7) 7 ++ List.replicate (c 2) 6 ++ List.replicate z 5) ++
            List.replicate (c 3 - z) 2 := by
          rw [hTop2, hV2, zipWith_append_eq _ (by simp; omega), zipWith_replicate_replicate]
        have ht7_le_z : t 7 ≤ z := by
          by_contra hlt_z
          have h7cnt := ht_zip 7 (by omega) (by omega)
          rw [hzip2, List.count_append, List.count_replicate] at h7cnt
          simp only [beq_iff_eq, show ¬(2 = 7) by omega, ↓reduceIte, add_zero] at h7cnt
          have hT_sp : List.replicate z 8 ++ List.replicate (t 7) 7 ++ List.replicate (c 2) 6 =
              List.replicate z 8 ++ (List.replicate (t 7) 7 ++ List.replicate (c 2) 6) := by
            simp only [List.append_assoc]
          have hV_sp : List.replicate (t 7) 7 ++ List.replicate (c 2) 6 ++ List.replicate z 5 =
              List.replicate z 7 ++ (List.replicate (t 7 - z) 7 ++
                (List.replicate (c 2) 6 ++ List.replicate z 5)) := by
            rw [← List.append_assoc, ← replicate_add_eq]
            simp only [List.append_assoc]; congr 2; omega
          rw [hT_sp, hV_sp, zipWith_append_eq _ (by simp), zipWith_replicate_replicate,
            List.count_append, List.count_replicate] at h7cnt
          have hrem0 : (List.zipWith (fun a b => a + b - 8)
              (List.replicate (t 7) 7 ++ List.replicate (c 2) 6)
              (List.replicate (t 7 - z) 7 ++ (List.replicate (c 2) 6 ++ List.replicate z 5))).count 7 = 0 := by
            apply zipWith_add_sub_eight_count_eq_zero_of_lt (hiA := 7) (hiB := 7)
            · intro x hx; simp only [List.mem_append, List.mem_replicate] at hx
              rcases hx with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
            · intro x hx; simp only [List.mem_append, List.mem_replicate] at hx
              rcases hx with ⟨_, h⟩ | (⟨_, h⟩ | ⟨_, h⟩) <;> omega
            · omega
          rw [hrem0] at h7cnt
          simp only [beq_iff_eq] at h7cnt
          norm_num at h7cnt
          omega
        have hzip2_mid : List.zipWith (fun a b => a + b - 8)
            ((List.replicate z 8 ++ V).take V.length) V =
            List.replicate (t 7) 7 ++
            List.zipWith (fun a b => a + b - 8)
              (List.replicate (z - t 7) 8 ++ List.replicate (t 7) 7 ++ List.replicate (c 2) 6)
              (List.replicate (c 2) 6 ++ List.replicate z 5) ++
            List.replicate (c 3 - z) 2 := by
          rw [hzip2]
          congr 1
          have h8 : List.replicate z 8 = List.replicate (t 7) 8 ++ List.replicate (z - t 7) 8 := by
            rw [← replicate_add_eq]; congr 1; omega
          rw [h8, List.append_assoc, List.append_assoc, List.append_assoc,
            zipWith_append_eq _ (by simp), zipWith_replicate_replicate, ← List.append_assoc]
        have hz_eq_c2 : z = c 2 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt_c2 | hgt_c2
          · have h4 := ht_zip 4 (by omega) (by omega)
            rw [hzip2_mid] at h4
            have hT_sp : List.replicate (z - t 7) 8 ++ List.replicate (t 7) 7 ++ List.replicate (c 2) 6 =
                (List.replicate (z - t 7) 8 ++ List.replicate (t 7) 7) ++
                (List.replicate (c 2 - z) 6 ++ List.replicate z 6) := by
              rw [← replicate_add_eq]; congr 2; omega
            have hV_sp : List.replicate (c 2) 6 ++ List.replicate z 5 =
                List.replicate z 6 ++ (List.replicate (c 2 - z) 6 ++ List.replicate z 5) := by
              rw [← List.append_assoc, ← replicate_add_eq]; congr 2; omega
            have hmid : List.zipWith (fun a b => a + b - 8)
                (List.replicate (z - t 7) 8 ++ List.replicate (t 7) 7 ++ List.replicate (c 2) 6)
                (List.replicate (c 2) 6 ++ List.replicate z 5) =
                List.zipWith (fun a b => a + b - 8)
                  (List.replicate (z - t 7) 8 ++ List.replicate (t 7) 7)
                  (List.replicate z 6) ++
                (List.replicate (c 2 - z) 4 ++ List.replicate z 3) := by
              rw [hT_sp, hV_sp, zipWith_append_eq _ (by simp; omega),
                zipWith_append_eq _ (by simp),
                zipWith_replicate_replicate, zipWith_replicate_replicate]
            rw [hmid] at h4
            simp only [List.count_append, List.count_replicate, beq_iff_eq] at h4
            norm_num at h4
            omega
          · have h4 := ht_zip 4 (by omega) (by omega)
            rw [hzip2_mid] at h4
            by_cases hsplit : c 2 ≤ z - t 7
            · have hT_sp : List.replicate (z - t 7) 8 ++ List.replicate (t 7) 7 ++ List.replicate (c 2) 6 =
                  List.replicate (c 2) 8 ++ (List.replicate (z - t 7 - c 2) 8 ++
                  (List.replicate (t 7) 7 ++ List.replicate (c 2) 6)) := by
                have h8 : List.replicate (z - t 7) 8 =
                    List.replicate (c 2) 8 ++ List.replicate (z - t 7 - c 2) 8 := by
                  rw [← replicate_add_eq]; congr 1; omega
                rw [h8]; simp only [List.append_assoc]
              have hV_sp : List.replicate (c 2) 6 ++ List.replicate z 5 =
                  List.replicate (c 2) 6 ++ (List.replicate (z - t 7 - c 2) 5 ++
                  (List.replicate (t 7) 5 ++ List.replicate (c 2) 5)) := by
                congr 1; rw [← replicate_add_eq, ← replicate_add_eq]; congr 1; omega
              have hmid : List.zipWith (fun a b => a + b - 8)
                  (List.replicate (z - t 7) 8 ++ List.replicate (t 7) 7 ++ List.replicate (c 2) 6)
                  (List.replicate (c 2) 6 ++ List.replicate z 5) =
                  List.replicate (c 2) 6 ++ (List.replicate (z - t 7 - c 2) 5 ++
                  (List.replicate (t 7) 4 ++ List.replicate (c 2) 3)) := by
                rw [hT_sp, hV_sp, zipWith_append_eq _ (by simp), zipWith_replicate_replicate,
                  zipWith_append_eq _ (by simp), zipWith_replicate_replicate,
                  zipWith_append_eq _ (by simp), zipWith_replicate_replicate,
                  zipWith_replicate_replicate]
              rw [hmid] at h4
              simp only [List.count_append, List.count_replicate, beq_iff_eq] at h4
              norm_num at h4
              omega
            · have hT_sp : List.replicate (z - t 7) 8 ++ List.replicate (t 7) 7 ++ List.replicate (c 2) 6 =
                  List.replicate (z - t 7) 8 ++ (List.replicate (c 2 - (z - t 7)) 7 ++
                  (List.replicate (z - c 2) 7 ++ List.replicate (c 2) 6)) := by
                have h7 : List.replicate (t 7) 7 =
                    List.replicate (c 2 - (z - t 7)) 7 ++ List.replicate (z - c 2) 7 := by
                  rw [← replicate_add_eq]; congr 1; omega
                rw [h7]; simp only [List.append_assoc]
              have hV_sp : List.replicate (c 2) 6 ++ List.replicate z 5 =
                  List.replicate (z - t 7) 6 ++ (List.replicate (c 2 - (z - t 7)) 6 ++
                  (List.replicate (z - c 2) 5 ++ List.replicate (c 2) 5)) := by
                have h6 : List.replicate (c 2) 6 =
                    List.replicate (z - t 7) 6 ++ List.replicate (c 2 - (z - t 7)) 6 := by
                  rw [← replicate_add_eq]; congr 1; omega
                have h5 : List.replicate z 5 =
                    List.replicate (z - c 2) 5 ++ List.replicate (c 2) 5 := by
                  rw [← replicate_add_eq]; congr 1; omega
                rw [h6, h5]; simp only [List.append_assoc]
              have hmid : List.zipWith (fun a b => a + b - 8)
                  (List.replicate (z - t 7) 8 ++ List.replicate (t 7) 7 ++ List.replicate (c 2) 6)
                  (List.replicate (c 2) 6 ++ List.replicate z 5) =
                  List.replicate (z - t 7) 6 ++ (List.replicate (c 2 - (z - t 7)) 5 ++
                  (List.replicate (z - c 2) 4 ++ List.replicate (c 2) 3)) := by
                rw [hT_sp, hV_sp, zipWith_append_eq _ (by simp), zipWith_replicate_replicate,
                  zipWith_append_eq _ (by simp), zipWith_replicate_replicate,
                  zipWith_append_eq _ (by simp), zipWith_replicate_replicate,
                  zipWith_replicate_replicate]
              rw [hmid] at h4
              simp only [List.count_append, List.count_replicate, beq_iff_eq] at h4
              norm_num at h4
              omega
        have hzip2_final : List.zipWith (fun a b => a + b - 8)
            ((List.replicate z 8 ++ V).take V.length) V =
            List.replicate (t 7) 7 ++ List.replicate (c 2 - t 7) 6 ++
            List.replicate (t 7) 5 ++ List.replicate (c 2) 3 ++
            List.replicate (c 3 - c 2) 2 := by
          rw [hzip2_mid, hz_eq_c2]
          have hT_sp : List.replicate (c 2 - t 7) 8 ++ List.replicate (t 7) 7 ++ List.replicate (c 2) 6 =
              List.replicate (c 2 - t 7) 8 ++ (List.replicate (t 7) 7 ++ List.replicate (c 2) 6) := by
            simp [List.append_assoc]
          have hV_sp : List.replicate (c 2) 6 ++ List.replicate (c 2) 5 =
              List.replicate (c 2 - t 7) 6 ++ (List.replicate (t 7) 6 ++ List.replicate (c 2) 5) := by
            rw [← List.append_assoc, ← replicate_add_eq]; congr 2; omega
          have hmid : List.zipWith (fun a b => a + b - 8)
              (List.replicate (c 2 - t 7) 8 ++ List.replicate (t 7) 7 ++ List.replicate (c 2) 6)
              (List.replicate (c 2) 6 ++ List.replicate (c 2) 5) =
              List.replicate (c 2 - t 7) 6 ++ (List.replicate (t 7) 5 ++ List.replicate (c 2) 3) := by
            rw [hT_sp, hV_sp, zipWith_append_eq _ (by simp), zipWith_replicate_replicate,
              zipWith_append_eq _ (by simp), zipWith_replicate_replicate,
              zipWith_replicate_replicate]
          rw [hmid]
          simp [List.append_assoc]
        have ht6_eq : t 6 = c 2 - t 7 := by
          rw [ht_zip 6 (by omega) (by omega), hzip2_final]
          simp [List.count_append, List.count_replicate]
        have ht5_eq : t 5 = t 7 := by
          rw [ht_zip 5 (by omega) (by omega), hzip2_final]
          simp [List.count_append, List.count_replicate]
        have ht3_eq : t 3 = c 2 := by
          rw [ht_zip 3 (by omega) (by omega), hzip2_final]
          simp [List.count_append, List.count_replicate]
        have ht2_eq : t 2 = c 3 - c 2 := by
          rw [ht_zip 2 (by omega) (by omega), hzip2_final]
          simp [List.count_append, List.count_replicate]
        right; left
        refine ⟨t 7, t 6, ht7_pos, by omega, ?_⟩
        intro k hk1 hk8
        change t k = tFam2 (t 7) (t 6) k
        interval_cases k <;> simp [tFam2] <;> omega
  · -- Case C: t 4 >= 1 (d_mid = 4) -> Family 1
    have ht4_pos : 1 ≤ t 4 := by omega
    let P4 : List ℕ :=
      List.replicate (c 0) 8 ++ List.replicate (c 1) 7 ++
      List.replicate (c 2) 6 ++ List.replicate (c 3) 5
    have hU4 : U = P4 ++ List.replicate (t 4) 4 := by
      simp [U, V, P4, List.append_assoc]
    have hz_le_t4 : z ≤ t 4 :=
      shift_bound_of_symm_desc hU4 (by omega) ht4_pos (fun x hx => by
        simp only [P4, List.mem_append, List.mem_replicate] at hx
        rcases hx with ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩ <;> omega)
        hdesc_symm hdel_zero
    have hTop4_pre : (List.replicate z 8 ++ V).take V.length =
        List.replicate z 8 ++ List.replicate (c 1) 7 ++ List.replicate (c 2) 6 ++
        List.replicate (c 3) 5 ++ List.replicate (t 4 - z) 4 := by
      have hV' : V = List.replicate (c 1) 7 ++ List.replicate (c 2) 6 ++
          List.replicate (c 3) 5 ++ List.replicate (t 4 - z) 4 ++ List.replicate z 4 := by
        simp only [V, List.append_assoc]
        congr 1; congr 1; congr 1
        rw [← replicate_add_eq]; congr 1; omega
      have hlen_pre : (List.replicate z 8 ++ List.replicate (c 1) 7 ++
          List.replicate (c 2) 6 ++ List.replicate (c 3) 5 ++
          List.replicate (t 4 - z) 4).length = V.length := by
        simp [V]; omega
      rw [← hlen_pre]
      conv_lhs => rw [hV']
      have hassoc : List.replicate z 8 ++ (List.replicate (c 1) 7 ++ List.replicate (c 2) 6 ++
          List.replicate (c 3) 5 ++ List.replicate (t 4 - z) 4 ++ List.replicate z 4) =
          (List.replicate z 8 ++ List.replicate (c 1) 7 ++ List.replicate (c 2) 6 ++
          List.replicate (c 3) 5 ++ List.replicate (t 4 - z) 4) ++ List.replicate z 4 := by
        simp [List.append_assoc]
      rw [hassoc, List.take_left]
    have hz_eq_t4 : z = t 4 := by
      by_contra hlt_z
      have hV_split : V = (List.replicate (c 1) 7 ++ List.replicate (c 2) 6 ++
          List.replicate (c 3) 5 ++ List.replicate z 4) ++ List.replicate (t 4 - z) 4 := by
        simp only [V, List.append_assoc]
        congr 1; congr 1; congr 1
        rw [← replicate_add_eq]; congr 1; omega
      have h0mem : 0 ∈ p := by
        rw [hp_zip, hTop4_pre, hV_split, zipWith_append_eq _ (by simp; omega),
          zipWith_replicate_replicate]
        apply List.mem_append_right
        apply List.mem_append_right
        rw [List.mem_replicate]
        exact ⟨by omega, rfl⟩
      have := hp18 0 h0mem
      omega
    have hTop4 : (List.replicate z 8 ++ V).take V.length =
        List.replicate (t 4) 8 ++ List.replicate (c 1) 7 ++
        List.replicate (c 2) 6 ++ List.replicate (c 3) 5 := by
      rw [hTop4_pre, hz_eq_t4, Nat.sub_self, List.replicate_zero, List.append_nil]
    have ht7_min : t 7 = min (t 4) (c 1) := by
      rw [ht_zip 7 (by omega) (by omega), hTop4]
      by_cases hle : t 4 ≤ c 1
      · have hT' : List.replicate (t 4) 8 ++ List.replicate (c 1) 7 ++
            List.replicate (c 2) 6 ++ List.replicate (c 3) 5 =
            List.replicate (t 4) 8 ++ (List.replicate (c 1) 7 ++
            (List.replicate (c 2) 6 ++ List.replicate (c 3) 5)) := by simp [List.append_assoc]
        have hV' : V = List.replicate (t 4) 7 ++ (List.replicate (c 1 - t 4) 7 ++
            (List.replicate (c 2) 6 ++ (List.replicate (c 3) 5 ++ List.replicate (t 4) 4))) := by
          simp only [V, List.append_assoc]
          rw [← List.append_assoc (List.replicate (t 4) 7), ← replicate_add_eq]
          congr 2; omega
        rw [hT', hV', zipWith_append_eq _ (by simp), zipWith_replicate_replicate,
          List.count_append, List.count_replicate]
        have hrem : (List.zipWith (fun a b => a + b - 8)
            (List.replicate (c 1) 7 ++ (List.replicate (c 2) 6 ++ List.replicate (c 3) 5))
            (List.replicate (c 1 - t 4) 7 ++ (List.replicate (c 2) 6 ++
              (List.replicate (c 3) 5 ++ List.replicate (t 4) 4)))).count 7 = 0 := by
          apply zipWith_add_sub_eight_count_eq_zero_of_lt (hiA := 7) (hiB := 7)
          · intro x hx; simp only [List.mem_append, List.mem_replicate] at hx
            rcases hx with ⟨_, h⟩ | (⟨_, h⟩ | ⟨_, h⟩) <;> omega
          · intro x hx; simp only [List.mem_append, List.mem_replicate] at hx
            rcases hx with ⟨_, h⟩ | (⟨_, h⟩ | (⟨_, h⟩ | ⟨_, h⟩)) <;> omega
          · omega
        rw [hrem]; simp only [beq_iff_eq]; norm_num; omega
      · have hT' : List.replicate (t 4) 8 ++ List.replicate (c 1) 7 ++
            List.replicate (c 2) 6 ++ List.replicate (c 3) 5 =
            List.replicate (c 1) 8 ++ (List.replicate (t 4 - c 1) 8 ++
            (List.replicate (c 1) 7 ++ (List.replicate (c 2) 6 ++ List.replicate (c 3) 5))) := by
          simp only [List.append_assoc]
          rw [← List.append_assoc (List.replicate (c 1) 8), ← replicate_add_eq]
          congr 2; omega
        have hV' : V = List.replicate (c 1) 7 ++ (List.replicate (c 2) 6 ++
            (List.replicate (c 3) 5 ++ List.replicate (t 4) 4)) := by simp [V, List.append_assoc]
        rw [hT', hV', zipWith_append_eq _ (by simp), zipWith_replicate_replicate,
          List.count_append, List.count_replicate]
        have hrem : (List.zipWith (fun a b => a + b - 8)
            (List.replicate (t 4 - c 1) 8 ++ (List.replicate (c 1) 7 ++
              (List.replicate (c 2) 6 ++ List.replicate (c 3) 5)))
            (List.replicate (c 2) 6 ++ (List.replicate (c 3) 5 ++
              List.replicate (t 4) 4))).count 7 = 0 := by
          apply zipWith_add_sub_eight_count_eq_zero_of_lt (hiA := 8) (hiB := 6)
          · intro x hx; simp only [List.mem_append, List.mem_replicate] at hx
            rcases hx with ⟨_, h⟩ | (⟨_, h⟩ | (⟨_, h⟩ | ⟨_, h⟩)) <;> omega
          · intro x hx; simp only [List.mem_append, List.mem_replicate] at hx
            rcases hx with ⟨_, h⟩ | (⟨_, h⟩ | ⟨_, h⟩) <;> omega
          · omega
        rw [hrem]; simp only [beq_iff_eq]; norm_num; omega
    have ht1_min : t 1 = min (c 3) (t 4) := by
      rw [ht_zip 1 (by omega) (by omega), hTop4]
      by_cases hle : c 3 ≤ t 4
      · have h4V : List.replicate (t 4) 4 =
            List.replicate (t 4 - c 3) 4 ++ List.replicate (c 3) 4 := by
          rw [← replicate_add_eq]; congr 1; omega
        have hV' : V = (List.replicate (c 1) 7 ++ List.replicate (c 2) 6 ++
            List.replicate (c 3) 5 ++ List.replicate (t 4 - c 3) 4) ++ List.replicate (c 3) 4 := by
          simp [V, h4V, List.append_assoc]
        rw [hV', zipWith_append_eq _ (by simp; omega), zipWith_replicate_replicate,
          List.count_append, List.count_replicate]
        have hrem : (List.zipWith (fun a b => a + b - 8)
            (List.replicate (t 4) 8 ++ List.replicate (c 1) 7 ++ List.replicate (c 2) 6)
            (List.replicate (c 1) 7 ++ List.replicate (c 2) 6 ++ List.replicate (c 3) 5 ++
              List.replicate (t 4 - c 3) 4)).count 1 = 0 := by
          apply zipWith_add_sub_eight_count_eq_zero_of_gt (loA := 6) (loB := 4)
          · intro x hx; simp only [List.mem_append, List.mem_replicate] at hx
            rcases hx with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> omega
          · intro x hx; simp only [List.mem_append, List.mem_replicate] at hx
            rcases hx with ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩ <;> omega
          · omega
        rw [hrem]; simp only [beq_iff_eq]; norm_num; omega
      · have h5T : List.replicate (c 3) 5 =
            List.replicate (c 3 - t 4) 5 ++ List.replicate (t 4) 5 := by
          rw [← replicate_add_eq]; congr 1; omega
        have hT' : List.replicate (t 4) 8 ++ List.replicate (c 1) 7 ++
            List.replicate (c 2) 6 ++ List.replicate (c 3) 5 =
            (List.replicate (t 4) 8 ++ List.replicate (c 1) 7 ++ List.replicate (c 2) 6 ++
              List.replicate (c 3 - t 4) 5) ++ List.replicate (t 4) 5 := by
          rw [h5T]; simp [List.append_assoc]
        rw [hT']
        have hV' : V = (List.replicate (c 1) 7 ++ List.replicate (c 2) 6 ++
            List.replicate (c 3) 5) ++ List.replicate (t 4) 4 := by
          simp [V]
        rw [hV', zipWith_append_eq _ (by simp; omega), zipWith_replicate_replicate,
          List.count_append, List.count_replicate]
        have hrem : (List.zipWith (fun a b => a + b - 8)
            (List.replicate (t 4) 8 ++ List.replicate (c 1) 7 ++ List.replicate (c 2) 6 ++
              List.replicate (c 3 - t 4) 5)
            (List.replicate (c 1) 7 ++ List.replicate (c 2) 6 ++
              List.replicate (c 3) 5)).count 1 = 0 := by
          apply zipWith_add_sub_eight_count_eq_zero_of_gt (loA := 5) (loB := 5)
          · intro x hx; simp only [List.mem_append, List.mem_replicate] at hx
            rcases hx with ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩ <;> omega
          · intro x hx; simp only [List.mem_append, List.mem_replicate] at hx
            rcases hx with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> omega
          · omega
        rw [hrem]; simp only [beq_iff_eq]; norm_num; omega
    -- Step 1: Prove t 7 = t 4
    have ht7_eq_t4 : t 7 = t 4 := by
      by_contra hne
      have hlt7 : t 7 < t 4 := by omega
      have hc1_eq : c 1 = t 7 := by omega
      have ht1_0 : t 1 = 0 := by omega
      have hc3_0 : c 3 = 0 := by omega
      have ht3_0 : t 3 = 0 := by omega
      have ht5_0 : t 5 = 0 := by omega
      have hc1_0 : c 1 = 0 := by
        by_contra hc1_ne
        have hc1_pos : 1 ≤ c 1 := by omega
        have hlt_len : t 4 < (List.zipWith (fun a b => a + b - 8)
            ((List.replicate z 8 ++ V).take V.length) V).length := by
          rw [List.length_zipWith, hTop4]; simp [V]; omega
        set d := (List.zipWith (fun a b => a + b - 8)
            ((List.replicate z 8 ++ V).take V.length) V)[t 4]'hlt_len
        have hd_mem : d ∈ List.zipWith (fun a b => a + b - 8)
            ((List.replicate z 8 ++ V).take V.length) V := List.getElem_mem hlt_len
        have hT_elem : ((List.replicate z 8 ++ V).take V.length)[t 4]'(by rw [hTop4]; simp; omega) = 7 := by
          simp only [hTop4, List.append_assoc]
          rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp; omega)]
          simp
        have hV_elem : V[t 4]'(by simp [V]; omega) = 6 ∨ V[t 4]'(by simp [V]; omega) = 4 := by
          have hmem : V[t 4]'(by simp [V]; omega) ∈
              List.replicate (c 2) 6 ++ List.replicate (t 4) 4 := by
            have hEq : V[t 4]'(by simp [V]; omega) =
                (List.replicate (c 2) 6 ++ List.replicate (t 4) 4)[t 4 - c 1]'(by simp; omega) := by
              simp only [V, hc3_0, List.replicate_zero, List.append_assoc]
              rw [List.getElem_append_right (by simp; omega)]
              simp
            rw [hEq]
            exact List.getElem_mem (by simp; omega)
          simp only [List.mem_append, List.mem_replicate] at hmem
          rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
        have hd_val : d = 5 ∨ d = 3 := by
          have hd_def : d = ((List.replicate z 8 ++ V).take V.length)[t 4]'(by rw [hTop4]; simp; omega) +
              V[t 4]'(by simp [V]; omega) - 8 := by
            simp [d]
          rw [hd_def, hT_elem]
          rcases hV_elem with h6 | h4 <;> omega
        rcases hd_val with h5 | h3
        · have hpos : 1 ≤ t 5 := by
            rw [ht_zip 5 (by omega) (by omega), ← h5]
            exact List.count_pos_iff.mpr hd_mem
          omega
        · have hpos : 1 ≤ t 3 := by
            rw [ht_zip 3 (by omega) (by omega), ← h3]
            exact List.count_pos_iff.mpr hd_mem
          omega
      have ht7_0 : t 7 = 0 := by omega
      by_cases hle : c 2 ≤ t 4
      · have hzip4 : List.zipWith (fun a b => a + b - 8)
            ((List.replicate z 8 ++ V).take V.length) V =
            List.replicate (c 2) 6 ++ List.replicate (t 4 - c 2) 4 ++
            List.replicate (c 2) 2 := by
          rw [hTop4]
          simp only [V, hc1_0, hc3_0, List.replicate_zero, List.nil_append, List.append_nil]
          exact zipWith_two_blocks_ge _ hle
        have ht4_eq : t 4 = t 4 - c 2 := by
          have h := ht_zip 4 (by omega) (by omega)
          rw [hzip4] at h
          simp only [List.count_append, List.count_replicate, beq_iff_eq] at h
          norm_num at h
          omega
        have hc2_0 : c 2 = 0 := by omega
        have ht2_0 : t 2 = 0 := by omega
        have ht6_0 : t 6 = 0 := by omega
        have hL4 : L = 4 := by
          have hLle4 : L ≤ 4 := by omega
          interval_cases L <;> omega
        have hM5 : M = 5 := by omega
        rw [hM5] at htM; omega
      · have hzip4 : List.zipWith (fun a b => a + b - 8)
            ((List.replicate z 8 ++ V).take V.length) V =
            List.replicate (t 4) 6 ++ List.replicate (c 2 - t 4) 4 ++
            List.replicate (t 4) 2 := by
          rw [hTop4]
          simp only [V, hc1_0, hc3_0, List.replicate_zero, List.nil_append, List.append_nil]
          exact zipWith_two_blocks_le _ (by omega)
        have ht2_eq : t 2 = t 4 := by
          have h := ht_zip 2 (by omega) (by omega)
          rw [hzip4] at h
          simp only [List.count_append, List.count_replicate, beq_iff_eq] at h
          norm_num at h
          omega
        have hL2 : L = 2 := by
          have : L ≤ 2 := by
            by_contra hgt
            have := ht_zero_lo 2 (by omega) (by omega)
            omega
          interval_cases L <;> omega
        have hM7 : M = 7 := by omega
        rw [hM7] at htM; omega
    -- Step 2: Prove t 1 = t 4
    have ht1_eq_t4 : t 1 = t 4 := by
      by_contra hne
      have hlt1 : t 1 < t 4 := by omega
      have hc3_eq : c 3 = t 1 := by omega
      have hc1_eq : c 1 = t 1 + t 4 := by omega
      have hzip_peel : List.zipWith (fun a b => a + b - 8)
          ((List.replicate z 8 ++ V).take V.length) V =
          List.replicate (t 4) 7 ++ List.replicate (t 1) 6 ++
          List.zipWith (fun a b => a + b - 8)
            (List.replicate (t 4) 7 ++ List.replicate (c 2) 6)
            (List.replicate (c 2) 6 ++ List.replicate (t 1) 5 ++ List.replicate (t 4 - t 1) 4) ++
          List.replicate (t 1) 1 := by
        rw [hTop4]
        have hT_re : List.replicate (t 4) 8 ++ List.replicate (c 1) 7 ++
            List.replicate (c 2) 6 ++ List.replicate (c 3) 5 =
            List.replicate (t 4) 8 ++ (List.replicate (t 1) 7 ++
            ((List.replicate (t 4) 7 ++ List.replicate (c 2) 6) ++ List.replicate (t 1) 5)) := by
          rw [hc1_eq, hc3_eq, replicate_add_eq]; simp only [List.append_assoc]
        have hV_re : V =
            List.replicate (t 4) 7 ++ (List.replicate (t 1) 7 ++
            ((List.replicate (c 2) 6 ++ List.replicate (t 1) 5 ++
              List.replicate (t 4 - t 1) 4) ++ List.replicate (t 1) 4)) := by
          have h7V : List.replicate (c 1) 7 = List.replicate (t 4) 7 ++ List.replicate (t 1) 7 := by
            rw [← replicate_add_eq]; congr 1; omega
          have h4V : List.replicate (t 4) 4 = List.replicate (t 4 - t 1) 4 ++ List.replicate (t 1) 4 := by
            rw [← replicate_add_eq]; congr 1; omega
          simp only [V, h7V, hc3_eq, h4V, List.append_assoc]
        rw [hT_re, hV_re, zipWith_append_eq _ (by simp), zipWith_replicate_replicate,
          zipWith_append_eq _ (by simp), zipWith_replicate_replicate,
          zipWith_append_eq _ (by simp; omega), zipWith_replicate_replicate]
        simp only [List.append_assoc]
      by_cases hc2_ge : t 4 ≤ c 2
      · have h5cnt := ht_zip 5 (by omega) (by omega)
        have hV6 : List.replicate (c 2) 6 ++ List.replicate (t 1) 5 ++ List.replicate (t 4 - t 1) 4 =
            List.replicate (t 4) 6 ++ (List.replicate (c 2 - t 4) 6 ++
            (List.replicate (t 1) 5 ++ List.replicate (t 4 - t 1) 4)) := by
          have h6 : List.replicate (c 2) 6 = List.replicate (t 4) 6 ++ List.replicate (c 2 - t 4) 6 := by
            rw [← replicate_add_eq]; congr 1; omega
          rw [h6]; simp only [List.append_assoc]
        rw [hzip_peel, hV6, zipWith_append_eq _ (by simp), zipWith_replicate_replicate] at h5cnt
        simp only [List.count_append, List.count_replicate, beq_iff_eq] at h5cnt
        norm_num at h5cnt
        omega
      · have h4cnt := ht_zip 4 (by omega) (by omega)
        have hT7 : List.replicate (t 4) 7 ++ List.replicate (c 2) 6 =
            List.replicate (c 2) 7 ++ (List.replicate (t 4 - c 2) 7 ++ List.replicate (c 2) 6) := by
          rw [← List.append_assoc, ← replicate_add_eq]; congr 2; omega
        have hV6 : List.replicate (c 2) 6 ++ List.replicate (t 1) 5 ++ List.replicate (t 4 - t 1) 4 =
            List.replicate (c 2) 6 ++ (List.replicate (t 1) 5 ++ List.replicate (t 4 - t 1) 4) := by
          simp only [List.append_assoc]
        rw [hzip_peel, hT7, hV6, zipWith_append_eq _ (by simp), zipWith_replicate_replicate] at h4cnt
        simp only [List.count_append, List.count_replicate, beq_iff_eq] at h4cnt
        norm_num at h4cnt
        have hle_t1 : (List.zipWith (fun a b => a + b - 8)
            (List.replicate (t 4 - c 2) 7 ++ List.replicate (c 2) 6)
            (List.replicate (t 1) 5 ++ List.replicate (t 4 - t 1) 4)).count 4 ≤ t 1 := by
          by_cases h1 : t 4 - c 2 ≤ t 1
          · have h5V' : List.replicate (t 1) 5 =
                List.replicate (t 4 - c 2) 5 ++ List.replicate (t 1 - (t 4 - c 2)) 5 := by
              rw [← replicate_add_eq]; congr 1; omega
            rw [h5V', List.append_assoc, zipWith_append_eq _ (by simp),
              zipWith_replicate_replicate, List.count_append, List.count_replicate]
            have hrem0 : (List.zipWith (fun a b => a + b - 8) (List.replicate (c 2) 6)
                (List.replicate (t 1 - (t 4 - c 2)) 5 ++ List.replicate (t 4 - t 1) 4)).count 4 = 0 := by
              apply zipWith_add_sub_eight_count_eq_zero_of_lt (hiA := 6) (hiB := 5)
              · intro x hx; simp only [List.mem_replicate] at hx; omega
              · intro x hx; simp only [List.mem_append, List.mem_replicate] at hx
                rcases hx with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
              · omega
            rw [hrem0]; simp only [beq_iff_eq]; norm_num; omega
          · have h7T'' : List.replicate (t 4 - c 2) 7 =
                List.replicate (t 1) 7 ++ List.replicate (t 4 - c 2 - t 1) 7 := by
              rw [← replicate_add_eq]; congr 1; omega
            rw [h7T'', List.append_assoc, zipWith_append_eq _ (by simp),
              zipWith_replicate_replicate, List.count_append, List.count_replicate]
            have hrem0 : (List.zipWith (fun a b => a + b - 8)
                (List.replicate (t 4 - c 2 - t 1) 7 ++ List.replicate (c 2) 6)
                (List.replicate (t 4 - t 1) 4)).count 4 = 0 := by
              apply zipWith_add_sub_eight_count_eq_zero_of_lt (hiA := 7) (hiB := 4)
              · intro x hx; simp only [List.mem_append, List.mem_replicate] at hx
                rcases hx with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
              · intro x hx; simp only [List.mem_replicate] at hx; omega
              · omega
            rw [hrem0]; simp only [beq_iff_eq]; norm_num
        omega
    -- Step 3: Now t 1 = t 4 = t 7 (= a >= 1)! Peel and finish Family 1!
    set a := t 4
    have hc1_2a : c 1 = 2 * a := by omega
    have hc3_ge_a : a ≤ c 3 := by omega
    have hzip_peel2 : List.zipWith (fun a' b' => a' + b' - 8)
        ((List.replicate z 8 ++ V).take V.length) V =
        List.replicate a 7 ++ List.replicate a 6 ++
        List.zipWith (fun a' b' => a' + b' - 8)
          (List.replicate a 7 ++ List.replicate (c 2) 6)
          (List.replicate (c 2) 6 ++ List.replicate a 5) ++
        List.replicate (c 3 - a) 2 ++ List.replicate a 1 := by
      rw [hTop4]
      have h7T : List.replicate (c 1) 7 = List.replicate a 7 ++ List.replicate a 7 := by
        rw [← replicate_add_eq]; congr 1; omega
      have h5T : List.replicate (c 3) 5 = List.replicate (c 3 - a) 5 ++ List.replicate a 5 := by
        rw [← replicate_add_eq]; congr 1; omega
      have h5V : List.replicate (c 3) 5 = List.replicate a 5 ++ List.replicate (c 3 - a) 5 := by
        rw [← replicate_add_eq]; congr 1; omega
      have hT_re : List.replicate a 8 ++ List.replicate (c 1) 7 ++
          List.replicate (c 2) 6 ++ List.replicate (c 3) 5 =
          List.replicate a 8 ++ (List.replicate a 7 ++
          (((List.replicate a 7 ++ List.replicate (c 2) 6) ++
            List.replicate (c 3 - a) 5) ++ List.replicate a 5)) := by
        rw [h7T, h5T]; simp only [List.append_assoc]
      have hV_re : V =
          List.replicate a 7 ++ (List.replicate a 7 ++
          (((List.replicate (c 2) 6 ++ List.replicate a 5) ++
            List.replicate (c 3 - a) 5) ++ List.replicate a 4)) := by
        change List.replicate (c 1) 7 ++ List.replicate (c 2) 6 ++
          List.replicate (c 3) 5 ++ List.replicate a 4 = _
        rw [h7T, h5V]; simp only [List.append_assoc]
      rw [hT_re, hV_re, zipWith_append_eq _ (by simp), zipWith_replicate_replicate,
        zipWith_append_eq _ (by simp), zipWith_replicate_replicate,
        zipWith_append_eq _ (by simp; omega), zipWith_replicate_replicate,
        zipWith_append_eq _ (by simp; omega), zipWith_replicate_replicate]
      simp only [List.append_assoc]
    have ha_le_c2 : a ≤ c 2 := by
      by_contra hlt_c2
      have hmid : List.zipWith (fun a' b' => a' + b' - 8)
          (List.replicate a 7 ++ List.replicate (c 2) 6)
          (List.replicate (c 2) 6 ++ List.replicate a 5) =
          List.replicate (c 2) 5 ++ List.replicate (a - c 2) 4 ++ List.replicate (c 2) 3 :=
        zipWith_two_blocks_ge _ (by omega)
      have h4 := ht_zip 4 (by omega) (by omega)
      have h6 := ht_zip 6 (by omega) (by omega)
      rw [hzip_peel2, hmid] at h4 h6
      simp only [List.count_append, List.count_replicate, beq_iff_eq] at h4 h6
      norm_num at h4 h6
      omega
    have hmid : List.zipWith (fun a' b' => a' + b' - 8)
        (List.replicate a 7 ++ List.replicate (c 2) 6)
        (List.replicate (c 2) 6 ++ List.replicate a 5) =
        List.replicate a 5 ++ List.replicate (c 2 - a) 4 ++ List.replicate a 3 :=
      zipWith_two_blocks_le _ ha_le_c2
    have ht6_eq : t 6 = a := by
      have h := ht_zip 6 (by omega) (by omega)
      rw [hzip_peel2, hmid] at h
      simp only [List.count_append, List.count_replicate, beq_iff_eq] at h; norm_num at h; omega
    have ht5_eq : t 5 = a := by
      have h := ht_zip 5 (by omega) (by omega)
      rw [hzip_peel2, hmid] at h
      simp only [List.count_append, List.count_replicate, beq_iff_eq] at h; norm_num at h; omega
    have ht4_eq : t 4 = c 2 - a := by
      have h := ht_zip 4 (by omega) (by omega)
      rw [hzip_peel2, hmid] at h
      simp only [List.count_append, List.count_replicate, beq_iff_eq] at h; norm_num at h; omega
    have ht3_eq : t 3 = a := by
      have h := ht_zip 3 (by omega) (by omega)
      rw [hzip_peel2, hmid] at h
      simp only [List.count_append, List.count_replicate, beq_iff_eq] at h; norm_num at h; omega
    have ht2_eq : t 2 = c 3 - a := by
      have h := ht_zip 2 (by omega) (by omega)
      rw [hzip_peel2, hmid] at h
      simp only [List.count_append, List.count_replicate, beq_iff_eq] at h; norm_num at h; omega
    have hL1 : L = 1 := by
      by_contra hne1
      have := ht_zero_lo 1 (by omega) (by omega)
      omega
    have hM8 : M = 8 := by omega
    have ht8_pos : 1 ≤ t 8 := by rw [← hM8]; exact htM
    left
    refine ⟨a, t 8, ht4_pos, ht8_pos, hz_eq_t4, ?_⟩
    intro k hk1 hk8
    change t k = tFam1 a (t 8) k
    interval_cases k <;> simp [tFam1] <;> omega

/-! ### Section 5: Bijection between n-digit fixed points and the three parameter families -/

private def mkFam1 (p : ℕ × ℕ) : ℕ :=
  Nat.ofDigits 9 (kapDigits (posFromCounts (tFam1 p.1 p.2)) p.1)

private def mkFam2 (p : ℕ × ℕ) : ℕ :=
  Nat.ofDigits 9 (kapDigits (posFromCounts (tFam2 p.1 p.2)) (p.1 + p.2))

private def mkFam3 (p : ℕ × ℕ) : ℕ :=
  Nat.ofDigits 9 (kapDigits (posFromCounts (tFam3 p.1 p.2)) (p.1 + p.2))

private def S1 (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
    (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ 15 * p.1 + 2 * p.2 = n)

private def S2 (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
    (fun p => 1 ≤ p.1 ∧ 9 * p.1 + 5 * p.2 = n)

private def S3 (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
    (fun p => 1 ≤ p.1 ∧ 5 * p.1 + 3 * p.2 = n)

private lemma fixed_point_sound_generic (t : ℕ → ℕ) (z n : ℕ)
    (hp2 : 2 ≤ (posFromCounts t).length)
    (hn : 2 * (posFromCounts t).length + z = n)
    (hdel : deltas (descFromCounts (fun v => (kapDigits (posFromCounts t) z).count v)) =
      posFromCounts t ++ List.replicate (z / 2) 0) :
    let x := Nat.ofDigits 9 (kapDigits (posFromCounts t) z)
    9 ^ (n - 1) ≤ x ∧ x < 9 ^ n ∧ kap x = x ∧
    (∀ k, 1 ≤ k → k ≤ 8 → (deltas ((Nat.digits 9 x).insertionSort (· ≥ ·))).count k = t k) := by
  set p := posFromCounts t
  set L := kapDigits p z
  set x := Nat.ofDigits 9 L
  have hp_ne : p ≠ [] := by intro h; simp [h] at hp2
  have hp18 : ∀ d ∈ p, 1 ≤ d ∧ d ≤ 8 := mem_posFromCounts t
  have hL_len : L.length = n := by rw [length_kapDigits p hp_ne z, hn]
  have hL_ne : L ≠ [] := by rw [← List.length_pos_iff, hL_len]; omega
  have hL_lt : ∀ d ∈ L, d < 9 := kapDigits_lt_nine p hp18 z
  have hL_last : L.getLast hL_ne ≠ 0 := kapDigits_getLast_ne_zero p hp2 hp18 z
  have hx_ge : 9 ^ (n - 1) ≤ x := by
    rw [← hL_len]; exact ofDigits_ge_pow_of_getLast_ne_zero L hL_ne hL_last
  have hx_lt : x < 9 ^ n := by
    rw [← hL_len]; exact Nat.ofDigits_lt_base_pow_length (by norm_num) hL_lt
  have hdig : Nat.digits 9 x = L :=
    Nat.digits_ofDigits 9 (by norm_num) L hL_lt (fun h => by convert hL_last)
  have hdesc : (Nat.digits 9 x).insertionSort (· ≥ ·) =
      descFromCounts (fun v => L.count v) := by
    rw [hdig]
    apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h2 h1)
      (List.pairwise_insertionSort (· ≥ ·) L) (pairwise_descFromCounts _)
    rw [List.perm_iff_count]
    intro v
    rw [(List.perm_insertionSort (· ≥ ·) L).count_eq v, count_descFromCounts]
    by_cases hv : v ≤ 8
    · simp [hv]
    · simp only [hv, ↓reduceIte]
      rw [List.count_eq_zero]
      intro hmem; have := hL_lt v hmem; omega
  have hkap_eq : kap x = x := by
    rw [kap_eq_diffVal, hdesc, hdel, hdig, hL_len, diffVal_append_replicate_zero, ← hn]
    exact (ofDigits_kapDigits p hp_ne hp18 z).symm
  refine ⟨hx_ge, hx_lt, hkap_eq, ?_⟩
  intro k hk1 hk8
  rw [hdesc, hdel, List.count_append, count_posFromCounts, List.count_replicate]
  have hkne0 : ¬ (0 = k) := by omega
  simp [hk1, hk8, hkne0]

private lemma count_kapDigits_symm (t : ℕ → ℕ) (z : ℕ)
    (hp_ne : posFromCounts t ≠ [])
    (hL9 : (posFromCounts t).getLast hp_ne + (posFromCounts t).head hp_ne = 9) (v : ℕ) :
    (kapDigits (posFromCounts t) z).count v =
      (if 1 ≤ v ∧ v ≤ 8 then t v else 0) +
      (if v ≤ 7 then (if 1 ≤ 8 - v ∧ 8 - v ≤ 8 then t (8 - v) else 0) else 0) +
      (if v = 8 then z else 0) := by
  have h := count_kapDigits (posFromCounts t) hp_ne z v (mem_posFromCounts t)
  rw [count_map_eight_sub _ (mem_posFromCounts t) v, count_posFromCounts, count_posFromCounts] at h
  have h1 : (posFromCounts t).getLast hp_ne - 1 = 8 - (posFromCounts t).head hp_ne := by
    have := mem_posFromCounts t _ (List.getLast_mem hp_ne)
    have := mem_posFromCounts t _ (List.head_mem hp_ne)
    omega
  have h2 : 9 - (posFromCounts t).head hp_ne = (posFromCounts t).getLast hp_ne := by
    have := mem_posFromCounts t _ (List.getLast_mem hp_ne)
    have := mem_posFromCounts t _ (List.head_mem hp_ne)
    omega
  rw [h1, h2] at h
  omega

private lemma sound_fam1 {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 15 * a + 2 * b = n) :
    let x := mkFam1 (a, b)
    9 ^ (n - 1) ≤ x ∧ x < 9 ^ n ∧ kap x = x ∧
    (∀ k, 1 ≤ k → k ≤ 8 →
      (deltas ((Nat.digits 9 x).insertionSort (· ≥ ·))).count k = tFam1 a b k) := by
  set p := posFromCounts (tFam1 a b)
  have hp_exp : p = List.replicate b 8 ++ List.replicate a 7 ++ List.replicate a 6 ++
      List.replicate a 5 ++ List.replicate a 4 ++ List.replicate a 3 ++
      List.replicate a 2 ++ List.replicate a 1 := by
    simp [p, posFromCounts, tFam1]
  have hp_len : p.length = 7 * a + b := by rw [hp_exp]; simp; omega
  have hp2 : 2 ≤ p.length := by omega
  have hp_ne : p ≠ [] := by intro h; simp [h] at hp2
  have hhead : p.head hp_ne = 8 := by
    have hcons : p = 8 :: (List.replicate (b - 1) 8 ++ List.replicate a 7 ++ List.replicate a 6 ++
        List.replicate a 5 ++ List.replicate a 4 ++ List.replicate a 3 ++
        List.replicate a 2 ++ List.replicate a 1) := by
      rw [hp_exp]
      have hb' : b = (b - 1) + 1 := by omega
      conv_lhs => rw [hb', List.replicate_succ]
      simp [List.cons_append]
    rw [head_eq_of_eq hcons]; rfl
  have hlast : p.getLast hp_ne = 1 := by
    have hsnoc : p = (List.replicate b 8 ++ List.replicate a 7 ++ List.replicate a 6 ++
        List.replicate a 5 ++ List.replicate a 4 ++ List.replicate a 3 ++
        List.replicate a 2 ++ List.replicate (a - 1) 1) ++ [1] := by
      rw [hp_exp]
      have ha' : a = (a - 1) + 1 := by omega
      conv_lhs => arg 2; rw [ha', List.replicate_succ']
      simp [List.append_assoc]
    rw [getLast_eq_of_eq hsnoc, List.getLast_append_of_ne_nil _ (by simp)]
    rfl
  have hcnt : ∀ v, (kapDigits p a).count v =
      if v = 8 then b + a else if v = 0 then b else if 1 ≤ v ∧ v ≤ 7 then 2 * a else 0 := by
    intro v
    rw [count_kapDigits_symm (tFam1 a b) a hp_ne (by rw [hlast, hhead])]
    by_cases hv : v ≤ 8
    · interval_cases v <;> simp [tFam1] <;> omega
    · split_ifs <;> omega
  apply fixed_point_sound_generic (tFam1 a b) a n hp2 (by change 2 * p.length + a = n; omega)
  let A : List ℕ :=
    List.replicate b 8 ++ List.replicate a 8 ++ List.replicate a 7 ++ List.replicate a 7 ++
    List.replicate a 6 ++ List.replicate a 6 ++ List.replicate a 5 ++ List.replicate a 5
  let B : List ℕ :=
    List.replicate b 0 ++ List.replicate a 1 ++ List.replicate a 1 ++ List.replicate a 2 ++
    List.replicate a 2 ++ List.replicate a 3 ++ List.replicate a 3 ++ List.replicate a 4
  let C : List ℕ := List.replicate a 4
  have hdesc_eq : descFromCounts (fun v => (kapDigits p a).count v) = A ++ C ++ B.reverse := by
    unfold descFromCounts
    simp only [hcnt]
    norm_num
    have h2a : 2 * a = a + a := by omega
    rw [h2a]
    simp only [replicate_add_eq]
    simp only [A, B, C, List.reverse_append, List.reverse_replicate, List.append_assoc]
  rw [hdesc_eq, deltas_eq_zipWith_half A B C (by simp [A, B]; omega)
    (fun x hx y hy => by simp [C] at hx hy; omega)]
  have hzip : List.zipWith (· - ·) A B = p := by
    rw [hp_exp]
    simp only [A, B, List.append_assoc]
    repeat (first
      | (rw [zipWith_append_eq _ (by simp)])
      | rw [zipWith_replicate_replicate])
  rw [hzip]
  simp only [C, List.length_replicate]
  rfl

private lemma sound_fam2 {a b n : ℕ} (ha : 1 ≤ a) (hn : 9 * a + 5 * b = n) :
    let x := mkFam2 (a, b)
    9 ^ (n - 1) ≤ x ∧ x < 9 ^ n ∧ kap x = x ∧
    (∀ k, 1 ≤ k → k ≤ 8 →
      (deltas ((Nat.digits 9 x).insertionSort (· ≥ ·))).count k = tFam2 a b k) := by
  set p := posFromCounts (tFam2 a b)
  have hp_exp : p = List.replicate a 7 ++ List.replicate b 6 ++ List.replicate a 5 ++
      List.replicate (a + b) 3 ++ List.replicate a 2 := by
    simp [p, posFromCounts, tFam2]
  have hp_len : p.length = 4 * a + 2 * b := by rw [hp_exp]; simp; omega
  have hp2 : 2 ≤ p.length := by omega
  have hp_ne : p ≠ [] := by intro h; simp [h] at hp2
  have hhead : p.head hp_ne = 7 := by
    have hcons : p = 7 :: (List.replicate (a - 1) 7 ++ List.replicate b 6 ++ List.replicate a 5 ++
        List.replicate (a + b) 3 ++ List.replicate a 2) := by
      rw [hp_exp]
      have ha' : List.replicate a 7 = 7 :: List.replicate (a - 1) 7 := by
        have h : a = (a - 1) + 1 := by omega
        conv_lhs => rw [h, List.replicate_succ]
      rw [ha']
      simp only [List.cons_append]
    rw [head_eq_of_eq hcons]; rfl
  have hlast : p.getLast hp_ne = 2 := by
    have hsnoc : p = (List.replicate a 7 ++ List.replicate b 6 ++ List.replicate a 5 ++
        List.replicate (a + b) 3 ++ List.replicate (a - 1) 2) ++ [2] := by
      rw [hp_exp]
      have ha' : List.replicate a 2 = List.replicate (a - 1) 2 ++ [2] := by
        have h : a = (a - 1) + 1 := by omega
        conv_lhs => rw [h, List.replicate_succ']
      rw [ha']
      simp only [List.append_assoc]
    rw [getLast_eq_of_eq hsnoc, List.getLast_append_of_ne_nil _ (by simp)]
    rfl
  have hcnt : ∀ v, (kapDigits p (a + b)).count v =
      if v = 8 ∨ v = 6 ∨ v = 2 then a + b else
      if v = 7 ∨ v = 1 then a else
      if v = 5 ∨ v = 3 then 2 * a + b else 0 := by
    intro v
    rw [count_kapDigits_symm (tFam2 a b) (a + b) hp_ne (by rw [hlast, hhead])]
    by_cases hv : v ≤ 8
    · interval_cases v <;> simp [tFam2] <;> omega
    · split_ifs <;> omega
  apply fixed_point_sound_generic (tFam2 a b) (a + b) n hp2
    (by change 2 * p.length + (a + b) = n; omega)
  let A : List ℕ :=
    List.replicate a 8 ++ List.replicate b 8 ++ List.replicate a 7 ++
    List.replicate (a + b) 6 ++ List.replicate a 5
  let B : List ℕ :=
    List.replicate a 1 ++ List.replicate b 2 ++ List.replicate a 2 ++
    List.replicate (a + b) 3 ++ List.replicate a 3
  let C : List ℕ := List.replicate (a + b) 5
  have hdesc_eq : descFromCounts (fun v => (kapDigits p (a + b)).count v) = A ++ C ++ B.reverse := by
    unfold descFromCounts
    simp only [hcnt]
    norm_num
    have h8s : List.replicate (a + b) 8 = List.replicate a 8 ++ List.replicate b 8 :=
      replicate_add_eq a b 8
    have h5s : List.replicate (2 * a + b) 5 = List.replicate a 5 ++ List.replicate (a + b) 5 := by
      rw [← replicate_add_eq]; congr 1; omega
    have h3s : List.replicate (2 * a + b) 3 = List.replicate a 3 ++ List.replicate (a + b) 3 := by
      rw [← replicate_add_eq]; congr 1; omega
    have h2s : List.replicate (a + b) 2 = List.replicate a 2 ++ List.replicate b 2 :=
      replicate_add_eq a b 2
    rw [h8s, h5s, h3s, h2s]
    simp only [A, B, C, List.reverse_append, List.reverse_replicate, List.append_assoc]
  rw [hdesc_eq, deltas_eq_zipWith_half A B C (by simp [A, B]; omega)
    (fun x hx y hy => by simp [C] at hx hy; omega)]
  have hzip : List.zipWith (· - ·) A B = p := by
    rw [hp_exp]
    simp only [A, B, List.append_assoc]
    repeat (first
      | (rw [zipWith_append_eq _ (by simp)])
      | rw [zipWith_replicate_replicate])
  rw [hzip]
  simp only [C, List.length_replicate]
  rfl

private lemma sound_fam3 {a b n : ℕ} (ha : 1 ≤ a) (hn : 5 * a + 3 * b = n) :
    let x := mkFam3 (a, b)
    9 ^ (n - 1) ≤ x ∧ x < 9 ^ n ∧ kap x = x ∧
    (∀ k, 1 ≤ k → k ≤ 8 →
      (deltas ((Nat.digits 9 x).insertionSort (· ≥ ·))).count k = tFam3 a b k) := by
  set p := posFromCounts (tFam3 a b)
  have hp_exp : p = List.replicate a 6 ++ List.replicate b 5 ++ List.replicate a 3 := by
    simp [p, posFromCounts, tFam3]
  have hp_len : p.length = 2 * a + b := by rw [hp_exp]; simp; omega
  have hp2 : 2 ≤ p.length := by omega
  have hp_ne : p ≠ [] := by intro h; simp [h] at hp2
  have hhead : p.head hp_ne = 6 := by
    have hcons : p = 6 :: (List.replicate (a - 1) 6 ++ List.replicate b 5 ++ List.replicate a 3) := by
      rw [hp_exp]
      have ha' : List.replicate a 6 = 6 :: List.replicate (a - 1) 6 := by
        have h : a = (a - 1) + 1 := by omega
        conv_lhs => rw [h, List.replicate_succ]
      rw [ha']
      simp only [List.cons_append]
    rw [head_eq_of_eq hcons]; rfl
  have hlast : p.getLast hp_ne = 3 := by
    have hsnoc : p = (List.replicate a 6 ++ List.replicate b 5 ++ List.replicate (a - 1) 3) ++ [3] := by
      rw [hp_exp]
      have ha' : List.replicate a 3 = List.replicate (a - 1) 3 ++ [3] := by
        have h : a = (a - 1) + 1 := by omega
        conv_lhs => rw [h, List.replicate_succ']
      rw [ha']
      simp only [List.append_assoc]
    rw [getLast_eq_of_eq hsnoc, List.getLast_append_of_ne_nil _ (by simp)]
    rfl
  have hcnt : ∀ v, (kapDigits p (a + b)).count v =
      if v = 8 ∨ v = 5 ∨ v = 3 then a + b else if v = 6 ∨ v = 2 then a else 0 := by
    intro v
    rw [count_kapDigits_symm (tFam3 a b) (a + b) hp_ne (by rw [hlast, hhead])]
    by_cases hv : v ≤ 8
    · interval_cases v <;> simp [tFam3, Nat.add_comm]
    · split_ifs <;> omega
  apply fixed_point_sound_generic (tFam3 a b) (a + b) n hp2
    (by change 2 * p.length + (a + b) = n; omega)
  let A : List ℕ := List.replicate a 8 ++ List.replicate b 8 ++ List.replicate a 6
  let B : List ℕ := List.replicate a 2 ++ List.replicate b 3 ++ List.replicate a 3
  let C : List ℕ := List.replicate (a + b) 5
  have hdesc_eq : descFromCounts (fun v => (kapDigits p (a + b)).count v) = A ++ C ++ B.reverse := by
    unfold descFromCounts
    simp only [hcnt]
    norm_num
    have h8s : List.replicate (a + b) 8 = List.replicate a 8 ++ List.replicate b 8 :=
      replicate_add_eq a b 8
    have h3s : List.replicate (a + b) 3 = List.replicate a 3 ++ List.replicate b 3 :=
      replicate_add_eq a b 3
    rw [h8s, h3s]
    simp only [A, B, C, List.reverse_append, List.reverse_replicate, List.append_assoc]
  rw [hdesc_eq, deltas_eq_zipWith_half A B C (by simp [A, B])
    (fun x hx y hy => by simp [C] at hx hy; omega)]
  have hzip : List.zipWith (· - ·) A B = p := by
    rw [hp_exp]
    simp only [A, B, List.append_assoc]
    repeat (first
      | (rw [zipWith_append_eq _ (by simp)])
      | rw [zipWith_replicate_replicate])
  rw [hzip]
  simp only [C, List.length_replicate]
  rfl

private lemma a_one : a 1 = 1 := by
  unfold a
  have hset : (Finset.range (9 ^ 1)).filter (fun x => (1 = 1 ∨ 9 ^ (1 - 1) ≤ x) ∧ kap x = x) =
      {0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hlt, _, hkap⟩
      by_cases hx : x = 0
      · exact hx
      · have hdig : Nat.digits 9 x = [x] := Nat.digits_of_lt 9 x hx (by omega)
        simp [kap, hdig] at hkap
        omega
    · rintro rfl
      refine ⟨by norm_num, Or.inl trivial, ?_⟩
      simp [kap]
  rw [hset, Finset.card_singleton]

private lemma a_eq_sum_families (n : ℕ) (hn : 2 ≤ n) :
    a n = (S1 n).card + (S2 n).card + (S3 n).card := by
  unfold a
  set F := (Finset.range (9 ^ n)).filter (fun x => (n = 1 ∨ 9 ^ (n - 1) ≤ x) ∧ kap x = x)
  set I1 := (S1 n).image mkFam1
  set I2 := (S2 n).image mkFam2
  set I3 := (S3 n).image mkFam3
  have hF_eq : F = I1 ∪ I2 ∪ I3 := by
    ext x
    simp only [F, I1, I2, I3, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range, S1, S2, S3, Finset.mem_product]
    constructor
    · rintro ⟨hx_lt, hlo_or, hkap⟩
      have hx_lo : 9 ^ (n - 1) ≤ x := by rcases hlo_or with h | h <;> [omega; exact h]
      set ds := Nat.digits 9 x
      have hds_len : ds.length = n := length_digits_of_bounds hn hx_lo hx_lt
      have hds_lt : ∀ d ∈ ds, d < 9 := fun d hd => Nat.digits_lt_base (by norm_num) hd
      set desc := ds.insertionSort (· ≥ ·)
      have hdesc_perm : desc.Perm ds := List.perm_insertionSort (· ≥ ·) ds
      have hdesc_len : desc.length = n := hdesc_perm.length_eq.trans hds_len
      have hdesc_sort : desc.Pairwise (· ≥ ·) := List.pairwise_insertionSort (· ≥ ·) ds
      have hdesc_lt : ∀ d ∈ desc, d < 9 := fun d hd => hds_lt d (hdesc_perm.subset hd)
      set p := posFromCounts (fun k => (deltas desc).count k)
      have hdel_split : deltas desc = p ++ List.replicate ((deltas desc).count 0) 0 := by
        exact sorted_eq_pos_append_zeros (deltas desc) (pairwise_deltas desc hdesc_sort)
          (deltas_mem_le_of_mem_le (fun d hd => Nat.le_of_lt_succ (hdesc_lt d hd)))
      have hp_ne : p ≠ [] := by
        intro hp0
        have hkx := kap_eq_diffVal x
        rw [hkap] at hkx
        change x = diffVal (deltas desc) ds.length at hkx
        rw [hdel_split, hp0, List.nil_append, diffVal_replicate_zero] at hkx
        have : 1 ≤ 9 ^ (n - 1) := Nat.one_le_pow _ _ (by norm_num)
        omega
      have h2p_le : 2 * p.length ≤ n := by
        have : p.length ≤ (deltas desc).length := by
          rw [hdel_split, List.length_append]; omega
        rw [length_deltas, hdesc_len] at this
        omega
      set z := n - 2 * p.length
      have hz_def : desc.length = 2 * p.length + z := by omega
      have hof_kap : Nat.ofDigits 9 (kapDigits p z) = x := by
        rw [ofDigits_kapDigits p hp_ne (mem_posFromCounts _) z, ← hz_def, hdesc_len]
        have hkx := kap_eq_diffVal x
        rw [hkap] at hkx
        change x = diffVal (deltas desc) ds.length at hkx
        rw [hds_len, hdel_split, diffVal_append_replicate_zero] at hkx
        exact hkx.symm
      have hkap_len : (kapDigits p z).length = n := by
        rw [length_kapDigits p hp_ne z]; omega
      have hkap_ne : kapDigits p z ≠ [] := by rw [← List.length_pos_iff, hkap_len]; omega
      have hkap_lt : ∀ d ∈ kapDigits p z, d < 9 := kapDigits_lt_nine p (mem_posFromCounts _) z
      have hkap_last : (kapDigits p z).getLast hkap_ne ≠ 0 := by
        apply getLast_ne_zero_of_ge_pow _ hkap_ne hkap_lt
        rw [hkap_len, hof_kap]; exact hx_lo
      have hds_eq : ds = kapDigits p z := by
        have h := Nat.digits_ofDigits 9 (by norm_num) (kapDigits p z) hkap_lt
          (fun h => by convert hkap_last)
        rwa [hof_kap] at h
      have hcnt_eq : ∀ v, desc.count v = (kapDigits p z).count v := by
        intro v; rw [hdesc_perm.count_eq v, hds_eq]
      rcases classify_fixed_point_counts (by omega) hdesc_sort hdesc_lt hp_ne rfl hz_def hcnt_eq with
        ⟨a, b, ha, hb, hza, ht_eq⟩ | ⟨a, b, ha, hzab, ht_eq⟩ | ⟨a, b, ha, hzab, ht_eq⟩
      · left; left
        have hp_eq : p = posFromCounts (tFam1 a b) := by
          simp only [p, posFromCounts]
          rw [ht_eq 8 (by omega) (by omega), ht_eq 7 (by omega) (by omega),
            ht_eq 6 (by omega) (by omega), ht_eq 5 (by omega) (by omega),
            ht_eq 4 (by omega) (by omega), ht_eq 3 (by omega) (by omega),
            ht_eq 2 (by omega) (by omega), ht_eq 1 (by omega) (by omega)]
        have hplen : p.length = 7 * a + b := by
          rw [hp_eq, length_posFromCounts]; simp [tFam1]; omega
        have hn_eq : 15 * a + 2 * b = n := by omega
        refine ⟨(a, b), ⟨⟨by omega, by omega⟩, ha, hb, hn_eq⟩, ?_⟩
        unfold mkFam1; rw [← hp_eq, ← hza]; exact hof_kap
      · left; right
        have hp_eq : p = posFromCounts (tFam2 a b) := by
          simp only [p, posFromCounts]
          rw [ht_eq 8 (by omega) (by omega), ht_eq 7 (by omega) (by omega),
            ht_eq 6 (by omega) (by omega), ht_eq 5 (by omega) (by omega),
            ht_eq 4 (by omega) (by omega), ht_eq 3 (by omega) (by omega),
            ht_eq 2 (by omega) (by omega), ht_eq 1 (by omega) (by omega)]
        have hplen : p.length = 4 * a + 2 * b := by
          rw [hp_eq, length_posFromCounts]; simp [tFam2]; omega
        have hn_eq : 9 * a + 5 * b = n := by omega
        refine ⟨(a, b), ⟨⟨by omega, by omega⟩, ha, hn_eq⟩, ?_⟩
        unfold mkFam2; rw [← hp_eq, ← hzab]; exact hof_kap
      · right
        have hp_eq : p = posFromCounts (tFam3 a b) := by
          simp only [p, posFromCounts]
          rw [ht_eq 8 (by omega) (by omega), ht_eq 7 (by omega) (by omega),
            ht_eq 6 (by omega) (by omega), ht_eq 5 (by omega) (by omega),
            ht_eq 4 (by omega) (by omega), ht_eq 3 (by omega) (by omega),
            ht_eq 2 (by omega) (by omega), ht_eq 1 (by omega) (by omega)]
        have hplen : p.length = 2 * a + b := by
          rw [hp_eq, length_posFromCounts]; simp [tFam3]; omega
        have hn_eq : 5 * a + 3 * b = n := by omega
        refine ⟨(a, b), ⟨⟨by omega, by omega⟩, ha, hn_eq⟩, ?_⟩
        unfold mkFam3; rw [← hp_eq, ← hzab]; exact hof_kap
    · rintro ((⟨⟨a, b⟩, ⟨_, ha, hb, hnab⟩, rfl⟩ | ⟨⟨a, b⟩, ⟨_, ha, hnab⟩, rfl⟩) |
        ⟨⟨a, b⟩, ⟨_, ha, hnab⟩, rfl⟩)
      · obtain ⟨hlo, hlt, hkap, _⟩ := sound_fam1 ha hb hnab
        exact ⟨hlt, Or.inr hlo, hkap⟩
      · obtain ⟨hlo, hlt, hkap, _⟩ := sound_fam2 ha hnab
        exact ⟨hlt, Or.inr hlo, hkap⟩
      · obtain ⟨hlo, hlt, hkap, _⟩ := sound_fam3 ha hnab
        exact ⟨hlt, Or.inr hlo, hkap⟩
  have hinj1 : Set.InjOn mkFam1 (S1 n) := by
    rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    simp only [S1, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1 h2
    have s1 := (sound_fam1 h1.2.1 h1.2.2.1 h1.2.2.2).2.2.2
    have s2 := (sound_fam1 h2.2.1 h2.2.2.1 h2.2.2.2).2.2.2
    have h7 : tFam1 a1 b1 7 = tFam1 a2 b2 7 :=
      (s1 7 (by omega) (by omega)).symm.trans (heq ▸ s2 7 (by omega) (by omega))
    have h8 : tFam1 a1 b1 8 = tFam1 a2 b2 8 :=
      (s1 8 (by omega) (by omega)).symm.trans (heq ▸ s2 8 (by omega) (by omega))
    simp [tFam1] at h7 h8
    exact Prod.ext h7 h8
  have hinj2 : Set.InjOn mkFam2 (S2 n) := by
    rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    simp only [S2, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1 h2
    have s1 := (sound_fam2 h1.2.1 h1.2.2).2.2.2
    have s2 := (sound_fam2 h2.2.1 h2.2.2).2.2.2
    have h7 : tFam2 a1 b1 7 = tFam2 a2 b2 7 :=
      (s1 7 (by omega) (by omega)).symm.trans (heq ▸ s2 7 (by omega) (by omega))
    have h6 : tFam2 a1 b1 6 = tFam2 a2 b2 6 :=
      (s1 6 (by omega) (by omega)).symm.trans (heq ▸ s2 6 (by omega) (by omega))
    simp [tFam2] at h7 h6
    exact Prod.ext h7 h6
  have hinj3 : Set.InjOn mkFam3 (S3 n) := by
    rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    simp only [S3, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1 h2
    have s1 := (sound_fam3 h1.2.1 h1.2.2).2.2.2
    have s2 := (sound_fam3 h2.2.1 h2.2.2).2.2.2
    have h6 : tFam3 a1 b1 6 = tFam3 a2 b2 6 :=
      (s1 6 (by omega) (by omega)).symm.trans (heq ▸ s2 6 (by omega) (by omega))
    have h5 : tFam3 a1 b1 5 = tFam3 a2 b2 5 :=
      (s1 5 (by omega) (by omega)).symm.trans (heq ▸ s2 5 (by omega) (by omega))
    simp [tFam3] at h6 h5
    exact Prod.ext h6 h5
  have hdisj12 : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨⟨a1, b1⟩, h1, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨⟨a2, b2⟩, h2, heq⟩
    simp only [S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1 h2
    have s1 := (sound_fam1 h1.2.1 h1.2.2.1 h1.2.2.2).2.2.2 8 (by omega) (by omega)
    have s2 := (sound_fam2 h2.2.1 h2.2.2).2.2.2 8 (by omega) (by omega)
    rw [heq] at s2
    have : tFam1 a1 b1 8 = tFam2 a2 b2 8 := s1.symm.trans s2
    simp [tFam1, tFam2] at this
    omega
  have hdisj13 : Disjoint I1 I3 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx3
    rcases Finset.mem_image.mp hx1 with ⟨⟨a1, b1⟩, h1, rfl⟩
    rcases Finset.mem_image.mp hx3 with ⟨⟨a3, b3⟩, h3, heq⟩
    simp only [S1, S3, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1 h3
    have s1 := (sound_fam1 h1.2.1 h1.2.2.1 h1.2.2.2).2.2.2 8 (by omega) (by omega)
    have s3 := (sound_fam3 h3.2.1 h3.2.2).2.2.2 8 (by omega) (by omega)
    rw [heq] at s3
    have : tFam1 a1 b1 8 = tFam3 a3 b3 8 := s1.symm.trans s3
    simp [tFam1, tFam3] at this
    omega
  have hdisj23 : Disjoint I2 I3 := by
    rw [Finset.disjoint_left]
    intro x hx2 hx3
    rcases Finset.mem_image.mp hx2 with ⟨⟨a2, b2⟩, h2, rfl⟩
    rcases Finset.mem_image.mp hx3 with ⟨⟨a3, b3⟩, h3, heq⟩
    simp only [S2, S3, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h2 h3
    have s2 := (sound_fam2 h2.2.1 h2.2.2).2.2.2 7 (by omega) (by omega)
    have s3 := (sound_fam3 h3.2.1 h3.2.2).2.2.2 7 (by omega) (by omega)
    rw [heq] at s3
    have : tFam2 a2 b2 7 = tFam3 a3 b3 7 := s2.symm.trans s3
    simp [tFam2, tFam3] at this
    omega
  have hdisj12_3 : Disjoint (I1 ∪ I2) I3 := Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩
  change F.card = (S1 n).card + (S2 n).card + (S3 n).card
  rw [hF_eq, Finset.card_union_of_disjoint hdisj12_3, Finset.card_union_of_disjoint hdisj12,
    Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2,
    Finset.card_image_of_injOn hinj3]

/-! ### Section 6: Generating function identity and linear recurrence -/

private def geom (p : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if p ∣ n then 1 else 0

private lemma geom_mul_one_sub (p : ℕ) (hp : 0 < p) :
    geom p * (1 - X ^ p) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, mul_comm (geom p) (X ^ p), PowerSeries.coeff_X_pow_mul']
  simp only [geom, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hpn : p ≤ n
  · have hne0 : n ≠ 0 := by omega
    have hiff : p ∣ n ↔ p ∣ n - p := by
      constructor
      · rintro ⟨k, hk⟩; refine ⟨k - 1, ?_⟩
        have : 1 ≤ k := by
          by_contra hk0; have : k = 0 := by omega
          subst this; omega
        zify [hpn, this] at hk ⊢; linarith
      · rintro ⟨k, hk⟩; refine ⟨k + 1, ?_⟩; rw [mul_add, mul_one]; omega
    simp only [hpn, hne0, ↓reduceIte, hiff, sub_self]
  · simp only [hpn, ↓reduceIte, sub_zero]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hndvd : ¬ (p ∣ n) := by
        intro hdvd
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      simp [hn0, hndvd]

private lemma coeff_geom_mul_geom (p q n : ℕ) (hp : 0 < p) (hq : 0 < q) :
    PowerSeries.coeff n (geom p * geom q) =
      ((((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
        (fun uv => p * uv.1 + q * uv.2 = n)).card : ℤ) := by
  rw [PowerSeries.coeff_mul]
  simp only [geom, PowerSeries.coeff_mk]
  have hsum : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      (if p ∣ x.1 then (1 : ℤ) else 0) * (if q ∣ x.2 then (1 : ℤ) else 0)) =
      (((Finset.HasAntidiagonal.antidiagonal n).filter (fun x => p ∣ x.1 ∧ q ∣ x.2)).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h1 : p ∣ x.1 <;> by_cases h2 : q ∣ x.2 <;> simp [h1, h2]
  rw [hsum]
  congr 1
  symm
  apply Finset.card_bij (fun uv _ => (p * uv.1, q * uv.2))
  · intro uv huv
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.HasAntidiagonal.mem_antidiagonal] at huv ⊢
    exact ⟨huv.2, dvd_mul_right p uv.1, dvd_mul_right q uv.2⟩
  · intro uv1 _ uv2 _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp heq.1) (Nat.eq_of_mul_eq_mul_left hq heq.2)
  · intro x hx
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rcases hx with ⟨hsum_x, ⟨u, hu⟩, ⟨v, hv⟩⟩
    refine ⟨(u, v), ?_, Prod.ext hu.symm hv.symm⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    have hu_le : u ≤ p * u := Nat.le_mul_of_pos_left u hp
    have hv_le : v ≤ q * v := Nat.le_mul_of_pos_left v hq
    exact ⟨⟨by omega, by omega⟩, by omega⟩

private lemma coeff_X_pow_geom_mul_geom (s p q n : ℕ) (hp : 0 < p) (hq : 0 < q) :
    PowerSeries.coeff n (X ^ s * (geom p * geom q)) =
      if s ≤ n then
        ((((Finset.range (n - s + 1)) ×ˢ (Finset.range (n - s + 1))).filter
          (fun uv => p * uv.1 + q * uv.2 = n - s)).card : ℤ)
      else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hsn
  · exact coeff_geom_mul_geom p q (n - s) hp hq
  · rfl

private lemma card_S1_eq (n : ℕ) :
    ((S1 n).card : ℤ) = PowerSeries.coeff n (X ^ 17 * (geom 15 * geom 2)) := by
  rw [coeff_X_pow_geom_mul_geom 17 15 2 n (by omega) (by omega)]
  by_cases h17 : 17 ≤ n
  · simp only [h17, ↓reduceIte]
    congr 1
    apply Finset.card_bij (fun ab _ => (ab.1 - 1, ab.2 - 1))
    · intro ab hab
      simp only [S1, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro ab1 h1 ab2 h2 heq
      simp only [S1, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1 h2
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (by omega) (by omega)
    · intro uv huv
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at huv
      refine ⟨(uv.1 + 1, uv.2 + 1), ?_, by simp⟩
      simp only [S1, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
  · simp only [h17, ↓reduceIte]
    have hempty : S1 n = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ab hab
      simp only [S1, Finset.mem_filter] at hab
      omega
    simp [hempty]

private lemma card_S2_eq (n : ℕ) :
    ((S2 n).card : ℤ) = PowerSeries.coeff n (X ^ 9 * (geom 9 * geom 5)) := by
  rw [coeff_X_pow_geom_mul_geom 9 9 5 n (by omega) (by omega)]
  by_cases h9 : 9 ≤ n
  · simp only [h9, ↓reduceIte]
    congr 1
    apply Finset.card_bij (fun ab _ => (ab.1 - 1, ab.2))
    · intro ab hab
      simp only [S2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro ab1 h1 ab2 h2 heq
      simp only [S2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1 h2
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (by omega) heq.2
    · intro uv huv
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at huv
      refine ⟨(uv.1 + 1, uv.2), ?_, by simp⟩
      simp only [S2, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  · simp only [h9, ↓reduceIte]
    have hempty : S2 n = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ab hab
      simp only [S2, Finset.mem_filter] at hab
      omega
    simp [hempty]

private lemma card_S3_eq (n : ℕ) :
    ((S3 n).card : ℤ) = PowerSeries.coeff n (X ^ 5 * (geom 5 * geom 3)) := by
  rw [coeff_X_pow_geom_mul_geom 5 5 3 n (by omega) (by omega)]
  by_cases h5 : 5 ≤ n
  · simp only [h5, ↓reduceIte]
    congr 1
    apply Finset.card_bij (fun ab _ => (ab.1 - 1, ab.2))
    · intro ab hab
      simp only [S3, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro ab1 h1 ab2 h2 heq
      simp only [S3, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1 h2
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (by omega) heq.2
    · intro uv huv
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at huv
      refine ⟨(uv.1 + 1, uv.2), ?_, by simp⟩
      simp only [S3, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  · simp only [h5, ↓reduceIte]
    have hempty : S3 n = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ab hab
      simp only [S3, Finset.mem_filter] at hab
      omega
    simp [hempty]

private lemma series_eq_decomp :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) =
      X + X ^ 17 * (geom 15 * geom 2) + X ^ 9 * (geom 9 * geom 5) +
      X ^ 5 * (geom 5 * geom 3) := by
  ext n
  simp only [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_X, ← card_S1_eq,
    ← card_S2_eq, ← card_S3_eq]
  rcases n with _ | _ | n
  · have h1 : S1 0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp; simp [S1] at hp; omega
    have h2 : S2 0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp; simp [S2] at hp; omega
    have h3 : S3 0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp; simp [S3] at hp; omega
    simp [h1, h2, h3]
  · have h1 : S1 1 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp; simp [S1] at hp; omega
    have h2 : S2 1 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp; simp [S2] at hp; omega
    have h3 : S3 1 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp; simp [S3] at hp; omega
    simp [a_one, h1, h2, h3]
  · have hn2 : 2 ≤ n + 2 := by omega
    have hne0 : n + 2 ≠ 0 := by omega
    have hne1 : n + 2 ≠ 1 := by omega
    simp only [hne0, hne1, ↓reduceIte, zero_add]
    rw [a_eq_sum_families (n + 2) hn2]
    push_cast
    ring

private lemma gf_identity :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
      (X ^ 23 - X ^ 21 + X ^ 20 - X ^ 18 + X ^ 17 - X ^ 15 - X ^ 8 + X ^ 6 - X ^ 5 + X ^ 3 - X ^ 2 + 1) =
    X * (X ^ 23 + X ^ 22 - X ^ 21 + X ^ 20 + 2 * X ^ 19 - X ^ 18 + X ^ 17 + 3 * X ^ 16 - 2 * X ^ 15
      + 3 * X ^ 13 - X ^ 12 + 2 * X ^ 10 - X ^ 9 + 2 * X ^ 7 - X ^ 5 + X ^ 4 + X ^ 3 - X ^ 2 + 1) := by
  rw [series_eq_decomp]
  let D : PowerSeries ℤ :=
    X ^ 23 - X ^ 21 + X ^ 20 - X ^ 18 + X ^ 17 - X ^ 15 - X ^ 8 + X ^ 6 - X ^ 5 + X ^ 3 - X ^ 2 + 1
  let Q1 : PowerSeries ℤ := 1 + X ^ 3 + X ^ 6
  let Q2 : PowerSeries ℤ := 1 - X ^ 2 + X ^ 3 + X ^ 6 - X ^ 7 + X ^ 9
  have hD1 : D = (1 - X ^ 15) * (1 - X ^ 2) * Q1 := by simp only [D, Q1]; ring
  have hD2 : D = (1 - X ^ 9) * (1 - X ^ 5) * Q2 := by simp only [D, Q2]; ring
  have hD3 : D = (1 - X ^ 5) * (1 - X ^ 3) * (Q1 * Q2) := by simp only [D, Q1, Q2]; ring
  have hg15 := geom_mul_one_sub 15 (by omega)
  have hg2 := geom_mul_one_sub 2 (by omega)
  have hg9 := geom_mul_one_sub 9 (by omega)
  have hg5 := geom_mul_one_sub 5 (by omega)
  have hg3 := geom_mul_one_sub 3 (by omega)
  have ht1 : X ^ 17 * (geom 15 * geom 2) * D = X ^ 17 * Q1 := by
    rw [hD1]
    calc X ^ 17 * (geom 15 * geom 2) * ((1 - X ^ 15) * (1 - X ^ 2) * Q1)
        = X ^ 17 * (geom 15 * (1 - X ^ 15)) * (geom 2 * (1 - X ^ 2)) * Q1 := by ring
      _ = X ^ 17 * 1 * 1 * Q1 := by rw [hg15, hg2]
      _ = X ^ 17 * Q1 := by ring
  have ht2 : X ^ 9 * (geom 9 * geom 5) * D = X ^ 9 * Q2 := by
    rw [hD2]
    calc X ^ 9 * (geom 9 * geom 5) * ((1 - X ^ 9) * (1 - X ^ 5) * Q2)
        = X ^ 9 * (geom 9 * (1 - X ^ 9)) * (geom 5 * (1 - X ^ 5)) * Q2 := by ring
      _ = X ^ 9 * 1 * 1 * Q2 := by rw [hg9, hg5]
      _ = X ^ 9 * Q2 := by ring
  have ht3 : X ^ 5 * (geom 5 * geom 3) * D = X ^ 5 * (Q1 * Q2) := by
    rw [hD3]
    calc X ^ 5 * (geom 5 * geom 3) * ((1 - X ^ 5) * (1 - X ^ 3) * (Q1 * Q2))
        = X ^ 5 * (geom 5 * (1 - X ^ 5)) * (geom 3 * (1 - X ^ 3)) * (Q1 * Q2) := by ring
      _ = X ^ 5 * 1 * 1 * (Q1 * Q2) := by rw [hg5, hg3]
      _ = X ^ 5 * (Q1 * Q2) := by ring
  change (X + X ^ 17 * (geom 15 * geom 2) + X ^ 9 * (geom 9 * geom 5) +
    X ^ 5 * (geom 5 * geom 3)) * D = _
  rw [add_mul, add_mul, add_mul, ht1, ht2, ht3]
  simp only [D, Q1, Q2]
  ring

private lemma coeff_X_pow_zero_of_lt {k n : ℕ} (h : k < n) :
    PowerSeries.coeff n (X ^ k : PowerSeries ℤ) = 0 := by
  rw [PowerSeries.coeff_X_pow]
  have : n ≠ k := by omega
  simp [this]

private lemma recurrence_of_gf :
    ∀ n : ℕ, 24 < n →
      (a n : ℤ) = a (n - 2) - a (n - 3) + a (n - 5) - a (n - 6) + a (n - 8) + a (n - 15) -
        a (n - 17) + a (n - 18) - a (n - 20) + a (n - 21) - a (n - 23) := by
  intro n hn
  have h := congrArg (PowerSeries.coeff n) gf_identity
  set A : PowerSeries ℤ := PowerSeries.mk fun m => if m = 0 then (0 : ℤ) else (a m : ℤ)
  have hR : PowerSeries.coeff n
      (X * (X ^ 23 + X ^ 22 - X ^ 21 + X ^ 20 + 2 * X ^ 19 - X ^ 18 + X ^ 17 + 3 * X ^ 16 -
        2 * X ^ 15 + 3 * X ^ 13 - X ^ 12 + 2 * X ^ 10 - X ^ 9 + 2 * X ^ 7 - X ^ 5 + X ^ 4 +
        X ^ 3 - X ^ 2 + 1) : PowerSeries ℤ) = 0 := by
    have hexp : (X * (X ^ 23 + X ^ 22 - X ^ 21 + X ^ 20 + 2 * X ^ 19 - X ^ 18 + X ^ 17 +
        3 * X ^ 16 - 2 * X ^ 15 + 3 * X ^ 13 - X ^ 12 + 2 * X ^ 10 - X ^ 9 + 2 * X ^ 7 -
        X ^ 5 + X ^ 4 + X ^ 3 - X ^ 2 + 1) : PowerSeries ℤ) =
        X ^ 24 + X ^ 23 - X ^ 22 + X ^ 21 + C 2 * X ^ 20 - X ^ 19 + X ^ 18 + C 3 * X ^ 17 -
        C 2 * X ^ 16 + C 3 * X ^ 14 - X ^ 13 + C 2 * X ^ 11 - X ^ 10 + C 2 * X ^ 8 -
        X ^ 6 + X ^ 5 + X ^ 4 - X ^ 3 + X ^ 1 := by
      simp only [map_ofNat]
      ring
    rw [hexp]
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul,
      coeff_X_pow_zero_of_lt (k := 24) (n := n) (by omega),
      coeff_X_pow_zero_of_lt (k := 23) (n := n) (by omega),
      coeff_X_pow_zero_of_lt (k := 22) (n := n) (by omega),
      coeff_X_pow_zero_of_lt (k := 21) (n := n) (by omega),
      coeff_X_pow_zero_of_lt (k := 20) (n := n) (by omega),
      coeff_X_pow_zero_of_lt (k := 19) (n := n) (by omega),
      coeff_X_pow_zero_of_lt (k := 18) (n := n) (by omega),
      coeff_X_pow_zero_of_lt (k := 17) (n := n) (by omega),
      coeff_X_pow_zero_of_lt (k := 16) (n := n) (by omega),
      coeff_X_pow_zero_of_lt (k := 14) (n := n) (by omega),
      coeff_X_pow_zero_of_lt (k := 13) (n := n) (by omega),
      coeff_X_pow_zero_of_lt (k := 11) (n := n) (by omega),
      coeff_X_pow_zero_of_lt (k := 10) (n := n) (by omega),
      coeff_X_pow_zero_of_lt (k := 8) (n := n) (by omega),
      coeff_X_pow_zero_of_lt (k := 6) (n := n) (by omega),
      coeff_X_pow_zero_of_lt (k := 5) (n := n) (by omega),
      coeff_X_pow_zero_of_lt (k := 4) (n := n) (by omega),
      coeff_X_pow_zero_of_lt (k := 3) (n := n) (by omega),
      coeff_X_pow_zero_of_lt (k := 1) (n := n) (by omega)]
    ring
  rw [hR] at h
  have hL : A * (X ^ 23 - X ^ 21 + X ^ 20 - X ^ 18 + X ^ 17 - X ^ 15 - X ^ 8 + X ^ 6 -
      X ^ 5 + X ^ 3 - X ^ 2 + 1) =
      X ^ 23 * A - X ^ 21 * A + X ^ 20 * A - X ^ 18 * A + X ^ 17 * A - X ^ 15 * A -
      X ^ 8 * A + X ^ 6 * A - X ^ 5 * A + X ^ 3 * A - X ^ 2 * A + A := by ring
  change PowerSeries.coeff n (A * _) = 0 at h
  rw [hL] at h
  simp only [map_add, map_sub, PowerSeries.coeff_X_pow_mul'] at h
  have hA : ∀ k ≤ 23, PowerSeries.coeff (n - k) A = (a (n - k) : ℤ) := by
    intro k hk
    simp only [A, PowerSeries.coeff_mk]
    have : n - k ≠ 0 := by omega
    simp [this]
  have hA0 : PowerSeries.coeff n A = (a n : ℤ) := by
    simp only [A, PowerSeries.coeff_mk]
    have : n ≠ 0 := by omega
    simp [this]
  simp only [show (23 : ℕ) ≤ n by omega, show (21 : ℕ) ≤ n by omega,
    show (20 : ℕ) ≤ n by omega, show (18 : ℕ) ≤ n by omega,
    show (17 : ℕ) ≤ n by omega, show (15 : ℕ) ≤ n by omega,
    show (8 : ℕ) ≤ n by omega, show (6 : ℕ) ≤ n by omega,
    show (5 : ℕ) ≤ n by omega, show (3 : ℕ) ≤ n by omega,
    show (2 : ℕ) ≤ n by omega, ↓reduceIte,
    hA 23 (by omega), hA 21 (by omega), hA 20 (by omega), hA 18 (by omega),
    hA 17 (by omega), hA 15 (by omega), hA 8 (by omega), hA 6 (by omega),
    hA 5 (by omega), hA 3 (by omega), hA 2 (by omega), hA0] at h
  linarith

end OMA_A165125

theorem OMA.solution : type_of% @OMA.S_oeis_a165125.main :=
  ⟨OMA_A165125.recurrence_of_gf, OMA_A165125.gf_identity⟩
