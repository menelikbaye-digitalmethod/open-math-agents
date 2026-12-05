import OMAStatements.S_oeis_a116861
import Mathlib
open Finset Multiset Matrix Nat

open OMA.S_oeis_a116861

lemma A137719_eq : ∀ i : ℕ, A137719 i = (if 3 ∣ i + 2 then 1 else 0) + (((i + 1) / 2 : ℕ) : ℤ)
  | 0 => by simp [A137719]
  | 1 => by simp [A137719]
  | 2 => by norm_num [A137719]
  | 3 => by norm_num [A137719]
  | 4 => by norm_num [A137719]
  | 5 => by norm_num [A137719]
  | n + 6 => by
    rw [A137719, A137719_eq n]
    have h1 : (3 ∣ n + 6 + 2) ↔ (3 ∣ n + 2) := by omega
    have h2 : (n + 6 + 1) / 2 = (n + 1) / 2 + 3 := by omega
    rw [h2]; simp only [h1]; push_cast; ring

lemma finset_sum_small (S : Finset ℕ) (k : ℕ) (h : S.sum id = k) : S ⊆ range (k + 1) := by
  intro x hx
  have : id x ≤ S.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
  rw [h] at this; simp only [id] at this
  exact Finset.mem_range.2 (by omega)

lemma parts_set (n : ℕ) (p : Nat.Partition n) : 0 ∉ p.parts.toFinset := by
  intro h; exact absurd (p.parts_pos (mem_toFinset.1 h)) (lt_irrefl 0)

lemma set1 (S : Finset ℕ) (h0 : 0 ∉ S) (h : S.sum id = 1) : S = {1} := by
  have hs := finset_sum_small S 1 h
  have : S ∈ (Finset.range 2).powerset.filter (fun S => 0 ∉ S ∧ S.sum id = 1) :=
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hs, h0, h⟩
  have e : (Finset.range 2).powerset.filter (fun S => 0 ∉ S ∧ S.sum id = 1) = {{1}} := by decide
  rw [e] at this; simpa using this

lemma set2 (S : Finset ℕ) (h0 : 0 ∉ S) (h : S.sum id = 2) : S = {2} := by
  have hs := finset_sum_small S 2 h
  have : S ∈ (Finset.range 3).powerset.filter (fun S => 0 ∉ S ∧ S.sum id = 2) :=
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hs, h0, h⟩
  have e : (Finset.range 3).powerset.filter (fun S => 0 ∉ S ∧ S.sum id = 2) = {{2}} := by decide
  rw [e] at this; simpa using this

lemma set3 (S : Finset ℕ) (h0 : 0 ∉ S) (h : S.sum id = 3) : S = {3} ∨ S = {1, 2} := by
  have hs := finset_sum_small S 3 h
  have : S ∈ (Finset.range 4).powerset.filter (fun S => 0 ∉ S ∧ S.sum id = 3) :=
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hs, h0, h⟩
  have e : (Finset.range 4).powerset.filter (fun S => 0 ∉ S ∧ S.sum id = 3) = {{3}, {1, 2}} := by
    decide
  rw [e] at this; simpa using this

/-- partitions all of whose parts equal c -/
lemma card_const (n c : ℕ) (hc : 0 < c) (hn : 0 < n) :
    ((univ : Finset (Nat.Partition n)).filter (fun p => p.parts.toFinset = {c})).card =
      if c ∣ n then 1 else 0 := by
  have key : ∀ p : Nat.Partition n, p.parts.toFinset = {c} →
      p.parts = replicate (card p.parts) c := by
    intro p hp
    apply eq_replicate.2 ⟨rfl, fun x hx => ?_⟩
    have : x ∈ p.parts.toFinset := mem_toFinset.2 hx
    rw [hp] at this; simpa using this
  split_ifs with hd
  · obtain ⟨t, rfl⟩ := hd
    have ht : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · subst h; simp at hn
      · exact h
    let p0 : Nat.Partition (c * t) :=
      ⟨replicate t c, fun hx => by rw [eq_of_mem_replicate hx]; exact hc,
        by simp [mul_comm]⟩
    rw [Finset.card_eq_one]
    refine ⟨p0, ?_⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hp
      apply Nat.Partition.ext
      have e := key p hp
      have hs := p.parts_sum
      rw [e, sum_replicate, smul_eq_mul] at hs
      have : card p.parts = t := by
        have := eq_of_mul_eq_mul_right hc (show card p.parts * c = t * c by
          rw [hs]; ring)
        exact this
      rw [e, this]
    · rintro rfl
      show (replicate t c).toFinset = {c}
      rw [toFinset_replicate, if_neg (by omega)]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    apply hd
    have hs := p.parts_sum
    rw [key p hp, sum_replicate, smul_eq_mul] at hs
    exact ⟨card p.parts, by rw [mul_comm]; exact hs.symm⟩

lemma T1 (n : ℕ) (hn : 0 < n) : T n 1 = 1 := by
  unfold T
  rw [show ((univ : Finset (Nat.Partition n)).filter (fun p => p.parts.toFinset.sum id = 1)) =
      (univ.filter (fun p : Nat.Partition n => p.parts.toFinset = {1})) by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨set1 _ (parts_set n p), fun h => by rw [h]; rfl⟩]
  rw [card_const n 1 one_pos hn, if_pos (one_dvd n)]

lemma T2odd (n : ℕ) (hn : 0 < n) (ho : ¬ 2 ∣ n) : T n 2 = 0 := by
  unfold T
  rw [show ((univ : Finset (Nat.Partition n)).filter (fun p => p.parts.toFinset.sum id = 2)) =
      (univ.filter (fun p : Nat.Partition n => p.parts.toFinset = {2})) by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨set2 _ (parts_set n p), fun h => by rw [h]; rfl⟩]
  rw [card_const n 2 two_pos hn, if_neg ho]

lemma struct12 (n : ℕ) (p : Nat.Partition n) (hp : p.parts.toFinset = {1, 2}) :
    p.parts = replicate (p.parts.count 1) 1 + replicate (p.parts.count 2) 2 := by
  ext x
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  by_cases h1 : x = 1
  · subst h1; simp
  by_cases h2 : x = 2
  · subst h2; simp
  rw [if_neg (Ne.symm h1), if_neg (Ne.symm h2), count_eq_zero]
  intro hx
  have : x ∈ p.parts.toFinset := mem_toFinset.2 hx
  rw [hp] at this; simp at this; omega

lemma sum12 (n : ℕ) (p : Nat.Partition n) (hp : p.parts.toFinset = {1, 2}) :
    p.parts.count 1 + 2 * p.parts.count 2 = n ∧ 1 ≤ p.parts.count 1 ∧ 1 ≤ p.parts.count 2 := by
  have hs := p.parts_sum
  rw [struct12 n p hp, sum_add, sum_replicate, sum_replicate,
    smul_eq_mul, smul_eq_mul] at hs
  have m1 : (1 : ℕ) ∈ p.parts := mem_toFinset.1 (by rw [hp]; simp)
  have m2 : (2 : ℕ) ∈ p.parts := mem_toFinset.1 (by rw [hp]; simp)
  refine ⟨by omega, count_pos.2 m1, count_pos.2 m2⟩

lemma card12 (n : ℕ) :
    ((univ : Finset (Nat.Partition n)).filter (fun p => p.parts.toFinset = {1, 2})).card =
      (n - 1) / 2 := by
  have : (Finset.Icc 1 ((n - 1) / 2)).card = (n - 1) / 2 := by simp
  rw [← this]
  apply card_bij (fun p _ => p.parts.count 2)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨h1, h2, h3⟩ := sum12 n p hp
    simp only [Finset.mem_Icc]; omega
  · intro p hp q hq e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    obtain ⟨h1, -, -⟩ := sum12 n p hp
    obtain ⟨g1, -, -⟩ := sum12 n q hq
    apply Nat.Partition.ext
    rw [struct12 n p hp, struct12 n q hq, e, show p.parts.count 1 = q.parts.count 1 by omega]
  · intro b hb
    simp only [Finset.mem_Icc] at hb
    refine ⟨⟨replicate (n - 2 * b) 1 + replicate b 2, fun hx => ?_, ?_⟩, ?_, ?_⟩
    · rcases mem_add.1 hx with h | h <;> rw [eq_of_mem_replicate h] <;> norm_num
    · rw [sum_add, sum_replicate, sum_replicate, smul_eq_mul,
        smul_eq_mul]; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [toFinset_add, toFinset_replicate, toFinset_replicate,
        if_neg (by omega), if_neg (by omega)]; rfl
    · simp [count_replicate]

lemma T3 (n : ℕ) (hn : 0 < n) : T n 3 = (if 3 ∣ n then 1 else 0) + (n - 1) / 2 := by
  unfold T
  rw [show ((univ : Finset (Nat.Partition n)).filter (fun p => p.parts.toFinset.sum id = 3)) =
      (univ.filter (fun p : Nat.Partition n => p.parts.toFinset = {3})) ∪
      (univ.filter (fun p : Nat.Partition n => p.parts.toFinset = {1, 2})) by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · exact set3 _ (parts_set n p)
    · rintro (h | h) <;> rw [h] <;> rfl]
  rw [card_union_of_disjoint, card_const n 3 (by norm_num) hn, card12]
  rw [disjoint_filter]
  intro p _ h1 h2; rw [h1] at h2
  have : (1 : ℕ) ∈ ({3} : Finset ℕ) := by rw [h2]; simp
  simp at this

lemma sum3 {m : ℕ} (f : Fin m → ℤ) (a b c : Fin m) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ k, k ≠ a → k ≠ b → k ≠ c → f k = 0) : ∑ k, f k = f a + f b + f c := by
  rw [← sum_subset (subset_univ {a, b, c})]
  · rw [sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]),
      Finset.sum_singleton]; ring
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact h k hk.1 hk.2.1 hk.2.2

lemma lowerB (m : ℕ) : (B m).BlockTriangular OrderDual.toDual := by
  intro r s hrs
  have : r < s := hrs
  simp only [B]; rw [if_neg (by omega)]

lemma diagB (m : ℕ) (r : Fin m) : B m r r = 1 := by
  simp only [B, le_refl, if_true]
  rw [show r.val + 1 - r.val = 1 by omega, T1 _ (by omega)]; rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a116861.main := by
  intro m i h hi
  set A := B m with hA
  have hdet : A.det = 1 := by
    rw [det_of_isLowerTriangular A (lowerB m)]
    simp [hA, diagB]
  have hu : IsUnit A.det := by rw [hdet]; exact isUnit_one
  have : Invertible A := A.invertibleOfIsUnitDet hu
  have hN : A⁻¹.BlockTriangular OrderDual.toDual := blockTriangular_inv_of_blockTriangular (lowerB m)
  have hNA : A⁻¹ * A = 1 := nonsing_inv_mul A hu
  set N := A⁻¹
  let a : Fin m := ⟨i - 1, by omega⟩
  let b : Fin m := ⟨i, by omega⟩
  let c : Fin m := ⟨i + 1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]; omega
  have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
  have col : ∀ d : Fin m, i - 1 ≤ d.val → (N * A) c d = N c a * A a d + N c b * A b d + N c c * A c d := by
    intro d hd
    rw [mul_apply]
    apply sum3 _ a b c hab hac hbc
    intro k ka kb kc
    have ka' : k.val ≠ i - 1 := fun e => ka (Fin.ext e)
    have kb' : k.val ≠ i := fun e => kb (Fin.ext e)
    have kc' : k.val ≠ i + 1 := fun e => kc (Fin.ext e)
    rcases lt_or_gt_of_ne kc' with hk | hk
    · have : A k d = 0 := by
        simp only [hA, B]; rw [if_neg (by omega)]
      rw [this, mul_zero]
    · have : N c k = 0 := hN (show c < k from hk)
      rw [this, zero_mul]
  have Aab : A a b = 0 := by simp only [hA, B, a, b]; rw [if_neg (by omega)]
  have Aac : A a c = 0 := by simp only [hA, B, a, c]; rw [if_neg (by omega)]
  have Abc : A b c = 0 := by simp only [hA, B, b, c]; rw [if_neg (by omega)]
  have Aaa : A a a = 1 := diagB m a
  have Abb : A b b = 1 := diagB m b
  have Acc : A c c = 1 := diagB m c
  have Acb : A c b = (T (i + 2) 2 : ℤ) := by
    simp only [hA, B, b, c]; rw [if_pos (by omega)]; congr 2; omega
  have Aba : A b a = (T (i + 1) 2 : ℤ) := by
    simp only [hA, B, a, b]; rw [if_pos (by omega)]; congr 2; omega
  have Aca : A c a = (T (i + 2) 3 : ℤ) := by
    simp only [hA, B, a, c]; rw [if_pos (by omega)]; congr 2; omega
  have e1 := col c (by simp [c]; omega)
  have e2 := col b (by simp [b])
  have e3 := col a (by simp [a])
  rw [hNA, one_apply_eq] at e1
  rw [hNA, one_apply_ne (Ne.symm hbc)] at e2
  rw [hNA, one_apply_ne (Ne.symm hac)] at e3
  rw [Aac, Abc, Acc] at e1
  rw [Aab, Abb, Acb] at e2
  rw [Aaa, Aba, Aca] at e3
  have hprod : (T (i + 2) 2 : ℤ) * (T (i + 1) 2 : ℤ) = 0 := by
    rcases even_or_odd i with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [T2odd (i + 1) (by omega) (by omega)]; simp
    · rw [T2odd (i + 2) (by omega) (by omega)]; simp
  rw [T3 (i + 2) (by omega), A137719_eq i] at *
  show N c a = _
  have hrw : (i + 2 - 1) / 2 = (i + 1) / 2 := by omega
  rw [hrw] at e3
  simp only [cast_add, cast_ite, cast_one, cast_zero] at e3
  linear_combination (-1 : ℤ) * e3 + (T (i + 1) 2 : ℤ) * e2 +
    ((if 3 ∣ i + 2 then (1 : ℤ) else 0) + (((i + 1) / 2 : ℕ) : ℤ)) * e1 + N c c * hprod
