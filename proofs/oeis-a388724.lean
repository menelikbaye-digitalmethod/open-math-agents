import OMAStatements.S_oeis_a388724
import Mathlib

namespace OMA.P388724
open OMA.S_oeis_a388724

theorem ssd_append (ys : List ℕ) (k : ℕ) :
    StrictlySuperdiagonal (ys ++ [k]) ↔ StrictlySuperdiagonal ys ∧ ys.length + 1 < k := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · have h1 := h i (by simp; omega)
      rwa [List.getElem_append_left hi] at h1
    · have h1 := h ys.length (by simp)
      simpa using h1
  · rintro ⟨h1, h2⟩ i hi
    by_cases hi' : i < ys.length
    · rw [List.getElem_append_left hi']
      exact h1 i hi'
    · have h3 : i = ys.length := by
        simp at hi
        omega
      subst h3
      simpa using h2

theorem pw_append (ys : List ℕ) (k : ℕ) :
    (ys ++ [k]).Pairwise (· ≤ ·) ↔ ys.Pairwise (· ≤ ·) ∧ ∀ a ∈ ys, a ≤ k := by
  simp [List.pairwise_append]

/-- The lists of length m + 1 with last entry k, weakly increasing and strictly superdiagonal. -/
def G : ℕ → ℕ → Finset (List ℕ)
  | 0, k => if 2 ≤ k then {[k]} else ∅
  | m + 1, k => if m + 3 ≤ k then
      (Finset.range (k + 1)).biUnion (fun j => (G m j).image (fun l => l ++ [k])) else ∅

theorem mem_G (m : ℕ) : ∀ (k : ℕ) (l : List ℕ), l ∈ G m k ↔
    ∃ ys, l = ys ++ [k] ∧ ys.length = m ∧ l.Pairwise (· ≤ ·) ∧ StrictlySuperdiagonal l := by
  induction m with
  | zero =>
    intro k l
    constructor
    · intro h
      by_cases hk : 2 ≤ k
      · simp only [G, if_pos hk, Finset.mem_singleton] at h
        subst h
        refine ⟨[], by simp, rfl, by simp, ?_⟩
        intro i hi
        simp at hi
        subst hi
        simp
        omega
      · simp [G, if_neg hk] at h
    · rintro ⟨ys, rfl, hlen, -, hs⟩
      have hys : ys = [] := List.length_eq_zero_iff.mp hlen
      subst hys
      have h1 := hs 0 (by simp)
      have hk : 2 ≤ k := by
        simp at h1
        omega
      simp [G, if_pos hk]
  | succ m ih =>
    intro k l
    constructor
    · intro h
      by_cases hk : m + 3 ≤ k
      · simp only [G, if_pos hk, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at h
        obtain ⟨j, hj, l', hl', rfl⟩ := h
        obtain ⟨zs, rfl, hlen, hp, hs⟩ := (ih j l').mp hl'
        refine ⟨zs ++ [j], rfl, by simp [hlen], ?_, ?_⟩
        · rw [pw_append]
          refine ⟨hp, ?_⟩
          intro a ha
          rw [pw_append] at hp
          rcases List.mem_append.mp ha with h1 | h1
          · exact (hp.2 a h1).trans (by omega)
          · simp at h1
            omega
        · rw [ssd_append]
          refine ⟨hs, ?_⟩
          simp [hlen]
          omega
      · simp [G, if_neg hk] at h
    · rintro ⟨ys, rfl, hlen, hp, hs⟩
      rw [ssd_append] at hs
      rw [pw_append] at hp
      have hk : m + 3 ≤ k := by omega
      have hne : ys ≠ [] := by
        intro h0
        subst h0
        simp at hlen
      obtain ⟨zs, j, rfl⟩ : ∃ zs j, ys = zs ++ [j] := by
        rcases List.eq_nil_or_concat ys with h0 | ⟨zs, j, h0⟩
        · exact absurd h0 hne
        · exact ⟨zs, j, by simpa using h0⟩
      have hjk : j ≤ k := hp.2 j (by simp)
      simp only [G, if_pos hk, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      refine ⟨j, by omega, zs ++ [j], ?_, rfl⟩
      rw [ih]
      refine ⟨zs, rfl, ?_, hp.1, hs.1⟩
      simp at hlen
      exact hlen

theorem last_G {m k : ℕ} {l : List ℕ} (h : l ∈ G m k) : l.getLast? = some k := by
  obtain ⟨ys, rfl, -⟩ := (mem_G m k l).mp h
  simp

theorem len_G {m k : ℕ} {l : List ℕ} (h : l ∈ G m k) : l.length = m + 1 := by
  obtain ⟨ys, rfl, hl, -⟩ := (mem_G m k l).mp h
  simp [hl]

/-- The numbers of such lists. -/
def Nf : ℕ → ℕ → ℕ
  | 0, k => if 2 ≤ k then 1 else 0
  | m + 1, k => if m + 3 ≤ k then ∑ j ∈ Finset.range (k + 1), Nf m j else 0

theorem card_G (m : ℕ) : ∀ k : ℕ, (G m k).card = Nf m k := by
  induction m with
  | zero =>
    intro k
    by_cases hk : 2 ≤ k
    · simp [G, Nf, if_pos hk]
    · simp [G, Nf, if_neg hk]
  | succ m ih =>
    intro k
    by_cases hk : m + 3 ≤ k
    · simp only [G, Nf, if_pos hk]
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.card_image_of_injective _ (List.append_left_injective [k])]
        exact ih j
      · intro j _ j' _ hjj'
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro l h1 h2
        simp only [Finset.mem_image] at h1 h2
        obtain ⟨a, ha, rfl⟩ := h1
        obtain ⟨b, hb, hab⟩ := h2
        have hab' : b = a := List.append_left_injective [k] hab
        subst hab'
        have e1 := last_G ha
        have e2 := last_G hb
        rw [e1] at e2
        exact hjj' (Option.some.inj e2)
    · simp [G, Nf, if_neg hk]

/-- All lists counted in column k. -/
def Gall (k : ℕ) : Finset (List ℕ) := (Finset.range k).biUnion (fun m => G m k)

theorem card_Gall (k : ℕ) : (Gall k).card = ∑ m ∈ Finset.range k, Nf m k := by
  unfold Gall
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl (fun m _ => card_G m k)
  · intro m _ m' _ hmm'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l h1 h2
    have e1 := len_G h1
    have e2 := len_G h2
    omega

theorem mem_Gall (k : ℕ) (l : List ℕ) : l ∈ Gall k ↔
    (l.Pairwise (· ≤ ·) ∧ (∀ x ∈ l, 0 < x)) ∧ StrictlySuperdiagonal l ∧ k ∈ l ∧ ∀ x ∈ l, x ≤ k := by
  simp only [Gall, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨m, hm, h⟩
    obtain ⟨ys, rfl, hlen, hp, hs⟩ := (mem_G m k l).mp h
    refine ⟨⟨hp, ?_⟩, hs, by simp, ?_⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have := hs i hi
      omega
    · rw [pw_append] at hp
      intro x hx
      rcases List.mem_append.mp hx with h1 | h1
      · exact hp.2 x h1
      · simp at h1
        omega
  · rintro ⟨⟨hp, -⟩, hs, hk, hle⟩
    have hne : l ≠ [] := by
      intro h0
      subst h0
      simp at hk
    obtain ⟨zs, j, rfl⟩ : ∃ zs j, l = zs ++ [j] := by
      rcases List.eq_nil_or_concat l with h0 | ⟨zs, j, h0⟩
      · exact absurd h0 hne
      · exact ⟨zs, j, by simpa using h0⟩
    have hjk : j = k := by
      have h1 : j ≤ k := hle j (by simp)
      have h2 : k ≤ j := by
        rw [pw_append] at hp
        rcases List.mem_append.mp hk with h3 | h3
        · exact hp.2 k h3
        · simp at h3
          omega
      omega
    subst hjk
    have hs' := (ssd_append zs j).mp hs
    refine ⟨zs.length, by omega, ?_⟩
    rw [mem_G]
    exact ⟨zs, rfl, rfl, hp, hs⟩

theorem T_eq (n k : ℕ) : T n k = ((Gall k).filter (fun l => l.sum = n)).card := by
  unfold T
  rw [← Set.ncard_coe_finset]
  congr 1
  ext l
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, mem_Gall, IsReversedPartition]
  tauto

theorem colsum (k : ℕ) : ∑' n : ℕ, T n k = ∑ m ∈ Finset.range k, Nf m k := by
  rw [← card_Gall]
  rw [tsum_eq_sum (s := (Gall k).image List.sum)]
  · rw [Finset.card_eq_sum_card_image List.sum (Gall k)]
    exact Finset.sum_congr rfl (fun n _ => T_eq n k)
  · intro n hn
    rw [T_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro l hl hsum
    exact hn (Finset.mem_image.mpr ⟨l, hl, hsum⟩)

/-! Arithmetic of the ballot numbers. -/

/-- d K m is the ballot number counting lists of length m + 1 with last entry K + 1. -/
def d (K m : ℕ) : ℤ := ((K + m).choose K : ℤ) - ((K + m).choose (K + 1) : ℤ)

theorem Nf_zero (m : ℕ) (k : ℕ) (h : k ≤ m + 1) : Nf m k = 0 := by
  cases m with
  | zero => simp [Nf]; omega
  | succ m => simp [Nf]; omega

theorem d_pascal (K m : ℕ) : d K (m + 1) + d (K + 1) m = d (K + 1) (m + 1) := by
  unfold d
  have e1 : K + 1 + (m + 1) = (K + m + 1) + 1 := by ring
  have e2 : K + (m + 1) = K + m + 1 := by ring
  have e3 : K + 1 + m = K + m + 1 := by ring
  rw [e1, e2, e3, Nat.choose_succ_succ' (K + m + 1) K, Nat.choose_succ_succ' (K + m + 1) (K + 1)]
  push_cast
  ring

theorem Nf_eq (m : ℕ) : ∀ K : ℕ, m + 1 ≤ K → (Nf m (K + 1) : ℤ) = d K m := by
  induction m with
  | zero =>
    intro K hK
    have h2 : 2 ≤ K + 1 := by omega
    simp [Nf, d]
    omega
  | succ m ih =>
    have key : ∀ K : ℕ, m ≤ K →
        ((∑ j ∈ Finset.range (K + 2), Nf m j : ℕ) : ℤ) = d K (m + 1) := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base =>
        have h0 : ∑ j ∈ Finset.range (m + 2), Nf m j = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [Finset.mem_range] at hj
          exact Nf_zero m j (by omega)
        rw [h0]
        unfold d
        have e : m + (m + 1) = 2 * m + 1 := by ring
        rw [e, Nat.choose_symm_half]
        simp
      | succ K hK ihK =>
        rw [Finset.sum_range_succ]
        push_cast
        push_cast at ihK
        rw [ihK, ih (K + 1) (by omega)]
        exact d_pascal K m
    intro K hK
    have h3 : m + 3 ≤ K + 1 := by omega
    have e : Nf (m + 1) (K + 1) = ∑ j ∈ Finset.range (K + 2), Nf m j := by
      rw [Nf, if_pos h3]
    rw [e]
    exact key K (by omega)

theorem d_sum (K M : ℕ) : ∑ m ∈ Finset.range M, d K m =
    ((K + M).choose (K + 1) : ℤ) - ((K + M).choose (K + 2) : ℤ) := by
  induction M with
  | zero => simp [Nat.choose_eq_zero_of_lt]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    unfold d
    have e : K + (M + 1) = K + M + 1 := by ring
    rw [e, Nat.choose_succ_succ' (K + M) K, Nat.choose_succ_succ' (K + M) (K + 1)]
    push_cast
    ring

theorem Nf_sum (K : ℕ) : ((∑ m ∈ Finset.range (K + 1), Nf m (K + 1) : ℕ) : ℤ) =
    ((2 * K).choose (K + 1) : ℤ) - ((2 * K).choose (K + 2) : ℤ) := by
  rw [Finset.sum_range_succ, Nf_zero K (K + 1) (by omega)]
  push_cast
  rw [add_zero]
  have h1 : ∑ m ∈ Finset.range K, (Nf m (K + 1) : ℤ) = ∑ m ∈ Finset.range K, d K m := by
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [Finset.mem_range] at hm
    exact Nf_eq m K (by omega)
  rw [h1, d_sum]
  have e : K + K = 2 * K := by ring
  rw [e]

theorem a_eq (K : ℕ) : (A000245 K : ℤ) =
    ((2 * K).choose (K + 1) : ℤ) - ((2 * K).choose (K + 2) : ℤ) := by
  cases K with
  | zero => simp [A000245]
  | succ n =>
    have hX : (2 * (n + 1)).choose (n + 2) * (n + 2).factorial * n.factorial
        = (2 * (n + 1)).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (n := 2 * (n + 1)) (k := n + 2) (by omega)
      have e : 2 * (n + 1) - (n + 2) = n := by omega
      rwa [e] at this
    have hY : (2 * (n + 1)).choose (n + 3) * (n + 3) = (2 * (n + 1)).choose (n + 2) * n := by
      have := Nat.choose_succ_right_eq (2 * (n + 1)) (n + 2)
      have e : 2 * (n + 1) - (n + 2) = n := by omega
      rwa [e] at this
    have hle : (2 * (n + 1)).choose (n + 3) ≤ (2 * (n + 1)).choose (n + 2) := by
      have h1 : (2 * (n + 1)).choose (n + 3) * (n + 3) ≤ (2 * (n + 1)).choose (n + 2) * (n + 3) := by
        rw [hY]
        exact Nat.mul_le_mul_left _ (by omega)
      exact Nat.le_of_mul_le_mul_right h1 (by omega)
    obtain ⟨Z, hZ⟩ := Nat.exists_eq_add_of_le hle
    have hA : A000245 (n + 1) = Z := by
      have e1 : A000245 (n + 1) =
          3 * (2 * (n + 1)).factorial / ((n + 3).factorial * n.factorial) := by
        simp [A000245]
      rw [e1]
      apply Nat.div_eq_of_eq_mul_left
      · positivity
      · have hZ3 : Z * (n + 3) = 3 * (2 * (n + 1)).choose (n + 2) := by
          zify at hY hZ ⊢
          linear_combination (-1 : ℤ) * hY - ((n : ℤ) + 3) * hZ
        rw [← hX, Nat.factorial_succ (n + 2)]
        zify at hZ3 ⊢
        linear_combination (-(((n + 2).factorial : ℤ) * (n.factorial : ℤ))) * hZ3
    rw [hA, show n + 1 + 1 = n + 2 from rfl, show n + 1 + 2 = n + 3 from rfl, hZ]
    push_cast
    ring

end OMA.P388724

theorem OMA.solution : type_of% @OMA.S_oeis_a388724.main := by
  intro k hk
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  rw [OMA.P388724.colsum]
  have h := OMA.P388724.Nf_sum K
  rw [← OMA.P388724.a_eq] at h
  rw [Nat.add_sub_cancel]
  exact_mod_cast h
