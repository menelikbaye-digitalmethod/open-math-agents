import OMAStatements.S_oeis_a183909
import Mathlib

/-!
# A183909: Barker's g.f. and recurrence for nondecreasing arrangements in 0..6

The method is the one of the A183911 proof in this repository (multiplicity vectors, capped
series and a Kronecker check), specialised to numbers 0..6 and sums mod 7.

An arrangement only matters through the multiplicities c(0), ..., c(6) of its numbers, and each
number v present is the sum mod 7 of two other copies exactly when some a, b with a + b = v mod 7
have enough copies besides the one of v. That test only depends on min(c(0), 3) and min(c(v), 2)
for v ≠ 0 (2916 capped vectors). Summing the capped series and multiplying by (1 - x)^7 gives a
polynomial of degree at most 28 with coefficients at most 2^7 in absolute value, identified with
(1 - x)^7 + x^3 (1 - 6x + ... + 4x^9) through its value at x = 2^30.
-/

namespace OMA.P183909

open OMA.S_oeis_a183909 PowerSeries
/-! ### The test on multiplicities -/

/-- All of p 0, ..., p (n - 1). -/
def allN (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => p n && allN p n

/-- One of p 0, ..., p (n - 1). -/
def anyN (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => p n || anyN p n

/-- With c x copies of each number x, a copy of v is a + b mod 7, b = (v - a) mod 7, with two
other copies of a and b. -/
def availN (c : ℕ → ℕ) (v a : ℕ) : Bool :=
  if a = (v + 7 - a) % 7 then decide (2 ≤ c a - (if a = v then 1 else 0))
  else decide (1 ≤ c a - (if a = v then 1 else 0)) &&
    decide (1 ≤ c ((v + 7 - a) % 7) - (if (v + 7 - a) % 7 = v then 1 else 0))

/-- Every number present is the sum mod 7 of two other copies. -/
def QBn (c : ℕ → ℕ) : Bool :=
  allN (fun v => decide (c v = 0) || anyN (fun a => availN c v a) 7) 7

lemma allN_iff (p : ℕ → Bool) (n : ℕ) : allN p n = true ↔ ∀ v < n, p v = true := by
  induction n with
  | zero => simp [allN]
  | succ n ih =>
    simp only [allN, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ v hv
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h | rfl
      · exact h2 v h
      · exact h1
    · intro h
      exact ⟨h n (by omega), fun v hv => h v (by omega)⟩

lemma anyN_iff (p : ℕ → Bool) (n : ℕ) : anyN p n = true ↔ ∃ v < n, p v = true := by
  induction n with
  | zero => simp [anyN]
  | succ n ih =>
    simp only [anyN, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨v, hv, h⟩)
      · exact ⟨n, by omega, h⟩
      · exact ⟨v, by omega, h⟩
    · rintro ⟨v, hv, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h' | rfl
      · exact Or.inr ⟨v, h', h⟩
      · exact Or.inl h

lemma QBn_iff (c : ℕ → ℕ) : QBn c = true ↔
    ∀ v < 7, c v = 0 ∨ ∃ a < 7, availN c v a = true := by
  simp only [QBn, allN_iff, Bool.or_eq_true, decide_eq_true_eq, anyN_iff]

lemma QBn_congr (c c' : ℕ → ℕ) (h : ∀ v < 7, c v = c' v) : QBn c = QBn c' := by
  have hav : ∀ v < 7, ∀ a < 7, availN c v a = availN c' v a := by
    intro v hv a ha
    simp only [availN, h a ha, h ((v + 7 - a) % 7) (Nat.mod_lt _ (by norm_num))]
  apply Bool.eq_iff_iff.mpr
  rw [QBn_iff, QBn_iff]
  constructor
  · intro H v hv
    rcases H v hv with h1 | ⟨a, ha, h2⟩
    · exact Or.inl (by rw [← h v hv]; exact h1)
    · exact Or.inr ⟨a, ha, by rw [← hav v hv a ha]; exact h2⟩
  · intro H v hv
    rcases H v hv with h1 | ⟨a, ha, h2⟩
    · exact Or.inl (by rw [h v hv]; exact h1)
    · exact Or.inr ⟨a, ha, by rw [hav v hv a ha]; exact h2⟩

/-- Only 0 can need three copies of itself (0 = 0 + 0); other numbers need at most two. -/
def capv (v : ℕ) : ℕ := if v = 0 then 3 else 2

lemma availN_cap (c : ℕ → ℕ) (v a : ℕ) (_hv : v < 7) (ha : a < 7) :
    availN (fun x => min (c x) (capv x)) v a = availN c v a := by
  simp only [availN, capv]
  apply Bool.eq_iff_iff.mpr
  split_ifs <;> simp only [decide_eq_true_eq, Bool.and_eq_true] <;> omega

lemma QBn_cap (c : ℕ → ℕ) : QBn (fun x => min (c x) (capv x)) = QBn c := by
  apply Bool.eq_iff_iff.mpr
  rw [QBn_iff, QBn_iff]
  have h0 : ∀ v, min (c v) (capv v) = 0 ↔ c v = 0 := by
    intro v; simp only [capv]; split_ifs <;> omega
  constructor
  · intro H v hv
    rcases H v hv with h1 | ⟨a, ha, h2⟩
    · exact Or.inl ((h0 v).mp h1)
    · exact Or.inr ⟨a, ha, by rw [← availN_cap c v a hv ha]; exact h2⟩
  · intro H v hv
    rcases H v hv with h1 | ⟨a, ha, h2⟩
    · exact Or.inl ((h0 v).mpr h1)
    · exact Or.inr ⟨a, ha, by rw [availN_cap c v a hv ha]; exact h2⟩

/-! ### From arrangements to multiplicities -/

/-- The number of positions of s holding the number v. -/
def cnt {N : ℕ} (s : Fin N → Fin 7) (v : ℕ) : ℕ :=
  (Finset.univ.filter fun i => (s i : ℕ) = v).card

lemma cnt_split {N : ℕ} (s : Fin N → Fin 7) (i : Fin N) (x : ℕ) :
    cnt s x = (Finset.univ.filter fun j => j ≠ i ∧ (s j : ℕ) = x).card +
      if (s i : ℕ) = x then 1 else 0 := by
  unfold cnt
  split_ifs with h
  · have e : Finset.univ.filter (fun j => (s j : ℕ) = x) =
        insert i (Finset.univ.filter fun j => j ≠ i ∧ (s j : ℕ) = x) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hj
        by_cases hji : j = i
        · exact Or.inl hji
        · exact Or.inr ⟨hji, hj⟩
      · rintro (rfl | ⟨_, hj⟩)
        · exact h
        · exact hj
    rw [e, Finset.card_insert_of_notMem (by simp)]
  · rw [add_zero]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj
      refine ⟨?_, hj⟩
      rintro rfl
      exact h hj
    · exact fun hj => hj.2

lemma avail_sem {N : ℕ} (s : Fin N → Fin 7) (i : Fin N) (a : ℕ) :
    availN (cnt s) (s i) a = true ↔ ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      (s j : ℕ) = a ∧ (s k : ℕ) = ((s i : ℕ) + 7 - a) % 7 := by
  have hA : ∀ x, cnt s x - (if x = (s i : ℕ) then 1 else 0) =
      (Finset.univ.filter fun j => j ≠ i ∧ (s j : ℕ) = x).card := by
    intro x
    rw [cnt_split s i x]
    by_cases h : x = (s i : ℕ)
    · rw [if_pos h, if_pos h.symm]; omega
    · rw [if_neg h, if_neg (Ne.symm h)]; omega
  unfold availN
  rw [hA, hA]
  split_ifs with hab
  · rw [decide_eq_true_eq]
    constructor
    · intro h2
      obtain ⟨j, k, hj, hk, hjk⟩ := Finset.one_lt_card_iff.mp
        (show 1 < (Finset.univ.filter fun j => j ≠ i ∧ (s j : ℕ) = a).card by omega)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
      exact ⟨j, k, hj.1, hk.1, hjk, hj.2, by rw [hk.2]; exact hab⟩
    · rintro ⟨j, k, hj, hk, hjk, hsj, hsk⟩
      have : 1 < (Finset.univ.filter fun j => j ≠ i ∧ (s j : ℕ) = a).card :=
        Finset.one_lt_card_iff.mpr ⟨j, k, by simp [hj, hsj], by simp [hk, hsk, ← hab], hjk⟩
      omega
  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨j, hj⟩ := Finset.card_pos.mp
        (show 0 < (Finset.univ.filter fun j => j ≠ i ∧ (s j : ℕ) = a).card by omega)
      obtain ⟨k, hk⟩ := Finset.card_pos.mp
        (show 0 < (Finset.univ.filter fun j => j ≠ i ∧
          (s j : ℕ) = ((s i : ℕ) + 7 - a) % 7).card by omega)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
      refine ⟨j, k, hj.1, hk.1, ?_, hj.2, hk.2⟩
      rintro rfl
      exact hab (hj.2.symm.trans hk.2)
    · rintro ⟨j, k, hj, hk, _, hsj, hsk⟩
      have h1 : 0 < (Finset.univ.filter fun j' => j' ≠ i ∧ (s j' : ℕ) = a).card :=
        Finset.card_pos.mpr ⟨j, by simp [hj, hsj]⟩
      have h2 : 0 < (Finset.univ.filter fun j' => j' ≠ i ∧
          (s j' : ℕ) = ((s i : ℕ) + 7 - a) % 7).card :=
        Finset.card_pos.mpr ⟨k, by simp [hk, hsk]⟩
      omega

lemma good_iff {N : ℕ} (s : Fin N → Fin 7) :
    (∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      (s i : ℕ) = ((s j : ℕ) + (s k : ℕ)) % 7) ↔ QBn (cnt s) = true := by
  rw [QBn_iff]
  have hP : ∀ i : Fin N, (∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      (s i : ℕ) = ((s j : ℕ) + (s k : ℕ)) % 7) ↔ ∃ a < 7, availN (cnt s) (s i) a = true := by
    intro i
    simp only [avail_sem]
    constructor
    · rintro ⟨j, k, hj, hk, hjk, he⟩
      have := (s i).is_lt
      have := (s j).is_lt
      have := (s k).is_lt
      exact ⟨s j, (s j).is_lt, j, k, hj, hk, hjk, rfl, by omega⟩
    · rintro ⟨a, ha, j, k, hj, hk, hjk, hsj, hsk⟩
      have := (s i).is_lt
      exact ⟨j, k, hj, hk, hjk, by omega⟩
  constructor
  · intro H v hv
    by_cases h0 : cnt s v = 0
    · exact Or.inl h0
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      right
      rw [← hi]
      exact (hP i).mp (H i)
  · intro H i
    rw [hP]
    rcases H (s i) (s i).is_lt with h0 | h
    · exfalso
      have : 0 < cnt s (s i) := Finset.card_pos.mpr ⟨i, by simp⟩
      omega
    · exact h

/-! ### Arrangements and multiplicity vectors -/

/-- The multiplicities of the numbers of s, as a finitely supported function. -/
noncomputable def mult {N : ℕ} (s : Fin N → Fin 7) : Fin 7 →₀ ℕ :=
  Multiset.toFinsupp (Multiset.map s Finset.univ.val)

/-- A multiplicity vector read on ℕ (zero from 7 on). -/
def fz (f : Fin 7 →₀ ℕ) (v : ℕ) : ℕ := if h : v < 7 then f ⟨v, h⟩ else 0

lemma mult_apply {N : ℕ} (s : Fin N → Fin 7) (v : Fin 7) : mult s v = cnt s v := by
  rw [mult, Multiset.toFinsupp_apply, Multiset.count_map, cnt, ← Finset.filter_val,
    Finset.card_val]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
  exact eq_comm

lemma QBn_mult {N : ℕ} (s : Fin N → Fin 7) : QBn (fz (mult s)) = QBn (cnt s) := by
  apply QBn_congr
  intro v hv
  rw [fz, dif_pos hv, mult_apply]

lemma sum_mult {N : ℕ} (s : Fin N → Fin 7) : ∑ v, mult s v = N := by
  have := Multiset.toFinsupp_sum_eq (Multiset.map s Finset.univ.val)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  simp only [id] at this
  rw [mult, this, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]

lemma mult_inj {N : ℕ} (s s' : Fin N → Fin 7) (hs : Monotone s) (hs' : Monotone s')
    (h : mult s = mult s') : s = s' := by
  have h1 : Multiset.map s Finset.univ.val = Multiset.map s' Finset.univ.val :=
    Multiset.toFinsupp.injective h
  rw [Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe] at h1
  exact List.ofFn_injective (h1.eq_of_sortedLE hs.sortedLE_ofFn hs'.sortedLE_ofFn)

lemma card_good (N : ℕ) :
    (Finset.univ.filter fun s : Fin N → Fin 7 => OMA.S_oeis_a183909.Good s).card =
      (((Finset.univ : Finset (Fin 7)).finsuppAntidiag N).filter
        fun f => QBn (fz f) = true).card := by
  apply Finset.card_bij (fun s _ => mult s)
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rw [Finset.mem_filter, Finset.mem_finsuppAntidiag, QBn_mult, ← good_iff]
    exact ⟨⟨sum_mult s, Finset.subset_univ _⟩, hs.2⟩
  · intro s hs s' hs' h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs hs'
    exact mult_inj s s' (fun a b hab => hs.1 a b hab) (fun a b hab => hs'.1 a b hab) h
  · intro f hf
    rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hf
    obtain ⟨⟨hsum, -⟩, hq⟩ := hf
    have hM : (Finsupp.toMultiset f).card = N := by
      rw [Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact hsum
    set L := (Finsupp.toMultiset f).sort (· ≤ ·) with hLdef
    have hL : L.length = N := by rw [hLdef, Multiset.length_sort, hM]
    set s : Fin N → Fin 7 := fun i => L.get (Fin.cast hL.symm i) with hsdef
    have hofn : List.ofFn s = L := by
      rw [List.ofFn_congr hL.symm s]
      exact List.ofFn_get L
    have hmono : Monotone s := by
      rw [← List.sortedLE_ofFn_iff, hofn, List.sortedLE_iff_pairwise]
      exact Multiset.pairwise_sort _ _
    have hmult : mult s = f := by
      rw [mult, Fin.univ_val_map, hofn, hLdef, Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]
    refine ⟨s, ?_, hmult⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun a b hab => hmono hab, ?_⟩
    rw [good_iff, ← QBn_mult, hmult]
    exact hq

/-! ### Generating functions of capped multiplicities -/

/-- Number of values a capped multiplicity of v can take. -/
def nn (i : Fin 7) : ℕ := capv i + 1

/-- A capped multiplicity vector read on ℕ. -/
def τz (τ : (i : Fin 7) → Fin (nn i)) (v : ℕ) : ℕ := if h : v < 7 then τ ⟨v, h⟩ else 0

/-- The series of the multiplicities r of v whose cap is j. -/
noncomputable def hs (v j : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun r => if min r (capv v) = j then 1 else 0

/-- The capped multiplicity vector of f. -/
def capτ (f : Fin 7 →₀ ℕ) : (i : Fin 7) → Fin (nn i) :=
  fun i => ⟨min (f i) (capv i), by simp only [nn]; omega⟩

/-- The series of the numbers of admissible multiplicity vectors, by their capped vector. -/
noncomputable def GS : PowerSeries ℤ :=
  ∑ τ : (i : Fin 7) → Fin (nn i), if QBn (τz τ) = true then ∏ i : Fin 7, hs i (τ i) else 0

lemma coeff_GS (N : ℕ) : PowerSeries.coeff N GS =
    ((((Finset.univ : Finset (Fin 7)).finsuppAntidiag N).filter
        fun f => QBn (fz f) = true).card : ℤ) := by
  rw [GS, map_sum]
  have h1 : ∀ τ : (i : Fin 7) → Fin (nn i), PowerSeries.coeff N
      (if QBn (τz τ) = true then ∏ i : Fin 7, hs i (τ i) else 0) =
      ∑ f ∈ (Finset.univ : Finset (Fin 7)).finsuppAntidiag N,
        if QBn (τz τ) = true ∧ capτ f = τ then (1 : ℤ) else 0 := by
    intro τ
    split_ifs with hq
    · rw [PowerSeries.coeff_prod]
      apply Finset.sum_congr rfl
      intro f _
      simp only [hs, PowerSeries.coeff_mk]
      rw [Finset.prod_boole]
      congr 1
      apply propext
      simp only [Finset.mem_univ, true_implies, hq, true_and]
      constructor
      · intro h
        funext i
        exact Fin.ext (h i)
      · intro h i
        rw [← h]
        rfl
    · simp [hq]
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro f _
  have h2 : ∀ τ : (i : Fin 7) → Fin (nn i),
      (QBn (τz τ) = true ∧ capτ f = τ) ↔ (τ = capτ f ∧ QBn (fz f) = true) := by
    intro τ
    constructor
    · rintro ⟨hq, rfl⟩
      refine ⟨rfl, ?_⟩
      rw [← QBn_cap, ← hq]
      apply QBn_congr
      intro v hv
      simp [τz, fz, dif_pos hv, capτ]
    · rintro ⟨rfl, hq⟩
      refine ⟨?_, rfl⟩
      rw [← hq, ← QBn_cap (fz f)]
      apply QBn_congr
      intro v hv
      simp [τz, fz, dif_pos hv, capτ]
  simp_rw [h2, ite_and]
  rw [Finset.sum_ite_eq']
  simp

/-! ### Clearing the denominator -/

/-- (1 - x) times the series `hs v j`, a polynomial. -/
noncomputable def hp (v j : ℕ) : Polynomial ℤ :=
  if j < capv v then Polynomial.X ^ j - Polynomial.X ^ (j + 1) else Polynomial.X ^ j

lemma one_sub_X_mul_hs (v j : ℕ) (hj : j ≤ capv v) :
    (1 - PowerSeries.X) * hs v j = (hp v j : PowerSeries ℤ) := by
  ext r
  rw [sub_mul, one_mul, map_sub, Polynomial.coeff_coe]
  cases r with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, sub_zero, hs, PowerSeries.coeff_mk, hp]
    have := capv v
    split_ifs <;> simp [Polynomial.coeff_X_pow] <;> omega
  | succ r =>
    rw [PowerSeries.coeff_succ_X_mul, hs, PowerSeries.coeff_mk, PowerSeries.coeff_mk, hp]
    split_ifs <;> simp [Polynomial.coeff_X_pow] <;> omega

/-- The numerator: the sum over admissible capped vectors of the cleared products. -/
noncomputable def Ptot : Polynomial ℤ :=
  ∑ τ : (i : Fin 7) → Fin (nn i), if QBn (τz τ) = true then ∏ i : Fin 7, hp i (τ i) else 0

lemma GS_mul : GS * (1 - PowerSeries.X) ^ 7 = (Ptot : PowerSeries ℤ) := by
  have h9 : (1 - PowerSeries.X : PowerSeries ℤ) ^ 7 = ∏ _i : Fin 7, (1 - PowerSeries.X) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h9, GS, Finset.sum_mul, Ptot, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  apply Finset.sum_congr rfl
  intro τ _
  split_ifs
  · rw [map_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [mul_comm, Polynomial.coeToPowerSeries.ringHom_apply,
      one_sub_X_mul_hs i (τ i) (by have := (τ i).is_lt; simp only [nn] at this; omega)]
  · simp

/-! ### A polynomial with small coefficients is fixed by one value -/

lemma kron (B : ℤ) (hB : 0 < B) : ∀ (d : ℕ) (p : Polynomial ℤ), p.natDegree < d →
    (∀ k, |p.coeff k| < B) → p.eval B = 0 → p = 0 := by
  intro d
  induction d with
  | zero => intro p hd; omega
  | succ d ih =>
    intro p hd hc he
    have hdec := Polynomial.divX_mul_X_add p
    have e2 : p.divX.eval B * B + p.coeff 0 = 0 := by
      rw [← he]
      conv_rhs => rw [← hdec]
      simp
    have h0 : p.coeff 0 = 0 :=
      Int.eq_zero_of_abs_lt_dvd ⟨-p.divX.eval B, by linarith⟩ (hc 0)
    by_cases hp0 : p.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hp0, h0, map_zero]
    · have h1 : p.divX.eval B = 0 := by
        rw [h0, add_zero] at e2
        exact (mul_eq_zero.mp e2).resolve_right hB.ne'
      have hq : p.divX = 0 := ih _ (by rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega)
        (fun k => by rw [Polynomial.coeff_divX]; exact hc _) h1
      rw [← hdec, hq, h0]
      simp

lemma natDegree_hp (v j : ℕ) (hj : j ≤ 3) : (hp v j).natDegree ≤ 4 := by
  unfold hp
  split_ifs
  · refine (Polynomial.natDegree_sub_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow]
    omega
  · rw [Polynomial.natDegree_X_pow]
    omega

lemma coeff_hp_mul (v j : ℕ) (p : Polynomial ℤ) (M : ℤ) (hp' : ∀ k, |p.coeff k| ≤ M) (k : ℕ) :
    |(hp v j * p).coeff k| ≤ 2 * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hp' 0)
  unfold hp
  split_ifs
  · rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
    refine (abs_sub _ _).trans ?_
    have e : ∀ (c : Prop) [Decidable c] (k' : ℕ), |(if c then p.coeff k' else 0)| ≤ M := by
      intro c _ k'
      split_ifs
      · exact hp' _
      · simpa using hM
    linarith [e (j ≤ k) (k - j), e (j + 1 ≤ k) (k - (j + 1))]
  · rw [Polynomial.coeff_X_pow_mul']
    split_ifs
    · linarith [hp' (k - j)]
    · simp; linarith

lemma coeff_prod_hp (τ : (i : Fin 7) → Fin (nn i)) (s : Finset (Fin 7)) (k : ℕ) :
    |(∏ i ∈ s, hp i (τ i)).coeff k| ≤ 2 ^ s.card := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ, mul_comm _ 2]
    exact coeff_hp_mul _ _ _ _ ih k

lemma card_τ : Fintype.card ((i : Fin 7) → Fin (nn i)) = 2916 := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rfl

lemma coeff_Ptot (k : ℕ) : |Ptot.coeff k| ≤ 2916 * 128 := by
  rw [Ptot, Polynomial.finset_sum_coeff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ τ : (i : Fin 7) → Fin (nn i),
      |(if QBn (τz τ) = true then ∏ i : Fin 7, hp i (τ i) else 0).coeff k| ≤ 128 := by
    intro τ
    split_ifs
    · have := coeff_prod_hp τ Finset.univ k
      rw [Finset.card_univ, Fintype.card_fin] at this
      norm_num at this ⊢
      exact this
    · simp
  refine (Finset.sum_le_sum fun τ _ => this τ).trans ?_
  rw [Finset.sum_const, Finset.card_univ, card_τ]
  norm_num

lemma natDegree_Ptot : Ptot.natDegree ≤ 28 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro τ _
  split_ifs
  · refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum fun (i : Fin 7) _ => natDegree_hp i (τ i) (by
      have := (τ i).is_lt
      simp only [nn, capv] at this
      split_ifs at this <;> omega)).trans ?_
    simp
  · simp

/-- The numerator of the entry, times x^3, plus (1 - x)^7. -/
def pc (k : ℕ) : ℤ :=
  [1, -7, 21, -34, 29, 15, -25, -21, 3, 40, -16, -9, 4].getD k 0

/-- The polynomial with coefficients `pc`. -/
noncomputable def Pp : Polynomial ℤ :=
  ∑ k ∈ Finset.range 13, Polynomial.C (pc k) * Polynomial.X ^ k

lemma coeff_Pp (k : ℕ) : |Pp.coeff k| ≤ 400 := by
  rw [Pp, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · simp only [Finset.mem_range] at h
    interval_cases k <;> simp [pc] <;> norm_num
  · simp

lemma natDegree_Pp : Pp.natDegree ≤ 28 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  simp only [Finset.mem_range] at hk
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  omega

/-- The evaluation point. -/
def BB : ℤ := 2 ^ 30

lemma Ptot_eq (he : Ptot.eval BB = Pp.eval BB) : Ptot = Pp := by
  have := kron BB (by norm_num [BB]) 29 (Ptot - Pp)
    ((Polynomial.natDegree_sub_le _ _).trans_lt (by
      have := natDegree_Ptot
      have := natDegree_Pp
      omega))
    (fun k => by
      rw [Polynomial.coeff_sub]
      refine (abs_sub _ _).trans_lt ?_
      have := coeff_Ptot k
      have := coeff_Pp k
      norm_num [BB]
      linarith)
    (by rw [Polynomial.eval_sub, he, sub_self])
  exact sub_eq_zero.mp this

/-! ### The value at 2^30, computed -/

/-- (hp 0 j)(2^30). -/
def ev0 (j : ℕ) : ℤ :=
  if j = 0 then -1073741823 else if j = 1 then -1152921503533105152 else
    if j = 2 then -1237940038132458770292277248 else 1237940039285380274899124224

/-- (hp v j)(2^30) for v ≠ 0. -/
def ev1 (j : ℕ) : ℤ :=
  if j = 0 then -1073741823 else if j = 1 then -1152921503533105152 else 1152921504606846976

/-- The summand at a capped vector with entries d0, ..., d6. -/
def G7 (d0 d1 d2 d3 d4 d5 d6 : ℕ) : ℤ :=
  if QBn (fun v => if v = 0 then d0 else if v = 1 then d1 else if v = 2 then d2 else
      if v = 3 then d3 else if v = 4 then d4 else if v = 5 then d5 else d6) then
    ev0 d0 * ev1 d1 * ev1 d2 * ev1 d3 * ev1 d4 * ev1 d5 * ev1 d6
  else 0

/-- The summand at the capped vector with mixed-radix code t (radices 4, 3, ..., 3). -/
def F (t : ℕ) : ℤ :=
  G7 (t % 4) (t / 4 % 3) (t / 12 % 3) (t / 36 % 3) (t / 108 % 3) (t / 324 % 3) (t / 972 % 3)

/-- F a + F (a + 1) + ... + F (a + n - 1). -/
def loopSum (a : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => F a + loopSum (a + 1) n

lemma loopSum_eq (n : ℕ) : ∀ a, loopSum a n = ∑ l ∈ Finset.range n, F (a + l) := by
  induction n with
  | zero => intro a; rfl
  | succ n ih =>
    intro a
    rw [loopSum, ih, Finset.sum_range_succ', add_zero, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [show a + 1 + l = a + (l + 1) by omega]

lemma range_split (f : ℕ → ℤ) (n m : ℕ) : ∑ t ∈ Finset.range (n * m), f t =
    ∑ h ∈ Finset.range m, ∑ l ∈ Finset.range n, f (n * h + l) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- The place values of the mixed-radix code. -/
def Wv : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 12
  | 3 => 36
  | 4 => 108
  | 5 => 324
  | _ => 972

/-- The capped vector with code t. -/
def dτ (t : ℕ) : (i : Fin 7) → Fin (nn i) :=
  fun i => ⟨t / Wv i % nn i, Nat.mod_lt _ (by simp [nn])⟩

lemma dτ_inj : Function.Injective (fun t : Fin 2916 => dτ t) := by
  intro t t' h
  have hd : ∀ i : Fin 7, (t : ℕ) / Wv i % nn i = (t' : ℕ) / Wv i % nn i :=
    fun i => congrArg Fin.val (congrFun h i)
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  have h3 := hd 3
  have h4 := hd 4
  have h5 := hd 5
  have h6 := hd 6
  simp only [nn, capv, Wv, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2 h3 h4 h5 h6
  norm_num at h0 h1 h2 h3 h4 h5 h6
  apply Fin.ext
  have := t.is_lt
  have := t'.is_lt
  omega

lemma dτ_bij : Function.Bijective (fun t : Fin 2916 => dτ t) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨dτ_inj, by rw [Fintype.card_fin, card_τ]⟩

lemma eval_hp0 (j : ℕ) (hj : j < 4) : (hp 0 j).eval BB = ev0 j := by
  interval_cases j <;> simp [hp, capv, ev0, BB]

lemma eval_hp1 (v j : ℕ) (hv : v ≠ 0) (hj : j < 3) : (hp v j).eval BB = ev1 j := by
  interval_cases j <;> simp [hp, capv, hv, ev1, BB]

lemma eval_Ptot : Ptot.eval BB = ∑ t ∈ Finset.range 2916, F t := by
  rw [Ptot, Polynomial.eval_finset_sum, ← Fin.sum_univ_eq_sum_range F 2916]
  symm
  apply Fintype.sum_bijective _ dτ_bij
  intro t
  rw [apply_ite (Polynomial.eval BB), Polynomial.eval_prod, Polynomial.eval_zero]
  have hq : QBn (τz (dτ t)) = QBn (fun v => if v = 0 then (t : ℕ) % 4 else
      if v = 1 then (t : ℕ) / 4 % 3 else if v = 2 then (t : ℕ) / 12 % 3 else
      if v = 3 then (t : ℕ) / 36 % 3 else if v = 4 then (t : ℕ) / 108 % 3 else
      if v = 5 then (t : ℕ) / 324 % 3 else (t : ℕ) / 972 % 3) := by
    apply QBn_congr
    intro v hv
    interval_cases v <;> simp [τz, dτ, Wv, nn, capv]
  have hf : ∀ i : Fin 7, Polynomial.eval BB (hp i (dτ t i)) =
      if (i : ℕ) = 0 then ev0 ((t : ℕ) / Wv i % 4) else ev1 ((t : ℕ) / Wv i % 3) := by
    intro i
    split_ifs with hi
    · have e : i = 0 := Fin.ext hi
      subst e
      have e2 : ((dτ t 0 : ℕ)) = (t : ℕ) / Wv 0 % 4 := rfl
      rw [e2, Fin.val_zero]
      exact eval_hp0 _ (Nat.mod_lt _ (by norm_num))
    · have e : ((dτ t i : ℕ)) = (t : ℕ) / Wv i % 3 := by simp [dτ, nn, capv, hi]
      rw [e]
      exact eval_hp1 _ _ hi (Nat.mod_lt _ (by norm_num))
  have hpr : ∏ i : Fin 7, Polynomial.eval BB (hp i (dτ t i)) =
      ev0 ((t : ℕ) % 4) * ev1 ((t : ℕ) / 4 % 3) * ev1 ((t : ℕ) / 12 % 3) *
        ev1 ((t : ℕ) / 36 % 3) * ev1 ((t : ℕ) / 108 % 3) * ev1 ((t : ℕ) / 324 % 3) *
        ev1 ((t : ℕ) / 972 % 3) := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, hf]
    simp [Wv]
    ring
  unfold F G7
  rw [hq, hpr]

set_option maxRecDepth 100000 in
lemma chunk0 : loopSum (729 * 0) 729 = 7045627737385246041420058425129289706262324928636251393741943202825960234987637103213144904993663852591710209 := by decide +kernel

set_option maxRecDepth 100000 in
lemma chunk1 : loopSum (729 * 1) 729 = -2707685233034487917119703786424064169226280019259080699240764444535255612228903571452388939145073305267515103727615130722107392 := by decide +kernel

set_option maxRecDepth 100000 in
lemma chunk2 : loopSum (729 * 2) 729 = 2707685233034487919468246367010646649925352976659357260251009525358291487192460207493541050015249482364507788009450873089425408 := by decide +kernel

set_option maxRecDepth 100000 in
lemma chunk3 : loopSum (729 * 3) 729 = -6561752166200891860191011974255480123983545258752857771770277878836578181242340795483064578649096192 := by decide +kernel

lemma sum_F : ∑ t ∈ Finset.range 2916, F t = Pp.eval BB := by
  rw [show (2916 : ℕ) = 729 * 4 from rfl, range_split]
  simp only [← loopSum_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, chunk0, chunk1, chunk2, chunk3, Pp, Polynomial.eval_finset_sum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, pc, BB]
  norm_num

/-! ### Assembly -/

lemma Ptot_Pp : Ptot = Pp := Ptot_eq (by rw [eval_Ptot, sum_F])

/-- The count for arrangements of N numbers. -/
def G (N : ℕ) : ℕ :=
  (Finset.univ.filter fun s : Fin N → Fin 7 => OMA.S_oeis_a183909.Good s).card

lemma mk_G : PowerSeries.mk (fun N => (G N : ℤ)) = GS := by
  ext N
  rw [PowerSeries.coeff_mk, coeff_GS, G, card_good]

lemma G0 : G 0 = 1 := by decide

lemma G1 : G 1 = 0 := by decide

lemma mk_G_eq : PowerSeries.mk (fun N => (G N : ℤ)) =
    1 + PowerSeries.X ^ 2 * PowerSeries.mk (fun n => (OMA.S_oeis_a183909.a n : ℤ)) := by
  ext N
  rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  rcases N with _ | _ | n
  · simp [G0]
  · simp [G1]
  · rw [if_neg (by omega), if_pos (by omega), PowerSeries.coeff_mk, zero_add,
      show n + 1 + 1 - 2 = n by omega]
    rfl

lemma Pp_poly : Pp = (1 - Polynomial.X) ^ 7 + Polynomial.X ^ 3 *
    (1 - 6 * Polynomial.X + 36 * Polynomial.X ^ 2 - 32 * Polynomial.X ^ 3 -
      20 * Polynomial.X ^ 4 + 3 * Polynomial.X ^ 5 + 40 * Polynomial.X ^ 6 -
      16 * Polynomial.X ^ 7 - 9 * Polynomial.X ^ 8 + 4 * Polynomial.X ^ 9) := by
  simp only [Pp, Finset.sum_range_succ, Finset.sum_range_zero, pc, List.getD_cons_zero,
    List.getD_cons_succ]
  simp only [map_neg, map_one, map_ofNat]
  ring

lemma Pp_coe : (Pp : PowerSeries ℤ) = (1 - PowerSeries.X) ^ 7 + PowerSeries.X ^ 3 *
    (1 - 6 * PowerSeries.X + 36 * PowerSeries.X ^ 2 - 32 * PowerSeries.X ^ 3 -
      20 * PowerSeries.X ^ 4 + 3 * PowerSeries.X ^ 5 + 40 * PowerSeries.X ^ 6 -
      16 * PowerSeries.X ^ 7 - 9 * PowerSeries.X ^ 8 + 4 * PowerSeries.X ^ 9) := by
  rw [Pp_poly, ← Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]

lemma gf : PowerSeries.mk (fun n => (OMA.S_oeis_a183909.a n : ℤ)) *
    ((1 - PowerSeries.X) ^ 7 : PowerSeries ℤ) =
      PowerSeries.X * (1 - 6 * PowerSeries.X + 36 * PowerSeries.X ^ 2 - 32 * PowerSeries.X ^ 3 -
        20 * PowerSeries.X ^ 4 + 3 * PowerSeries.X ^ 5 + 40 * PowerSeries.X ^ 6
        - 16 * PowerSeries.X ^ 7 - 9 * PowerSeries.X ^ 8 + 4 * PowerSeries.X ^ 9) := by
  have h := GS_mul
  rw [← mk_G, mk_G_eq, Ptot_Pp, Pp_coe] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 PowerSeries.X_ne_zero)
  linear_combination h

lemma recur (n : ℕ) (hn : 10 < n) :
    (OMA.S_oeis_a183909.a n : ℤ) = 7 * OMA.S_oeis_a183909.a (n - 1) -
      21 * OMA.S_oeis_a183909.a (n - 2) + 35 * OMA.S_oeis_a183909.a (n - 3) -
      35 * OMA.S_oeis_a183909.a (n - 4) + 21 * OMA.S_oeis_a183909.a (n - 5) -
      7 * OMA.S_oeis_a183909.a (n - 6) + OMA.S_oeis_a183909.a (n - 7) := by
  set A := PowerSeries.mk (fun n => (OMA.S_oeis_a183909.a n : ℤ)) with hA
  have h := congrArg (PowerSeries.coeff n) gf
  have e1 : A * (1 - PowerSeries.X) ^ 7 = A - PowerSeries.C 7 * (A * PowerSeries.X ^ 1) +
      PowerSeries.C 21 * (A * PowerSeries.X ^ 2) - PowerSeries.C 35 * (A * PowerSeries.X ^ 3) +
      PowerSeries.C 35 * (A * PowerSeries.X ^ 4) - PowerSeries.C 21 * (A * PowerSeries.X ^ 5) +
      PowerSeries.C 7 * (A * PowerSeries.X ^ 6) - A * PowerSeries.X ^ 7 := by
    simp only [map_ofNat]
    ring
  have e2 : (PowerSeries.X * (1 - 6 * PowerSeries.X + 36 * PowerSeries.X ^ 2 -
      32 * PowerSeries.X ^ 3 - 20 * PowerSeries.X ^ 4 + 3 * PowerSeries.X ^ 5 +
      40 * PowerSeries.X ^ 6 - 16 * PowerSeries.X ^ 7 - 9 * PowerSeries.X ^ 8 +
      4 * PowerSeries.X ^ 9) : PowerSeries ℤ) =
      PowerSeries.X ^ 1 - PowerSeries.C 6 * PowerSeries.X ^ 2 +
      PowerSeries.C 36 * PowerSeries.X ^ 3 - PowerSeries.C 32 * PowerSeries.X ^ 4 -
      PowerSeries.C 20 * PowerSeries.X ^ 5 + PowerSeries.C 3 * PowerSeries.X ^ 6 +
      PowerSeries.C 40 * PowerSeries.X ^ 7 - PowerSeries.C 16 * PowerSeries.X ^ 8 -
      PowerSeries.C 9 * PowerSeries.X ^ 9 + PowerSeries.C 4 * PowerSeries.X ^ 10 := by
    simp only [map_ofNat]
    ring
  rw [e1, e2] at h
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow, hA, PowerSeries.coeff_mk] at h
  simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
    show 4 ≤ n by omega, show 5 ≤ n by omega, show 6 ≤ n by omega, show 7 ≤ n by omega,
    if_true, show n ≠ 1 by omega,
    show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega,
    show n ≠ 6 by omega, show n ≠ 7 by omega, show n ≠ 8 by omega, show n ≠ 9 by omega,
    show n ≠ 10 by omega, if_false] at h
  simp only [PowerSeries.coeff_C, show n - 2 ≠ 0 by omega, show n - 3 ≠ 0 by omega,
    show n - 4 ≠ 0 by omega, show n - 5 ≠ 0 by omega, show n - 6 ≠ 0 by omega,
    show n - 7 ≠ 0 by omega, show n - 8 ≠ 0 by omega, show n - 9 ≠ 0 by omega,
    show n - 10 ≠ 0 by omega, show 8 ≤ n by omega, show 9 ≤ n by omega,
    show 10 ≤ n by omega, if_true, if_false] at h
  linear_combination h

theorem sol : type_of% @OMA.S_oeis_a183909.main := ⟨gf, recur⟩

end OMA.P183909

theorem OMA.solution : type_of% @OMA.S_oeis_a183909.main := OMA.P183909.sol
