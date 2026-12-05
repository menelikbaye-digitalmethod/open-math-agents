import OMAStatements.S_arxiv_2604_06735
import Mathlib

/-!
Theorem 5.3 of arXiv:2604.06735. The avoiding ascent sequences of length `n` are exactly
`0^n`, the sequences `0^i 1^j 0^k` with `i, j ≥ 1`, and the sequences `0^i 1 2 ⋯ (m - 1) m^k`
with `i, k ≥ 1`, `m ≥ 2`. They are parametrised by `Option (Fin (n - 1) × Fin (n - 1))`
(the map `F` below), which has `(n - 1)² + 1` elements.

Every member of the family is an ascent sequence (the increasing run supplies enough ascents)
and avoids the five patterns (it is binary of shape `0* 1* 0*`, or weakly increasing with only
`0` and the maximum repeated). Conversely, for an avoiding ascent sequence with an entry at
least `2`, an induction along the sequence from its first nonzero entry shows it rises by one
at each step until it stays constant: every other choice of the next entry creates `0102`,
`0112`, `0120` or `0121`, or exceeds the ascent bound. A sequence with entries in `{0, 1}`
has the shape `0* 1* 0*` because it avoids `0101`.
-/

open OMA.S_arxiv_2604_06735

namespace Arxiv260406735Proof

/-- Reading a sequence of length `n` as a function on `ℕ`, with `0` past the end. -/
def ext {n : ℕ} (x : Fin n → ℕ) (t : ℕ) : ℕ := if h : t < n then x ⟨t, h⟩ else 0

lemma ext_eq {n : ℕ} (x : Fin n → ℕ) (t : Fin n) : ext x t.val = x t := by
  simp [ext, t.isLt]

/-- Upper bound on the number of ascents: all ascent positions lie in `[lo, hi)`. -/
lemma ascents_le {n : ℕ} (x : Fin n → ℕ) (k lo hi : ℕ)
    (h : ∀ i, i + 1 < k → i + 1 < n → ext x i < ext x (i + 1) → lo ≤ i ∧ i < hi) :
    ascents x k ≤ hi - lo := by
  unfold ascents
  have : (Finset.univ.filter (fun i : Fin n =>
      ∃ j : Fin n, j.val = i.val + 1 ∧ j.val < k ∧ x i < x j)).card ≤ (Finset.Ico lo hi).card := by
    apply Finset.card_le_card_of_injOn (fun i => i.val)
    · intro i hi'
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi'
      obtain ⟨j, hj, hjk, hx⟩ := hi'
      have h1 : ext x i.val = x i := ext_eq x i
      have h2 : ext x (i.val + 1) = x j := by rw [← hj]; exact ext_eq x j
      have := h i.val (by omega) (by omega) (by rw [h1, h2]; exact hx)
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact this
    · intro a _ b _ hab
      exact Fin.ext hab
  simpa using this

/-- Lower bound on the number of ascents: every position in `[lo, hi)` is an ascent. -/
lemma le_ascents {n : ℕ} (x : Fin n → ℕ) (k lo hi : ℕ) (hk : hi + 1 ≤ k) (hn : hi < n)
    (h : ∀ i, lo ≤ i → i < hi → ext x i < ext x (i + 1)) :
    hi - lo ≤ ascents x k := by
  unfold ascents
  have hs : ∀ m ∈ Finset.Ico lo hi, m < n := by
    intro m hm; simp at hm; omega
  have : ((Finset.Ico lo hi).attachFin hs).card ≤ (Finset.univ.filter (fun i : Fin n =>
      ∃ j : Fin n, j.val = i.val + 1 ∧ j.val < k ∧ x i < x j)).card := by
    apply Finset.card_le_card
    intro i hi'
    rw [Finset.mem_attachFin] at hi'
    simp only [Finset.mem_Ico] at hi'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨i.val + 1, by omega⟩, rfl, by simp; omega, ?_⟩
    have := h i.val hi'.1 hi'.2
    rw [ext_eq] at this
    have h2 : ext x (i.val + 1) = x ⟨i.val + 1, by omega⟩ := by
      simp [ext, show i.val + 1 < n by omega]
    rw [h2] at this
    exact this
  simpa using this

/-- Extracting the twelve comparisons of an occurrence of a pattern. -/
lemma occ {n : ℕ} {x : Fin n → ℕ} {p : Fin 4 → ℕ} (h : Contains x p) :
    ∃ i j k l : ℕ, i < j ∧ j < k ∧ k < l ∧ l < n ∧
      (ext x i < ext x j ↔ p 0 < p 1) ∧ (ext x j < ext x i ↔ p 1 < p 0) ∧
      (ext x i < ext x k ↔ p 0 < p 2) ∧ (ext x k < ext x i ↔ p 2 < p 0) ∧
      (ext x i < ext x l ↔ p 0 < p 3) ∧ (ext x l < ext x i ↔ p 3 < p 0) ∧
      (ext x j < ext x k ↔ p 1 < p 2) ∧ (ext x k < ext x j ↔ p 2 < p 1) ∧
      (ext x j < ext x l ↔ p 1 < p 3) ∧ (ext x l < ext x j ↔ p 3 < p 1) ∧
      (ext x k < ext x l ↔ p 2 < p 3) ∧ (ext x l < ext x k ↔ p 3 < p 2) := by
  obtain ⟨f, hf, h⟩ := h
  have h01 : f 0 < f 1 := hf (by decide)
  have h12 : f 1 < f 2 := hf (by decide)
  have h23 : f 2 < f 3 := hf (by decide)
  refine ⟨(f 0).val, (f 1).val, (f 2).val, (f 3).val, h01, h12, h23, (f 3).isLt, ?_⟩
  simp only [ext_eq]
  exact ⟨h 0 1, h 1 0, h 0 2, h 2 0, h 0 3, h 3 0, h 1 2, h 2 1, h 1 3, h 3 1, h 2 3, h 3 2⟩

/-- Building an occurrence of a pattern from the twelve comparisons. -/
lemma mk_occ {n : ℕ} (x : Fin n → ℕ) (p : Fin 4 → ℕ) (i j k l : ℕ)
    (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < n)
    (c01 : ext x i < ext x j ↔ p 0 < p 1) (c10 : ext x j < ext x i ↔ p 1 < p 0)
    (c02 : ext x i < ext x k ↔ p 0 < p 2) (c20 : ext x k < ext x i ↔ p 2 < p 0)
    (c03 : ext x i < ext x l ↔ p 0 < p 3) (c30 : ext x l < ext x i ↔ p 3 < p 0)
    (c12 : ext x j < ext x k ↔ p 1 < p 2) (c21 : ext x k < ext x j ↔ p 2 < p 1)
    (c13 : ext x j < ext x l ↔ p 1 < p 3) (c31 : ext x l < ext x j ↔ p 3 < p 1)
    (c23 : ext x k < ext x l ↔ p 2 < p 3) (c32 : ext x l < ext x k ↔ p 3 < p 2) :
    Contains x p := by
  refine ⟨![⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩, ⟨l, hl⟩], ?_, ?_⟩
  · refine Fin.strictMono_iff_lt_succ.mpr ?_
    intro a
    fin_cases a <;> simp [Fin.lt_def] <;> omega
  · have ei : x ⟨i, by omega⟩ = ext x i := by simp [ext]; omega
    have ej : x ⟨j, by omega⟩ = ext x j := by simp [ext]; omega
    have ek : x ⟨k, by omega⟩ = ext x k := by simp [ext]; omega
    have el : x ⟨l, hl⟩ = ext x l := by simp [ext, hl]
    intro a b
    fin_cases a <;> fin_cases b <;> simp [ei, ej, ek, el] <;> assumption

lemma pat_mem (p : Fin 4 → ℕ) :
    p ∈ patterns ↔ p = ![0, 1, 0, 1] ∨ p = ![0, 1, 0, 2] ∨ p = ![0, 1, 1, 2] ∨
      p = ![0, 1, 2, 0] ∨ p = ![0, 1, 2, 1] := by
  simp [patterns]

/-- The parametrisation of the avoiding class. -/
def F (n : ℕ) : Option (Fin (n - 1) × Fin (n - 1)) → Fin n → ℕ
  | none => fun _ => 0
  | some (a, b) => fun t =>
      if b.val ≤ a.val then (if b.val + 1 ≤ t.val ∧ t.val ≤ a.val + 1 then 1 else 0)
      else (if t.val ≤ a.val then 0 else min t.val (b.val + 1) - a.val)


lemma extF_none (n t : ℕ) : ext (F n none) t = 0 := by
  simp [ext, F]

lemma extF_some (n : ℕ) (a b : Fin (n - 1)) (t : ℕ) (ht : t < n) :
    ext (F n (some (a, b))) t =
      if b.val ≤ a.val then (if b.val + 1 ≤ t ∧ t ≤ a.val + 1 then 1 else 0)
      else (if t ≤ a.val then 0 else min t (b.val + 1) - a.val) := by
  simp [ext, F, ht]

/-- The members of the parametrised family avoid all five patterns. -/
lemma F_avoids (n : ℕ) (o : Option (Fin (n - 1) × Fin (n - 1))) :
    ∀ p ∈ patterns, ¬ Contains (F n o) p := by
  intro p hp hc
  obtain ⟨i, j, k, l, hij, hjk, hkl, hl, c01, c10, c02, c20, c03, c30, c12, c21, c13, c31,
    c23, c32⟩ := occ hc
  rcases o with _ | ⟨a, b⟩
  · simp only [extF_none] at *
    rw [pat_mem] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp at c01
  · have ha := a.isLt
    have hb := b.isLt
    generalize hvi : ext (F n (some (a, b))) i = vi at *
    generalize hvj : ext (F n (some (a, b))) j = vj at *
    generalize hvk : ext (F n (some (a, b))) k = vk at *
    generalize hvl : ext (F n (some (a, b))) l = vl at *
    rw [extF_some n a b i (by omega)] at hvi
    rw [extF_some n a b j (by omega)] at hvj
    rw [extF_some n a b k (by omega)] at hvk
    rw [extF_some n a b l (by omega)] at hvl
    rw [pat_mem] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      simp at c01 c10 c02 c20 c03 c30 c12 c21 c13 c31 c23 c32 <;>
      split_ifs at hvi hvj hvk hvl <;> omega

/-- The members of the parametrised family are ascent sequences. -/
lemma F_asc (n : ℕ) (o : Option (Fin (n - 1) × Fin (n - 1))) : IsAscentSeq (F n o) := by
  intro t
  rcases o with _ | ⟨a, b⟩
  · simp [F]
  · have ha := a.isLt
    have hb := b.isLt
    have ht := t.isLt
    constructor
    · intro h0
      simp only [F]
      split_ifs <;> omega
    · intro hpos
      by_cases hab : b.val ≤ a.val
      · simp only [F, if_pos hab]
        split_ifs <;> omega
      · by_cases hta : t.val ≤ a.val
        · simp [F, hab, hta]
        · have key := le_ascents (F n (some (a, b))) t.val a.val (min (b.val + 1) (t.val - 1))
            (by omega) (by omega) (by
              intro i hi1 hi2
              rw [extF_some n a b i (by omega), extF_some n a b (i + 1) (by omega)]
              simp only [if_neg hab]
              split_ifs <;> omega)
          have hv : F n (some (a, b)) t = min t.val (b.val + 1) - a.val := by
            simp [F, hab, hta]
          rw [hv]
          omega


section avoid
variable {n : ℕ} {x : Fin n → ℕ} (hx : ∀ p ∈ patterns, ¬ Contains x p)
include hx

lemma no0101 {i j k l : ℕ} (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < n)
    (h1 : ext x i < ext x j) (h2 : ext x i = ext x k) (h3 : ext x j = ext x l) : False :=
  hx ![0, 1, 0, 1] (by simp [patterns]) (mk_occ x _ i j k l hij hjk hkl hl
    (by simp <;> omega) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
    (by simp <;> omega) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
    (by simp <;> omega) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega))

lemma no0102 {i j k l : ℕ} (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < n)
    (h1 : ext x i < ext x j) (h2 : ext x i = ext x k) (h3 : ext x j < ext x l) : False :=
  hx ![0, 1, 0, 2] (by simp [patterns]) (mk_occ x _ i j k l hij hjk hkl hl
    (by simp <;> omega) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
    (by simp <;> omega) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
    (by simp <;> omega) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega))

lemma no0112 {i j k l : ℕ} (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < n)
    (h1 : ext x i < ext x j) (h2 : ext x j = ext x k) (h3 : ext x k < ext x l) : False :=
  hx ![0, 1, 1, 2] (by simp [patterns]) (mk_occ x _ i j k l hij hjk hkl hl
    (by simp <;> omega) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
    (by simp <;> omega) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
    (by simp <;> omega) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega))

lemma no0120 {i j k l : ℕ} (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < n)
    (h1 : ext x i < ext x j) (h2 : ext x j < ext x k) (h3 : ext x l = ext x i) : False :=
  hx ![0, 1, 2, 0] (by simp [patterns]) (mk_occ x _ i j k l hij hjk hkl hl
    (by simp <;> omega) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
    (by simp <;> omega) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
    (by simp <;> omega) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega))

lemma no0121 {i j k l : ℕ} (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < n)
    (h1 : ext x i < ext x j) (h2 : ext x j < ext x k) (h3 : ext x l = ext x j) : False :=
  hx ![0, 1, 2, 1] (by simp [patterns]) (mk_occ x _ i j k l hij hjk hkl hl
    (by simp <;> omega) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
    (by simp <;> omega) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
    (by simp <;> omega) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega))

end avoid


/-- Every avoiding ascent sequence is in the parametrised family. -/
lemma char {n : ℕ} (x : Fin n → ℕ) (ha : IsAscentSeq x) (hx : ∀ p ∈ patterns, ¬ Contains x p) :
    ∃ o, x = F n o := by
  have y0 : ∀ h : 0 < n, ext x 0 = 0 := by
    intro h
    have := (ha ⟨0, h⟩).1 rfl
    simp [ext, h, this]
  have yasc : ∀ t, t < n → 0 < t → ext x t ≤ ascents x t + 1 := by
    intro t ht hpos
    have := (ha ⟨t, ht⟩).2 hpos
    simpa [ext, ht] using this
  have ylt : ∀ t, n ≤ t → ext x t = 0 := by
    intro t ht
    simp [ext, show ¬ t < n by omega]
  by_cases hB : ∃ s, s < n ∧ 2 ≤ ext x s
  · obtain ⟨s, hs, hs2⟩ := hB
    have h0 : ∃ t, t < n ∧ ext x t ≠ 0 := ⟨s, hs, by omega⟩
    classical
    set p := Nat.find h0 with hpdef
    have hp : p < n ∧ ext x p ≠ 0 := Nat.find_spec h0
    have hbefore : ∀ u, u < p → ext x u = 0 := by
      intro u hu
      have := Nat.find_min h0 hu
      by_contra hne
      exact this ⟨by omega, hne⟩
    have hp1 : 1 ≤ p := by
      by_contra h
      have : p = 0 := by omega
      rw [this] at hp
      exact hp.2 (y0 (by omega))
    have hyp : ext x p = 1 := by
      have h1 := yasc p hp.1 (by omega)
      have h2 := ascents_le x p 0 0 (by
        intro i hi1 _ hlt
        rw [hbefore i (by omega), hbefore (i + 1) hi1] at hlt
        omega)
      have := hp.2
      omega
    have hsp : p + 1 ≤ s := by
      by_contra h
      by_cases hsp' : s < p
      · rw [hbefore s hsp'] at hs2; omega
      · have : s = p := by omega
        rw [this, hyp] at hs2; omega
    -- the shape of the prefix up to `p + d`
    have J : ∀ d, p + d < n →
        (∀ u, u ≤ p + d → ext x u = if u < p then 0 else u - p + 1) ∨
        (∃ q, p + 1 ≤ q ∧ q < p + d ∧
          ∀ u, u ≤ p + d → ext x u = if u < p then 0 else min u q - p + 1) := by
      intro d
      induction d with
      | zero =>
        intro _
        left
        intro u hu
        by_cases hup : u < p
        · rw [if_pos hup]; exact hbefore u hup
        · rw [if_neg hup]
          have : u = p := by omega
          rw [this, hyp]; omega
      | succ d ih =>
        intro hd
        have ih := ih (by omega)
        set t := p + d with ht
        have hvb := yasc (t + 1) (by omega) (by omega)
        rcases ih with H | ⟨q, hq1, hq2, H⟩
        · have hasc := ascents_le x (t + 1) (p - 1) t (by
            intro i hi1 _ hlt
            constructor
            · by_contra hc
              rw [H i (by omega), H (i + 1) (by omega), if_pos (by omega),
                if_pos (by omega)] at hlt
              omega
            · omega)
          have hyt : ext x t = t - p + 1 := by rw [H t le_rfl, if_neg (by omega)]
          by_cases hv1 : ext x (t + 1) = t - p + 2
          · left
            intro u hu
            by_cases hut : u ≤ t
            · exact H u hut
            · have : u = t + 1 := by omega
              rw [this, if_neg (by omega), hv1]; omega
          by_cases hv2 : ext x (t + 1) = t - p + 1
          · by_cases htp : t = p
            · exfalso
              have hst : t + 1 < s := by
                by_contra hc
                by_cases hst' : s ≤ t
                · rw [H s hst', if_neg (by omega)] at hs2; omega
                · have : s = t + 1 := by omega
                  rw [this, hv2] at hs2; omega
              exact no0112 hx (i := 0) (j := p) (k := p + 1) (l := s) (by omega) (by omega)
                (by omega) hs (by rw [y0 (by omega), hyp]; omega)
                (by rw [hyp, ← htp, hv2]; omega) (by rw [← htp, hv2]; omega)
            · right
              refine ⟨t, by omega, by omega, ?_⟩
              intro u hu
              by_cases hut : u ≤ t
              · rw [H u hut]
                split_ifs <;> omega
              · have : u = t + 1 := by omega
                rw [this, if_neg (by omega), hv2]; omega
          · exfalso
            by_cases hv0 : ext x (t + 1) = 0
            · by_cases htp : t = p
              · have hst : t + 1 < s := by
                  by_contra hc
                  by_cases hst' : s ≤ t
                  · rw [H s hst', if_neg (by omega)] at hs2; omega
                  · have : s = t + 1 := by omega
                    rw [this, hv0] at hs2; omega
                exact no0102 hx (i := 0) (j := p) (k := p + 1) (l := s) (by omega) (by omega)
                  (by omega) hs (by rw [y0 (by omega), hyp]; omega)
                  (by rw [y0 (by omega), ← htp, hv0]) (by rw [hyp]; omega)
              · exact no0120 hx (i := 0) (j := p) (k := t) (l := t + 1) (by omega) (by omega)
                  (by omega) (by omega) (by rw [y0 (by omega), hyp]; omega)
                  (by rw [hyp, hyt]; omega) (by rw [hv0, y0 (by omega)])
            · have hw : ext x (p + ext x (t + 1) - 1) = ext x (t + 1) := by
                rw [H _ (by omega), if_neg (by omega)]; omega
              exact no0121 hx (i := 0) (j := p + ext x (t + 1) - 1) (k := t) (l := t + 1)
                (by omega) (by omega) (by omega) (by omega)
                (by rw [y0 (by omega), hw]; omega) (by rw [hw, hyt]; omega) hw.symm
        · have hasc := ascents_le x (t + 1) (p - 1) q (by
            intro i hi1 _ hlt
            constructor
            · by_contra hc
              rw [H i (by omega), H (i + 1) (by omega), if_pos (by omega),
                if_pos (by omega)] at hlt
              omega
            · by_contra hc
              rw [H i (by omega), H (i + 1) (by omega), if_neg (by omega),
                if_neg (by omega)] at hlt
              omega)
          have hyq : ext x q = q - p + 1 := by
            rw [H q (by omega), if_neg (by omega)]; omega
          have hyt : ext x t = q - p + 1 := by
            rw [H t le_rfl, if_neg (by omega)]; omega
          by_cases hv2 : ext x (t + 1) = q - p + 1
          · right
            refine ⟨q, hq1, by omega, ?_⟩
            intro u hu
            by_cases hut : u ≤ t
            · exact H u hut
            · have : u = t + 1 := by omega
              rw [this, if_neg (by omega), hv2]; omega
          · exfalso
            by_cases hv1 : ext x (t + 1) = q - p + 2
            · exact no0112 hx (i := 0) (j := q) (k := t) (l := t + 1) (by omega) (by omega)
                (by omega) (by omega) (by rw [y0 (by omega), hyq]; omega)
                (by rw [hyq, hyt]) (by rw [hyt, hv1]; omega)
            by_cases hv0 : ext x (t + 1) = 0
            · exact no0120 hx (i := 0) (j := p) (k := q) (l := t + 1) (by omega) (by omega)
                (by omega) (by omega) (by rw [y0 (by omega), hyp]; omega)
                (by rw [hyp, hyq]; omega) (by rw [hv0, y0 (by omega)])
            · have hw : ext x (p + ext x (t + 1) - 1) = ext x (t + 1) := by
                rw [H _ (by omega), if_neg (by omega)]; omega
              exact no0121 hx (i := 0) (j := p + ext x (t + 1) - 1) (k := q) (l := t + 1)
                (by omega) (by omega) (by omega) (by omega)
                (by rw [y0 (by omega), hw]; omega) (by rw [hw, hyq]; omega) hw.symm
    have hJ := J (n - 1 - p) (by omega)
    rw [show p + (n - 1 - p) = n - 1 by omega] at hJ
    rcases hJ with H | ⟨q, hq1, hq2, H⟩
    · have hsp2 : p + 1 ≤ n - 1 := by omega
      refine ⟨some (⟨p - 1, by omega⟩, ⟨n - 2, by omega⟩), ?_⟩
      funext t
      have htn := t.isLt
      rw [← ext_eq x t, H t.val (by omega)]
      simp only [F]
      split_ifs <;> omega
    · refine ⟨some (⟨p - 1, by omega⟩, ⟨q - 1, by omega⟩), ?_⟩
      funext t
      have htn := t.isLt
      rw [← ext_eq x t, H t.val (by omega)]
      simp only [F]
      split_ifs <;> omega
  · push_neg at hB
    by_cases h1 : ∃ t, t < n ∧ ext x t = 1
    · classical
      set p := Nat.find h1 with hpdef
      have hp : p < n ∧ ext x p = 1 := Nat.find_spec h1
      have hbefore : ∀ u, u < p → ext x u = 0 := by
        intro u hu
        have := Nat.find_min h1 hu
        by_cases hun : u < n
        · have := hB u hun
          by_contra hne
          exact (Nat.find_min h1 hu) ⟨hun, by omega⟩
        · exact ylt u (by omega)
      have hp1 : 1 ≤ p := by
        by_contra h
        have : p = 0 := by omega
        rw [this] at hp
        have := y0 (by omega)
        omega
      by_cases h0 : ∃ t, p < t ∧ t < n ∧ ext x t = 0
      · set q := Nat.find h0 with hqdef
        have hq : p < q ∧ q < n ∧ ext x q = 0 := Nat.find_spec h0
        have hmid : ∀ u, p ≤ u → u < q → ext x u = 1 := by
          intro u hu1 hu2
          have := hB u (by omega)
          by_cases hup : u = p
          · rw [hup]; exact hp.2
          · by_contra hne
            exact (Nat.find_min h0 hu2) ⟨by omega, by omega, by omega⟩
        have hafter : ∀ u, q ≤ u → u < n → ext x u = 0 := by
          intro u hu1 hu2
          by_cases huq : u = q
          · rw [huq]; exact hq.2.2
          · have := hB u hu2
            by_contra hne
            exact no0101 hx (i := 0) (j := p) (k := q) (l := u) (by omega) (by omega)
              (by omega) hu2 (by rw [y0 (by omega), hp.2]; omega)
              (by rw [y0 (by omega), hq.2.2]) (by rw [hp.2]; omega)
        refine ⟨some (⟨q - 2, by omega⟩, ⟨p - 1, by omega⟩), ?_⟩
        funext t
        have htn := t.isLt
        rw [← ext_eq x t]
        simp only [F]
        by_cases h1 : t.val < p
        · rw [hbefore _ h1]; split_ifs <;> omega
        · by_cases h2 : t.val < q
          · rw [hmid _ (by omega) h2]; split_ifs <;> omega
          · rw [hafter _ (by omega) htn]; split_ifs <;> omega
      · push_neg at h0
        have hafter : ∀ u, p ≤ u → u < n → ext x u = 1 := by
          intro u hu1 hu2
          by_cases hup : u = p
          · rw [hup]; exact hp.2
          · have := hB u hu2
            have := h0 u (by omega) hu2
            omega
        refine ⟨some (⟨n - 2, by omega⟩, ⟨p - 1, by omega⟩), ?_⟩
        funext t
        have htn := t.isLt
        rw [← ext_eq x t]
        simp only [F]
        by_cases h1 : t.val < p
        · rw [hbefore _ h1]; split_ifs <;> omega
        · rw [hafter _ (by omega) htn]; split_ifs <;> omega
    · push_neg at h1
      refine ⟨none, ?_⟩
      funext t
      rw [← ext_eq x t]
      have := hB t t.isLt
      have := h1 t t.isLt
      simp only [F]
      omega


lemma F_inj (n : ℕ) : Function.Injective (F n) := by
  intro o o' h
  have hv : ∀ t : ℕ, t < n → ext (F n o) t = ext (F n o') t := by
    intro t _; rw [h]
  rcases o with _ | ⟨a, b⟩ <;> rcases o' with _ | ⟨a', b'⟩
  · rfl
  · exfalso
    have ha := a'.isLt
    have hb := b'.isLt
    have e1 := hv (b'.val + 1) (by omega)
    have e2 := hv (a'.val + 1) (by omega)
    rw [extF_none, extF_some n a' b' _ (by omega)] at e1 e2
    split_ifs at e1 e2 <;> omega
  · exfalso
    have ha := a.isLt
    have hb := b.isLt
    have e1 := hv (b.val + 1) (by omega)
    have e2 := hv (a.val + 1) (by omega)
    rw [extF_none, extF_some n a b _ (by omega)] at e1 e2
    split_ifs at e1 e2 <;> omega
  · have ha := a.isLt
    have hb := b.isLt
    have ha' := a'.isLt
    have hb' := b'.isLt
    have hab : a = a' ∧ b = b' := by
      by_cases h1 : b.val ≤ a.val <;> by_cases h2 : b'.val ≤ a'.val
      · have e1 := hv (b.val + 1) (by omega)
        have e2 := hv (a.val + 1) (by omega)
        have e3 := hv (b'.val + 1) (by omega)
        have e4 := hv (a'.val + 1) (by omega)
        rw [extF_some n a b _ (by omega), extF_some n a' b' _ (by omega),
          if_pos h1, if_pos h2] at e1 e2 e3 e4
        constructor <;> apply Fin.ext <;> split_ifs at e1 e2 e3 e4 <;> omega
      · exfalso
        have e6 := hv (a'.val + 2) (by omega)
        rw [extF_some n a b _ (by omega), extF_some n a' b' _ (by omega),
          if_pos h1, if_neg h2] at e6
        split_ifs at e6 <;> omega
      · exfalso
        have e5 := hv (a.val + 2) (by omega)
        rw [extF_some n a b _ (by omega), extF_some n a' b' _ (by omega),
          if_neg h1, if_pos h2] at e5
        split_ifs at e5 <;> omega
      · have e2 := hv (a.val + 1) (by omega)
        have e4 := hv (a'.val + 1) (by omega)
        have e7 := hv (n - 1) (by omega)
        rw [extF_some n a b _ (by omega), extF_some n a' b' _ (by omega),
          if_neg h1, if_neg h2] at e2 e4 e7
        have haa : a.val = a'.val := by split_ifs at e2 e4 <;> omega
        constructor <;> apply Fin.ext
        · exact haa
        · split_ifs at e7 <;> omega
    rw [hab.1, hab.2]

theorem solution_main : ∀ n : ℕ, 1 ≤ n →
    Set.ncard {x : Fin n → ℕ | IsAscentSeq x ∧ ∀ p ∈ patterns, ¬ Contains x p} =
      (n - 1) ^ 2 + 1 := by
  intro n _
  have hset : {x : Fin n → ℕ | IsAscentSeq x ∧ ∀ p ∈ patterns, ¬ Contains x p} =
      Set.range (F n) := by
    ext x
    constructor
    · rintro ⟨ha, hx⟩
      obtain ⟨o, rfl⟩ := char x ha hx
      exact ⟨o, rfl⟩
    · rintro ⟨o, rfl⟩
      exact ⟨F_asc n o, F_avoids n o⟩
  rw [hset, Set.ncard_range_of_injective (F_inj n)]
  simp [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  ring

end Arxiv260406735Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_06735.main :=
  Arxiv260406735Proof.solution_main
