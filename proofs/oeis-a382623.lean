import OMAStatements.S_oeis_a382623
import Mathlib

/-! Proof. With `R p d := Even d → d < p`, `Good L` is `L.IsChain R`. A repdigit `99…9` is a
universal candidate: its digits satisfy the rule, its first digit 9 is odd (so it may follow any
term), and its last digit 9 exceeds every even digit (so any term may follow it). Hence the greedy
choice always exists, the terms are distinct, every repdigit `99…9` occurs, and after each of them
every positive `m` with `Good (ds m)` is a candidate; a candidate that never occurred would bound
infinitely many distinct terms. So the terms are exactly the positive `m` with `Good (ds m)`, and
`InB m` is `¬ Good (ds m)`. -/

namespace OMA.P382623

open OMA.S_oeis_a382623

/-- The rule between consecutive digits. -/
def R (p d : ℕ) : Prop := Even d → d < p

lemma good_iff (L : List ℕ) : Good L ↔ L.IsChain R := by
  rw [List.isChain_iff_getElem]
  unfold Good R
  constructor
  · intro h i hi he
    have := h i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (show i < L.length by omega), Option.getD_some] at this
    exact this he
  · intro h i hi he
    have := h i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (show i < L.length by omega), Option.getD_some] at he ⊢
    exact this he

/-- The `k`-th term (zero-based). -/
noncomputable def t (k : ℕ) : ℕ := (terms k).headD 0

lemma t_succ (k : ℕ) : t (k + 1) = next (terms k) := rfl

lemma mem_terms (k m : ℕ) : m ∈ terms k ↔ ∃ j, j ≤ k ∧ t j = m := by
  induction k with
  | zero =>
    simp only [terms, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨0, le_rfl, rfl⟩
    · rintro ⟨j, hj, rfl⟩; obtain rfl : j = 0 := by omega
      rfl
  | succ k ih =>
    show m ∈ next (terms k) :: terms k ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨k + 1, le_rfl, rfl⟩
      · exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_or_ge j (k + 1) with h | h
      · exact Or.inr ⟨j, by omega, rfl⟩
      · obtain rfl : j = k + 1 := by omega
        exact Or.inl rfl

/-- The digit stream of the first `k + 1` terms. -/
noncomputable def stream (k : ℕ) : List ℕ := (terms k).reverse.flatMap ds

lemma stream_succ (k : ℕ) : stream (k + 1) = stream k ++ ds (t (k + 1)) := by
  show (next (terms k) :: terms k).reverse.flatMap ds = _
  simp [stream, t_succ]

lemma ds_ofDigits (L : List ℕ) (h1 : ∀ l ∈ L, l < 10) (h2 : ∀ h : L ≠ [], L.getLast h ≠ 0) :
    ds (Nat.ofDigits 10 L) = L.reverse := by
  unfold ds; rw [Nat.digits_ofDigits 10 (by decide) L h1 h2]

lemma head_ds {m : ℕ} (hm : m ≠ 0) : ∃ f, (ds m).head? = some f ∧ f < 10 := by
  rcases List.eq_nil_or_concat (Nat.digits 10 m) with h | ⟨L, x, h⟩
  · exact absurd h (Nat.digits_ne_nil_iff_ne_zero.mpr hm)
  · refine ⟨x, by simp [ds, h], Nat.digits_lt_base (m := m) (by norm_num) (by simp [h])⟩

/-- Repdigits `99…9`. -/
noncomputable def nines (s : ℕ) : ℕ := Nat.ofDigits 10 (List.replicate (s + 1) 9)

lemma nines_ds (s : ℕ) : ds (nines s) = List.replicate (s + 1) 9 := by
  rw [nines, ds_ofDigits _ (by simp) (by simp), List.reverse_replicate]

lemma nines_gt (s : ℕ) : s < nines s := by
  have : ∀ k, k ≤ Nat.ofDigits 10 (List.replicate k 9) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [List.replicate_succ, Nat.ofDigits_cons]; omega
  exact this (s + 1)

lemma nines_chain (s : ℕ) : (ds (nines s)).IsChain R := by
  rw [nines_ds]
  exact List.isChain_replicate_of_rel _ (fun h => absurd h (by decide))

lemma nines_head (s : ℕ) : (ds (nines s)).head? = some 9 := by
  rw [nines_ds, List.replicate_succ]; rfl

lemma nines_last (s : ℕ) : (ds (nines s)).getLast? = some 9 := by
  rw [nines_ds]; simp [List.getLast?_replicate]

/-- Appending a word to a good stream. -/
lemma good_append {S W : List ℕ} (hS : S.IsChain R) (hW : W.IsChain R)
    (hj : ∀ x ∈ S.getLast?, ∀ y ∈ W.head?, R x y) : Good (S ++ W) := by
  rw [good_iff, List.isChain_append]; exact ⟨hS, hW, hj⟩

end OMA.P382623

open OMA.S_oeis_a382623 OMA.P382623 in
theorem OMA.solution : type_of% @OMA.S_oeis_a382623.main := by
  -- the greedy choice exists and is a candidate
  have hcand : ∀ k, (stream k).IsChain R →
      0 < t (k + 1) ∧ t (k + 1) ∉ terms k ∧ Good (stream k ++ ds (t (k + 1))) := fun k hk => by
    obtain hb := nines_gt ((terms k).sum)
    have hnot : nines (terms k).sum ∉ terms k := fun H =>
      absurd (List.le_sum_of_mem H) (by omega)
    exact Nat.sInf_mem (s := {m | 0 < m ∧ m ∉ terms k ∧ Good ((terms k).reverse.flatMap ds ++ ds m)})
      ⟨nines (terms k).sum, by omega, hnot, good_append hk (nines_chain _)
        (fun x _ y hy => by rw [nines_head] at hy; cases hy; exact fun h => absurd h (by decide))⟩
  have hstream : ∀ k, (stream k).IsChain R := fun k => by
    induction k with
    | zero =>
      show ((([1] : List ℕ).reverse).flatMap ds).IsChain R
      have h1 : Nat.digits 10 1 = [1] := Nat.digits_of_lt 10 1 (by norm_num) (by norm_num)
      simp [ds]
    | succ k ih =>
      rw [stream_succ, ← good_iff]; exact (hcand k ih).2.2
  have hch (k : ℕ) := hcand k (hstream k)
  have hpos : ∀ k, 0 < t k := fun k => by
    cases k with
    | zero => exact Nat.one_pos
    | succ k => exact (hch k).1
  have hinj : Function.Injective t := fun i j eq => by
    have hne : ∀ {x y}, x < y → t x ≠ t y := fun {x y} h e => by
      obtain ⟨k, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by omega⟩
      exact (hch k).2.1 ((mem_terms k _).2 ⟨x, by omega, e⟩)
    rcases lt_trichotomy i j with h | h | h
    · exact (hne h eq).elim
    · exact h
    · exact (hne h eq.symm).elim
  have hfree : ∀ {m}, (¬ ∃ k, t k = m) → ∀ k, m ∉ terms k := fun hm k h => by
    obtain ⟨j, -, hj⟩ := (mem_terms k _).1 h; exact hm ⟨j, hj⟩
  have hgoodt : ∀ k, (ds (t k)).IsChain R := fun k => by
    cases k with
    | zero =>
      show (ds 1).IsChain R
      have h1 : Nat.digits 10 1 = [1] := Nat.digits_of_lt 10 1 (by norm_num) (by norm_num)
      simp [ds]
    | succ k =>
      have := (hch k).2.2
      rw [good_iff, List.isChain_append] at this
      exact this.2.1
  -- every repdigit `99…9` occurs
  have hnines : ∀ s, ∃ j, t j = nines s := fun s => by
    by_contra hb
    exact (Set.infinite_range_of_injective hinj) ((Set.finite_le_nat (nines s)).subset
      (Set.range_subset_iff.2 fun n => by
        cases n with
        | zero => show 1 ≤ nines s; have := nines_gt s; omega
        | succ k =>
          exact Nat.sInf_le ⟨by have := nines_gt s; omega, hfree hb k,
            good_append (hstream k) (nines_chain s)
              (fun x _ y hy => by rw [nines_head] at hy; cases hy; exact fun h => absurd h (by decide))⟩))
  have hrange : ∀ m, 0 < m → ((∃ k, t k = m) ↔ (ds m).IsChain R) := by
    intro m hm0
    refine ⟨fun ⟨k, h⟩ => h ▸ hgoodt k, fun hm => ?_⟩
    by_contra h
    obtain ⟨N, hN⟩ := ((Set.finite_Iic m).preimage hinj.injOn).bddAbove
    obtain ⟨j, hj⟩ := hnines ((terms (N + 1)).sum)
    have hlg : N + 1 < j := by
      by_contra hjN
      have hmem : nines (terms (N + 1)).sum ∈ terms (N + 1) :=
        (mem_terms _ _).2 ⟨j, by omega, hj⟩
      exact absurd (List.le_sum_of_mem hmem) (by have := nines_gt (terms (N + 1)).sum; omega)
    obtain ⟨f, hf, hf10⟩ := head_ds (show m ≠ 0 by omega)
    have hsm : t (j + 1) ≤ m := by
      rw [t_succ]
      refine Nat.sInf_le ⟨hm0, hfree h j, good_append (hstream j) hm ?_⟩
      intro x hx y hy
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      change x ∈ (stream (j' + 1)).getLast? at hx
      rw [stream_succ, hj, List.getLast?_append_of_ne_nil _ (by rw [nines_ds]; simp),
        nines_last] at hx
      cases hx
      rw [hf] at hy
      cases hy
      intro he
      obtain ⟨r, hr⟩ := he
      omega
    have := hN hsm
    omega
  intro m hm
  have hInB : InB m ↔ ¬ Good (ds m) := by
    constructor
    · rintro ⟨i, hi, he, hge⟩ hg
      have := hg i hi he
      omega
    · intro hg
      by_contra hc
      apply hg
      intro i hi he
      by_contra hle
      exact hc ⟨i, hi, he, by omega⟩
  have ha : (∃ n, 1 ≤ n ∧ a n = m) ↔ ∃ k, t k = m := by
    constructor
    · rintro ⟨n, hn, rfl⟩; exact ⟨n - 1, rfl⟩
    · rintro ⟨k, rfl⟩; exact ⟨k + 1, by omega, rfl⟩
  rw [hInB, ha, hrange m (by omega), good_iff]
