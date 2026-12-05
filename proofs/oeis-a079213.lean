import OMAStatements.S_oeis_a079213

namespace Proof_oeis_a079213

open Finset PowerSeries
open OMA.S_oeis_a079213

abbrev R := Polynomial ℚ
abbrev S := PowerSeries R
abbrev Point := ℕ × ℕ

def black (p : Point) : Prop := (p.1 + p.2) % 2 = 0

instance (p : Point) : Decidable (black p) := by
  unfold black
  infer_instance

def before (p q : Point) : Prop := p.1 < q.1 ∧ p.2 < q.2

def good (s : Finset Point) : Prop :=
  (∀ p ∈ s, black p) ∧ ∀ p ∈ s, ∀ q ∈ s, p = q ∨ before p q ∨ before q p

def grid (m n : ℕ) : Finset Point := range m ×ˢ range n

noncomputable def chains (m n : ℕ) : Finset (Finset Point) := by
  classical
  exact (grid m n).powerset.filter good

noncomputable def weight (s : Finset Point) : R := Polynomial.X ^ s.card

noncomputable def rect (m n : ℕ) : R := ∑ s ∈ chains m n, weight s

@[simp] theorem mem_grid {p : Point} {m n : ℕ} :
    p ∈ grid m n ↔ p.1 < m ∧ p.2 < n := by simp [grid]

@[simp] theorem mem_chains {s : Finset Point} {m n : ℕ} :
    s ∈ chains m n ↔ s ⊆ grid m n ∧ good s := by
  classical
  simp [chains]

theorem good_subset {s t : Finset Point} (h : s ⊆ t) (ht : good t) : good s :=
  ⟨fun p hp => ht.1 p (h hp), fun p hp q hq => ht.2 p (h hp) q (h hq)⟩

theorem chains_mono {m n r t : ℕ} (hm : m ≤ r) (hn : n ≤ t) :
    chains m n ⊆ chains r t := by
  intro s hs
  obtain ⟨h, hg⟩ := mem_chains.mp hs
  refine mem_chains.mpr ⟨fun p hp => ?_, hg⟩
  have h' := mem_grid.mp (h hp)
  exact mem_grid.mpr ⟨lt_of_lt_of_le h'.1 hm, lt_of_lt_of_le h'.2 hn⟩

theorem corner_notMem {m n : ℕ} {s : Finset Point} (h : s ∈ chains m n) :
    (m, n) ∉ s := by
  intro hs
  exact (Nat.lt_irrefl m) (mem_grid.mp ((mem_chains.mp h).1 hs)).1

theorem insert_corner {m n : ℕ} {s : Finset Point} (h : s ∈ chains m n)
    (hb : black (m, n)) : insert (m, n) s ∈ chains (m + 1) (n + 1) := by
  obtain ⟨hs, hg⟩ := mem_chains.mp h
  have hb' : ∀ p ∈ s, before p (m, n) := fun _ hp => mem_grid.mp (hs hp)
  refine mem_chains.mpr ⟨?_, ?_, ?_⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · simp
    · exact (mem_chains.mp (chains_mono (Nat.le_succ m) (Nat.le_succ n) h)).1 hp
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact hb
    · exact hg.1 p hp
  · intro p hp q hq
    rcases mem_insert.mp hp with rfl | hp <;> rcases mem_insert.mp hq with rfl | hq
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (hb' q hq))
    · exact Or.inr (Or.inl (hb' p hp))
    · exact hg.2 p hp q hq

theorem erase_corner {m n : ℕ} {s : Finset Point} (h : s ∈ chains (m + 1) (n + 1))
    (hc : (m, n) ∈ s) : s.erase (m, n) ∈ chains m n := by
  obtain ⟨hs, hg⟩ := mem_chains.mp h
  refine mem_chains.mpr ⟨?_, good_subset (erase_subset _ _) hg⟩
  intro p hp
  obtain ⟨hne, hp⟩ := mem_erase.mp hp
  have hpg := mem_grid.mp (hs hp)
  rcases hg.2 p hp (m, n) hc with he | hl | hr
  · exact (hne he).elim
  · exact mem_grid.mpr hl
  · exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ hpg.1) hr.1).elim

-- A chain meeting both final edges contains their common corner. Otherwise
-- the two edge points would have incomparable coordinates.
theorem missing_corner (m n : ℕ) :
    ((chains (m + 1) (n + 1)).filter (fun s => (m, n) ∉ s)) =
      chains m (n + 1) ∪ chains (m + 1) n := by
  ext s
  simp only [mem_filter, mem_union]
  constructor
  · rintro ⟨hs, hne⟩
    obtain ⟨hb, hg⟩ := mem_chains.mp hs
    by_cases h : ∃ p ∈ s, p.1 = m
    · obtain ⟨p, hp, hpm⟩ := h
      right
      refine mem_chains.mpr ⟨fun q hq => mem_grid.mpr ⟨(mem_grid.mp (hb hq)).1, ?_⟩, hg⟩
      have hpn := (mem_grid.mp (hb hp)).2
      have hqn := (mem_grid.mp (hb hq)).2
      have hqm := (mem_grid.mp (hb hq)).1
      by_contra hn
      have hqe : q.2 = n := by omega
      rcases hg.2 p hp q hq with he | hl | hr
      · have hpc : p = (m, n) := Prod.ext hpm (by simpa [he] using hqe)
        exact hne (hpc ▸ hp)
      · exact (by have := hl.1; omega)
      · exact (by have := hr.2; omega)
    · left
      refine mem_chains.mpr ⟨fun p hp => mem_grid.mpr ⟨?_, (mem_grid.mp (hb hp)).2⟩, hg⟩
      have hpm := (mem_grid.mp (hb hp)).1
      have hne' : p.1 ≠ m := fun he => h ⟨p, hp, he⟩
      omega
  · rintro (hs | hs)
    · refine ⟨chains_mono (Nat.le_succ m) le_rfl hs, fun hc => ?_⟩
      exact (Nat.lt_irrefl m) (mem_grid.mp ((mem_chains.mp hs).1 hc)).1
    · refine ⟨chains_mono le_rfl (Nat.le_succ n) hs, fun hc => ?_⟩
      exact (Nat.lt_irrefl n) (mem_grid.mp ((mem_chains.mp hs).1 hc)).2

theorem chains_inter (m n : ℕ) :
    chains m (n + 1) ∩ chains (m + 1) n = chains m n := by
  ext s
  simp only [mem_inter]
  constructor
  · rintro ⟨ha, hb⟩
    obtain ⟨ha, hg⟩ := mem_chains.mp ha
    obtain ⟨hb, _⟩ := mem_chains.mp hb
    exact mem_chains.mpr ⟨fun p hp => mem_grid.mpr
      ⟨(mem_grid.mp (ha hp)).1, (mem_grid.mp (hb hp)).2⟩, hg⟩
  · intro hs
    exact ⟨chains_mono le_rfl (Nat.le_succ n) hs, chains_mono (Nat.le_succ m) le_rfl hs⟩

theorem corner_sum (m n : ℕ) :
    (∑ s ∈ (chains (m + 1) (n + 1)).filter (fun s => (m, n) ∈ s), weight s) =
      if black (m, n) then Polynomial.X * rect m n else 0 := by
  classical
  split_ifs with hb
  · rw [rect, mul_sum]
    symm
    refine sum_bij (fun s _ => insert (m, n) s) ?_ ?_ ?_ ?_
    · intro s hs
      exact mem_filter.mpr ⟨insert_corner hs hb, mem_insert_self _ _⟩
    · intro s hs t ht he
      have h := congrArg (fun u : Finset Point => u.erase (m, n)) he
      simpa only [erase_insert (corner_notMem hs), erase_insert (corner_notMem ht)] using h
    · intro s hs
      obtain ⟨hs, hc⟩ := mem_filter.mp hs
      exact ⟨s.erase (m, n), erase_corner hs hc, insert_erase hc⟩
    · intro s hs
      simp only [weight, card_insert_of_notMem (corner_notMem hs), pow_succ]
      exact mul_comm _ _
  · apply sum_eq_zero
    intro s hs
    obtain ⟨hs, hc⟩ := mem_filter.mp hs
    exact (hb ((mem_chains.mp hs).2.1 _ hc)).elim

-- Inclusion-exclusion on the two smaller boards leaves precisely the
-- chains containing the corner, whose insertion contributes one factor of y.
theorem rect_step (m n : ℕ) :
    rect (m + 1) (n + 1) - rect m (n + 1) - rect (m + 1) n + rect m n =
      if black (m, n) then Polynomial.X * rect m n else 0 := by
  classical
  have h := sum_filter_add_sum_filter_not (chains (m + 1) (n + 1)) (fun s => (m, n) ∈ s) weight
  rw [missing_corner, corner_sum, ← rect] at h
  have hu := sum_union_inter (s₁ := chains m (n + 1)) (s₂ := chains (m + 1) n) (f := weight)
  rw [chains_inter, ← rect, ← rect, ← rect] at hu
  linear_combination -h + hu

@[simp] theorem chains_zero_left (n : ℕ) : chains 0 n = {∅} := by
  ext s
  simp [grid]
  rintro rfl
  simp [good]

@[simp] theorem chains_zero_right (n : ℕ) : chains n 0 = {∅} := by
  ext s
  simp [grid]
  rintro rfl
  simp [good]

@[simp] theorem rect_zero_left (n : ℕ) : rect 0 n = 1 := by simp [rect, weight]
@[simp] theorem rect_zero_right (n : ℕ) : rect n 0 = 1 := by simp [rect, weight]

theorem rect_symm (m n : ℕ) : rect m n = rect n m := by
  classical
  let e := (Equiv.prodComm ℕ ℕ).toEmbedding
  have he (p : Point) : e p = p.swap := rfl
  have hh (s : Finset Point) (a b : ℕ) :
      s ∈ chains a b → s.map e ∈ chains b a := by
    rintro hs
    obtain ⟨hs, hg⟩ := mem_chains.mp hs
    refine mem_chains.mpr ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
      exact mem_grid.mpr ⟨(mem_grid.mp (hs hq)).2, (mem_grid.mp (hs hq)).1⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
      simpa [black, he, Nat.add_comm] using hg.1 q hq
    · intro p hp q hq
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hp
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hq
      simpa [he, before, and_comm, Prod.swap_inj] using hg.2 u hu v hv
  refine sum_bij (fun s _ => s.map e) (fun s hs => hh s m n hs) ?_ ?_ ?_
  · intro s _ t _ h
    exact map_inj.mp h
  · intro s hs
    refine ⟨s.map e, hh s n m hs, ?_⟩
    rw [map_map]
    have h : e.trans e = Function.Embedding.refl Point := by ext p <;> rfl
    rw [h, map_refl]
  · intro s _
    simp [weight]

/- Extend the rectangle counts by zero at negative dimensions. -/
noncomputable def padded (m n : ℤ) : R :=
  if 0 ≤ m ∧ 0 ≤ n then rect m.toNat n.toNat else 0

@[simp] theorem padded_nat (m n : ℕ) : padded (m : ℤ) (n : ℤ) = rect m n := by
  simp [padded]

@[simp] theorem padded_zero_nat (n : ℕ) : padded 0 (n : ℤ) = 1 := by
  simpa only [Nat.cast_zero, rect_zero_left] using padded_nat 0 n

@[simp] theorem padded_nat_zero (n : ℕ) : padded (n : ℤ) 0 = 1 := by
  simpa only [Nat.cast_zero, rect_zero_right] using padded_nat n 0

theorem padded_neg_left {m : ℤ} (h : m < 0) (n : ℤ) : padded m n = 0 := by
  simp [padded, not_le.mpr h]

theorem padded_neg_right {n : ℤ} (h : n < 0) (m : ℤ) : padded m n = 0 := by
  simp [padded, not_le.mpr h]

theorem padded_symm (m n : ℤ) : padded m n = padded n m := by
  by_cases h : 0 ≤ m ∧ 0 ≤ n
  · simp [padded, h.1, h.2, rect_symm m.toNat n.toNat]
  · rw [padded, padded, if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩)]

noncomputable def origin (m n : ℤ) : R := if m = 0 ∧ n = 0 then 1 else 0

theorem padded_step (m n : ℤ) :
    padded m n - padded (m - 1) n - padded m (n - 1) + padded (m - 1) (n - 1) =
      origin m n + (if m % 2 = n % 2 then Polynomial.X * padded (m - 1) (n - 1) else 0) := by
  by_cases hm : 0 ≤ m
  · by_cases hn : 0 ≤ n
    · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      cases a with
      | zero =>
        cases b with
        | zero => simp [padded, origin]
        | succ b =>
          have hb : (b.succ : ℤ) ≠ 0 := by omega
          have he : (b.succ : ℤ) - 1 = b := by omega
          simp only [Nat.cast_zero, he, padded_zero_nat,
            padded_neg_left (show (0 : ℤ) - 1 < 0 by decide), origin, hb, and_false,
            if_false, mul_zero, ite_self, add_zero, sub_zero, sub_self]
      | succ a =>
        cases b with
        | zero =>
          have ha : (a.succ : ℤ) ≠ 0 := by omega
          have he : (a.succ : ℤ) - 1 = a := by omega
          simp only [Nat.cast_zero, he, padded_nat_zero,
            padded_neg_right (show (0 : ℤ) - 1 < 0 by decide), origin, ha, false_and,
            if_false, mul_zero, ite_self, add_zero, sub_self]
        | succ b =>
          have he₁ : (a.succ : ℤ) - 1 = a := by omega
          have he₂ : (b.succ : ℤ) - 1 = b := by omega
          have ha : (a.succ : ℤ) ≠ 0 := by omega
          have he : ((a.succ : ℤ) % 2 = (b.succ : ℤ) % 2) ↔ black (a, b) := by
            unfold black
            dsimp
            omega
          simp only [he₁, he₂, padded_nat, origin, ha, false_and, if_false, zero_add, he]
          exact rect_step a b
    · have hn' : n - 1 < 0 := by omega
      simp [padded_neg_right (not_le.mp hn), padded_neg_right hn', origin,
        show n ≠ 0 by omega]
  · have hm' : m - 1 < 0 := by omega
    simp [padded_neg_left (not_le.mp hm), padded_neg_left hm', origin,
      show m ≠ 0 by omega]

/- Add the four consecutive first differences. At equal parity exactly two
   of the four corners can contribute a black square. -/
theorem padded_step_two (m n : ℤ) (h : m % 2 = n % 2) :
    padded m n + padded (m - 2) (n - 2) -
        Polynomial.X * padded (m - 1) (n - 1) - Polynomial.X * padded (m - 2) (n - 2) =
      padded (m - 2) n + padded m (n - 2) + origin m n + origin (m - 1) (n - 1) := by
  have h₁ := padded_step m n
  have h₂ := padded_step (m - 1) n
  have h₃ := padded_step m (n - 1)
  have h₄ := padded_step (m - 1) (n - 1)
  have hn₂ : (m - 1) % 2 ≠ n % 2 := by omega
  have hn₃ : m % 2 ≠ (n - 1) % 2 := by omega
  have hn₄ : (m - 1) % 2 = (n - 1) % 2 := by omega
  have ho₂ : origin (m - 1) n = 0 := if_neg (by omega)
  have ho₃ : origin m (n - 1) = 0 := if_neg (by omega)
  have hs (z : ℤ) : z - 1 - 1 = z - 2 := by omega
  simp only [h, if_true] at h₁
  simp only [hn₂, if_false, ho₂, hs] at h₂
  simp only [hn₃, if_false, ho₃, hs] at h₃
  simp only [hn₄, if_true, hs] at h₄
  linear_combination h₁ + h₂ + h₃ + h₄

noncomputable def slice (d n : ℤ) : R := padded (n + 2 * d) n

-- The coefficient at n counts chains in the rectangle of dimensions n + 2d and n.
noncomputable def diagonal (d : ℤ) : S := PowerSeries.mk fun n => slice d n

noncomputable def kernel : S := 1 + X ^ 2 - y * X - y * X ^ 2

theorem coeff_shift (d : ℤ) (n k : ℕ) :
    coeff n (X ^ k * diagonal d) = slice d ((n : ℤ) - k) := by
  rw [coeff_X_pow_mul']
  split_ifs with h
  · simp [diagonal, Nat.cast_sub h]
  · exact (padded_neg_right (by omega) _).symm

theorem coeff_source (d : ℤ) (n : ℕ) :
    coeff n (if d = 0 then (1 + X : S) else 0) =
      origin ((n : ℤ) + 2 * d) n + origin ((n : ℤ) + 2 * d - 1) ((n : ℤ) - 1) := by
  have h₀ : ((n : ℤ) + 2 * d = 0 ∧ (n : ℤ) = 0) ↔ d = 0 ∧ n = 0 := by omega
  have h₁ : ((n : ℤ) + 2 * d - 1 = 0 ∧ (n : ℤ) - 1 = 0) ↔ d = 0 ∧ n = 1 := by omega
  simp only [origin, h₀, h₁]
  by_cases hd : d = 0 <;> simp [hd, coeff_one, coeff_X]

theorem diagonal_step (d : ℤ) :
    kernel * diagonal d = diagonal (d - 1) + X ^ 2 * diagonal (d + 1) +
      (if d = 0 then 1 + X else 0) := by
  apply PowerSeries.ext
  intro n
  rw [show kernel * diagonal d = diagonal d + X ^ 2 * diagonal d -
      C Polynomial.X * (X ^ 1 * diagonal d) - C Polynomial.X * (X ^ 2 * diagonal d) by
        unfold kernel y
        ring]
  simp only [map_add, map_sub, coeff_C_mul, coeff_shift, coeff_source]
  simp only [diagonal, coeff_mk, slice, Nat.cast_ofNat]
  have h := padded_step_two ((n : ℤ) + 2 * d) n (by omega)
  have e₁ : (n : ℤ) + 2 * d - 1 = (n : ℤ) - 1 + 2 * d := by omega
  have e₂ : (n : ℤ) + 2 * d - 2 = (n : ℤ) - 2 + 2 * d := by omega
  have e₃ : (n : ℤ) + 2 * d - 2 = (n : ℤ) + 2 * (d - 1) := by omega
  have e₄ : (n : ℤ) + 2 * d = (n : ℤ) - 2 + 2 * (d + 1) := by omega
  convert h using 1
  · simp only [Nat.cast_one, e₁, e₂]
  · simp only [e₃, ← e₄, add_assoc]

theorem diagonal_neg_one : diagonal (-1) = X ^ 2 * diagonal 1 := by
  apply PowerSeries.ext
  intro n
  rw [coeff_shift]
  simp only [diagonal, coeff_mk, slice, Nat.cast_ofNat]
  change padded ((n : ℤ) + 2 * (-1)) n = padded ((n : ℤ) - 2 + 2 * 1) ((n : ℤ) - 2)
  rw [padded_symm]
  congr 1
  omega

theorem diagonal_main :
    kernel * diagonal 0 = 1 + X + 2 * X ^ 2 * diagonal 1 := by
  have h := diagonal_step 0
  rw [show (0 : ℤ) - 1 = -1 by decide, show (0 : ℤ) + 1 = 1 by decide,
    diagonal_neg_one, if_pos rfl] at h
  linear_combination h

/- The neighboring diagonals have vanishing two-by-two determinants.
   The recurrence moves each determinant one step outward and multiplies
   it by X squared. Induction on the coefficient index proves vanishing. -/
noncomputable def determinant (d : ℤ) : S :=
  diagonal d * diagonal (d + 2) - diagonal (d + 1) ^ 2

theorem determinant_step (d : ℤ) (hd : 0 ≤ d) :
    determinant d = X ^ 2 * determinant (d + 1) := by
  have h₁ := diagonal_step (d + 1)
  have h₂ := diagonal_step (d + 2)
  rw [if_neg (by omega : d + 1 ≠ 0), add_zero,
    show d + 1 - 1 = d by omega, show d + 1 + 1 = d + 2 by omega] at h₁
  rw [if_neg (by omega : d + 2 ≠ 0), add_zero,
    show d + 2 - 1 = d + 1 by omega, show d + 2 + 1 = d + 3 by omega] at h₂
  unfold determinant
  rw [show d + 1 + 2 = d + 3 by omega, show d + 1 + 1 = d + 2 by omega]
  linear_combination -diagonal (d + 2) * h₁ + diagonal (d + 1) * h₂

theorem determinant_zero (d : ℤ) (hd : 0 ≤ d) : determinant d = 0 := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    rw [determinant_step d hd, coeff_X_pow_mul', map_zero]
    split_ifs with h
    · exact (ih (n - 2) (by omega) (d + 1) (by omega)).trans (map_zero _)
    · rfl

theorem diagonal_square :
    (diagonal 0) ^ 2 * (kernel ^ 2 - 4 * X ^ 2) = (1 + X) ^ 2 := by
  have h₁ := diagonal_step 1
  norm_num at h₁
  have hd := determinant_zero 0 (by decide)
  unfold determinant at hd
  norm_num at hd
  have h : kernel * diagonal 0 * diagonal 1 =
      diagonal 0 ^ 2 + X ^ 2 * diagonal 1 ^ 2 := by
    linear_combination diagonal 0 * h₁ + X ^ 2 * hd
  have hm : kernel * diagonal 0 - 2 * X ^ 2 * diagonal 1 = 1 + X := by
    linear_combination diagonal_main
  rw [← hm]
  linear_combination 4 * X ^ 2 * h

def finPoints (n : ℕ) : (Fin n × Fin n) ↪ Point :=
  Function.Embedding.prodMap Fin.valEmbedding Fin.valEmbedding

theorem good_fin {n : ℕ} (s : Finset (Fin n × Fin n)) :
    good (s.map (finPoints n)) ↔
      (∀ p ∈ s, (p.1.val + p.2.val) % 2 = 0) ∧
        ∀ p ∈ s, ∀ q ∈ s, p = q ∨ (p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2) := by
  simp only [good, forall_mem_map, black, before, Function.Embedding.apply_eq_iff_eq]
  rfl

theorem card_chain_fiber (n k : ℕ) :
    T n k = ((chains n n).filter (fun s => s.card = k)).card := by
  classical
  unfold T
  let e := finPoints n
  refine card_bij (fun s _ => s.map e) ?_ ?_ ?_
  · intro s hs
    obtain ⟨hs, hg⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨mem_chains.mpr ⟨?_, (good_fin s).mpr hg⟩, ?_⟩
    · intro p hp
      obtain ⟨q, _, rfl⟩ := mem_map.mp hp
      exact mem_grid.mpr ⟨q.1.isLt, q.2.isLt⟩
    · rw [card_map]
      exact (mem_powersetCard.mp hs).2
  · intro s _ t _ h
    exact map_inj.mp h
  · intro s hs
    obtain ⟨hs, hk⟩ := mem_filter.mp hs
    obtain ⟨hs, hg⟩ := mem_chains.mp hs
    let t := s.preimage e e.injective.injOn
    have hmap : t.map e = s := by
      ext p
      constructor
      · intro h
        obtain ⟨q, hq, rfl⟩ := mem_map.mp h
        exact mem_preimage.mp hq
      · intro h
        obtain ⟨h₁, h₂⟩ := mem_grid.mp (hs h)
        let q : Fin n × Fin n := (⟨p.1, h₁⟩, ⟨p.2, h₂⟩)
        exact mem_map.mpr ⟨q, mem_preimage.mpr h, rfl⟩
    refine ⟨t, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩, hmap⟩
    · rw [← card_map e, hmap, hk]
    · apply (good_fin t).mp
      change good (t.map e)
      rwa [hmap]

theorem chain_card_le {m n : ℕ} {s : Finset Point} (hs : s ∈ chains m n) : s.card ≤ m := by
  obtain ⟨hs, hg⟩ := mem_chains.mp hs
  have h := card_le_card_of_injOn (s := s) (t := range m) Prod.fst
    (fun _ hp => mem_range.mpr (mem_grid.mp (hs hp)).1) (by
      intro p hp q hq he
      rcases hg.2 p hp q hq with heq | hl | hr
      · exact heq
      · exact (Nat.ne_of_lt hl.1 he).elim
      · exact (Nat.ne_of_lt hr.1 he.symm).elim)
  simpa using h

theorem diagonal_zero_eq : diagonal 0 = G := by
  classical
  apply PowerSeries.ext
  intro n
  simp only [diagonal, G, coeff_mk, slice, mul_zero, add_zero, padded_nat]
  unfold rect
  have hsize : ∀ s ∈ chains n n, s.card ∈ range (n + 1) :=
    fun _ hs => mem_range.mpr (Nat.lt_succ_of_le (chain_card_le hs))
  rw [← sum_fiberwise_of_maps_to hsize weight]
  apply sum_congr rfl
  intro k _
  rw [card_chain_fiber]
  calc
    (∑ s ∈ (chains n n).filter (fun s => s.card = k), weight s) =
        ∑ _s ∈ (chains n n).filter (fun s => s.card = k), (Polynomial.X : R)^k := by
      apply sum_congr rfl
      intro s hs
      rw [weight, (mem_filter.mp hs).2]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem checkerboard_identity :
    G ^ 2 * ((1 + X - X * y) * ((1 - X) ^ 2 - X * y * (1 + X))) = 1 + X := by
  have h := diagonal_square
  rw [diagonal_zero_eq] at h
  have hfac : kernel ^ 2 - 4 * X ^ 2 =
      (1 + X) * ((1 + X - X * y) * ((1 - X) ^ 2 - X * y * (1 + X))) := by
    unfold kernel
    ring
  rw [hfac] at h
  have hunit : IsUnit (1 + X : S) := isUnit_iff_constantCoeff.mpr (by simp)
  apply hunit.mul_left_cancel
  rw [← mul_left_comm, h, pow_two]

end Proof_oeis_a079213

theorem OMA.solution : type_of% @OMA.S_oeis_a079213.main := by
  exact Proof_oeis_a079213.checkerboard_identity
