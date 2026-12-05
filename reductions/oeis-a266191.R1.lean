import OMAStatements.S_oeis_a266191
import Mathlib

namespace OMA.R_oeis_a266191_R1

open OMA.S_oeis_a266191

/-- If the odd bits are zero, multiplying by four and appending a base-four digit
of zero or one keeps them zero. -/
private theorem append_spaced (x d : ℕ) (hd : d ≤ 1)
    (hx : ∀ i : ℕ, x.testBit (2 * i + 1) = false) :
    ∀ i : ℕ, (4 * x + d).testBit (2 * i + 1) = false := by
  intro i
  cases i with
  | zero =>
    rw [show 2 * 0 + 1 = 1 by decide, Nat.testBit_eq_decide_div_mod_eq]
    have h : (4 * x + d) / 2 ^ 1 = 2 * x := by norm_num; omega
    rw [h]
    simp
  | succ i =>
    rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega, Nat.testBit_add]
    have h : (4 * x + d) / 2 ^ 2 = x := by norm_num; omega
    simpa only [h] using hx i

private theorem fibbinary_of_spaced (x : ℕ)
    (h : ∀ i : ℕ, x.testBit (2 * i + 1) = false) : IsFibbinary x := by
  unfold IsFibbinary
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [Nat.add_comm 1, h]; simp
  · rw [h]; simp

/-- A block of even-position ones, shifted by an even number of places, is fibbinary. -/
private theorem block_fibbinary (d l : ℕ) :
    IsFibbinary ((∑ j ∈ Finset.range d, 4 ^ j) * 4 ^ l) := by
  let r (n : ℕ) := ∑ j ∈ Finset.range n, 4 ^ j
  have hr : ∀ n i : ℕ, (r n).testBit (2 * i + 1) = false := by
    intro n
    induction n with
    | zero => simp [r]
    | succ n ih =>
      have e : r (n + 1) = 4 * r n + 1 := by
        unfold r
        rw [Finset.sum_range_succ']
        simp_rw [pow_zero, pow_succ, ← Finset.sum_mul]
        ring
      rw [e]
      exact append_spaced _ _ (by decide) ih
  apply fibbinary_of_spaced
  change ∀ i, (r d * 4 ^ l).testBit (2 * i + 1) = false
  induction l with
  | zero => simpa using hr d
  | succ l ih =>
    have e : r d * 4 ^ (l + 1) = 4 * (r d * 4 ^ l) + 0 := by rw [pow_succ]; ring
    rw [e]
    exact append_spaced _ _ (by decide) ih

/-- Pigeonhole among binary alternating blocks produces arbitrarily large multiples. -/
private theorem arbitrarily_large_multiple (c B : ℕ) :
    ∃ m : ℕ, B < m ∧ IsFibbinary (m * c) := by
  by_cases hc : c = 0
  · subst c
    exact ⟨B + 1, by omega, by simp [IsFibbinary]⟩
  have hc0 : 0 < c := Nat.pos_of_ne_zero hc
  let r (n : ℕ) := ∑ j ∈ Finset.range n, 4 ^ j
  let f : Fin (c + 1) → Fin c := fun i => ⟨r i.val % c, Nat.mod_lt _ hc0⟩
  have noninjective : ¬ Function.Injective f := by
    intro hinj
    have hcard := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨x, y, he, hd⟩ : ∃ x y, f x = f y ∧ x ≠ y := by
    by_contra hc
    apply noninjective
    intro x y he
    by_contra hne
    exact hc ⟨x, y, he, hne⟩
  have he' : r x.val ≡ r y.val [MOD c] := congrArg Fin.val he
  have hd' : x.val ≠ y.val := fun h => hd (Fin.ext h)
  have hxy : ∃ i j : ℕ, i < j ∧ r j ≡ r i [MOD c] := by
    rcases lt_or_gt_of_ne hd' with h | h
    · exact ⟨x.val, y.val, h, he'.symm⟩
    · exact ⟨y.val, x.val, h, he'⟩
  obtain ⟨i, j, hij, h⟩ := hxy
  let d := j - i
  have hd0 : 0 < d := by dsimp [d]; omega
  have hsplit : r j = r i + r d * 4 ^ i := by
    have hj : j = i + d := by dsimp [d]; omega
    rw [hj]
    unfold r
    rw [Finset.sum_range_add]
    congr 1
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k _ => by rw [pow_add]; ring)
  have hdiv : c ∣ r d * 4 ^ i := by
    have hh : (r d * 4 ^ i + r i) ≡ 0 + r i [MOD c] := by
      simpa only [hsplit, add_comm, zero_add] using h
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' (r i) hh)
  let L := c * (B + 1)
  obtain ⟨m, hm⟩ := Dvd.dvd.mul_right hdiv (4 ^ L)
  have hme : r d * 4 ^ (i + L) = c * m := by
    rw [pow_add, ←mul_assoc]
    exact hm
  have hr1 : 1 ≤ r d := by
    unfold r
    have h0 : 0 ∈ Finset.range d := Finset.mem_range.mpr hd0
    exact (by
      have hsingle := Finset.single_le_sum (f := fun j : ℕ => 4 ^ j)
        (fun j _ => Nat.zero_le _) h0
      simpa using hsingle)
  have hL : c * B < 4 ^ (i + L) := by
    have hp : (i + L) < 4 ^ (i + L) := by
      have h2 := Nat.lt_two_pow_self (n := i + L)
      exact lt_of_lt_of_le h2 (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)
    dsimp [L] at hp
    nlinarith
  have hmul : c * B < c * m := by
    rw [←hme]
    exact hL.trans_le (Nat.le_mul_of_pos_left _ (by omega : 0 < r d))
  refine ⟨m, Nat.lt_of_mul_lt_mul_left hmul, ?_⟩
  rw [mul_comm, ←hme]
  exact block_fibbinary d (i + L)

private theorem fresh_next (L : List ℕ) : next L ∉ L := by
  let c := L.getLastD 0 * L.dropLast.getLastD 0
  obtain ⟨m, hm, hp⟩ := arbitrarily_large_multiple c L.sum
  have mpos : 0 < m := by omega
  have member_bound : ∀ (l : List ℕ) (v : ℕ), v ∈ l → v ≤ l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons a tail ih =>
      intro v hv
      rw [List.mem_cons] at hv
      rcases hv with rfl | hv
      · simp
      · have h := ih v hv
        simp only [List.sum_cons]
        omega
  have mfree : m ∉ L := fun h => (not_lt_of_ge (member_bound L m h)) hm
  have hs : {m : ℕ | 0 < m ∧ m ∉ L ∧ IsFibbinary (m * L.getLastD 0 * L.dropLast.getLastD 0)}.Nonempty := by
    exact ⟨m, mpos, mfree, by simpa only [c, Nat.mul_assoc] using hp⟩
  exact (Nat.sInf_mem hs).2.1

private theorem length_terms (n : ℕ) : (terms n).length = n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [terms, List.length_append, List.length_singleton, ih]

private theorem nodup_terms (n : ℕ) : (terms n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp [terms, List.nodup_append, ih]
    intro a ha he
    exact fresh_next _ (he ▸ ha)

private theorem prefix_value {i n m : ℕ} (h : n ≤ m) (hi : i < n + 3) :
    (terms m).getD i 0 = (terms n).getD i 0 := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hi' : i < (terms m).length := by rw [length_terms]; omega
    have hi'' : i < (terms m ++ [next (terms m)]).length := by simp; omega
    rw [terms, List.getD_eq_getElem _ 0 hi'', List.getElem_append_left hi',
      ← List.getD_eq_getElem _ 0 hi', ih]

private theorem injection : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = m := by
  intro n m hn hm h
  let M := max (n - 1) (m - 1)
  have hnM : n - 1 ≤ M := le_max_left _ _
  have hmM : m - 1 ≤ M := le_max_right _ _
  have hnval := prefix_value (i := n - 1) hnM (by omega)
  have hmval := prefix_value (i := m - 1) hmM (by omega)
  change (terms (n - 1)).getD (n - 1) 0 = (terms (m - 1)).getD (m - 1) 0 at h
  have eq := hnval.trans (h.trans hmval.symm)
  have hni : n - 1 < (terms M).length := by rw [length_terms]; omega
  have hmi : m - 1 < (terms M).length := by rw [length_terms]; omega
  rw [List.getD_eq_getElem _ 0 hni, List.getD_eq_getElem _ 0 hmi] at eq
  have hidx := (nodup_terms M).getElem_inj_iff.mp eq
  omega

/-- Surjectivity on positive even values. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k → Even k → ∃ n : ℕ, 1 ≤ n ∧ a n = k

/-- Surjectivity on positive odd values. -/
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → Odd k → ∃ n : ℕ, 1 ≤ n ∧ a n = k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266191.main := by
  intro he ho
  refine ⟨injection, fun k hk => ?_⟩
  rcases Nat.even_or_odd k with h | h
  · exact he k hk h
  · exact ho k hk h

end OMA.R_oeis_a266191_R1
