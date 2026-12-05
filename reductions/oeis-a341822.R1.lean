import OMAStatements.S_oeis_a341822

-- Credit: @oglesbyn

/-!
The Gowers–Long bound follows if a maximum 2-increasing sequence can
be chosen with no rising alternation in one coordinate. A rising
alternation has the form a, b, a, b with a < b in four ordered positions.

Pairs of positions from the same first-coordinate layer map to pairs
of second and third coordinates. If two layers map to the same pair,
their positions must form a rising alternation. Injectivity and
Cauchy–Schwarz give the bound.

This extends the monotone-coordinate argument in Zoltán Molnár-Sáska,
"Monochromatic Monotone Path Problems and (3, 2)-Sequences", Lemma 3.1.
-/

namespace OMA.R_oeis_a341822_R1

open OMA.S_oeis_a341822
open scoped BigOperators

private theorem boxes_injective {m n : ℕ} (x y z : Fin m → Fin n)
    (hx : ∀ i j k l, i < j → j < k → k < l →
      x i = x k → x j = x l → ¬ x i < x j)
    (h : ∀ i j, i < j → TwoLess (x i, y i, z i) (x j, y j, z j)) :
    Set.InjOn (fun p : Fin m × Fin m => (y p.1, z p.2)) {p | x p.1 = x p.2} := by
  have ordered {i j : Fin m} (hij : i < j) (heq : x i = x j) :
      y i < y j ∧ z i < z j := by
    simpa [TwoLess, heq] using h i j hij
  have cross {i j : Fin m} (hij : i < j) : y i < y j ∨ z i < z j := by
    rcases h i j hij with h₁ | h₂ | h₃
    · exact Or.inl h₁.2
    · exact Or.inr h₂.2
    · exact Or.inl h₃.1
  have shared {i j : Fin m} (hlt : x i < x j) (he : y i = y j ∨ z i = z j) : i < j := by
    apply lt_of_not_ge
    intro hge
    rcases lt_or_eq_of_le hge with hji | heq
    · rcases he with he | he
      · have hrev : x j < x i ∧ z j < z i := by simpa [TwoLess, he] using h j i hji
        exact (not_lt_of_ge hlt.le) hrev.1
      · have hrev : x j < x i ∧ y j < y i := by simpa [TwoLess, he] using h j i hji
        exact (not_lt_of_ge hlt.le) hrev.1
    · subst j
      exact lt_irrefl _ hlt
  have same_y {i j : Fin m} (heq : x i = x j) (hy : y i = y j) : i = j := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact ((ordered hij heq).1.ne hy).elim
    · rfl
    · exact ((ordered hji heq.symm).1.ne hy.symm).elim
  have same_z {i j : Fin m} (heq : x i = x j) (hz : z i = z j) : i = j := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact ((ordered hij heq).2.ne hz).elim
    · rfl
    · exact ((ordered hji heq.symm).2.ne hz.symm).elim
  have distinct {i j k l : Fin m} (hij : x i = x j) (hkl : x k = x l)
      (hik : x i < x k) (hy : y i = y k) (hz : z j = z l) : False := by
    have hjl' : x j < x l := by simpa only [← hij, ← hkl] using hik
    have hik' : i < k := shared hik (Or.inl hy)
    have hjl : j < l := shared hjl' (Or.inr hz)
    rcases le_total i j with hle | hle
    · have hjk : j < k := by
        apply lt_of_not_ge
        intro hge
        rcases lt_or_eq_of_le hge with hkj | heq
        · exact (hx i k j l hik' hkj hjl hij hkl) hik
        · subst k
          exact (ne_of_lt hik) hij
      have hyij : y i ≤ y j := by
        rcases lt_or_eq_of_le hle with hlt | rfl
        · exact (ordered hlt hij).1.le
        · rfl
      have hzjk : z j < z k := (cross hjk).resolve_left (by rw [← hy]; exact not_lt_of_ge hyij)
      have hzlk : z l < z k := by simpa only [← hz] using hzjk
      have hlk : l < k := by
        apply lt_of_not_ge
        intro hle'
        rcases lt_or_eq_of_le hle' with hlt | heq
        · exact (not_lt_of_ge (ordered hlt hkl).2.le) hzlk
        · subst l
          exact lt_irrefl _ hzlk
      have hylk := (ordered hlk hkl.symm).1
      have hyjl := (cross hjl).resolve_right (by rw [hz]; exact lt_irrefl _)
      exact (not_lt_of_ge hyij) (by simpa only [← hy] using hyjl.trans hylk)
    · have hil : i < l := by
        apply lt_of_not_ge
        intro hge
        rcases lt_or_eq_of_le hge with hli | heq
        · exact (hx j l i k hjl hli hik' hij.symm hkl.symm) hjl'
        · subst l
          exact (ne_of_lt hik) hkl.symm
      have hzji : z j ≤ z i := by
        rcases lt_or_eq_of_le hle with hlt | rfl
        · exact (ordered hlt hij.symm).2.le
        · rfl
      have hyil : y i < y l := (cross hil).resolve_right (by rw [← hz]; exact not_lt_of_ge hzji)
      have hykl : y k < y l := by simpa only [← hy] using hyil
      have hkl' : k < l := by
        apply lt_of_not_ge
        intro hle'
        rcases lt_or_eq_of_le hle' with hlt | heq
        · exact (not_lt_of_ge (ordered hlt hkl.symm).1.le) hykl
        · subst l
          exact lt_irrefl _ hykl
      have hzkl := (ordered hkl' hkl).2
      have hzik := (cross hik').resolve_left (by rw [hy]; exact lt_irrefl _)
      exact (not_lt_of_ge hzji) (by simpa only [← hz] using hzik.trans hzkl)
  intro p hp q hq he
  rcases p with ⟨i,j⟩
  rcases q with ⟨k,l⟩
  change x i = x j at hp
  change x k = x l at hq
  have hy : y i = y k := congrArg Prod.fst he
  have hz : z j = z l := congrArg Prod.snd he
  rcases lt_trichotomy (x i) (x k) with hlt | heq | hlt
  · exact (distinct hp hq hlt hy hz).elim
  · exact Prod.ext (same_y heq hy) (same_z (hp.symm.trans (heq.trans hq)) hz)
  · exact (distinct hq hp hlt hy.symm hz.symm).elim

private theorem bounded_without_alternation {n : ℕ} (l : List (Fin n × Fin n × Fin n))
    (hinc : l.Pairwise TwoLess) (hno : ∀ i j k m : Fin l.length, i < j → j < k → k < m →
      (l.get i).1 = (l.get k).1 → (l.get j).1 = (l.get m).1 → ¬ (l.get i).1 < (l.get j).1) :
    (l.length : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := by
  classical
  let x (i : Fin l.length) := (l.get i).1
  let y (i : Fin l.length) := (l.get i).2.1
  let z (i : Fin l.length) := (l.get i).2.2
  have h : ∀ i j, i < j → TwoLess (x i, y i, z i) (x j, y j, z j) := by
    intro i j hij
    simpa [x,y,z] using List.pairwise_iff_get.mp hinc i j hij
  let layer (v : Fin n) : Finset (Fin l.length) := Finset.univ.filter fun i => x i = v
  let pairs : Finset (Fin l.length × Fin l.length) := Finset.univ.filter fun p => x p.1 = x p.2
  have hsum : l.length = ∑ v, (layer v).card := by
    simpa only [layer, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ) (f := x)
        fun _ _ => Finset.mem_univ _)
  have hpair : pairs.card = ∑ v, (layer v).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (t := Finset.univ) (f := fun p => x p.1)
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro v _
    have hfilter : pairs.filter (fun p => x p.1 = v) = (layer v) ×ˢ (layer v) := by
      ext p
      simp only [pairs, layer, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product]
      exact ⟨fun h => ⟨h.2, h.1.symm.trans h.2⟩, fun h => ⟨h.1.trans h.2.symm, h.1⟩⟩
    simp [hfilter, pow_two]
  have hle : pairs.card ≤ n ^ 2 := by
    simpa [pow_two] using
      (Finset.card_le_card_of_injOn (fun p : Fin l.length × Fin l.length => (y p.1, z p.2))
        (s := pairs) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        (fun _ hp _ hq he => boxes_injective x y z hno h (by simpa [pairs] using hp)
          (by simpa [pairs] using hq) he))
  have hcs : l.length ^ 2 ≤ n * pairs.card := by
    calc
      l.length ^ 2 = (∑ v, (layer v).card) ^ 2 := congrArg (· ^ 2) hsum
      _ ≤ n * ∑ v, (layer v).card ^ 2 := by
        simpa using (Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) (Finset.univ : Finset (Fin n))
          (fun _ => 1) (fun v => (layer v).card))
      _ = n * pairs.card := congrArg (n * ·) hpair.symm
  have hs : (l.length : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
    have hn : l.length ^ 2 ≤ n ^ 3 := by
      calc
        l.length ^ 2 ≤ n * pairs.card := hcs
        _ ≤ n * n ^ 2 := Nat.mul_le_mul_left n hle
        _ = n ^ 3 := by ring
    exact_mod_cast hn
  have hpower : ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = (n : ℝ) ^ (3 : ℕ) := by
    calc
      _ = (n : ℝ) ^ (((3 : ℝ) / 2) * ((2 : ℕ) : ℝ)) :=
        (Real.rpow_mul_natCast (by positivity) _ _).symm
      _ = (n : ℝ) ^ ((3 : ℕ) : ℝ) := by (congr 1; norm_num)
      _ = _ := Real.rpow_natCast _ _
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [hpower]
  exact hs

/-- The numerical cases through seven. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 7 → (a n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2)

/-- Above seven, a longest sequence may be chosen with no rising alternation
in the first coordinate. -/
def H2 : Prop :=
  ∀ (n : ℕ) (l : List (Fin n × Fin n × Fin n)), 7 < n → l.Pairwise TwoLess →
    ∃ s : List (Fin n × Fin n × Fin n),
      s.length = l.length ∧ s.Pairwise TwoLess ∧
        ∀ i j k m : Fin s.length, i < j → j < k → k < m →
          (s.get i).1 = (s.get k).1 → (s.get j).1 = (s.get m).1 → ¬ (s.get i).1 < (s.get j).1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a341822.main := by
  intro hsmall h n
  by_cases hn : n ≤ 7
  · exact hsmall n hn
  have hr : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  have hall : ∀ k ∈ {k | ∃ l : List (Fin n × Fin n × Fin n),
      l.length = k ∧ l.Pairwise TwoLess}, (k : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := by
    intro k hk
    obtain ⟨l, rfl, hinc⟩ := hk
    obtain ⟨s, hsame, hs, hmono⟩ := h n l (Nat.lt_of_not_ge hn) hinc
    simpa [hsame] using bounded_without_alternation s hs hmono
  rw [← Nat.le_floor_iff hr]
  apply csSup_le
  · exact ⟨0, [], rfl, by simp⟩
  · exact fun k hk => (Nat.le_floor_iff hr).2 (hall k hk)

end OMA.R_oeis_a341822_R1
