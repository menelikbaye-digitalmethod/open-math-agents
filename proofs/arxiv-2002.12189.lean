import OMAStatements.S_arxiv_2002_12189
import Mathlib

/-!
Theorem 3.1 (following the paper): `π 0 = 0`, the value `2` sits at a position at most `2`, and
position `2n - 2` carries a value at least `2n - 2`. Of the positions of the values `3, 4, 5`
at most one lies before the position of `2` and at most one after position `2n - 2`, so one lies
between, which gives an occurrence of `1234`.

Theorem 3.7: because `π 0 = 0`, avoiding `1324` means avoiding `213` after position `0`. Let `l`
be the position of the largest value and `w = π (2n - 1)`. Away from the positions `l` and
`2n - 1` the entries increase, so counting the smaller values gives
`π t = t - [l < t] + [w < π t]` there; with the Dumont condition this forces `π` to be the
identity or the explicit shape `g` with `w` odd and `w ≤ l ≤ 2n - 2`. These shapes are indexed
by the ordered pairs of distinct elements of `{0, …, n - 1}`, so there are `n² - n + 1` in all.
-/

open OMA.S_arxiv_2002_12189

namespace Arxiv200212189Proof

lemma mk4 {m : ℕ} (π : Equiv.Perm (Fin m)) (p : Fin 4 → ℕ) (i j k l : Fin m)
    (hij : i < j) (hjk : j < k) (hkl : k < l)
    (c01 : (π i).val < (π j).val ↔ p 0 < p 1) (c10 : (π j).val < (π i).val ↔ p 1 < p 0)
    (c02 : (π i).val < (π k).val ↔ p 0 < p 2) (c20 : (π k).val < (π i).val ↔ p 2 < p 0)
    (c03 : (π i).val < (π l).val ↔ p 0 < p 3) (c30 : (π l).val < (π i).val ↔ p 3 < p 0)
    (c12 : (π j).val < (π k).val ↔ p 1 < p 2) (c21 : (π k).val < (π j).val ↔ p 2 < p 1)
    (c13 : (π j).val < (π l).val ↔ p 1 < p 3) (c31 : (π l).val < (π j).val ↔ p 3 < p 1)
    (c23 : (π k).val < (π l).val ↔ p 2 < p 3) (c32 : (π l).val < (π k).val ↔ p 3 < p 2) :
    Contains π p := by
  refine ⟨![i, j, k, l], ?_, ?_⟩
  · refine Fin.strictMono_iff_lt_succ.mpr ?_
    intro a
    fin_cases a
    · exact hij
    · exact hjk
    · exact hkl
  · intro a b
    fin_cases a <;> fin_cases b <;> simp only [Fin.lt_def] <;>
      first | assumption | exact iff_of_false (lt_irrefl _) (lt_irrefl _)

lemma fix_zero {m : ℕ} (π : Equiv.Perm (Fin m)) (hπ : IsDumont4 π) (i : Fin m) (hi : i.val = 0) :
    (π i).val = 0 := by
  set p := π.symm i with hp
  have hpi : π p = i := by simp [hp]
  by_contra hne
  have hp0 : p.val ≠ 0 := by
    intro h0
    have : p = i := Fin.ext (by omega)
    rw [this] at hpi
    exact hne (by rw [hpi]; exact hi)
  have := hπ p (by rw [hpi, Fin.lt_def]; omega)
  rw [hpi, hi] at this
  exact (Nat.not_even_one) (by simpa using this.2)

/-- Theorem 3.1. -/
lemma thm31 (n : ℕ) (hn : 4 ≤ n) (π : Equiv.Perm (Fin (2 * n))) (hπ : IsDumont4 π) :
    Contains π ![0, 1, 2, 3] := by
  have h0 := fix_zero π hπ ⟨0, by omega⟩ rfl
  -- the position of the value `v`
  have pos : ∀ v : ℕ, v < 2 * n → ∃ p : Fin (2 * n), (π p).val = v := by
    intro v hv
    exact ⟨π.symm ⟨v, hv⟩, by simp⟩
  -- a value `v` with `v + 1` odd sits at a position at most `v`
  have nodef : ∀ p : Fin (2 * n), ¬ Even ((π p).val + 1) → p.val ≤ (π p).val := by
    intro p hp
    by_contra h
    exact hp (hπ p (by rw [Fin.lt_def]; omega)).2
  have nodefp : ∀ p : Fin (2 * n), ¬ Even (p.val + 1) → p.val ≤ (π p).val := by
    intro p hp
    by_contra h
    exact hp (hπ p (by rw [Fin.lt_def]; omega)).1
  obtain ⟨p2, hp2⟩ := pos 2 (by omega)
  obtain ⟨p3, hp3⟩ := pos 3 (by omega)
  obtain ⟨p4, hp4⟩ := pos 4 (by omega)
  obtain ⟨p5, hp5⟩ := pos 5 (by omega)
  have hp2le : p2.val ≤ 2 := by
    have := nodef p2 (by rw [hp2]; decide); omega
  have hp4le : p4.val ≤ 4 := by
    have := nodef p4 (by rw [hp4]; decide); omega
  obtain ⟨q, hqval⟩ : ∃ q : Fin (2 * n), q.val = 2 * n - 2 := ⟨⟨2 * n - 2, by omega⟩, rfl⟩
  have hqv : 2 * n - 2 ≤ (π q).val := by
    have := nodefp q (by
      rw [hqval, Nat.even_add_one, not_not]
      exact ⟨n - 1, by omega⟩)
    omega
  have inj : ∀ a b : Fin (2 * n), (π a).val ≠ (π b).val → a.val ≠ b.val := by
    intro a b hab h
    exact hab (by rw [Fin.ext h])
  have z0 : ∀ a : Fin (2 * n), (π a).val ≠ 0 → a.val ≠ 0 := by
    intro a ha h
    exact ha (fix_zero π hπ a h)
  have a1 := inj p2 p3 (by omega)
  have a2 := inj p2 p4 (by omega)
  have a3 := inj p2 p5 (by omega)
  have a4 := inj p3 p4 (by omega)
  have a5 := inj p3 p5 (by omega)
  have a6 := inj p4 p5 (by omega)
  have b1 := inj p3 q (by omega)
  have b2 := inj p4 q (by omega)
  have b3 := inj p5 q (by omega)
  have c1 := z0 p2 (by omega)
  have c2 := z0 p3 (by omega)
  have c3 := z0 p4 (by omega)
  have c4 := z0 p5 (by omega)
  have hq1 := p3.isLt
  have hq2 := p4.isLt
  have hq3 := p5.isLt
  have key : ∃ x : Fin (2 * n), p2.val < x.val ∧ x.val < 2 * n - 2 ∧ 3 ≤ (π x).val ∧
      (π x).val ≤ 5 := by
    by_cases h3 : p2.val < p3.val ∧ p3.val < 2 * n - 2
    · exact ⟨p3, h3.1, h3.2, by omega, by omega⟩
    by_cases h4 : p2.val < p4.val ∧ p4.val < 2 * n - 2
    · exact ⟨p4, h4.1, h4.2, by omega, by omega⟩
    by_cases h5 : p2.val < p5.val ∧ p5.val < 2 * n - 2
    · exact ⟨p5, h5.1, h5.2, by omega, by omega⟩
    exfalso
    omega
  obtain ⟨x, hx1, hx2, hx3, hx4⟩ := key
  obtain ⟨z, hz⟩ : ∃ z : Fin (2 * n), z.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hz0 : (π z).val = 0 := fix_zero π hπ z hz
  generalize hX : (π x).val = X at hx3 hx4
  generalize hQ : (π q).val = Q at hqv
  refine mk4 π _ z p2 x q (by rw [Fin.lt_def]; omega)
    (by rw [Fin.lt_def]; omega) (by rw [Fin.lt_def]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [hz0, hp2, hX, hQ] <;> simp <;> omega


/-- The explicit shape: position `m - 1` carries `w`, position `l` carries `m - 1`, and the other
entries increase. -/
def g (m w l t : ℕ) : ℕ :=
  if t = m - 1 then w else if t = l then m - 1 else if t < w then t else if t < l then t + 1 else t

lemma no213 {m : ℕ} (π : Equiv.Perm (Fin m)) (hπ : IsDumont4 π)
    (hav : ¬ Contains π ![0, 2, 1, 3]) (j k l : Fin m) (hj : 0 < j.val) (hjk : j < k)
    (hkl : k < l) (h1 : (π k).val < (π j).val) (h2 : (π j).val < (π l).val) : False := by
  obtain ⟨z, hz⟩ : ∃ z : Fin m, z.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hz0 : (π z).val = 0 := fix_zero π hπ z hz
  have hjk' := Fin.lt_def.mp hjk
  have hkl' := Fin.lt_def.mp hkl
  have hk0 : 0 < (π k).val := by
    by_contra h
    have : k = z := π.injective (Fin.ext (by omega))
    rw [this] at hjk'; omega
  apply hav
  refine mk4 π _ z j k l (by rw [Fin.lt_def]; omega) hjk hkl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (try simp only [hz0]) <;> (try simp) <;> omega

lemma card_lt {m : ℕ} (π : Equiv.Perm (Fin m)) (t : Fin m) :
    (Finset.univ.filter (fun s => π s < π t)).card = (π t).val := by
  have : Finset.univ.filter (fun s => π s < π t) =
      (Finset.univ.filter (fun u : Fin m => u < π t)).map π.symm.toEmbedding := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · intro h; exact ⟨π s, h, by simp⟩
    · rintro ⟨u, hu, rfl⟩; simpa using hu
  rw [this, Finset.card_map]
  have : Finset.univ.filter (fun u : Fin m => u < π t) = Finset.Iio (π t) := by
    ext u; simp
  rw [this, Fin.card_Iio]

lemma card_lt_pos {m : ℕ} (t : Fin m) :
    (Finset.univ.filter (fun s : Fin m => s < t)).card = t.val := by
  have : Finset.univ.filter (fun s : Fin m => s < t) = Finset.Iio t := by
    ext u; simp
  rw [this, Fin.card_Iio]

/-- The characterisation behind Theorem 3.7. -/
lemma char37 (n m : ℕ) (hn : 1 ≤ n) (hm : m = 2 * n) (π : Equiv.Perm (Fin m)) (hπ : IsDumont4 π)
    (hav : ¬ Contains π ![0, 2, 1, 3]) :
    (∀ t, (π t).val = t.val) ∨
    ∃ w l, w % 2 = 1 ∧ w ≤ l ∧ l ≤ m - 2 ∧ ∀ t, (π t).val = g m w l t.val := by
  obtain ⟨L, hL⟩ : ∃ L : Fin m, L.val = m - 1 := ⟨⟨m - 1, by omega⟩, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin m, Q.val = m - 2 := ⟨⟨m - 2, by omega⟩, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : Fin m, (π l).val = m - 1 := ⟨π.symm ⟨m - 1, by omega⟩, by simp⟩
  have hQv : m - 2 ≤ (π Q).val := by
    by_contra h
    have := (hπ Q (by rw [Fin.lt_def]; omega)).1
    rw [hQ, Nat.even_add_one] at this
    exact this ⟨n - 1, by omega⟩
  have vlt : ∀ s : Fin m, (π s).val ≤ m - 1 := fun s => by have := (π s).isLt; omega
  have injv : ∀ a b : Fin m, (π a).val = (π b).val → a = b := by
    intro a b h; exact π.injective (Fin.ext h)
  have hlL : l.val ≤ m - 1 := by have := l.isLt; omega
  -- monotonicity away from the two special positions
  have mono : ∀ j k : Fin m, j < k → j ≠ l → k ≠ l → k ≠ L → j ≠ L → π j < π k := by
    intro j k hjk hjl hkl hkL hjL
    by_contra hc
    have hc' : (π k).val < (π j).val := by
      rw [not_lt, Fin.le_def] at hc
      have : (π j).val ≠ (π k).val := fun h => (ne_of_lt hjk) (injv _ _ h)
      omega
    have hj0 : 0 < j.val := by
      by_contra h0
      have := fix_zero π hπ j (by omega); omega
    have hjv : (π j).val ≠ m - 1 := fun h => hjl (injv _ _ (by rw [h, hl]))
    by_cases hkl' : k < l
    · exact no213 π hπ hav j k l hj0 hjk hkl' hc' (by omega)
    · have hlk : l < k := lt_of_le_of_ne (not_lt.mp hkl') (Ne.symm hkl)
      have hk1 : k.val < m - 1 := by
        have := k.isLt
        rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt this) with h | h
        · exact h
        · exact absurd (Fin.ext (by rw [h, hL])) hkL
      have hQl : Q ≠ l := by intro h; rw [Fin.lt_def] at hlk; rw [← h] at hlk; omega
      have hQv' : (π Q).val = m - 2 := by
        have : (π Q).val ≠ m - 1 := fun h => hQl (injv _ _ (by rw [h, hl]))
        omega
      by_cases hkQ : k.val < m - 2
      · have hjQ : (π j).val ≠ m - 2 := by
          intro h
          have := injv j Q (by rw [h, hQv'])
          rw [this, Fin.lt_def] at hjk; omega
        exact no213 π hπ hav j k Q hj0 hjk (by rw [Fin.lt_def]; omega) hc' (by omega)
      · have hkQ' : k = Q := Fin.ext (by omega)
        rw [hkQ', hQv'] at hc'
        omega
  -- the counting identity at a non-special position
  have count : ∀ t : Fin m, t ≠ l → t ≠ L →
      (π t).val = (t.val - if l.val < t.val then 1 else 0) +
        (if (π L).val < (π t).val then 1 else 0) := by
    intro t htl htL
    have hset : Finset.univ.filter (fun s => π s < π t) =
        ((Finset.univ.filter (fun s : Fin m => s < t)).erase l) ∪
          (if (π L).val < (π t).val then {L} else ∅) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_erase]
      constructor
      · intro hs
        by_cases hsL : s = L
        · right; rw [if_pos (by rw [← hsL]; exact hs)]; simp [hsL]
        · left
          have hsl : s ≠ l := by
            intro h; rw [h, Fin.lt_def, hl] at hs; have := vlt t; omega
          refine ⟨hsl, ?_⟩
          by_contra hst
          rcases lt_or_eq_of_le (not_lt.mp hst) with h | h
          · exact absurd (mono t s h htl hsl hsL htL) (not_lt.mpr (le_of_lt hs))
          · rw [h] at hs; exact lt_irrefl _ hs
      · rintro (⟨hsl, hst⟩ | hs)
        · by_cases hsL : s = L
          · rw [hsL, Fin.lt_def] at hst; have := t.isLt; omega
          · exact mono s t hst hsl htl htL hsL
        · split_ifs at hs with h
          · rw [Finset.mem_singleton] at hs; rw [hs, Fin.lt_def]; exact h
          · simp at hs
    have hdisj : Disjoint ((Finset.univ.filter (fun s : Fin m => s < t)).erase l)
        (if (π L).val < (π t).val then {L} else ∅) := by
      split_ifs
      · rw [Finset.disjoint_singleton_right]
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        intro _ h; rw [Fin.lt_def] at h; have := t.isLt; omega
      · exact Finset.disjoint_empty_right _
    have hc := card_lt π t
    rw [hset, Finset.card_union_of_disjoint hdisj] at hc
    have he : ((Finset.univ.filter (fun s : Fin m => s < t)).erase l).card =
        t.val - if l.val < t.val then 1 else 0 := by
      split_ifs with h
      · rw [Finset.card_erase_of_mem (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega),
          card_lt_pos]
      · rw [Finset.erase_eq_of_notMem (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega),
          card_lt_pos]
        simp
    rw [he] at hc
    have hcard : (if (π L).val < (π t).val then ({L} : Finset (Fin m)) else ∅).card =
        if (π L).val < (π t).val then 1 else 0 := by
      split_ifs <;> simp
    rw [hcard] at hc
    exact hc.symm
  -- deficiencies
  have dum : ∀ t : Fin m, (π t).val < t.val → t.val % 2 = 1 ∧ (π t).val % 2 = 1 := by
    intro t h
    have := hπ t (by rw [Fin.lt_def]; exact h)
    rw [Nat.even_add_one, Nat.even_add_one, Nat.even_iff, Nat.even_iff] at this
    omega
  by_cases hw : (π L).val = m - 1
  · left
    have hlL' : l = L := injv _ _ (by rw [hl, hw])
    intro t
    by_cases htL : t = L
    · rw [htL, hw, hL]
    · have htl : t ≠ l := by rw [hlL']; exact htL
      have := count t htl htL
      have h1 : t.val < m - 1 := by
        have := t.isLt
        have : t.val ≠ m - 1 := fun h => htL (Fin.ext (by rw [h, hL]))
        omega
      rw [hlL', hL, hw] at this
      have hv := vlt t
      split_ifs at this <;> omega
  · right
    have hwL : (π L).val < m - 1 := by have := vlt L; omega
    have hwodd := (dum L (by rw [hL]; exact hwL)).2
    have hlL' : l ≠ L := fun h => hw (by rw [← h, hl])
    have hl2 : l.val ≤ m - 2 := by
      have : l.val ≠ m - 1 := fun h => hlL' (Fin.ext (by rw [h, hL]))
      omega
    have form : ∀ t : Fin m, t ≠ l → t ≠ L →
        ((π t).val = t.val ∧ (π L).val < t.val ∧ l.val < t.val) ∨
        ((π t).val = t.val ∧ t.val < (π L).val ∧ t.val < l.val) ∨
        ((π t).val = t.val + 1 ∧ (π L).val ≤ t.val ∧ t.val < l.val) := by
      intro t htl htL
      have hc := count t htl htL
      have hne : (π t).val ≠ (π L).val := fun h => htL (injv _ _ h)
      have hne2 : (π t).val ≠ m - 1 := fun h => htl (injv _ _ (by rw [h, hl]))
      have htl' : t.val ≠ l.val := fun h => htl (Fin.ext h)
      have ht1 : t.val < m - 1 := by
        have := t.isLt
        have : t.val ≠ m - 1 := fun h => htL (Fin.ext (by rw [h, hL]))
        omega
      by_cases hd : (π t).val < t.val
      · have := dum t hd
        split_ifs at hc <;> omega
      · split_ifs at hc <;> omega
    refine ⟨(π L).val, l.val, hwodd, ?_, hl2, ?_⟩
    · by_contra hlw
      obtain ⟨t, ht⟩ : ∃ t : Fin m, t.val = l.val + 1 := ⟨⟨l.val + 1, by omega⟩, rfl⟩
      have := form t (fun h => by rw [h] at ht; omega) (fun h => by rw [h, hL] at ht; omega)
      omega
    · intro t
      unfold g
      by_cases htL : t = L
      · rw [htL, hL]; simp
      · by_cases htl : t = l
        · rw [htl, hl]
          have : l.val ≠ m - 1 := fun h => hlL' (Fin.ext (by rw [h, hL]))
          simp [this]
        · have ht1 : t.val ≠ m - 1 := fun h => htL (Fin.ext (by rw [h, hL]))
          have htl' : t.val ≠ l.val := fun h => htl (Fin.ext h)
          have := form t htl htL
          rw [if_neg ht1, if_neg htl']
          split_ifs <;> omega


lemma g_lt (m w l t : ℕ) (hw : w ≤ l) (hl : l ≤ m - 2) (ht : t < m) : g m w l t < m := by
  unfold g; split_ifs <;> omega

lemma g_inj (m w l t1 t2 : ℕ) (hw : w ≤ l) (hl : l ≤ m - 2) (h1 : t1 < m) (h2 : t2 < m)
    (h : g m w l t1 = g m w l t2) : t1 = t2 := by
  unfold g at h; split_ifs at h <;> omega

/-- The permutation with the explicit shape `g`. -/
noncomputable def gperm (m w l : ℕ) (hw : w ≤ l) (hl : l ≤ m - 2) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective (fun t : Fin m => ⟨g m w l t.val, g_lt m w l t.val hw hl t.isLt⟩)
    (Finite.injective_iff_bijective.mp (by
      intro a b h
      exact Fin.ext (g_inj m w l a.val b.val hw hl a.isLt b.isLt (by simpa using h))))

lemma gperm_val (m w l : ℕ) (hw : w ≤ l) (hl : l ≤ m - 2) (t : Fin m) :
    (gperm m w l hw hl t).val = g m w l t.val := rfl

lemma occ1324 {m : ℕ} {π : Equiv.Perm (Fin m)} (h : Contains π ![0, 2, 1, 3]) :
    ∃ i j k l : Fin m, i.val < j.val ∧ j.val < k.val ∧ k.val < l.val ∧
      (π i).val < (π k).val ∧ (π k).val < (π j).val ∧ (π j).val < (π l).val := by
  obtain ⟨f, hf, h⟩ := h
  have h01 : f 0 < f 1 := hf (by decide)
  have h12 : f 1 < f 2 := hf (by decide)
  have h23 : f 2 < f 3 := hf (by decide)
  have e1 := (h 0 2).mpr (by simp)
  have e2 := (h 2 1).mpr (by simp)
  have e3 := (h 1 3).mpr (by simp)
  exact ⟨f 0, f 1, f 2, f 3, h01, h12, h23, e1, e2, e3⟩

lemma gperm_mem (n m w l : ℕ) (hm : m = 2 * n) (hwo : w % 2 = 1) (hw : w ≤ l) (hl : l ≤ m - 2) :
    IsDumont4 (gperm m w l hw hl) ∧ ¬ Contains (gperm m w l hw hl) ![0, 2, 1, 3] := by
  constructor
  · intro t ht
    rw [Fin.lt_def, gperm_val] at ht
    rw [gperm_val]
    have htm := t.isLt
    unfold g at ht ⊢
    split_ifs at ht ⊢ with h1
    · rw [Nat.even_add_one, Nat.even_add_one, Nat.even_iff, Nat.even_iff]; omega
    all_goals omega
  · intro hc
    obtain ⟨i, j, k, l', hij, hjk, hkl, v1, v2, v3⟩ := occ1324 hc
    simp only [gperm_val] at v1 v2 v3
    have hl' := l'.isLt
    have hgl := g_lt m w l l'.val hw hl hl'
    have mono : j.val ≠ l → k.val ≠ m - 1 → g m w l j.val < g m w l k.val := by
      intro h1 h2
      unfold g; split_ifs <;> omega
    by_cases hj : j.val = l
    · have : g m w l j.val = m - 1 := by unfold g; rw [hj]; split_ifs <;> omega
      omega
    · by_cases hk : k.val = m - 1
      · omega
      · have := mono hj hk; omega

lemma one_mem (m : ℕ) : IsDumont4 (1 : Equiv.Perm (Fin m)) ∧
    ¬ Contains (1 : Equiv.Perm (Fin m)) ![0, 2, 1, 3] := by
  constructor
  · intro t ht; simp at ht
  · intro hc
    obtain ⟨i, j, k, l', hij, hjk, hkl, v1, v2, v3⟩ := occ1324 hc
    simp at v1 v2 v3
    omega

def W (p : ℕ × ℕ) : ℕ := if p.1 < p.2 then 2 * p.1 + 1 else 2 * p.2 + 1
def Lp (p : ℕ × ℕ) : ℕ := if p.1 < p.2 then 2 * p.2 - 1 else 2 * p.1

lemma thm37 (n : ℕ) :
    {π : Equiv.Perm (Fin (2 * n)) | IsDumont4 π ∧ ¬ Contains π ![0, 2, 1, 3]}.ncard =
      n ^ 2 - n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show (0 : ℕ) ^ 2 - 0 + 1 = 1 by norm_num, Set.ncard_eq_one]
    refine ⟨1, ?_⟩
    ext π
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro _; ext t; have := t.isLt; omega
    · rintro rfl; exact one_mem 0
  set m := 2 * n with hm
  let Φ : Equiv.Perm (Fin m) → (Fin m → ℕ) := fun π t => (π t).val
  have hΦ : Function.Injective Φ := by
    intro a b h
    ext t
    exact congrFun h t
  let P : Finset (ℕ × ℕ) := ((Finset.range n) ×ˢ (Finset.range n)).filter (fun p => p.1 ≠ p.2)
  let G : ℕ × ℕ → (Fin m → ℕ) := fun p t => g m (W p) (Lp p) t.val
  have hWL : ∀ p ∈ P, W p % 2 = 1 ∧ W p ≤ Lp p ∧ Lp p ≤ m - 2 := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    unfold W Lp
    split_ifs <;> omega
  have himg : Φ '' {π | IsDumont4 π ∧ ¬ Contains π ![0, 2, 1, 3]} =
      ↑(insert (fun t : Fin m => t.val) (P.image G)) := by
    ext f
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_image,
      Set.mem_insert_iff, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨π, ⟨hd, hav⟩, rfl⟩
      rcases char37 n m hn hm π hd hav with hid | ⟨w, l, hwo, hwl, hl2, hform⟩
      · left; funext t; exact hid t
      · right
        by_cases hlo : l % 2 = 1
        · refine ⟨((w - 1) / 2, (l + 1) / 2), ?_, ?_⟩
          · simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
          · funext t
            simp only [G, Φ, hform t]
            congr 1 <;> simp only [W, Lp] <;> split_ifs <;> omega
        · refine ⟨(l / 2, (w - 1) / 2), ?_, ?_⟩
          · simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
          · funext t
            simp only [G, Φ, hform t]
            congr 1 <;> simp only [W, Lp] <;> split_ifs <;> omega
    · rintro (rfl | ⟨p, hp, rfl⟩)
      · exact ⟨1, one_mem m, rfl⟩
      · obtain ⟨h1, h2, h3⟩ := hWL p hp
        exact ⟨gperm m (W p) (Lp p) h2 h3, gperm_mem n m _ _ hm h1 h2 h3, rfl⟩
  rw [← Set.ncard_image_of_injective _ hΦ, himg, Set.ncard_coe_finset]
  have hnot : (fun t : Fin m => t.val) ∉ P.image G := by
    rw [Finset.mem_image]
    rintro ⟨p, hp, hpe⟩
    obtain ⟨h1, h2, h3⟩ := hWL p hp
    have := congrFun hpe ⟨m - 1, by omega⟩
    simp only [G, g] at this
    simp at this
    omega
  have hinj : Set.InjOn G P := by
    intro p hp q hq hpq
    obtain ⟨h1, h2, h3⟩ := hWL p hp
    obtain ⟨h1', h2', h3'⟩ := hWL q hq
    have e1 := congrFun hpq ⟨m - 1, by omega⟩
    have e2 := congrFun hpq ⟨Lp p, by omega⟩
    simp only [G, g] at e1 e2
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq, P]
      at hp hq
    simp only [W, Lp] at e1 e2 h1 h2 h3 h1' h2' h3'
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    simp only at e1 e2 h1 h2 h3 h1' h2' h3' hp hq
    split_ifs at e1 e2 h1 h2 h3 h1' h2' h3' <;> simp only [Prod.mk.injEq] <;> omega
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj]
  have hP : P.card = n * n - n := by
    have : P = (Finset.range n).offDiag := by
      ext p; simp [P, Finset.mem_offDiag, and_assoc]
    rw [this, Finset.offDiag_card, Finset.card_range]
  rw [hP, sq]

theorem solution_main :
    (∀ n : ℕ, 4 ≤ n →
      {π : Equiv.Perm (Fin (2 * n)) | IsDumont4 π ∧ ¬ Contains π ![0, 1, 2, 3]}.ncard = 0) ∧
    (∀ n : ℕ,
      {π : Equiv.Perm (Fin (2 * n)) | IsDumont4 π ∧ ¬ Contains π ![0, 2, 1, 3]}.ncard =
        n ^ 2 - n + 1) := by
  refine ⟨fun n hn => ?_, thm37⟩
  rw [Set.ncard_eq_zero]
  ext π
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
  exact thm31 n hn π

end Arxiv200212189Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_12189.main :=
  Arxiv200212189Proof.solution_main
