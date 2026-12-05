import OMAReductions.R_Erdos425_erdos_425_parts_i_R2

open Erdos425

namespace A7E425

lemma rect {A : Finset ℕ} (hA : PairProductDistinct A) {p q u v : ℕ}
    (hpq : p ≠ q) (huv : u ≠ v) (hp0 : 0 < p) (hu0 : 0 < u) (hq0 : 0 < q) (hv0 : 0 < v)
    (h1 : p * u ∈ A) (h2 : p * v ∈ A) (h3 : q * u ∈ A) (h4 : q * v ∈ A)
    (n1 : p * u ≠ q * v) (n2 : p * v ≠ q * u) : False := by
  have heq : (p * u) * (q * v) = (p * v) * (q * u) := by ring
  rcases lt_or_gt_of_ne n1 with hxy | hxy <;> rcases lt_or_gt_of_ne n2 with hzw | hzw
  · have := (hA h1 h4 h2 h3 hxy hzw heq).1
    exact huv (Nat.eq_of_mul_eq_mul_left hp0 this)
  · have := (hA h1 h4 h3 h2 hxy hzw (by rw [heq]; ring)).1
    exact hpq (Nat.eq_of_mul_eq_mul_right hu0 this)
  · have := (hA h4 h1 h2 h3 hxy hzw (by rw [mul_comm, heq])).1
    exact hpq (Nat.eq_of_mul_eq_mul_right hv0 this).symm
  · have := (hA h4 h1 h3 h2 hxy hzw (by rw [mul_comm, heq]; ring)).1
    exact huv (Nat.eq_of_mul_eq_mul_left hq0 this).symm

end A7E425

theorem OMA.solution : OMA.R_Erdos425_erdos_425_parts_i_R2.H2 := by
  intro n g hn B hB hPPD hpr
  classical
  rcases Nat.eq_zero_or_pos g with hg0 | hgpos
  · subst hg0
    have hBe : B = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      obtain ⟨p, hp, -, -, hp2⟩ := hpr a ha
      have : p = 0 := by simpa using hp2
      subst this
      exact Nat.not_prime_zero hp
    simp [hBe]
  choose! P hP using hpr
  have hg69 : g ^ 6 ≤ g ^ 9 := Nat.pow_le_pow_right hgpos (by norm_num)
  have hg1 : 1 ≤ g ^ 6 := Nat.one_le_pow _ _ hgpos
  let u : ℕ → ℕ := fun a => a / P a
  have hfac : ∀ a ∈ B, a = P a * u a := fun a ha => (Nat.mul_div_cancel' (hP a ha).2.1).symm
  have hamem : ∀ a ∈ B, 1 ≤ a ∧ a ≤ n := fun a ha => Finset.mem_Icc.1 (hB ha)
  have hupos : ∀ a ∈ B, 0 < u a := by
    intro a ha
    rcases Nat.eq_zero_or_pos (u a) with h | h
    · have := hfac a ha; rw [h, mul_zero] at this; have := hamem a ha; omega
    · exact h
  have hult : ∀ a ∈ B, u a < g ^ 6 := by
    intro a ha
    by_contra hcon
    push Not at hcon
    have h1 : (g ^ 9 + 1) * g ^ 6 ≤ P a * u a := Nat.mul_le_mul (hP a ha).2.2.1 hcon
    have h2 : (g ^ 9 + 1) * g ^ 6 = g ^ 15 + g ^ 6 := by ring
    have h3 := hfac a ha
    have h4 := hamem a ha
    omega
  have hPgt : ∀ a ∈ B, g ^ 6 < P a := fun a ha => lt_of_le_of_lt hg69 (hP a ha).2.2.1
  have hPpos : ∀ a ∈ B, 0 < P a := fun a ha => (hP a ha).1.pos
  set PS := B.image P with hPSdef
  set US := B.image u with hUSdef
  have hPS : PS.card ≤ g ^ 10 := by
    have : PS ⊆ Finset.Icc 1 (g ^ 10) := by
      intro q hq
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hq
      exact Finset.mem_Icc.2 ⟨hPpos a ha, (hP a ha).2.2.2⟩
    have := Finset.card_le_card this
    simpa using this
  have hUS : US.card ≤ g ^ 6 := by
    have : US ⊆ Finset.range (g ^ 6) := by
      intro s hs
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs
      exact Finset.mem_range.2 (hult a ha)
    have := Finset.card_le_card this
    simpa using this
  set T := (B ×ˢ B).filter (fun x => P x.1 = P x.2) with hTdef
  have hT1 : (T.filter (fun x => x.1 = x.2)).card ≤ B.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro x hx
      exact (Finset.mem_product.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1).1
    · intro x hx y hy hxy
      have hx2 := (Finset.mem_filter.1 hx).2
      have hy2 := (Finset.mem_filter.1 hy).2
      exact Prod.ext hxy (by rw [← hx2, ← hy2]; exact hxy)
  have hT2 : (T.filter (fun x => ¬ x.1 = x.2)).card ≤ (US ×ˢ US).card := by
    apply Finset.card_le_card_of_injOn (fun x => (u x.1, u x.2))
    · intro x hx
      have hxT := (Finset.mem_filter.1 hx).1
      have hxB := Finset.mem_product.1 (Finset.mem_filter.1 hxT).1
      exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem u hxB.1, Finset.mem_image_of_mem u hxB.2⟩
    · rintro ⟨a, b⟩ hx ⟨a', b'⟩ hy hxy
      have hxT := Finset.mem_filter.1 (Finset.mem_filter.1 hx).1
      have hyT := Finset.mem_filter.1 (Finset.mem_filter.1 hy).1
      have hab : a ≠ b := (Finset.mem_filter.1 hx).2
      have hxB := Finset.mem_product.1 hxT.1
      have hyB := Finset.mem_product.1 hyT.1
      have hPab : P a = P b := hxT.2
      have hPab' : P a' = P b' := hyT.2
      have hs : u a = u a' := congrArg Prod.fst hxy
      have ht : u b = u b' := congrArg Prod.snd hxy
      have ea := hfac a hxB.1
      have eb := hfac b hxB.2
      have ea' := hfac a' hyB.1
      have eb' := hfac b' hyB.2
      have hst : u a ≠ u b := by
        intro h
        apply hab
        rw [ea, eb, hPab, h]
      by_cases hpq : P a = P a'
      · have h1 : a = a' := by rw [ea, ea', hpq, hs]
        have h2 : b = b' := by rw [eb, eb', ← hPab, ← hPab', hpq, ht]
        rw [h1, h2]
      · exfalso
        set p := P a
        set q := P a'
        set s := u a
        set t := u b
        have m1 : p * s ∈ B := ea ▸ hxB.1
        have m2 : p * t ∈ B := by rw [hPab]; exact eb ▸ hxB.2
        have m3 : q * s ∈ B := by rw [hs]; exact ea' ▸ hyB.1
        have m4 : q * t ∈ B := by rw [ht, hPab']; exact eb' ▸ hyB.2
        have hpprime : p.Prime := (hP a hxB.1).1
        have hqprime : q.Prime := (hP a' hyB.1).1
        have htlt : t < p := by rw [hPab]; exact lt_trans (hult b hxB.2) (hPgt b hxB.2)
        have hslt : s < q := lt_trans (by rw [hs]; exact hult a' hyB.1) (hPgt a' hyB.1)
        have hspos : 0 < s := hupos a hxB.1
        have htpos : 0 < t := hupos b hxB.2
        have n1 : p * s ≠ q * t := by
          intro h
          have hd : p ∣ q * t := h ▸ dvd_mul_right p s
          rcases hpprime.dvd_mul.1 hd with hd | hd
          · exact hpq ((Nat.prime_dvd_prime_iff_eq hpprime hqprime).1 hd)
          · have := Nat.le_of_dvd htpos hd; omega
        have n2 : p * t ≠ q * s := by
          intro h
          have hd : q ∣ p * t := h.symm ▸ dvd_mul_right q s
          rcases hqprime.dvd_mul.1 hd with hd | hd
          · exact hpq ((Nat.prime_dvd_prime_iff_eq hqprime hpprime).1 hd).symm
          · have h' : t < q := by
              have := hult b hxB.2
              have := hPgt a' hyB.1
              omega
            have := Nat.le_of_dvd htpos hd; omega
        exact A7E425.rect hPPD hpq hst (hPpos a hxB.1) hspos (hPpos a' hyB.1) htpos m1 m2 m3 m4 n1 n2
  have hTcard : T.card ≤ B.card + g ^ 12 := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun x => x.1 = x.2)
    have hUU : (US ×ˢ US).card ≤ g ^ 12 := by
      rw [Finset.card_product]
      have := Nat.mul_le_mul hUS hUS
      have e : g ^ 6 * g ^ 6 = g ^ 12 := by ring
      omega
    omega
  have hBsum : B.card = ∑ q ∈ PS, (B.filter (fun a => P a = q)).card :=
    Finset.card_eq_sum_card_image P B
  have hTsum : T.card = ∑ q ∈ PS, (B.filter (fun a => P a = q)).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => P x.1) (t := PS)]
    · apply Finset.sum_congr rfl
      intro q _
      have : T.filter (fun x => P x.1 = q) =
          (B.filter (fun a => P a = q)) ×ˢ (B.filter (fun a => P a = q)) := by
        ext ⟨a, b⟩
        simp only [hTdef, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨⟨ha, hb⟩, he⟩, hq⟩
          exact ⟨⟨ha, hq⟩, ⟨hb, he ▸ hq⟩⟩
        · rintro ⟨⟨ha, hq⟩, ⟨hb, hq'⟩⟩
          exact ⟨⟨⟨ha, hb⟩, hq.trans hq'.symm⟩, hq⟩
      rw [this, Finset.card_product, sq]
    · intro x hx
      exact Finset.mem_image_of_mem P
        (Finset.mem_product.1 (Finset.mem_filter.1 hx).1).1
  have hCS := sq_sum_le_card_mul_sum_sq (s := PS) (f := fun q => (B.filter (fun a => P a = q)).card)
  rw [← hBsum, ← hTsum] at hCS
  have hfin : B.card ^ 2 ≤ g ^ 10 * (B.card + g ^ 12) :=
    le_trans hCS (Nat.mul_le_mul hPS hTcard)
  by_contra hcon
  push Not at hcon
  have e1 : g ^ 10 * g ^ 12 = g ^ 11 * g ^ 11 := by ring
  have hc1 : g ^ 10 + g ^ 11 + 1 ≤ B.card := hcon
  have hc2 : (g ^ 10 + g ^ 11 + 1) * B.card ≤ B.card * B.card := Nat.mul_le_mul_right _ hc1
  have hc3 : g ^ 11 * g ^ 11 < (g ^ 11 + 1) * B.card := by
    have : g ^ 11 < B.card := by omega
    calc g ^ 11 * g ^ 11 < (g ^ 11 + 1) * g ^ 11 := by
          have : 0 < g ^ 11 := Nat.pow_pos hgpos
          nlinarith
      _ ≤ (g ^ 11 + 1) * B.card := Nat.mul_le_mul_left _ this.le
  nlinarith
