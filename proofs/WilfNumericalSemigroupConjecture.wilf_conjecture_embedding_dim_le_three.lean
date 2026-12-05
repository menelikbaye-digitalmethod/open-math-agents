import FormalConjectures.Wikipedia.WilfNumericalSemigroupConjecture

/-!
Fröberg–Gottlieb–Häggkvist Theorem (1987, Theorem 20): Wilf's inequality `c(S) ≤ e(S) * n(S)`
for numerical semigroups of embedding dimension at most 3, via maximal gaps (peaks) and outer/inner
corners of the planar Apéry diagram.
-/

namespace WilfProof

open AddSubmonoid WilfNumericalSemigroupConjecture

private def atoms (S : AddSubmonoid ℕ) : Set ℕ :=
  {x | 0 < x ∧ x ∈ S ∧ ¬ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∈ S ∧ v ∈ S ∧ x = u + v}

private lemma atom_ind {S : AddSubmonoid ℕ} {P : ℕ → Prop} (hz : P 0) (ha : ∀ x ∈ atoms S, P x)
    (hadd : ∀ u v, P u → P v → P (u + v)) : ∀ x ∈ S, P x := fun x => by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases h0 : x = 0; · exact h0 ▸ hz
    by_cases hd : ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∈ S ∧ v ∈ S ∧ x = u + v
    · obtain ⟨u, v, _, _, hus, hvs, rfl⟩ := hd
      exact hadd u v (ih u (by omega) hus) (ih v (by omega) hvs)
    · exact ha x ⟨by omega, hx, hd⟩

private def peak (S : AddSubmonoid ℕ) (f : ℕ) : Prop := f ∉ S ∧ ∀ s ∈ S, 0 < s → f + s ∈ S

private lemma count_peaks {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (P : Finset ℕ) (hP : ∀ f, peak S f → f ∈ P) : S.conductor ≤ (P.card + 1) * sporadicCount S := by
  classical
  let A := (Finset.range S.conductor).filter (· ∈ S)
  let B := (Finset.range S.conductor).filter (· ∉ S)
  have bound (x : ℕ) (hx : x ∉ S) : x < S.conductor := lt_of_not_ge fun h => hx (hS.mem_of_conductor_le h)
  have hcover : B ⊆ (P ×ˢ A).image fun t => t.1 - t.2 := fun g hg => by
    have hgn : g ∉ S := (Finset.mem_filter.1 hg).2
    let T := (Finset.range S.conductor).filter fun s => s ∈ S ∧ g + s ∉ S
    have hT : T.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := bound g hgn; omega), S.zero_mem, by simpa using hgn⟩⟩
    let m := T.max' hT
    obtain ⟨hm, hmS, hgm⟩ := Finset.mem_filter.1 (T.max'_mem hT)
    have hpk : peak S (g + m) := ⟨hgm, fun s hs hpos => by
      by_contra hbad
      have := T.le_max' (m + s) (Finset.mem_filter.2
        ⟨Finset.mem_range.2 (by have := bound _ hbad; omega), S.add_mem hmS hs, by simpa [Nat.add_assoc] using hbad⟩)
      omega⟩
    exact Finset.mem_image.2 ⟨(g + m, m), Finset.mem_product.2 ⟨hP _ hpk, Finset.mem_filter.2 ⟨hm, hmS⟩⟩, by omega⟩
  have hcard : B.card ≤ P.card * A.card :=
    (Finset.card_le_card hcover).trans (Finset.card_image_le.trans (Finset.card_product _ _).le)
  have hsum : A.card + B.card = S.conductor := by
    simpa [A, B] using (Finset.range S.conductor).card_filter_add_card_filter_not (· ∈ S)
  change S.conductor ≤ (P.card + 1) * A.card
  rw [Nat.add_mul, Nat.one_mul]; omega

private def corner (D : ℕ → ℕ → Prop) (i j : ℕ) : Prop := D i j ∧ ¬ D (i + 1) j ∧ ¬ D i (j + 1)
private def notch (D : ℕ → ℕ → Prop) (i j : ℕ) : Prop := ¬ D (i + 1) (j + 1) ∧ D i (j + 1) ∧ D (i + 1) j

private lemma corner_bound (D : ℕ → ℕ → Prop)
    (down : ∀ {i j k l}, i ≤ k → j ≤ l → D k l → D i j)
    (unique : ∀ {i j k l}, notch D i j → notch D k l → i = k) :
    ∃ T : Finset (ℕ × ℕ), T.card ≤ 2 ∧ ∀ i j, corner D i j → (i, j) ∈ T := by
  classical
  have height {i j l} (h : corner D i j) (h' : corner D i l) : j = l := by
    rcases lt_trichotomy j l with hlt | rfl | hgt
    · exact (h.2.2 (down le_rfl hlt h'.1)).elim
    · rfl
    · exact (h'.2.2 (down le_rfl hgt h.1)).elim
  have step {i j k l} (h : corner D i j) (h' : corner D k l) (hlt : i < k) : ∃ u, notch D i u := by
    have hex : ∃ u, ¬ D (i + 1) u := ⟨j, h.2.1⟩
    have hf := Nat.find_spec hex
    have hp : 0 < Nat.find hex := Nat.pos_of_ne_zero fun h0 => hf (h0 ▸ down hlt (Nat.zero_le _) h'.1)
    have hj := Nat.find_min' hex h.2.1
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    exact ⟨u, by simpa [hu] using hf, down le_rfl (by omega) h.1, of_not_not (Nat.find_min hex (by omega))⟩
  by_cases h : ∃ i j, corner D i j
  · let i := Nat.find h
    obtain ⟨j, hj⟩ := Nat.find_spec h
    have hmin {k l} (hk : corner D k l) : i ≤ k := Nat.find_min' h ⟨l, hk⟩
    by_cases hnext : ∃ k l, i < k ∧ corner D k l
    · obtain ⟨k, l, hik, hl⟩ := hnext
      obtain ⟨u, hu⟩ := step hj hl hik
      have last {t v s w} (ht : i < t) (hv : corner D t v) (hw : corner D s w) : s ≤ t := by
        by_contra! hts; obtain ⟨_, hu'⟩ := step hv hw hts; exact ht.ne (unique hu hu')
      refine ⟨{(i, j), (k, l)}, (Finset.card_insert_le _ _).trans (by simp), fun s w hw => ?_⟩
      by_cases his : i = s
      · subst s; simp [height hj hw]
      · have hs : i < s := lt_of_le_of_ne (hmin hw) his
        have : s = k := le_antisymm (last hik hl hw) (last hs hw hl)
        subst s; simp [height hl hw]
    · refine ⟨{(i, j)}, by simp, fun s w hw => ?_⟩
      have : i = s := by by_contra hne; exact hnext ⟨s, w, lt_of_le_of_ne (hmin hw) hne, hw⟩
      subst s; simp [height hj hw]
  · exact ⟨∅, by simp, fun i j hj => (h ⟨i, j, hj⟩).elim⟩

private def standard (a b c i j : ℕ) : Prop :=
  ¬ ∃ t u v : ℕ, i * b + j * c = t * a + u * b + v * c ∧ (0 < t ∨ u < i)

private lemma standard_down {a b c i j k l : ℕ} (hi : i ≤ k) (hj : j ≤ l)
    (h : standard a b c k l) : standard a b c i j := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hj
  rintro ⟨t, u, v, he, ht⟩
  exact h ⟨t, u + p, v + q, by simp only [Nat.add_mul]; omega, by omega⟩

private lemma notch_unique {a b c i j k l : ℕ}
    (h : notch (standard a b c) i j) (h' : notch (standard a b c) k l) : i = k := by
  classical
  have nmult {x y : ℕ} (hn : notch (standard a b c) x y) : ∃ t, (x + 1) * b + (y + 1) * c = t * a := by
    obtain ⟨t, u, v, he, ht⟩ := Classical.not_not.1 hn.1
    cases u with
    | succ u => exact (hn.2.1 ⟨t, u, v, by simp only [Nat.succ_mul] at he ⊢; omega, by omega⟩).elim
    | zero => cases v with
      | zero => exact ⟨t, by simpa using he⟩
      | succ v => exact (hn.2.2 ⟨t, 0, v, by simp only [Nat.succ_mul, Nat.zero_mul, Nat.add_zero] at he ⊢; omega, by omega⟩).elim
  have noright {x y z w : ℕ} (hx : notch (standard a b c) x y) (hz : notch (standard a b c) z w)
      (hxz : x < z) : False := by
    have hwy : w < y := by
      by_contra! hle; exact hx.1 (standard_down (by omega) (by omega) hz.2.1)
    obtain ⟨t, ht⟩ := nmult hx; obtain ⟨s, hs⟩ := nmult hz
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hxz.le; obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hwy.le
    have hbal : p * b + t * a = q * c + s * a := by
      rw [hp] at hs; rw [hq] at ht; simp only [Nat.add_mul, Nat.one_mul] at ht hs; omega
    have hpb := standard_down (by omega : p ≤ z) (Nat.zero_le _) hz.2.1
    have hqc := standard_down (Nat.zero_le _) (by omega : q ≤ y) hx.2.2
    by_cases hts : t ≤ s
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hts
      rw [hd, Nat.add_mul] at hbal
      exact hpb ⟨d, 0, q, by simp only [Nat.zero_mul, Nat.add_zero]; omega, Or.inr (by omega)⟩
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show s ≤ t by omega)
      rw [hd, Nat.add_mul] at hbal
      exact hqc ⟨d, p, 0, by simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]; omega, Or.inl (by omega)⟩
  rcases lt_trichotomy i k with hlt | rfl | hgt
  · exact (noright h h' hlt).elim
  · rfl
  · exact (noright h' h hgt).elim

private lemma mul_mem {S : AddSubmonoid ℕ} {a : ℕ} (ha : a ∈ S) (k : ℕ) : k * a ∈ S := by
  simpa using S.nsmul_mem ha k

private lemma gap_coeff_zero {S : AddSubmonoid ℕ} {f a k z : ℕ}
    (hf : f ∉ S) (ha : a ∈ S) (hz : z ∈ S) (he : f + a = k * a + z) : k = 0 := by
  cases k with
  | zero => rfl
  | succ k => rw [Nat.succ_mul] at he; exact (hf ((show f = k * a + z by omega) ▸ S.add_mem (mul_mem ha k) hz)).elim

theorem main : type_of% @WilfNumericalSemigroupConjecture.wilf_conjecture_embedding_dim_le_three := by
  classical
  intro S hS he
  have hfin : (atoms S).Finite := (Set.finite_Iio (2 * (S.conductor + 1))).subset fun x hx => by
    by_contra h; simp only [Set.mem_Iio, not_lt] at h
    exact hx.2.2 ⟨S.conductor + 1, x - (S.conductor + 1), by omega, by omega,
      hS.mem_of_conductor_le (by omega), hS.mem_of_conductor_le (by omega), by omega⟩
  change (atoms S).ncard ≤ 3 at he
  have nz : (atoms S).ncard ≠ 0 := fun h => by
    have hn := (Set.ncard_eq_zero hfin).1 h
    have : S.conductor + 1 = 0 := atom_ind (P := (· = 0)) rfl (fun _ hx => by simp [hn] at hx) (by intros; omega)
      (S.conductor + 1) (hS.mem_of_conductor_le (by omega))
    omega
  rcases (show (atoms S).ncard = 1 ∨ (atoms S).ncard = 2 ∨ (atoms S).ncard = 3 by omega) with h | h | h
  · obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 h
    have hm : a ∈ atoms S := by simp [ha]
    have hd : ∀ x ∈ S, a ∣ x := atom_ind (dvd_zero _)
      (fun t ht => by simp [show t = a by simpa [ha] using ht]) fun _ _ => dvd_add
    have hone : 1 ∈ S := (Nat.eq_one_of_dvd_one <|
      (Nat.dvd_add_iff_right (hd _ (hS.mem_of_conductor_le le_rfl))).2
        (hd _ (hS.mem_of_conductor_le (by omega)))) ▸ hm.2.1
    have h0 : S.conductor = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le fun n _ => by simpa using S.nsmul_mem hone n)
    simp [h0]
  · obtain ⟨a, b, _, hab⟩ := Set.ncard_eq_two.1 h
    have ha : a ∈ atoms S := by simp [hab]
    have hb : b ∈ atoms S := by simp [hab]
    have gen : ∀ x ∈ S, ∃ k i : ℕ, x = k * a + i * b := atom_ind ⟨0, 0, by simp⟩
      (fun x hx => by rcases (by simpa [hab] using hx : x = a ∨ x = b) with rfl | rfl
                      · exact ⟨1, 0, by simp⟩
                      · exact ⟨0, 1, by simp⟩)
      fun _ _ ⟨k, i, h1⟩ ⟨l, j, h2⟩ => ⟨k + l, i + j, by rw [h1, h2]; ring⟩
    change S.conductor ≤ (atoms S).ncard * sporadicCount S; rw [h]
    by_cases hex : ∃ f, peak S f
    · obtain ⟨f, hf⟩ := hex
      have huniq {g : ℕ} (hg : peak S g) : g = f := by
        have rep (x : ℕ) (hx : peak S x) : ∃ i, x + a = i * b := by
          obtain ⟨k, i, he⟩ := gen _ (hx.2 _ ha.2.1 ha.1)
          exact ⟨i, by simpa [gap_coeff_zero hx.1 ha.2.1 (mul_mem hb.2.1 i) he] using he⟩
        have cmp {x y i j : ℕ} (hx : peak S x) (hy : peak S y) (ex : x + a = i * b)
            (ey : y + a = j * b) (hle : i ≤ j) : x = y := by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; rw [Nat.add_mul] at ey
          by_contra hne; exact hy.1 ((show y = x + d * b by omega) ▸ hx.2 _ (mul_mem hb.2.1 d) (by omega))
        obtain ⟨i, hi⟩ := rep g hg; obtain ⟨j, hj⟩ := rep f hf
        rcases le_total i j with hij | hji
        · exact cmp hg hf hi hj hij
        · exact (cmp hf hg hj hi hji).symm
      simpa using count_peaks hS {f} fun g hg => Finset.mem_singleton.2 (huniq hg)
    · have := count_peaks hS ∅ fun g hg => (hex ⟨g, hg⟩).elim
      simp at this; omega
  · obtain ⟨a, b, c, _, _, _, habc⟩ := Set.ncard_eq_three.1 h
    have ha : a ∈ atoms S := by simp [habc]
    have hb : b ∈ atoms S := by simp [habc]
    have hc : c ∈ atoms S := by simp [habc]
    have gen : ∀ x ∈ S, ∃ k i j : ℕ, x = k * a + i * b + j * c := atom_ind ⟨0, 0, 0, by simp⟩
      (fun x hx => by rcases (by simpa [habc] using hx : x = a ∨ x = b ∨ x = c) with rfl | rfl | rfl
                      · exact ⟨1, 0, 0, by simp⟩
                      · exact ⟨0, 1, 0, by simp⟩
                      · exact ⟨0, 0, 1, by simp⟩)
      fun _ _ ⟨k, i, j, h1⟩ ⟨l, u, v, h2⟩ => ⟨k + l, i + u, j + v, by rw [h1, h2]; ring⟩
    change S.conductor ≤ (atoms S).ncard * sporadicCount S; rw [h]
    obtain ⟨T, hcard, hT⟩ := corner_bound (standard a b c) standard_down notch_unique
    let val (p : ℕ × ℕ) := p.1 * b + p.2 * c - a
    have hpk := count_peaks hS (T.image val) fun f hf => by
      have hex : ∃ i j, f + a = i * b + j * c := by
        obtain ⟨k, i, j, he⟩ := gen _ (hf.2 _ ha.2.1 ha.1); rw [Nat.add_assoc] at he
        exact ⟨i, j, by simpa [gap_coeff_zero hf.1 ha.2.1 (S.add_mem (mul_mem hb.2.1 i) (mul_mem hc.2.1 j)) he] using he⟩
      obtain ⟨j, he⟩ := Nat.find_spec hex
      set i := Nat.find hex
      have hcor : corner (standard a b c) i j := ⟨
        fun ⟨t, u, v, eqn, ht⟩ => by
          rw [Nat.add_assoc] at eqn
          have hz := gap_coeff_zero hf.1 ha.2.1 (S.add_mem (mul_mem hb.2.1 u) (mul_mem hc.2.1 v)) (he.trans eqn)
          have := Nat.find_min' hex ⟨v, by simpa [hz] using he.trans eqn⟩; omega,
        fun h1 => by
          obtain ⟨t, u, v, eqn⟩ := gen _ (hf.2 _ hb.2.1 hb.1)
          exact h1 ⟨t + 1, u, v, by simp only [Nat.succ_mul]; omega, Or.inl (by omega)⟩,
        fun h1 => by
          obtain ⟨t, u, v, eqn⟩ := gen _ (hf.2 _ hc.2.1 hc.1)
          exact h1 ⟨t + 1, u, v, by simp only [Nat.succ_mul]; omega, Or.inl (by omega)⟩⟩
      exact Finset.mem_image.2 ⟨(i, j), hT i j hcor, by dsimp [val]; omega⟩
    exact hpk.trans (Nat.mul_le_mul_right _ (by have := Finset.card_image_le (s := T) (f := val); omega))

end WilfProof

theorem OMA.solution :
    type_of% @WilfNumericalSemigroupConjecture.wilf_conjecture_embedding_dim_le_three := WilfProof.main
