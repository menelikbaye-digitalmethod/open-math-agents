import OMAStatements.S_oeis_a387098

/-! Proof of the conjecture of OEIS A387098. In two consecutive rows i, i+1 the kings have distinct column pairs
c/2 (two kings in a 2 X 2 block attack each other), so these 2k kings satisfy 2k ≤ ceil(n/2). With n < 4k this
forces n odd and n = 4k - 1, and then c ↦ c/2 and c ↦ (c+1)/2 are both bijections from these kings onto
{0, ..., 2k-1}. Summing c = 2*(c/2) + c%2 and c + c%2 = 2*((c+1)/2) over the kings gives Sum c%2 = 0: every king of
the two rows is in an even column. Every row lies in such a pair (n ≥ 3), so column 1 holds no king, while it must
hold k ≥ 1 of them. For n = 1, a row holds at most one king. -/

namespace OMA.P_oeis_a387098

open OMA.S_oeis_a387098

/-- The kings of rows i and i+1. -/
def strip {n : ℕ} (K : Fin n → Fin n → Bool) (i : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => ((p.1 : ℕ) = i ∨ (p.1 : ℕ) = i + 1) ∧ K p.1 p.2 = true)

lemma row_card {n k : ℕ} (K : Fin n → Fin n → Bool) (hrow : ∀ i : Fin n,
    (Finset.univ.filter (fun j => K i j = true)).card = k) (r : Fin n) :
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = r ∧ K p.1 p.2 = true)).card = k := by
  rw [← hrow r]
  apply Finset.card_bij (fun p _ => p.2)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [← hp.1]; exact hp.2
  · intro p hp q hq h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    exact Prod.ext (hp.1.trans hq.1.symm) h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨(r, j), by simp [hj], rfl⟩

lemma strip_card {n k : ℕ} (K : Fin n → Fin n → Bool) (hrow : ∀ i : Fin n,
    (Finset.univ.filter (fun j => K i j = true)).card = k) (i : ℕ) (hi : i + 1 < n) :
    (strip K i).card = 2 * k := by
  have e : strip K i = (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = ⟨i, by omega⟩ ∧ K p.1 p.2 = true)) ∪
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = ⟨i + 1, hi⟩ ∧ K p.1 p.2 = true)) := by
    ext p
    simp only [strip, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Fin.ext_iff]
    tauto
  rw [e, Finset.card_union_of_disjoint, row_card K hrow, row_card K hrow]
  · ring
  · rw [Finset.disjoint_left]
    intro p hp hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    have := congrArg Fin.val (hp.1.symm.trans hq.1)
    simp at this

lemma inj_of {n : ℕ} (K : Fin n → Fin n → Bool) (hna : NonAttacking K) (i : ℕ) (f : ℕ → ℕ)
    (hf : ∀ a b : ℕ, f a = f b → a ≤ b + 1 ∧ b ≤ a + 1) :
    ∀ p ∈ strip K i, ∀ q ∈ strip K i, f p.2 = f q.2 → p = q := by
  intro p hp q hq h
  simp only [strip, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  by_contra hne
  apply hna p.1 p.2 q.1 q.2 hp.2 hq.2 hne
  have := hf _ _ h
  omega

lemma even_cols {n k : ℕ} (K : Fin n → Fin n → Bool) (hna : NonAttacking K)
    (hrow : ∀ i : Fin n, (Finset.univ.filter (fun j => K i j = true)).card = k)
    (hn : n = 4 * k - 1) (hk : 1 ≤ k) (i : ℕ) (hi : i + 1 < n) :
    ∀ p ∈ strip K i, (p.2 : ℕ) % 2 = 0 := by
  have hc := strip_card K hrow i hi
  set S := strip K i
  have ig := inj_of K hna i (fun c => c / 2) (by intro a b h; omega)
  have ih := inj_of K hna i (fun c => (c + 1) / 2) (by intro a b h; omega)
  have sub_g : S.image (fun p => (p.2 : ℕ) / 2) ⊆ Finset.range (2 * k) := by
    intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨p, -, rfl⟩ := hx
    have := p.2.isLt
    simp only [Finset.mem_range]; omega
  have sub_h : S.image (fun p => ((p.2 : ℕ) + 1) / 2) ⊆ Finset.range (2 * k) := by
    intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨p, -, rfl⟩ := hx
    have := p.2.isLt
    simp only [Finset.mem_range]; omega
  have cg : (S.image (fun p => (p.2 : ℕ) / 2)).card = 2 * k := by
    rw [Finset.card_image_of_injOn (fun p hp q hq h => ig p hp q hq h), hc]
  have ch : (S.image (fun p => ((p.2 : ℕ) + 1) / 2)).card = 2 * k := by
    rw [Finset.card_image_of_injOn (fun p hp q hq h => ih p hp q hq h), hc]
  have eg : S.image (fun p => (p.2 : ℕ) / 2) = Finset.range (2 * k) :=
    Finset.eq_of_subset_of_card_le sub_g (by rw [cg, Finset.card_range])
  have eh : S.image (fun p => ((p.2 : ℕ) + 1) / 2) = Finset.range (2 * k) :=
    Finset.eq_of_subset_of_card_le sub_h (by rw [ch, Finset.card_range])
  have sg : ∑ p ∈ S, (p.2 : ℕ) / 2 = ∑ x ∈ Finset.range (2 * k), x := by
    rw [← eg, Finset.sum_image (fun p hp q hq h => ig p hp q hq h)]
  have sh : ∑ p ∈ S, ((p.2 : ℕ) + 1) / 2 = ∑ x ∈ Finset.range (2 * k), x := by
    rw [← eh, Finset.sum_image (fun p hp q hq h => ih p hp q hq h)]
  have e1 : ∑ p ∈ S, (p.2 : ℕ) = ∑ p ∈ S, ((p.2 : ℕ) / 2 * 2 + (p.2 : ℕ) % 2) :=
    Finset.sum_congr rfl (fun p _ => by omega)
  have e2 : ∑ p ∈ S, ((p.2 : ℕ) + (p.2 : ℕ) % 2) = ∑ p ∈ S, (((p.2 : ℕ) + 1) / 2 * 2) :=
    Finset.sum_congr rfl (fun p _ => by omega)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sg] at e1
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sh] at e2
  have z : ∑ p ∈ S, (p.2 : ℕ) % 2 = 0 := by omega
  intro p hp
  exact (Finset.sum_eq_zero_iff.mp z) p hp

lemma no_valid (n k : ℕ) (h1 : 1 ≤ n) (h4 : n < 4 * k) (hne : (n, k) ≠ (1, 1))
    (K : Fin n → Fin n → Bool) : ¬ Valid n k K := by
  rintro ⟨hna, hrow, hcol⟩
  have hk : 1 ≤ k := by omega
  by_cases hn1 : n = 1
  · subst hn1
    have hk2 : k ≠ 1 := fun h => hne (by rw [h])
    have := hrow ⟨0, by omega⟩
    have hle : (Finset.univ.filter (fun j => K ⟨0, by omega⟩ j = true)).card ≤ 1 := by
      calc _ ≤ (Finset.univ : Finset (Fin 1)).card := Finset.card_le_univ _
        _ = 1 := by simp
    omega
  -- strip bound
  have hb : 2 * k ≤ (n + 1) / 2 := by
    have hc := strip_card K hrow 0 (by omega)
    have ig := inj_of K hna 0 (fun c => c / 2) (by intro a b h; omega)
    have hle : (strip K 0).card ≤ (Finset.range ((n + 1) / 2)).card := by
      apply Finset.card_le_card_of_injOn (fun p => (p.2 : ℕ) / 2)
      · intro p _
        have := p.2.isLt
        simp only [Finset.coe_range, Set.mem_Iio]; omega
      · intro p hp q hq h; exact ig p hp q hq h
    rw [hc, Finset.card_range] at hle
    exact hle
  have hn : n = 4 * k - 1 := by omega
  have hn3 : 3 ≤ n := by omega
  -- every king is in an even column
  have hev : ∀ r c : Fin n, K r c = true → (c : ℕ) % 2 = 0 := by
    intro r c hrc
    by_cases hr : (r : ℕ) + 1 < n
    · exact even_cols K hna hrow hn hk r hr (r, c) (by simp [strip, hrc])
    · exact even_cols K hna hrow hn hk ((r : ℕ) - 1) (by omega) (r, c) (by simp [strip, hrc]; omega)
  have hc1 := hcol ⟨1, by omega⟩
  have hpos : 0 < (Finset.univ.filter (fun i => K i ⟨1, by omega⟩ = true)).card := by omega
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
  have := hev r ⟨1, by omega⟩ hr
  simp at this

theorem main_proof : T 1 1 = 1 ∧ ∀ n k : ℕ, 1 ≤ n → n < 4 * k → (n, k) ≠ (1, 1) → T n k = 0 := by
  refine ⟨by decide, ?_⟩
  intro n k h1 h4 hne
  unfold T
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro K _
  exact no_valid n k h1 h4 hne K

end OMA.P_oeis_a387098

theorem OMA.solution : type_of% @OMA.S_oeis_a387098.main :=
  OMA.P_oeis_a387098.main_proof
