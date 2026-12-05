import OMAReductions.R_arxiv_1811_10503_R2_H2_R1_H2_R1
import Mathlib

-- Reduction arxiv-1811.10503.R2.H2.R1.H2.R1.H1.R1 of step arxiv-1811.10503.R2.H2.R1.H2.R1.H1 (Sun, Conjecture 4.1)
-- Credit: @ethduke

/-!
# H1 of arxiv-1811.10503.R2.H2.R1.H2.R1 reduces to one big class whose exponents contain `1`

Setting of the target (`H1` of arxiv-1811.10503.R2.H2.R1.H2.R1): `n ≥ 8`, `G` a finite commutative
group with no element of order in `[2, n+1]`, `A ⊆ G` with `|A| = n` fully blocked, at least
two classes (the class of `x ∈ A` is the set of `y ∈ A` with `zpowers y = zpowers x`), and
exactly one class with at least 6 elements.

Proved here (`thmBA`): the parent's exponent-dealing induction (Theorem B: smallest class first,
pool `P ⊆ [1, n]` with `1 ∈ P`; a class that is not last gets a non-symmetric set `E ⊆ P \ {1}`,
a symmetric choice being repaired by one swap, `chooseE`), with classes of size at most 5 handled
by the parent's `classGood5` (CC_5 and the size lemmas) and the big class by the hypotheses.
Every other class has at most 5 elements, so the big class is strictly the largest one: it is
processed last and receives the rest of the pool, which contains `1`. It is a whole class of `A`,
so it is fully blocked inside itself (the blocking partner of `b` collides with `b`, so it lies in
the class of `b`, `collide`), and some other class exists, with at least 2 elements (again by
blocking), so `|U| + 2 ≤ n` for the big class `U`. The final numbering comes from `toFin`.

What remains (the two hypotheses): for one class `U` (all elements generate the same cyclic
subgroup), fully blocked inside itself, with `|U| + 2 ≤ n`, and an exponent set `E ⊆ [1, n]` with
`|E| = |U|` and `1 ∈ E`, some bijection `e : U → E` makes `x ↦ x ^ e x` injective on `U`,
* `H1`: when `6 ≤ |U| ≤ 7` (settled by the computer proofs CC_6 and CC_7, not yet in Lean);
* `H2`: when `|U| ≥ 8`.
-/

namespace OMA.R_arxiv_1811_10503_R2_H2_R1_H2_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 8 ≤ n → ∀ (G : Type) [CommGroup G] [Finite G],
  (∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) → ∀ U : Finset G,
  (∀ a ∈ U, ∀ b ∈ U, Subgroup.zpowers a = Subgroup.zpowers b) →
  (∀ b ∈ U, ∃ a ∈ U, a ≠ b ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ b ^ n = a ^ k) →
  U.card + 2 ≤ n → 6 ≤ U.card ∧ U.card ≤ 7 →
  ∀ E : Finset ℕ, E ⊆ Finset.Icc 1 n → E.card = U.card → 1 ∈ E →
  ∃ e : G → ℕ, (∀ x ∈ U, e x ∈ E) ∧ Set.InjOn e U ∧ Set.InjOn (fun x => x ^ e x) U

def H2 : Prop := ∀ n : ℕ, 8 ≤ n → ∀ (G : Type) [CommGroup G] [Finite G],
  (∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) → ∀ U : Finset G,
  (∀ a ∈ U, ∀ b ∈ U, Subgroup.zpowers a = Subgroup.zpowers b) →
  (∀ b ∈ U, ∃ a ∈ U, a ≠ b ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ b ^ n = a ^ k) →
  U.card + 2 ≤ n → 8 ≤ U.card →
  ∀ E : Finset ℕ, E ⊆ Finset.Icc 1 n → E.card = U.card → 1 ∈ E →
  ∃ e : G → ℕ, (∀ x ∈ U, e x ∈ E) ∧ Set.InjOn e U ∧ Set.InjOn (fun x => x ^ e x) U

/-! ## Theorem B with one big class, processed last -/

/-- Theorem B for a union `A` of classes of `A0` in which at most one class has at least 6
elements, with an arbitrary pool `P` of exponents containing `1` (the induction of the parent's
`thmB5`; the big class is the largest, so it comes last and gets a pool containing `1`). -/
lemma thmBA {G : Type} [CommGroup G] [Finite G] {n : ℕ} (hn : 2 ≤ n)
    (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) (A0 : Finset G)
    (hbig : ∀ C ⊆ A0, ∀ x0 ∈ C, (∀ c ∈ C, Subgroup.zpowers c = Subgroup.zpowers x0) →
      (∀ y ∈ A0, Subgroup.zpowers y = Subgroup.zpowers x0 → y ∈ C) → 6 ≤ C.card →
      ∀ E : Finset ℕ, (∀ e ∈ E, 1 ≤ e ∧ e ≤ n) → E.card = C.card → 1 ∈ E →
      ∃ f : G → ℕ, (∀ c ∈ C, f c ∈ E) ∧ Set.InjOn f C ∧ Set.InjOn (fun c => c ^ f c) C) :
    ∀ A : Finset G, A ⊆ A0 →
    (∀ x ∈ A, ∀ y ∈ A0, Subgroup.zpowers y = Subgroup.zpowers x → y ∈ A) →
    (∀ a ∈ A, ∀ b ∈ A,
      (∃ B ⊆ A, 6 ≤ B.card ∧ ∀ c ∈ B, Subgroup.zpowers c = Subgroup.zpowers a) →
      (∃ B ⊆ A, 6 ≤ B.card ∧ ∀ c ∈ B, Subgroup.zpowers c = Subgroup.zpowers b) →
      Subgroup.zpowers a = Subgroup.zpowers b) →
    ∀ P : Finset ℕ, (∀ p ∈ P, 1 ≤ p ∧ p ≤ n) → P.card = A.card → (A.Nonempty → 1 ∈ P) →
    ∃ f : G → ℕ, (∀ x ∈ A, f x ∈ P) ∧ Set.InjOn f A ∧ Set.InjOn (fun x => x ^ f x) A := by
  classical
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
  intro hA0 hclosed huniq P hP hPc h1P
  rcases A.eq_empty_or_nonempty with hA | hne
  · subst hA
    refine ⟨fun _ => 0, ?_, ?_, ?_⟩
    · intro x hx
      simp at hx
    · simp
    · simp
  obtain ⟨x0, hx0, hmin⟩ := A.exists_min_image
    (fun x => (A.filter (fun y => Subgroup.zpowers y = Subgroup.zpowers x)).card) hne
  set C := A.filter (fun y => Subgroup.zpowers y = Subgroup.zpowers x0) with hCdef
  have hCA : C ⊆ A := Finset.filter_subset _ _
  have hx0C : x0 ∈ C := Finset.mem_filter.mpr ⟨hx0, rfl⟩
  have hCcls : ∀ c ∈ C, Subgroup.zpowers c = Subgroup.zpowers x0 := fun c hc =>
    (Finset.mem_filter.mp hc).2
  have hCcl : ∀ y ∈ A0, Subgroup.zpowers y = Subgroup.zpowers x0 → y ∈ C := fun y hy hyx =>
    Finset.mem_filter.mpr ⟨hclosed x0 hx0 y hy hyx, hyx⟩
  have h2s : 2 ≤ C.card → n + 2 ≤ orderOf x0 ∧ ¬ 2 ∣ orderOf x0 := by
    intro h2
    have hx01 : x0 ≠ 1 := OMA.R_arxiv_1811_10503_R2_H2_R1.ne_one_of_class C x0 hCcls h2 x0 hx0C
    refine ⟨OMA.R_arxiv_1811_10503_R2_H2_R1.ord_ge hG hx01, ?_⟩
    have hcop := OMA.R_arxiv_1811_10503_R2.coprime_of_noSmall hG x0 (orderOf_pos x0).ne'
      (r := 2) (by omega) hn
    intro hd
    have := Nat.Coprime.eq_one_of_dvd hcop hd
    omega
  have h1P' : 1 ∈ P := h1P hne
  by_cases hAC : A ⊆ C
  · have hCeq : C = A := Finset.Subset.antisymm hCA hAC
    have hsym : 2 ≤ C.card → ¬ ∀ e ∈ P, orderOf x0 - e ∈ P := by
      intro h2 hall
      have h1 := hall 1 h1P'
      have := (hP _ h1).2
      have := (h2s h2).1
      omega
    have hgood : ∃ f : G → ℕ, (∀ c ∈ C, f c ∈ P) ∧ Set.InjOn f C ∧
        Set.InjOn (fun c => c ^ f c) C := by
      by_cases hs5 : C.card ≤ 5
      · exact OMA.R_arxiv_1811_10503_R2_H2_R1_H2_R1.classGood5 hG C x0 hx0C hCcls hs5 P hP
          (by rw [hPc, hCeq]) hsym
      · exact hbig C (hCA.trans hA0) x0 hx0C hCcls hCcl (by omega) P hP (by rw [hPc, hCeq]) h1P'
    obtain ⟨f, hf1, hf2, hf3⟩ := hgood
    rw [hCeq] at hf1 hf2 hf3
    exact ⟨f, hf1, hf2, hf3⟩
  · obtain ⟨y, hyA, hyC⟩ := Finset.not_subset.mp hAC
    have hCy : (A.filter (fun z => Subgroup.zpowers z = Subgroup.zpowers y)) ⊆ A \ C := by
      intro z hz
      rw [Finset.mem_filter] at hz
      rw [Finset.mem_sdiff]
      refine ⟨hz.1, fun hzC => hyC ?_⟩
      exact Finset.mem_filter.mpr ⟨hyA, by rw [← hz.2, hCcls z hzC]⟩
    have hmy := hmin y hyA
    have hcardy := Finset.card_le_card hCy
    have hA'c : (A \ C).card + C.card = A.card := Finset.card_sdiff_add_card_eq_card hCA
    have hQc : (P.erase 1).card + 1 = P.card := Finset.card_erase_add_one h1P'
    have hs5 : C.card ≤ 5 := by
      by_contra hc
      have hxy := huniq x0 hx0 y hyA ⟨C, hCA, by omega, hCcls⟩
        ⟨A.filter (fun z => Subgroup.zpowers z = Subgroup.zpowers y), Finset.filter_subset _ _,
          by omega, fun c hc => (Finset.mem_filter.mp hc).2⟩
      exact hyC (Finset.mem_filter.mpr ⟨hyA, hxy.symm⟩)
    obtain ⟨E, hEQ, hEc, hEsym⟩ :=
      OMA.R_arxiv_1811_10503_R2_H2_R1.chooseE (P.erase 1) C.card (orderOf x0) (by omega)
      (fun h2 => ⟨by omega, (h2s h2).2, fun q hq => by
        have := (hP q (Finset.mem_of_mem_erase hq)).2
        have := (h2s h2).1
        omega⟩)
    have hEP : E ⊆ P := fun e he => Finset.mem_of_mem_erase (hEQ he)
    obtain ⟨f1, hf1E, hf1inj, hf1pow⟩ :=
      OMA.R_arxiv_1811_10503_R2_H2_R1_H2_R1.classGood5 hG C x0 hx0C hCcls hs5 E
        (fun e he => hP e (hEP he)) hEc hEsym
    have hA'A : A \ C ⊂ A := Finset.sdiff_ssubset hCA ⟨x0, hx0C⟩
    obtain ⟨f2, hf2P, hf2inj, hf2pow⟩ := ih (A \ C) hA'A (Finset.sdiff_subset.trans hA0)
      (fun x hx z hz hzx => by
        rw [Finset.mem_sdiff] at hx ⊢
        refine ⟨hclosed x hx.1 z hz hzx, fun hzC => hx.2 ?_⟩
        exact Finset.mem_filter.mpr ⟨hx.1, by rw [← hzx, hCcls z hzC]⟩)
      (fun a ha b hb ⟨B, hB, hBc, hBa⟩ ⟨B', hB', hB'c, hB'b⟩ =>
        huniq a (Finset.sdiff_subset ha) b (Finset.sdiff_subset hb)
          ⟨B, hB.trans Finset.sdiff_subset, hBc, hBa⟩
          ⟨B', hB'.trans Finset.sdiff_subset, hB'c, hB'b⟩)
      (P \ E) (fun p hp => hP p (Finset.sdiff_subset hp))
      (by rw [Finset.card_sdiff_of_subset hEP]; omega)
      (fun _ => Finset.mem_sdiff.mpr ⟨h1P', fun h => (Finset.mem_erase.mp (hEQ h)).1 rfl⟩)
    have hmemA' : ∀ z ∈ A, z ∉ C → z ∈ A \ C := fun z hz hzC => Finset.mem_sdiff.mpr ⟨hz, hzC⟩
    refine ⟨fun z => if z ∈ C then f1 z else f2 z, ?_, ?_, ?_⟩
    · intro z hz
      dsimp only
      by_cases hzC : z ∈ C
      · rw [if_pos hzC]
        exact hEP (hf1E z hzC)
      · rw [if_neg hzC]
        exact Finset.sdiff_subset (hf2P z (hmemA' z hz hzC))
    · intro z hz w hw hzw
      dsimp only at hzw
      by_cases hzC : z ∈ C <;> by_cases hwC : w ∈ C
      · rw [if_pos hzC, if_pos hwC] at hzw
        exact hf1inj hzC hwC hzw
      · rw [if_pos hzC, if_neg hwC] at hzw
        exfalso
        have h1 := hf1E z hzC
        have h2 := hf2P w (hmemA' w hw hwC)
        rw [← hzw] at h2
        exact (Finset.mem_sdiff.mp h2).2 h1
      · rw [if_neg hzC, if_pos hwC] at hzw
        exfalso
        have h1 := hf1E w hwC
        have h2 := hf2P z (hmemA' z hz hzC)
        rw [hzw] at h2
        exact (Finset.mem_sdiff.mp h2).2 h1
      · rw [if_neg hzC, if_neg hwC] at hzw
        exact hf2inj (hmemA' z hz hzC) (hmemA' w hw hwC) hzw
    · intro z hz w hw hzw
      dsimp only at hzw
      by_cases hzC : z ∈ C <;> by_cases hwC : w ∈ C
      · rw [if_pos hzC, if_pos hwC] at hzw
        exact hf1pow hzC hwC hzw
      · rw [if_pos hzC, if_neg hwC] at hzw
        exfalso
        have he1 := hP _ (hEP (hf1E z hzC))
        have he2 := hP _ (Finset.sdiff_subset (hf2P w (hmemA' w hw hwC)))
        have hcz := OMA.R_arxiv_1811_10503_R2.collide hG (orderOf_pos z).ne' (orderOf_pos w).ne'
          he1.1 he1.2 he2.1 he2.2 hzw
        exact hwC (Finset.mem_filter.mpr ⟨hw, by rw [← hcz, hCcls z hzC]⟩)
      · rw [if_neg hzC, if_pos hwC] at hzw
        exfalso
        have he1 := hP _ (hEP (hf1E w hwC))
        have he2 := hP _ (Finset.sdiff_subset (hf2P z (hmemA' z hz hzC)))
        have hcz := OMA.R_arxiv_1811_10503_R2.collide hG (orderOf_pos w).ne' (orderOf_pos z).ne'
          he1.1 he1.2 he2.1 he2.2 hzw.symm
        exact hzC (Finset.mem_filter.mpr ⟨hz, by rw [← hcz, hCcls w hwC]⟩)
      · rw [if_neg hzC, if_neg hwC] at hzw
        exact hf2pow (hmemA' z hz hzC) (hmemA' w hw hwC) hzw

/-! ## A whole class of a fully blocked set -/

/-- A whole class `C` of a fully blocked `A` with `|A| = n` and at least two classes is fully
blocked inside itself and satisfies `|C| + 2 ≤ n`. -/
lemma wholeClass {G : Type} [CommGroup G] [Finite G] {n : ℕ} (hn : 1 ≤ n)
    (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) (A : Finset G) (hA : A.card = n)
    (hblock : ∀ b ∈ A, ∃ a ∈ A, a ≠ b ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ b ^ n = a ^ k)
    (hmulti : ∃ a ∈ A, ∃ b ∈ A, Subgroup.zpowers a ≠ Subgroup.zpowers b)
    (C : Finset G) (hCA : C ⊆ A) (x0 : G)
    (hC : ∀ c ∈ C, Subgroup.zpowers c = Subgroup.zpowers x0)
    (hCcl : ∀ y ∈ A, Subgroup.zpowers y = Subgroup.zpowers x0 → y ∈ C) :
    (∀ b ∈ C, ∃ a ∈ C, a ≠ b ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ b ^ n = a ^ k) ∧ C.card + 2 ≤ n := by
  classical
  have hpart : ∀ b ∈ A, ∀ a ∈ A, ∀ k : ℕ, 1 ≤ k → k < n → b ^ n = a ^ k →
      Subgroup.zpowers b = Subgroup.zpowers a := fun b _ a _ k hk1 hkn hbk =>
    OMA.R_arxiv_1811_10503_R2.collide hG (orderOf_pos b).ne' (orderOf_pos a).ne' hn le_rfl
      hk1 hkn.le hbk
  refine ⟨fun b hb => ?_, ?_⟩
  · obtain ⟨a, ha, hab, k, hk1, hkn, hbk⟩ := hblock b (hCA hb)
    have hz := hpart b (hCA hb) a ha k hk1 hkn hbk
    exact ⟨a, hCcl a ha (by rw [← hz, hC b hb]), hab, k, hk1, hkn, hbk⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := hmulti
    have hAC : ¬ A ⊆ C := fun h => hab (by rw [hC a (h ha), hC b (h hb)])
    obtain ⟨z, hzA, hzC⟩ := Finset.not_subset.mp hAC
    obtain ⟨w, hwA, hwz, k, hk1, hkn, hzk⟩ := hblock z hzA
    have hz := hpart z hzA w hwA k hk1 hkn hzk
    have hwC : w ∉ C := fun hw => hzC (hCcl z hzA (by rw [hz, hC w hw]))
    have hzwC : z ∉ insert w C := by
      rw [Finset.mem_insert]
      rintro (h | h)
      · exact hwz h.symm
      · exact hzC h
    have hsub : insert z (insert w C) ⊆ A := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hx
      · exact hzA
      · exact hwA
      · exact hCA hx
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hzwC, Finset.card_insert_of_notMem hwC] at this
    omega

theorem main : H1 → H2 → OMA.R_arxiv_1811_10503_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hn G _ _ hG A hA hblock hmulti _ huniq
  classical
  have hbig : ∀ C ⊆ A, ∀ x0 ∈ C, (∀ c ∈ C, Subgroup.zpowers c = Subgroup.zpowers x0) →
      (∀ y ∈ A, Subgroup.zpowers y = Subgroup.zpowers x0 → y ∈ C) → 6 ≤ C.card →
      ∀ E : Finset ℕ, (∀ e ∈ E, 1 ≤ e ∧ e ≤ n) → E.card = C.card → 1 ∈ E →
      ∃ f : G → ℕ, (∀ c ∈ C, f c ∈ E) ∧ Set.InjOn f C ∧ Set.InjOn (fun c => c ^ f c) C := by
    intro C hCA x0 _ hC hCcl h6 E hE hEc h1E
    obtain ⟨hbl, hcard⟩ := wholeClass (by omega) hG A hA hblock hmulti C hCA x0 hC hCcl
    have hcls : ∀ a ∈ C, ∀ b ∈ C, Subgroup.zpowers a = Subgroup.zpowers b := fun a ha b hb => by
      rw [hC a ha, hC b hb]
    have hEI : E ⊆ Finset.Icc 1 n := fun e he => Finset.mem_Icc.mpr (hE e he)
    rcases Nat.lt_or_ge C.card 8 with h7 | h8
    · exact h1 n hn G hG C hcls hbl hcard ⟨h6, by omega⟩ E hEI hEc h1E
    · exact h2 n hn G hG C hcls hbl hcard h8 E hEI hEc h1E
  obtain ⟨f, hfP, hfinj, hfpow⟩ := thmBA (by omega) hG A hbig A (subset_refl A)
    (fun _ _ y hy _ => hy) huniq (Finset.Icc 1 n)
    (fun p hp => Finset.mem_Icc.mp hp) (by simp [hA]) (fun _ => by
      rw [Finset.mem_Icc]
      omega)
  exact OMA.R_arxiv_1811_10503_R2_H2_R1.toFin A n hA f hfP hfinj hfpow

end OMA.R_arxiv_1811_10503_R2_H2_R1_H2_R1_H1_R1
