import OMAStatements.S_arxiv_1903_08984
import Mathlib

-- Propositions 3.1 and 3.2 of arXiv:1903.08984 for the system C_{n,n+1} on ZMod n, n odd.
-- Transversal number: a transversal with at most n points cannot contain p or q (pigeonhole on
-- the rows, the columns or the diagonals), so it is a set of n grid points meeting every column
-- and every diagonal once; summing coordinates shows the second coordinates add up to twice the
-- sum of the group, which is 0, while meeting all rows forces that sum to be a nonzero element.
-- 2-packing number: at most two lines through p, two through q, and each pair (column a,
-- diagonal c) with a + c nonzero excludes the row a + c.

namespace OMA.Proof_arxiv_1903_08984

open OMA.S_arxiv_1903_08984 Finset

theorem two_tors {n : ℕ} (hn : Odd n) (x : ZMod n) (h : x + x = 0) : x = 0 := by
  obtain ⟨k, rfl⟩ := hn
  have h1 : ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) = 0 := ZMod.natCast_self _
  have h2 : ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) * x = 0 := by rw [h1, zero_mul]
  push_cast at h2
  linear_combination h2 - (k : ZMod (2 * k + 1)) * h

theorem L_inl {n : ℕ} {a b g : ZMod n} : (Sum.inl (a, b) : Pt n) ∈ lineL n g ↔ b = g := by
  constructor
  · rintro ⟨h, he⟩
    simp only [Sum.inl.injEq, Prod.mk.injEq] at he
    exact he.2
  · rintro rfl
    exact ⟨a, rfl⟩

theorem L_inr {n : ℕ} {c : Bool} {g : ZMod n} : (Sum.inr c : Pt n) ∈ lineL n g ↔ False := by
  constructor
  · rintro ⟨h, he⟩
    cases he
  · exact False.elim

theorem P_inl {n : ℕ} {a b g : ZMod n} :
    (Sum.inl (a, b) : Pt n) ∈ lineP n g ↔ a = g ∧ b ≠ 0 := by
  constructor
  · rintro (h | ⟨h, h0, he⟩)
    · cases h
    · simp only [Sum.inl.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨rfl, h0⟩
  · rintro ⟨rfl, h0⟩
    exact Or.inr ⟨b, h0, rfl⟩

theorem P_inr {n : ℕ} {c : Bool} {g : ZMod n} :
    (Sum.inr c : Pt n) ∈ lineP n g ↔ c = false := by
  constructor
  · rintro (h | ⟨h, h0, he⟩)
    · simpa using h
    · cases he
  · rintro rfl
    exact Or.inl rfl

theorem Q_inl {n : ℕ} {a b g : ZMod n} :
    (Sum.inl (a, b) : Pt n) ∈ lineQ n g ↔ b = a + g ∧ b ≠ 0 := by
  constructor
  · rintro (h | ⟨h, h0, he⟩)
    · cases h
    · simp only [Sum.inl.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨rfl, h0⟩
  · rintro ⟨rfl, h0⟩
    exact Or.inr ⟨a, h0, rfl⟩

theorem Q_inr {n : ℕ} {c : Bool} {g : ZMod n} :
    (Sum.inr c : Pt n) ∈ lineQ n g ↔ c = true := by
  constructor
  · rintro (h | ⟨h, h0, he⟩)
    · simpa using h
    · cases he
  · rintro rfl
    exact Or.inl rfl

theorem L_ne_P {n : ℕ} (g a : ZMod n) : lineL n g ≠ lineP n a := by
  intro h
  have : (Sum.inr false : Pt n) ∈ lineL n g := by rw [h]; exact P_inr.2 rfl
  exact L_inr.1 this

theorem L_ne_Q {n : ℕ} (g a : ZMod n) : lineL n g ≠ lineQ n a := by
  intro h
  have : (Sum.inr true : Pt n) ∈ lineL n g := by rw [h]; exact Q_inr.2 rfl
  exact L_inr.1 this

theorem P_ne_Q {n : ℕ} (g a : ZMod n) : lineP n g ≠ lineQ n a := by
  intro h
  have : (Sum.inr true : Pt n) ∈ lineP n g := by rw [h]; exact Q_inr.2 rfl
  simpa using P_inr.1 this

theorem L_inj {n : ℕ} {g g' : ZMod n} (h : lineL n g = lineL n g') : g = g' := by
  have : (Sum.inl (0, g) : Pt n) ∈ lineL n g' := by rw [← h]; exact L_inl.2 rfl
  exact L_inl.1 this

theorem P_inj {n : ℕ} (h1 : (1 : ZMod n) ≠ 0) {g g' : ZMod n} (h : lineP n g = lineP n g') :
    g = g' := by
  have : (Sum.inl (g, 1) : Pt n) ∈ lineP n g' := by rw [← h]; exact P_inl.2 ⟨rfl, h1⟩
  exact (P_inl.1 this).1

theorem Q_inj {n : ℕ} (h1 : (1 : ZMod n) ≠ 0) {g g' : ZMod n} (h : lineQ n g = lineQ n g') :
    g = g' := by
  have : (Sum.inl (1 - g, 1) : Pt n) ∈ lineQ n g' := by
    rw [← h]; exact Q_inl.2 ⟨by ring, h1⟩
  have h2 := (Q_inl.1 this).1
  linear_combination h2

/-- The linear system property. -/
theorem part_linear (n : ℕ) :
    (∀ l ∈ lines n, l ⊆ points n) ∧
      ∀ l ∈ lines n, ∀ l' ∈ lines n, l ≠ l' → ∀ x ∈ l ∩ l', ∀ y ∈ l ∩ l', x = y := by
  refine ⟨?_, ?_⟩
  · rintro l (⟨g, hg, rfl⟩ | ⟨g, rfl⟩ | ⟨g, rfl⟩) x hx h b rfl
    · rw [L_inl] at hx; rw [hx]; exact hg
    · exact (P_inl.1 hx).2
    · exact (Q_inl.1 hx).2
  · rintro l (⟨g, hg, rfl⟩ | ⟨g, rfl⟩ | ⟨g, rfl⟩) l' (⟨g', hg', rfl⟩ | ⟨g', rfl⟩ | ⟨g', rfl⟩)
      hne (⟨a, b⟩ | c) ⟨hx, hx'⟩ (⟨a', b'⟩ | c') ⟨hy, hy'⟩ <;>
    simp only [L_inl, L_inr, P_inl, P_inr, Q_inl, Q_inr] at hx hx' hy hy' <;>
    grind

/-- A transversal with n + 1 points. -/
theorem part_tau_le (n : ℕ) (h3 : 3 ≤ n) :
    ∃ T : Finset (Pt n), IsTransversal n T ∧ T.card = n + 1 := by
  classical
  have : NeZero n := ⟨by omega⟩
  refine ⟨insert (Sum.inr false) (insert (Sum.inr true)
    ((univ.erase (0 : ZMod n)).image (fun g => (Sum.inl (0, g) : Pt n)))), ⟨?_, ?_⟩, ?_⟩
  · intro x hx h g he
    subst he
    simp only [coe_insert, coe_image, Set.mem_insert_iff, Set.mem_image, mem_coe, mem_erase,
      mem_univ, and_true, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, false_or] at hx
    obtain ⟨g', hg', -, rfl⟩ := hx
    exact hg'
  · rintro l (⟨g, hg, rfl⟩ | ⟨g, rfl⟩ | ⟨g, rfl⟩)
    · refine ⟨Sum.inl (0, g), ?_, L_inl.2 rfl⟩
      simp only [mem_insert, mem_image, mem_erase, mem_univ, and_true, reduceCtorEq, false_or]
      exact ⟨g, hg, rfl⟩
    · exact ⟨Sum.inr false, by simp, P_inr.2 rfl⟩
    · exact ⟨Sum.inr true, by simp, Q_inr.2 rfl⟩
  · rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp),
      card_image_of_injective _ (by intro a b h; simpa using h),
      card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    omega

/-- No transversal has at most n points. -/
theorem part_tau_ge (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n) (T : Finset (Pt n))
    (hT : IsTransversal n T) : n + 1 ≤ T.card := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hTp, hT⟩ := hT
  by_contra hlt
  rw [not_le] at hlt
  set U : Finset (ZMod n × ZMod n) := univ.filter (fun y => (Sum.inl y : Pt n) ∈ T) with hU
  have memU : ∀ y, y ∈ U ↔ (Sum.inl y : Pt n) ∈ T := by intro y; simp [hU]
  have hU0 : ∀ y ∈ U, y.2 ≠ 0 := by
    rintro ⟨a, b⟩ hy
    exact hTp ((memU _).1 hy) a b rfl
  have ha : ∀ g : ZMod n, g ≠ 0 → ∃ y ∈ U, y.2 = g := by
    intro g hg
    obtain ⟨x, hxT, hx⟩ := hT (lineL n g) (Or.inl ⟨g, hg, rfl⟩)
    rcases x with ⟨a, b⟩ | c
    · exact ⟨(a, b), (memU _).2 hxT, L_inl.1 hx⟩
    · exact (L_inr.1 hx).elim
  have hb : (Sum.inr false : Pt n) ∉ T → ∀ a : ZMod n, ∃ y ∈ U, y.1 = a := by
    intro hp a
    obtain ⟨x, hxT, hx⟩ := hT (lineP n a) (Or.inr (Or.inl ⟨a, rfl⟩))
    rcases x with ⟨a', b⟩ | c
    · exact ⟨(a', b), (memU _).2 hxT, (P_inl.1 hx).1⟩
    · rw [P_inr.1 hx] at hxT; exact (hp hxT).elim
  have hc : (Sum.inr true : Pt n) ∉ T → ∀ c : ZMod n, ∃ y ∈ U, y.2 - y.1 = c := by
    intro hq c
    obtain ⟨x, hxT, hx⟩ := hT (lineQ n c) (Or.inr (Or.inr ⟨c, rfl⟩))
    rcases x with ⟨a', b⟩ | c'
    · refine ⟨(a', b), (memU _).2 hxT, ?_⟩
      have := (Q_inl.1 hx).1
      simp only [this]; ring
    · rw [Q_inr.1 hx] at hxT; exact (hq hxT).elim
  have hsub : ∀ c : Bool, U.image (Sum.inl : _ → Pt n) ⊆ T.erase (Sum.inr c) := by
    intro c x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    exact mem_erase.2 ⟨by simp, (memU _).1 hy⟩
  have hsub2 : U.image (Sum.inl : _ → Pt n) ⊆ (T.erase (Sum.inr false)).erase (Sum.inr true) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    exact mem_erase.2 ⟨by simp, mem_erase.2 ⟨by simp, (memU _).1 hy⟩⟩
  have hsub0 : U.image (Sum.inl : _ → Pt n) ⊆ T := fun x hx => (mem_erase.1 (hsub true hx)).2
  have himg : (U.image (Sum.inl : _ → Pt n)).card = U.card :=
    card_image_of_injective _ Sum.inl_injective
  have hZ : (univ : Finset (ZMod n)).card = n := by rw [card_univ, ZMod.card]
  have hZ0 : ((univ : Finset (ZMod n)).erase 0).card = n - 1 := by
    rw [card_erase_of_mem (mem_univ _), hZ]
  have surj1 : (Sum.inr false : Pt n) ∉ T → n ≤ U.card := by
    intro hp
    have : (univ : Finset (ZMod n)) ⊆ U.image Prod.fst := by
      intro a _
      obtain ⟨y, hy, rfl⟩ := hb hp a
      exact mem_image_of_mem _ hy
    calc n = (univ : Finset (ZMod n)).card := hZ.symm
      _ ≤ (U.image Prod.fst).card := card_le_card this
      _ ≤ U.card := card_image_le
  have surj2 : (Sum.inr true : Pt n) ∉ T → n ≤ U.card := by
    intro hq
    have : (univ : Finset (ZMod n)) ⊆ U.image (fun y => y.2 - y.1) := by
      intro a _
      obtain ⟨y, hy, rfl⟩ := hc hq a
      exact mem_image.2 ⟨y, hy, rfl⟩
    calc n = (univ : Finset (ZMod n)).card := hZ.symm
      _ ≤ (U.image (fun y => y.2 - y.1)).card := card_le_card this
      _ ≤ U.card := card_image_le
  have surj0 : n - 1 ≤ U.card := by
    have : (univ : Finset (ZMod n)).erase 0 ⊆ U.image Prod.snd := by
      intro g hg
      obtain ⟨y, hy, rfl⟩ := ha g (mem_erase.1 hg).1
      exact mem_image_of_mem _ hy
    calc n - 1 = ((univ : Finset (ZMod n)).erase 0).card := hZ0.symm
      _ ≤ (U.image Prod.snd).card := card_le_card this
      _ ≤ U.card := card_image_le
  by_cases hp : (Sum.inr false : Pt n) ∈ T
  · by_cases hq : (Sum.inr true : Pt n) ∈ T
    · have h1 := card_le_card hsub2
      rw [himg, card_erase_of_mem (mem_erase.2 ⟨by simp, hq⟩), card_erase_of_mem hp] at h1
      omega
    · have h1 := card_le_card (hsub false)
      rw [himg, card_erase_of_mem hp] at h1
      have := surj2 hq
      omega
  · by_cases hq : (Sum.inr true : Pt n) ∈ T
    · have h1 := card_le_card (hsub true)
      rw [himg, card_erase_of_mem hq] at h1
      have := surj1 hp
      omega
    · have h1 := card_le_card hsub0
      rw [himg] at h1
      have hUn : U.card = n := le_antisymm (by omega) (surj1 hp)
      -- first coordinates
      have e1 : U.image Prod.fst = univ := by
        ext a
        simp only [mem_univ, iff_true]
        obtain ⟨y, hy, rfl⟩ := hb hp a
        exact mem_image_of_mem _ hy
      have inj1 : Set.InjOn Prod.fst (U : Set (ZMod n × ZMod n)) :=
        injOn_of_card_image_eq (by rw [e1, hZ, hUn])
      have sum1 : ∑ y ∈ U, y.1 = ∑ a : ZMod n, a := by
        rw [← e1, sum_image (fun x hx y hy h => inj1 hx hy h)]
      -- differences
      have e2 : U.image (fun y => y.2 - y.1) = univ := by
        ext a
        simp only [mem_univ, iff_true]
        obtain ⟨y, hy, rfl⟩ := hc hq a
        exact mem_image.2 ⟨y, hy, rfl⟩
      have inj2 : Set.InjOn (fun y : ZMod n × ZMod n => y.2 - y.1) (U : Set (ZMod n × ZMod n)) :=
        injOn_of_card_image_eq (by rw [e2, hZ, hUn])
      have sum2 : ∑ y ∈ U, (y.2 - y.1) = ∑ a : ZMod n, a := by
        rw [← e2, sum_image (fun x hx y hy h => inj2 hx hy h)]
      -- second coordinates
      obtain ⟨y1, hy1, y2, hy2, hne, heq⟩ :=
        exists_ne_map_eq_of_card_lt_of_maps_to (s := U) (t := (univ : Finset (ZMod n)).erase 0)
          (f := Prod.snd) (by rw [hZ0, hUn]; omega)
          (fun y hy => mem_erase.2 ⟨hU0 y hy, mem_univ _⟩)
      have hVc : (U.erase y1).card = n - 1 := by rw [card_erase_of_mem hy1, hUn]
      have e3 : (univ : Finset (ZMod n)).erase 0 = (U.erase y1).image Prod.snd := by
        apply eq_of_subset_of_card_le
        · intro g hg
          obtain ⟨y, hy, rfl⟩ := ha g (mem_erase.1 hg).1
          by_cases hyy : y = y1
          · subst hyy
            exact mem_image.2 ⟨y2, mem_erase.2 ⟨fun h => hne h.symm, hy2⟩, heq.symm⟩
          · exact mem_image_of_mem _ (mem_erase.2 ⟨hyy, hy⟩)
        · rw [hZ0, ← hVc]
          exact card_image_le
      have inj3 : Set.InjOn Prod.snd ((U.erase y1 : Finset _) : Set (ZMod n × ZMod n)) :=
        injOn_of_card_image_eq (by rw [← e3, hZ0, hVc])
      have sum3 : ∑ y ∈ U.erase y1, y.2 = ∑ a : ZMod n, a := by
        rw [← sum_erase (univ : Finset (ZMod n)) (f := fun a => a) (a := 0) rfl, e3,
          sum_image (fun x hx y hy h => inj3 hx hy h)]
      have sum4 : ∑ y ∈ U, y.2 = y1.2 + ∑ a : ZMod n, a := by
        rw [← sum3, add_sum_erase U (fun y => y.2) hy1]
      have sum5 : ∑ y ∈ U, y.2 = (∑ a : ZMod n, a) + ∑ a : ZMod n, a := by
        have h : ∑ y ∈ U, y.2 = ∑ y ∈ U, ((y.2 - y.1) + y.1) :=
          sum_congr rfl (fun y _ => by ring)
        rw [h, sum_add_distrib, sum2, sum1]
      have hneg : ∑ a : ZMod n, -a = ∑ a : ZMod n, a :=
        Equiv.sum_comp (Equiv.neg (ZMod n)) (fun a => a)
      rw [sum_neg_distrib] at hneg
      have hS : (∑ a : ZMod n, a) = 0 := two_tors hn _ (by linear_combination -hneg)
      rw [hS] at sum4 sum5
      exact hU0 y1 hy1 (by rw [sum4] at sum5; simpa using sum5)

/-- A 2-packing with n + 1 lines. -/
theorem part_nu_ge (n : ℕ) (h3 : 3 ≤ n) :
    ∃ R : Finset (Set (Pt n)), IsTwoPacking n R ∧ R.card = n + 1 := by
  classical
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have h10 : (1 : ZMod n) ≠ 0 := one_ne_zero
  set f : ZMod n → Set (Pt n) := fun g => if g = 0 then lineP n 0 else lineL n g with hf
  have finj : Function.Injective f := by
    intro g g' h
    simp only [hf] at h
    by_cases h0 : g = 0 <;> by_cases h0' : g' = 0 <;> simp only [h0, h0', if_true, if_false] at h
    · rw [h0, h0']
    · exact (L_ne_P _ _ h.symm).elim
    · exact (L_ne_P _ _ h).elim
    · exact L_inj h
  have hnot : lineP n 1 ∉ univ.image f := by
    intro h
    obtain ⟨g, -, hg⟩ := mem_image.1 h
    simp only [hf] at hg
    by_cases h0 : g = 0 <;> simp only [h0, if_true, if_false] at hg
    · exact h10 (P_inj h10 hg).symm
    · exact L_ne_P _ _ hg
  refine ⟨insert (lineP n 1) (univ.image f), ⟨?_, ?_⟩, ?_⟩
  · intro l hl
    simp only [coe_insert, coe_image, Set.mem_insert_iff, Set.mem_image, mem_coe, mem_univ,
      true_and] at hl
    rcases hl with rfl | ⟨g, rfl⟩
    · exact Or.inr (Or.inl ⟨1, rfl⟩)
    · simp only [hf]
      by_cases h0 : g = 0 <;> simp only [h0, if_true, if_false]
      · exact Or.inr (Or.inl ⟨0, rfl⟩)
      · exact Or.inl ⟨g, h0, rfl⟩
  · have key : ∀ l ∈ insert (lineP n 1) (univ.image f), ∀ x ∈ l,
        l = Sum.elim (fun y : ZMod n × ZMod n => lineL n y.2) (fun _ => lineP n 0) x ∨
        l = Sum.elim (fun y : ZMod n × ZMod n => lineP n y.1) (fun _ => lineP n 1) x := by
      intro l hl x hx
      simp only [mem_insert, mem_image, mem_univ, true_and] at hl
      rcases hl with rfl | ⟨g, rfl⟩
      · rcases x with ⟨a, b⟩ | c
        · right; simp only [Sum.elim_inl]; rw [(P_inl.1 hx).1]
        · right; rfl
      · simp only [hf] at hx ⊢
        by_cases h0 : g = 0 <;> simp only [h0, if_true, if_false] at hx ⊢
        · rcases x with ⟨a, b⟩ | c
          · right; simp only [Sum.elim_inl]; rw [(P_inl.1 hx).1]
          · left; rfl
        · rcases x with ⟨a, b⟩ | c
          · left; simp only [Sum.elim_inl]; rw [L_inl.1 hx]
          · exact (L_inr.1 hx).elim
    intro a ha b hb c hc hab hac hbc x ⟨hxa, hxb, hxc⟩
    rcases key a ha x hxa with h1 | h1 <;> rcases key b hb x hxb with h2 | h2 <;>
      rcases key c hc x hxc with h3 | h3 <;>
      first
        | exact hab (h1.trans h2.symm)
        | exact hac (h1.trans h3.symm)
        | exact hbc (h2.trans h3.symm)
  · rw [card_insert_of_notMem hnot, card_image_of_injective _ finj, card_univ, ZMod.card]

/-- No 2-packing has more than n + 1 lines. -/
theorem part_nu_le (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n) (R : Finset (Set (Pt n)))
    (hR : IsTwoPacking n R) : R.card ≤ n + 1 := by
  classical
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have h10 : (1 : ZMod n) ≠ 0 := one_ne_zero
  obtain ⟨hRl, hR⟩ := hR
  set A : Finset (ZMod n) := univ.filter (fun g => g ≠ 0 ∧ lineL n g ∈ R) with hA
  set P : Finset (ZMod n) := univ.filter (fun g => lineP n g ∈ R) with hP
  set Q : Finset (ZMod n) := univ.filter (fun g => lineQ n g ∈ R) with hQ
  have memA : ∀ g, g ∈ A ↔ g ≠ 0 ∧ lineL n g ∈ R := by intro g; simp [hA]
  have memP : ∀ g, g ∈ P ↔ lineP n g ∈ R := by intro g; simp [hP]
  have memQ : ∀ g, g ∈ Q ↔ lineQ n g ∈ R := by intro g; simp [hQ]
  have hsub : R ⊆ A.image (lineL n) ∪ (P.image (lineP n) ∪ Q.image (lineQ n)) := by
    intro l hl
    rcases hRl hl with ⟨g, hg, rfl⟩ | ⟨g, rfl⟩ | ⟨g, rfl⟩
    · exact mem_union_left _ (mem_image_of_mem _ ((memA g).2 ⟨hg, hl⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ ((memP g).2 hl)))
    · exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ ((memQ g).2 hl)))
  have hcard : R.card ≤ A.card + (P.card + Q.card) :=
    calc R.card ≤ _ := card_le_card hsub
      _ ≤ (A.image (lineL n)).card + (P.image (lineP n) ∪ Q.image (lineQ n)).card :=
        card_union_le _ _
      _ ≤ (A.image (lineL n)).card + ((P.image (lineP n)).card + (Q.image (lineQ n)).card) :=
        Nat.add_le_add_left (card_union_le _ _) _
      _ ≤ A.card + (P.card + Q.card) :=
        Nat.add_le_add card_image_le (Nat.add_le_add card_image_le card_image_le)
  have hP2 : P.card ≤ 2 := by
    by_contra h
    rw [not_le] at h
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.1 h
    exact hR _ ((memP a).1 ha) _ ((memP b).1 hb) _ ((memP c).1 hc)
      (fun h => hab (P_inj h10 h)) (fun h => hac (P_inj h10 h)) (fun h => hbc (P_inj h10 h))
      (Sum.inr false) ⟨P_inr.2 rfl, P_inr.2 rfl, P_inr.2 rfl⟩
  have hQ2 : Q.card ≤ 2 := by
    by_contra h
    rw [not_le] at h
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.1 h
    exact hR _ ((memQ a).1 ha) _ ((memQ b).1 hb) _ ((memQ c).1 hc)
      (fun h => hab (Q_inj h10 h)) (fun h => hac (Q_inj h10 h)) (fun h => hbc (Q_inj h10 h))
      (Sum.inr true) ⟨Q_inr.2 rfl, Q_inr.2 rfl, Q_inr.2 rfl⟩
  have hkey : ∀ a ∈ P, ∀ c ∈ Q, a + c ≠ 0 → a + c ∉ A := by
    intro a ha c hc h0 hmem
    exact hR _ ((memA _).1 hmem).2 _ ((memP a).1 ha) _ ((memQ c).1 hc)
      (L_ne_P _ _) (L_ne_Q _ _) (P_ne_Q _ _)
      (Sum.inl (a, a + c)) ⟨L_inl.2 rfl, P_inl.2 ⟨rfl, h0⟩, Q_inl.2 ⟨rfl, h0⟩⟩
  have hZ : (univ : Finset (ZMod n)).card = n := by rw [card_univ, ZMod.card]
  have hA0 : A.card ≤ n - 1 := by
    have : A ⊆ (univ : Finset (ZMod n)).erase 0 := fun g hg =>
      mem_erase.2 ⟨((memA g).1 hg).1, mem_univ _⟩
    have h := card_le_card this
    rwa [card_erase_of_mem (mem_univ _), hZ] at h
  have hA1 : ∀ k : ZMod n, k ≠ 0 → k ∉ A → A.card ≤ n - 2 := by
    intro k hk hkA
    have : A ⊆ ((univ : Finset (ZMod n)).erase 0).erase k := fun g hg =>
      mem_erase.2 ⟨fun h => hkA (h ▸ hg), mem_erase.2 ⟨((memA g).1 hg).1, mem_univ _⟩⟩
    have h := card_le_card this
    rw [card_erase_of_mem (mem_erase.2 ⟨hk, mem_univ _⟩), card_erase_of_mem (mem_univ _), hZ] at h
    omega
  have hA2 : ∀ k k' : ZMod n, k ≠ 0 → k' ≠ 0 → k ≠ k' → k ∉ A → k' ∉ A → A.card ≤ n - 3 := by
    intro k k' hk hk' hkk hkA hkA'
    have : A ⊆ (((univ : Finset (ZMod n)).erase 0).erase k).erase k' := fun g hg =>
      mem_erase.2 ⟨fun h => hkA' (h ▸ hg),
        mem_erase.2 ⟨fun h => hkA (h ▸ hg), mem_erase.2 ⟨((memA g).1 hg).1, mem_univ _⟩⟩⟩
    have h := card_le_card this
    rw [card_erase_of_mem (mem_erase.2 ⟨fun h => hkk h.symm, mem_erase.2 ⟨hk', mem_univ _⟩⟩),
      card_erase_of_mem (mem_erase.2 ⟨hk, mem_univ _⟩), card_erase_of_mem (mem_univ _), hZ] at h
    omega
  -- two lines through one of p, q and one through the other exclude a row
  have three : ∀ s t u : ZMod n, s ≠ t → (s + u ≠ 0 → s + u ∉ A) → (t + u ≠ 0 → t + u ∉ A) →
      A.card ≤ n - 2 := by
    intro s t u hst h1 h2
    by_cases h0 : s + u = 0
    · have : t + u ≠ 0 := fun h => hst (by linear_combination h0 - h)
      exact hA1 _ this (h2 this)
    · exact hA1 _ h0 (h1 h0)
  by_cases hsmall : P.card + Q.card ≤ 2
  · omega
  by_cases hP1 : P.card = 2
  · obtain ⟨a, b, hab, hPab⟩ := card_eq_two.1 hP1
    have haP : a ∈ P := by rw [hPab]; simp
    have hbP : b ∈ P := by rw [hPab]; simp
    by_cases hQ1 : Q.card = 2
    · obtain ⟨c, d, hcd, hQcd⟩ := card_eq_two.1 hQ1
      have hcQ : c ∈ Q := by rw [hQcd]; simp
      have hdQ : d ∈ Q := by rw [hQcd]; simp
      have k1 := hkey a haP c hcQ
      have k2 := hkey a haP d hdQ
      have k3 := hkey b hbP c hcQ
      have k4 := hkey b hbP d hdQ
      have n12 : a + c ≠ a + d := fun h => hcd (by linear_combination h)
      have n13 : a + c ≠ b + c := fun h => hab (by linear_combination h)
      have n24 : a + d ≠ b + d := fun h => hab (by linear_combination h)
      have n34 : b + c ≠ b + d := fun h => hcd (by linear_combination h)
      have hA3 : A.card ≤ n - 3 := by
        by_cases z1 : a + c = 0
        · have z2 : a + d ≠ 0 := fun h => n12 (z1.trans h.symm)
          have z3 : b + c ≠ 0 := fun h => n13 (z1.trans h.symm)
          by_cases e23 : a + d = b + c
          · by_cases z4 : b + d = 0
            · exfalso
              apply z2
              apply two_tors hn
              linear_combination z1 + z4 + e23
            · exact hA2 _ _ z2 z4 n24 (k2 z2) (k4 z4)
          · exact hA2 _ _ z2 z3 e23 (k2 z2) (k3 z3)
        · by_cases z2 : a + d = 0
          · have z4 : b + d ≠ 0 := fun h => n24 (z2.trans h.symm)
            by_cases e14 : a + c = b + d
            · by_cases z3 : b + c = 0
              · exfalso
                apply z1
                apply two_tors hn
                linear_combination z2 + z3 + e14
              · exact hA2 _ _ z1 z3 n13 (k1 z1) (k3 z3)
            · exact hA2 _ _ z1 z4 e14 (k1 z1) (k4 z4)
          · exact hA2 _ _ z1 z2 n12 (k1 z1) (k2 z2)
      omega
    · have hQpos : 0 < Q.card := by omega
      obtain ⟨c, hcQ⟩ := card_pos.1 hQpos
      have := three a b c hab (hkey a haP c hcQ) (hkey b hbP c hcQ)
      omega
  · have hQ1 : Q.card = 2 := by omega
    obtain ⟨c, d, hcd, hQcd⟩ := card_eq_two.1 hQ1
    have hcQ : c ∈ Q := by rw [hQcd]; simp
    have hdQ : d ∈ Q := by rw [hQcd]; simp
    have hPpos : 0 < P.card := by omega
    obtain ⟨a, haP⟩ := card_pos.1 hPpos
    have := three c d a hcd (fun h => by rw [add_comm]; exact hkey a haP c hcQ (by rwa [add_comm]))
      (fun h => by rw [add_comm]; exact hkey a haP d hdQ (by rwa [add_comm]))
    omega

theorem main_proof : ∀ n : ℕ, Odd n → 3 ≤ n →
    ((∀ l ∈ lines n, l ⊆ points n) ∧
      ∀ l ∈ lines n, ∀ l' ∈ lines n, l ≠ l' → ∀ x ∈ l ∩ l', ∀ y ∈ l ∩ l', x = y) ∧
    IsLeast {m : ℕ | ∃ T : Finset (Pt n), IsTransversal n T ∧ T.card = m} (n + 1) ∧
    IsGreatest {m : ℕ | ∃ R : Finset (Set (Pt n)), IsTwoPacking n R ∧ R.card = m} (n + 1) := by
  intro n hn h3
  refine ⟨part_linear n, ⟨part_tau_le n h3, ?_⟩, ⟨part_nu_ge n h3, ?_⟩⟩
  · rintro m ⟨T, hT, rfl⟩
    exact part_tau_ge n hn h3 T hT
  · rintro m ⟨R, hR, rfl⟩
    exact part_nu_le n hn h3 R hR

end OMA.Proof_arxiv_1903_08984

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_08984.main :=
  OMA.Proof_arxiv_1903_08984.main_proof
