import OMAStatements.S_mo_296411
import Mathlib

namespace OMA.S_mo_296411

private noncomputable def evenRoots : Finset (Fin 8 → ℤ) :=
  roots.filter fun v => ∀ i, Even (v i)

private noncomputable def oddRoots : Finset (Fin 8 → ℤ) :=
  roots.filter fun v => ∀ i, Odd (v i)

private lemma roots_disjoint : Disjoint evenRoots oddRoots := by
  rw [Finset.disjoint_left]
  intro v hvE hvO
  have hE : Even (v 0) := (Finset.mem_filter.mp hvE).2 0
  have hO : Odd (v 0) := (Finset.mem_filter.mp hvO).2 0
  exact (Int.not_even_iff_odd.mpr hO) hE

private lemma roots_eq_union : roots = evenRoots ∪ oddRoots := by
  ext v
  simp only [evenRoots, oddRoots, Finset.mem_union, Finset.mem_filter]
  constructor
  · intro hv
    have hv' := (Finset.mem_filter.mp hv).2.1
    rcases hv' with hE | hO
    · exact Or.inl ⟨hv, hE⟩
    · exact Or.inr ⟨hv, hO⟩
  · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv

private def pairSet : Finset (Fin 8 × Fin 8) :=
  Finset.univ.filter fun p => p.1 < p.2

private def mkEven (p : Fin 8 × Fin 8) (s : Bool × Bool) : Fin 8 → ℤ :=
  fun k =>
    if k = p.1 then (if s.1 then 2 else -2)
    else if k = p.2 then (if s.2 then 2 else -2)
    else 0

private def S_even : Finset ((Fin 8 × Fin 8) × (Bool × Bool)) :=
  pairSet ×ˢ Finset.univ

private lemma pairSet_card : pairSet.card = 28 := by decide

private lemma S_even_card : S_even.card = 112 := by
  simp [S_even, Finset.card_product, pairSet_card]

private lemma mkEven_injOn :
    Set.InjOn (fun x : (Fin 8 × Fin 8) × (Bool × Bool) => mkEven x.1 x.2) S_even := by
  rintro ⟨⟨i₁, j₁⟩, ⟨a₁, b₁⟩⟩ h1 ⟨⟨i₂, j₂⟩, ⟨a₂, b₂⟩⟩ h2 heq
  have hij1 : i₁ < j₁ := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
  have hij2 : i₂ < j₂ := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
  have hsupp : ∀ k : Fin 8, (k = i₁ ∨ k = j₁) ↔ (k = i₂ ∨ k = j₂) := by
    intro k
    have hk : mkEven (i₁, j₁) (a₁, b₁) k = mkEven (i₂, j₂) (a₂, b₂) k := congrFun heq k
    have hnz : ∀ (i j : Fin 8) (a b : Bool), i < j →
        (mkEven (i, j) (a, b) k ≠ 0 ↔ k = i ∨ k = j) := by
      intro i j a b hij
      unfold mkEven
      by_cases hki : k = i
      · subst hki; simp; cases a <;> norm_num
      · by_cases hkj : k = j
        · subst hkj; simp [hki]; cases b <;> norm_num
        · simp [hki, hkj]
    rw [← hnz i₁ j₁ a₁ b₁ hij1, ← hnz i₂ j₂ a₂ b₂ hij2, hk]
  have hi : i₁ = i₂ := by
    have h1' : i₁ = i₂ ∨ i₁ = j₂ := (hsupp i₁).mp (Or.inl rfl)
    have h2' : i₂ = i₁ ∨ i₂ = j₁ := (hsupp i₂).mpr (Or.inl rfl)
    rcases h1' with h | h
    · exact h
    · rcases h2' with h' | h'
      · exact h'.symm
      · omega
  have hj : j₁ = j₂ := by
    have h1' : j₁ = i₂ ∨ j₁ = j₂ := (hsupp j₁).mp (Or.inr rfl)
    rcases h1' with h | h
    · omega
    · exact h
  subst hi; subst hj
  have ha : a₁ = a₂ := by
    have := congrFun heq i₁
    unfold mkEven at this
    simp at this
    cases a₁ <;> cases a₂ <;> simp at this ⊢
  have hb : b₁ = b₂ := by
    have := congrFun heq j₁
    unfold mkEven at this
    have hne : j₁ ≠ i₁ := ne_of_gt hij1
    simp [hne] at this
    cases b₁ <;> cases b₂ <;> simp at this ⊢
  subst ha; subst hb; rfl

private lemma sum_two_points {f : Fin 8 → ℤ} {i j : Fin 8} (hij : i ≠ j)
    (h0 : ∀ k, k ≠ i → k ≠ j → f k = 0) : ∑ k : Fin 8, f k = f i + f j := by
  have hsub : ∀ k ∈ (Finset.univ : Finset (Fin 8)), k ∉ ({i, j} : Finset (Fin 8)) → f k = 0 := by
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact h0 k hk.1 hk.2
  rw [← Finset.sum_subset (Finset.subset_univ {i, j}) hsub, Finset.sum_pair hij]

private lemma evenRoots_eq_image :
    evenRoots = S_even.image (fun x => mkEven x.1 x.2) := by
  ext v
  simp only [evenRoots, roots, cube, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    Finset.mem_image, S_even, Finset.mem_product, pairSet, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hbnd, _, _, hsq⟩, hEven⟩
    have hval : ∀ k : Fin 8, v k = 0 ∨ v k = 2 ∨ v k = -2 := by
      intro k
      obtain ⟨hl, hu⟩ := hbnd k
      obtain ⟨m, hm⟩ := hEven k
      omega
    let supp : Finset (Fin 8) := Finset.univ.filter fun k => v k ≠ 0
    have hsq_supp : ∑ k : Fin 8, v k ^ 2 = supp.card * 4 := by
      have h1 : ∑ k : Fin 8, v k ^ 2 = ∑ k ∈ supp, v k ^ 2 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ supp)
        intro k _ hk
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
        simp [hk]
      rw [h1]
      have h2 : ∀ k ∈ supp, v k ^ 2 = 4 := by
        intro k hk
        have hnz : v k ≠ 0 := (Finset.mem_filter.mp hk).2
        rcases hval k with h | h | h <;> simp [h] at hnz ⊢
      rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
    have hcard : supp.card = 2 := by omega
    obtain ⟨a, b, hab, hsupp_eq⟩ := Finset.card_eq_two.mp hcard
    have ha_nz : v a ≠ 0 := by
      have : a ∈ supp := by rw [hsupp_eq]; simp
      exact (Finset.mem_filter.mp this).2
    have hb_nz : v b ≠ 0 := by
      have : b ∈ supp := by rw [hsupp_eq]; simp
      exact (Finset.mem_filter.mp this).2
    have h_other : ∀ k : Fin 8, k ≠ a → k ≠ b → v k = 0 := by
      intro k hka hkb
      by_contra hnz
      have : k ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hnz⟩
      rw [hsupp_eq] at this
      simp [hka, hkb] at this
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨((a, b), (decide (v a = 2), decide (v b = 2))), ⟨hlt, trivial⟩, ?_⟩
      funext k
      unfold mkEven
      by_cases hka : k = a
      · subst hka
        simp only [↓reduceIte]
        rcases hval k with h | h | h
        · exact absurd h ha_nz
        · simp [h]
        · simp [h]
      · by_cases hkb : k = b
        · subst hkb
          simp only [hka, ↓reduceIte]
          rcases hval k with h | h | h
          · exact absurd h hb_nz
          · simp [h]
          · simp [h]
        · simp only [hka, hkb, ↓reduceIte]
          exact (h_other k hka hkb).symm
    · refine ⟨((b, a), (decide (v b = 2), decide (v a = 2))), ⟨hgt, trivial⟩, ?_⟩
      funext k
      unfold mkEven
      by_cases hkb : k = b
      · subst hkb
        simp only [↓reduceIte]
        rcases hval k with h | h | h
        · exact absurd h hb_nz
        · simp [h]
        · simp [h]
      · by_cases hka : k = a
        · subst hka
          simp only [hkb, ↓reduceIte]
          rcases hval k with h | h | h
          · exact absurd h ha_nz
          · simp [h]
          · simp [h]
        · simp only [hkb, hka, ↓reduceIte]
          exact (h_other k hka hkb).symm
  · rintro ⟨⟨⟨i, j⟩, ⟨a, b⟩⟩, ⟨hij, -⟩, rfl⟩
    have hne : i ≠ j := ne_of_lt hij
    have hsum : ∑ k : Fin 8, mkEven (i, j) (a, b) k =
        (if a then 2 else -2) + (if b then 2 else -2) := by
      rw [sum_two_points hne]
      · unfold mkEven; simp [hne.symm]
      · intro k hki hkj; unfold mkEven; simp [hki, hkj]
    have hsq : ∑ k : Fin 8, mkEven (i, j) (a, b) k ^ 2 = 8 := by
      rw [sum_two_points hne]
      · unfold mkEven; cases a <;> cases b <;> simp [hne.symm]
      · intro k hki hkj; unfold mkEven; simp [hki, hkj]
    have hEv : ∀ k : Fin 8, Even (mkEven (i, j) (a, b) k) := by
      intro k
      unfold mkEven
      split_ifs
      · exact ⟨1, by norm_num⟩
      · exact ⟨-1, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨-1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
    refine ⟨⟨?_, Or.inl hEv, ?_, hsq⟩, hEv⟩
    · intro k
      unfold mkEven
      split_ifs <;> norm_num
    · rw [hsum]
      cases a <;> cases b <;> norm_num

private lemma evenRoots_card : evenRoots.card = 112 := by
  rw [evenRoots_eq_image, Finset.card_image_of_injOn mkEven_injOn, S_even_card]

private lemma lastNonzeroPos_mkEven {i j : Fin 8} (hij : i < j) (a b : Bool) :
    lastNonzeroPos (mkEven (i, j) (a, b)) ↔ b = true := by
  have hne : j ≠ i := ne_of_gt hij
  constructor
  · rintro ⟨m, hpos, hzero⟩
    by_contra hb
    have hbf : b = false := by cases b <;> simp at hb ⊢
    subst hbf
    rcases lt_trichotomy m j with hlt | rfl | hgt
    · have := hzero j hlt
      unfold mkEven at this
      simp [hne] at this
    · unfold mkEven at hpos
      simp [hne] at hpos
    · have hmi : m ≠ i := ne_of_gt (lt_trans hij hgt)
      have hmj : m ≠ j := ne_of_gt hgt
      unfold mkEven at hpos
      simp [hmi, hmj] at hpos
  · rintro rfl
    refine ⟨j, ?_, ?_⟩
    · unfold mkEven; simp [hne]
    · intro k hkj
      have hki : k ≠ i := ne_of_gt (lt_trans hij hkj)
      have hkj' : k ≠ j := ne_of_gt hkj
      unfold mkEven; simp [hki, hkj']

private lemma sum_evenRoots_pos (k : Fin 8) :
    ∑ v ∈ evenRoots.filter lastNonzeroPos, v k = 4 * (k : ℤ) := by
  rw [evenRoots_eq_image, Finset.filter_image, Finset.sum_image]
  · have hfilt : S_even.filter (fun x => lastNonzeroPos (mkEven x.1 x.2)) =
        pairSet ×ˢ ({(false, true), (true, true)} : Finset (Bool × Bool)) := by
      ext ⟨p, ⟨a, b⟩⟩
      simp only [S_even, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_true]
      constructor
      · rintro ⟨hp, hpos⟩
        have hij : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        have hb : b = true := (lastNonzeroPos_mkEven hij a b).mp hpos
        refine ⟨hp, ?_⟩
        cases a <;> simp [hb]
      · rintro ⟨hp, h⟩
        have hij : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        refine ⟨hp, (lastNonzeroPos_mkEven hij a b).mpr ?_⟩
        rcases h with ⟨_, hb⟩ | ⟨_, hb⟩ <;> exact hb
    rw [hfilt, Finset.sum_product]
    have hpair : ∀ p ∈ pairSet,
        ∑ s ∈ ({(false, true), (true, true)} : Finset (Bool × Bool)), mkEven p s k =
          if k = p.2 then 4 else 0 := by
      intro p hp
      have hij : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      rw [Finset.sum_pair (by decide)]
      unfold mkEven
      by_cases h1 : k = p.1
      · subst h1; simp [ne_of_lt hij]
      · by_cases h2 : k = p.2
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [Finset.sum_congr rfl hpair]
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
    have hcard : (pairSet.filter fun p => k = p.2).card = (k : ℕ) := by
      have hbij : pairSet.filter (fun p => k = p.2) =
          (Finset.Iio k).image (fun i => (i, k)) := by
        ext ⟨i, j⟩
        simp only [pairSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_Iio, Prod.mk.injEq]
        constructor
        · rintro ⟨hij, rfl⟩; exact ⟨i, hij, rfl, rfl⟩
        · rintro ⟨i', hi', rfl, rfl⟩; exact ⟨hi', rfl⟩
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Fin.card_Iio]
    rw [hcard]
    simp [mul_comm]
  · intro x hx y hy heq
    exact mkEven_injOn (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 heq

private def mkOdd (f : Fin 8 → Bool) : Fin 8 → ℤ :=
  fun i => if f i then 1 else -1

private def B_odd : Finset (Fin 8 → Bool) :=
  Finset.univ.filter fun f => (∑ i : Fin 8, mkOdd f i) % 4 = 0

private lemma mkOdd_injective : Function.Injective mkOdd := by
  intro f g h
  funext i
  have hi := congrFun h i
  unfold mkOdd at hi
  cases hf : f i <;> cases hg : g i <;> simp [hf, hg] at hi ⊢

private lemma oddRoots_eq_image : oddRoots = B_odd.image mkOdd := by
  ext v
  simp only [oddRoots, roots, cube, B_odd, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hbnd, _, hmod, _⟩, hOdd⟩
    have hval : ∀ k : Fin 8, v k = 1 ∨ v k = -1 := by
      intro k
      obtain ⟨hl, hu⟩ := hbnd k
      obtain ⟨m, hm⟩ := hOdd k
      omega
    let f : Fin 8 → Bool := fun k => decide (v k = 1)
    have hfv : mkOdd f = v := by
      funext k
      unfold mkOdd
      rcases hval k with h | h <;> simp [f, h]
    refine ⟨f, ?_, hfv⟩
    simpa [hfv] using hmod
  · rintro ⟨f, hmod, rfl⟩
    have hOd : ∀ k : Fin 8, Odd (mkOdd f k) := by
      intro k
      unfold mkOdd
      cases f k
      · exact ⟨-1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
    have hsq : ∑ k : Fin 8, mkOdd f k ^ 2 = 8 := by
      have h1 : ∀ k : Fin 8, mkOdd f k ^ 2 = 1 := by
        intro k; unfold mkOdd; cases f k <;> norm_num
      simp [h1]
    refine ⟨⟨?_, Or.inr hOd, hmod, hsq⟩, hOd⟩
    intro k
    unfold mkOdd
    cases f k <;> norm_num

private lemma sum_pm1_mod2 {m : ℕ} (g : Fin m → Bool) :
    (∑ i : Fin m, (if g i then (1 : ℤ) else -1)) % 2 = (m : ℤ) % 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun i => g i.castSucc)
    cases g (Fin.last m) <;> push_cast <;> omega

private lemma B_odd_card : B_odd.card = 128 := by
  let ext7 : (Fin 7 → Bool) → (Fin 8 → Bool) := fun g =>
    Fin.snoc g (decide ((∑ i : Fin 7, if g i then (1 : ℤ) else -1) % 4 = 3))
  have hext_inj : Function.Injective ext7 := by
    intro g₁ g₂ h
    funext i
    have hi := congrFun h i.castSucc
    simpa [ext7] using hi
  have hB_eq : B_odd = Finset.univ.image ext7 := by
    ext f
    simp only [B_odd, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hmod
      refine ⟨Fin.init f, ?_⟩
      set S : ℤ := ∑ i : Fin 7, if f i.castSucc then (1 : ℤ) else -1
      have hsum : ∑ i : Fin 8, mkOdd f i = S + (if f (Fin.last 7) then 1 else -1) := by
        rw [Fin.sum_univ_castSucc]
        rfl
      rw [hsum] at hmod
      have hpar : S % 2 = (7 : ℤ) % 2 := sum_pm1_mod2 (fun i : Fin 7 => f i.castSucc)
      have hlast : decide (S % 4 = 3) = f (Fin.last 7) := by
        cases hf7 : f (Fin.last 7)
        · simp only [hf7, Bool.false_eq_true, ↓reduceIte] at hmod
          simp only [decide_eq_false_iff_not]
          omega
        · simp only [hf7, ↓reduceIte] at hmod
          simp only [decide_eq_true_eq]
          omega
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp only [ext7, Fin.snoc_last]
        exact hlast
      · intro j; simp [ext7, Fin.init]
    · rintro ⟨g, rfl⟩
      rw [Fin.sum_univ_castSucc]
      set S : ℤ := ∑ i : Fin 7, if g i then (1 : ℤ) else -1
      have hpar : S % 2 = (7 : ℤ) % 2 := sum_pm1_mod2 g
      have h1 : ∀ i : Fin 7, mkOdd (ext7 g) i.castSucc = if g i then 1 else -1 := by
        intro i; simp [mkOdd, ext7]
      simp only [h1]
      have h2 : mkOdd (ext7 g) (Fin.last 7) = if decide (S % 4 = 3) then 1 else -1 := by
        unfold mkOdd
        have heq : ext7 g (Fin.last 7) = decide (S % 4 = 3) := Fin.snoc_last _ _
        rw [heq]
      rw [h2]
      change (S + if decide (S % 4 = 3) then 1 else -1) % 4 = 0
      by_cases h3 : S % 4 = 3
      · simp [h3]; omega
      · simp [h3]; omega
  rw [hB_eq, Finset.card_image_of_injective _ hext_inj, Finset.card_univ, Fintype.card_fun]
  norm_num

private lemma oddRoots_card : oddRoots.card = 128 := by
  rw [oddRoots_eq_image, Finset.card_image_of_injective _ mkOdd_injective, B_odd_card]

private lemma lastNonzeroPos_mkOdd (f : Fin 8 → Bool) :
    lastNonzeroPos (mkOdd f) ↔ f 7 = true := by
  constructor
  · rintro ⟨m, hpos, hzero⟩
    by_cases hm : m = 7
    · subst hm
      unfold mkOdd at hpos
      cases hf : f 7 <;> simp [hf] at hpos ⊢
    · have hlt : m < 7 := lt_of_le_of_ne (Fin.le_last m) hm
      have h0 := hzero 7 hlt
      unfold mkOdd at h0
      cases hf : f 7 <;> simp [hf] at h0
  · intro hf7
    refine ⟨7, ?_, ?_⟩
    · unfold mkOdd; simp [hf7]
    · intro j hj; exact absurd hj (not_lt_of_ge (Fin.le_last j))

private def B_odd_pos : Finset (Fin 8 → Bool) :=
  B_odd.filter fun f => f 7 = true

private lemma B_odd_pos_card : B_odd_pos.card = 64 := by
  let ext6 : (Fin 6 → Bool) → (Fin 8 → Bool) := fun h =>
    Fin.snoc (Fin.snoc h (decide ((∑ i : Fin 6, if h i then (1 : ℤ) else -1) % 4 = 2))) true
  have hext_inj : Function.Injective ext6 := by
    intro h₁ h₂ heq
    funext i
    have hi := congrFun heq i.castSucc.castSucc
    simpa [ext6] using hi
  have hBp_eq : B_odd_pos = Finset.univ.image ext6 := by
    ext f
    simp only [B_odd_pos, B_odd, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hmod, hf7⟩
      refine ⟨fun i : Fin 6 => f i.castSucc.castSucc, ?_⟩
      have hf7' : f (Fin.last 7) = true := hf7
      set S : ℤ := ∑ i : Fin 6, if f i.castSucc.castSucc then (1 : ℤ) else -1
      have hsum : ∑ i : Fin 8, mkOdd f i = S + (if f (Fin.last 6).castSucc then 1 else -1) + 1 := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have h7 : mkOdd f (Fin.last 7) = 1 := by
          show (if f (Fin.last 7) then (1 : ℤ) else -1) = 1
          rw [hf7']
          rfl
        rw [h7]
        rfl
      rw [hsum] at hmod
      have hpar : S % 2 = (6 : ℤ) % 2 := sum_pm1_mod2 (fun i : Fin 6 => f i.castSucc.castSucc)
      have hb6 : decide (S % 4 = 2) = f (Fin.last 6).castSucc := by
        cases hf6 : f (Fin.last 6).castSucc
        · simp only [hf6, Bool.false_eq_true, ↓reduceIte] at hmod
          simp only [decide_eq_false_iff_not]
          omega
        · simp only [hf6, ↓reduceIte] at hmod
          simp only [decide_eq_true_eq]
          omega
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp only [ext6, Fin.snoc_last]; exact hf7'.symm
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp only [ext6, Fin.snoc_castSucc, Fin.snoc_last]; exact hb6
        · intro k; simp [ext6]
    · rintro ⟨h, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        set S : ℤ := ∑ i : Fin 6, if h i then (1 : ℤ) else -1
        have hpar : S % 2 = (6 : ℤ) % 2 := sum_pm1_mod2 h
        have h1 : ∀ i : Fin 6, mkOdd (ext6 h) i.castSucc.castSucc = if h i then 1 else -1 := by
          intro i; simp [mkOdd, ext6]
        have h2 : mkOdd (ext6 h) (Fin.last 6).castSucc =
            if decide (S % 4 = 2) then 1 else -1 := by
          unfold mkOdd
          have heq : ext6 h (Fin.last 6).castSucc = decide (S % 4 = 2) := by
            dsimp only [ext6]
            rw [Fin.snoc_castSucc, Fin.snoc_last]
          rw [heq]
        have h3 : mkOdd (ext6 h) (Fin.last 7) = 1 := by
          unfold mkOdd
          have heq : ext6 h (Fin.last 7) = true := Fin.snoc_last _ _
          rw [heq]
          rfl
        simp only [h1, h2, h3]
        change (S + (if decide (S % 4 = 2) then 1 else -1) + 1) % 4 = 0
        by_cases hc : S % 4 = 2
        · simp [hc]; omega
        · simp [hc]; omega
      · exact Fin.snoc_last _ _
  rw [hBp_eq, Finset.card_image_of_injective _ hext_inj, Finset.card_univ, Fintype.card_fun]
  norm_num

private lemma sum_oddRoots_pos (k : Fin 8) :
    ∑ v ∈ oddRoots.filter lastNonzeroPos, v k = if k = 7 then 64 else 0 := by
  rw [oddRoots_eq_image, Finset.filter_image, Finset.sum_image]
  · have hfilt : B_odd.filter (fun f => lastNonzeroPos (mkOdd f)) = B_odd_pos := by
      ext f
      simp [B_odd_pos, lastNonzeroPos_mkOdd]
    rw [hfilt]
    by_cases hk : k = 7
    · subst hk
      have hconst : ∀ f ∈ B_odd_pos, mkOdd f 7 = 1 := by
        intro f hf
        have hf7 : f 7 = true := (Finset.mem_filter.mp hf).2
        simp [mkOdd, hf7]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, B_odd_pos_card]
      simp
    · simp only [hk, ↓reduceIte]
      let other : Fin 8 := if k = 0 then 1 else 0
      have hne_ko : other ≠ k := by
        unfold other
        split_ifs with h0
        · subst h0; decide
        · exact Ne.symm h0
      have hne_o7 : other ≠ 7 := by
        unfold other
        split_ifs <;> decide
      let flip : (Fin 8 → Bool) → (Fin 8 → Bool) := fun f i =>
        if i = k ∨ i = other then !(f i) else f i
      have hflip_inv : ∀ f, flip (flip f) = f := by
        intro f; funext i; unfold flip; split_ifs <;> simp
      have hflip_mem : ∀ f ∈ B_odd_pos, flip f ∈ B_odd_pos := by
        intro f hf
        simp only [B_odd_pos, B_odd, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        refine ⟨?_, ?_⟩
        · have hdiff : ∑ i : Fin 8, mkOdd (flip f) i - ∑ i : Fin 8, mkOdd f i =
              (mkOdd (flip f) k - mkOdd f k) + (mkOdd (flip f) other - mkOdd f other) := by
            rw [← Finset.sum_sub_distrib]
            apply sum_two_points hne_ko.symm
            intro i hik hio
            simp [mkOdd, flip, hik, hio]
          have hdk : mkOdd (flip f) k - mkOdd f k = 2 ∨ mkOdd (flip f) k - mkOdd f k = -2 := by
            unfold mkOdd flip; simp; cases f k <;> norm_num
          have hdo : mkOdd (flip f) other - mkOdd f other = 2 ∨
              mkOdd (flip f) other - mkOdd f other = -2 := by
            unfold mkOdd flip; simp; cases f other <;> norm_num
          rcases hdk with h1 | h1 <;> rcases hdo with h2 | h2 <;> omega
        · simp [flip, Ne.symm hk, Ne.symm hne_o7, hf.2]
      have hneg : ∀ f, mkOdd (flip f) k = - mkOdd f k := by
        intro f; unfold mkOdd flip; simp; cases f k <;> norm_num
      have hsum_eq : ∑ f ∈ B_odd_pos, mkOdd f k = ∑ f ∈ B_odd_pos, mkOdd (flip f) k := by
        refine Finset.sum_bij (fun f _ => flip f) hflip_mem ?_ ?_ (fun f _ => by rw [hflip_inv f])
        · intro f₁ _ f₂ _ h
          have := congrArg flip h
          simpa [hflip_inv] using this
        · intro f hf
          exact ⟨flip f, hflip_mem f hf, hflip_inv f⟩
      have hsum_neg : ∑ f ∈ B_odd_pos, mkOdd (flip f) k = - ∑ f ∈ B_odd_pos, mkOdd f k := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun f _ => hneg f
      omega
  · intro x _ y _ h; exact mkOdd_injective h

private theorem w_main : roots.card = 240 ∧
    ∑ v ∈ roots.filter lastNonzeroPos, v = fun i => 4 * ![0, 1, 2, 3, 4, 5, 6, 23] i := by
  constructor
  · rw [roots_eq_union, Finset.card_union_of_disjoint roots_disjoint, evenRoots_card, oddRoots_card]
  · funext k
    rw [Finset.sum_apply, roots_eq_union, Finset.filter_union,
      Finset.sum_union (Finset.disjoint_filter_filter roots_disjoint),
      sum_evenRoots_pos k, sum_oddRoots_pos k]
    fin_cases k <;> decide

end OMA.S_mo_296411

theorem OMA.solution : type_of% @OMA.S_mo_296411.main := OMA.S_mo_296411.w_main
