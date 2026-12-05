import OMAStatements.S_oeis_a036496

open OMA.S_oeis_a036496

namespace OEIS_A036496_Proof

open scoped BigOperators

/-! ### Part 1: Universal perimeter lower bound `2 * (Ly + Lx + Lz) ≤ perimeter S` -/

private def Lx (S : Finset (ℤ × ℤ)) : ℕ := (S.image Prod.fst).card
private def Ly (S : Finset (ℤ × ℤ)) : ℕ := (S.image Prod.snd).card
private def Lz (S : Finset (ℤ × ℤ)) : ℕ := (S.image fun p => p.1 + p.2).card

private lemma perimeter_eq_sum_dirs (S : Finset (ℤ × ℤ)) :
    perimeter S = ∑ d ∈ hexDirs, (S.filter fun p => p + d ∉ S).card := by
  unfold perimeter
  rw [Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.card_filter]

private lemma hexDirs_sum (f : ℤ × ℤ → ℕ) :
    ∑ d ∈ hexDirs, f d =
      f (1, 0) + f (0, 1) + f (-1, 1) + f (-1, 0) + f (0, -1) + f (1, -1) := by
  unfold hexDirs
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  omega

private lemma boundary_ge_proj (S : Finset (ℤ × ℤ)) (d : ℤ × ℤ)
    (proj val : ℤ × ℤ → ℤ)
    (hproj : ∀ p, proj (p + d) = proj p)
    (hval : ∀ p, val p < val (p + d)) :
    (S.image proj).card ≤ (S.filter fun p => p + d ∉ S).card := by
  have hex : ∀ c ∈ S.image proj, ∃ p ∈ S.filter (fun p => p + d ∉ S), proj p = c := by
    intro c hc
    have hne : (S.filter fun p => proj p = c).Nonempty := by
      rcases Finset.mem_image.mp hc with ⟨p, hp, rfl⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    obtain ⟨p, hp_mem, hp_max⟩ := Finset.exists_max_image (S.filter fun p => proj p = c) val hne
    rcases Finset.mem_filter.mp hp_mem with ⟨hpS, hpc⟩
    refine ⟨p, Finset.mem_filter.mpr ⟨hpS, fun hpd => ?_⟩, hpc⟩
    have hmem' : p + d ∈ S.filter fun q => proj q = c :=
      Finset.mem_filter.mpr ⟨hpd, by rw [hproj, hpc]⟩
    have hle := hp_max (p + d) hmem'
    linarith [hval p]
  choose f hf_mem hf_proj using hex
  refine Finset.card_le_card_of_injOn (fun c => if hc : c ∈ S.image proj then f c hc else (0, 0))
    (fun c hc => by
      have hc' : c ∈ S.image proj := Finset.mem_coe.mp hc
      simp only [hc', ↓reduceDIte, Finset.mem_coe]
      exact hf_mem c hc') ?_
  intro c₁ hc₁ c₂ hc₂ heq
  have hc₁' : c₁ ∈ S.image proj := Finset.mem_coe.mp hc₁
  have hc₂' : c₂ ∈ S.image proj := Finset.mem_coe.mp hc₂
  simp only [hc₁', hc₂', ↓reduceDIte] at heq
  have h1 := hf_proj c₁ hc₁'
  have h2 := hf_proj c₂ hc₂'
  rw [heq] at h1
  exact h1.symm.trans h2

private lemma perimeter_ge_two_lines (S : Finset (ℤ × ℤ)) :
    2 * (Ly S + Lx S + Lz S) ≤ perimeter S := by
  rw [perimeter_eq_sum_dirs, hexDirs_sum]
  have h1 : Ly S ≤ (S.filter fun p => p + (1, 0) ∉ S).card :=
    boundary_ge_proj S (1, 0) Prod.snd Prod.fst (fun p => by simp) (fun p => by simp)
  have h2 : Ly S ≤ (S.filter fun p => p + (-1, 0) ∉ S).card :=
    boundary_ge_proj S (-1, 0) Prod.snd (fun p => -p.1) (fun p => by simp) (fun p => by simp)
  have h3 : Lx S ≤ (S.filter fun p => p + (0, 1) ∉ S).card :=
    boundary_ge_proj S (0, 1) Prod.fst Prod.snd (fun p => by simp) (fun p => by simp)
  have h4 : Lx S ≤ (S.filter fun p => p + (0, -1) ∉ S).card :=
    boundary_ge_proj S (0, -1) Prod.fst (fun p => -p.2) (fun p => by simp) (fun p => by simp)
  have h5 : Lz S ≤ (S.filter fun p => p + (-1, 1) ∉ S).card :=
    boundary_ge_proj S (-1, 1) (fun p => p.1 + p.2) Prod.snd
      (fun p => by simp; first | done | omega) (fun p => by simp)
  have h6 : Lz S ≤ (S.filter fun p => p + (1, -1) ∉ S).card :=
    boundary_ge_proj S (1, -1) (fun p => p.1 + p.2) (fun p => -p.2)
      (fun p => by simp; first | done | omega) (fun p => by simp)
  omega

/-! ### Part 2: Universal hook isoperimetric inequality `12 * S.card ≤ (Ly + Lx + Lz)^2 + 3` -/

private lemma hook_sum_tail (A B m : ℕ) (hm : m ≤ min A B) :
    ∑ k ∈ Finset.Ico m (min A B), (A + B - 1 - 2 * k) =
    A * B - m * (A + B - m) := by
  have hsum_range : ∀ t ≤ min A B,
      ∑ k ∈ Finset.range t, (A + B - 1 - 2 * k) = t * (A + B - t) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have h1 : 2 * t + 1 ≤ A + B := by omega
      have h2 : t ≤ A + B := by omega
      have h3 : t + 1 ≤ A + B := by omega
      have hZ : ((t * (A + B - t) + (A + B - 1 - 2 * t) : ℕ) : ℤ) =
          (((t + 1) * (A + B - (t + 1)) : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_sub h2, Nat.cast_sub (by omega : 2 * t ≤ A + B - 1),
          Nat.cast_sub (by omega : 1 ≤ A + B), Nat.cast_sub h3]
        push_cast
        ring
      exact_mod_cast hZ
  have hfull : ∑ k ∈ Finset.range (min A B), (A + B - 1 - 2 * k) = A * B := by
    rw [hsum_range (min A B) le_rfl]
    by_cases hAB : A ≤ B
    · rw [min_eq_left hAB, show A + B - A = B by omega]
    · rw [min_eq_right (le_of_not_ge hAB), show A + B - B = A by omega, mul_comm]
  have hsplit : ∑ k ∈ Finset.range (min A B), (A + B - 1 - 2 * k) =
      ∑ k ∈ Finset.range m, (A + B - 1 - 2 * k) +
      ∑ k ∈ Finset.Ico m (min A B), (A + B - 1 - 2 * k) := by
    rw [← Finset.sum_union]
    · congr 1
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
  rw [hfull, hsum_range m hm] at hsplit
  omega

private lemma hook_sum_bound (A B C : ℕ) :
    12 * (∑ k ∈ Finset.range (min A B), min (A + B - 1 - 2 * k) C) ≤
    (A + B + C) ^ 2 + 3 := by
  have hfor_m : ∀ m ≤ min A B,
      ∑ k ∈ Finset.range (min A B), min (A + B - 1 - 2 * k) C ≤
      m * C + (A * B - m * (A + B - m)) := by
    intro m hm
    have hsplit : ∑ k ∈ Finset.range (min A B), min (A + B - 1 - 2 * k) C =
        ∑ k ∈ Finset.range m, min (A + B - 1 - 2 * k) C +
        ∑ k ∈ Finset.Ico m (min A B), min (A + B - 1 - 2 * k) C := by
      rw [← Finset.sum_union]
      · congr 1; ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
    rw [hsplit]
    have h1 : ∑ k ∈ Finset.range m, min (A + B - 1 - 2 * k) C ≤ m * C := by
      calc
        ∑ k ∈ Finset.range m, min (A + B - 1 - 2 * k) C ≤ ∑ _k ∈ Finset.range m, C :=
          Finset.sum_le_sum fun _ _ => min_le_right _ _
        _ = m * C := by simp
    have h2 : ∑ k ∈ Finset.Ico m (min A B), min (A + B - 1 - 2 * k) C ≤
        A * B - m * (A + B - m) := by
      rw [← hook_sum_tail A B m hm]
      exact Finset.sum_le_sum fun _ _ => min_le_left _ _
    omega
  by_cases h1 : A + B ≤ C
  · have h := hfor_m 0 (Nat.zero_le _)
    simp only [zero_mul, Nat.sub_zero, zero_add] at h
    have hZ : (12 : ℤ) * ((A : ℤ) * B) ≤ ((A : ℤ) + B + C) ^ 2 + 3 := by
      have : (A : ℤ) + B ≤ C := by exact_mod_cast h1
      nlinarith [sq_nonneg ((A : ℤ) - B)]
    have hN : 12 * (A * B) ≤ (A + B + C) ^ 2 + 3 := by exact_mod_cast hZ
    omega
  · by_cases h2 : 2 * min A B ≤ A + B - C
    · have h := hfor_m (min A B) le_rfl
      have hABm : min A B * (A + B - min A B) = A * B := by
        by_cases hle : A ≤ B
        · rw [min_eq_left hle, show A + B - A = B by omega]
        · rw [min_eq_right (le_of_not_ge hle), show A + B - B = A by omega, mul_comm]
      rw [hABm, Nat.sub_self, add_zero] at h
      have hZ : (12 : ℤ) * ((min A B : ℕ) * C : ℤ) ≤ ((A : ℤ) + B + C) ^ 2 + 3 := by
        by_cases hle : A ≤ B
        · rw [min_eq_left hle] at h2 ⊢
          have : (2 : ℤ) * A ≤ A + B - C := by omega
          nlinarith [sq_nonneg ((A : ℤ) - C)]
        · rw [min_eq_right (le_of_not_ge hle)] at h2 ⊢
          have : (2 : ℤ) * B ≤ A + B - C := by omega
          nlinarith [sq_nonneg ((B : ℤ) - C)]
      have hN : 12 * (min A B * C) ≤ (A + B + C) ^ 2 + 3 := by exact_mod_cast hZ
      omega
    · let m := (A + B - C) / 2
      have hm_le : m ≤ min A B := by omega
      have h := hfor_m m hm_le
      have hm_le_AB : m * (A + B - m) ≤ A * B := by
        have hleA : m ≤ A := le_trans hm_le (min_le_left _ _)
        have hleB : m ≤ B := le_trans hm_le (min_le_right _ _)
        have hZ : (m : ℤ) * ((A : ℤ) + B - m) ≤ (A : ℤ) * B := by
          nlinarith [mul_nonneg (show (0 : ℤ) ≤ A - m by omega) (show (0 : ℤ) ≤ B - m by omega)]
        have hZ' : ((m * (A + B - m) : ℕ) : ℤ) ≤ ((A * B : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega : m ≤ A + B), Nat.cast_add, Nat.cast_mul]
          exact hZ
        exact_mod_cast hZ'
      have hZ : (12 : ℤ) * ((m : ℤ) * C + (A * B - m * (A + B - m))) ≤ ((A : ℤ) + B + C) ^ 2 + 3 := by
        set d : ℤ := ((A : ℤ) + B - C) - 2 * m
        have hd : d = 0 ∨ d = 1 := by
          have : (A + B - C) % 2 = 0 ∨ (A + B - C) % 2 = 1 := by omega
          omega
        have hd_sq : d ^ 2 ≤ 1 := by rcases hd with h | h <;> rw [h] <;> norm_num
        have h2m : (2 : ℤ) * m = (A : ℤ) + B - C - d := by omega
        nlinarith [sq_nonneg ((A : ℤ) - B), sq_nonneg ((B : ℤ) - C), sq_nonneg ((C : ℤ) - A)]
      have hN : 12 * (m * C + (A * B - m * (A + B - m))) ≤ (A + B + C) ^ 2 + 3 := by
        have hcast : ((m * C + (A * B - m * (A + B - m)) : ℕ) : ℤ) =
            (m : ℤ) * C + ((A : ℤ) * B - (m : ℤ) * ((A : ℤ) + B - m)) := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hm_le_AB, Nat.cast_mul, Nat.cast_mul,
            Nat.cast_sub (by omega : m ≤ A + B), Nat.cast_add]
        have hZ' : ((12 * (m * C + (A * B - m * (A + B - m))) : ℕ) : ℤ) ≤ (((A + B + C) ^ 2 + 3 : ℕ) : ℤ) := by
          rw [Nat.cast_mul, hcast]
          push_cast
          linarith
        exact_mod_cast hZ'
      omega

private lemma isoperimetric_lower (S : Finset (ℤ × ℤ)) :
    12 * S.card ≤ (Ly S + Lx S + Lz S) ^ 2 + 3 := by
  let X := S.image Prod.fst
  let Y := S.image Prod.snd
  let Z := S.image fun p => p.1 + p.2
  let A := X.card
  let B := Y.card
  let C := Z.card
  have hgoal : Ly S + Lx S + Lz S = A + B + C := by
    unfold Lx Ly Lz; dsimp only [A, B, C, X, Y, Z]; omega
  rw [hgoal]
  by_cases hS : S = ∅
  · subst hS; simp
  let eX : Fin A ≃o X := X.orderIsoOfFin rfl
  let eY : Fin B ≃o Y := Y.orderIsoOfFin rfl
  let ix (p : ℤ × ℤ) : ℕ :=
    if h : p.1 ∈ X then (eX.symm ⟨p.1, h⟩).val else 0
  let iy (p : ℤ × ℤ) : ℕ :=
    if h : p.2 ∈ Y then (eY.symm ⟨p.2, h⟩).val else 0
  have hix_lt : ∀ p ∈ S, ix p < A := fun p hp => by
    have hx : p.1 ∈ X := Finset.mem_image_of_mem Prod.fst hp
    simp only [ix, hx, ↓reduceDIte]
    exact (eX.symm ⟨p.1, hx⟩).isLt
  have hiy_lt : ∀ p ∈ S, iy p < B := fun p hp => by
    have hy : p.2 ∈ Y := Finset.mem_image_of_mem Prod.snd hp
    simp only [iy, hy, ↓reduceDIte]
    exact (eY.symm ⟨p.2, hy⟩).isLt
  have hix_mono : ∀ p ∈ S, ∀ q ∈ S, ix p < ix q → p.1 < q.1 := by
    intro p hp q hq hlt
    have hpx : p.1 ∈ X := Finset.mem_image_of_mem Prod.fst hp
    have hqx : q.1 ∈ X := Finset.mem_image_of_mem Prod.fst hq
    simp only [ix, hpx, hqx, ↓reduceDIte] at hlt
    have h1 : eX.symm ⟨p.1, hpx⟩ < eX.symm ⟨q.1, hqx⟩ := hlt
    have h2 : (⟨p.1, hpx⟩ : X) < ⟨q.1, hqx⟩ := (eX.symm.lt_iff_lt).mp h1
    exact h2
  have hiy_mono : ∀ p ∈ S, ∀ q ∈ S, iy p < iy q → p.2 < q.2 := by
    intro p hp q hq hlt
    have hpy : p.2 ∈ Y := Finset.mem_image_of_mem Prod.snd hp
    have hqy : q.2 ∈ Y := Finset.mem_image_of_mem Prod.snd hq
    simp only [iy, hpy, hqy, ↓reduceDIte] at hlt
    have h1 : eY.symm ⟨p.2, hpy⟩ < eY.symm ⟨q.2, hqy⟩ := hlt
    have h2 : (⟨p.2, hpy⟩ : Y) < ⟨q.2, hqy⟩ := (eY.symm.lt_iff_lt).mp h1
    exact h2
  have hix_inj : ∀ p ∈ S, ∀ q ∈ S, ix p = ix q → p.1 = q.1 := by
    intro p hp q hq heq
    have hpx : p.1 ∈ X := Finset.mem_image_of_mem Prod.fst hp
    have hqx : q.1 ∈ X := Finset.mem_image_of_mem Prod.fst hq
    simp only [ix, hpx, hqx, ↓reduceDIte] at heq
    have h1 : eX.symm ⟨p.1, hpx⟩ = eX.symm ⟨q.1, hqx⟩ := Fin.ext heq
    exact congrArg Subtype.val (eX.symm.injective h1)
  have hiy_inj : ∀ p ∈ S, ∀ q ∈ S, iy p = iy q → p.2 = q.2 := by
    intro p hp q hq heq
    have hpy : p.2 ∈ Y := Finset.mem_image_of_mem Prod.snd hp
    have hqy : q.2 ∈ Y := Finset.mem_image_of_mem Prod.snd hq
    simp only [iy, hpy, hqy, ↓reduceDIte] at heq
    have h1 : eY.symm ⟨p.2, hpy⟩ = eY.symm ⟨q.2, hqy⟩ := Fin.ext heq
    exact congrArg Subtype.val (eY.symm.injective h1)
  let hIdx (p : ℤ × ℤ) : ℕ := min (ix p) (B - 1 - iy p)
  have hScard : S.card = ∑ k ∈ Finset.range (min A B), (S.filter fun p => hIdx p = k).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hp
        have h1 := hix_lt p hp
        have h2 := hiy_lt p hp
        exact ⟨hIdx p, by simp only [hIdx]; omega, hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  have hHook_le : ∀ k ∈ Finset.range (min A B),
      (S.filter fun p => hIdx p = k).card ≤ min (A + B - 1 - 2 * k) C := by
    intro k hk
    rw [Finset.mem_range] at hk
    refine le_min ?_ ?_
    · let H := S.filter fun p => hIdx p = k
      let H1 := H.filter fun p => ix p = k
      let H2 := H.filter fun p => ix p ≠ k
      have hHsplit : H.card = H1.card + H2.card := by
        simpa [H1, H2] using (Finset.card_filter_add_card_filter_not (s := H) (p := fun p => ix p = k)).symm
      have hH1 : H1.card ≤ B - k := by
        have hsub : H1.image iy ⊆ Finset.range (B - k) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
          have hpH := (Finset.mem_filter.mp hp).1
          have hpS := (Finset.mem_filter.mp hpH).1
          have hidx := (Finset.mem_filter.mp hpH).2
          have hylt := hiy_lt p hpS
          simp only [hIdx] at hidx
          rw [Finset.mem_range]
          omega
        have hinj : Set.InjOn iy (H1 : Set (ℤ × ℤ)) := by
          intro p hp q hq heq
          have hpS := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
          have hqS := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
          have hpx := (Finset.mem_filter.mp hp).2
          have hqx := (Finset.mem_filter.mp hq).2
          exact Prod.ext (hix_inj p hpS q hqS (hpx.trans hqx.symm)) (hiy_inj p hpS q hqS heq)
        calc
          H1.card = (H1.image iy).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range (B - k)).card := Finset.card_le_card hsub
          _ = B - k := Finset.card_range _
      have hH2 : H2.card ≤ A - 1 - k := by
        have hsub : H2.image ix ⊆ Finset.Ico (k + 1) A := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
          have hpH := (Finset.mem_filter.mp hp).1
          have hpS := (Finset.mem_filter.mp hpH).1
          have hidx := (Finset.mem_filter.mp hpH).2
          have hne := (Finset.mem_filter.mp hp).2
          have hxlt := hix_lt p hpS
          simp only [hIdx] at hidx
          rw [Finset.mem_Ico]
          omega
        have hinj : Set.InjOn ix (H2 : Set (ℤ × ℤ)) := by
          intro p hp q hq heq
          have hpH := (Finset.mem_filter.mp hp).1
          have hqH := (Finset.mem_filter.mp hq).1
          have hpS := (Finset.mem_filter.mp hpH).1
          have hqS := (Finset.mem_filter.mp hqH).1
          have hidxp := (Finset.mem_filter.mp hpH).2
          have hidxq := (Finset.mem_filter.mp hqH).2
          have hnep := (Finset.mem_filter.mp hp).2
          have hneq := (Finset.mem_filter.mp hq).2
          have hyltp := hiy_lt p hpS
          have hyltq := hiy_lt q hqS
          simp only [hIdx] at hidxp hidxq
          have hiypq : iy p = iy q := by omega
          exact Prod.ext (hix_inj p hpS q hqS heq) (hiy_inj p hpS q hqS hiypq)
        calc
          H2.card = (H2.image ix).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.Ico (k + 1) A).card := Finset.card_le_card hsub
          _ = A - (k + 1) := Nat.card_Ico _ _
          _ = A - 1 - k := by omega
      change H.card ≤ A + B - 1 - 2 * k
      omega
    · let H := S.filter fun p => hIdx p = k
      have hinj : Set.InjOn (fun p : ℤ × ℤ => p.1 + p.2) (H : Set (ℤ × ℤ)) := by
        intro p hp q hq heq
        have hpS := (Finset.mem_filter.mp hp).1
        have hqS := (Finset.mem_filter.mp hq).1
        have hidxp := (Finset.mem_filter.mp hp).2
        have hidxq := (Finset.mem_filter.mp hq).2
        have hyltp := hiy_lt p hpS
        have hyltq := hiy_lt q hqS
        simp only [hIdx] at hidxp hidxq
        have hle_or : (ix p ≤ ix q ∧ iy p ≤ iy q) ∨ (ix q ≤ ix p ∧ iy q ≤ iy p) := by omega
        rcases hle_or with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · have hx' : p.1 ≤ q.1 := by
            rcases lt_or_eq_of_le hx with h | h
            · exact le_of_lt (hix_mono p hpS q hqS h)
            · exact le_of_eq (hix_inj p hpS q hqS h)
          have hy' : p.2 ≤ q.2 := by
            rcases lt_or_eq_of_le hy with h | h
            · exact le_of_lt (hiy_mono p hpS q hqS h)
            · exact le_of_eq (hiy_inj p hpS q hqS h)
          have hpe : p.1 + p.2 = q.1 + q.2 := heq
          exact Prod.ext (by linarith) (by linarith)
        · have hx' : q.1 ≤ p.1 := by
            rcases lt_or_eq_of_le hx with h | h
            · exact le_of_lt (hix_mono q hqS p hpS h)
            · exact le_of_eq (hix_inj q hqS p hpS h)
          have hy' : q.2 ≤ p.2 := by
            rcases lt_or_eq_of_le hy with h | h
            · exact le_of_lt (hiy_mono q hqS p hpS h)
            · exact le_of_eq (hiy_inj q hqS p hpS h)
          have hpe : p.1 + p.2 = q.1 + q.2 := heq
          exact Prod.ext (by linarith) (by linarith)
      calc
        H.card = (H.image fun p => p.1 + p.2).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Z.card := Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
  calc
    12 * S.card = 12 * ∑ k ∈ Finset.range (min A B), (S.filter fun p => hIdx p = k).card := by
      rw [hScard]
    _ ≤ 12 * ∑ k ∈ Finset.range (min A B), min (A + B - 1 - 2 * k) C :=
      Nat.mul_le_mul_left 12 (Finset.sum_le_sum hHook_le)
    _ ≤ (A + B + C) ^ 2 + 3 := hook_sum_bound A B C

/-! ### Part 3: Spiral geometry, connectedness, perimeter = `2 * a n`, and `(a n - 1)^2 + 3 < 12 * n` -/

private def hexNorm (p : ℤ × ℤ) : ℤ := max (max |p.1| |p.2|) |p.1 + p.2|

private lemma hexNorm_le_iff {p : ℤ × ℤ} {k : ℤ} :
    hexNorm p ≤ k ↔
      -k ≤ p.1 ∧ p.1 ≤ k ∧ -k ≤ p.2 ∧ p.2 ≤ k ∧ -k ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ k := by
  simp only [hexNorm, max_le_iff, abs_le]
  tauto

private lemma hexNorm_ge_of_coord {p : ℤ × ℤ} {k : ℤ} (hk : 0 ≤ k)
    (h : p.1 = k ∨ p.1 = -k ∨ p.2 = k ∨ p.2 = -k ∨ p.1 + p.2 = k ∨ p.1 + p.2 = -k) :
    k ≤ hexNorm p := by
  unfold hexNorm
  rcases h with h | h | h | h | h | h
  · exact le_trans (by rw [h, abs_of_nonneg hk]) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (by rw [h, abs_neg, abs_of_nonneg hk]) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (by rw [h, abs_of_nonneg hk]) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact le_trans (by rw [h, abs_neg, abs_of_nonneg hk]) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact le_trans (by rw [h, abs_of_nonneg hk]) (le_max_right _ _)
  · exact le_trans (by rw [h, abs_neg, abs_of_nonneg hk]) (le_max_right _ _)

private lemma ring_mono_mul {a b : ℕ} (h : a ≤ b) : 3 * a * (a - 1) ≤ 3 * b * (b - 1) :=
  Nat.mul_le_mul (Nat.mul_le_mul_left 3 h) (Nat.sub_le_sub_right h 1)

private lemma ring_zero : ring 0 = 0 := by
  unfold ring; simp

private lemma ring_eq {i k : ℕ} (hk : 1 ≤ k) (h1 : 3 * k * (k - 1) < i) (h2 : i ≤ 3 * k * (k + 1)) :
    ring i = k := by
  unfold ring
  have hfilt : (Finset.Icc 1 i).filter (fun r => 3 * r * (r - 1) < i) = Finset.Icc 1 k := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hr1, _⟩, hlt⟩
      refine ⟨hr1, ?_⟩
      by_contra hgt
      have hge : k + 1 ≤ r := by omega
      have hmono := ring_mono_mul hge
      simp only [Nat.add_sub_cancel] at hmono
      have : 3 * (k + 1) * k = 3 * k * (k + 1) := by ring
      omega
    · rintro ⟨hr1, hrk⟩
      have hmono := ring_mono_mul hrk
      have hki : k ≤ i := by
        cases k with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ m =>
            have h1' : 3 * (m + 2) * (m + 1) < i := by
              simpa [Nat.add_sub_cancel] using h1
            have : m + 2 ≤ 3 * (m + 2) * (m + 1) := by nlinarith
            omega
      exact ⟨⟨hr1, by omega⟩, by omega⟩
  rw [hfilt, Nat.card_Icc]
  omega

private lemma ring_spec (i : ℕ) (hi : 1 ≤ i) :
    1 ≤ ring i ∧ 3 * ring i * (ring i - 1) < i ∧ i ≤ 3 * ring i * (ring i + 1) := by
  have hex : ∃ k, 1 ≤ k ∧ i ≤ 3 * k * (k + 1) := ⟨i, hi, by nlinarith⟩
  classical
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  have h1 : 3 * k * (k - 1) < i := by
    by_cases hk1 : k = 1
    · rw [hk1]; omega
    · have hmin := Nat.find_min hex (m := k - 1) (by omega)
      push Not at hmin
      have := hmin (by omega)
      have heq : k - 1 + 1 = k := by omega
      rw [heq] at this
      have hmul : 3 * (k - 1) * k = 3 * k * (k - 1) := by ring
      omega
  have hreq : ring i = k := ring_eq hk.1 h1 hk.2
  rw [hreq]
  exact ⟨hk.1, h1, hk.2⟩

private lemma spiral_hexNorm (i : ℕ) : hexNorm (spiral i) = (ring i : ℤ) := by
  by_cases hi : i = 0
  · subst hi; simp [spiral, hexNorm, ring_zero]
  have ⟨hk1, h1, h2⟩ := ring_spec i (by omega)
  have hkZ : (1 : ℤ) ≤ (ring i : ℤ) := by exact_mod_cast hk1
  set k : ℤ := (ring i : ℤ)
  set j : ℤ := (i : ℤ) - 3 * k * (k - 1) - 1
  have hj_lo : 0 ≤ j := by
    have hsub : ((ring i - 1 : ℕ) : ℤ) = k - 1 := Nat.cast_sub hk1
    have hZ : ((3 * ring i * (ring i - 1) : ℕ) : ℤ) < (i : ℤ) := by exact_mod_cast h1
    push_cast [hsub] at hZ; linarith
  have hj_hi : j ≤ 6 * k - 1 := by
    have hZ : (i : ℤ) ≤ ((3 * ring i * (ring i + 1) : ℕ) : ℤ) := by exact_mod_cast h2
    push_cast at hZ; nlinarith
  set u : ℤ := j - (k - 1)
  have hsp : spiral i =
      if j ≤ k - 1 then (k, 1 - k + j)
      else if u ≤ k then (k - u, u)
      else if u ≤ 2 * k then (k - u, k)
      else if u ≤ 3 * k then (-k, 3 * k - u)
      else if u ≤ 4 * k then (u - 4 * k, 3 * k - u)
      else (u - 4 * k, -k) := by
    unfold spiral
    simp only [hi, ↓reduceIte, k, j, u]
  rw [hsp]
  split_ifs with c0 c1 c2 c3 c4
  · apply le_antisymm (hexNorm_le_iff.mpr (by simp; first | done | omega))
      (hexNorm_ge_of_coord (by omega) (Or.inl rfl))
  · apply le_antisymm (hexNorm_le_iff.mpr (by simp; first | done | omega))
      (hexNorm_ge_of_coord (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp)))))))
  · apply le_antisymm (hexNorm_le_iff.mpr (by simp; first | done | omega))
      (hexNorm_ge_of_coord (by omega) (Or.inr (Or.inr (Or.inl rfl))))
  · apply le_antisymm (hexNorm_le_iff.mpr (by simp; first | done | omega))
      (hexNorm_ge_of_coord (by omega) (Or.inr (Or.inl rfl)))
  · apply le_antisymm (hexNorm_le_iff.mpr (by simp; first | done | omega))
      (hexNorm_ge_of_coord (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp; first | done | omega)))))))
  · apply le_antisymm (hexNorm_le_iff.mpr (by simp; first | done | omega))
      (hexNorm_ge_of_coord (by omega) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

-- Consecutive spiral points are adjacent in hexGraph!
private lemma spiral_adj_succ (i : ℕ) : hexGraph.Adj (spiral i) (spiral (i + 1)) := by
  have hmem_iff : ∀ p q : ℤ × ℤ, hexGraph.Adj p q ↔ (q - p) ∈ hexDirs := by
    intro p q
    simp only [hexGraph, SimpleGraph.circulantGraph_adj, Finset.mem_coe]
    constructor
    · rintro ⟨_, h | h⟩
      · have hneg : ∀ d ∈ hexDirs, -d ∈ hexDirs := by decide
        have := hneg (p - q) h
        simpa using this
      · exact h
    · intro h
      refine ⟨?_, Or.inr h⟩
      intro heq
      subst heq
      have : (0 : ℤ × ℤ) ∉ hexDirs := by decide
      exact this (by simpa using h)
  rw [hmem_iff]
  by_cases hi : i = 0
  · subst hi
    have hsp0 : spiral 0 = (0, 0) := rfl
    have hsp1 : spiral 1 = (1, 0) := by
      have hr : ring 1 = 1 := ring_eq le_rfl (by omega) (by omega)
      simp [spiral, hr]
    rw [hsp0, hsp1]
    decide
  have ⟨hk1, h1, h2⟩ := ring_spec i (by omega)
  set k : ℕ := ring i
  by_cases hlast : i = 3 * k * (k + 1)
  · have hr2 : ring (i + 1) = k + 1 :=
      ring_eq (by omega) (by rw [hlast]; simp only [Nat.add_sub_cancel]; nlinarith)
        (by rw [hlast]; nlinarith)
    have hsp1 : spiral i = ((k : ℤ), -(k : ℤ)) := by
      unfold spiral
      simp only [hi, ↓reduceIte]
      have hki : (ring i : ℤ) = (k : ℤ) := rfl
      rw [hki, hlast]
      push_cast
      have hkj : (3 * (k : ℤ) * ((k : ℤ) + 1) - 3 * (k : ℤ) * ((k : ℤ) - 1) - 1) = 6 * (k : ℤ) - 1 := by ring
      rw [hkj]
      have hkZ : (1 : ℤ) ≤ k := by exact_mod_cast hk1
      split_ifs <;> first | omega | (ext <;> omega)
    have hsp2 : spiral (i + 1) = ((k : ℤ) + 1, -(k : ℤ)) := by
      unfold spiral
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hr2]
      rw [hlast]
      push_cast
      have hkZ : (1 : ℤ) ≤ k := by exact_mod_cast hk1
      have hj0 : (3 * (k : ℤ) * ((k : ℤ) + 1) + 1 - 3 * ((k : ℤ) + 1) * ((k : ℤ) + 1 - 1) - 1) = 0 := by ring
      rw [hj0]
      split_ifs <;> first | omega | (ext <;> omega)
    rw [hsp1, hsp2]
    have hdiff : (((k : ℤ) + 1, -(k : ℤ)) - ((k : ℤ), -(k : ℤ))) = (1, 0) := by
      ext <;> simp
    rw [hdiff]; decide
  · have hr2 : ring (i + 1) = k :=
      ring_eq hk1 (by omega) (by omega)
    have hkZ : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk1
    set j : ℤ := (i : ℤ) - 3 * (k : ℤ) * ((k : ℤ) - 1) - 1
    have hj_lo : 0 ≤ j := by
      have hsub : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Nat.cast_sub hk1
      have hZ : ((3 * k * (k - 1) : ℕ) : ℤ) < (i : ℤ) := by exact_mod_cast h1
      push_cast [hsub] at hZ; linarith
    have hj_hi : j ≤ 6 * (k : ℤ) - 2 := by
      have hZ : (i : ℤ) < ((3 * k * (k + 1) : ℕ) : ℤ) := by exact_mod_cast lt_of_le_of_ne h2 hlast
      push_cast at hZ; nlinarith
    have hsp1 : spiral i =
        if j ≤ (k : ℤ) - 1 then ((k : ℤ), 1 - (k : ℤ) + j)
        else if j - ((k : ℤ) - 1) ≤ (k : ℤ) then ((k : ℤ) - (j - ((k : ℤ) - 1)), j - ((k : ℤ) - 1))
        else if j - ((k : ℤ) - 1) ≤ 2 * (k : ℤ) then ((k : ℤ) - (j - ((k : ℤ) - 1)), (k : ℤ))
        else if j - ((k : ℤ) - 1) ≤ 3 * (k : ℤ) then (-(k : ℤ), 3 * (k : ℤ) - (j - ((k : ℤ) - 1)))
        else if j - ((k : ℤ) - 1) ≤ 4 * (k : ℤ) then ((j - ((k : ℤ) - 1)) - 4 * (k : ℤ), 3 * (k : ℤ) - (j - ((k : ℤ) - 1)))
        else ((j - ((k : ℤ) - 1)) - 4 * (k : ℤ), -(k : ℤ)) := by
      unfold spiral; simp only [hi, ↓reduceIte, k, j]
    have hj1 : ((i + 1 : ℕ) : ℤ) - 3 * (k : ℤ) * ((k : ℤ) - 1) - 1 = j + 1 := by
      push_cast; omega
    have hsp2 : spiral (i + 1) =
        if j + 1 ≤ (k : ℤ) - 1 then ((k : ℤ), 1 - (k : ℤ) + (j + 1))
        else if (j + 1) - ((k : ℤ) - 1) ≤ (k : ℤ) then ((k : ℤ) - ((j + 1) - ((k : ℤ) - 1)), (j + 1) - ((k : ℤ) - 1))
        else if (j + 1) - ((k : ℤ) - 1) ≤ 2 * (k : ℤ) then ((k : ℤ) - ((j + 1) - ((k : ℤ) - 1)), (k : ℤ))
        else if (j + 1) - ((k : ℤ) - 1) ≤ 3 * (k : ℤ) then (-(k : ℤ), 3 * (k : ℤ) - ((j + 1) - ((k : ℤ) - 1)))
        else if (j + 1) - ((k : ℤ) - 1) ≤ 4 * (k : ℤ) then (((j + 1) - ((k : ℤ) - 1)) - 4 * (k : ℤ), 3 * (k : ℤ) - ((j + 1) - ((k : ℤ) - 1)))
        else (((j + 1) - ((k : ℤ) - 1)) - 4 * (k : ℤ), -(k : ℤ)) := by
      unfold spiral
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hr2, hj1]
    rw [hsp1, hsp2]
    split_ifs <;> first
      | omega
      | (convert (by decide : ((0 : ℤ), (1 : ℤ)) ∈ hexDirs) using 1; ext <;> simp <;> omega)
      | (convert (by decide : ((-1 : ℤ), (1 : ℤ)) ∈ hexDirs) using 1; ext <;> simp <;> omega)
      | (convert (by decide : ((-1 : ℤ), (0 : ℤ)) ∈ hexDirs) using 1; ext <;> simp <;> omega)
      | (convert (by decide : ((0 : ℤ), (-1 : ℤ)) ∈ hexDirs) using 1; ext <;> simp <;> omega)
      | (convert (by decide : ((1 : ℤ), (-1 : ℤ)) ∈ hexDirs) using 1; ext <;> simp <;> omega)
      | (convert (by decide : ((1 : ℤ), (0 : ℤ)) ∈ hexDirs) using 1; ext <;> simp <;> omega)

-- Injectivity of `spiral`
private lemma spiral_injective : Function.Injective spiral := by
  intro i₁ i₂ heq
  have hnorm : (ring i₁ : ℤ) = (ring i₂ : ℤ) := by
    rw [← spiral_hexNorm i₁, ← spiral_hexNorm i₂, heq]
  have hring : ring i₁ = ring i₂ := by exact_mod_cast hnorm
  by_cases hi1 : i₁ = 0
  · subst hi1
    by_contra hi2
    have ⟨hk, _, _⟩ := ring_spec i₂ (by omega)
    rw [ring_zero] at hring
    omega
  by_cases hi2 : i₂ = 0
  · subst hi2
    have ⟨hk, _, _⟩ := ring_spec i₁ (by omega)
    rw [ring_zero] at hring
    omega
  have ⟨hk1, h11, h12⟩ := ring_spec i₁ (by omega)
  have ⟨_, h21, h22⟩ := ring_spec i₂ (by omega)
  set k : ℕ := ring i₁
  have hkZ : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk1
  set j₁ : ℤ := (i₁ : ℤ) - 3 * (k : ℤ) * ((k : ℤ) - 1) - 1
  set j₂ : ℤ := (i₂ : ℤ) - 3 * (k : ℤ) * ((k : ℤ) - 1) - 1
  have hsub : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Nat.cast_sub hk1
  have hj1_lo : 0 ≤ j₁ := by
    have hZ : ((3 * k * (k - 1) : ℕ) : ℤ) < (i₁ : ℤ) := by exact_mod_cast h11
    push_cast [hsub] at hZ; linarith
  have hj1_hi : j₁ ≤ 6 * (k : ℤ) - 1 := by
    have hZ : (i₁ : ℤ) ≤ ((3 * k * (k + 1) : ℕ) : ℤ) := by exact_mod_cast h12
    push_cast at hZ; nlinarith
  have hj2_lo : 0 ≤ j₂ := by
    have hZ : ((3 * k * (k - 1) : ℕ) : ℤ) < (i₂ : ℤ) := by
      rw [← hring] at h21; exact_mod_cast h21
    push_cast [hsub] at hZ; linarith
  have hj2_hi : j₂ ≤ 6 * (k : ℤ) - 1 := by
    have hZ : (i₂ : ℤ) ≤ ((3 * k * (k + 1) : ℕ) : ℤ) := by
      rw [← hring] at h22; exact_mod_cast h22
    push_cast at hZ; nlinarith
  have hsp1 : spiral i₁ =
      if j₁ ≤ (k : ℤ) - 1 then ((k : ℤ), 1 - (k : ℤ) + j₁)
      else if j₁ - ((k : ℤ) - 1) ≤ (k : ℤ) then ((k : ℤ) - (j₁ - ((k : ℤ) - 1)), j₁ - ((k : ℤ) - 1))
      else if j₁ - ((k : ℤ) - 1) ≤ 2 * (k : ℤ) then ((k : ℤ) - (j₁ - ((k : ℤ) - 1)), (k : ℤ))
      else if j₁ - ((k : ℤ) - 1) ≤ 3 * (k : ℤ) then (-(k : ℤ), 3 * (k : ℤ) - (j₁ - ((k : ℤ) - 1)))
      else if j₁ - ((k : ℤ) - 1) ≤ 4 * (k : ℤ) then ((j₁ - ((k : ℤ) - 1)) - 4 * (k : ℤ), 3 * (k : ℤ) - (j₁ - ((k : ℤ) - 1)))
      else ((j₁ - ((k : ℤ) - 1)) - 4 * (k : ℤ), -(k : ℤ)) := by
    unfold spiral; simp only [hi1, ↓reduceIte, k, j₁]
  have hsp2 : spiral i₂ =
      if j₂ ≤ (k : ℤ) - 1 then ((k : ℤ), 1 - (k : ℤ) + j₂)
      else if j₂ - ((k : ℤ) - 1) ≤ (k : ℤ) then ((k : ℤ) - (j₂ - ((k : ℤ) - 1)), j₂ - ((k : ℤ) - 1))
      else if j₂ - ((k : ℤ) - 1) ≤ 2 * (k : ℤ) then ((k : ℤ) - (j₂ - ((k : ℤ) - 1)), (k : ℤ))
      else if j₂ - ((k : ℤ) - 1) ≤ 3 * (k : ℤ) then (-(k : ℤ), 3 * (k : ℤ) - (j₂ - ((k : ℤ) - 1)))
      else if j₂ - ((k : ℤ) - 1) ≤ 4 * (k : ℤ) then ((j₂ - ((k : ℤ) - 1)) - 4 * (k : ℤ), 3 * (k : ℤ) - (j₂ - ((k : ℤ) - 1)))
      else ((j₂ - ((k : ℤ) - 1)) - 4 * (k : ℤ), -(k : ℤ)) := by
    unfold spiral; simp only [hi2, ↓reduceIte, ← hring, k, j₂]
  rw [hsp1, hsp2] at heq
  have hj_eq : j₁ = j₂ := by
    split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;> omega
  have : (i₁ : ℤ) = (i₂ : ℤ) := by omega
  exact_mod_cast this

-- Surjectivity of `spiral` onto each hex ball `{p | hexNorm p ≤ k}`
private lemma spiral_mem_ball_iff (k : ℕ) (p : ℤ × ℤ) :
    p ∈ (Finset.range (3 * k * (k + 1) + 1)).image spiral ↔ hexNorm p ≤ (k : ℤ) := by
  constructor
  · intro hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    rw [spiral_hexNorm]
    by_cases hi0 : i = 0
    · subst hi0; simp [ring_zero]
    have ⟨_, h1, _⟩ := ring_spec i (by omega)
    have hle : ring i ≤ k := by
      by_contra hgt
      have hge : k + 1 ≤ ring i := by omega
      have hmono := ring_mono_mul hge
      simp only [Nat.add_sub_cancel] at hmono
      have : 3 * (k + 1) * k = 3 * k * (k + 1) := by ring
      omega
    exact_mod_cast hle
  · intro hp
    by_cases hp0 : p = (0, 0)
    · subst hp0
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    set rZ : ℤ := hexNorm p
    have hr_pos : 1 ≤ rZ := by
      by_contra hle
      have h0 : hexNorm p ≤ 0 := by omega
      have hcoord := hexNorm_le_iff.mp h0
      exact hp0 (Prod.ext (by omega) (by omega))
    set r : ℕ := rZ.toNat
    have hrZ : (r : ℤ) = rZ := Int.toNat_of_nonneg (by omega)
    have hr1 : 1 ≤ r := by omega
    have hrk : r ≤ k := by omega
    have hcoord := hexNorm_le_iff.mp (le_refl rZ)
    have hmax : |p.1| = rZ ∨ |p.2| = rZ ∨ |p.1 + p.2| = rZ := by
      unfold rZ hexNorm
      rcases max_choice (max |p.1| |p.2|) |p.1 + p.2| with h | h
      · rw [h]
        rcases max_choice |p.1| |p.2| with h' | h'
        · exact Or.inl h'.symm
        · exact Or.inr (Or.inl h'.symm)
      · exact Or.inr (Or.inr h.symm)
    have hex_j : ∃ j : ℤ, 0 ≤ j ∧ j ≤ 6 * rZ - 1 ∧
        (if j ≤ rZ - 1 then (rZ, 1 - rZ + j)
         else if j - (rZ - 1) ≤ rZ then (rZ - (j - (rZ - 1)), j - (rZ - 1))
         else if j - (rZ - 1) ≤ 2 * rZ then (rZ - (j - (rZ - 1)), rZ)
         else if j - (rZ - 1) ≤ 3 * rZ then (-rZ, 3 * rZ - (j - (rZ - 1)))
         else if j - (rZ - 1) ≤ 4 * rZ then ((j - (rZ - 1)) - 4 * rZ, 3 * rZ - (j - (rZ - 1)))
         else ((j - (rZ - 1)) - 4 * rZ, -rZ)) = p := by
      by_cases s0 : p.1 = rZ ∧ 1 - rZ ≤ p.2
      · refine ⟨p.2 + rZ - 1, by omega, by omega, ?_⟩
        split_ifs <;> first | omega | (ext <;> omega)
      by_cases s1 : p.1 + p.2 = rZ ∧ 1 ≤ p.2
      · refine ⟨p.2 + rZ - 1, by omega, by omega, ?_⟩
        split_ifs <;> first | omega | (ext <;> omega)
      by_cases s2 : p.2 = rZ ∧ p.1 ≤ -1
      · refine ⟨2 * rZ - 1 - p.1, by omega, by omega, ?_⟩
        split_ifs <;> first | omega | (ext <;> omega)
      by_cases s3 : p.1 = -rZ ∧ 0 ≤ p.2 ∧ p.2 ≤ rZ - 1
      · refine ⟨4 * rZ - 1 - p.2, by omega, by omega, ?_⟩
        split_ifs <;> first | omega | (ext <;> omega)
      by_cases s4 : p.1 + p.2 = -rZ ∧ p.2 ≤ -1
      · refine ⟨4 * rZ - 1 - p.2, by omega, by omega, ?_⟩
        split_ifs <;> first | omega | (ext <;> omega)
      · have hs5 : p.2 = -rZ ∧ 1 ≤ p.1 := by
          rcases hmax with h | h | h
          · rcases eq_or_eq_neg_of_abs_eq h with hx | hx <;> omega
          · rcases eq_or_eq_neg_of_abs_eq h with hy | hy <;> omega
          · rcases eq_or_eq_neg_of_abs_eq h with hz | hz <;> omega
        refine ⟨5 * rZ - 1 + p.1, by omega, by omega, ?_⟩
        split_ifs <;> first | omega | (ext <;> omega)
    rcases hex_j with ⟨j, hj0, hj1, hjp⟩
    let i : ℕ := (3 * rZ * (rZ - 1) + 1 + j).toNat
    have hiZ : (i : ℤ) = 3 * rZ * (rZ - 1) + 1 + j := by
      apply Int.toNat_of_nonneg
      nlinarith
    have hsub : ((r - 1 : ℕ) : ℤ) = rZ - 1 := by rw [Nat.cast_sub hr1, hrZ]; simp
    have hi_lo : 3 * r * (r - 1) < i := by
      have : ((3 * r * (r - 1) : ℕ) : ℤ) < (i : ℤ) := by
        push_cast [hsub, hrZ]; linarith
      exact_mod_cast this
    have hi_hi : i ≤ 3 * r * (r + 1) := by
      have : (i : ℤ) ≤ ((3 * r * (r + 1) : ℕ) : ℤ) := by
        push_cast [hrZ]; nlinarith
      exact_mod_cast this
    have hring_i : ring i = r := ring_eq hr1 hi_lo hi_hi
    have hi_ne : i ≠ 0 := by omega
    have hi_lt : i < 3 * k * (k + 1) + 1 := by
      have : 3 * r * (r + 1) ≤ 3 * k * (k + 1) := by nlinarith
      omega
    refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi_lt, ?_⟩
    unfold spiral
    simp only [hi_ne, ↓reduceIte, hring_i, hrZ, hiZ]
    have hj_eq : 3 * rZ * (rZ - 1) + 1 + j - 3 * rZ * (rZ - 1) - 1 = j := by ring
    rw [hj_eq]
    exact hjp

-- Connectedness of `S n = (Finset.range n).image spiral`
private def S (n : ℕ) : Finset (ℤ × ℤ) := (Finset.range n).image spiral

private lemma S_card (n : ℕ) : (S n).card = n := by
  unfold S
  rw [Finset.card_image_of_injective _ spiral_injective, Finset.card_range]

private lemma S_connected (n : ℕ) (hn : 1 ≤ n) :
    (hexGraph.induce (S n : Set (ℤ × ℤ))).Connected := by
  have hne : Nonempty (S n : Set (ℤ × ℤ)) :=
    ⟨⟨spiral 0, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)⟩⟩
  refine ⟨fun u v => ?_⟩
  have hreach0 : ∀ i (hi : i < n),
      (hexGraph.induce (S n : Set (ℤ × ℤ))).Reachable
        ⟨spiral 0, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)⟩
        ⟨spiral i, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)⟩ := by
    intro i
    induction i with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hadj : (hexGraph.induce (S n : Set (ℤ × ℤ))).Adj
          ⟨spiral i, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)⟩
          ⟨spiral (i + 1), Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr hi, rfl⟩)⟩ :=
        spiral_adj_succ i
      exact hprev.trans hadj.reachable
  rcases Finset.mem_image.mp (Finset.mem_coe.mp u.2) with ⟨iu, hiu, hsu⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp v.2) with ⟨iv, hiv, hsv⟩
  have hu : u = ⟨spiral iu, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨iu, hiu, rfl⟩)⟩ :=
    Subtype.ext hsu.symm
  have hv : v = ⟨spiral iv, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨iv, hiv, rfl⟩)⟩ :=
    Subtype.ext hsv.symm
  rw [hu, hv]
  exact (hreach0 iu (Finset.mem_range.mp hiu)).symm.trans (hreach0 iv (Finset.mem_range.mp hiv))

private lemma spiral_side_j (kZ jt : ℤ) (hkZ : 1 ≤ kZ) (hjt0 : 0 ≤ jt) (hjt1 : jt ≤ 6 * kZ - 1)
    (pt : ℤ × ℤ)
    (hpt : pt = (if jt ≤ kZ - 1 then (kZ, 1 - kZ + jt)
      else if jt - (kZ - 1) ≤ kZ then (kZ - (jt - (kZ - 1)), jt - (kZ - 1))
      else if jt - (kZ - 1) ≤ 2 * kZ then (kZ - (jt - (kZ - 1)), kZ)
      else if jt - (kZ - 1) ≤ 3 * kZ then (-kZ, 3 * kZ - (jt - (kZ - 1)))
      else if jt - (kZ - 1) ≤ 4 * kZ then ((jt - (kZ - 1)) - 4 * kZ, 3 * kZ - (jt - (kZ - 1)))
      else ((jt - (kZ - 1)) - 4 * kZ, -kZ))) :
    (pt.2 = kZ → jt = 2 * kZ - 1 - pt.1) ∧
    (pt.2 = -kZ → jt = 5 * kZ - 1 + pt.1) ∧
    (pt.1 = kZ → (pt.2 = -kZ ∧ jt = 6 * kZ - 1) ∨ (1 - kZ ≤ pt.2 ∧ jt = kZ - 1 + pt.2)) ∧
    (pt.1 = -kZ → jt = 4 * kZ - 1 - pt.2) ∧
    (pt.1 + pt.2 = kZ → jt = kZ - 1 + pt.2) ∧
    (pt.1 + pt.2 = -kZ → jt = 4 * kZ - 1 - pt.2) := by
  rw [hpt]
  split_ifs
  · exact ⟨fun h => by simp at h; first | done | omega, fun h => by simp at h; first | done | omega,
      fun _ => Or.inr ⟨by simp; first | done | omega, by simp; first | done | omega⟩, fun h => by simp at h; first | done | omega,
      fun h => by simp at h; first | done | omega, fun h => by simp at h; first | done | omega⟩
  · exact ⟨fun h => by simp at h; first | done | omega, fun h => by simp at h; first | done | omega,
      fun h => by simp at h; first | done | omega, fun h => by simp at h; first | done | omega,
      fun _ => by simp; first | done | omega, fun h => by simp at h; first | done | omega⟩
  · exact ⟨fun _ => by simp; first | done | omega, fun h => by simp at h; first | done | omega,
      fun h => by simp at h; first | done | omega, fun h => by simp at h; first | done | omega,
      fun h => by simp at h; first | done | omega, fun h => by simp at h; first | done | omega⟩
  · exact ⟨fun h => by simp at h; first | done | omega, fun h => by simp at h; first | done | omega,
      fun h => by simp at h; first | done | omega, fun _ => by simp; first | done | omega,
      fun h => by simp at h; first | done | omega, fun h => by simp at h; first | done | omega⟩
  · exact ⟨fun h => by simp at h; first | done | omega, fun h => by simp at h; first | done | omega,
      fun h => by simp at h; first | done | omega, fun h => by simp at h; first | done | omega,
      fun h => by simp at h; first | done | omega, fun _ => by simp; first | done | omega⟩
  · exact ⟨fun h => by simp at h; first | done | omega, fun _ => by simp; first | done | omega,
      fun h => Or.inl ⟨by simp, by simp at h; first | done | omega⟩, fun h => by simp at h; first | done | omega,
      fun h => by simp at h; first | done | omega, fun h => by simp at h; first | done | omega⟩

private lemma spiral_line_convex (n : ℕ) :
    (∀ p ∈ S n, ∀ q ∈ S n, p.2 = q.2 → p.1 < q.1 → (p.1 + 1, p.2) ∈ S n) ∧
    (∀ p ∈ S n, ∀ q ∈ S n, p.1 = q.1 → p.2 < q.2 → (p.1, p.2 + 1) ∈ S n) ∧
    (∀ p ∈ S n, ∀ q ∈ S n, p.1 + p.2 = q.1 + q.2 → p.2 < q.2 → (p.1 - 1, p.2 + 1) ∈ S n) := by
  by_cases hn : n ≤ 1
  · refine ⟨?_, ?_, ?_⟩ <;>
    · intro p hp q hq h1 h2
      rcases Finset.mem_image.mp hp with ⟨ip, hip, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨iq, hiq, rfl⟩
      rw [Finset.mem_range] at hip hiq
      have : ip = iq := by omega
      subst this; omega
  have ⟨hk1, h1, h2⟩ := ring_spec (n - 1) (by omega)
  set k : ℕ := ring (n - 1)
  have hkZ : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk1
  have hball : ∀ r : ℤ × ℤ, hexNorm r ≤ (k - 1 : ℕ) → r ∈ S n := by
    intro r hr
    have hmem := (spiral_mem_ball_iff (k - 1) r).mpr hr
    rcases Finset.mem_image.mp hmem with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    have hlt : i < n := by
      have heq : 3 * (k - 1) * (k - 1 + 1) = 3 * k * (k - 1) := by
        have : k - 1 + 1 = k := by omega
        rw [this]; ring
      omega
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hlt, rfl⟩
  have hle_k : ∀ r ∈ S n, hexNorm r ≤ (k : ℤ) := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    rw [spiral_hexNorm]
    by_cases hi0 : i = 0
    · subst hi0; simp [ring_zero]
    have ⟨_, hi1, _⟩ := ring_spec i (by omega)
    have hrik : ring i ≤ k := by
      by_contra hgt
      have hge : k + 1 ≤ ring i := by omega
      have hmono := ring_mono_mul hge
      simp only [Nat.add_sub_cancel] at hmono
      have : 3 * (k + 1) * k = 3 * k * (k + 1) := by ring
      omega
    exact_mod_cast hrik
  have hside_mem : ∀ (r p q : ℤ × ℤ), p ∈ S n → q ∈ S n → hexNorm r = (k : ℤ) →
      (r.2 = (k : ℤ) ∧ p.2 = (k : ℤ) ∧ q.2 = (k : ℤ) ∧ p.1 < r.1 ∧ r.1 ≤ q.1 ∨
       r.2 = -(k : ℤ) ∧ p.2 = -(k : ℤ) ∧ q.2 = -(k : ℤ) ∧ p.1 < r.1 ∧ r.1 ≤ q.1 ∨
       r.1 = (k : ℤ) ∧ p.1 = (k : ℤ) ∧ q.1 = (k : ℤ) ∧ p.2 < r.2 ∧ r.2 ≤ q.2 ∨
       r.1 = -(k : ℤ) ∧ p.1 = -(k : ℤ) ∧ q.1 = -(k : ℤ) ∧ p.2 < r.2 ∧ r.2 ≤ q.2 ∨
       r.1 + r.2 = (k : ℤ) ∧ p.1 + p.2 = (k : ℤ) ∧ q.1 + q.2 = (k : ℤ) ∧ p.2 < r.2 ∧ r.2 ≤ q.2 ∨
       r.1 + r.2 = -(k : ℤ) ∧ p.1 + p.2 = -(k : ℤ) ∧ q.1 + q.2 = -(k : ℤ) ∧ p.2 < r.2 ∧ r.2 ≤ q.2) →
      r ∈ S n := by
    intro r p q hp hq hrn hcases
    by_cases hrq : r = q
    · rw [hrq]; exact hq
    have hr_ball := (spiral_mem_ball_iff k r).mpr (le_of_eq hrn)
    rcases Finset.mem_image.mp hr_ball with ⟨ir, _, hsr⟩
    rcases Finset.mem_image.mp hp with ⟨ip, hip, hsp⟩
    rcases Finset.mem_image.mp hq with ⟨iq, hiq, hsq⟩
    rw [Finset.mem_range] at hip hiq
    have hir_ring : ring ir = k := by
      have := spiral_hexNorm ir; rw [hsr, hrn] at this; exact_mod_cast this.symm
    have hip_ring : ring ip = k := by
      have hp_le := hle_k p hp
      have hp_ge : (k : ℤ) ≤ hexNorm p := by
        rcases hcases with ⟨_, h, _, _, _⟩ | ⟨_, h, _, _, _⟩ | ⟨_, h, _, _, _⟩ |
          ⟨_, h, _, _, _⟩ | ⟨_, h, _, _, _⟩ | ⟨_, h, _, _, _⟩
        · exact hexNorm_ge_of_coord (by omega) (Or.inr (Or.inr (Or.inl h)))
        · exact hexNorm_ge_of_coord (by omega) (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact hexNorm_ge_of_coord (by omega) (Or.inl h)
        · exact hexNorm_ge_of_coord (by omega) (Or.inr (Or.inl h))
        · exact hexNorm_ge_of_coord (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact hexNorm_ge_of_coord (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      have := spiral_hexNorm ip; rw [hsp] at this; omega
    have hiq_ring : ring iq = k := by
      have hq_le := hle_k q hq
      have hq_ge : (k : ℤ) ≤ hexNorm q := by
        rcases hcases with ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ |
          ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩
        · exact hexNorm_ge_of_coord (by omega) (Or.inr (Or.inr (Or.inl h)))
        · exact hexNorm_ge_of_coord (by omega) (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact hexNorm_ge_of_coord (by omega) (Or.inl h)
        · exact hexNorm_ge_of_coord (by omega) (Or.inr (Or.inl h))
        · exact hexNorm_ge_of_coord (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact hexNorm_ge_of_coord (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      have := spiral_hexNorm iq; rw [hsq] at this; omega
    have hir_pos : ir ≠ 0 := by intro h; subst h; rw [ring_zero] at hir_ring; omega
    have hip_pos : ip ≠ 0 := by intro h; subst h; rw [ring_zero] at hip_ring; omega
    have hiq_pos : iq ≠ 0 := by intro h; subst h; rw [ring_zero] at hiq_ring; omega
    have ⟨_, h_ir1, h_ir2⟩ := ring_spec ir (by omega)
    have ⟨_, h_ip1, h_ip2⟩ := ring_spec ip (by omega)
    have ⟨_, h_iq1, h_iq2⟩ := ring_spec iq (by omega)
    rw [hir_ring] at h_ir1 h_ir2
    rw [hip_ring] at h_ip1 h_ip2
    rw [hiq_ring] at h_iq1 h_iq2
    have hsub : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Nat.cast_sub hk1
    set jr : ℤ := (ir : ℤ) - 3 * (k : ℤ) * ((k : ℤ) - 1) - 1
    set jp : ℤ := (ip : ℤ) - 3 * (k : ℤ) * ((k : ℤ) - 1) - 1
    set jq : ℤ := (iq : ℤ) - 3 * (k : ℤ) * ((k : ℤ) - 1) - 1
    have hjr_lo : 0 ≤ jr := by have : ((3*k*(k-1):ℕ):ℤ) < ir := by exact_mod_cast h_ir1
                               push_cast [hsub] at this; linarith
    have hjr_hi : jr ≤ 6 * (k : ℤ) - 1 := by
      have : (ir:ℤ) ≤ ((3*k*(k+1):ℕ):ℤ) := by exact_mod_cast h_ir2
      push_cast at this; nlinarith
    have hjp_lo : 0 ≤ jp := by have : ((3*k*(k-1):ℕ):ℤ) < ip := by exact_mod_cast h_ip1
                               push_cast [hsub] at this; linarith
    have hjp_hi : jp ≤ 6 * (k : ℤ) - 1 := by
      have : (ip:ℤ) ≤ ((3*k*(k+1):ℕ):ℤ) := by exact_mod_cast h_ip2
      push_cast at this; nlinarith
    have hjq_lo : 0 ≤ jq := by have : ((3*k*(k-1):ℕ):ℤ) < iq := by exact_mod_cast h_iq1
                               push_cast [hsub] at this; linarith
    have hjq_hi : jq ≤ 6 * (k : ℤ) - 1 := by
      have : (iq:ℤ) ≤ ((3*k*(k+1):ℕ):ℤ) := by exact_mod_cast h_iq2
      push_cast at this; nlinarith
    have h_ir_lt : ir < n := by
      have hsp_r : r =
          if jr ≤ (k : ℤ) - 1 then ((k : ℤ), 1 - (k : ℤ) + jr)
          else if jr - ((k : ℤ) - 1) ≤ (k : ℤ) then ((k : ℤ) - (jr - ((k : ℤ) - 1)), jr - ((k : ℤ) - 1))
          else if jr - ((k : ℤ) - 1) ≤ 2 * (k : ℤ) then ((k : ℤ) - (jr - ((k : ℤ) - 1)), (k : ℤ))
          else if jr - ((k : ℤ) - 1) ≤ 3 * (k : ℤ) then (-(k : ℤ), 3 * (k : ℤ) - (jr - ((k : ℤ) - 1)))
          else if jr - ((k : ℤ) - 1) ≤ 4 * (k : ℤ) then ((jr - ((k : ℤ) - 1)) - 4 * (k : ℤ), 3 * (k : ℤ) - (jr - ((k : ℤ) - 1)))
          else ((jr - ((k : ℤ) - 1)) - 4 * (k : ℤ), -(k : ℤ)) := by
        rw [← hsr]; unfold spiral; simp only [hir_pos, ↓reduceIte, hir_ring, jr]
      have hsp_p : p =
          if jp ≤ (k : ℤ) - 1 then ((k : ℤ), 1 - (k : ℤ) + jp)
          else if jp - ((k : ℤ) - 1) ≤ (k : ℤ) then ((k : ℤ) - (jp - ((k : ℤ) - 1)), jp - ((k : ℤ) - 1))
          else if jp - ((k : ℤ) - 1) ≤ 2 * (k : ℤ) then ((k : ℤ) - (jp - ((k : ℤ) - 1)), (k : ℤ))
          else if jp - ((k : ℤ) - 1) ≤ 3 * (k : ℤ) then (-(k : ℤ), 3 * (k : ℤ) - (jp - ((k : ℤ) - 1)))
          else if jp - ((k : ℤ) - 1) ≤ 4 * (k : ℤ) then ((jp - ((k : ℤ) - 1)) - 4 * (k : ℤ), 3 * (k : ℤ) - (jp - ((k : ℤ) - 1)))
          else ((jp - ((k : ℤ) - 1)) - 4 * (k : ℤ), -(k : ℤ)) := by
        rw [← hsp]; unfold spiral; simp only [hip_pos, ↓reduceIte, hip_ring, jp]
      have hsp_q : q =
          if jq ≤ (k : ℤ) - 1 then ((k : ℤ), 1 - (k : ℤ) + jq)
          else if jq - ((k : ℤ) - 1) ≤ (k : ℤ) then ((k : ℤ) - (jq - ((k : ℤ) - 1)), jq - ((k : ℤ) - 1))
          else if jq - ((k : ℤ) - 1) ≤ 2 * (k : ℤ) then ((k : ℤ) - (jq - ((k : ℤ) - 1)), (k : ℤ))
          else if jq - ((k : ℤ) - 1) ≤ 3 * (k : ℤ) then (-(k : ℤ), 3 * (k : ℤ) - (jq - ((k : ℤ) - 1)))
          else if jq - ((k : ℤ) - 1) ≤ 4 * (k : ℤ) then ((jq - ((k : ℤ) - 1)) - 4 * (k : ℤ), 3 * (k : ℤ) - (jq - ((k : ℤ) - 1)))
          else ((jq - ((k : ℤ) - 1)) - 4 * (k : ℤ), -(k : ℤ)) := by
        rw [← hsq]; unfold spiral; simp only [hiq_pos, ↓reduceIte, hiq_ring, jq]
      have hcr := spiral_side_j (k : ℤ) jr hkZ hjr_lo hjr_hi r hsp_r
      have hcp := spiral_side_j (k : ℤ) jp hkZ hjp_lo hjp_hi p hsp_p
      have hcq := spiral_side_j (k : ℤ) jq hkZ hjq_lo hjq_hi q hsp_q
      have hj_le : jr ≤ max jp jq := by
        rcases hcases with ⟨hr2, hp2, hq2, hlt1, hle1⟩ |
          ⟨hr2, hp2, hq2, hlt1, hle1⟩ |
          ⟨hr1, hp1, hq1, hlt2, hle2⟩ |
          ⟨hr1, hp1, hq1, hlt2, hle2⟩ |
          ⟨hrz, hpz, hqz, hlt2, hle2⟩ |
          ⟨hrz, hpz, hqz, hlt2, hle2⟩
        · have e1 := hcr.1 hr2; have e2 := hcp.1 hp2
          exact le_trans (by omega) (le_max_left jp jq)
        · have e1 := hcr.2.1 hr2; have e3 := hcq.2.1 hq2
          exact le_trans (by omega) (le_max_right jp jq)
        · rcases hcr.2.2.1 hr1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases hcp.2.2.1 hp1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          rcases hcq.2.2.1 hq1 with ⟨h5, h6⟩ | ⟨h5, h6⟩
          · omega
          · exact le_trans (by omega) (le_max_left jp jq)
          · omega
          · exact le_trans (by omega) (le_max_right jp jq)
          · omega
          · exact le_trans (by omega) (le_max_left jp jq)
          · omega
          · exact le_trans (by omega) (le_max_right jp jq)
        · have e1 := hcr.2.2.2.1 hr1; have e2 := hcp.2.2.2.1 hp1
          exact le_trans (by omega) (le_max_left jp jq)
        · have e1 := hcr.2.2.2.2.1 hrz; have e3 := hcq.2.2.2.2.1 hqz
          exact le_trans (by omega) (le_max_right jp jq)
        · have e1 := hcr.2.2.2.2.2 hrz; have e2 := hcp.2.2.2.2.2 hpz
          exact le_trans (by omega) (le_max_left jp jq)
      have : (ir : ℤ) ≤ max (ip : ℤ) (iq : ℤ) := by omega
      omega
    exact Finset.mem_image.mpr ⟨ir, Finset.mem_range.mpr h_ir_lt, hsr⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp q hq hy hx
    set r : ℤ × ℤ := (p.1 + 1, p.2)
    by_cases hrq : r = q
    · rw [hrq]; exact hq
    have hp_c := hexNorm_le_iff.mp (hle_k p hp)
    have hq_c := hexNorm_le_iff.mp (hle_k q hq)
    have hr_le : hexNorm r ≤ (k : ℤ) := hexNorm_le_iff.mpr (by simp only [r]; omega)
    by_cases hlt : hexNorm r < (k : ℤ)
    · exact hball r (by have : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Nat.cast_sub hk1; omega)
    have hrn : hexNorm r = (k : ℤ) := by omega
    have hne1 : r.1 ≠ q.1 := fun h => hrq (Prod.ext h hy)
    have hcases : r.2 = (k : ℤ) ∨ r.2 = -(k : ℤ) := by
      by_contra hnot
      push Not at hnot
      have hlt' : hexNorm r ≤ (k : ℤ) - 1 := hexNorm_le_iff.mpr (by simp only [r] at hne1 hnot ⊢; omega)
      omega
    rcases hcases with h | h
    · exact hside_mem r p q hp hq hrn (Or.inl ⟨h, by simp [r] at h; omega, by simp [r] at h; omega, by simp [r], by simp [r]; omega⟩)
    · exact hside_mem r p q hp hq hrn (Or.inr (Or.inl ⟨h, by simp [r] at h; omega, by simp [r] at h; omega, by simp [r], by simp [r]; omega⟩))
  · intro p hp q hq hx hy
    set r : ℤ × ℤ := (p.1, p.2 + 1)
    by_cases hrq : r = q
    · rw [hrq]; exact hq
    have hp_c := hexNorm_le_iff.mp (hle_k p hp)
    have hq_c := hexNorm_le_iff.mp (hle_k q hq)
    have hr_le : hexNorm r ≤ (k : ℤ) := hexNorm_le_iff.mpr (by simp only [r]; omega)
    by_cases hlt : hexNorm r < (k : ℤ)
    · exact hball r (by have : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Nat.cast_sub hk1; omega)
    have hrn : hexNorm r = (k : ℤ) := by omega
    have hne2 : r.2 ≠ q.2 := fun h => hrq (Prod.ext hx h)
    have hcases : r.1 = (k : ℤ) ∨ r.1 = -(k : ℤ) := by
      by_contra hnot
      push Not at hnot
      have hlt' : hexNorm r ≤ (k : ℤ) - 1 := hexNorm_le_iff.mpr (by simp only [r] at hne2 hnot ⊢; omega)
      omega
    rcases hcases with h | h
    · exact hside_mem r p q hp hq hrn (Or.inr (Or.inr (Or.inl ⟨h, by simp [r] at h; omega, by simp [r] at h; omega, by simp [r], by simp [r]; omega⟩)))
    · exact hside_mem r p q hp hq hrn (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by simp [r] at h; omega, by simp [r] at h; omega, by simp [r], by simp [r]; omega⟩))))
  · intro p hp q hq hz hy
    set r : ℤ × ℤ := (p.1 - 1, p.2 + 1)
    by_cases hrq : r = q
    · rw [hrq]; exact hq
    have hp_c := hexNorm_le_iff.mp (hle_k p hp)
    have hq_c := hexNorm_le_iff.mp (hle_k q hq)
    have hr_le : hexNorm r ≤ (k : ℤ) := hexNorm_le_iff.mpr (by simp only [r]; omega)
    by_cases hlt : hexNorm r < (k : ℤ)
    · exact hball r (by have : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Nat.cast_sub hk1; omega)
    have hrn : hexNorm r = (k : ℤ) := by omega
    have hne2 : r.2 ≠ q.2 := fun h => hrq (Prod.ext (by simp [r] at h ⊢; omega) h)
    have hcases : r.1 + r.2 = (k : ℤ) ∨ r.1 + r.2 = -(k : ℤ) := by
      by_contra hnot
      push Not at hnot
      have hlt' : hexNorm r ≤ (k : ℤ) - 1 := hexNorm_le_iff.mpr (by simp only [r] at hne2 hnot ⊢; omega)
      omega
    rcases hcases with h | h
    · exact hside_mem r p q hp hq hrn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by simp [r] at h; omega, by simp [r] at h; omega, by simp [r], by simp [r]; omega⟩)))))
    · exact hside_mem r p q hp hq hrn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, by simp [r] at h; omega, by simp [r] at h; omega, by simp [r], by simp [r]; omega⟩)))))

private lemma boundary_le_proj_of_convex (T : Finset (ℤ × ℤ)) (d : ℤ × ℤ)
    (proj val : ℤ × ℤ → ℤ)
    (hstep : ∀ p ∈ T, ∀ q ∈ T, proj p = proj q → val p < val q → p + d ∈ T)
    (hinj : ∀ p q, proj p = proj q → val p = val q → p = q) :
    (T.filter fun p => p + d ∉ T).card ≤ (T.image proj).card := by
  have hinjOn : Set.InjOn proj ((T.filter fun p => p + d ∉ T) : Set (ℤ × ℤ)) := by
    intro p hp q hq hproj
    rcases Finset.mem_filter.mp hp with ⟨hpT, hpd⟩
    rcases Finset.mem_filter.mp hq with ⟨hqT, hqd⟩
    rcases lt_trichotomy (val p) (val q) with h | h | h
    · exact absurd (hstep p hpT q hqT hproj h) hpd
    · exact hinj p q hproj h
    · exact absurd (hstep q hqT p hpT hproj.symm h) hqd
  calc
    (T.filter fun p => p + d ∉ T).card = ((T.filter fun p => p + d ∉ T).image proj).card :=
      (Finset.card_image_of_injOn hinjOn).symm
    _ ≤ (T.image proj).card :=
      Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))

private lemma S_perimeter_eq (n : ℕ) : perimeter (S n) = 2 * a n := by
  have ha_eq : a n = Ly (S n) + Lx (S n) + Lz (S n) := by
    unfold a Ly Lx Lz S
    simp [Finset.image_image, Function.comp_def]
  rw [ha_eq]
  apply le_antisymm _ (perimeter_ge_two_lines (S n))
  rw [perimeter_eq_sum_dirs, hexDirs_sum]
  obtain ⟨hc1, hc2, hc3⟩ := spiral_line_convex n
  have hc1_rev : ∀ p ∈ S n, ∀ q ∈ S n, p.2 = q.2 → q.1 < p.1 → (p.1 - 1, p.2) ∈ S n := by
    intro p hp q hq hy hlt
    have hall : ∀ d : ℕ, d ≤ (p.1 - q.1).toNat → (q.1 + d, p.2) ∈ S n := by
      intro d
      induction d with
      | zero => intro _; simpa [hy] using hq
      | succ d ih =>
        intro hd
        have hlt' : q.1 + d < p.1 := by omega
        have := hc1 (q.1 + d, p.2) (ih (by omega)) p hp rfl hlt'
        have heq : (q.1 + (d : ℤ) + 1, p.2) = (q.1 + ((d + 1 : ℕ) : ℤ), p.2) := by
          ext <;> push_cast <;> ring
        rwa [heq] at this
    have hprev := hall ((p.1 - q.1).toNat - 1) (by omega)
    have heq : (q.1 + (((p.1 - q.1).toNat - 1 : ℕ) : ℤ), p.2) = (p.1 - 1, p.2) := by
      ext <;> omega
    rwa [heq] at hprev
  have hc2_rev : ∀ p ∈ S n, ∀ q ∈ S n, p.1 = q.1 → q.2 < p.2 → (p.1, p.2 - 1) ∈ S n := by
    intro p hp q hq hx hlt
    have hall : ∀ d : ℕ, d ≤ (p.2 - q.2).toNat → (p.1, q.2 + d) ∈ S n := by
      intro d
      induction d with
      | zero => intro _; simpa [hx] using hq
      | succ d ih =>
        intro hd
        have hlt' : q.2 + d < p.2 := by omega
        have := hc2 (p.1, q.2 + d) (ih (by omega)) p hp rfl hlt'
        have heq : (p.1, q.2 + (d : ℤ) + 1) = (p.1, q.2 + ((d + 1 : ℕ) : ℤ)) := by
          ext <;> push_cast <;> ring
        rwa [heq] at this
    have hprev := hall ((p.2 - q.2).toNat - 1) (by omega)
    have heq : (p.1, q.2 + (((p.2 - q.2).toNat - 1 : ℕ) : ℤ)) = (p.1, p.2 - 1) := by
      ext <;> omega
    rwa [heq] at hprev
  have hc3_rev : ∀ p ∈ S n, ∀ q ∈ S n, p.1 + p.2 = q.1 + q.2 → q.2 < p.2 → (p.1 + 1, p.2 - 1) ∈ S n := by
    intro p hp q hq hz hlt
    have hall : ∀ d : ℕ, d ≤ (p.2 - q.2).toNat → (q.1 - d, q.2 + d) ∈ S n := by
      intro d
      induction d with
      | zero => intro _; simpa using hq
      | succ d ih =>
        intro hd
        have hlt' : q.2 + d < p.2 := by omega
        have := hc3 (q.1 - d, q.2 + d) (ih (by omega)) p hp (by omega) hlt'
        have heq : (q.1 - (d : ℤ) - 1, q.2 + (d : ℤ) + 1) = (q.1 - ((d + 1 : ℕ) : ℤ), q.2 + ((d + 1 : ℕ) : ℤ)) := by
          ext <;> push_cast <;> ring
        rwa [heq] at this
    have hprev := hall ((p.2 - q.2).toNat - 1) (by omega)
    have heq : (q.1 - (((p.2 - q.2).toNat - 1 : ℕ) : ℤ), q.2 + (((p.2 - q.2).toNat - 1 : ℕ) : ℤ)) =
        (p.1 + 1, p.2 - 1) := by
      ext <;> omega
    rwa [heq] at hprev
  have h1 := boundary_le_proj_of_convex (S n) (1, 0) Prod.snd Prod.fst
    (fun ⟨x, y⟩ hp q hq hy hx => by simpa [Prod.mk_add_mk] using hc1 (x, y) hp q hq hy hx)
    (fun p q hy hx => Prod.ext hx hy)
  have h2 := boundary_le_proj_of_convex (S n) (-1, 0) Prod.snd (fun p => -p.1)
    (fun ⟨x, y⟩ hp q hq hy hx => by
      have := hc1_rev (x, y) hp q hq hy (by omega)
      simpa [Prod.mk_add_mk, sub_eq_add_neg] using this)
    (fun p q hy hx => Prod.ext (by omega) hy)
  have h3 := boundary_le_proj_of_convex (S n) (0, 1) Prod.fst Prod.snd
    (fun ⟨x, y⟩ hp q hq hx hy => by simpa [Prod.mk_add_mk] using hc2 (x, y) hp q hq hx hy)
    (fun p q hx hy => Prod.ext hx hy)
  have h4 := boundary_le_proj_of_convex (S n) (0, -1) Prod.fst (fun p => -p.2)
    (fun ⟨x, y⟩ hp q hq hx hy => by
      have := hc2_rev (x, y) hp q hq hx (by omega)
      simpa [Prod.mk_add_mk, sub_eq_add_neg] using this)
    (fun p q hx hy => Prod.ext hx (by omega))
  have h5 := boundary_le_proj_of_convex (S n) (-1, 1) (fun p => p.1 + p.2) Prod.snd
    (fun ⟨x, y⟩ hp q hq hz hy => by
      have := hc3 (x, y) hp q hq hz hy
      simpa [Prod.mk_add_mk, sub_eq_add_neg] using this)
    (fun p q hz hy => Prod.ext (by omega) hy)
  have h6 := boundary_le_proj_of_convex (S n) (1, -1) (fun p => p.1 + p.2) (fun p => -p.2)
    (fun ⟨x, y⟩ hp q hq hz hy => by
      have := hc3_rev (x, y) hp q hq hz (by omega)
      simpa [Prod.mk_add_mk, sub_eq_add_neg] using this)
    (fun p q hz hy => Prod.ext (by omega) (by omega))
  unfold Ly Lx Lz
  omega

-- Exact bound `(a n - 1)^2 + 3 < 12 * n` for all `n ≥ 1`!
private lemma a_sq_lt (n : ℕ) (hn : 1 ≤ n) : (a n - 1) ^ 2 + 3 < 12 * n := by
  by_cases hn1 : n = 1
  · subst hn1
    have ha1 : a 1 = 3 := by
      unfold a; simp [Finset.range_one, spiral]
    rw [ha1]; omega
  have ⟨hk1, h1, h2⟩ := ring_spec (n - 1) (by omega)
  set k : ℕ := ring (n - 1)
  have hkZ : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk1
  have hsub : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Nat.cast_sub hk1
  set j : ℤ := ((n - 1 : ℕ) : ℤ) - 3 * (k : ℤ) * ((k : ℤ) - 1) - 1
  have hj_lo : 0 ≤ j := by
    have hZ : ((3 * k * (k - 1) : ℕ) : ℤ) < ((n - 1 : ℕ) : ℤ) := by exact_mod_cast h1
    push_cast [hsub] at hZ; linarith
  have hj_hi : j ≤ 6 * (k : ℤ) - 1 := by
    have hZ : ((n - 1 : ℕ) : ℤ) ≤ ((3 * k * (k + 1) : ℕ) : ℤ) := by exact_mod_cast h2
    push_cast at hZ; nlinarith
  have hn_eq : (n : ℤ) = 3 * (k : ℤ) * ((k : ℤ) - 1) + 2 + j := by omega
  have hbound : ∀ (xlo xhi ylo yhi zlo zhi : ℤ),
      (∀ i < n, xlo ≤ (spiral i).1 ∧ (spiral i).1 ≤ xhi ∧
                ylo ≤ (spiral i).2 ∧ (spiral i).2 ≤ yhi ∧
                zlo ≤ (spiral i).1 + (spiral i).2 ∧ (spiral i).1 + (spiral i).2 ≤ zhi) →
      (a n : ℤ) ≤ (xhi - xlo + 1) + (yhi - ylo + 1) + (zhi - zlo + 1) := by
    intro xlo xhi ylo yhi zlo zhi hall
    have hcard_sub : ∀ (f : ℕ → ℤ) (lo hi : ℤ), lo ≤ hi + 1 →
        (∀ i < n, lo ≤ f i ∧ f i ≤ hi) →
        (((Finset.range n).image f).card : ℤ) ≤ hi - lo + 1 := by
      intro f lo hi hlo hf
      have hsub' : (Finset.range n).image f ⊆ Finset.Icc lo hi := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨i, hi', rfl⟩
        exact Finset.mem_Icc.mpr (hf i (Finset.mem_range.mp hi'))
      have hle := Finset.card_le_card hsub'
      rw [Int.card_Icc] at hle
      have hZ : (((Finset.range n).image f).card : ℤ) ≤ ((hi + 1 - lo).toNat : ℤ) := by
        exact_mod_cast hle
      rw [Int.toNat_of_nonneg (by omega)] at hZ
      omega
    have hx := hcard_sub (fun i => (spiral i).1) xlo xhi (by have := hall 0 (by omega); omega)
      (fun i hi => ⟨(hall i hi).1, (hall i hi).2.1⟩)
    have hy := hcard_sub (fun i => (spiral i).2) ylo yhi (by have := hall 0 (by omega); omega)
      (fun i hi => ⟨(hall i hi).2.2.1, (hall i hi).2.2.2.1⟩)
    have hz := hcard_sub (fun i => (spiral i).1 + (spiral i).2) zlo zhi
      (by have := hall 0 (by omega); omega)
      (fun i hi => ⟨(hall i hi).2.2.2.2.1, (hall i hi).2.2.2.2.2⟩)
    unfold a; push_cast; linarith
  have hpoint : ∀ i < n,
      (-((k : ℤ) - 1) ≤ (spiral i).1 ∧ (spiral i).1 ≤ (k : ℤ) - 1 ∧
       -((k : ℤ) - 1) ≤ (spiral i).2 ∧ (spiral i).2 ≤ (k : ℤ) - 1 ∧
       -((k : ℤ) - 1) ≤ (spiral i).1 + (spiral i).2 ∧ (spiral i).1 + (spiral i).2 ≤ (k : ℤ) - 1) ∨
      ∃ ji : ℤ, 0 ≤ ji ∧ ji ≤ j ∧
        spiral i =
          if ji ≤ (k : ℤ) - 1 then ((k : ℤ), 1 - (k : ℤ) + ji)
          else if ji - ((k : ℤ) - 1) ≤ (k : ℤ) then ((k : ℤ) - (ji - ((k : ℤ) - 1)), ji - ((k : ℤ) - 1))
          else if ji - ((k : ℤ) - 1) ≤ 2 * (k : ℤ) then ((k : ℤ) - (ji - ((k : ℤ) - 1)), (k : ℤ))
          else if ji - ((k : ℤ) - 1) ≤ 3 * (k : ℤ) then (-(k : ℤ), 3 * (k : ℤ) - (ji - ((k : ℤ) - 1)))
          else if ji - ((k : ℤ) - 1) ≤ 4 * (k : ℤ) then ((ji - ((k : ℤ) - 1)) - 4 * (k : ℤ), 3 * (k : ℤ) - (ji - ((k : ℤ) - 1)))
          else ((ji - ((k : ℤ) - 1)) - 4 * (k : ℤ), -(k : ℤ)) := by
    intro i hi
    by_cases hi0 : i = 0
    · left; subst hi0; simp [spiral]; omega
    have ⟨_, hri_lo, _⟩ := ring_spec i (by omega)
    by_cases hlt : ring i < k
    · left
      have hnorm := spiral_hexNorm i
      have hle : hexNorm (spiral i) ≤ (k : ℤ) - 1 := by rw [hnorm]; omega
      exact hexNorm_le_iff.mp hle
    · right
      have hri_eq : ring i = k := by
        by_contra hne
        have hge : k + 1 ≤ ring i := by omega
        have hmono := ring_mono_mul hge
        simp only [Nat.add_sub_cancel] at hmono
        have : 3 * (k + 1) * k = 3 * k * (k + 1) := by ring
        omega
      refine ⟨(i : ℤ) - 3 * (k : ℤ) * ((k : ℤ) - 1) - 1, ?_, ?_, ?_⟩
      · rw [hri_eq] at hri_lo
        have hZ : ((3 * k * (k - 1) : ℕ) : ℤ) < (i : ℤ) := by exact_mod_cast hri_lo
        push_cast [hsub] at hZ; linarith
      · omega
      · unfold spiral; simp only [hi0, ↓reduceIte, hri_eq]
  have ha_ub :
      (j < (k : ℤ) - 1 ∧ (a n : ℤ) ≤ 6 * (k : ℤ) - 2) ∨
      ((k : ℤ) - 1 ≤ j ∧ j < 2 * (k : ℤ) - 1 ∧ (a n : ℤ) ≤ 6 * (k : ℤ) - 1) ∨
      (2 * (k : ℤ) - 1 ≤ j ∧ j < 3 * (k : ℤ) - 1 ∧ (a n : ℤ) ≤ 6 * (k : ℤ)) ∨
      (3 * (k : ℤ) - 1 ≤ j ∧ j < 4 * (k : ℤ) - 1 ∧ (a n : ℤ) ≤ 6 * (k : ℤ) + 1) ∨
      (4 * (k : ℤ) - 1 ≤ j ∧ j < 5 * (k : ℤ) - 1 ∧ (a n : ℤ) ≤ 6 * (k : ℤ) + 2) ∨
      (5 * (k : ℤ) - 1 ≤ j ∧ (a n : ℤ) ≤ 6 * (k : ℤ) + 3) := by
    by_cases c0 : j < (k : ℤ) - 1
    · left; refine ⟨c0, ?_⟩
      have := hbound (-((k : ℤ) - 1)) (k : ℤ) (-((k : ℤ) - 1)) ((k : ℤ) - 1) (-((k : ℤ) - 1)) ((k : ℤ) - 1) fun i hi => by
        rcases hpoint i hi with h | ⟨ji, hji0, hji_le, hsp⟩
        · omega
        · rw [hsp]; split_ifs <;> simp <;> omega
      linarith
    by_cases c1 : j < 2 * (k : ℤ) - 1
    · right; left; refine ⟨by omega, c1, ?_⟩
      have := hbound (-((k : ℤ) - 1)) (k : ℤ) (-((k : ℤ) - 1)) ((k : ℤ) - 1) (-((k : ℤ) - 1)) (k : ℤ) fun i hi => by
        rcases hpoint i hi with h | ⟨ji, hji0, hji_le, hsp⟩
        · omega
        · rw [hsp]; split_ifs <;> simp <;> omega
      linarith
    by_cases c2 : j < 3 * (k : ℤ) - 1
    · right; right; left; refine ⟨by omega, c2, ?_⟩
      have := hbound (-((k : ℤ) - 1)) (k : ℤ) (-((k : ℤ) - 1)) (k : ℤ) (-((k : ℤ) - 1)) (k : ℤ) fun i hi => by
        rcases hpoint i hi with h | ⟨ji, hji0, hji_le, hsp⟩
        · omega
        · rw [hsp]; split_ifs <;> simp <;> omega
      linarith
    by_cases c3 : j < 4 * (k : ℤ) - 1
    · right; right; right; left; refine ⟨by omega, c3, ?_⟩
      have := hbound (-(k : ℤ)) (k : ℤ) (-((k : ℤ) - 1)) (k : ℤ) (-((k : ℤ) - 1)) (k : ℤ) fun i hi => by
        rcases hpoint i hi with h | ⟨ji, hji0, hji_le, hsp⟩
        · omega
        · rw [hsp]; split_ifs <;> simp <;> omega
      linarith
    by_cases c4 : j < 5 * (k : ℤ) - 1
    · right; right; right; right; left; refine ⟨by omega, c4, ?_⟩
      have := hbound (-(k : ℤ)) (k : ℤ) (-((k : ℤ) - 1)) (k : ℤ) (-(k : ℤ)) (k : ℤ) fun i hi => by
        rcases hpoint i hi with h | ⟨ji, hji0, hji_le, hsp⟩
        · omega
        · rw [hsp]; split_ifs <;> simp <;> omega
      linarith
    · right; right; right; right; right; refine ⟨by omega, ?_⟩
      have := hbound (-(k : ℤ)) (k : ℤ) (-(k : ℤ)) (k : ℤ) (-(k : ℤ)) (k : ℤ) fun i hi => by
        rcases hpoint i hi with h | ⟨ji, hji0, hji_le, hsp⟩
        · omega
        · rw [hsp]; split_ifs <;> simp <;> omega
      linarith
  have ha_pos : 1 ≤ a n := by
    have h0 : (0 : ℤ) ∈ (Finset.range n).image (fun i => (spiral i).2) :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    unfold a
    have := Finset.card_pos.mpr ⟨0, h0⟩
    omega
  have hZ : (((a n - 1 : ℕ) : ℤ)) ^ 2 + 3 < 12 * (n : ℤ) := by
    rw [Nat.cast_sub ha_pos, Nat.cast_one]
    rcases ha_ub with ⟨hj, ha⟩ | ⟨hj, _, ha⟩ | ⟨hj, _, ha⟩ | ⟨hj, _, ha⟩ | ⟨hj, _, ha⟩ | ⟨hj, ha⟩ <;>
      nlinarith
  exact_mod_cast hZ

private lemma main_proof :
    ∀ n : ℕ, 1 ≤ n →
      IsLeast {p : ℕ | ∃ T : Finset (ℤ × ℤ), T.card = n ∧
        (hexGraph.induce (T : Set (ℤ × ℤ))).Connected ∧ perimeter T = p} (2 * a n) := by
  intro n hn
  refine ⟨⟨S n, S_card n, S_connected n hn, S_perimeter_eq n⟩, ?_⟩
  rintro p ⟨T, hTcard, _, rfl⟩
  have hper := perimeter_ge_two_lines T
  have hiso := isoperimetric_lower T
  rw [hTcard] at hiso
  have hlt := a_sq_lt n hn
  have ha_le : a n ≤ Ly T + Lx T + Lz T := by
    by_contra hgt
    have hle : Ly T + Lx T + Lz T ≤ a n - 1 := by omega
    have hsq : (Ly T + Lx T + Lz T) ^ 2 ≤ (a n - 1) ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  omega

end OEIS_A036496_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a036496.main :=
  OEIS_A036496_Proof.main_proof
