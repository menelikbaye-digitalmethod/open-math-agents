import OMAStatements.S_mo_406928
import Mathlib

namespace OMA.Mo406928Proof

open scoped BigOperators

private def binSum (s t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range s, Nat.choose t j

private lemma binSum_zero_left (t : ℕ) : binSum 0 t = 0 := by
  simp [binSum]

private lemma binSum_one_left (t : ℕ) : binSum 1 t = 1 := by
  simp [binSum]

private lemma binSum_mono {s₁ s₂ : ℕ} (t : ℕ) (h : s₁ ≤ s₂) : binSum s₁ t ≤ binSum s₂ t :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma binSum_succ_right (s t : ℕ) :
    binSum s (t + 1) = binSum s t + binSum (s - 1) t := by
  induction s with
  | zero => simp [binSum]
  | succ s ih =>
    cases s with
    | zero => simp [binSum]
    | succ s' =>
      simp only [Nat.succ_sub_one] at ih ⊢
      have hsplit : ∀ u, binSum (s' + 2) u = binSum (s' + 1) u + Nat.choose u (s' + 1) := by
        intro u
        simp [binSum, Finset.sum_range_succ]
      have hsplit1 : binSum (s' + 1) t = binSum s' t + Nat.choose t s' := by
        simp [binSum, Finset.sum_range_succ]
      rw [hsplit (t + 1), ih, Nat.choose_succ_succ t s', hsplit t, hsplit1]
      simp only [Nat.succ_eq_add_one]
      ring

private lemma two_mul_binSum_lt (r : ℕ) : 2 * binSum r (2 * r) < 2 ^ (2 * r) := by
  let A : Finset ℕ := Finset.range r
  let B : Finset ℕ := {r}
  let C : Finset ℕ := (Finset.range r).image (fun j => 2 * r - j)
  have hsubA : A ⊆ Finset.range (2 * r + 1) := Finset.range_mono (by omega)
  have hsubB : B ⊆ Finset.range (2 * r + 1) := by
    intro x hx
    simp only [B, Finset.mem_singleton] at hx
    simp only [Finset.mem_range, hx]
    omega
  have hsubC : C ⊆ Finset.range (2 * r + 1) := by
    intro x hx
    simp only [C, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨j, hj, rfl⟩
    simp only [Finset.mem_range]
    omega
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, Finset.mem_range, B, Finset.mem_singleton] at hxA hxB
    omega
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro x hxA hxC
    simp only [A, C, Finset.mem_range, Finset.mem_image] at hxA hxC
    rcases hxC with ⟨j, hj, rfl⟩
    omega
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro x hxB hxC
    simp only [B, C, Finset.mem_singleton, Finset.mem_image, Finset.mem_range] at hxB hxC
    rcases hxC with ⟨j, hj, rfl⟩
    omega
  have hsumC : ∑ x ∈ C, Nat.choose (2 * r) x = binSum r (2 * r) := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      exact Nat.choose_symm (by omega)
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      dsimp only at heq
      omega
  have hle : ∑ x ∈ (A ∪ B) ∪ C, Nat.choose (2 * r) x ≤
      ∑ x ∈ Finset.range (2 * r + 1), Nat.choose (2 * r) x :=
    Finset.sum_le_sum_of_subset (Finset.union_subset (Finset.union_subset hsubA hsubB) hsubC)
  rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩), Finset.sum_union hAB] at hle
  simp only [B, Finset.sum_singleton] at hle
  change binSum r (2 * r) + Nat.choose (2 * r) r + ∑ x ∈ C, Nat.choose (2 * r) x ≤
    ∑ x ∈ Finset.range (2 * r + 1), Nat.choose (2 * r) x at hle
  rw [hsumC, Nat.sum_range_choose] at hle
  have hpos : 0 < Nat.choose (2 * r) r := Nat.choose_pos (by omega)
  omega

private noncomputable def badSet {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (K : Subgroup H) (t : ℕ) : Finset (Fin t → H) :=
  letI : DecidablePred (fun x : Fin t → H => K ⊔ Subgroup.closure (Set.range x) ≠ ⊤) :=
    Classical.decPred _
  Finset.univ.filter (fun x : Fin t → H => K ⊔ Subgroup.closure (Set.range x) ≠ ⊤)

private lemma badSet_top {H : Type*} [Group H] [Fintype H] [DecidableEq H] (t : ℕ) :
    badSet (⊤ : Subgroup H) t = ∅ := by
  ext x
  simp [badSet]

private lemma card_badSet_succ {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (K : Subgroup H) (t : ℕ) :
    (badSet K (t + 1)).card = ∑ a : H, (badSet (K ⊔ Subgroup.closure {a}) t).card := by
  let fcons : (Σ _ : H, Fin t → H) → (Fin (t + 1) → H) := fun p => Fin.cons p.1 p.2
  have hfcons_inj : Function.Injective fcons := by
    rintro ⟨a₁, f₁⟩ ⟨a₂, f₂⟩ h
    have h0 : a₁ = a₂ := by simpa [fcons] using congr_fun h 0
    have ht : f₁ = f₂ := by simpa [fcons] using congr_arg Fin.tail h
    simp [h0, ht]
  have hmap : badSet K (t + 1) =
      (Finset.univ.sigma fun a : H => badSet (K ⊔ Subgroup.closure {a}) t).map
        ⟨fcons, hfcons_inj⟩ := by
    ext x
    simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_sigma]
    constructor
    · intro hx
      refine ⟨⟨x 0, Fin.tail x⟩, ?_, Fin.cons_self_tail x⟩
      have hrange : Set.range x = insert (x 0) (Set.range (Fin.tail x)) := by
        rw [← Fin.cons_self_tail x]
        ext y
        simp [Fin.exists_fin_succ, Fin.tail, eq_comm]
      rw [hrange, ← Set.singleton_union, Subgroup.closure_union, ← sup_assoc] at hx
      exact hx
    · rintro ⟨⟨a, g⟩, hf, rfl⟩
      have hrange : Set.range (fcons ⟨a, g⟩) = insert a (Set.range g) := by
        ext y
        simp [fcons, eq_comm]
      change K ⊔ Subgroup.closure (Set.range (fcons ⟨a, g⟩)) ≠ ⊤
      rw [hrange, ← Set.singleton_union, Subgroup.closure_union, ← sup_assoc]
      exact hf
  rw [hmap, Finset.card_map, Finset.card_sigma]

private lemma badSet_bound {H : Type*} [Group H] [Fintype H] [DecidableEq H] :
    ∀ (t : ℕ) (K : Subgroup H),
      2 ^ t * (badSet K t).card ≤ binSum (Nat.log 2 K.index) t * (Fintype.card H) ^ t := by
  intro t
  induction t with
  | zero =>
    intro K
    by_cases hK : K = ⊤
    · subst hK
      rw [badSet_top]
      simp
    · have hne0 : K.index ≠ 0 := Subgroup.index_ne_zero_of_finite
      have hne1 : K.index ≠ 1 := fun h => hK (Subgroup.index_eq_one.mp h)
      have h2 : 2 ≤ K.index := by omega
      have hlog : 1 ≤ Nat.log 2 K.index :=
        Nat.le_log_of_pow_le (by norm_num) (by simpa using h2)
      have hbin : 1 ≤ binSum (Nat.log 2 K.index) 0 := by
        calc
          1 = binSum 1 0 := (binSum_one_left 0).symm
          _ ≤ binSum (Nat.log 2 K.index) 0 := binSum_mono 0 hlog
      have hcard : (badSet K 0).card ≤ 1 := by
        calc
          (badSet K 0).card ≤ (Finset.univ : Finset (Fin 0 → H)).card := Finset.card_le_univ _
          _ = 1 := by simp
      calc
        2 ^ 0 * (badSet K 0).card = (badSet K 0).card := by simp
        _ ≤ 1 := hcard
        _ ≤ binSum (Nat.log 2 K.index) 0 * (Fintype.card H) ^ 0 := by simpa using hbin
  | succ t ih =>
    intro K
    by_cases hK : K = ⊤
    · subst hK
      rw [badSet_top]
      simp
    · have hne0 : K.index ≠ 0 := Subgroup.index_ne_zero_of_finite
      have hne1 : K.index ≠ 1 := fun h => hK (Subgroup.index_eq_one.mp h)
      have h2 : 2 ≤ K.index := by omega
      have hs : 1 ≤ Nat.log 2 K.index :=
        Nat.le_log_of_pow_le (by norm_num) (by simpa using h2)
      rw [card_badSet_succ]
      let _ : DecidablePred (· ∈ K) := Classical.decPred _
      have hsplit : ∑ a : H, (badSet (K ⊔ Subgroup.closure {a}) t).card =
          (∑ a ∈ Finset.univ.filter (· ∈ K), (badSet (K ⊔ Subgroup.closure {a}) t).card) +
          (∑ a ∈ Finset.univ.filter (· ∉ K), (badSet (K ⊔ Subgroup.closure {a}) t).card) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ K)]
      rw [hsplit]
      have hterm1 : ∑ a ∈ Finset.univ.filter (· ∈ K),
            (badSet (K ⊔ Subgroup.closure {a}) t).card =
          (Finset.univ.filter (· ∈ K)).card * (badSet K t).card := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun a ha => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        have hle : Subgroup.closure ({a} : Set H) ≤ K := by
          rw [Subgroup.closure_le]
          simpa using ha
        rw [sup_of_le_left hle]
      have hterm2 : 2 ^ t * ∑ a ∈ Finset.univ.filter (· ∉ K),
            (badSet (K ⊔ Subgroup.closure {a}) t).card ≤
          (Finset.univ.filter (· ∉ K)).card *
            (binSum (Nat.log 2 K.index - 1) t * (Fintype.card H) ^ t) := by
        rw [Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun a ha => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        let K' := K ⊔ Subgroup.closure {a}
        have hleKK' : K ≤ K' := le_sup_left
        have hne_rel : K.subgroupOf K' ≠ ⊤ := by
          intro htop
          have haK' : a ∈ K' :=
            Subgroup.mem_sup_right (Subgroup.subset_closure (Set.mem_singleton a))
          have haK : ⟨a, haK'⟩ ∈ K.subgroupOf K' := htop.symm ▸ Subgroup.mem_top _
          exact ha haK
        have hrel0 : K.relIndex K' ≠ 0 := by
          change (K.subgroupOf K').index ≠ 0
          exact Subgroup.index_ne_zero_of_finite
        have hrel1 : K.relIndex K' ≠ 1 := by
          intro h1
          exact hne_rel (Subgroup.index_eq_one.mp h1)
        have hrel2 : 2 ≤ K.relIndex K' := by omega
        have hmul_idx : K.relIndex K' * K'.index = K.index := Subgroup.relIndex_mul_index hleKK'
        have h2idx : 2 * K'.index ≤ K.index := by
          calc
            2 * K'.index ≤ K.relIndex K' * K'.index := Nat.mul_le_mul_right _ hrel2
            _ = K.index := hmul_idx
        have hK'pos : 0 < K'.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        have hlog_le : Nat.log 2 K'.index ≤ Nat.log 2 K.index - 1 := by
          have hpow : 2 ^ (Nat.log 2 K'.index + 1) ≤ K.index := by
            rw [pow_succ']
            calc
              2 * 2 ^ Nat.log 2 K'.index ≤ 2 * K'.index :=
                Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hK'pos.ne')
              _ ≤ K.index := h2idx
          have hle1 := Nat.le_log_of_pow_le (by norm_num) hpow
          omega
        exact le_trans (ih K') (Nat.mul_le_mul_right _ (binSum_mono t hlog_le))
      let cK := (Finset.univ.filter (· ∈ K)).card
      have hcK_eq : cK = Nat.card K := by
        simp only [cK, Nat.card_eq_fintype_card]
        exact (Fintype.card_subtype (· ∈ K)).symm
      have hcK_mul : cK * K.index = Fintype.card H := by
        rw [hcK_eq, ← Nat.card_eq_fintype_card]
        exact K.card_mul_index
      have h2cK : 2 * cK ≤ Fintype.card H := by
        calc
          2 * cK = cK * 2 := Nat.mul_comm _ _
          _ ≤ cK * K.index := Nat.mul_le_mul_left _ h2
          _ = Fintype.card H := hcK_mul
      have hcK_le : cK ≤ Fintype.card H := by omega
      have hnotK : (Finset.univ.filter (· ∉ K)).card = Fintype.card H - cK := by
        have hsum_card := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset H)) (p := (· ∈ K))
        simp only [Finset.card_univ] at hsum_card
        omega
      rw [hterm1]
      rw [hnotK] at hterm2
      have hbin_le : binSum (Nat.log 2 K.index - 1) t ≤ binSum (Nat.log 2 K.index) t :=
        binSum_mono t (Nat.sub_le _ _)
      have ihK := ih K
      let h := Fintype.card H
      let A := binSum (Nat.log 2 K.index) t
      let B := binSum (Nat.log 2 K.index - 1) t
      have halg : 2 * cK * A + 2 * (h - cK) * B ≤ h * (A + B) := by
        have hcK_le' : cK ≤ h := hcK_le
        have h2cK' : (2 : ℤ) * cK ≤ h := by exact_mod_cast h2cK
        have hBA : (B : ℤ) ≤ A := by exact_mod_cast hbin_le
        zify [hcK_le']
        nlinarith
      calc
        2 ^ (t + 1) * (cK * (badSet K t).card + ∑ a ∈ Finset.univ.filter (· ∉ K),
            (badSet (K ⊔ Subgroup.closure {a}) t).card)
          = 2 * cK * (2 ^ t * (badSet K t).card) +
            2 * (2 ^ t * ∑ a ∈ Finset.univ.filter (· ∉ K),
              (badSet (K ⊔ Subgroup.closure {a}) t).card) := by ring
        _ ≤ 2 * cK * (A * h ^ t) + 2 * ((h - cK) * (B * h ^ t)) := by
            gcongr
        _ = (2 * cK * A + 2 * (h - cK) * B) * h ^ t := by ring
        _ ≤ (h * (A + B)) * h ^ t := Nat.mul_le_mul_right _ halg
        _ = (A + B) * h ^ (t + 1) := by rw [pow_succ']; ring
        _ = binSum (Nat.log 2 K.index) (t + 1) * h ^ (t + 1) := by
            rw [binSum_succ_right]

private noncomputable def goodSet {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) (m : ℕ) : Finset (Fin m → G) :=
  let _ : DecidablePred (fun x : Fin m → G => Subgroup.closure (Set.range x) = H) :=
    Classical.decPred _
  Finset.univ.filter (fun x : Fin m → G => Subgroup.closure (Set.range x) = H)

private lemma card_goodTuples_ge {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) (m : ℕ) (hm : m = 2 * Nat.log 2 (Nat.card H)) :
    (Nat.card H) ^ m ≤ 2 * (goodSet H m).card := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card] at hm ⊢
  let r := Nat.log 2 (Fintype.card H)
  have hm' : m = 2 * r := hm
  have hbad := badSet_bound (H := H) m ⊥
  have hidx : (⊥ : Subgroup H).index = Fintype.card H := by
    rw [Subgroup.index_bot, Nat.card_eq_fintype_card]
  rw [hidx] at hbad
  have hlt : 2 * binSum r (2 * r) < 2 ^ (2 * r) := two_mul_binSum_lt r
  have hHpos : 0 < (Fintype.card H) ^ m := pow_pos Fintype.card_pos m
  have h2bad_lt : 2 * (badSet (⊥ : Subgroup H) m).card < (Fintype.card H) ^ m := by
    have hmul : 2 ^ m * (2 * (badSet (⊥ : Subgroup H) m).card) < 2 ^ m * (Fintype.card H) ^ m := by
      calc
        2 ^ m * (2 * (badSet (⊥ : Subgroup H) m).card)
          = 2 * (2 ^ m * (badSet (⊥ : Subgroup H) m).card) := by ring
        _ ≤ 2 * (binSum r m * (Fintype.card H) ^ m) := Nat.mul_le_mul_left 2 hbad
        _ = (2 * binSum r (2 * r)) * (Fintype.card H) ^ m := by rw [hm']; ring
        _ < 2 ^ (2 * r) * (Fintype.card H) ^ m := Nat.mul_lt_mul_of_pos_right hlt hHpos
        _ = 2 ^ m * (Fintype.card H) ^ m := by rw [hm']
    exact Nat.lt_of_mul_lt_mul_left hmul
  let goodH : Finset (Fin m → H) :=
    Finset.univ.filter (fun x : Fin m → H => Subgroup.closure (Set.range x) = ⊤)
  have hgoodH_bad : goodH.card + (badSet (⊥ : Subgroup H) m).card = (Fintype.card H) ^ m := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m → H)))
      (p := fun x => Subgroup.closure (Set.range x) = ⊤)
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hsum
    have hbad_eq : badSet (⊥ : Subgroup H) m =
        Finset.univ.filter (fun x : Fin m → H => ¬ Subgroup.closure (Set.range x) = ⊤) := by
      ext x; simp [badSet]
    rw [← hbad_eq] at hsum
    exact hsum
  have hbij : goodH.card = (goodSet H m).card := by
    refine Finset.card_bij (fun x _ i => (x i : G)) ?_ ?_ ?_
    · intro x hx
      simp only [goodH, goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hmap : Subgroup.closure (Set.range fun i => (x i : G)) =
          (Subgroup.closure (Set.range x)).map H.subtype := by
        rw [MonoidHom.map_closure, ← Set.range_comp]
        rfl
      rw [hmap, hx]
      ext z
      simp
    · intro x₁ _ x₂ _ h
      ext i
      exact congr_fun h i
    · intro y hy
      simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hyH : ∀ i, y i ∈ H := by
        intro i
        rw [← hy]
        exact Subgroup.subset_closure (Set.mem_range_self i)
      refine ⟨fun i => ⟨y i, hyH i⟩, ?_, rfl⟩
      simp only [goodH, Finset.mem_filter, Finset.mem_univ, true_and]
      have hmap : (Subgroup.closure (Set.range fun i => (⟨y i, hyH i⟩ : H))).map H.subtype = H := by
        rw [MonoidHom.map_closure, ← Set.range_comp]
        exact hy
      apply_fun (Subgroup.comap H.subtype) at hmap
      have hcomap : Subgroup.comap H.subtype H = ⊤ := by
        ext ⟨z, hz⟩
        simp
      rw [Subgroup.comap_map_eq_self_of_injective H.subtype_injective, hcomap] at hmap
      exact hmap
  omega

theorem main_proof :
    ∀ {G : Type*} [Group G] [Finite G] (n : ℕ), 1 ≤ n →
      (Nat.card {H : Subgroup G | H.index = n} : ℝ) ≤
        (n : ℝ) ^ (2 * Real.logb 2 (Nat.card G)) := by
  intro G _ _ n hn
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hsub : Subsingleton {H : Subgroup G | H.index = 1} := by
      refine ⟨fun ⟨H₁, h₁⟩ ⟨H₂, h₂⟩ => Subtype.ext ?_⟩
      exact (Subgroup.index_eq_one.mp h₁).trans (Subgroup.index_eq_one.mp h₂).symm
    have hcard : Nat.card {H : Subgroup G | H.index = 1} ≤ 1 := by
      let _ : Fintype {H : Subgroup G | H.index = 1} := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_one_iff_subsingleton.mpr hsub
    simp only [Nat.cast_one, Real.one_rpow]
    exact_mod_cast hcard
  · let S : Finset (Subgroup G) := Finset.univ.filter (fun H : Subgroup G => H.index = n)
    have hS_eq : Nat.card {H : Subgroup G | H.index = n} = S.card := by
      rw [← Fintype.card_coe S, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeEquivRight (by simp [S]))
    rw [hS_eq]
    by_cases hEmpty : S.card = 0
    · rw [hEmpty, Nat.cast_zero]
      exact Real.rpow_nonneg (Nat.cast_nonneg n) _
    · have hS_pos : 0 < S.card := Nat.pos_of_ne_zero hEmpty
      obtain ⟨H₀, hH₀⟩ := Finset.card_pos.mp hS_pos
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hH₀
      let h : ℕ := Nat.card H₀
      have hh_mul : h * n = Fintype.card G := by
        rw [← Nat.card_eq_fintype_card, ← hH₀]
        exact H₀.card_mul_index
      have hh_pos : 0 < h := Nat.card_pos
      let r : ℕ := Nat.log 2 h
      let m : ℕ := 2 * r
      let good := fun H : Subgroup G => goodSet H m
      have hdisj : (S : Set (Subgroup G)).PairwiseDisjoint good := by
        intro H₁ _ H₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [good, goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        exact hne (hx₁.symm.trans hx₂)
      have hcard_each : ∀ H ∈ S, h ^ m ≤ 2 * (good H).card := by
        intro H hH
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hH
        have hh_eq : Nat.card H = h := by
          have hmul : Nat.card H * n = Fintype.card G := by
            rw [← Nat.card_eq_fintype_card, ← hH]
            exact H.card_mul_index
          exact Nat.eq_of_mul_eq_mul_right (by omega) (hmul.trans hh_mul.symm)
        rw [← hh_eq]
        exact card_goodTuples_ge H m (by simp only [m, r, hh_eq])
      have hsum_ge : S.card * h ^ m ≤ 2 * (S.biUnion good).card := by
        rw [Finset.card_biUnion hdisj, Finset.mul_sum]
        calc
          S.card * h ^ m = ∑ _ ∈ S, h ^ m := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ H ∈ S, 2 * (good H).card := Finset.sum_le_sum hcard_each
      have hsum_le : (S.biUnion good).card ≤ (Fintype.card G) ^ m := by
        calc
          (S.biUnion good).card ≤ (Finset.univ : Finset (Fin m → G)).card :=
            Finset.card_le_univ _
          _ = (Fintype.card G) ^ m := by simp
      have hG_pow : (Fintype.card G) ^ m = n ^ m * h ^ m := by
        rw [← hh_mul, mul_comm h n, mul_pow]
      have hhm_pos : 0 < h ^ m := pow_pos hh_pos m
      have hScard_le : S.card ≤ 2 * n ^ m := by
        have hmul : S.card * h ^ m ≤ (2 * n ^ m) * h ^ m := by
          calc
            S.card * h ^ m ≤ 2 * (S.biUnion good).card := hsum_ge
            _ ≤ 2 * (Fintype.card G) ^ m := Nat.mul_le_mul_left 2 hsum_le
            _ = (2 * n ^ m) * h ^ m := by rw [hG_pow]; ring
        exact Nat.le_of_mul_le_mul_right hmul hhm_pos
      have h2_le_n2 : 2 ≤ n ^ 2 := by
        calc
          2 ≤ n := hn2
          _ ≤ n * n := Nat.le_mul_self n
          _ = n ^ 2 := (sq n).symm
      have hScard_npow : S.card ≤ n ^ (m + 2) := by
        calc
          S.card ≤ 2 * n ^ m := hScard_le
          _ ≤ n ^ 2 * n ^ m := Nat.mul_le_mul_right _ h2_le_n2
          _ = n ^ (m + 2) := by rw [← pow_add]; ring
      have hpow_le_G : 2 ^ (r + 1) ≤ Nat.card G := by
        rw [Nat.card_eq_fintype_card, ← hh_mul, pow_succ']
        calc
          2 * 2 ^ r ≤ n * 2 ^ r := Nat.mul_le_mul_right _ hn2
          _ ≤ n * h := Nat.mul_le_mul_left n (Nat.pow_log_le_self 2 hh_pos.ne')
          _ = h * n := Nat.mul_comm _ _
      have hG_pos : (0 : ℝ) < (Nat.card G : ℝ) := by
        exact_mod_cast Nat.card_pos (α := G)
      have hr1_le_log : ((r + 1 : ℕ) : ℝ) ≤ Real.logb 2 (Nat.card G) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) hG_pos, Real.rpow_natCast]
        exact_mod_cast hpow_le_G
      have hexp : ((m + 2 : ℕ) : ℝ) ≤ 2 * Real.logb 2 (Nat.card G) := by
        have hm2 : ((m + 2 : ℕ) : ℝ) = 2 * ((r + 1 : ℕ) : ℝ) := by
          simp [m]; ring
        linarith
      calc
        (S.card : ℝ) ≤ ((n ^ (m + 2) : ℕ) : ℝ) := by exact_mod_cast hScard_npow
        _ = (n : ℝ) ^ ((m + 2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
        _ ≤ (n : ℝ) ^ (2 * Real.logb 2 (Nat.card G)) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hexp

end OMA.Mo406928Proof

theorem OMA.solution : type_of% @OMA.S_mo_406928.main := OMA.Mo406928Proof.main_proof
