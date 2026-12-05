import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2

namespace MarkovH1

structure Tm (G : Type) where
  t : ℕ
  j : ℕ
  h : G
  e : Bool

def idx {G : Type} (τ : Tm G) : ℕ := τ.t + τ.j

def valT {G M : Type} [Group M] (c : G → M) (a : ℕ → M) (τ : Tm G) : M :=
  c τ.h * (if τ.e then a (idx τ) else (a (idx τ))⁻¹) * (c τ.h)⁻¹

def wt {G : Type} (τ : Tm G) : ℚ := (1/2 : ℚ) ^ τ.t

def V {G : Type} [Group G] (F : ℕ → Set G) (a : ℕ → G) (k : ℕ) : Set G :=
  {g | ∃ L : List (Tm G), (∀ τ ∈ L, τ.h ∈ F τ.j) ∧ (L.map wt).sum < (1/2 : ℚ) ^ k ∧
    (L.map (valT id a)).prod = g}

lemma wt_nonneg {G : Type} (τ : Tm G) : 0 ≤ wt τ := by unfold wt; positivity

lemma t_gt {G : Type} (L : List (Tm G)) (k : ℕ) (hL : (L.map wt).sum < (1/2 : ℚ) ^ k) :
    ∀ τ ∈ L, k < τ.t := by
  intro τ hτ
  have h1 : wt τ ≤ (L.map wt).sum :=
    List.single_le_sum (by simpa using fun x _ => wt_nonneg x) _ (List.mem_map_of_mem hτ)
  have h2 : (1/2 : ℚ) ^ τ.t < (1/2) ^ k := lt_of_le_of_lt h1 hL
  exact (pow_lt_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).mp h2

lemma map_valT {G M N : Type} [Group M] [Group N] (φ : M →* N) (c : G → M) (a : ℕ → M)
    (τ : Tm G) : φ (valT c a τ) = valT (φ ∘ c) (φ ∘ a) τ := by
  unfold valT; cases τ.e <;> simp

lemma prod_congr {G : Type} [Group G] (a b : ℕ → G) (L : List (Tm G))
    (h : ∀ τ ∈ L, a (idx τ) = b (idx τ)) :
    (L.map (valT id a)).prod = (L.map (valT id b)).prod := by
  congr 1
  apply List.map_congr_left
  intro τ hτ
  simp [valT, h τ hτ]

lemma prod_triv {G : Type} [Group G] (F : ℕ → Set G) (a : ℕ → G) (k : ℕ)
    (ha : ∀ i, k < i → a i = 1) : ∀ g ∈ V F a k, g = 1 := by
  rintro g ⟨L, -, hw, rfl⟩
  apply List.prod_eq_one
  intro x hx
  rcases List.mem_map.mp hx with ⟨τ, hτ, rfl⟩
  have := ha (idx τ) (by have := t_gt L k hw τ hτ; unfold idx; omega)
  simp [valT, this]

lemma prod_filter {G : Type} [Group G] (a : ℕ → G) (n : ℕ) (ha : ∀ i, n < i → a i = 1)
    (L : List (Tm G)) :
    (L.map (valT id a)).prod = ((L.filter (fun τ => idx τ ≤ n)).map (valT id a)).prod := by
  induction L with
  | nil => rfl
  | cons τ L ih =>
    by_cases hτ : idx τ ≤ n
    · simp [List.filter_cons, hτ, ih]
    · have : a (idx τ) = 1 := ha _ (by omega)
      simp [List.filter_cons, hτ, ih, valT, this]

lemma wt_filter {G : Type} (p : Tm G → Bool) (L : List (Tm G)) :
    ((L.filter p).map wt).sum ≤ (L.map wt).sum := by
  induction L with
  | nil => simp
  | cons τ L ih =>
    by_cases hτ : p τ
    · simp [List.filter_cons, hτ]; linarith
    · simp [List.filter_cons, hτ]; linarith [wt_nonneg τ]

section
variable {G : Type} [Group G] (F : ℕ → Set G) (a : ℕ → G)

lemma V_anti {k k' : ℕ} (hk : k ≤ k') : V F a k' ⊆ V F a k := by
  rintro g ⟨L, h1, h2, h3⟩
  exact ⟨L, h1, lt_of_lt_of_le h2 (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk), h3⟩

lemma V_one (k : ℕ) : (1 : G) ∈ V F a k := ⟨[], by simp, by simp, rfl⟩

lemma V_mul {k : ℕ} {x y : G} (hx : x ∈ V F a (k+1)) (hy : y ∈ V F a (k+1)) :
    x * y ∈ V F a k := by
  obtain ⟨L1, h1, w1, rfl⟩ := hx
  obtain ⟨L2, h2, w2, rfl⟩ := hy
  refine ⟨L1 ++ L2, ?_, ?_, by simp⟩
  · intro τ hτ; rcases List.mem_append.mp hτ with h | h
    · exact h1 τ h
    · exact h2 τ h
  · simp only [List.map_append, List.sum_append]
    have : (1/2 : ℚ) ^ (k+1) = (1/2)^k / 2 := by ring
    linarith

def flipT (τ : Tm G) : Tm G := ⟨τ.t, τ.j, τ.h, !τ.e⟩

lemma V_inv {k : ℕ} {x : G} (hx : x ∈ V F a k) : x⁻¹ ∈ V F a k := by
  obtain ⟨L, h1, w1, rfl⟩ := hx
  refine ⟨(L.map flipT).reverse, ?_, ?_, ?_⟩
  · intro τ hτ
    simp only [List.mem_reverse, List.mem_map] at hτ
    obtain ⟨σ, hσ, rfl⟩ := hτ
    exact h1 σ hσ
  · rw [List.map_reverse, List.sum_reverse, List.map_map]
    exact w1
  · rw [List.prod_inv_reverse, List.map_reverse, List.map_map]
    congr 2
    rw [List.map_map]
    apply List.map_congr_left
    intro τ _
    obtain ⟨t, j, h, ε⟩ := τ
    cases ε <;> simp [valT, flipT, idx, mul_assoc]

def shiftT (c : G) (i : ℕ) (τ : Tm G) : Tm G := ⟨τ.t - (i+1), τ.j + i + 1, c * τ.h, τ.e⟩

lemma V_conj (e : ℕ → G) (hFc : ∀ i j h, h ∈ F j → e i * h ∈ F (j+i+1)) {k i : ℕ} {x : G}
    (hx : x ∈ V F a (k+i+1)) : e i * x * (e i)⁻¹ ∈ V F a k := by
  obtain ⟨L, h1, w1, rfl⟩ := hx
  have ht := t_gt L _ w1
  refine ⟨L.map (shiftT (e i) i), ?_, ?_, ?_⟩
  · intro τ hτ
    simp only [List.mem_map] at hτ
    obtain ⟨σ, hσ, rfl⟩ := hτ
    exact hFc i _ _ (h1 σ hσ)
  · have : L.map (wt ∘ shiftT (e i) i) = L.map (fun τ => (2:ℚ)^(i+1) * wt τ) := by
      apply List.map_congr_left
      intro τ hτ
      have := ht τ hτ
      simp only [Function.comp_apply, wt, shiftT]
      obtain ⟨d, hd⟩ : ∃ d, τ.t = d + (i+1) := ⟨τ.t - (i+1), by omega⟩
      rw [hd, Nat.add_sub_cancel, pow_add]
      have h2 : (2:ℚ)^(i+1) * (1/2)^(i+1) = 1 := by rw [← mul_pow]; norm_num
      linear_combination (-(1/2:ℚ)^d) * h2
    rw [List.map_map, this, List.sum_map_mul_left]
    have e1 : (1/2 : ℚ) ^ (k+i+1) * 2^(i+1) = (1/2)^k := by
      rw [add_assoc, pow_add, mul_assoc, ← mul_pow]; norm_num
    have : (0:ℚ) < 2^(i+1) := by positivity
    nlinarith
  · have := map_list_prod (MulAut.conj (e i)).toMonoidHom (L.map (valT id a))
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at this
    rw [this, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro τ hτ
    have := ht τ hτ
    have hi : idx (shiftT (e i) i τ) = idx τ := by simp only [idx, shiftT]; omega
    obtain ⟨t, j, h, ε⟩ := τ
    simp only [shiftT, idx] at this hi
    have hi2 : t - (i+1) + (j + i + 1) = t + j := by omega
    cases ε <;> simp [valT, shiftT, idx, hi2, mul_assoc]

end


section
variable {G : Type} [Group G] (F : ℕ → Set G)

def Pat (k n : ℕ) : Set (List (Tm G)) :=
  {L | (∀ τ ∈ L, τ.h ∈ F τ.j ∧ idx τ ≤ n) ∧ (L.map wt).sum < (1/2 : ℚ) ^ k}

lemma pat_finite (hFfin : ∀ n, (F n).Finite) (k n : ℕ) : (Pat F k n).Finite := by
  let U : Set G := ⋃ j ∈ Set.Iic n, F j
  have hU : U.Finite := (Set.finite_Iic n).biUnion fun j _ => hFfin j
  let T : Set (Tm G) := (fun p : ℕ × ℕ × G × Bool => Tm.mk p.1 p.2.1 p.2.2.1 p.2.2.2) ''
    (Set.Iic n ×ˢ Set.Iic n ×ˢ U ×ˢ Set.univ)
  have hT : T.Finite :=
    ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (hU.prod Set.finite_univ))).image _
  have := hT.to_subtype
  refine ((List.finite_length_le T (2^n)).image (List.map Subtype.val)).subset ?_
  rintro L ⟨hL, hw⟩
  have hmem : ∀ τ ∈ L, τ ∈ T := by
    intro τ hτ
    obtain ⟨h1, h2⟩ := hL τ hτ
    unfold idx at h2
    refine ⟨(τ.t, τ.j, τ.h, τ.e), ?_, rfl⟩
    simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, U, Set.mem_iUnion]
    exact ⟨by omega, by omega, τ.j, by omega, h1⟩
  have hge : ∀ τ ∈ L, (1/2 : ℚ) ^ n ≤ wt τ := by
    intro τ hτ
    have := (hL τ hτ).2
    unfold idx at this
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hlen : L.length ≤ 2 ^ n := by
    have h1 := List.card_nsmul_le_sum (L.map wt) ((1/2 : ℚ) ^ n) (by
      intro x hx; obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hx; exact hge τ hτ)
    rw [List.length_map, nsmul_eq_mul] at h1
    have h2 : (1/2 : ℚ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h3 : (L.length : ℚ) * (1/2) ^ n < 1 := by linarith
    have h4 : (L.length : ℚ) < 2 ^ n := by
      have h5 : (2:ℚ)^n * (1/2)^n = 1 := by rw [← mul_pow]; norm_num
      have h6 : (0:ℚ) < 2^n := by positivity
      nlinarith
    exact_mod_cast h4.le
  lift L to List T using hmem
  exact ⟨L, by simpa using hlen, rfl⟩

lemma key (e : ℕ → G)
    (hM : ∀ S : Finset (FreeGroup (Option G)),
      (∀ w ∈ S, FreeGroup.lift (fun o : Option G => o.getD 1) w ≠ 1) →
      ∃ g : G, g ≠ 1 ∧ ∀ w ∈ S, FreeGroup.lift (fun o : Option G => o.getD g) w ≠ 1)
    (hFfin : ∀ n, (F n).Finite) (n : ℕ) (s : ℕ → G) (hs : ∀ i, n ≤ i → s i = 1)
    (hJ : ∀ k, e k ≠ 1 → e k ∉ V F s k) :
    ∃ x : G, x ≠ 1 ∧ ∀ k, e k ≠ 1 → e k ∉ V F (Function.update s n x) k := by
  classical
  let sym : ℕ → FreeGroup (Option G) := fun i =>
    if i = n then FreeGroup.of none else FreeGroup.of (some (s i))
  let c : G → FreeGroup (Option G) := fun g => FreeGroup.of (some g)
  let word : ℕ → List (Tm G) → FreeGroup (Option G) := fun k L =>
    (c (e k))⁻¹ * (L.map (valT c sym)).prod
  have hev : ∀ y k L, FreeGroup.lift (fun o : Option G => o.getD y) (word k L) =
      (e k)⁻¹ * (L.map (valT id (Function.update s n y))).prod := by
    intro y k L
    simp only [word, map_mul, map_inv, map_list_prod, List.map_map]
    congr 2
    · simp [c]
    · apply List.map_congr_left
      intro τ _
      rw [Function.comp_apply, map_valT]
      congr 1
      · funext g; simp [c]
      · funext i
        simp only [Function.comp_apply, sym, Function.update_apply]
        split_ifs <;> simp
  let W : Set (FreeGroup (Option G)) :=
    ⋃ k ∈ {k | k ≤ n ∧ e k ≠ 1}, word k '' Pat F k n
  have hW : W.Finite :=
    ((Set.finite_Iic n).subset (fun k hk => hk.1)).biUnion fun k _ =>
      (pat_finite F hFfin k n).image _
  obtain ⟨g, hg1, hg⟩ := hM hW.toFinset (by
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    simp only [W, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq] at hw
    obtain ⟨k, ⟨_, hek⟩, L, hL, rfl⟩ := hw
    rw [hev, Function.update_eq_self_iff.mpr (hs n le_rfl).symm]
    intro h
    apply hJ k hek
    exact ⟨L, fun τ hτ => (hL.1 τ hτ).1, hL.2, (inv_mul_eq_one.mp h).symm⟩)
  refine ⟨g, hg1, fun k hek hmem => ?_⟩
  by_cases hkn : n < k
  · apply hek
    refine prod_triv F _ k (fun i hi => ?_) _ hmem
    rw [Function.update_of_ne (by omega)]
    exact hs i (by omega)
  · obtain ⟨L, hLF, hLw, hLv⟩ := hmem
    have hup : ∀ i, n < i → Function.update s n g i = 1 := fun i hi => by
      rw [Function.update_of_ne (by omega)]; exact hs i (by omega)
    have hL' : L.filter (fun τ => decide (idx τ ≤ n)) ∈ Pat F k n := by
      refine ⟨fun τ hτ => ?_, lt_of_le_of_lt (wt_filter _ L) hLw⟩
      rw [List.mem_filter] at hτ
      exact ⟨hLF τ hτ.1, by simpa using hτ.2⟩
    apply hg (word k (L.filter (fun τ => decide (idx τ ≤ n))))
    · rw [Set.Finite.mem_toFinset]
      simp only [W, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨k, ⟨by omega, hek⟩, _, hL', rfl⟩
    · rw [hev, ← prod_filter _ n hup L, hLv, inv_mul_cancel]

end

end MarkovH1

theorem OMA.solution : OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2.H1 := by
  intro G _ _ hM
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat G
  let F : ℕ → Set G := fun n => Nat.rec (motive := fun _ => Set G) {1}
    (fun m Fm => Fm ∪ Set.image2 (fun i h => e i * h) (Set.Iic m) Fm) n
  have hFs : ∀ m, F (m+1) = F m ∪ Set.image2 (fun i h => e i * h) (Set.Iic m) (F m) :=
    fun m => rfl
  have hFmono : Monotone F := monotone_nat_of_le_succ fun m => by
    rw [hFs]; exact Set.subset_union_left
  have hFfin : ∀ n, (F n).Finite := by
    intro n
    induction n with
    | zero => exact Set.finite_singleton 1
    | succ m ih => rw [hFs]; exact ih.union (Set.Finite.image2 _ (Set.finite_Iic m) ih)
  have hFc : ∀ i j h, h ∈ F j → e i * h ∈ F (j+i+1) := by
    intro i j h hh
    rw [hFs]
    right
    exact Set.mem_image2_of_mem (Set.mem_Iic.mpr (by omega)) (hFmono (by omega) hh)
  have hF1 : (1 : G) ∈ F 0 := Set.mem_singleton 1
  let P : ℕ → (ℕ → G) → G → Prop := fun n s x =>
    x ≠ 1 ∧ ∀ k, e k ≠ 1 → e k ∉ MarkovH1.V F (Function.update s n x) k
  let next : ℕ → (ℕ → G) → G := fun n s =>
    if h : ∃ x, P n s x then Classical.choose h else 1
  let st : ℕ → ℕ → G := fun n => Nat.rec (motive := fun _ => ℕ → G) (fun _ => 1)
    (fun m s => Function.update s m (next m s)) n
  have hsts : ∀ n, st (n+1) = Function.update (st n) n (next n (st n)) := fun n => rfl
  let a : ℕ → G := fun n => next n (st n)
  have hst1 : ∀ n i, n ≤ i → st n i = 1 := by
    intro n
    induction n with
    | zero => intro i _; rfl
    | succ m ih =>
      intro i hi
      rw [hsts, Function.update_of_ne (by omega)]
      exact ih i (by omega)
  have hsta : ∀ n i, i < n → st n i = a i := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i hi
      rw [hsts]
      by_cases him : i = m
      · subst him; rw [Function.update_self]
      · rw [Function.update_of_ne him]; exact ih i (by omega)
  have hJ0 : ∀ n k, e k ≠ 1 → e k ∉ MarkovH1.V F (st n) k := by
    intro n
    induction n with
    | zero => intro k hk hmem; exact hk (MarkovH1.prod_triv F _ k (fun i _ => rfl) _ hmem)
    | succ m ih =>
      have hex := MarkovH1.key F e hM hFfin m _ (hst1 m) ih
      have hP : P m (st m) (next m (st m)) := by
        have hex2 : ∃ x, P _ _ x := hex; simp only [next]; rw [dif_pos hex2]; exact Classical.choose_spec hex2
      rw [hsts]; exact hP.2
  have ha1 : ∀ n, a n ≠ 1 := by
    intro n
    have hex := MarkovH1.key F e hM hFfin n _ (hst1 n) (hJ0 n)
    have hP : P n (st n) (next n (st n)) := by
      have hex2 : ∃ x, P _ _ x := hex; simp only [next]; rw [dif_pos hex2]; exact Classical.choose_spec hex2
    exact hP.1
  let B : GroupFilterBasis G :=
    { sets := Set.range (MarkovH1.V F a)
      nonempty := ⟨_, 0, rfl⟩
      inter_sets := by
        rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
        exact ⟨_, ⟨max i j, rfl⟩, fun x hx =>
          ⟨MarkovH1.V_anti F a (le_max_left i j) hx, MarkovH1.V_anti F a (le_max_right i j) hx⟩⟩
      one' := by
        rintro _ ⟨k, rfl⟩
        exact MarkovH1.V_one F a k
      mul' := by
        rintro _ ⟨k, rfl⟩
        refine ⟨_, ⟨k+1, rfl⟩, fun z hz => ?_⟩
        obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hz
        exact MarkovH1.V_mul F a hx hy
      inv' := by
        rintro _ ⟨k, rfl⟩
        exact ⟨_, ⟨k, rfl⟩, fun x hx => MarkovH1.V_inv F a hx⟩
      conj' := by
        rintro x₀ _ ⟨k, rfl⟩
        obtain ⟨i, rfl⟩ := he x₀
        exact ⟨_, ⟨k+i+1, rfl⟩, fun x hx => MarkovH1.V_conj F a e hFc hx⟩ }
  letI : TopologicalSpace G := B.topology
  haveI : IsTopologicalGroup G := B.isTopologicalGroup
  have hnhds : ∀ k, MarkovH1.V F a k ∈ nhds (1 : G) := fun k => by
    rw [B.nhds_one_eq, FilterBasis.mem_filter_iff]
    exact ⟨_, ⟨k, rfl⟩, subset_rfl⟩
  have hT2 : T2Space G := by
    apply IsTopologicalGroup.t2Space_of_one_sep
    intro x hx
    obtain ⟨k, rfl⟩ := he x
    refine ⟨_, hnhds k, ?_⟩
    rintro ⟨L, hLF, hLw, hLv⟩
    have hlt : ∀ τ ∈ L, MarkovH1.idx τ < (L.map MarkovH1.idx).sum + 1 := fun τ hτ =>
      Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map_of_mem hτ))
    apply hJ0 ((L.map MarkovH1.idx).sum + 1) k hx
    refine ⟨L, hLF, hLw, ?_⟩
    rw [MarkovH1.prod_congr _ a L (fun τ hτ => hsta _ _ (hlt τ hτ))]
    exact hLv
  have hnd : ¬ DiscreteTopology G := by
    intro hdisc
    have h1 : ({1} : Set G) ∈ nhds (1 : G) := by
      rw [nhds_discrete G]
      exact Filter.mem_pure.mpr rfl
    rw [B.nhds_one_eq, FilterBasis.mem_filter_iff] at h1
    rcases h1 with ⟨_, ⟨k, rfl⟩, hsub⟩
    apply ha1 (k+1)
    apply hsub
    refine ⟨[⟨k+1, 0, 1, true⟩], by simpa using hF1, ?_, by simp [MarkovH1.valT, MarkovH1.idx]⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, MarkovH1.wt]
    exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
  exact ⟨B.topology, B.isTopologicalGroup, hT2, hnd⟩
