import OMAStatements.S_arxiv_1902_00840

/-!
# SSGP topologies on free groups of infinite rank

We construct a countable metrizable ASSGP topological group `H` containing `FreeGroup ℕ`
(dyadic locally-constant functions from the Cantor space `ℕ → Bool` to `FreeGroup ℕ`
equipped with the bi-invariant support-measure metric), and then embed `FreeGroup (ι × ℕ)`
into the product `E → H` (where `E = Finset (ι × ℕ)`) following the coordinate-encoding
reduction of Shakhmatov and Yanez (arXiv:1902.00840, Section 8).
-/

universe u

namespace OMA.Arxiv190200840Proof

open OMA.S_arxiv_1902_00840

private abbrev FG := FreeGroup ℕ

private def DependsOn (m : ℕ) (f : (ℕ → Bool) → FG) : Prop :=
  ∀ x y : ℕ → Bool, (∀ i < m, x i = y i) → f x = f y

private def extend {m : ℕ} (v : Fin m → Bool) : ℕ → Bool :=
  fun i => if h : i < m then v ⟨i, h⟩ else false

private lemma extend_apply_lt {m : ℕ} (v : Fin m → Bool) {i : ℕ} (hi : i < m) :
    extend v i = v ⟨i, hi⟩ := by
  simp [extend, hi]

private lemma dependsOn_mono {m₁ m₂ : ℕ} {f : (ℕ → Bool) → FG} (h : DependsOn m₁ f)
    (hle : m₁ ≤ m₂) : DependsOn m₂ f :=
  fun x y hxy => h x y (fun i hi => hxy i (lt_of_lt_of_le hi hle))

private def HSubgroup : Subgroup ((ℕ → Bool) → FG) where
  carrier := {f | ∃ m, DependsOn m f}
  one_mem' := ⟨0, fun _ _ _ => rfl⟩
  mul_mem' := by
    rintro f g ⟨m₁, hf⟩ ⟨m₂, hg⟩
    refine ⟨max m₁ m₂, fun x y hxy => ?_⟩
    show f x * g x = f y * g y
    rw [hf x y (fun i hi => hxy i (lt_of_lt_of_le hi (le_max_left _ _))),
      hg x y (fun i hi => hxy i (lt_of_lt_of_le hi (le_max_right _ _)))]
  inv_mem' := by
    rintro f ⟨m, hf⟩
    refine ⟨m, fun x y hxy => ?_⟩
    show (f x)⁻¹ = (f y)⁻¹
    rw [hf x y hxy]

private abbrev H := HSubgroup

private instance instCountableFG : Countable FG :=
  Function.Surjective.countable (f := FreeGroup.mk) (fun x => ⟨x.toWord, FreeGroup.mk_toWord⟩)

private lemma dependsOn_eq_of_extend {m : ℕ} {f g : (ℕ → Bool) → FG}
    (hf : DependsOn m f) (hg : DependsOn m g)
    (heq : ∀ v : Fin m → Bool, f (extend v) = g (extend v)) : f = g := by
  funext x
  let v : Fin m → Bool := fun i => x i.val
  have hx : ∀ i < m, x i = extend v i := fun i hi => by
    rw [extend_apply_lt v hi]
  rw [hf x (extend v) hx, hg x (extend v) hx, heq v]

private instance instCountableH : Countable H := by
  let encode : H → Σ m : ℕ, (Fin m → Bool) → FG :=
    fun f => ⟨f.2.choose, fun v => f.1 (extend v)⟩
  have hinj : Function.Injective encode := by
    intro f g h
    have aux : ∀ {m₁ m₂ : ℕ} {f₁ f₂ : (ℕ → Bool) → FG},
        DependsOn m₁ f₁ → DependsOn m₂ f₂ →
        (⟨m₁, fun v => f₁ (extend v)⟩ : Σ m : ℕ, (Fin m → Bool) → FG) =
          ⟨m₂, fun v => f₂ (extend v)⟩ → f₁ = f₂ := by
      intro m₁ m₂ f₁ f₂ hf₁ hf₂ he
      have hm : m₁ = m₂ := congrArg Sigma.fst he
      subst hm
      have hfun : (fun v : Fin m₁ → Bool => f₁ (extend v)) = (fun v => f₂ (extend v)) :=
        eq_of_heq (Sigma.mk.inj he).2
      exact dependsOn_eq_of_extend hf₁ hf₂ (fun v => congrFun hfun v)
    exact Subtype.ext (aux f.2.choose_spec g.2.choose_spec h)
  exact Function.Injective.countable hinj

private noncomputable def suppCard (m : ℕ) (f : (ℕ → Bool) → FG) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v : Fin m → Bool => f (extend v) ≠ 1)).card

private lemma suppCard_succ {m : ℕ} {f : (ℕ → Bool) → FG} (hf : DependsOn m f) :
    suppCard (m + 1) f = 2 * suppCard m f := by
  classical
  unfold suppCard
  let S₁ := Finset.univ.filter (fun v : Fin (m + 1) → Bool => f (extend v) ≠ 1)
  let S₀ := Finset.univ.filter (fun v : Fin m → Bool => f (extend v) ≠ 1)
  let T := S₀ ×ˢ (Finset.univ : Finset Bool)
  have hcard : S₁.card = T.card := by
    refine Finset.card_bij (fun v _ => (fun i : Fin m => v i.castSucc, v (Fin.last m))) ?_ ?_ ?_
    · intro v hv
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [T, S₀, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      have hagree : ∀ i < m, extend v i = extend (fun j : Fin m => v j.castSucc) i := by
        intro i hi
        rw [extend_apply_lt v (Nat.lt_succ_of_lt hi), extend_apply_lt _ hi]
        rfl
      rwa [← hf _ _ hagree]
    · intro v₁ _ v₂ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      funext i
      refine Fin.lastCases ?_ ?_ i
      · exact h2
      · intro j
        exact congrFun h1 j
    · rintro ⟨w, b⟩ hwb
      simp only [T, S₀, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
        and_true] at hwb
      let v : Fin (m + 1) → Bool := fun i => if h : i.val < m then w ⟨i.val, h⟩ else b
      refine ⟨v, ?_, ?_⟩
      · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
        have hagree : ∀ i < m, extend v i = extend w i := by
          intro i hi
          rw [extend_apply_lt v (Nat.lt_succ_of_lt hi), extend_apply_lt w hi]
          exact dif_pos hi
        rwa [hf _ _ hagree]
      · exact Prod.ext (funext fun i => dif_pos i.isLt) (dif_neg (Nat.lt_irrefl m))
  rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]

private noncomputable def muAt (m : ℕ) (f : (ℕ → Bool) → FG) : ℝ :=
  (suppCard m f : ℝ) / (2 : ℝ) ^ m

private lemma muAt_succ {m : ℕ} {f : (ℕ → Bool) → FG} (hf : DependsOn m f) :
    muAt (m + 1) f = muAt m f := by
  unfold muAt
  rw [suppCard_succ hf, Nat.cast_mul, Nat.cast_ofNat, pow_succ']
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  field_simp [h2]

private lemma muAt_eq_of_le {m₁ m₂ : ℕ} {f : (ℕ → Bool) → FG}
    (hf : DependsOn m₁ f) (hle : m₁ ≤ m₂) : muAt m₂ f = muAt m₁ f := by
  induction m₂, hle using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [muAt_succ (dependsOn_mono hf hk), ih]

private lemma muAt_eq {m₁ m₂ : ℕ} {f : (ℕ → Bool) → FG}
    (h1 : DependsOn m₁ f) (h2 : DependsOn m₂ f) : muAt m₁ f = muAt m₂ f := by
  rw [← muAt_eq_of_le h1 (le_max_left m₁ m₂), muAt_eq_of_le h2 (le_max_right m₁ m₂)]

private noncomputable def mu (f : H) : ℝ :=
  muAt f.2.choose f.1

private lemma mu_eq {f : H} {m : ℕ} (hm : DependsOn m f.1) : mu f = muAt m f.1 :=
  muAt_eq f.2.choose_spec hm

private lemma mu_nonneg (f : H) : 0 ≤ mu f := by
  unfold mu muAt
  positivity

private lemma mu_one : mu 1 = 0 := by
  rw [mu_eq (m := 0) (fun _ _ _ => rfl)]
  unfold muAt suppCard
  simp

private lemma mu_eq_zero_iff (f : H) : mu f = 0 ↔ f = 1 := by
  constructor
  · intro h0
    let m := f.2.choose
    have hm : DependsOn m f.1 := f.2.choose_spec
    rw [mu_eq hm] at h0
    unfold muAt at h0
    have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hcard0 : (suppCard m f.1 : ℝ) = 0 := (div_eq_zero_iff.mp h0).resolve_right hpow.ne'
    have hcard : suppCard m f.1 = 0 := Nat.cast_eq_zero.mp hcard0
    classical
    unfold suppCard at hcard
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
    apply Subtype.ext
    exact dependsOn_eq_of_extend hm (fun _ _ _ => rfl) (fun v => by
      have hv := hcard (Finset.mem_univ v)
      simpa using hv)
  · rintro rfl
    exact mu_one

private lemma mu_inv (f : H) : mu f⁻¹ = mu f := by
  let m := f.2.choose
  have hm : DependsOn m f.1 := f.2.choose_spec
  have hmi : DependsOn m (f⁻¹ : H).1 := fun x y hxy => by
    change (f.1 x)⁻¹ = (f.1 y)⁻¹
    rw [hm x y hxy]
  rw [mu_eq hmi, mu_eq hm]
  unfold muAt suppCard
  congr 1
  exact_mod_cast congrArg Finset.card (by
    classical
    ext v
    simp)

private lemma mu_mul_le (f g : H) : mu (f * g) ≤ mu f + mu g := by
  let m := max f.2.choose g.2.choose
  have hf : DependsOn m f.1 := dependsOn_mono f.2.choose_spec (le_max_left _ _)
  have hg : DependsOn m g.1 := dependsOn_mono g.2.choose_spec (le_max_right _ _)
  have hfg : DependsOn m (f * g : H).1 := fun x y hxy => by
    change f.1 x * g.1 x = f.1 y * g.1 y
    rw [hf x y hxy, hg x y hxy]
  rw [mu_eq hfg, mu_eq hf, mu_eq hg]
  unfold muAt
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← Nat.cast_add]
  exact_mod_cast (by
    classical
    unfold suppCard
    have hsub :
        Finset.univ.filter (fun v : Fin m → Bool => (f * g : H).1 (extend v) ≠ 1) ⊆
          Finset.univ.filter (fun v : Fin m → Bool => f.1 (extend v) ≠ 1) ∪
          Finset.univ.filter (fun v : Fin m → Bool => g.1 (extend v) ≠ 1) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hv ⊢
      by_contra h
      push Not at h
      apply hv
      change f.1 (extend v) * g.1 (extend v) = 1
      rw [h.1, h.2, mul_one]
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _) :
      suppCard m (f * g : H).1 ≤ suppCard m f.1 + suppCard m g.1)

private lemma mu_conj (h f : H) : mu (h * f * h⁻¹) = mu f := by
  let m := max h.2.choose f.2.choose
  have hh : DependsOn m h.1 := dependsOn_mono h.2.choose_spec (le_max_left _ _)
  have hf : DependsOn m f.1 := dependsOn_mono f.2.choose_spec (le_max_right _ _)
  have hconj : DependsOn m (h * f * h⁻¹ : H).1 := fun x y hxy => by
    change h.1 x * f.1 x * (h.1 x)⁻¹ = h.1 y * f.1 y * (h.1 y)⁻¹
    rw [hh x y hxy, hf x y hxy]
  rw [mu_eq hconj, mu_eq hf]
  unfold muAt suppCard
  congr 1
  exact_mod_cast congrArg Finset.card (by
    classical
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change h.1 (extend v) * f.1 (extend v) * (h.1 (extend v))⁻¹ ≠ 1 ↔ f.1 (extend v) ≠ 1
    constructor <;> intro hne heq <;> apply hne
    · rw [heq, mul_one, mul_inv_cancel]
    · have h1 := congrArg (fun z => (h.1 (extend v))⁻¹ * z * h.1 (extend v)) heq
      simpa [mul_assoc] using h1)

private noncomputable instance instMetricSpaceH : MetricSpace H where
  dist f g := mu (f⁻¹ * g)
  dist_self f := by simp [mu_one]
  dist_comm f g := by
    have : (f⁻¹ * g)⁻¹ = g⁻¹ * f := by group
    rw [← mu_inv, this]
  dist_triangle f g h := by
    have : f⁻¹ * h = (f⁻¹ * g) * (g⁻¹ * h) := by group
    rw [this]
    exact mu_mul_le _ _
  eq_of_dist_eq_zero {f g} h := by
    have h1 : f⁻¹ * g = 1 := (mu_eq_zero_iff _).mp h
    exact inv_mul_eq_one.mp h1

private lemma dist_mul_le (f₁ g₁ f₂ g₂ : H) :
    dist (f₁ * g₁) (f₂ * g₂) ≤ dist f₁ f₂ + dist g₁ g₂ := by
  change mu ((f₁ * g₁)⁻¹ * (f₂ * g₂)) ≤ mu (f₁⁻¹ * f₂) + mu (g₁⁻¹ * g₂)
  have heq : (f₁ * g₁)⁻¹ * (f₂ * g₂) = (g₁⁻¹ * (f₁⁻¹ * f₂) * (g₁⁻¹)⁻¹) * (g₁⁻¹ * g₂) := by
    group
  rw [heq]
  exact (mu_mul_le _ _).trans (by rw [mu_conj])

private lemma dist_inv_eq (f g : H) : dist f⁻¹ g⁻¹ = dist f g := by
  change mu ((f⁻¹)⁻¹ * g⁻¹) = mu (f⁻¹ * g)
  have h1 : (f⁻¹)⁻¹ * g⁻¹ = g * (g⁻¹ * f) * g⁻¹ := by group
  rw [h1, mu_conj]
  have h2 : (g⁻¹ * f)⁻¹ = f⁻¹ * g := by group
  rw [← mu_inv, h2]

private instance instTopologicalGroupH : IsTopologicalGroup H where
  continuous_mul := by
    rw [Metric.continuous_iff]
    intro p ε hε
    refine ⟨ε / 2, half_pos hε, fun q hq => ?_⟩
    have h1 : dist q.1 p.1 < ε / 2 := (le_max_left _ _).trans_lt hq
    have h2 : dist q.2 p.2 < ε / 2 := (le_max_right _ _).trans_lt hq
    have hle := dist_mul_le q.1 q.2 p.1 p.2
    linarith
  continuous_inv := by
    rw [Metric.continuous_iff]
    intro f ε hε
    refine ⟨ε, hε, fun g hg => ?_⟩
    rwa [dist_inv_eq]

private lemma list_ofFn_prod_eq_of_unique {G : Type*} [Group G] {n : ℕ}
    (f : Fin n → G) (i₀ : Fin n) (h : ∀ i, i ≠ i₀ → f i = 1) :
    (List.ofFn f).prod = f i₀ := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    cases i₀ using Fin.cases with
    | zero =>
      have htail : List.ofFn (fun j : Fin n => f j.succ) = List.replicate n 1 := by
        apply List.ext_getElem
        · simp
        · intro k hk1 hk2
          simp only [List.getElem_ofFn, List.getElem_replicate]
          exact h (Fin.succ ⟨k, by simp at hk1; omega⟩) (Fin.succ_ne_zero _)
      rw [htail, List.prod_replicate, one_pow, mul_one]
    | succ j₀ =>
      have h0 : f 0 = 1 := h 0 (Fin.succ_ne_zero j₀).symm
      rw [h0, one_mul]
      exact ih (fun j => f j.succ) j₀ (fun j hj => h j.succ (fun heq => hj (Fin.succ_inj.mp heq)))

private noncomputable def piece (r : ℕ) (f : H) (w : Fin r → Bool) : H :=
  ⟨fun x => if ∀ i : Fin r, x i.val = w i then f.1 x else 1, by
    refine ⟨max f.2.choose r, fun x y hxy => ?_⟩
    have hw : (∀ i : Fin r, x i.val = w i) ↔ (∀ i : Fin r, y i.val = w i) := by
      constructor <;> intro h i
      · rw [← hxy i.val (lt_of_lt_of_le i.isLt (le_max_right _ _))]; exact h i
      · rw [hxy i.val (lt_of_lt_of_le i.isLt (le_max_right _ _))]; exact h i
    dsimp only
    by_cases hx : ∀ i : Fin r, x i.val = w i
    · have hy : ∀ i : Fin r, y i.val = w i := hw.mp hx
      rw [if_pos hx, if_pos hy]
      exact f.2.choose_spec x y (fun i hi => hxy i (lt_of_lt_of_le hi (le_max_left _ _)))
    · have hy : ¬ ∀ i : Fin r, y i.val = w i := fun h => hx (hw.mpr h)
      rw [if_neg hx, if_neg hy]⟩

private lemma piece_zpow_apply (r : ℕ) (f : H) (w : Fin r → Bool) (z : ℤ) (x : ℕ → Bool) :
    ((piece r f w) ^ z).1 x = ((piece r f w).1 x) ^ z := by
  have h1 : ∀ (a : H) (n : ℕ), (a ^ n).1 x = (a.1 x) ^ n := by
    intro a n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact congrArg (· * a.1 x) ih
  cases z with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using h1 (piece r f w) n
  | negSucc n =>
    simp only [zpow_negSucc]
    change ((piece r f w ^ (n + 1)).1 x)⁻¹ = _
    rw [h1]

private lemma piece_zpow_mu_le (r : ℕ) (f : H) (w : Fin r → Bool) (z : ℤ) :
    mu ((piece r f w) ^ z) ≤ 1 / (2 : ℝ) ^ r := by
  let m := max f.2.choose r
  have hm_r : r ≤ m := le_max_right _ _
  have hdep : DependsOn m ((piece r f w) ^ z).1 := by
    intro x y hxy
    rw [piece_zpow_apply, piece_zpow_apply]
    congr 1
    have hpf : DependsOn m (piece r f w).1 := by
      intro x' y' hxy'
      have hw : (∀ i : Fin r, x' i.val = w i) ↔ (∀ i : Fin r, y' i.val = w i) := by
        constructor <;> intro h i
        · rw [← hxy' i.val (lt_of_lt_of_le i.isLt hm_r)]; exact h i
        · rw [hxy' i.val (lt_of_lt_of_le i.isLt hm_r)]; exact h i
      show (if ∀ i : Fin r, x' i.val = w i then f.1 x' else 1) =
        (if ∀ i : Fin r, y' i.val = w i then f.1 y' else 1)
      by_cases hx' : ∀ i : Fin r, x' i.val = w i
      · rw [if_pos hx', if_pos (hw.mp hx')]
        exact f.2.choose_spec x' y' (fun i hi => hxy' i (lt_of_lt_of_le hi (le_max_left _ _)))
      · rw [if_neg hx', if_neg (fun h => hx' (hw.mpr h))]
    exact hpf x y hxy
  rw [mu_eq hdep]
  unfold muAt
  have hcard : suppCard m ((piece r f w) ^ z).1 ≤ 2 ^ (m - r) := by
    classical
    unfold suppCard
    let S := Finset.univ.filter (fun v : Fin m → Bool => ((piece r f w) ^ z).1 (extend v) ≠ 1)
    let proj : (Fin m → Bool) → (Fin (m - r) → Bool) :=
      fun v j => v ⟨r + j.val, by omega⟩
    have hinj : Set.InjOn proj (S : Set (Fin m → Bool)) := by
      intro v₁ hv₁ v₂ hv₂ hEq
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      have hw1 : ∀ i : Fin r, v₁ ⟨i.val, lt_of_lt_of_le i.isLt hm_r⟩ = w i := by
        by_contra h
        apply hv₁
        rw [piece_zpow_apply]
        have hnot : ¬ ∀ i : Fin r, extend v₁ i.val = w i := by
          intro hall
          apply h
          intro i
          simpa [extend_apply_lt v₁ (lt_of_lt_of_le i.isLt hm_r)] using hall i
        show (if ∀ i : Fin r, extend v₁ i.val = w i then f.1 (extend v₁) else 1) ^ z = 1
        simp [hnot]
      have hw2 : ∀ i : Fin r, v₂ ⟨i.val, lt_of_lt_of_le i.isLt hm_r⟩ = w i := by
        by_contra h
        apply hv₂
        rw [piece_zpow_apply]
        have hnot : ¬ ∀ i : Fin r, extend v₂ i.val = w i := by
          intro hall
          apply h
          intro i
          simpa [extend_apply_lt v₂ (lt_of_lt_of_le i.isLt hm_r)] using hall i
        show (if ∀ i : Fin r, extend v₂ i.val = w i then f.1 (extend v₂) else 1) ^ z = 1
        simp [hnot]
      funext i
      by_cases hir : i.val < r
      · exact (hw1 ⟨i.val, hir⟩).trans (hw2 ⟨i.val, hir⟩).symm
      · have hi : i.val < m := i.isLt
        have hj : i.val - r < m - r := by omega
        have hstep := congrFun hEq ⟨i.val - r, hj⟩
        have heqi : (⟨r + (i.val - r), by omega⟩ : Fin m) = i :=
          Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hir))
        simpa [proj, heqi] using hstep
    have hle := Finset.card_le_card_of_injOn proj (fun _ _ => Finset.mem_univ _) hinj
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
    exact hle
  have hcast : (suppCard m ((piece r f w) ^ z).1 : ℝ) ≤ (2 : ℝ) ^ (m - r) := by
    exact_mod_cast hcard
  have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - r) * (2 : ℝ) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hm_r]
  rw [hpow]
  have h1 : (0 : ℝ) < (2 : ℝ) ^ (m - r) := by positivity
  have h2 : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  rw [div_le_div_iff₀ (mul_pos h1 h2) h2]
  nlinarith

private noncomputable def cylEquiv (r : ℕ) : Fin (2 ^ r) ≃ (Fin r → Bool) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

private noncomputable def splitH (r : ℕ) (f : H) (i : Fin (2 ^ r)) : H :=
  piece r f (cylEquiv r i)

private lemma list_prod_eval_H {l : List H} (x : ℕ → Bool) :
    (l.prod).1 x = (l.map (fun g : H => g.1 x)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons]
    exact congrArg (a.1 x * ·) ih

private lemma splitH_prod (r : ℕ) (f : H) : (List.ofFn (splitH r f)).prod = f := by
  apply Subtype.ext
  funext x
  rw [list_prod_eval_H, List.map_ofFn]
  let w₀ : Fin r → Bool := fun i => x i.val
  let i₀ : Fin (2 ^ r) := (cylEquiv r).symm w₀
  have huniq : ∀ i : Fin (2 ^ r), i ≠ i₀ → (splitH r f i).1 x = 1 := by
    intro i hi
    show (if ∀ j : Fin r, x j.val = cylEquiv r i j then f.1 x else 1) = 1
    have hnot : ¬ ∀ j : Fin r, x j.val = cylEquiv r i j := by
      intro hall
      apply hi
      have : cylEquiv r i = w₀ := funext (fun j => (hall j).symm)
      exact (cylEquiv r).injective (this.trans ((cylEquiv r).apply_symm_apply w₀).symm)
    simp [hnot]
  change (List.ofFn (fun i => (splitH r f i).1 x)).prod = f.1 x
  rw [list_ofFn_prod_eq_of_unique (fun i => (splitH r f i).1 x) i₀ huniq]
  show (if ∀ j : Fin r, x j.val = cylEquiv r i₀ j then f.1 x else 1) = f.1 x
  have heq : cylEquiv r i₀ = w₀ := (cylEquiv r).apply_symm_apply w₀
  simp [heq, w₀]

private lemma splitH_zpow_dist_lt (k : ℕ) (f : H) (i : Fin (2 ^ (k + 1))) (z : ℤ) :
    dist ((splitH (k + 1) f i) ^ z) 1 < 1 / ((k : ℝ) + 1) := by
  have hd : dist ((splitH (k + 1) f i) ^ z) 1 = mu ((splitH (k + 1) f i) ^ z) := by
    change mu (((splitH (k + 1) f i) ^ z)⁻¹ * 1) = _
    rw [mul_one, mu_inv]
  rw [hd]
  have hle := piece_zpow_mu_le (k + 1) f (cylEquiv (k + 1) i) z
  have hlt : (k + 1 : ℕ) < 2 ^ (k + 1) := Nat.lt_two_pow_self
  have hltR : ((k : ℝ) + 1) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hlt
  have hpos1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hinv : 1 / (2 : ℝ) ^ (k + 1) < 1 / ((k : ℝ) + 1) :=
    one_div_lt_one_div_of_lt hpos1 hltR
  exact hle.trans_lt hinv

private def constHom : FG →* H where
  toFun g := ⟨fun _ => g, ⟨0, fun _ _ _ => rfl⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma constHom_injective : Function.Injective constHom := by
  intro g₁ g₂ h
  exact congrFun (congrArg Subtype.val h) (fun _ => false)

private lemma freeGroup_map_injective {α : Type u} {β : Type*} (f : α → β)
    (hf : Function.Injective f) : Function.Injective (FreeGroup.map f) := by
  classical
  by_cases hne : Nonempty α
  · obtain ⟨a₀⟩ := hne
    let invF : β → α := fun b => if h : ∃ a, f a = b then h.choose else a₀
    have hleft : ∀ a, invF (f a) = a := by
      intro a
      have hex : ∃ a', f a' = f a := ⟨a, rfl⟩
      simp only [invF, hex, ↓reduceDIte]
      exact hf hex.choose_spec
    intro x y hxy
    have hcomp : (FreeGroup.map invF).comp (FreeGroup.map f) = MonoidHom.id (FreeGroup α) := by
      apply FreeGroup.ext_hom
      intro a
      simp [hleft a]
    have hx := congrArg (FreeGroup.map invF) hxy
    change ((FreeGroup.map invF).comp (FreeGroup.map f)) x =
      ((FreeGroup.map invF).comp (FreeGroup.map f)) y at hx
    simpa [hcomp] using hx
  · intro x y _
    have hsub : ∀ z : FreeGroup α, z = 1 := by
      intro z
      rw [← FreeGroup.mk_toWord (x := z)]
      cases h : z.toWord with
      | nil => rfl
      | cons p _ => exact (hne ⟨p.1⟩).elim
    rw [hsub x, hsub y]

private abbrev Coord (ι : Type u) := Finset (ι × ℕ)

private abbrev Triple (ι : Type u) :=
  Σ F : Finset (Coord ι), (F → H) × ℕ

private lemma mk_prod_nat (ι : Type u) [Infinite ι] : Cardinal.mk (ι × ℕ) = Cardinal.mk ι := by
  have hle : Cardinal.aleph0 ≤ Cardinal.mk ι := Cardinal.aleph0_le_mk ι
  rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_denumerable ℕ, Cardinal.lift_aleph0]
  exact Cardinal.mul_eq_left hle hle Cardinal.aleph0_ne_zero

private lemma exists_equiv_prod_nat (ι : Type u) [Infinite ι] : Nonempty (ι ≃ ι × ℕ) := by
  rw [← Cardinal.eq]
  exact (mk_prod_nat ι).symm

private lemma exists_surj_triple (ι : Type u) [Infinite ι] :
    ∃ enum : ι → Triple ι, Function.Surjective enum := by
  have hle_iota : Cardinal.aleph0 ≤ Cardinal.mk ι := Cardinal.aleph0_le_mk ι
  have hprod : Cardinal.mk (ι × ℕ) = Cardinal.mk ι := mk_prod_nat ι
  have hCoord : Cardinal.mk (Coord ι) = Cardinal.mk ι := by
    rw [Cardinal.mk_finset_of_infinite, hprod]
  have : Infinite (Coord ι) := by
    rw [← Cardinal.aleph0_le_mk_iff, hCoord]
    exact hle_iota
  have hFinCoord : Cardinal.mk (Finset (Coord ι)) = Cardinal.mk ι := by
    rw [Cardinal.mk_finset_of_infinite, hCoord]
  have hT_le : Cardinal.mk (Triple ι) ≤ Cardinal.mk ι := by
    rw [Cardinal.mk_sigma]
    have hterm : ∀ F : Finset (Coord ι),
        Cardinal.mk ((F → H) × ℕ) ≤ Cardinal.aleph0 := by
      intro F
      have : Countable ((F → H) × ℕ) := inferInstance
      exact Cardinal.mk_le_aleph0
    calc
      Cardinal.sum (fun F : Finset (Coord ι) => Cardinal.mk ((F → H) × ℕ))
          ≤ Cardinal.sum (fun _ : Finset (Coord ι) => Cardinal.aleph0.{u}) :=
            Cardinal.sum_le_sum _ _ hterm
      _ = Cardinal.mk (Finset (Coord ι)) * Cardinal.aleph0 := by
            rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id]
      _ = Cardinal.mk ι * Cardinal.aleph0 := by rw [hFinCoord]
      _ = Cardinal.mk ι := Cardinal.mul_eq_left hle_iota hle_iota Cardinal.aleph0_ne_zero
  obtain ⟨emb⟩ := (Cardinal.le_def _ _).mp hT_le
  let t₀ : Triple ι := ⟨∅, (fun x => (Finset.notMem_empty _ x.2).elim, 0)⟩
  classical
  let enum : ι → Triple ι := fun α => if h : ∃ t, emb t = α then h.choose else t₀
  refine ⟨enum, fun t => ⟨emb t, ?_⟩⟩
  have hex : ∃ t', emb t' = emb t := ⟨t, rfl⟩
  simp only [enum, hex, ↓reduceDIte]
  exact emb.injective hex.choose_spec

private lemma list_prod_eval_pi {E : Type u} {G : Type*} [Group G] (l : List (E → G)) (S : E) :
    l.prod S = (l.map (fun ψ : E → G => ψ S)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons]
    exact congrArg (a S * ·) ih

private lemma hasSSGP_prod_nat (ι : Type u) [Infinite ι] :
    ∃ t : TopologicalSpace (FreeGroup (ι × ℕ)), HasSSGPTopology (ι × ℕ) t := by
  classical
  obtain ⟨enum, henum⟩ := exists_surj_triple ι
  let idx : ∀ S : Coord ι, S ↪ ℕ :=
    fun S => (Fintype.equivFin S).toEmbedding.trans Fin.valEmbedding
  let theta : ∀ S : Coord ι, S → H := fun S x => constHom (FreeGroup.of (idx S x))
  have htheta_inj : ∀ S : Coord ι, Function.Injective (FreeGroup.lift (theta S)) := by
    intro S
    have hcomp : FreeGroup.lift (theta S) = constHom.comp (FreeGroup.map (idx S)) := by
      apply FreeGroup.ext_hom
      intro x
      simp [theta]
    rw [hcomp]
    exact constHom_injective.comp (freeGroup_map_injective (idx S) (idx S).injective)
  let F_of : ι → Finset (Coord ι) := fun α => (enum α).1
  let h_of : ∀ α : ι, F_of α → H := fun α => (enum α).2.1
  let k_of : ι → ℕ := fun α => (enum α).2.2
  let n0 : ι → ℕ := fun α => ((F_of α).biUnion id).sup Prod.snd + 1
  have hn0_notMem : ∀ (α : ι) (n : ℕ) (S : Coord ι), S ∈ F_of α → n0 α ≤ n → (α, n) ∉ S := by
    intro α n S hS hn hmem
    have hmemU : (α, n) ∈ (F_of α).biUnion id := Finset.mem_biUnion.mpr ⟨S, hS, hmem⟩
    have hle : n ≤ ((F_of α).biUnion id).sup Prod.snd :=
      Finset.le_sup (f := Prod.snd) hmemU
    dsimp [n0] at hn
    omega
  let gen : (ι × ℕ) → (Coord ι → H) := fun p S =>
    if h1 : S ∈ F_of p.1 ∧ n0 p.1 ≤ p.2 ∧ p.2 < n0 p.1 + 2 ^ (k_of p.1 + 1) then
      splitH (k_of p.1 + 1) (h_of p.1 ⟨S, h1.1⟩) ⟨p.2 - n0 p.1, by omega⟩
    else if h2 : p ∈ S then
      theta S ⟨p, h2⟩
    else
      1
  have hgen_mem : ∀ (S : Coord ι) (x : S), gen x.1 S = theta S x := by
    intro S ⟨⟨α, n⟩, hx⟩
    have hnot : ¬ (S ∈ F_of α ∧ n0 α ≤ n ∧ n < n0 α + 2 ^ (k_of α + 1)) := by
      rintro ⟨hS, hn, _⟩
      exact hn0_notMem α n S hS hn hx
    simp only [gen, hnot, ↓reduceDIte, hx]
  have hgen_split : ∀ (α : ι) (S : Coord ι) (hS : S ∈ F_of α) (i : Fin (2 ^ (k_of α + 1))),
      gen (α, n0 α + i.val) S = splitH (k_of α + 1) (h_of α ⟨S, hS⟩) i := by
    intro α S hS i
    have hcond : S ∈ F_of α ∧ n0 α ≤ n0 α + i.val ∧ n0 α + i.val < n0 α + 2 ^ (k_of α + 1) :=
      ⟨hS, Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩
    dsimp only [gen]
    rw [dif_pos hcond]
    congr 1
    apply Fin.ext
    exact Nat.add_sub_cancel_left (n0 α) i.val
  let Phi : FreeGroup (ι × ℕ) →* (Coord ι → H) := FreeGroup.lift gen
  have hPhi_inj : Function.Injective Phi := by
    rw [injective_iff_map_eq_one]
    intro w hw
    let L := w.toWord
    let S : Coord ι := (L.map Prod.fst).toFinset
    have hmemS : ∀ p ∈ L, p.1 ∈ S := fun p hp =>
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
    let L' : List (S × Bool) := L.attach.map (fun p => (⟨p.1.1, hmemS p.1 p.2⟩, p.1.2))
    let w' : FreeGroup S := FreeGroup.mk L'
    have hw_eq : FreeGroup.map (Subtype.val : S → ι × ℕ) w' = w := by
      rw [show w' = FreeGroup.mk L' from rfl, FreeGroup.map.mk]
      have hL : L'.map (fun q => (q.1.1, q.2)) = L := by
        dsimp [L']
        rw [List.map_map]
        exact (List.attach_map_val (l := L) (f := id)).trans (List.map_id L)
      rw [hL]
      exact FreeGroup.mk_toWord
    let evalS : (Coord ι → H) →* H := Pi.evalMonoidHom (fun _ => H) S
    have hcomp : evalS.comp (Phi.comp (FreeGroup.map (Subtype.val : S → ι × ℕ))) =
        FreeGroup.lift (theta S) := by
      apply FreeGroup.ext_hom
      intro x
      simp only [MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of, Phi, evalS,
        Pi.evalMonoidHom_apply]
      exact hgen_mem S x
    have hw'1 : FreeGroup.lift (theta S) w' = 1 := by
      rw [← hcomp]
      simp only [MonoidHom.comp_apply, hw_eq, hw, map_one]
    have hw'0 : w' = 1 := htheta_inj S (hw'1.trans (map_one _).symm)
    rw [← hw_eq, hw'0, map_one]
  let t : TopologicalSpace (FreeGroup (ι × ℕ)) :=
    TopologicalSpace.induced Phi (inferInstance : TopologicalSpace (Coord ι → H))
  refine ⟨t, ?_, ?_, ?_⟩
  · exact topologicalGroup_induced Phi
  · refine @T2Space.mk _ t (fun x y hxy => ?_)
    have hPhi_ne : Phi x ≠ Phi y := fun h => hxy (hPhi_inj h)
    obtain ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩ := t2_separation hPhi_ne
    exact ⟨Phi ⁻¹' U, Phi ⁻¹' V, ⟨U, hUo, rfl⟩, ⟨V, hVo, rfl⟩, hxU, hyV,
      hdisj.preimage Phi⟩
  · intro U hU h1U g
    rcases hU with ⟨V, hVo, rfl⟩
    have h1V : (1 : Coord ι → H) ∈ V := by
      simpa only [Set.mem_preimage, map_one] using h1U
    rw [isOpen_pi_iff] at hVo
    obtain ⟨F, W, hW, hFV⟩ := hVo 1 h1V
    have hk_ex : ∀ S ∈ F, ∃ k : ℕ, {y : H | dist y 1 < 1 / ((k : ℝ) + 1)} ⊆ W S := by
      intro S hS
      obtain ⟨hWo, h1W⟩ := hW S hS
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hWo 1 h1W
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      refine ⟨k, fun y hy => hball (lt_trans hy hk)⟩
    choose kFun hkFun using hk_ex
    let k : ℕ := F.attach.sup (fun S => kFun S.1 S.2)
    have hball_sub : ∀ S ∈ F, {y : H | dist y 1 < 1 / ((k : ℝ) + 1)} ⊆ W S := by
      intro S hS y hy
      apply hkFun S hS
      have hle : kFun S hS ≤ k := Finset.le_sup (f := fun x : {x // x ∈ F} => kFun x.1 x.2)
        (Finset.mem_attach F ⟨S, hS⟩)
      have hleR : (kFun S hS : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hle 1
      have hdiv : 1 / ((k : ℝ) + 1) ≤ 1 / ((kFun S hS : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hleR
      exact lt_of_lt_of_le hy hdiv
    let hTarget : F → H := fun S => Phi g S.1
    obtain ⟨α, hα⟩ := henum ⟨F, (hTarget, k)⟩
    have hF_eq : F_of α = F := congrArg Sigma.fst hα
    have hunpack : ∀ (p : Triple ι) (hp : p = ⟨F, (hTarget, k)⟩),
        p.2.2 = k ∧ ∀ (S : Coord ι) (hS : S ∈ F),
          p.2.1 ⟨S, (congrArg Sigma.fst hp).symm ▸ hS⟩ = Phi g S := by
      rintro _ rfl
      exact ⟨rfl, fun _ _ => rfl⟩
    have hk_eq : k_of α = k := (hunpack (enum α) hα).1
    have hh_eq : ∀ (S : Coord ι) (hS : S ∈ F),
        h_of α ⟨S, hF_eq.symm ▸ hS⟩ = Phi g S := (hunpack (enum α) hα).2
    have hsplit_cast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (f : H) (i : Fin (2 ^ m₂))
        (hi : i.val < 2 ^ m₁), splitH m₁ f ⟨i.val, hi⟩ = splitH m₂ f i := by
      rintro _ _ rfl f ⟨v, hv⟩ _
      rfl
    let M : ℕ := 2 ^ (k + 1)
    let gens : Fin M → FreeGroup (ι × ℕ) :=
      fun i => FreeGroup.of (α, n0 α + i.val)
    let g1 : FreeGroup (ι × ℕ) := (List.ofFn gens).prod
    let g2 : FreeGroup (ι × ℕ) := g * g1⁻¹
    let seq : Fin (M + 1) → FreeGroup (ι × ℕ) := Fin.cons g2 gens
    refine ⟨M + 1, seq, ?_, ?_⟩
    · rw [List.ofFn_succ, List.prod_cons]
      change g = g2 * (List.ofFn gens).prod
      dsimp [g2, g1]
      group
    · intro idx
      refine Fin.cases ?_ ?_ idx
      · -- g2 has all powers mapping to 1 on F
        intro x hx
        rcases Subgroup.mem_zpowers_iff.mp hx with ⟨z, rfl⟩
        change Phi (g2 ^ z) ∈ V
        apply hFV
        intro S hS
        have hSα : S ∈ F_of α := hF_eq.symm ▸ hS
        have hPhi_g1 : Phi g1 S = Phi g S := by
          dsimp [g1]
          rw [map_list_prod, list_prod_eval_pi, List.map_ofFn, List.map_ofFn]
          have hfun : (fun i : Fin M => Phi (gens i) S) =
              fun i : Fin M => splitH (k + 1) (Phi g S) i := by
            funext i
            dsimp [Phi, gens]
            rw [FreeGroup.lift_apply_of]
            have hi' : i.val < 2 ^ (k_of α + 1) := by rw [hk_eq]; exact i.isLt
            rw [hgen_split α S hSα ⟨i.val, hi'⟩, hh_eq S hS]
            exact hsplit_cast (k_of α + 1) (k + 1) (congrArg (· + 1) hk_eq) (Phi g S) i hi'
          change (List.ofFn (fun i : Fin M => Phi (gens i) S)).prod = Phi g S
          rw [hfun]
          exact splitH_prod (k + 1) (Phi g S)
        have hPhi_g2 : Phi g2 S = 1 := by
          dsimp [g2]
          rw [map_mul, map_inv]
          change Phi g S * (Phi g1 S)⁻¹ = 1
          rw [hPhi_g1, mul_inv_cancel]
        have hPhi_z : Phi (g2 ^ z) S = 1 := by
          rw [map_zpow]
          simp only [Pi.pow_apply]
          rw [hPhi_g2, one_zpow]
        rw [hPhi_z]
        exact (hW S hS).2
      · -- each gens i has all powers in B_k on F
        intro i x hx
        rcases Subgroup.mem_zpowers_iff.mp hx with ⟨z, rfl⟩
        change Phi ((gens i) ^ z) ∈ V
        apply hFV
        intro S hS
        apply hball_sub S hS
        have hSα : S ∈ F_of α := hF_eq.symm ▸ hS
        rw [map_zpow]
        simp only [Set.mem_ofPred_eq, Pi.pow_apply]
        dsimp [Phi, gens]
        rw [FreeGroup.lift_apply_of]
        have hi' : i.val < 2 ^ (k_of α + 1) := by rw [hk_eq]; exact i.isLt
        rw [hgen_split α S hSα ⟨i.val, hi'⟩, hh_eq S hS]
        rw [hsplit_cast (k_of α + 1) (k + 1) (congrArg (· + 1) hk_eq) (Phi g S) i hi']
        exact splitH_zpow_dist_lt k (Phi g S) i z

private lemma hasSSGP_of_equiv {α β : Type u} (e : α ≃ β)
    {t : TopologicalSpace (FreeGroup β)} (ht : HasSSGPTopology β t) :
    ∃ t' : TopologicalSpace (FreeGroup α), HasSSGPTopology α t' := by
  let φ : FreeGroup α ≃* FreeGroup β := FreeGroup.freeGroupCongr e
  let t' : TopologicalSpace (FreeGroup α) := TopologicalSpace.induced φ t
  rcases ht with ⟨htg, ht2, hssgp⟩
  refine ⟨t', ?_, ?_, ?_⟩
  · let : TopologicalSpace (FreeGroup β) := t
    have : IsTopologicalGroup (FreeGroup β) := htg
    exact topologicalGroup_induced φ.toMonoidHom
  · refine @T2Space.mk _ t' (fun x y hxy => ?_)
    have hne : φ x ≠ φ y := fun h => hxy (φ.injective h)
    obtain ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩ := @t2_separation _ t ht2 _ _ hne
    exact ⟨φ ⁻¹' U, φ ⁻¹' V, ⟨U, hUo, rfl⟩, ⟨V, hVo, rfl⟩, hxU, hyV, hdisj.preimage φ⟩
  · intro U hU h1U g
    rcases hU with ⟨V, hVo, rfl⟩
    have h1V : (1 : FreeGroup β) ∈ V := by
      simpa only [Set.mem_preimage, map_one] using h1U
    obtain ⟨k, f, hprod, hcyc⟩ := hssgp V hVo h1V (φ g)
    refine ⟨k, fun i => φ.symm (f i), ?_, ?_⟩
    · have h1 := congrArg φ.symm hprod
      rw [MulEquiv.symm_apply_apply, map_list_prod, List.map_ofFn] at h1
      exact h1
    · intro i x hx
      rcases Subgroup.mem_zpowers_iff.mp hx with ⟨z, rfl⟩
      change φ ((φ.symm (f i)) ^ z) ∈ V
      rw [map_zpow, MulEquiv.apply_symm_apply]
      exact hcyc i (Subgroup.mem_zpowers_iff.mpr ⟨z, rfl⟩)

end OMA.Arxiv190200840Proof

open OMA.S_arxiv_1902_00840 OMA.Arxiv190200840Proof in
theorem OMA.solution : type_of% @OMA.S_arxiv_1902_00840.main := by
  intro ι hinf
  obtain ⟨e⟩ := exists_equiv_prod_nat ι
  obtain ⟨t, ht⟩ := hasSSGP_prod_nat ι
  exact hasSSGP_of_equiv e ht
