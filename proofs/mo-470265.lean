import OMAStatements.S_mo_470265

open OMA.S_mo_470265

abbrev G0 : Type := FreeGroup (Fin 2) × Multiplicative ℤ

private def genA : G0 := (FreeGroup.of 0, 1)
private def genB : G0 := (FreeGroup.of 1, 1)
private def genZ : G0 := (1, Multiplicative.ofAdd 1)

private def S0 : Finset G0 := {genA, genA⁻¹, genB, genB⁻¹, genZ, genZ⁻¹}

private lemma hS0_sym : ∀ s ∈ S0, s⁻¹ ∈ S0 := by
  intro s hs
  simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma hS0_gen : Subgroup.closure (S0 : Set G0) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨w, k⟩ _
  let φ : FreeGroup (Fin 2) →* Subgroup.closure (S0 : Set G0) :=
    FreeGroup.lift fun i => if i = 0 then ⟨genA, Subgroup.subset_closure (by simp [S0])⟩
      else ⟨genB, Subgroup.subset_closure (by simp [S0])⟩
  have hφ : (Subgroup.closure (S0 : Set G0)).subtype.comp φ =
      MonoidHom.inl (FreeGroup (Fin 2)) (Multiplicative ℤ) := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [φ, genA, genB]
  have hw : (w, (1 : Multiplicative ℤ)) ∈ Subgroup.closure (S0 : Set G0) := by
    have h := congrArg (fun f => f w) hφ
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.inl_apply] at h
    rw [← h]
    exact (φ w).2
  have hk : ((1 : FreeGroup (Fin 2)), k) ∈ Subgroup.closure (S0 : Set G0) := by
    have hzk : ((1 : FreeGroup (Fin 2)), k) = genZ ^ k.toAdd := by
      ext
      · simp [genZ]
      · simp [genZ, toAdd_zpow]
    rw [hzk]
    exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp [S0])) k.toAdd
  have hwk : (w, k) = (w, (1 : Multiplicative ℤ)) * ((1 : FreeGroup (Fin 2)), k) := by
    ext <;> simp
  rw [hwk]
  exact Subgroup.mul_mem _ hw hk

private noncomputable def f0 : ℕ → ℝ := fun n => ((1 : ℝ) / 2) ^ n

private lemma hf0 : IsFloydFunction f0 := by
  refine ⟨fun n => by dsimp only [f0]; positivity,
    summable_geometric_of_lt_one (by norm_num) (by norm_num),
    1 / 2, by norm_num, fun n => ?_⟩
  constructor
  · simp only [f0, pow_succ']; exact le_rfl
  · simp only [f0, pow_succ']
    have h : ((1 : ℝ) / 2) ^ n ≥ 0 := by positivity
    linarith

private abbrev P0 := FloydPoint S0 f0 hS0_sym hS0_gen hf0
private abbrev C0 := FloydCompletion S0 f0 hS0_sym hS0_gen hf0

private lemma exists_list_prod_eq_0 (g : G0) :
    ∃ l : List G0, (∀ s ∈ l, s ∈ S0) ∧ l.prod = g := by
  have hg : g ∈ Subgroup.closure (S0 : Set G0) := hS0_gen ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨[x], by simpa using hx, by simp⟩
  | one => exact ⟨[], by simp, by simp⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨l₁, hl₁, rfl⟩ := hx
    obtain ⟨l₂, hl₂, rfl⟩ := hy
    exact ⟨l₁ ++ l₂, fun s hs => (List.mem_append.mp hs).elim (hl₁ s) (hl₂ s), List.prod_append⟩
  | inv _ _ hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    exact ⟨(l.map (·⁻¹)).reverse, fun s hs => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
      exact hS0_sym t (hl t ht),
      by simp [List.prod_inv_reverse]⟩

private lemma floydPathLen_nonneg_0 (x : G0) (l : List G0) : 0 ≤ floydPathLen S0 f0 x l := by
  induction l generalizing x with
  | nil => simp [floydPathLen]
  | cons s l ih => exact add_nonneg (le_of_lt (hf0.1 _)) (ih (x * s))

private lemma floydDist_le_of_path {x y : G0} {l : List G0}
    (hl : ∀ s ∈ l, s ∈ S0) (hp : x * l.prod = y) :
    floydDist S0 f0 x y ≤ floydPathLen S0 f0 x l := by
  have hbdd : BddBelow {r : ℝ | ∃ l' : List G0,
      (∀ s ∈ l', s ∈ S0) ∧ x * l'.prod = y ∧ floydPathLen S0 f0 x l' = r} :=
    ⟨0, fun _ ⟨l', _, _, hr⟩ => hr ▸ floydPathLen_nonneg_0 x l'⟩
  exact csInf_le hbdd ⟨l, hl, hp, rfl⟩

private lemma wordLen_mul_le_0 (x y : G0) : wordLen S0 (x * y) ≤ wordLen S0 x + wordLen S0 y := by
  have hne : ∀ g : G0,
      {n : ℕ | ∃ l : List G0, (∀ s ∈ l, s ∈ S0) ∧ l.length = n ∧ l.prod = g}.Nonempty :=
    fun g => let ⟨l, hl, hp⟩ := exists_list_prod_eq_0 g; ⟨l.length, l, hl, rfl, hp⟩
  obtain ⟨lx, hlx, hlenx, hpx⟩ := Nat.sInf_mem (hne x)
  obtain ⟨ly, hly, hleny, hpy⟩ := Nat.sInf_mem (hne y)
  apply Nat.sInf_le
  refine ⟨lx ++ ly, fun s hs => (List.mem_append.mp hs).elim (hlx s) (hly s), ?_, ?_⟩
  · simp only [List.length_append, hlenx, hleny]; rfl
  · simp [hpx, hpy]

private lemma wordLen_le_length {l : List G0} (hl : ∀ s ∈ l, s ∈ S0) :
    wordLen S0 l.prod ≤ l.length :=
  Nat.sInf_le ⟨l, hl, rfl, rfl⟩

private lemma snd_natAbs_step {x s : G0} (hs : s ∈ S0) :
    (x * s).2.toAdd.natAbs ≤ x.2.toAdd.natAbs + 1 := by
  simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [genA]
  · simp [genA]
  · simp [genB]
  · simp [genB]
  · simp [genZ]; omega
  · simp [genZ]; omega

private lemma snd_natAbs_list (x : G0) {l : List G0} (hl : ∀ s ∈ l, s ∈ S0) :
    (x * l.prod).2.toAdd.natAbs ≤ x.2.toAdd.natAbs + l.length := by
  induction l generalizing x with
  | nil => simp
  | cons s l ih =>
    simp only [List.prod_cons, List.length_cons, ← mul_assoc]
    have h1 := ih (x * s) (fun t ht => hl t (List.mem_cons_of_mem _ ht))
    have h2 := snd_natAbs_step (x := x) (hl s List.mem_cons_self)
    omega

private lemma natAbs_le_wordLen (g : G0) : g.2.toAdd.natAbs ≤ wordLen S0 g := by
  have hne : {n : ℕ | ∃ l : List G0, (∀ s ∈ l, s ∈ S0) ∧ l.length = n ∧ l.prod = g}.Nonempty :=
    let ⟨l, hl, hp⟩ := exists_list_prod_eq_0 g; ⟨l.length, l, hl, rfl, hp⟩
  apply le_csInf hne
  rintro n ⟨l, hl, rfl, rfl⟩
  simpa using snd_natAbs_list 1 hl

private lemma floydDist_ge_of_ne {x y : G0} (hne : x ≠ y) :
    f0 (wordLen S0 x) ≤ floydDist S0 f0 x y := by
  have hneSet : {r : ℝ | ∃ l : List G0,
      (∀ s ∈ l, s ∈ S0) ∧ x * l.prod = y ∧ floydPathLen S0 f0 x l = r}.Nonempty :=
    let ⟨l, hl, hp⟩ := exists_list_prod_eq_0 (x⁻¹ * y)
    ⟨floydPathLen S0 f0 x l, l, hl, by rw [hp, mul_inv_cancel_left], rfl⟩
  apply le_csInf hneSet
  rintro r ⟨l, _, hprod, rfl⟩
  cases l with
  | nil =>
    simp only [List.prod_nil, mul_one] at hprod
    exact False.elim (hne hprod)
  | cons s l' =>
    simp only [floydPathLen]
    have h1 : f0 (wordLen S0 x) ≤ f0 (min (wordLen S0 x) (wordLen S0 (x * s))) :=
      antitone_nat_of_succ_le (fun n => (hf0.2.2.choose_spec.2 n).2) (min_le_left _ _)
    have h2 : 0 ≤ floydPathLen S0 f0 (x * s) l' := floydPathLen_nonneg_0 _ _
    linarith

private def seq0 (n : ℕ) : P0 := ⟨(1, Multiplicative.ofAdd (n : ℤ))⟩

private lemma seq0_wordLen (n : ℕ) : n ≤ wordLen S0 (seq0 n).toG := by
  have h := natAbs_le_wordLen (seq0 n).toG
  simpa [seq0] using h

private lemma seq0_cauchy : CauchySeq seq0 := by
  apply cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num)
  intro n
  have hmul : (seq0 n).toG * [genZ].prod = (seq0 (n + 1)).toG := by
    ext
    · simp [seq0, genZ]
    · simp [seq0, genZ, ← ofAdd_add]
  have hle := floydDist_le_of_path (x := (seq0 n).toG) (y := (seq0 (n + 1)).toG)
    (l := [genZ]) (by simp [S0]) hmul
  simp only [floydPathLen, add_zero] at hle
  have hm : n ≤ min (wordLen S0 (seq0 n).toG) (wordLen S0 ((seq0 n).toG * genZ)) := by
    have h1 := seq0_wordLen n
    have h2 : n + 1 ≤ wordLen S0 ((seq0 n).toG * genZ) := by
      have hmul' : (seq0 n).toG * genZ = (seq0 (n + 1)).toG := by simpa using hmul
      rw [hmul']
      exact seq0_wordLen (n + 1)
    omega
  have hanti : f0 (min (wordLen S0 (seq0 n).toG) (wordLen S0 ((seq0 n).toG * genZ))) ≤ f0 n :=
    antitone_nat_of_succ_le (fun k => (hf0.2.2.choose_spec.2 k).2) hm
  change floydDist S0 f0 (seq0 n).toG (seq0 (n + 1)).toG ≤ 1 * (1 / 2) ^ n
  rw [one_mul]
  exact hle.trans hanti

private lemma floydPathLen_le_mul_pow {x : G0} {l : List G0}
    (hl : ∀ s ∈ l, s ∈ S0) {N : ℕ}
    (hbd : ∀ l₁ l₂ : List G0, l = l₁ ++ l₂ → N ≤ wordLen S0 (x * l₁.prod)) :
    floydPathLen S0 f0 x l ≤ (l.length : ℝ) * f0 N := by
  induction l generalizing x with
  | nil => simp [floydPathLen]
  | cons s l' ih =>
    simp only [floydPathLen, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have hx : N ≤ wordLen S0 x := by
      have h := hbd [] (s :: l') rfl
      simpa using h
    have hxs : N ≤ wordLen S0 (x * s) := by
      have h := hbd [s] l' rfl
      simpa using h
    have hanti : f0 (min (wordLen S0 x) (wordLen S0 (x * s))) ≤ f0 N :=
      antitone_nat_of_succ_le (fun k => (hf0.2.2.choose_spec.2 k).2) (le_min hx hxs)
    have hih := ih (x := x * s) (fun t ht => hl t (List.mem_cons_of_mem _ ht))
      (fun l₁ l₂ h => by
        have h' := hbd (s :: l₁) l₂ (by simp [h])
        simpa [List.prod_cons, mul_assoc] using h')
    linarith

private lemma dist_leftMul_seq0_tendsto (g : G0) :
    Filter.Tendsto (fun n => dist (⟨g * (seq0 n).toG⟩ : P0) (seq0 n)) Filter.atTop (nhds 0) := by
  obtain ⟨lw, hlw, hpw⟩ := exists_list_prod_eq_0 (g.1⁻¹, (1 : Multiplicative ℤ))
  let lk : List G0 := List.replicate g.2.toAdd.natAbs (if 0 ≤ -g.2.toAdd then genZ else genZ⁻¹)
  have hlk_mem : ∀ s ∈ lk, s ∈ S0 := by
    intro s hs
    rw [List.mem_replicate] at hs
    rcases hs with ⟨_, rfl⟩
    split_ifs <;> simp [S0]
  have hlk_prod : lk.prod = (1, g.2⁻¹) := by
    ext
    · simp only [lk, List.prod_replicate]
      split_ifs <;> simp [genZ]
    · simp only [lk, List.prod_replicate]
      split_ifs with h
      · have h0 : (g.2.toAdd.natAbs : ℤ) = -g.2.toAdd := by
          rw [← Int.natAbs_neg g.2.toAdd, Int.natAbs_of_nonneg h]
        apply Multiplicative.toAdd.injective
        simp [genZ, toAdd_pow, h0]
      · push Not at h
        have hpos : (g.2.toAdd.natAbs : ℤ) = g.2.toAdd := Int.natAbs_of_nonneg (by omega)
        apply Multiplicative.toAdd.injective
        simp [genZ, toAdd_pow, hpos]
  let l : List G0 := lk ++ lw
  have hl_mem : ∀ s ∈ l, s ∈ S0 := fun s hs => (List.mem_append.mp hs).elim (hlk_mem s) (hlw s)
  have hl_prod : l.prod = g⁻¹ := by
    simp only [l, List.prod_append, hlk_prod, hpw]
    ext <;> simp
  have hle : ∀ n : ℕ, l.length ≤ n →
      dist (⟨g * (seq0 n).toG⟩ : P0) (seq0 n) ≤ (l.length : ℝ) * ((1 / 2 : ℝ) ^ (n - l.length)) := by
    intro n hn
    change floydDist S0 f0 (g * (seq0 n).toG) (seq0 n).toG ≤ _
    have hcomm : g * (seq0 n).toG = (seq0 n).toG * g := by
      ext <;> simp [seq0, mul_comm]
    have hp : (g * (seq0 n).toG) * l.prod = (seq0 n).toG := by
      rw [hcomm, mul_assoc, hl_prod, mul_inv_cancel, mul_one]
    refine (floydDist_le_of_path hl_mem hp).trans ?_
    apply floydPathLen_le_mul_pow hl_mem
    intro l₁ l₂ heq
    have hp₂ : (g * (seq0 n).toG * l₁.prod) * l₂.prod = (seq0 n).toG := by
      rw [mul_assoc, ← List.prod_append, ← heq, hp]
    have hwl := wordLen_mul_le_0 (g * (seq0 n).toG * l₁.prod) l₂.prod
    rw [hp₂] at hwl
    have hl₂_len : wordLen S0 l₂.prod ≤ l₂.length :=
      wordLen_le_length (fun s hs => hl_mem s (heq ▸ List.mem_append_right _ hs))
    have hlen_le : l₂.length ≤ l.length := by rw [heq, List.length_append]; omega
    have hsn := seq0_wordLen n
    omega
  have htend : Filter.Tendsto (fun n : ℕ => (l.length : ℝ) * ((1 / 2 : ℝ) ^ (n - l.length)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n - l.length)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (Filter.tendsto_sub_atTop_nat l.length)
    simpa using h1.const_mul (l.length : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend ?_ ?_
  · exact Filter.Eventually.of_forall fun _ => dist_nonneg
  · exact Filter.eventually_atTop.mpr ⟨l.length, hle⟩

private def startsWith (i : Fin 2) (pos : Bool) (w : FreeGroup (Fin 2)) : Prop :=
  w.toWord.head? = some (i, pos)

private lemma startsWith_disjoint {i₁ i₂ : Fin 2} {b₁ b₂ : Bool} (h : (i₁, b₁) ≠ (i₂, b₂)) :
    Disjoint {g : G0 | startsWith i₁ b₁ g.1} {g : G0 | startsWith i₂ b₂ g.1} := by
  rw [Set.disjoint_left]
  rintro ⟨w, k⟩ h1 h2
  simp only [Set.mem_ofPred_eq, startsWith] at h1 h2
  exact h (Option.some.inj (h1.symm.trans h2))

private lemma freeGroup_mul_startsWith (i : Fin 2) (w : FreeGroup (Fin 2)) :
    ¬ startsWith i true (FreeGroup.of i * w) ↔ startsWith i false w := by
  have hmul : (FreeGroup.of i * w).toWord =
      List.casesOn w.toWord [(i, true)] fun hd tl =>
        if i = hd.1 ∧ true = !hd.2 then tl else (i, true) :: hd :: tl := by
    rw [FreeGroup.toWord_mul, FreeGroup.toWord_of, List.singleton_append, FreeGroup.reduce.cons,
      FreeGroup.reduce_toWord]
  cases hword : w.toWord with
  | nil =>
    rw [startsWith, startsWith, hmul, hword]
    simp
  | cons hd tl =>
    rcases hd with ⟨j, b⟩
    rw [startsWith, startsWith, hmul, hword]
    dsimp only
    by_cases hjb : i = j ∧ true = !b
    · obtain ⟨rfl, hb⟩ := hjb
      have hb' : b = false := by cases b; rfl; simp at hb
      subst hb'
      simp only [↓reduceIte, Bool.not_false, and_self, List.head?_cons, iff_true]
      cases htl : tl with
      | nil => simp
      | cons hd2 tl2 =>
        rcases hd2 with ⟨j2, b2⟩
        simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq]
        rintro ⟨rfl, rfl⟩
        have hred : FreeGroup.reduce w.toWord = [] ++ (j2, false) :: (j2, true) :: tl2 := by
          rw [FreeGroup.reduce_toWord, hword, htl, List.nil_append]
        exact FreeGroup.reduce.not hred
    · simp only [if_neg hjb, List.head?_cons, Option.some.injEq, Prod.mk.injEq,
        not_true_eq_false, false_iff]
      rintro ⟨rfl, rfl⟩
      exact hjb ⟨rfl, rfl⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_470265.main) := by
  intro hmain
  have hcoe_cauchy : CauchySeq (fun n => (seq0 n : C0)) :=
    (UniformSpace.Completion.uniformContinuous_coe P0).comp_cauchySeq seq0_cauchy
  obtain ⟨ξ_comp, hξ_tend⟩ := CompleteSpace.complete hcoe_cauchy
  have hξ_not_mem : ξ_comp ∉ Set.range (UniformSpace.Completion.coe' : P0 → C0) := by
    rintro ⟨y, rfl⟩
    have hdist_tend : Filter.Tendsto (fun n => dist (seq0 n) y) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n => dist (seq0 n : C0) (y : C0)) Filter.atTop (nhds 0) :=
        tendsto_iff_dist_tendsto_zero.mp hξ_tend
      simpa [UniformSpace.Completion.dist_eq] using h1
    have hpos : 0 < f0 (wordLen S0 y.toG) := hf0.1 _
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hdist_tend) (f0 (wordLen S0 y.toG)) hpos
    let N := max N₁ (wordLen S0 y.toG + 1)
    have h1 := hN₁ N (le_max_left _ _)
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h1
    have hne : y.toG ≠ (seq0 N).toG := by
      intro heq
      have hwl := seq0_wordLen N
      rw [← heq] at hwl
      have h2 := le_max_right N₁ (wordLen S0 y.toG + 1)
      omega
    have h2 : f0 (wordLen S0 y.toG) ≤ dist (seq0 N) y := by
      rw [dist_comm]
      exact floydDist_ge_of_ne hne
    linarith
  let ξ0 : FloydBoundary S0 f0 hS0_sym hS0_gen hf0 := ⟨ξ_comp, hξ_not_mem⟩
  have huc_0 : ∀ g : G0, UniformContinuous (fun p : P0 => (⟨g * p.toG⟩ : P0)) := fun g => by
    have hwlen_inv : ∀ x : G0, wordLen S0 x⁻¹ = wordLen S0 x := fun x => by
      have hle : ∀ u : G0, wordLen S0 u⁻¹ ≤ wordLen S0 u := fun u => by
        have hne : {n : ℕ | ∃ l : List G0,
            (∀ s ∈ l, s ∈ S0) ∧ l.length = n ∧ l.prod = u}.Nonempty :=
          let ⟨l, hl, hp⟩ := exists_list_prod_eq_0 u; ⟨l.length, l, hl, rfl, hp⟩
        obtain ⟨l, hl, hlen, hp⟩ := Nat.sInf_mem hne
        apply Nat.sInf_le
        refine ⟨(l.map (·⁻¹)).reverse, fun s hs => ?_, ?_, ?_⟩
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
          exact hS0_sym t (hl t ht)
        · simp only [List.length_reverse, List.length_map, hlen]; rfl
        · rw [← List.prod_inv_reverse, hp]
      exact le_antisymm (hle x) (by simpa using hle x⁻¹)
    let C : ℝ := ((2 : ℝ) ^ wordLen S0 g)
    have hC : 0 < C := by positivity
    have hanti : Antitone f0 := antitone_nat_of_succ_le fun n => (hf0.2.2.choose_spec.2 n).2
    have hpow_le : ∀ k n : ℕ, ((1 / 2 : ℝ) ^ k) * f0 n ≤ f0 (n + k) := fun k n => by
      simp only [f0, ← pow_add, add_comm]
      exact le_rfl
    have hbdd : ∀ x y : G0, BddBelow
        {r : ℝ | ∃ l : List G0, (∀ s ∈ l, s ∈ S0) ∧ x * l.prod = y ∧ floydPathLen S0 f0 x l = r} :=
      fun x y => ⟨0, fun _ ⟨l, _, _, hr⟩ => hr ▸ floydPathLen_nonneg_0 x l⟩
    have hnonempty : ∀ x y : G0,
        {r : ℝ | ∃ l : List G0, (∀ s ∈ l, s ∈ S0) ∧ x * l.prod = y ∧ floydPathLen S0 f0 x l = r}.Nonempty :=
      fun x y => let ⟨l, hl, hp⟩ := exists_list_prod_eq_0 (x⁻¹ * y)
        ⟨floydPathLen S0 f0 x l, l, hl, by rw [hp, mul_inv_cancel_left], rfl⟩
    have h_lip : ∀ x y : G0, floydDist S0 f0 (g * x) (g * y) ≤ C * floydDist S0 f0 x y := fun x y => by
      have hle : ∀ t ∈ {t : ℝ | ∃ l : List G0,
          (∀ s ∈ l, s ∈ S0) ∧ x * l.prod = y ∧ floydPathLen S0 f0 x l = t},
          floydDist S0 f0 (g * x) (g * y) ≤ C * t := by
        rintro t ⟨l, hl, hp, rfl⟩
        apply le_trans (csInf_le (hbdd (g * x) (g * y)) ⟨l, hl, by rw [mul_assoc, hp], rfl⟩)
        have hmin : ∀ u s, f0 (min (wordLen S0 (g * u)) (wordLen S0 (g * u * s))) ≤
            C * f0 (min (wordLen S0 u) (wordLen S0 (u * s))) := by
          intro u s
          have hu : wordLen S0 u ≤ wordLen S0 g + wordLen S0 (g * u) := by
            have := wordLen_mul_le_0 g⁻¹ (g * u)
            simpa [hwlen_inv] using this
          have hus : wordLen S0 (u * s) ≤ wordLen S0 g + wordLen S0 (g * u * s) := by
            have := wordLen_mul_le_0 g⁻¹ (g * u * s)
            simpa [hwlen_inv, mul_assoc] using this
          have hm : min (wordLen S0 u) (wordLen S0 (u * s)) ≤
              min (wordLen S0 (g * u)) (wordLen S0 (g * u * s)) + wordLen S0 g := by omega
          have h1 := hpow_le (wordLen S0 g) (min (wordLen S0 (g * u)) (wordLen S0 (g * u * s)))
          have h2 := hanti hm
          have hp0 : 0 < (1 / 2 : ℝ) ^ wordLen S0 g := by positivity
          have hC_eq : C = ((1 / 2 : ℝ) ^ wordLen S0 g)⁻¹ := by simp [C]
          rw [hC_eq, ← div_eq_inv_mul, le_div_iff₀' hp0]
          exact h1.trans h2
        clear hp
        induction l generalizing x with
        | nil => simp [floydPathLen]
        | cons s l' ih =>
          simp only [floydPathLen, mul_add]
          have h1 := hmin x s
          have h2 := ih (x * s) (fun t ht => hl t (List.mem_cons_of_mem _ ht))
          simp only [mul_assoc] at h1 ⊢
          linarith
      rw [← div_le_iff₀' hC]
      apply le_csInf (hnonempty x y)
      intro t ht
      rw [div_le_iff₀' hC]
      exact hle t ht
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨ε / C, div_pos hε hC, fun {x y} hxy => ?_⟩
    calc dist (⟨g * x.toG⟩ : P0) ⟨g * y.toG⟩ ≤ C * dist x y := h_lip x.toG y.toG
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hxy hC
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hC)
  have hfix : ∀ g : G0, g • ξ0 = ξ0 := by
    intro g
    apply Subtype.ext
    change UniformSpace.Completion.map (fun p : P0 => ⟨g * p.toG⟩) ξ_comp = ξ_comp
    have hcont : Continuous (UniformSpace.Completion.map (fun p : P0 => (⟨g * p.toG⟩ : P0))) :=
      UniformSpace.Completion.continuous_map
    have h1 : Filter.Tendsto (fun n => ((⟨g * (seq0 n).toG⟩ : P0) : C0))
        Filter.atTop (nhds (UniformSpace.Completion.map (fun p : P0 => ⟨g * p.toG⟩) ξ_comp)) := by
      have ht := (hcont.tendsto ξ_comp).comp hξ_tend
      simpa [Function.comp_def, UniformSpace.Completion.map_coe (huc_0 g)] using ht
    have h2 : Filter.Tendsto (fun n => ((⟨g * (seq0 n).toG⟩ : P0) : C0))
        Filter.atTop (nhds ξ_comp) := by
      have hξ' : Filter.Tendsto (fun n => (seq0 n : C0)) Filter.atTop (nhds ξ_comp) := hξ_tend
      rw [Metric.tendsto_nhds] at hξ' ⊢
      intro ε hε
      have hdt := (Metric.tendsto_nhds.mp (dist_leftMul_seq0_tendsto g)) (ε / 2) (half_pos hε)
      have hst := hξ' (ε / 2) (half_pos hε)
      filter_upwards [hdt, hst] with n hn1 hn2
      simp only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hn1
      have htri : dist (((⟨g * (seq0 n).toG⟩ : P0) : C0)) ξ_comp ≤
          dist (((⟨g * (seq0 n).toG⟩ : P0) : C0)) (seq0 n : C0) + dist (seq0 n : C0) ξ_comp :=
        dist_triangle _ _ _
      have hdeq : dist (((⟨g * (seq0 n).toG⟩ : P0) : C0)) (seq0 n : C0) =
          dist (⟨g * (seq0 n).toG⟩ : P0) (seq0 n) :=
        UniformSpace.Completion.dist_eq _ _
      linarith
    exact tendsto_nhds_unique h1 h2
  obtain ⟨μ, hμ_nonneg, hμ_univ, hμ_disj, hμ_inv⟩ := hmain G0 S0 hS0_sym hS0_gen f0 hf0 ξ0
  let μ0 : Set G0 → ℝ := fun A => μ {h : MulAction.stabilizer G0 ξ0 | (h : G0) ∈ A}
  have hμ0_nonneg : ∀ A, 0 ≤ μ0 A := fun A => hμ_nonneg _
  have hμ0_univ : μ0 Set.univ = 1 := by
    have heq : {h : MulAction.stabilizer G0 ξ0 | (h : G0) ∈ (Set.univ : Set G0)} = Set.univ := by
      ext h; simp
    simpa [μ0, heq] using hμ_univ
  have hμ0_disj : ∀ A B, Disjoint A B → μ0 (A ∪ B) = μ0 A + μ0 B := by
    intro A B hAB
    have heq : {h : MulAction.stabilizer G0 ξ0 | (h : G0) ∈ A ∪ B} =
        {h : MulAction.stabilizer G0 ξ0 | (h : G0) ∈ A} ∪
        {h : MulAction.stabilizer G0 ξ0 | (h : G0) ∈ B} := by
      ext h; simp
    dsimp only [μ0]
    rw [heq]
    apply hμ_disj
    rw [Set.disjoint_left]
    intro h hA hB
    exact Set.disjoint_left.mp hAB hA hB
  have hμ0_inv : ∀ (g : G0) (A : Set G0), μ0 ((fun x => g * x) '' A) = μ0 A := by
    intro g A
    let hg : MulAction.stabilizer G0 ξ0 := ⟨g, hfix g⟩
    have heq : {h : MulAction.stabilizer G0 ξ0 | (h : G0) ∈ (fun x => g * x) '' A} =
        (fun x => hg * x) '' {h : MulAction.stabilizer G0 ξ0 | (h : G0) ∈ A} := by
      ext ⟨x, hx⟩
      simp only [Set.mem_ofPred_eq, Set.mem_image, Subtype.exists]
      constructor
      · rintro ⟨y, hy, hyx⟩
        refine ⟨g⁻¹ * x, hfix (g⁻¹ * x), ?_, ?_⟩
        · have hy' : y = g⁻¹ * x := eq_inv_mul_of_mul_eq hyx
          simpa [hy'] using hy
        · exact Subtype.ext (by simp [hg])
      · rintro ⟨y, hy1, hy2, hyx⟩
        refine ⟨y, hy2, ?_⟩
        have := congrArg Subtype.val hyx
        simpa [hg] using this
    dsimp only [μ0]
    rw [heq]
    exact hμ_inv hg _
  let WaP : Set G0 := {g | startsWith 0 true g.1}
  let WaN : Set G0 := {g | startsWith 0 false g.1}
  let WbP : Set G0 := {g | startsWith 1 true g.1}
  let WbN : Set G0 := {g | startsWith 1 false g.1}
  have him_a : (fun x => genA * x) '' WaN = WaPᶜ := by
    ext ⟨u, k⟩
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_ofPred_eq, WaN, WaP]
    constructor
    · rintro ⟨⟨w, m⟩, hw, hmul⟩
      have hu : u = FreeGroup.of 0 * w := by
        have := congrArg Prod.fst hmul
        simpa [genA] using this.symm
      rw [hu]
      exact (freeGroup_mul_startsWith 0 w).mpr hw
    · intro hu
      refine ⟨((FreeGroup.of 0)⁻¹ * u, k), ?_, ?_⟩
      · have h0 := (freeGroup_mul_startsWith 0 ((FreeGroup.of 0)⁻¹ * u)).mp
        rw [mul_inv_cancel_left] at h0
        exact h0 hu
      · ext <;> simp [genA]
  have him_b : (fun x => genB * x) '' WbN = WbPᶜ := by
    ext ⟨u, k⟩
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_ofPred_eq, WbN, WbP]
    constructor
    · rintro ⟨⟨w, m⟩, hw, hmul⟩
      have hu : u = FreeGroup.of 1 * w := by
        have := congrArg Prod.fst hmul
        simpa [genB] using this.symm
      rw [hu]
      exact (freeGroup_mul_startsWith 1 w).mpr hw
    · intro hu
      refine ⟨((FreeGroup.of 1)⁻¹ * u, k), ?_, ?_⟩
      · have h0 := (freeGroup_mul_startsWith 1 ((FreeGroup.of 1)⁻¹ * u)).mp
        rw [mul_inv_cancel_left] at h0
        exact h0 hu
      · ext <;> simp [genB]
  have hsum_a : μ0 WaP + μ0 WaN = 1 := by
    rw [← hμ0_inv genA WaN, him_a, ← hμ0_disj WaP WaPᶜ disjoint_compl_right, Set.union_compl_self,
      hμ0_univ]
  have hsum_b : μ0 WbP + μ0 WbN = 1 := by
    rw [← hμ0_inv genB WbN, him_b, ← hμ0_disj WbP WbPᶜ disjoint_compl_right, Set.union_compl_self,
      hμ0_univ]
  have hdisj_ab : Disjoint (WaP ∪ WaN) (WbP ∪ WbN) := by
    rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    exact ⟨⟨startsWith_disjoint (by decide), startsWith_disjoint (by decide)⟩,
      ⟨startsWith_disjoint (by decide), startsWith_disjoint (by decide)⟩⟩
  have hsum_all : μ0 ((WaP ∪ WaN) ∪ (WbP ∪ WbN)) = 2 := by
    rw [hμ0_disj _ _ hdisj_ab,
      hμ0_disj WaP WaN (startsWith_disjoint (by decide)),
      hμ0_disj WbP WbN (startsWith_disjoint (by decide))]
    linarith
  have hle_univ : μ0 ((WaP ∪ WaN) ∪ (WbP ∪ WbN)) ≤ μ0 Set.univ := by
    have hunion : ((WaP ∪ WaN) ∪ (WbP ∪ WbN)) ∪ ((WaP ∪ WaN) ∪ (WbP ∪ WbN))ᶜ = Set.univ :=
      Set.union_compl_self _
    have h1 := hμ0_disj ((WaP ∪ WaN) ∪ (WbP ∪ WbN)) ((WaP ∪ WaN) ∪ (WbP ∪ WbN))ᶜ disjoint_compl_right
    rw [hunion] at h1
    linarith [hμ0_nonneg ((WaP ∪ WaN) ∪ (WbP ∪ WbN))ᶜ]
  linarith
