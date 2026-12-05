import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R1

/-!
Elementary proof of `Erdos23.erdos_23.variants.n5.R2.H2.R3.H2.R1.H2.R1.H2`:
every maximal triangle-free graph on 22 vertices with degrees in `[7, 10]`,
a degree-10 vertex `v₀`, at most 9 degree-7 vertices, `d(u) + d(v) ≤ 18` on
every edge, and every neighborhood cut having at least 17 monochromatic edges
admits a 2-coloring with strictly fewer than 34 ordered monochromatic pairs.
-/

-- Step Erdos23.erdos_23.variants.n5.R2.H2.R3.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos23.erdos_23.variants.n5.R2.H2.R3.H2.R1.H2.R1
-- Credit: @abjiang22

namespace OMA.P_Erdos23_n5_H2

open Finset SimpleGraph
open scoped Classical BigOperators

private noncomputable def ec (K : SimpleGraph (Fin 22)) (X Y : Finset (Fin 22)) : ℕ :=
  ∑ i ∈ X, ∑ j ∈ Y, if K.Adj i j then 1 else 0

private noncomputable def mono (K : SimpleGraph (Fin 22)) (S : Finset (Fin 22)) : ℕ :=
  ∑ i, ∑ j, if K.Adj i j ∧ decide (i ∈ S) = decide (j ∈ S) then (1 : ℕ) else 0

private lemma ec_comm (K : SimpleGraph (Fin 22)) (X Y : Finset (Fin 22)) :
    ec K X Y = ec K Y X := by
  unfold ec
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by simp only [K.adj_comm i j]

private lemma ec_union_left (K : SimpleGraph (Fin 22)) {X₁ X₂ Y : Finset (Fin 22)}
    (h : Disjoint X₁ X₂) : ec K (X₁ ∪ X₂) Y = ec K X₁ Y + ec K X₂ Y := by
  unfold ec
  exact sum_union h

private lemma ec_union_right (K : SimpleGraph (Fin 22)) {X Y₁ Y₂ : Finset (Fin 22)}
    (h : Disjoint Y₁ Y₂) : ec K X (Y₁ ∪ Y₂) = ec K X Y₁ + ec K X Y₂ := by
  rw [ec_comm, ec_union_left K h, ec_comm K Y₁ X, ec_comm K Y₂ X]

private lemma ec_self_union (K : SimpleGraph (Fin 22)) {X Y : Finset (Fin 22)}
    (h : Disjoint X Y) :
    ec K (X ∪ Y) (X ∪ Y) = ec K X X + ec K Y Y + 2 * ec K X Y := by
  rw [ec_union_left K h, ec_union_right K h, ec_union_right K h, ec_comm K Y X]
  omega

private lemma ec_eq_zero (K : SimpleGraph (Fin 22)) {X Y : Finset (Fin 22)}
    (h : ∀ x ∈ X, ∀ y ∈ Y, ¬ K.Adj x y) : ec K X Y = 0 := by
  unfold ec
  apply sum_eq_zero
  intro x hx
  apply sum_eq_zero
  intro y hy
  simp [h x hx y hy]

private lemma ec_singleton_self (K : SimpleGraph (Fin 22)) (v : Fin 22) :
    ec K {v} {v} = 0 :=
  ec_eq_zero K fun x hx y hy => by
    rw [mem_singleton.mp hx, mem_singleton.mp hy]; exact K.loopless.irrefl v

private lemma ec_singleton_zero (K : SimpleGraph (Fin 22)) (v : Fin 22) (Y : Finset (Fin 22))
    (h : ∀ y ∈ Y, ¬ K.Adj v y) : ec K {v} Y = 0 :=
  ec_eq_zero K fun x hx y hy => by rw [mem_singleton.mp hx]; exact h y hy

private lemma ec_singleton_left (K : SimpleGraph (Fin 22)) (x : Fin 22) (Y : Finset (Fin 22)) :
    ec K {x} Y = (K.neighborFinset x ∩ Y).card := by
  unfold ec
  rw [sum_singleton, ← card_filter]
  congr 1
  ext y
  simp [and_comm]

private lemma ec_univ_right (K : SimpleGraph (Fin 22)) (X : Finset (Fin 22)) :
    ec K X univ = ∑ x ∈ X, K.degree x := by
  unfold ec
  apply sum_congr rfl
  intro x _
  rw [← card_filter, ← K.neighborFinset_eq_filter, K.card_neighborFinset_eq_degree]

private lemma ec_le_card_mul (K : SimpleGraph (Fin 22)) (X Y : Finset (Fin 22)) :
    ec K X Y ≤ X.card * Y.card := by
  unfold ec
  calc
    (∑ i ∈ X, ∑ j ∈ Y, if K.Adj i j then (1 : ℕ) else 0)
        ≤ ∑ _i ∈ X, ∑ _j ∈ Y, (1 : ℕ) := by
          apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
          split_ifs <;> omega
    _ = X.card * Y.card := by simp [mul_comm]

private lemma ec_mono_right (K : SimpleGraph (Fin 22)) {X Y₁ Y₂ : Finset (Fin 22)}
    (h : Y₁ ⊆ Y₂) : ec K X Y₁ ≤ ec K X Y₂ := by
  unfold ec
  exact sum_le_sum fun _ _ => sum_le_sum_of_subset h

private lemma ec_mono_left (K : SimpleGraph (Fin 22)) {X₁ X₂ Y : Finset (Fin 22)}
    (h : X₁ ⊆ X₂) : ec K X₁ Y ≤ ec K X₂ Y := by
  rw [ec_comm, ec_comm K X₂ Y]
  exact ec_mono_right K h

private lemma mono_eq_ec (K : SimpleGraph (Fin 22)) (S : Finset (Fin 22)) :
    mono K S = ec K S S + ec K Sᶜ Sᶜ := by
  unfold mono ec
  have hsplit : ∀ i : Fin 22,
      (∑ j : Fin 22, if K.Adj i j ∧ decide (i ∈ S) = decide (j ∈ S) then (1 : ℕ) else 0) =
      (if i ∈ S then ∑ j ∈ S, if K.Adj i j then (1 : ℕ) else 0
       else ∑ j ∈ Sᶜ, if K.Adj i j then (1 : ℕ) else 0) := by
    intro i
    by_cases hi : i ∈ S
    · simp only [hi, decide_true, ite_true]
      rw [← sum_filter]
      have h1 : (univ.filter fun j => K.Adj i j ∧ true = decide (j ∈ S)) =
          S.filter fun j => K.Adj i j := by
        ext j; simp [and_comm]
      rw [h1, sum_filter]
    · simp only [hi, decide_false, ite_false]
      rw [← sum_filter]
      have h1 : (univ.filter fun j => K.Adj i j ∧ false = decide (j ∈ S)) =
          Sᶜ.filter fun j => K.Adj i j := by
        ext j; simp [and_comm]
      rw [h1, sum_filter]
  simp_rw [hsplit]
  rw [← sum_add_sum_compl S]
  congr 1
  · exact sum_congr rfl fun i hi => by simp [hi]
  · exact sum_congr rfl fun i hi => by simp [mem_compl.mp hi]

private lemma indep_neighbor (K : SimpleGraph (Fin 22)) (htri : K.CliqueFree 3) (v : Fin 22) :
    ∀ x ∈ K.neighborFinset v, ∀ y ∈ K.neighborFinset v, ¬ K.Adj x y := by
  intro x hx y hy hxy
  exact htri _ (is3Clique_triple_iff.mpr
    ⟨(K.mem_neighborFinset v x).mp hx, (K.mem_neighborFinset v y).mp hy, hxy⟩)

private lemma deg_split_three (K : SimpleGraph (Fin 22)) {A I J : Finset (Fin 22)}
    (hAI : Disjoint A I) (hAJ : Disjoint A J) (hIJ : Disjoint I J)
    {x : Fin 22} (hsub : K.neighborFinset x ⊆ A ∪ I ∪ J) :
    K.degree x = (K.neighborFinset x ∩ A).card + (K.neighborFinset x ∩ I).card +
      (K.neighborFinset x ∩ J).card := by
  rw [← K.card_neighborFinset_eq_degree]
  have heq : K.neighborFinset x =
      (K.neighborFinset x ∩ A) ∪ (K.neighborFinset x ∩ I) ∪ (K.neighborFinset x ∩ J) := by
    ext y
    simp only [mem_union, mem_inter]
    constructor
    · intro hy
      have hy' := hsub hy
      simp only [mem_union] at hy'
      tauto
    · rintro ((⟨hy, _⟩ | ⟨hy, _⟩) | ⟨hy, _⟩) <;> exact hy
  conv_lhs => rw [heq]
  rw [card_union_of_disjoint, card_union_of_disjoint]
  · exact hAI.mono inter_subset_right inter_subset_right
  · exact (disjoint_union_left.mpr ⟨hAJ, hIJ⟩).mono
      (union_subset (inter_subset_right.trans subset_union_left)
        (inter_subset_right.trans subset_union_right))
      inter_subset_right

private lemma cut_bipartition (K : SimpleGraph (Fin 22)) {v₀ : Fin 22}
    {A I J J₀ J₁ : Finset (Fin 22)}
    (hA_ind : ∀ x ∈ A, ∀ y ∈ A, ¬ K.Adj x y)
    (hI_ind : ∀ x ∈ I, ∀ y ∈ I, ¬ K.Adj x y)
    (hJ₀_ind : ∀ x ∈ J₀, ∀ y ∈ J₀, ¬ K.Adj x y)
    (hJ₁_ind : ∀ x ∈ J₁, ∀ y ∈ J₁, ¬ K.Adj x y)
    (hv₀I : ∀ y ∈ I, ¬ K.Adj v₀ y)
    (hv₀J : ∀ y ∈ J, ¬ K.Adj v₀ y)
    (hJsplit : J = J₀ ∪ J₁) (hJdisj : Disjoint J₀ J₁)
    (hcover : {v₀} ∪ A ∪ I ∪ J = univ)
    (hv₀A : v₀ ∉ A) (hv₀I' : v₀ ∉ I) (hv₀J' : v₀ ∉ J)
    (hAI : Disjoint A I) (hAJ : Disjoint A J) (hIJ : Disjoint I J) :
    mono K (A ∪ J₀) = 2 * (ec K A J₀ + ec K I J₁) := by
  have hJ₀J : J₀ ⊆ J := hJsplit ▸ subset_union_left
  have hJ₁J : J₁ ⊆ J := hJsplit ▸ subset_union_right
  have hAJ₀ : Disjoint A J₀ := hAJ.mono_right hJ₀J
  have hIJ₁ : Disjoint I J₁ := hIJ.mono_right hJ₁J
  have hcompl : (A ∪ J₀)ᶜ = insert v₀ (I ∪ J₁) := by
    ext x
    simp only [mem_compl, mem_union, mem_insert]
    have hx : x ∈ ({v₀} ∪ A ∪ I ∪ J : Finset (Fin 22)) := by rw [hcover]; exact mem_univ x
    simp only [mem_union, mem_singleton, hJsplit] at hx
    constructor
    · intro hnot
      push Not at hnot
      rcases hx with ((rfl | hxA) | hxI) | (hxJ₀ | hxJ₁)
      · exact Or.inl rfl
      · exact (hnot.1 hxA).elim
      · exact Or.inr (Or.inl hxI)
      · exact (hnot.2 hxJ₀).elim
      · exact Or.inr (Or.inr hxJ₁)
    · rintro (rfl | hxI | hxJ₁)
      · exact fun h => h.elim hv₀A (fun h0 => hv₀J' (hJ₀J h0))
      · exact fun h => h.elim (fun hA => (Finset.disjoint_left.mp hAI hA) hxI)
          (fun h0 => (Finset.disjoint_left.mp hIJ hxI) (hJ₀J h0))
      · exact fun h => h.elim (fun hA => (Finset.disjoint_left.mp hAJ hA) (hJ₁J hxJ₁))
          (fun h0 => (Finset.disjoint_left.mp hJdisj h0) hxJ₁)
  rw [mono_eq_ec, hcompl, ec_self_union K hAJ₀, ec_eq_zero K hA_ind, ec_eq_zero K hJ₀_ind]
  have hv₀_not : Disjoint ({v₀} : Finset (Fin 22)) (I ∪ J₁) := by
    rw [disjoint_singleton_left, mem_union]
    exact fun h => h.elim hv₀I' (fun h1 => hv₀J' (hJ₁J h1))
  rw [← singleton_union, ec_self_union K hv₀_not, ec_singleton_self K v₀,
    ec_singleton_zero K v₀ (I ∪ J₁) (fun y hy => (mem_union.mp hy).elim (hv₀I y) (fun h1 => hv₀J y (hJ₁J h1))),
    ec_self_union K hIJ₁, ec_eq_zero K hI_ind, ec_eq_zero K hJ₁_ind]
  omega

private lemma exists_cut_of_sum_le {K : SimpleGraph (Fin 22)} {S₁ S₂ : Finset (Fin 22)}
    (h : mono K S₁ + mono K S₂ ≤ 66) :
    ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) < 34 := by
  by_cases h1 : mono K S₁ < 34
  · exact ⟨fun i => decide (i ∈ S₁), h1⟩
  · refine ⟨fun i => decide (i ∈ S₂), ?_⟩
    change mono K S₂ < 34
    omega

private lemma valid_color_four (K : SimpleGraph (Fin 22)) {x y z t : Fin 22} {J : Finset (Fin 22)}
    (hJ : J = {x, y, z, t}) (p : Fin 22 → Bool)
    (hxy : K.Adj x y → p x ≠ p y) (hxz : K.Adj x z → p x ≠ p z)
    (hxt : K.Adj x t → p x ≠ p t) (hyz : K.Adj y z → p y ≠ p z)
    (hyt : K.Adj y t → p y ≠ p t) (hzt : K.Adj z t → p z ≠ p t) :
    ∀ u ∈ J, ∀ v ∈ J, K.Adj u v → p u ≠ p v := by
  intro u hu v hv huv
  rw [hJ] at hu hv
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
  all_goals first
    | exact (K.loopless.irrefl _ huv).elim
    | exact hxy huv | exact (hxy huv.symm).symm
    | exact hxz huv | exact (hxz huv.symm).symm
    | exact hxt huv | exact (hxt huv.symm).symm
    | exact hyz huv | exact (hyz huv.symm).symm
    | exact hyt huv | exact (hyt huv.symm).symm
    | exact hzt huv | exact (hzt huv.symm).symm

private lemma case_J_edge (K : SimpleGraph (Fin 22)) (htri : K.CliqueFree 3)
    (hdeg : ∀ i, 7 ≤ K.degree i ∧ K.degree i ≤ 10)
    (hadj : ∀ u v, K.Adj u v → K.degree u + K.degree v ≤ 18)
    {A I J : Finset (Fin 22)} (hJcard : J.card = 4)
    (hdegJ_eq : ∀ x ∈ J, (K.neighborFinset x ∩ A).card + (K.neighborFinset x ∩ I).card +
      (K.neighborFinset x ∩ J).card = K.degree x)
    (hmin_bd : ∀ j ∈ J, min (K.neighborFinset j ∩ A).card (K.neighborFinset j ∩ I).card ≤ 4)
    (htwo_col : ∀ (p₁ p₂ : Fin 22 → Bool),
      (∀ u ∈ J, ∀ v ∈ J, K.Adj u v → p₁ u ≠ p₁ v) →
      (∀ u ∈ J, ∀ v ∈ J, K.Adj u v → p₂ u ≠ p₂ v) →
      (∑ j ∈ J, if p₁ j = true then (K.neighborFinset j ∩ A).card else (K.neighborFinset j ∩ I).card) +
      (∑ j ∈ J, if p₂ j = true then (K.neighborFinset j ∩ A).card else (K.neighborFinset j ∩ I).card) ≤ 32 →
      ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) < 34)
    (hJedge : ∃ u ∈ J, ∃ w ∈ J, K.Adj u w) :
    ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) < 34 := by
  obtain ⟨x, hxJ, y, hyJ, hxy⟩ := hJedge
  have hxy_ne : x ≠ y := hxy.ne
  have hrem_card : ((J.erase x).erase y).card = 2 := by
    have hy_ex : y ∈ J.erase x := mem_erase.mpr ⟨hxy_ne.symm, hyJ⟩
    rw [card_erase_of_mem hy_ex, card_erase_of_mem hxJ, hJcard]
  obtain ⟨z, t, hzt, hrem_eq⟩ := card_eq_two.mp hrem_card
  have hzJ : z ∈ J := mem_of_mem_erase (mem_of_mem_erase (hrem_eq ▸ mem_insert_self z {t}))
  have htJ : t ∈ J := mem_of_mem_erase (mem_of_mem_erase (hrem_eq ▸ mem_insert_of_mem (mem_singleton_self t)))
  have hxz_ne : x ≠ z := (mem_erase.mp (mem_of_mem_erase (hrem_eq ▸ mem_insert_self z {t}))).1.symm
  have hxt_ne : x ≠ t := (mem_erase.mp (mem_of_mem_erase (hrem_eq ▸ mem_insert_of_mem (mem_singleton_self t)))).1.symm
  have hyz_ne : y ≠ z := (mem_erase.mp (hrem_eq ▸ mem_insert_self z {t})).1.symm
  have hyt_ne : y ≠ t := (mem_erase.mp (hrem_eq ▸ mem_insert_of_mem (mem_singleton_self t))).1.symm
  have hJeq : J = {x, y, z, t} := by
    ext u
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hu
      by_cases hux : u = x
      · exact Or.inl hux
      · by_cases huy : u = y
        · exact Or.inr (Or.inl huy)
        · have hu_rem : u ∈ (J.erase x).erase y :=
            mem_erase.mpr ⟨huy, mem_erase.mpr ⟨hux, hu⟩⟩
          rw [hrem_eq] at hu_rem
          simp only [mem_insert, mem_singleton] at hu_rem
          exact Or.inr (Or.inr hu_rem)
    · rintro (rfl | rfl | rfl | rfl) <;> assumption
  have hdJ_ge : ∀ u ∈ J, ∀ v ∈ J, K.Adj u v → 1 ≤ (K.neighborFinset u ∩ J).card := by
    intro u _ v hv huv
    exact card_pos.mpr ⟨v, mem_inter.mpr ⟨(K.mem_neighborFinset u v).mpr huv, hv⟩⟩
  have hdJ_ge2 : ∀ u ∈ J, ∀ v₁ ∈ J, ∀ v₂ ∈ J, v₁ ≠ v₂ → K.Adj u v₁ → K.Adj u v₂ →
      2 ≤ (K.neighborFinset u ∩ J).card := by
    intro u _ v₁ hv₁ v₂ hv₂ hne h1 h2
    have hsub : ({v₁, v₂} : Finset (Fin 22)) ⊆ K.neighborFinset u ∩ J := by
      intro w hw
      rcases mem_insert.mp hw with hw1 | hw2
      · rw [hw1]; exact mem_inter.mpr ⟨(K.mem_neighborFinset u v₁).mpr h1, hv₁⟩
      · rw [mem_singleton.mp hw2]
        exact mem_inter.mpr ⟨(K.mem_neighborFinset u v₂).mpr h2, hv₂⟩
    exact (by rw [card_pair hne] : 2 ≤ ({v₁, v₂} : Finset (Fin 22)).card).trans (card_le_card hsub)
  have hsum4 : ∀ {a b c d : Fin 22}, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      J = {a, b, c, d} → ∀ f : Fin 22 → ℕ, ∑ j ∈ J, f j = f a + f b + f c + f d := by
    intro a b c d hab hac had hbc hbd hcd hJq f
    rw [hJq, sum_insert (show a ∉ ({b, c, d} : Finset (Fin 22)) by simp [hab, hac, had]),
      sum_insert (show b ∉ ({c, d} : Finset (Fin 22)) by simp [hbc, hbd]),
      sum_insert (show c ∉ ({d} : Finset (Fin 22)) by simp [hcd]), sum_singleton]
    omega
  -- Helper for 2 disjoint edges (a ~ b) and (c ~ d) with (a, c) and (b, d) non-edges
  have h2edges : ∀ (a b c d : Fin 22),
      a ∈ J → b ∈ J → c ∈ J → d ∈ J →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      J = {a, b, c, d} →
      K.Adj a b → K.Adj c d → ¬ K.Adj a c → ¬ K.Adj b d →
      ∃ col : Fin 22 → Bool, (∑ i, ∑ j, if K.Adj i j ∧ col i = col j then (1 : ℕ) else 0) < 34 := by
    intro a b c d haJ hbJ hcJ hdJ hab hac had hbc hbd hcd hJq ha_ab ha_cd hn_ac hn_bd
    let p₁ : Fin 22 → Bool := fun q => decide (q = a ∨ q = c)
    let p₂ : Fin 22 → Bool := fun q => !p₁ q
    have hp₁a : p₁ a = true := by simp [p₁]
    have hp₁b : p₁ b = false := by simp [p₁, hab.symm, hbc]
    have hp₁c : p₁ c = true := by simp [p₁]
    have hp₁d : p₁ d = false := by simp [p₁, had.symm, hcd.symm]
    apply htwo_col p₁ p₂
    · exact valid_color_four K hJq p₁ (by simp [hp₁a, hp₁b]) (fun h => (hn_ac h).elim)
        (by simp [hp₁a, hp₁d]) (by simp [hp₁b, hp₁c]) (fun h => (hn_bd h).elim) (by simp [hp₁c, hp₁d])
    · exact valid_color_four K hJq p₂ (by simp [p₂, hp₁a, hp₁b]) (fun h => (hn_ac h).elim)
        (by simp [p₂, hp₁a, hp₁d]) (by simp [p₂, hp₁b, hp₁c]) (fun h => (hn_bd h).elim)
        (by simp [p₂, hp₁c, hp₁d])
    · rw [hsum4 hab hac had hbc hbd hcd hJq, hsum4 hab hac had hbc hbd hcd hJq]
      simp only [p₂, hp₁a, hp₁b, hp₁c, hp₁d, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ite_true, ite_false]
      have hda := hdegJ_eq a haJ; have hdb := hdegJ_eq b hbJ
      have hdc := hdegJ_eq c hcJ; have hdd := hdegJ_eq d hdJ
      have h1a := hdJ_ge a haJ b hbJ ha_ab; have h1b := hdJ_ge b hbJ a haJ ha_ab.symm
      have h1c := hdJ_ge c hcJ d hdJ ha_cd; have h1d := hdJ_ge d hdJ c hcJ ha_cd.symm
      have h18_1 := hadj a b ha_ab; have h18_2 := hadj c d ha_cd
      omega
  -- Helper for P₃ (u ~ v ~ w) with isolated r
  have hP3 : ∀ (u v w r : Fin 22),
      u ∈ J → v ∈ J → w ∈ J → r ∈ J →
      u ≠ v → u ≠ w → u ≠ r → v ≠ w → v ≠ r → w ≠ r →
      J = {u, v, w, r} →
      K.Adj u v → K.Adj v w → ¬ K.Adj u w → ¬ K.Adj u r → ¬ K.Adj v r → ¬ K.Adj w r →
      ∃ col : Fin 22 → Bool, (∑ i, ∑ j, if K.Adj i j ∧ col i = col j then (1 : ℕ) else 0) < 34 := by
    intro u v w r huJ hvJ hwJ hrJ huv huw hur hvw hvr hwr hJq ha_uv ha_vw hn_uw hn_ur hn_vr hn_wr
    let cr := decide ((K.neighborFinset r ∩ A).card ≤ (K.neighborFinset r ∩ I).card)
    let p₁ : Fin 22 → Bool := fun q => if q = r then cr else decide (q = u ∨ q = w)
    let p₂ : Fin 22 → Bool := fun q => if q = r then cr else !decide (q = u ∨ q = w)
    have hp₁u : p₁ u = true := by simp [p₁, hur]
    have hp₁v : p₁ v = false := by simp [p₁, hvr, huv.symm, hvw]
    have hp₁w : p₁ w = true := by simp [p₁, hwr]
    have hp₁r : p₁ r = cr := by simp [p₁]
    have hp₂u : p₂ u = false := by simp [p₂, hur]
    have hp₂v : p₂ v = true := by simp [p₂, hvr, huv.symm, hvw]
    have hp₂w : p₂ w = false := by simp [p₂, hwr]
    have hp₂r : p₂ r = cr := by simp [p₂]
    apply htwo_col p₁ p₂
    · exact valid_color_four K hJq p₁ (by simp [hp₁u, hp₁v]) (fun h => (hn_uw h).elim)
        (fun h => (hn_ur h).elim) (by simp [hp₁v, hp₁w]) (fun h => (hn_vr h).elim) (fun h => (hn_wr h).elim)
    · exact valid_color_four K hJq p₂ (by simp [hp₂u, hp₂v]) (fun h => (hn_uw h).elim)
        (fun h => (hn_ur h).elim) (by simp [hp₂v, hp₂w]) (fun h => (hn_vr h).elim) (fun h => (hn_wr h).elim)
    · rw [hsum4 huv huw hur hvw hvr hwr hJq, hsum4 huv huw hur hvw hvr hwr hJq]
      simp only [hp₁u, hp₁v, hp₁w, hp₁r, hp₂u, hp₂v, hp₂w, hp₂r,
        Bool.false_eq_true, ite_true, ite_false]
      have hdu := hdegJ_eq u huJ; have hdv := hdegJ_eq v hvJ; have hdw := hdegJ_eq w hwJ
      have h1u := hdJ_ge u huJ v hvJ ha_uv
      have h2v := hdJ_ge2 v hvJ u huJ w hwJ huw ha_uv.symm ha_vw
      have h1w := hdJ_ge w hwJ v hvJ ha_vw.symm
      have h1 := hadj u v ha_uv; have h2 := hadj v w ha_vw
      have hdu_le := (hdeg u).2; have hdv_le := (hdeg v).2; have hdw_le := (hdeg w).2
      have hmr := hmin_bd r hrJ
      by_cases hcr : (K.neighborFinset r ∩ A).card ≤ (K.neighborFinset r ∩ I).card
      · simp only [cr, hcr, decide_true, ite_true]
        rw [min_eq_left hcr] at hmr; omega
      · simp only [cr, hcr, decide_false, Bool.false_eq_true, ite_false]
        rw [min_eq_right (le_of_not_ge hcr)] at hmr; omega
  -- Helper for star K_{1,3}
  have hStar : ∀ (c l₁ l₂ l₃ : Fin 22),
      c ∈ J → l₁ ∈ J → l₂ ∈ J → l₃ ∈ J →
      c ≠ l₁ → c ≠ l₂ → c ≠ l₃ → l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ →
      J = {c, l₁, l₂, l₃} →
      K.Adj c l₁ → K.Adj c l₂ → K.Adj c l₃ →
      ¬ K.Adj l₁ l₂ → ¬ K.Adj l₁ l₃ → ¬ K.Adj l₂ l₃ →
      ∃ col : Fin 22 → Bool, (∑ i, ∑ j, if K.Adj i j ∧ col i = col j then (1 : ℕ) else 0) < 34 := by
    intro c l₁ l₂ l₃ hcJ h1J h2J h3J hc1 hc2 hc3 h12 h13 h23 hJq ha1 ha2 ha3 hn12 hn13 hn23
    let p₁ : Fin 22 → Bool := fun q => decide (q = c)
    let p₂ : Fin 22 → Bool := fun q => !p₁ q
    have hp₁c : p₁ c = true := by simp [p₁]
    have hp₁1 : p₁ l₁ = false := by simp [p₁, hc1.symm]
    have hp₁2 : p₁ l₂ = false := by simp [p₁, hc2.symm]
    have hp₁3 : p₁ l₃ = false := by simp [p₁, hc3.symm]
    apply htwo_col p₁ p₂
    · exact valid_color_four K hJq p₁ (by simp [hp₁c, hp₁1]) (by simp [hp₁c, hp₁2])
        (by simp [hp₁c, hp₁3]) (fun h => (hn12 h).elim) (fun h => (hn13 h).elim) (fun h => (hn23 h).elim)
    · exact valid_color_four K hJq p₂ (by simp [p₂, hp₁c, hp₁1]) (by simp [p₂, hp₁c, hp₁2])
        (by simp [p₂, hp₁c, hp₁3]) (fun h => (hn12 h).elim) (fun h => (hn13 h).elim) (fun h => (hn23 h).elim)
    · rw [hsum4 hc1 hc2 hc3 h12 h13 h23 hJq, hsum4 hc1 hc2 hc3 h12 h13 h23 hJq]
      simp only [p₂, hp₁c, hp₁1, hp₁2, hp₁3, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ite_true, ite_false]
      have hdc := hdegJ_eq c hcJ; have hd1 := hdegJ_eq l₁ h1J
      have hd2 := hdegJ_eq l₂ h2J; have hd3 := hdegJ_eq l₃ h3J
      have h3c : 3 ≤ (K.neighborFinset c ∩ J).card := by
        have hsub : ({l₁, l₂, l₃} : Finset (Fin 22)) ⊆ K.neighborFinset c ∩ J := by
          intro w hw
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with hw1 | hw2 | hw3
          · rw [hw1]; exact mem_inter.mpr ⟨(K.mem_neighborFinset c l₁).mpr ha1, h1J⟩
          · rw [hw2]; exact mem_inter.mpr ⟨(K.mem_neighborFinset c l₂).mpr ha2, h2J⟩
          · rw [hw3]; exact mem_inter.mpr ⟨(K.mem_neighborFinset c l₃).mpr ha3, h3J⟩
        have hc3' : ({l₁, l₂, l₃} : Finset (Fin 22)).card = 3 := by
          rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
        exact hc3'.symm.le.trans (card_le_card hsub)
      have h1l1 := hdJ_ge l₁ h1J c hcJ ha1.symm
      have h1l2 := hdJ_ge l₂ h2J c hcJ ha2.symm
      have h1l3 := hdJ_ge l₃ h3J c hcJ ha3.symm
      have h1 := hadj c l₁ ha1; have h2 := hadj c l₂ ha2; have h3 := hadj c l₃ ha3
      have hc_le := (hdeg c).2; have h1_le := (hdeg l₁).2
      have h2_le := (hdeg l₂).2; have h3_le := (hdeg l₃).2
      omega
  -- Now split on K.Adj z t
  by_cases hzt_adj : K.Adj z t
  · by_cases hxz : K.Adj x z
    · have hxt : ¬ K.Adj x t := fun h' => htri _ (is3Clique_triple_iff.mpr ⟨hxz, h', hzt_adj⟩)
      have hyz : ¬ K.Adj y z := fun h' => htri _ (is3Clique_triple_iff.mpr ⟨hxy, hxz, h'⟩)
      exact h2edges x y t z hxJ hyJ htJ hzJ hxy_ne hxt_ne hxz_ne hyt_ne hyz_ne hzt.symm
        (by rw [hJeq]; ext u; simp only [mem_insert, mem_singleton]; tauto)
        hxy hzt_adj.symm hxt hyz
    · by_cases hyt : K.Adj y t
      · have hyz : ¬ K.Adj y z := fun h' => htri _ (is3Clique_triple_iff.mpr ⟨h', hyt, hzt_adj⟩)
        have hxt : ¬ K.Adj x t := fun h' => htri _ (is3Clique_triple_iff.mpr ⟨hxy, h', hyt⟩)
        exact h2edges x y t z hxJ hyJ htJ hzJ hxy_ne hxt_ne hxz_ne hyt_ne hyz_ne hzt.symm
          (by rw [hJeq]; ext u; simp only [mem_insert, mem_singleton]; tauto)
          hxy hzt_adj.symm hxt hyz
      · exact h2edges x y z t hxJ hyJ hzJ htJ hxy_ne hxz_ne hxt_ne hyz_ne hyt_ne hzt hJeq
          hxy hzt_adj hxz hyt
  · by_cases hxz : K.Adj x z
    · have hyz : ¬ K.Adj y z := fun h => htri _ (is3Clique_triple_iff.mpr ⟨hxy, hxz, h⟩)
      by_cases hxt : K.Adj x t
      · have hyt : ¬ K.Adj y t := fun h => htri _ (is3Clique_triple_iff.mpr ⟨hxy, hxt, h⟩)
        exact hStar x y z t hxJ hyJ hzJ htJ hxy_ne hxz_ne hxt_ne hyz_ne hyt_ne hzt hJeq
          hxy hxz hxt hyz hyt hzt_adj
      · by_cases hyt : K.Adj y t
        · exact h2edges z x y t hzJ hxJ hyJ htJ hxz_ne.symm hyz_ne.symm hzt hxy_ne hxt_ne hyt_ne
            (by rw [hJeq]; ext u; simp only [mem_insert, mem_singleton]; tauto)
            hxz.symm hyt (fun h => hyz h.symm) hxt
        · exact hP3 z x y t hzJ hxJ hyJ htJ hxz_ne.symm hyz_ne.symm hzt hxy_ne hxt_ne hyt_ne
            (by rw [hJeq]; ext u; simp only [mem_insert, mem_singleton]; tauto)
            hxz.symm hxy (fun h => hyz h.symm) hzt_adj hxt hyt
    · by_cases hyz : K.Adj y z
      · by_cases hxt : K.Adj x t
        · have hyt : ¬ K.Adj y t := fun h => htri _ (is3Clique_triple_iff.mpr ⟨hxy, hxt, h⟩)
          exact h2edges t x y z htJ hxJ hyJ hzJ hxt_ne.symm hyt_ne.symm hzt.symm hxy_ne hxz_ne hyz_ne
            (by rw [hJeq]; ext u; simp only [mem_insert, mem_singleton]; tauto)
            hxt.symm hyz (fun h => hyt h.symm) hxz
        · by_cases hyt : K.Adj y t
          · exact hStar y x z t hyJ hxJ hzJ htJ hxy_ne.symm hyz_ne hyt_ne hxz_ne hxt_ne hzt
              (by rw [hJeq]; ext u; simp only [mem_insert, mem_singleton]; tauto)
              hxy.symm hyz hyt hxz hxt hzt_adj
          · exact hP3 x y z t hxJ hyJ hzJ htJ hxy_ne hxz_ne hxt_ne hyz_ne hyt_ne hzt hJeq
              hxy hyz hxz hxt hyt hzt_adj
      · by_cases hxt : K.Adj x t
        · have hyt : ¬ K.Adj y t := fun h => htri _ (is3Clique_triple_iff.mpr ⟨hxy, hxt, h⟩)
          exact hP3 t x y z htJ hxJ hyJ hzJ hxt_ne.symm hyt_ne.symm hzt.symm hxy_ne hxz_ne hyz_ne
            (by rw [hJeq]; ext u; simp only [mem_insert, mem_singleton]; tauto)
            hxt.symm hxy (fun h => hyt h.symm) (fun h => hzt_adj h.symm) hxz hyz
        · by_cases hyt : K.Adj y t
          · exact hP3 x y t z hxJ hyJ htJ hzJ hxy_ne hxt_ne hxz_ne hyt_ne hyz_ne hzt.symm
              (by rw [hJeq]; ext u; simp only [mem_insert, mem_singleton]; tauto)
              hxy hyt hxt hxz hyz (fun h => hzt_adj h.symm)
          · -- Single edge (x, y), z and t isolated
            let cz := decide ((K.neighborFinset z ∩ A).card ≤ (K.neighborFinset z ∩ I).card)
            let ct := decide ((K.neighborFinset t ∩ A).card ≤ (K.neighborFinset t ∩ I).card)
            let p₁ : Fin 22 → Bool := fun q =>
              if q = z then cz else if q = t then ct else decide (q = x)
            let p₂ : Fin 22 → Bool := fun q =>
              if q = z then cz else if q = t then ct else !decide (q = x)
            have hp₁x : p₁ x = true := by simp [p₁, hxz_ne, hxt_ne]
            have hp₁y : p₁ y = false := by simp [p₁, hyz_ne, hyt_ne, hxy_ne.symm]
            have hp₁z : p₁ z = cz := by simp [p₁]
            have hp₁t : p₁ t = ct := by simp [p₁, hzt.symm]
            have hp₂x : p₂ x = false := by simp [p₂, hxz_ne, hxt_ne]
            have hp₂y : p₂ y = true := by simp [p₂, hyz_ne, hyt_ne, hxy_ne.symm]
            have hp₂z : p₂ z = cz := by simp [p₂]
            have hp₂t : p₂ t = ct := by simp [p₂, hzt.symm]
            apply htwo_col p₁ p₂
            · exact valid_color_four K hJeq p₁ (by simp [hp₁x, hp₁y])
                (fun h => (hxz h).elim) (fun h => (hxt h).elim)
                (fun h => (hyz h).elim) (fun h => (hyt h).elim) (fun h => (hzt_adj h).elim)
            · exact valid_color_four K hJeq p₂ (by simp [hp₂x, hp₂y])
                (fun h => (hxz h).elim) (fun h => (hxt h).elim)
                (fun h => (hyz h).elim) (fun h => (hyt h).elim) (fun h => (hzt_adj h).elim)
            · rw [hsum4 hxy_ne hxz_ne hxt_ne hyz_ne hyt_ne hzt hJeq,
                  hsum4 hxy_ne hxz_ne hxt_ne hyz_ne hyt_ne hzt hJeq]
              simp only [hp₁x, hp₁y, hp₁z, hp₁t, hp₂x, hp₂y, hp₂z, hp₂t,
                Bool.false_eq_true, ite_true, ite_false]
              have hdx := hdegJ_eq x hxJ; have hdy := hdegJ_eq y hyJ
              have h1x := hdJ_ge x hxJ y hyJ hxy; have h1y := hdJ_ge y hyJ x hxJ hxy.symm
              have h18 := hadj x y hxy
              have hmz := hmin_bd z hzJ; have hmt := hmin_bd t htJ
              by_cases hcz : (K.neighborFinset z ∩ A).card ≤ (K.neighborFinset z ∩ I).card <;>
              by_cases hct : (K.neighborFinset t ∩ A).card ≤ (K.neighborFinset t ∩ I).card
              · simp only [cz, ct, hcz, hct, decide_true, ite_true]
                rw [min_eq_left hcz] at hmz; rw [min_eq_left hct] at hmt; omega
              · simp only [cz, ct, hcz, hct, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
                rw [min_eq_left hcz] at hmz; rw [min_eq_right (le_of_not_ge hct)] at hmt; omega
              · simp only [cz, ct, hcz, hct, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
                rw [min_eq_right (le_of_not_ge hcz)] at hmz; rw [min_eq_left hct] at hmt; omega
              · simp only [cz, ct, hcz, hct, decide_false, Bool.false_eq_true, ite_false]
                rw [min_eq_right (le_of_not_ge hcz)] at hmz; rw [min_eq_right (le_of_not_ge hct)] at hmt; omega

private lemma case_J_indep (K : SimpleGraph (Fin 22)) (htri : K.CliqueFree 3)
    (hdeg : ∀ i, 7 ≤ K.degree i ∧ K.degree i ≤ 10)
    {v₀ : Fin 22} {A B I J : Finset (Fin 22)}
    (hAcard : A.card = 10) (hAeq : A = K.neighborFinset v₀)
    (hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ K.Adj x y) (hv₀A : v₀ ∉ A)
    (hIB : I ⊆ B) (hJB : J ⊆ B) (hIcard : I.card = 7) (hJcard : J.card = 4)
    (hIind : ∀ x ∈ I, ∀ y ∈ I, ¬ K.Adj x y)
    (hJind : ∀ u ∈ J, ∀ v ∈ J, ¬ K.Adj u v)
    (hv₀I' : v₀ ∉ I) (hv₀J' : v₀ ∉ J)
    (hAI : Disjoint A I) (hAJ : Disjoint A J) (hIJ : Disjoint I J)
    (hv₀I : ∀ y ∈ I, ¬ K.Adj v₀ y) (hv₀J : ∀ y ∈ J, ¬ K.Adj v₀ y)
    (hcover : {v₀} ∪ A ∪ I ∪ J = univ)
    (hecIJ : 17 ≤ ec K I J)
    (hdegB : ∀ x ∈ B, K.degree x =
      (K.neighborFinset x ∩ A).card + (K.neighborFinset x ∩ I).card +
      (K.neighborFinset x ∩ J).card)
    (hdegA : ∀ a ∈ A, 6 ≤ (K.neighborFinset a ∩ I).card + (K.neighborFinset a ∩ J).card)
    (hadj_AJ_bound : ∀ a ∈ A, ∀ j ∈ J, K.Adj a j →
      (K.neighborFinset j ∩ I).card ≤ (K.neighborFinset a ∩ J).card + 1)
    (hcol_J : ∀ (p : Fin 22 → Bool),
      (∀ u ∈ J, ∀ v ∈ J, K.Adj u v → p u ≠ p v) →
      mono K (A ∪ J.filter (fun j => p j = true)) =
        2 * ∑ j ∈ J, if p j = true then (K.neighborFinset j ∩ A).card
                     else (K.neighborFinset j ∩ I).card) :
    ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) < 34 := by
  have hecJJ : ec K J J = 0 := ec_eq_zero K hJind
  have hdegJ_ind : ∀ j ∈ J, (K.neighborFinset j ∩ A).card + (K.neighborFinset j ∩ I).card = K.degree j := by
    intro j hj
    have h := hdegB j (hJB hj)
    have hz : (K.neighborFinset j ∩ J).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro w hw
      exact hJind j hj w (mem_inter.mp hw).2 ((K.mem_neighborFinset j w).mp (mem_inter.mp hw).1)
    omega
  let p_opt : Fin 22 → Bool := fun j =>
    decide ((K.neighborFinset j ∩ A).card ≤ (K.neighborFinset j ∩ I).card)
  have hp_opt_valid : ∀ u ∈ J, ∀ v ∈ J, K.Adj u v → p_opt u ≠ p_opt v :=
    fun u hu v hv huv => (hJind u hu v hv huv).elim
  by_cases hopt : (∑ j ∈ J, min (K.neighborFinset j ∩ A).card (K.neighborFinset j ∩ I).card) ≤ 16
  · refine ⟨fun i => decide (i ∈ A ∪ J.filter (fun j => p_opt j = true)), ?_⟩
    change mono K (A ∪ J.filter (fun j => p_opt j = true)) < 34
    rw [hcol_J p_opt hp_opt_valid]
    have hsum_eq : (∑ j ∈ J, if p_opt j = true then (K.neighborFinset j ∩ A).card
                             else (K.neighborFinset j ∩ I).card) =
        ∑ j ∈ J, min (K.neighborFinset j ∩ A).card (K.neighborFinset j ∩ I).card := by
      apply sum_congr rfl; intro j _
      by_cases hle : (K.neighborFinset j ∩ A).card ≤ (K.neighborFinset j ∩ I).card
      · simp [p_opt, hle]
      · simp [p_opt, hle, min_eq_right (le_of_not_ge hle)]
    omega
  · push Not at hopt
    have hex_jstar : ∃ jstar ∈ J, (K.neighborFinset jstar ∩ A).card = 5 ∧
        (K.neighborFinset jstar ∩ I).card = 5 := by
      by_contra hno
      push Not at hno
      have hle4 : ∀ j ∈ J, min (K.neighborFinset j ∩ A).card (K.neighborFinset j ∩ I).card ≤ 4 := by
        intro j hj
        have hd := hdegJ_ind j hj
        have h10 := (hdeg j).2
        by_contra hgt
        push Not at hgt
        exact hno j hj (by omega) (by omega)
      have hs := sum_le_sum hle4
      simp only [sum_const, hJcard, Nat.nsmul_eq_mul] at hs
      omega
    obtain ⟨jstar, hjstarJ, hjstarA, hjstarI⟩ := hex_jstar
    let A₁ := K.neighborFinset jstar ∩ A
    let A₀ := A \ A₁
    let I₅ := K.neighborFinset jstar ∩ I
    let I₂ := I \ I₅
    have hA₁A : A₁ ⊆ A := inter_subset_right
    have hA₀A : A₀ ⊆ A := sdiff_subset
    have hAdisj : Disjoint A₀ A₁ := disjoint_sdiff_self_left
    have hAunion : A₀ ∪ A₁ = A := sdiff_union_of_subset hA₁A
    have hA₁card : A₁.card = 5 := hjstarA
    have hA₀card : A₀.card = 5 := by
      have hc := congrArg Finset.card hAunion
      rw [card_union_of_disjoint hAdisj, hA₁card, hAcard] at hc; omega
    have hI₅I : I₅ ⊆ I := inter_subset_right
    have hIdisj : Disjoint I₅ I₂ := disjoint_sdiff
    have hIunion : I₅ ∪ I₂ = I := union_sdiff_of_subset hI₅I
    have hI₅card : I₅.card = 5 := hjstarI
    have hI₂card : I₂.card = 2 := by
      have hc := congrArg Finset.card hIunion
      rw [card_union_of_disjoint hIdisj, hI₅card, hIcard] at hc; omega
    have hA₁_no_I₅ : ∀ a ∈ A₁, ∀ x ∈ I₅, ¬ K.Adj a x := by
      intro a ha x hx hax
      exact htri _ (is3Clique_triple_iff.mpr
        ⟨((K.mem_neighborFinset jstar a).mp (mem_inter.mp ha).1).symm,
         hax, (K.mem_neighborFinset jstar x).mp (mem_inter.mp hx).1⟩)
    have hA₁_full : ∀ a ∈ A₁, (∀ j ∈ J, K.Adj a j) ∧ (∀ x ∈ I₂, K.Adj a x) := by
      intro a ha
      have haA : a ∈ A := hA₁A ha
      have hsubI₂ : K.neighborFinset a ∩ I ⊆ I₂ := by
        intro x hx
        refine mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun hx5 => ?_⟩
        exact hA₁_no_I₅ a ha x hx5 ((K.mem_neighborFinset a x).mp (mem_inter.mp hx).1)
      have hdI_le : (K.neighborFinset a ∩ I).card ≤ 2 :=
        (card_le_card hsubI₂).trans hI₂card.le
      have hdJ_le : (K.neighborFinset a ∩ J).card ≤ 4 :=
        (card_le_card inter_subset_right).trans hJcard.le
      have h6 := hdegA a haA
      have heqJ : K.neighborFinset a ∩ J = J :=
        eq_of_subset_of_card_le inter_subset_right (by omega)
      have heqI₂ : K.neighborFinset a ∩ I = I₂ :=
        eq_of_subset_of_card_le hsubI₂ (by omega)
      refine ⟨fun j hj => (K.mem_neighborFinset a j).mp (mem_inter.mp (heqJ ▸ hj)).1,
        fun x hx => (K.mem_neighborFinset a x).mp (mem_inter.mp (heqI₂ ▸ hx)).1⟩
    have hJ_no_I₂ : ∀ j ∈ J, ∀ x ∈ I₂, ¬ K.Adj j x := by
      intro j hj x hx hjx
      obtain ⟨a₁, ha₁⟩ := card_pos.mp (by omega : 0 < A₁.card)
      exact htri _ (is3Clique_triple_iff.mpr
        ⟨(hA₁_full a₁ ha₁).1 j hj, (hA₁_full a₁ ha₁).2 x hx, hjx⟩)
    have hA₁_sub_J : ∀ j ∈ J, A₁ ⊆ K.neighborFinset j ∩ A := by
      intro j hj a ha
      exact mem_inter.mpr ⟨(K.mem_neighborFinset j a).mpr ((hA₁_full a ha).1 j hj).symm, hA₁A ha⟩
    have hdA_split : ∀ j ∈ J,
        (K.neighborFinset j ∩ A).card = 5 + (K.neighborFinset j ∩ A₀).card := by
      intro j hj
      have heq : K.neighborFinset j ∩ A = A₁ ∪ (K.neighborFinset j ∩ A₀) := by
        ext a
        simp only [mem_inter, mem_union]
        constructor
        · intro ⟨haj, haA⟩
          rw [← hAunion] at haA
          rcases mem_union.mp haA with ha0 | ha1
          · exact Or.inr ⟨haj, ha0⟩
          · exact Or.inl ha1
        · rintro (ha1 | ⟨haj, ha0⟩)
          · exact mem_inter.mp (hA₁_sub_J j hj ha1)
          · exact ⟨haj, hA₀A ha0⟩
      rw [heq, card_union_of_disjoint (hAdisj.symm.mono_right inter_subset_right), hA₁card]
    have hdI_le_5 : ∀ j ∈ J,
        (K.neighborFinset j ∩ I).card + (K.neighborFinset j ∩ A₀).card ≤ 5 := by
      intro j hj
      have h1 := hdegJ_ind j hj
      have h2 := hdA_split j hj
      have h10 := (hdeg j).2
      omega
    have hecI_sum : ec K I J = ∑ j ∈ J, (K.neighborFinset j ∩ I).card := by
      rw [ec_comm]; unfold ec; apply sum_congr rfl; intro j _
      rw [← card_filter]; congr 1; ext x; simp [and_comm]
    have hecA₀_sum : ec K A₀ J = ∑ j ∈ J, (K.neighborFinset j ∩ A₀).card := by
      rw [ec_comm]; unfold ec; apply sum_congr rfl; intro j _
      rw [← card_filter]; congr 1; ext a; simp [and_comm]
    have hecA₀_le3 : ec K A₀ J ≤ 3 := by
      have hs := sum_le_sum hdI_le_5
      rw [sum_add_distrib, ← hecI_sum, ← hecA₀_sum, sum_const, hJcard, Nat.nsmul_eq_mul] at hs
      omega
    by_cases hA₀J_le1 : ec K A₀ J ≤ 1
    · let S₁ := insert v₀ (A₀ ∪ J)
      refine ⟨fun i => decide (i ∈ S₁), ?_⟩
      change mono K S₁ < 34
      have hS₁c : S₁ᶜ = A₁ ∪ I := by
        ext x
        simp only [S₁, mem_compl, mem_insert, mem_union]
        have hx : x ∈ ({v₀} ∪ A ∪ I ∪ J : Finset (Fin 22)) := by rw [hcover]; exact mem_univ x
        simp only [mem_union, mem_singleton, ← hAunion] at hx
        constructor
        · intro hnot
          push Not at hnot
          rcases hx with ((rfl | (hx0 | hx1)) | hxI) | hxJ
          · exact (hnot.1 rfl).elim
          · exact (hnot.2.1 hx0).elim
          · exact Or.inl hx1
          · exact Or.inr hxI
          · exact (hnot.2.2 hxJ).elim
        · rintro (hx1 | hxI)
          · rintro (rfl | h0 | hJ)
            · exact hv₀A (hA₁A hx1)
            · exact (Finset.disjoint_left.mp hAdisj h0) hx1
            · exact (Finset.disjoint_left.mp hAJ (hA₁A hx1)) hJ
          · rintro (rfl | h0 | hJ)
            · exact hv₀I' hxI
            · exact (Finset.disjoint_left.mp hAI (hA₀A h0)) hxI
            · exact (Finset.disjoint_left.mp hIJ hxI) hJ
      rw [mono_eq_ec, hS₁c]
      have hA₀J_disj : Disjoint A₀ J := hAJ.mono_left hA₀A
      have hv₀_A₀J : v₀ ∉ A₀ ∪ J := by
        simp only [mem_union, not_or]; exact ⟨fun h => hv₀A (hA₀A h), hv₀J'⟩
      have hecS₁ : ec K S₁ S₁ = 2 * (5 + ec K A₀ J) := by
        dsimp only [S₁]
        rw [← singleton_union,
          ec_self_union K (disjoint_singleton_left.mpr hv₀_A₀J),
          ec_singleton_self K v₀,
          ec_self_union K hA₀J_disj,
          ec_eq_zero K (fun x hx y hy => hAind x (hA₀A hx) y (hA₀A hy)), hecJJ,
          ec_union_right K hA₀J_disj, ec_singleton_left,
          ec_singleton_zero K v₀ J hv₀J]
        have hv₀A₀ : (K.neighborFinset v₀ ∩ A₀).card = 5 := by
          rw [← hAeq, inter_eq_right.mpr hA₀A, hA₀card]
        omega
      have hA₁I_disj : Disjoint A₁ I := hAI.mono_left hA₁A
      have hecS₁c : ec K (A₁ ∪ I) (A₁ ∪ I) = 20 := by
        rw [ec_self_union K hA₁I_disj,
          ec_eq_zero K (fun x hx y hy => hAind x (hA₁A hx) y (hA₁A hy)),
          ec_eq_zero K hIind, ← hIunion, ec_union_right K hIdisj,
          ec_eq_zero K hA₁_no_I₅]
        have hA₁I₂ : ec K A₁ I₂ = 10 := by
          unfold ec
          have h1 : ∀ a ∈ A₁, (∑ x ∈ I₂, if K.Adj a x then (1 : ℕ) else 0) = 2 := by
            intro a ha
            have h2 : (∑ x ∈ I₂, if K.Adj a x then (1 : ℕ) else 0) = ∑ _x ∈ I₂, (1 : ℕ) :=
              sum_congr rfl fun x hx => if_pos ((hA₁_full a ha).2 x hx)
            rw [h2, sum_const, hI₂card]
            rfl
          rw [sum_congr rfl h1, sum_const, hA₁card]
          rfl
        omega
      omega
    · by_cases hex_a3 : ∃ a ∈ A₀, 3 ≤ (K.neighborFinset a ∩ J).card
      · obtain ⟨astar, hastar0, hastar3⟩ := hex_a3
        have hsub_le : (K.neighborFinset astar ∩ J).card ≤ ec K A₀ J := by
          rw [← ec_singleton_left]
          exact ec_mono_left K (singleton_subset_iff.mpr hastar0)
        have hcard3 : (K.neighborFinset astar ∩ J).card = 3 := by omega
        let NJ := K.neighborFinset astar ∩ J
        let U := NJ.biUnion (fun j => K.neighborFinset j ∩ I)
        have hUI₅ : U ⊆ I₅ := by
          intro x hx
          obtain ⟨j, hj, hxI⟩ := mem_biUnion.mp hx
          have hjJ : j ∈ J := (mem_inter.mp hj).2
          have hxj : K.Adj j x := (K.mem_neighborFinset j x).mp (mem_inter.mp hxI).1
          have hxI' : x ∈ I := (mem_inter.mp hxI).2
          rw [← hIunion] at hxI'
          rcases mem_union.mp hxI' with hx5 | hx2
          · exact hx5
          · exact (hJ_no_I₂ j hjJ x hx2 hxj).elim
        have hU_disj : Disjoint (K.neighborFinset astar ∩ I) U := by
          rw [Finset.disjoint_left]
          intro x hxa hxU
          obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hxU
          exact htri _ (is3Clique_triple_iff.mpr
            ⟨(K.mem_neighborFinset astar j).mp (mem_inter.mp hj).1,
             (K.mem_neighborFinset astar x).mp (mem_inter.mp hxa).1,
             (K.mem_neighborFinset j x).mp (mem_inter.mp hxj).1⟩)
        have hU_card : U.card ≤ 4 := by
          have hle : (K.neighborFinset astar ∩ I).card + U.card ≤ 7 := by
            rw [← card_union_of_disjoint hU_disj, ← hIcard]
            exact card_le_card (union_subset inter_subset_right (hUI₅.trans hI₅I))
          have h6 := hdegA astar (hA₀A hastar0)
          omega
        have hex_x5 : ∃ x₅ ∈ I₅, x₅ ∉ U := by
          by_contra hno
          push Not at hno
          have hc := card_le_card (show I₅ ⊆ U from hno)
          omega
        obtain ⟨x₅, hx₅I₅, hx₅U⟩ := hex_x5
        have hx₅A₁ : Disjoint (K.neighborFinset x₅) A₁ := by
          rw [Finset.disjoint_left]
          intro a hax ha1
          exact hA₁_no_I₅ a ha1 x₅ hx₅I₅ ((K.mem_neighborFinset x₅ a).mp hax).symm
        have hx₅J_sub : K.neighborFinset x₅ ∩ J ⊆ J \ NJ := by
          intro j hj
          refine mem_sdiff.mpr ⟨(mem_inter.mp hj).2, fun hjNJ => hx₅U ?_⟩
          exact mem_biUnion.mpr ⟨j, hjNJ, mem_inter.mpr
            ⟨(K.mem_neighborFinset j x₅).mpr ((K.mem_neighborFinset x₅ j).mp (mem_inter.mp hj).1).symm,
             hI₅I hx₅I₅⟩⟩
        have hx₅J_card : (K.neighborFinset x₅ ∩ J).card ≤ 1 := by
          have hNJ_sub : NJ ⊆ J := inter_subset_right
          have hc := card_sdiff_of_subset hNJ_sub
          have hNJc : NJ.card = 3 := hcard3
          exact (card_le_card hx₅J_sub).trans (by omega)
        have hx₅A_sub : K.neighborFinset x₅ ∩ A ⊆ A₀ := by
          intro a ha
          refine mem_sdiff.mpr ⟨(mem_inter.mp ha).2, fun ha1 => ?_⟩
          exact (Finset.disjoint_left.mp hx₅A₁ (mem_inter.mp ha).1) ha1
        have hx₅A_card : (K.neighborFinset x₅ ∩ A).card ≤ 5 :=
          (card_le_card hx₅A_sub).trans hA₀card.le
        have hx₅I_card : (K.neighborFinset x₅ ∩ I).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro y hy
          exact hIind x₅ (hI₅I hx₅I₅) y (mem_inter.mp hy).2 ((K.mem_neighborFinset x₅ y).mp (mem_inter.mp hy).1)
        have hdx₅ := hdegB x₅ (hIB (hI₅I hx₅I₅))
        have hlo5 := (hdeg x₅).1
        omega
      · push Not at hex_a3
        have hdI_le3_of_pos : ∀ j ∈ J, 0 < (K.neighborFinset j ∩ A₀).card →
            (K.neighborFinset j ∩ I).card ≤ 3 := by
          intro j hj hpos
          obtain ⟨a, ha⟩ := card_pos.mp hpos
          have ha0 : a ∈ A₀ := (mem_inter.mp ha).2
          have haj : K.Adj a j := ((K.mem_neighborFinset j a).mp (mem_inter.mp ha).1).symm
          have hbd := hadj_AJ_bound a (hA₀A ha0) j hj haj
          have hle2 := hex_a3 a ha0
          omega
        let Jpos := J.filter (fun j => 0 < (K.neighborFinset j ∩ A₀).card)
        have hJpos_ne : Jpos.Nonempty := by
          by_contra hemp
          rw [not_nonempty_iff_eq_empty] at hemp
          have hzero : ec K A₀ J = 0 := by
            rw [hecA₀_sum]
            apply sum_eq_zero
            intro j hj
            by_contra hnz
            have hmem : j ∈ Jpos := mem_filter.mpr ⟨hj, Nat.pos_of_ne_zero hnz⟩
            rw [hemp] at hmem
            exact notMem_empty j hmem
          omega
        have hJpos_card : Jpos.card = 1 := by
          by_contra hne1
          have hge2 : 2 ≤ Jpos.card := by
            have hpos := card_pos.mpr hJpos_ne; omega
          have hsum_bd : ec K I J ≤ 16 := by
            rw [hecI_sum]
            have hsplit : J = Jpos ∪ (J \ Jpos) := (union_sdiff_of_subset (filter_subset _ _)).symm
            have hdj : Disjoint Jpos (J \ Jpos) := disjoint_sdiff
            rw [hsplit, sum_union hdj]
            have h1 : (∑ j ∈ Jpos, (K.neighborFinset j ∩ I).card) ≤ 3 * Jpos.card := by
              calc
                _ ≤ ∑ _j ∈ Jpos, 3 := sum_le_sum fun j hj =>
                  hdI_le3_of_pos j (mem_filter.mp hj).1 (mem_filter.mp hj).2
                _ = 3 * Jpos.card := by rw [sum_const, Nat.nsmul_eq_mul, mul_comm]
            have h2 : (∑ j ∈ J \ Jpos, (K.neighborFinset j ∩ I).card) ≤ 5 * (J \ Jpos).card := by
              calc
                _ ≤ ∑ _j ∈ J \ Jpos, 5 := sum_le_sum fun j hj => by
                  have h := hdI_le_5 j (mem_sdiff.mp hj).1; omega
                _ = 5 * (J \ Jpos).card := by rw [sum_const, Nat.nsmul_eq_mul, mul_comm]
            have hcs : Jpos.card + (J \ Jpos).card = 4 := by
              rw [← card_union_of_disjoint hdj, ← hsplit, hJcard]
            omega
          omega
        obtain ⟨j₀, hJpos_eq⟩ := card_eq_one.mp hJpos_card
        have hj₀J : j₀ ∈ J := (mem_filter.mp (hJpos_eq ▸ mem_singleton_self j₀)).1
        have hno_other : ∀ j ∈ J, j ≠ j₀ → (K.neighborFinset j ∩ A₀).card = 0 := by
          intro j hj hne
          by_contra hnz
          have hmem : j ∈ Jpos := mem_filter.mpr ⟨hj, Nat.pos_of_ne_zero hnz⟩
          rw [hJpos_eq] at hmem
          exact hne (mem_singleton.mp hmem)
        let S := K.neighborFinset j₀ ∩ A₀
        have hScard : 2 ≤ S.card := by
          have hsum_eq : ec K A₀ J = S.card := by
            rw [hecA₀_sum, ← sum_erase_add _ _ hj₀J]
            have hz : (∑ j ∈ J.erase j₀, (K.neighborFinset j ∩ A₀).card) = 0 :=
              sum_eq_zero fun j hj => hno_other j (mem_of_mem_erase hj) (mem_erase.mp hj).1
            dsimp only [S]
            omega
          omega
        have hdIj₀_le2 : (K.neighborFinset j₀ ∩ I).card ≤ 2 := by
          obtain ⟨a, haS⟩ := card_pos.mp (by omega : 0 < S.card)
          have ha0 : a ∈ A₀ := (mem_inter.mp haS).2
          have haj₀ : K.Adj a j₀ := ((K.mem_neighborFinset j₀ a).mp (mem_inter.mp haS).1).symm
          have hdJa : (K.neighborFinset a ∩ J).card = 1 := by
            have heq : K.neighborFinset a ∩ J = {j₀} := by
              ext j
              simp only [mem_inter, mem_singleton]
              constructor
              · intro ⟨haj, hjJ⟩
                by_contra hne
                have hz := hno_other j hjJ hne
                rw [card_eq_zero, eq_empty_iff_forall_notMem] at hz
                exact hz a (mem_inter.mpr ⟨(K.mem_neighborFinset j a).mpr
                  ((K.mem_neighborFinset a j).mp haj).symm, ha0⟩)
              · intro hjj₀
                rw [hjj₀]
                exact ⟨(K.mem_neighborFinset a j₀).mpr haj₀, hj₀J⟩
            rw [heq, card_singleton]
          have hbd := hadj_AJ_bound a (hA₀A ha0) j₀ hj₀J haj₀
          omega
        let NI := K.neighborFinset j₀ ∩ I
        have hNII₅ : NI ⊆ I₅ := by
          intro x hx
          have hxI : x ∈ I := (mem_inter.mp hx).2
          rw [← hIunion] at hxI
          rcases mem_union.mp hxI with hx5 | hx2
          · exact hx5
          · exact (hJ_no_I₂ j₀ hj₀J x hx2 ((K.mem_neighborFinset j₀ x).mp (mem_inter.mp hx).1)).elim
        have hNI_card : NI.card = 2 := by
          have hsum_le : ec K I J ≤ NI.card + 15 := by
            rw [hecI_sum, ← sum_erase_add _ _ hj₀J]
            have hrest : (∑ j ∈ J.erase j₀, (K.neighborFinset j ∩ I).card) ≤ 15 := by
              calc
                _ ≤ ∑ _j ∈ J.erase j₀, 5 := sum_le_sum fun j hj => by
                  have h := hdI_le_5 j (mem_of_mem_erase hj); omega
                _ = 15 := by rw [sum_const, card_erase_of_mem hj₀J, hJcard]; rfl
            dsimp only [NI]
            omega
          have hNI_le2 : NI.card ≤ 2 := hdIj₀_le2
          omega
        let S₂ := A ∪ NI
        refine ⟨fun i => decide (i ∈ S₂), ?_⟩
        change mono K S₂ < 34
        have hANIdisj : Disjoint A NI := hAI.mono_right inter_subset_right
        have hS₂c : S₂ᶜ = insert v₀ (J ∪ (I \ NI)) := by
          ext x
          simp only [S₂, mem_compl, mem_union, mem_insert, mem_sdiff]
          have hx : x ∈ ({v₀} ∪ A ∪ I ∪ J : Finset (Fin 22)) := by rw [hcover]; exact mem_univ x
          simp only [mem_union, mem_singleton] at hx
          constructor
          · intro hnot
            push Not at hnot
            rcases hx with ((rfl | hxA) | hxI) | hxJ
            · exact Or.inl rfl
            · exact (hnot.1 hxA).elim
            · exact Or.inr (Or.inr ⟨hxI, hnot.2⟩)
            · exact Or.inr (Or.inl hxJ)
          · rintro (rfl | hxJ | ⟨hxI, hxNI⟩)
            · exact fun h => h.elim hv₀A (fun h1 => hv₀I' (hI₅I (hNII₅ h1)))
            · exact fun h => h.elim (fun hA => (Finset.disjoint_left.mp hAJ hA) hxJ)
                (fun h1 => (Finset.disjoint_left.mp hIJ (hI₅I (hNII₅ h1))) hxJ)
            · exact fun h => h.elim (fun hA => (Finset.disjoint_left.mp hAI hA) hxI) hxNI
        rw [mono_eq_ec, hS₂c]
        have hec_A_NI : ec K A NI ≤ 6 := by
          have hA_no : ∀ a ∈ A₁ ∪ S, ∀ x ∈ NI, ¬ K.Adj a x := by
            intro a ha x hx hax
            rcases mem_union.mp ha with ha1 | haS
            · exact hA₁_no_I₅ a ha1 x (hNII₅ hx) hax
            · exact htri _ (is3Clique_triple_iff.mpr
                ⟨((K.mem_neighborFinset j₀ a).mp (mem_inter.mp haS).1).symm,
                 hax, (K.mem_neighborFinset j₀ x).mp (mem_inter.mp hx).1⟩)
          have hsub : A₁ ∪ S ⊆ A := union_subset hA₁A (inter_subset_right.trans hA₀A)
          have hA_sp : A = (A₁ ∪ S) ∪ (A \ (A₁ ∪ S)) := (union_sdiff_of_subset hsub).symm
          rw [hA_sp, ec_union_left K disjoint_sdiff, ec_eq_zero K hA_no, zero_add]
          have hdisj_A1S : Disjoint A₁ S := hAdisj.symm.mono_right inter_subset_right
          have hcard_rest : (A \ (A₁ ∪ S)).card ≤ 3 := by
            rw [card_sdiff_of_subset hsub, card_union_of_disjoint hdisj_A1S, hAcard, hA₁card]
            omega
          exact (ec_le_card_mul K _ _).trans (by rw [hNI_card]; omega)
        have hecS₂ : ec K S₂ S₂ ≤ 12 := by
          rw [ec_self_union K hANIdisj, ec_eq_zero K hAind,
            ec_eq_zero K (fun x hx y hy => hIind x (hI₅I (hNII₅ hx)) y (hI₅I (hNII₅ hy)))]
          omega
        have hec_J_rem : ec K J (I \ NI) ≤ 9 := by
          have hJ_sp : J = {j₀} ∪ J.erase j₀ := by
            rw [singleton_union, insert_erase hj₀J]
          have hdjJ : Disjoint ({j₀} : Finset (Fin 22)) (J.erase j₀) :=
            disjoint_singleton_left.mpr (notMem_erase j₀ J)
          have hj₀_no : ∀ u ∈ ({j₀} : Finset (Fin 22)), ∀ x ∈ I \ NI, ¬ K.Adj u x := by
            intro u hu x hx hux
            rw [mem_singleton.mp hu] at hux
            exact (mem_sdiff.mp hx).2 (mem_inter.mpr
              ⟨(K.mem_neighborFinset j₀ x).mpr hux, (mem_sdiff.mp hx).1⟩)
          rw [hJ_sp, ec_union_left K hdjJ, ec_eq_zero K hj₀_no, zero_add]
          have hI_sp : I \ NI = (I₅ \ NI) ∪ I₂ := by
            ext x
            simp only [mem_sdiff, mem_union, I₂]
            constructor
            · intro ⟨hxI, hxNI⟩
              rw [← hIunion] at hxI
              rcases mem_union.mp hxI with hx5 | hx2
              · exact Or.inl ⟨hx5, hxNI⟩
              · exact Or.inr (mem_sdiff.mp hx2)
            · rintro (⟨hx5, hxNI⟩ | ⟨hxI, hx5⟩)
              · exact ⟨hI₅I hx5, hxNI⟩
              · exact ⟨hxI, fun h => hx5 (hNII₅ h)⟩
          have hdjI : Disjoint (I₅ \ NI) I₂ := hIdisj.mono_left sdiff_subset
          rw [hI_sp, ec_union_right K hdjI,
            ec_eq_zero K (fun j hj x hx => hJ_no_I₂ j (mem_of_mem_erase hj) x hx), add_zero]
          have hc1 : (J.erase j₀).card = 3 := by rw [card_erase_of_mem hj₀J, hJcard]
          have hc2 : (I₅ \ NI).card = 3 := by
            rw [card_sdiff_of_subset hNII₅, hI₅card, hNI_card]
          exact (ec_le_card_mul K _ _).trans (by rw [hc1, hc2])
        have hecS₂c : ec K (insert v₀ (J ∪ (I \ NI))) (insert v₀ (J ∪ (I \ NI))) ≤ 18 := by
          have hv₀_not : v₀ ∉ J ∪ (I \ NI) := by
            simp only [mem_union, not_or]; exact ⟨hv₀J', fun h => hv₀I' (mem_sdiff.mp h).1⟩
          have hJ_Irem : Disjoint J (I \ NI) := hIJ.symm.mono_right sdiff_subset
          rw [← singleton_union, ec_self_union K (disjoint_singleton_left.mpr hv₀_not),
            ec_singleton_self K v₀,
            ec_singleton_zero K v₀ (J ∪ (I \ NI)) (fun y hy => (mem_union.mp hy).elim (hv₀J y) (fun hyI => hv₀I y (mem_sdiff.mp hyI).1)),
            ec_self_union K hJ_Irem, hecJJ,
            ec_eq_zero K (fun x hx y hy => hIind x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1)]
          omega
        omega

theorem solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R1.H2 := by
  intro K hmax hdeg hv0 h7 _ _ hadj hroot
  have htri : K.CliqueFree 3 := hmax.1
  obtain ⟨v₀, hv₀deg⟩ := hv0
  let A : Finset (Fin 22) := K.neighborFinset v₀
  have hAcard : A.card = 10 := by rw [K.card_neighborFinset_eq_degree, hv₀deg]
  have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ K.Adj x y := indep_neighbor K htri v₀
  have hv₀A : v₀ ∉ A := by simp [A]
  have hAdeg_le : ∀ a ∈ A, K.degree a ≤ 8 := by
    intro a ha
    have h := hadj v₀ a ((K.mem_neighborFinset v₀ a).mp ha)
    omega
  have hex_a₀ : ∃ a₀ ∈ A, K.degree a₀ = 8 := by
    by_contra hno
    push Not at hno
    have hsub : A ⊆ univ.filter (fun i => K.degree i ≤ 7) := by
      intro a ha
      have hle := hAdeg_le a ha
      have hne := hno a ha
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    have hc := card_le_card hsub
    omega
  obtain ⟨a₀, ha₀A, ha₀deg⟩ := hex_a₀
  let B : Finset (Fin 22) := (insert v₀ A)ᶜ
  have hBcard : B.card = 11 := by
    rw [card_compl, card_insert_of_notMem hv₀A, hAcard, Fintype.card_fin]
  have hv₀B : v₀ ∉ B := by simp [B]
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro a ha hB
    exact (mem_compl.mp hB) (mem_insert_of_mem ha)
  have hv₀_no_B : ∀ y ∈ B, ¬ K.Adj v₀ y := by
    intro y hy hadjv
    have hyA : y ∈ A := (K.mem_neighborFinset v₀ y).mpr hadjv
    exact (Finset.disjoint_left.mp hAB hyA) hy
  let I : Finset (Fin 22) := K.neighborFinset a₀ ∩ B
  have hIB : I ⊆ B := inter_subset_right
  have hIind : ∀ x ∈ I, ∀ y ∈ I, ¬ K.Adj x y := fun x hx y hy =>
    indep_neighbor K htri a₀ x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
  have hIcard : I.card = 7 := by
    have hna₀ : K.neighborFinset a₀ = insert v₀ I := by
      ext x
      simp only [I, mem_insert, mem_inter, K.mem_neighborFinset]
      constructor
      · intro hax
        by_cases hx0 : x = v₀
        · exact Or.inl hx0
        · right
          refine ⟨hax, mem_compl.mpr ?_⟩
          intro hmem
          rcases mem_insert.mp hmem with rfl | hxA
          · exact hx0 rfl
          · exact hAind a₀ ha₀A x hxA hax
      · rintro (hx0 | ⟨hax, _⟩)
        · rw [hx0]; exact ((K.mem_neighborFinset v₀ a₀).mp ha₀A).symm
        · exact hax
    have hv₀I : v₀ ∉ I := fun h => hv₀B (hIB h)
    have hc := congrArg Finset.card hna₀
    rw [K.card_neighborFinset_eq_degree, ha₀deg, card_insert_of_notMem hv₀I] at hc
    omega
  let J : Finset (Fin 22) := B \ I
  have hJB : J ⊆ B := sdiff_subset
  have hIJ : Disjoint I J := disjoint_sdiff
  have hIUJ : I ∪ J = B := union_sdiff_of_subset hIB
  have hJcard : J.card = 4 := by
    have hc := congrArg Finset.card hIUJ
    rw [card_union_of_disjoint hIJ, hIcard, hBcard] at hc
    omega
  have hv₀I' : v₀ ∉ I := fun h => hv₀B (hIB h)
  have hv₀J' : v₀ ∉ J := fun h => hv₀B (hJB h)
  have hAI : Disjoint A I := hAB.mono_right hIB
  have hAJ : Disjoint A J := hAB.mono_right hJB
  have hv₀I : ∀ y ∈ I, ¬ K.Adj v₀ y := fun y hy => hv₀_no_B y (hIB hy)
  have hv₀J : ∀ y ∈ J, ¬ K.Adj v₀ y := fun y hy => hv₀_no_B y (hJB hy)
  have hcover : {v₀} ∪ A ∪ I ∪ J = univ := by
    ext x
    simp only [mem_union, mem_singleton, mem_univ, iff_true]
    by_cases hx : x ∈ insert v₀ A
    · rcases mem_insert.mp hx with rfl | hxA
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inl (Or.inr hxA))
    · have hxB : x ∈ B := mem_compl.mpr hx
      rw [← hIUJ] at hxB
      rcases mem_union.mp hxB with hxI | hxJ
      · exact Or.inl (Or.inr hxI)
      · exact Or.inr hxJ
  have hecB : 34 ≤ ec K J J + 2 * ec K I J := by
    have huniv : A ∪ insert v₀ B = univ := by
      ext x
      simp only [mem_union, mem_insert, mem_univ, iff_true, B, mem_compl]
      tauto
    have hdisjAB : Disjoint A (insert v₀ B) := by
      rw [disjoint_insert_right]
      exact ⟨hv₀A, hAB⟩
    have htot : ec K univ univ = 2 * K.edgeFinset.card := by
      rw [ec_univ_right, K.sum_degrees_eq_twice_card_edges]
    rw [← huniv, ec_self_union K hdisjAB, ec_eq_zero K hAind] at htot
    have hA_rest : ec K A (insert v₀ B) = ∑ a ∈ A, K.degree a := by
      have h1 := ec_union_right K hdisjAB (X := A)
      rw [huniv, ec_eq_zero K hAind, zero_add, ec_univ_right] at h1
      exact h1.symm
    have hv₀B_self : ec K (insert v₀ B) (insert v₀ B) = ec K B B := by
      rw [← singleton_union, ec_self_union K (disjoint_singleton_left.mpr hv₀B),
        ec_singleton_self K v₀, ec_singleton_zero K v₀ B hv₀_no_B]
      omega
    rw [hA_rest, hv₀B_self] at htot
    have hBsplit : ec K B B = ec K J J + 2 * ec K I J := by
      rw [← hIUJ, ec_self_union K hIJ, ec_eq_zero K hIind]
      omega
    have hr := hroot v₀
    change (∑ a ∈ A, K.degree a) + 17 ≤ K.edgeFinset.card at hr
    omega
  have hdegB : ∀ x ∈ B, K.degree x =
      (K.neighborFinset x ∩ A).card + (K.neighborFinset x ∩ I).card +
      (K.neighborFinset x ∩ J).card := by
    intro x hx
    apply deg_split_three K hAI hAJ hIJ
    intro y hy
    have hyu : y ∈ ({v₀} ∪ A ∪ I ∪ J : Finset (Fin 22)) := by rw [hcover]; exact mem_univ y
    simp only [mem_union, mem_singleton] at hyu ⊢
    rcases hyu with ((hy0 | hyA) | hyI) | hyJ
    · rw [hy0] at hy; exact (hv₀_no_B x hx ((K.mem_neighborFinset x v₀).mp hy).symm).elim
    · exact Or.inl (Or.inl hyA)
    · exact Or.inl (Or.inr hyI)
    · exact Or.inr hyJ
  have hdegA : ∀ a ∈ A, 6 ≤ (K.neighborFinset a ∩ I).card + (K.neighborFinset a ∩ J).card := by
    intro a ha
    have hsub : K.neighborFinset a ⊆ {v₀} ∪ I ∪ J := by
      intro y hy
      have hyu : y ∈ ({v₀} ∪ A ∪ I ∪ J : Finset (Fin 22)) := by rw [hcover]; exact mem_univ y
      simp only [mem_union, mem_singleton] at hyu ⊢
      rcases hyu with ((rfl | hyA) | hyI) | hyJ
      · exact Or.inl (Or.inl rfl)
      · exact (hAind a ha y hyA ((K.mem_neighborFinset a y).mp hy)).elim
      · exact Or.inl (Or.inr hyI)
      · exact Or.inr hyJ
    have hsp := deg_split_three K (disjoint_singleton_left.mpr hv₀I')
      (disjoint_singleton_left.mpr hv₀J') hIJ hsub
    have h1 : (K.neighborFinset a ∩ {v₀}).card ≤ 1 :=
      (card_le_card inter_subset_right).trans (by simp)
    have hlo := (hdeg a).1
    omega
  have hadj_AJ_bound : ∀ a ∈ A, ∀ j ∈ J, K.Adj a j →
      (K.neighborFinset j ∩ I).card ≤ (K.neighborFinset a ∩ J).card + 1 := by
    intro a ha j _ haj
    have hdisj : Disjoint (K.neighborFinset a ∩ I) (K.neighborFinset j ∩ I) := by
      rw [Finset.disjoint_left]
      intro x hxa hxj
      exact htri _ (is3Clique_triple_iff.mpr
        ⟨haj, (K.mem_neighborFinset a x).mp (mem_inter.mp hxa).1,
          (K.mem_neighborFinset j x).mp (mem_inter.mp hxj).1⟩)
    have hle : (K.neighborFinset a ∩ I).card + (K.neighborFinset j ∩ I).card ≤ 7 := by
      rw [← card_union_of_disjoint hdisj, ← hIcard]
      exact card_le_card (union_subset inter_subset_right inter_subset_right)
    have h6 := hdegA a ha
    omega
  have hcol_J : ∀ (p : Fin 22 → Bool),
      (∀ u ∈ J, ∀ v ∈ J, K.Adj u v → p u ≠ p v) →
      mono K (A ∪ J.filter (fun j => p j = true)) =
        2 * ∑ j ∈ J, if p j = true then (K.neighborFinset j ∩ A).card
                     else (K.neighborFinset j ∩ I).card := by
    intro p hp
    let J₀ := J.filter (fun j => p j = true)
    let J₁ := J.filter (fun j => p j = false)
    have hJsplit : J = J₀ ∪ J₁ := by
      ext j; simp only [J₀, J₁, mem_union, mem_filter]
      cases p j <;> simp
    have hJdisj : Disjoint J₀ J₁ := by
      rw [Finset.disjoint_left]; intro j h0 h1
      simp only [J₀, J₁, mem_filter] at h0 h1
      rw [h0.2] at h1; exact Bool.noConfusion h1.2
    have hi0 : ∀ u ∈ J₀, ∀ v ∈ J₀, ¬ K.Adj u v := by
      intro u hu v hv huv
      exact hp u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 huv
        ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
    have hi1 : ∀ u ∈ J₁, ∀ v ∈ J₁, ¬ K.Adj u v := by
      intro u hu v hv huv
      exact hp u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 huv
        ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
    rw [cut_bipartition K hAind hIind hi0 hi1 hv₀I hv₀J hJsplit hJdisj hcover
      hv₀A hv₀I' hv₀J' hAI hAJ hIJ]
    congr 1
    have hA0 : ec K A J₀ = ∑ j ∈ J₀, (K.neighborFinset j ∩ A).card := by
      rw [ec_comm]; unfold ec; apply sum_congr rfl; intro j _
      rw [← card_filter]; congr 1; ext a; simp [and_comm]
    have hI1 : ec K I J₁ = ∑ j ∈ J₁, (K.neighborFinset j ∩ I).card := by
      rw [ec_comm]; unfold ec; apply sum_congr rfl; intro j _
      rw [← card_filter]; congr 1; ext i; simp [and_comm]
    rw [hA0, hI1]
    have hsum : (∑ j ∈ J, if p j = true then (K.neighborFinset j ∩ A).card
                          else (K.neighborFinset j ∩ I).card) =
        (∑ j ∈ J₀, (K.neighborFinset j ∩ A).card) + (∑ j ∈ J₁, (K.neighborFinset j ∩ I).card) := by
      conv_lhs => rw [hJsplit]
      rw [sum_union hJdisj]
      congr 1
      · exact sum_congr rfl fun j hj => by simp [(mem_filter.mp hj).2]
      · exact sum_congr rfl fun j hj => by simp [(mem_filter.mp hj).2]
    omega
  have htwo_col : ∀ (p₁ p₂ : Fin 22 → Bool),
      (∀ u ∈ J, ∀ v ∈ J, K.Adj u v → p₁ u ≠ p₁ v) →
      (∀ u ∈ J, ∀ v ∈ J, K.Adj u v → p₂ u ≠ p₂ v) →
      (∑ j ∈ J, if p₁ j = true then (K.neighborFinset j ∩ A).card else (K.neighborFinset j ∩ I).card) +
      (∑ j ∈ J, if p₂ j = true then (K.neighborFinset j ∩ A).card else (K.neighborFinset j ∩ I).card) ≤ 32 →
      ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) < 34 := by
    intro p₁ p₂ hp₁ hp₂ hle
    apply exists_cut_of_sum_le (S₁ := A ∪ J.filter (fun j => p₁ j = true))
      (S₂ := A ∪ J.filter (fun j => p₂ j = true))
    rw [hcol_J p₁ hp₁, hcol_J p₂ hp₂]
    omega
  by_cases hJedge : ∃ u ∈ J, ∃ w ∈ J, K.Adj u w
  · have hmin_bd : ∀ j ∈ J, min (K.neighborFinset j ∩ A).card (K.neighborFinset j ∩ I).card ≤ 4 := by
      obtain ⟨u, huJ, w, hwJ, huw⟩ := hJedge
      intro j hj
      by_cases hI5 : (K.neighborFinset j ∩ I).card ≤ 4
      · exact (min_le_right _ _).trans hI5
      · apply (min_le_left _ _).trans
        have hzero : (K.neighborFinset j ∩ A).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro a ha
          have haA : a ∈ A := (mem_inter.mp ha).2
          have haj : K.Adj a j := ((K.mem_neighborFinset j a).mp (mem_inter.mp ha).1).symm
          have hbd := hadj_AJ_bound a haA j hj haj
          have hleJ : (K.neighborFinset a ∩ J).card ≤ J.card := card_le_card inter_subset_right
          have heqJ : K.neighborFinset a ∩ J = J :=
            eq_of_subset_of_card_le inter_subset_right (by omega)
          have hau : K.Adj a u := (K.mem_neighborFinset a u).mp (mem_inter.mp (heqJ ▸ huJ)).1
          have haw : K.Adj a w := (K.mem_neighborFinset a w).mp (mem_inter.mp (heqJ ▸ hwJ)).1
          exact htri _ (is3Clique_triple_iff.mpr ⟨hau, haw, huw⟩)
        omega
    exact case_J_edge K htri hdeg hadj hJcard (fun x hx => (hdegB x (hJB hx)).symm)
      hmin_bd htwo_col hJedge
  · push Not at hJedge
    have hecJJ : ec K J J = 0 := ec_eq_zero K hJedge
    exact case_J_indep K htri hdeg hAcard rfl hAind hv₀A hIB hJB hIcard hJcard
      hIind hJedge hv₀I' hv₀J' hAI hAJ hIJ hv₀I hv₀J hcover (by omega)
      hdegB hdegA hadj_AJ_bound hcol_J

end OMA.P_Erdos23_n5_H2

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R1.H2 :=
  OMA.P_Erdos23_n5_H2.solution
