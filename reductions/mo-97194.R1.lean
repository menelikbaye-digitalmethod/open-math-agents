import OMAStatements.S_mo_97194

/-!
# Special 1-factorizations of `(k + 1)`-regular bipartite graphs: reduction to Kelly's conjecture

Relabelling the right side of the bipartite graph by the perfect matching `μ` turns `adj` into a
binary relation `T x y ↔ adj x (μ y) ∧ x ≠ y` on `Fin (2k + 1)`. The 4-cycle condition of
`GoodMatching` makes `T` asymmetric; `(k + 1)`-regularity makes every vertex have outdegree `k`
and indegree `k`, which together account for all `2k` other vertices, so `T` is a `k`-regular
tournament on `2k + 1` vertices. Under `σ i = μ * π i`, the desired 1-factorization is
equivalent to decomposing `T` into `k` arc-disjoint directed Hamilton cycles (Kelly's conjecture).

This reduction proves the exact equivalence to Kelly's conjecture and settles the base cases
`k = 0`, `k = 1` (unique directed `3`-cycle), and `k = 2` (every `2`-regular tournament on `5`
vertices is isomorphic to the rotational tournament `C_5(1, 2)` and decomposes into two directed
`5`-cycles). For `k ≥ 3`, the remaining problem splits into circulant regular tournaments (`H1`)
and non-circulant regular tournaments (`H2`).
-/

namespace OMA.R_mo_97194_R1

open OMA.S_mo_97194

private lemma relabel_regular_tournament {k : ℕ}
    (adj : Fin (2 * k + 1) → Fin (2 * k + 1) → Prop) (μ : Equiv.Perm (Fin (2 * k + 1)))
    (hreg : Regular adj (k + 1)) (hgood : GoodMatching adj μ) :
    let T : Fin (2 * k + 1) → Fin (2 * k + 1) → Prop := fun x y => adj x (μ y) ∧ x ≠ y
    (∀ x, ¬ T x x) ∧
    (∀ x y, T x y → ¬ T y x) ∧
    (∀ x y, x ≠ y → T x y ∨ T y x) ∧
    (∀ x, {y | T x y}.ncard = k) ∧
    (∀ y, {x | T x y}.ncard = k) := by
  classical
  intro T
  have hirr : ∀ x, ¬ T x x := fun x h => h.2 rfl
  have hasym : ∀ x y, T x y → ¬ T y x := fun x y h1 h2 => hgood.2 x y h1.2 ⟨h1.1, h2.1⟩
  have hout : ∀ x, {y | T x y}.ncard = k := by
    intro x
    have himg : μ '' {y | adj x (μ y)} = {z | adj x z} := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hz; exact ⟨μ.symm z, by simpa using hz, by simp⟩
    have hcard_all : {y | adj x (μ y)}.ncard = k + 1 := by
      have := Set.ncard_image_of_injective {y | adj x (μ y)} μ.injective
      rw [himg, hreg.1 x] at this
      exact this.symm
    have hdiff : {y | T x y} = {y | adj x (μ y)} \ {x} := by
      ext y
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, Ne.symm h2⟩⟩
    have hx_mem : x ∈ {y | adj x (μ y)} := hgood.1 x
    rw [hdiff]
    have hins := Set.ncard_insert_of_notMem (a := x) (s := {y | adj x (μ y)} \ {x})
      (by simp) (Set.toFinite _)
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx_mem, hcard_all] at hins
    omega
  have hin : ∀ y, {x | T x y}.ncard = k := by
    intro y
    have hcard_all : {x | adj x (μ y)}.ncard = k + 1 := hreg.2 (μ y)
    have hdiff : {x | T x y} = {x | adj x (μ y)} \ {y} := by
      ext x; simp [T]
    have hy_mem : y ∈ {x | adj x (μ y)} := hgood.1 y
    rw [hdiff]
    have hins := Set.ncard_insert_of_notMem (a := y) (s := {x | adj x (μ y)} \ {y})
      (by simp) (Set.toFinite _)
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hy_mem, hcard_all] at hins
    omega
  have htot : ∀ x y, x ≠ y → T x y ∨ T y x := by
    intro x y hxy
    have hdisj : Disjoint {z | T x z} {z | T z x} :=
      Set.disjoint_left.mpr fun z h1 h2 => hasym x z h1 h2
    have hsub : {z | T x z} ∪ {z | T z x} ⊆ {z : Fin (2 * k + 1) | z ≠ x} := by
      intro z hz
      rcases hz with h1 | h2
      · exact h1.2.symm
      · exact h2.2
    have hunion_card : ({z | T x z} ∪ {z | T z x}).ncard = 2 * k := by
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hout x, hin x]
      omega
    have hne_card : ({z : Fin (2 * k + 1) | z ≠ x}).ncard = 2 * k := by
      have h1 : ({z : Fin (2 * k + 1) | z ≠ x}) = ((Finset.univ.erase x : Finset _) : Set _) := by
        ext z; simp
      rw [h1, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ x),
        Finset.card_univ, Fintype.card_fin]
      omega
    have heq : {z | T x z} ∪ {z | T z x} = {z : Fin (2 * k + 1) | z ≠ x} :=
      Set.eq_of_subset_of_ncard_le hsub (by rw [hunion_card, hne_card]) (Set.toFinite _)
    have hy_mem : y ∈ {z | T x z} ∪ {z | T z x} := by rw [heq]; exact hxy.symm
    exact hy_mem
  exact ⟨hirr, hasym, htot, hout, hin⟩

private lemma of_tournament_decomp {k : ℕ}
    (adj : Fin (2 * k + 1) → Fin (2 * k + 1) → Prop) (μ : Equiv.Perm (Fin (2 * k + 1)))
    (hreg : Regular adj (k + 1)) (hgood : GoodMatching adj μ)
    (π : Fin k → Equiv.Perm (Fin (2 * k + 1)))
    (harc : ∀ i x, adj x (μ (π i x)) ∧ x ≠ π i x)
    (hdisj : ∀ i j x, i ≠ j → π i x ≠ π j x)
    (hcyc : ∀ i, (π i).IsCycle ∧ (π i).support = Finset.univ) :
    ∃ σ : Fin k → Equiv.Perm (Fin (2 * k + 1)), OneFactorization adj μ σ ∧
      ∀ i, (μ⁻¹ * σ i).IsCycle ∧ (μ⁻¹ * σ i).support = Finset.univ := by
  classical
  let σ : Fin k → Equiv.Perm (Fin (2 * k + 1)) := fun i => μ * π i
  have hcancel : ∀ i, μ⁻¹ * σ i = π i := fun i => by
    simp only [σ, ← mul_assoc, inv_mul_cancel, one_mul]
  refine ⟨σ, ⟨?_, ?_, ?_, ?_⟩, fun i => by rw [hcancel i]; exact hcyc i⟩
  · intro i x
    exact (harc i x).1
  · intro i x h
    have hx : π i x = x := μ.injective h
    exact (harc i x).2 hx.symm
  · intro i j x hij h
    exact hdisj i j x hij (μ.injective h)
  · intro x y hxy
    by_cases hμ : y = μ x
    · exact Or.inl hμ
    · right
      let S_img : Finset (Fin (2 * k + 1)) := Finset.univ.image (fun i : Fin k => σ i x)
      have hcard_img : S_img.card = k := by
        rw [Finset.card_image_of_injective _ (fun i j h => by
          by_contra hij
          exact hdisj i j x hij (μ.injective h)), Finset.card_univ, Fintype.card_fin]
      have hsub : (S_img : Set (Fin (2 * k + 1))) ⊆ {z | adj x z} \ {μ x} := by
        intro z hz
        rw [Finset.mem_coe, Finset.mem_image] at hz
        obtain ⟨i, _, rfl⟩ := hz
        refine ⟨(harc i x).1, ?_⟩
        intro heq
        exact (harc i x).2 (μ.injective heq).symm
      have hdiff_card : ({z | adj x z} \ {μ x}).ncard = k := by
        have hmem_μ : μ x ∈ {z | adj x z} := hgood.1 x
        have hins := Set.ncard_insert_of_notMem (a := μ x) (s := {z | adj x z} \ {μ x})
          (by simp) (Set.toFinite _)
        rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hmem_μ, hreg.1 x] at hins
        omega
      have heq : (S_img : Set (Fin (2 * k + 1))) = {z | adj x z} \ {μ x} :=
        Set.eq_of_subset_of_ncard_le hsub
          (by rw [Set.ncard_coe_finset, hcard_img, hdiff_card]) (Set.toFinite _)
      have hy_mem : y ∈ (S_img : Set (Fin (2 * k + 1))) := by
        rw [heq]; exact ⟨hxy, hμ⟩
      rw [Finset.mem_coe, Finset.mem_image] at hy_mem
      obtain ⟨i, _, hi⟩ := hy_mem
      exact ⟨i, hi.symm⟩

private lemma fullCycle_of_equiv {n : ℕ} (hn : 2 ≤ n) (e : Fin n ≃ Fin n) :
    let c : Equiv.Perm (Fin n) := e.symm.trans ((finRotate n).trans e)
    c.IsCycle ∧ c.support = Finset.univ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  intro c
  have hne_rot : ∀ x : Fin (k + 2), finRotate (k + 2) x ≠ x := by
    intro x h
    have hv := congrArg Fin.val h
    rw [finRotate_apply, Fin.val_add_one] at hv
    split_ifs at hv with hlast
    · have : x.val = k + 1 := by simpa [Fin.ext_iff] using hlast
      omega
    · omega
  have hrot_cyc : (finRotate (k + 2)).IsCycle := by
    refine ⟨⟨0, by omega⟩, hne_rot ⟨0, by omega⟩, ?_⟩
    intro y _
    refine ⟨(y.val : ℤ), ?_⟩
    change ((finRotate (k + 2)) ^ y.val) ⟨0, by omega⟩ = y
    have hpow : ∀ m : ℕ, (((finRotate (k + 2)) ^ m) ⟨0, by omega⟩).val = m % (k + 2) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add_one]
        split_ifs with hlast
        · have hval : (((finRotate (k + 2)) ^ m) ⟨0, by omega⟩).val = k + 1 := by
            simpa [Fin.ext_iff] using hlast
          have hm : m % (k + 2) = k + 1 := ih.symm.trans hval
          rw [Nat.add_mod, hm, Nat.mod_eq_of_lt (show 1 < k + 2 by omega),
            show k + 1 + 1 = k + 2 by omega, Nat.mod_self]
        · have hval : (((finRotate (k + 2)) ^ m) ⟨0, by omega⟩).val ≠ k + 1 := by
            intro heq; exact hlast (Fin.ext (by simpa using heq))
          have hlt : m % (k + 2) < k + 1 := by
            have := Nat.mod_lt m (show 0 < k + 2 by omega)
            omega
          rw [ih, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k + 2 by omega),
            Nat.mod_eq_of_lt (show m % (k + 2) + 1 < k + 2 by omega)]
    ext
    rw [hpow y.val, Nat.mod_eq_of_lt y.isLt]
  have hc_eq : c = e * finRotate (k + 2) * e⁻¹ := by
    ext x; rfl
  refine ⟨?_, ?_⟩
  · rw [hc_eq]
    exact hrot_cyc.conj
  · ext x
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
    intro h
    have h1 : finRotate (k + 2) (e.symm x) = e.symm x := e.injective (by simpa [c] using h)
    exact hne_rot (e.symm x) h1

private lemma kelly_k1 (T : Fin 3 → Fin 3 → Prop)
    (hirr : ∀ x, ¬ T x x) (hasym : ∀ x y, T x y → ¬ T y x)
    (htot : ∀ x y, x ≠ y → T x y ∨ T y x)
    (hout : ∀ x, {y | T x y}.ncard = 1) :
    ∃ π : Fin 1 → Equiv.Perm (Fin 3),
      (∀ i x, T x (π i x)) ∧ (∀ i j x, i ≠ j → π i x ≠ π j x) ∧
      ∀ i, (π i).IsCycle ∧ (π i).support = Finset.univ := by
  classical
  have hne : ∀ x : Fin 3, ({y | T x y}).Nonempty := fun x => by
    rw [← Set.ncard_pos (Set.toFinite _), hout x]; omega
  rcases htot 0 1 (by decide) with h01 | h10
  · have h02_not : ¬ T 0 2 := by
      intro h02
      have hsub : ({1, 2} : Finset (Fin 3)) ⊆ ({y | T 0 y}).toFinset := by
        intro z hz
        rw [Set.mem_toFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hle := Finset.card_le_card hsub
      have h12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
      have hcard0 : ({y | T 0 y}).toFinset.card = 1 := by
        rw [← Set.ncard_eq_toFinset_card']; exact hout 0
      omega
    have h20 : T 2 0 := (htot 0 2 (by decide)).resolve_left h02_not
    have h12 : T 1 2 := by
      rcases htot 1 2 (by decide) with h12 | h21
      · exact h12
      · exfalso
        have hsub : ({0, 1} : Finset (Fin 3)) ⊆ ({y | T 2 y}).toFinset := by
          intro z hz
          rw [Set.mem_toFinset]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hle := Finset.card_le_card hsub
        have h01c : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
        have hcard2 : ({y | T 2 y}).toFinset.card = 1 := by
          rw [← Set.ncard_eq_toFinset_card']; exact hout 2
        omega
    let π0 : Equiv.Perm (Fin 3) := (Equiv.refl (Fin 3)).symm.trans ((finRotate 3).trans (Equiv.refl (Fin 3)))
    refine ⟨fun _ => π0, ?_, ?_, ?_⟩
    · intro _ x
      fin_cases x
      · exact h01
      · exact h12
      · exact h20
    · intro i j _ hij; exfalso; exact hij (Subsingleton.elim i j)
    · intro _
      exact fullCycle_of_equiv (by omega : 2 ≤ 3) (Equiv.refl (Fin 3))
  · have h02 : T 0 2 := by
      obtain ⟨y, hy⟩ := hne 0
      fin_cases y
      · exact absurd hy (hirr 0)
      · exact absurd hy (hasym 1 0 h10)
      · exact hy
    have h21 : T 2 1 := by
      rcases htot 2 1 (by decide) with h21 | h12
      · exact h21
      · exfalso
        have hsub : ({0, 2} : Finset (Fin 3)) ⊆ ({y | T 1 y}).toFinset := by
          intro z hz
          rw [Set.mem_toFinset]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hle := Finset.card_le_card hsub
        have h02c : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
        have hcard1 : ({y | T 1 y}).toFinset.card = 1 := by
          rw [← Set.ncard_eq_toFinset_card']; exact hout 1
        omega
    let e : Fin 3 ≃ Fin 3 := Equiv.swap 1 2
    let π0 : Equiv.Perm (Fin 3) := e.symm.trans ((finRotate 3).trans e)
    have hp0 : π0 0 = 2 := by decide
    have hp1 : π0 1 = 0 := by decide
    have hp2 : π0 2 = 1 := by decide
    refine ⟨fun _ => π0, ?_, ?_, ?_⟩
    · intro _ x
      fin_cases x
      · change T 0 (π0 0); rw [hp0]; exact h02
      · change T 1 (π0 1); rw [hp1]; exact h10
      · change T 2 (π0 2); rw [hp2]; exact h21
    · intro i j _ hij; exfalso; exact hij (Subsingleton.elim i j)
    · intro _
      exact fullCycle_of_equiv (by omega : 2 ≤ 3) e

private lemma kelly_k2 (T : Fin 5 → Fin 5 → Prop)
    (hirr : ∀ x, ¬ T x x) (hasym : ∀ x y, T x y → ¬ T y x)
    (htot : ∀ x y, x ≠ y → T x y ∨ T y x)
    (hout : ∀ x, {y | T x y}.ncard = 2)
    (hin : ∀ y, {x | T x y}.ncard = 2) :
    ∃ π : Fin 2 → Equiv.Perm (Fin 5),
      (∀ i x, T x (π i x)) ∧ (∀ i j x, i ≠ j → π i x ≠ π j x) ∧
      ∀ i, (π i).IsCycle ∧ (π i).support = Finset.univ := by
  classical
  -- Find 2 out-neighbors a, b of 0 (with T a b) and 2 in-neighbors c, d of 0 (with T a c)
  have hcard_out0 : ({y | T 0 y}).toFinset.card = 2 := by
    rw [← Set.ncard_eq_toFinset_card']; exact hout 0
  obtain ⟨a₀, b₀, hab₀, hset_out0⟩ := Finset.card_eq_two.mp hcard_out0
  have ha0 : T 0 a₀ := by
    have : a₀ ∈ ({y | T 0 y}).toFinset := by rw [hset_out0]; simp
    simpa using this
  have hb0 : T 0 b₀ := by
    have : b₀ ∈ ({y | T 0 y}).toFinset := by rw [hset_out0]; simp
    simpa using this
  -- Order a, b so that T a b
  obtain ⟨a, b, ha, hb, hab, hset_out⟩ :
      ∃ a b : Fin 5, T 0 a ∧ T 0 b ∧ T a b ∧ ({y | T 0 y}).toFinset = {a, b} := by
    rcases htot a₀ b₀ hab₀ with h | h
    · exact ⟨a₀, b₀, ha0, hb0, h, hset_out0⟩
    · exact ⟨b₀, a₀, hb0, ha0, h, by rw [hset_out0, Finset.pair_comm]⟩
  have hcard_in0 : ({x | T x 0}).toFinset.card = 2 := by
    rw [← Set.ncard_eq_toFinset_card']; exact hin 0
  obtain ⟨c₀, d₀, hcd₀, hset_in0⟩ := Finset.card_eq_two.mp hcard_in0
  have hc0 : T c₀ 0 := by
    have : c₀ ∈ ({x | T x 0}).toFinset := by rw [hset_in0]; simp
    simpa using this
  have hd0 : T d₀ 0 := by
    have : d₀ ∈ ({x | T x 0}).toFinset := by rw [hset_in0]; simp
    simpa using this
  -- All 5 vertices 0, a, b, c₀, d₀ are pairwise distinct
  have h0a : (0 : Fin 5) ≠ a := fun h => hirr 0 (h ▸ ha)
  have h0b : (0 : Fin 5) ≠ b := fun h => hirr 0 (h ▸ hb)
  have h0c0 : (0 : Fin 5) ≠ c₀ := fun h => hirr 0 (h ▸ hc0)
  have h0d0 : (0 : Fin 5) ≠ d₀ := fun h => hirr 0 (h ▸ hd0)
  have hab_ne : a ≠ b := fun h => hirr a (h ▸ hab)
  have hac0 : a ≠ c₀ := fun h => hasym 0 a ha (h ▸ hc0)
  have had0 : a ≠ d₀ := fun h => hasym 0 a ha (h ▸ hd0)
  have hbc0 : b ≠ c₀ := fun h => hasym 0 b hb (h ▸ hc0)
  have hbd0 : b ≠ d₀ := fun h => hasym 0 b hb (h ▸ hd0)
  -- Helper: any vertex v ∈ Fin 5 is one of 0, a, b, c₀, d₀
  have hcover : ∀ v : Fin 5, v = 0 ∨ v = a ∨ v = b ∨ v = c₀ ∨ v = d₀ := by
    intro v
    by_cases hv0 : v = 0
    · exact Or.inl hv0
    · rcases htot 0 v (Ne.symm hv0) with h1 | h2
      · have hv_mem : v ∈ ({y | T 0 y}).toFinset := by simpa using h1
        rw [hset_out, Finset.mem_insert, Finset.mem_singleton] at hv_mem
        rcases hv_mem with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · have hv_mem : v ∈ ({x | T x 0}).toFinset := by simpa using h2
        rw [hset_in0, Finset.mem_insert, Finset.mem_singleton] at hv_mem
        rcases hv_mem with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  -- b already loses to 0 and a, so its 2 out-neighbors must be c₀ and d₀!
  have hb_out : ({y | T b y}).toFinset ⊆ {c₀, d₀} := by
    intro y hy
    have hby : T b y := by simpa using hy
    rcases hcover y with hy' | hy' | hy' | hy' | hy'
    · exact absurd (hy' ▸ hby) (hasym 0 b hb)
    · exact absurd (hy' ▸ hby) (hasym a b hab)
    · exact absurd (hy' ▸ hby) (hirr b)
    · simp [hy']
    · simp [hy']
  have hb_eq : ({y | T b y}).toFinset = {c₀, d₀} := by
    apply Finset.eq_of_subset_of_card_le hb_out
    have hc2 : ({c₀, d₀} : Finset (Fin 5)).card = 2 := Finset.card_pair hcd₀
    have hcb : ({y | T b y}).toFinset.card = 2 := by
      rw [← Set.ncard_eq_toFinset_card']; exact hout b
    omega
  have hbc0_arc : T b c₀ := by
    have : c₀ ∈ ({y | T b y}).toFinset := by rw [hb_eq]; simp
    simpa using this
  have hbd0_arc : T b d₀ := by
    have : d₀ ∈ ({y | T b y}).toFinset := by rw [hb_eq]; simp
    simpa using this
  -- a beats b and loses to 0, so a has exactly 1 out-neighbor among {c₀, d₀}, say c, and loses to d!
  have ha_card : ({y | T a y}).toFinset.card = 2 := by
    rw [← Set.ncard_eq_toFinset_card']; exact hout a
  have ha_ne_both : ¬ (T a c₀ ∧ T a d₀) := by
    rintro ⟨h1, h2⟩
    have h3 : ({b, c₀, d₀} : Finset (Fin 5)) ⊆ ({y | T a y}).toFinset := by
      intro z hz
      rw [Set.mem_toFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hle := Finset.card_le_card h3
    have hc3 : ({b, c₀, d₀} : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hbc0, hbd0]), Finset.card_pair hcd₀]
    omega
  have ha_or : T a c₀ ∨ T a d₀ := by
    by_contra hnone
    push Not at hnone
    have hsub1 : ({y | T a y}).toFinset ⊆ {b} := by
      intro y hy
      have hay : T a y := by simpa using hy
      rcases hcover y with hy' | hy' | hy' | hy' | hy'
      · exact absurd (hy' ▸ hay) (hasym 0 a ha)
      · exact absurd (hy' ▸ hay) (hirr a)
      · simp [hy']
      · exact absurd (hy' ▸ hay) hnone.1
      · exact absurd (hy' ▸ hay) hnone.2
    have hle := Finset.card_le_card hsub1
    rw [Finset.card_singleton] at hle
    omega
  obtain ⟨c, d, hc, hd, hbc, hbd, hac, hda, h0c, h0d, hcd_ne, hac_ne, had_ne, hbc_ne, hbd_ne⟩ :
      ∃ c d : Fin 5, T c 0 ∧ T d 0 ∧ T b c ∧ T b d ∧ T a c ∧ T d a ∧
        (0 : Fin 5) ≠ c ∧ (0 : Fin 5) ≠ d ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
    rcases ha_or with h1 | h2
    · have hnot2 : ¬ T a d₀ := fun h2 => ha_ne_both ⟨h1, h2⟩
      have hd0a : T d₀ a := (htot a d₀ had0).resolve_left hnot2
      exact ⟨c₀, d₀, hc0, hd0, hbc0_arc, hbd0_arc, h1, hd0a, h0c0, h0d0, hcd₀, hac0, had0, hbc0, hbd0⟩
    · have hnot1 : ¬ T a c₀ := fun h1 => ha_ne_both ⟨h1, h2⟩
      have hc0a : T c₀ a := (htot a c₀ hac0).resolve_left hnot1
      exact ⟨d₀, c₀, hd0, hc0, hbd0_arc, hbc0_arc, h2, hc0a, h0d0, h0c0, hcd₀.symm, had0, hac0, hbd0, hbc0⟩
  -- Finally d beats 0 and a (already outdegree 2), so d cannot beat c, hence c → d!
  have hcd : T c d := by
    rcases htot c d hcd_ne with h1 | h2
    · exact h1
    · exfalso
      have hsub3 : ({0, a, c} : Finset (Fin 5)) ⊆ ({y | T d y}).toFinset := by
        intro z hz
        rw [Set.mem_toFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hle := Finset.card_le_card hsub3
      have hc3 : ({0, a, c} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h0a, h0c]), Finset.card_pair hac_ne]
      have hcd_out : ({y | T d y}).toFinset.card = 2 := by
        rw [← Set.ncard_eq_toFinset_card']; exact hout d
      omega
  -- Build the bijection e : Fin 5 ≃ Fin 5 sending 0↦0, 1↦a, 2↦b, 3↦c, 4↦d
  let f : Fin 5 → Fin 5 := fun i =>
    match i with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => a
    | ⟨2, _⟩ => b
    | ⟨3, _⟩ => c
    | ⟨4, _⟩ => d
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij h0a | exact absurd hij h0b | exact absurd hij h0c |
        exact absurd hij h0d | exact absurd hij hab_ne | exact absurd hij hac_ne |
        exact absurd hij had_ne | exact absurd hij hbc_ne | exact absurd hij hbd_ne |
        exact absurd hij hcd_ne | exact absurd hij h0a.symm | exact absurd hij h0b.symm |
        exact absurd hij h0c.symm | exact absurd hij h0d.symm | exact absurd hij hab_ne.symm |
        exact absurd hij hac_ne.symm | exact absurd hij had_ne.symm | exact absurd hij hbc_ne.symm |
        exact absurd hij hbd_ne.symm | exact absurd hij hcd_ne.symm
  let e : Fin 5 ≃ Fin 5 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  -- Cycle 1: 0 → a → b → c → d → 0 (shift +1 in e-coordinates)
  let π₁ : Equiv.Perm (Fin 5) := e.symm.trans ((finRotate 5).trans e)
  -- Cycle 2: 0 → b → d → a → c → 0 (shift +2 in e-coordinates, i.e., finRotate 5 ^ 2 = e₂-conjugate)
  let e₂ : Fin 5 ≃ Fin 5 :=
    Equiv.ofBijective (fun i : Fin 5 => f ⟨(2 * i.val) % 5, Nat.mod_lt _ (by decide)⟩)
      (Finite.injective_iff_bijective.mp (fun i j hij => by
        have hfeq := hf_inj hij
        have hv := congrArg Fin.val hfeq
        fin_cases i <;> fin_cases j <;> simp at hv ⊢))
  let π₂ : Equiv.Perm (Fin 5) := e₂.symm.trans ((finRotate 5).trans e₂)
  have hπ1_f : ∀ i : Fin 5, π₁ (f i) = f (finRotate 5 i) := fun i => by
    have : e.symm (f i) = i := e.symm_apply_apply i
    change e (finRotate 5 (e.symm (f i))) = f (finRotate 5 i)
    rw [this]; rfl
  have hπ2_f : ∀ i : Fin 5, π₂ (f ⟨(2 * i.val) % 5, Nat.mod_lt _ (by decide)⟩) =
      f ⟨(2 * (finRotate 5 i).val) % 5, Nat.mod_lt _ (by decide)⟩ := fun i => by
    have : e₂.symm (e₂ i) = i := e₂.symm_apply_apply i
    change e₂ (finRotate 5 (e₂.symm (e₂ i))) = e₂ (finRotate 5 i)
    rw [this]
  let π : Fin 2 → Equiv.Perm (Fin 5) := fun idx => if idx.val = 0 then π₁ else π₂
  refine ⟨π, ?_, ?_, ?_⟩
  · intro idx x
    obtain ⟨i, rfl⟩ := e.surjective x
    change T (f i) (π idx (f i))
    fin_cases idx
    · change T (f i) (π₁ (f i))
      rw [hπ1_f i]
      fin_cases i
      · exact ha
      · exact hab
      · exact hbc
      · exact hcd
      · exact hd
    · change T (f i) (π₂ (f i))
      fin_cases i
      · simpa [finRotate_apply] using (hπ2_f 0 ▸ hb : T (f 0) (π₂ (f 0)))
      · simpa [finRotate_apply] using (hπ2_f 3 ▸ hac : T (f 1) (π₂ (f 1)))
      · simpa [finRotate_apply] using (hπ2_f 1 ▸ hbd : T (f 2) (π₂ (f 2)))
      · simpa [finRotate_apply] using (hπ2_f 4 ▸ hc : T (f 3) (π₂ (f 3)))
      · simpa [finRotate_apply] using (hπ2_f 2 ▸ hda : T (f 4) (π₂ (f 4)))
  · intro idx₁ idx₂ x hne_idx heq
    obtain ⟨i, rfl⟩ := e.surjective x
    have h12 : π₁ (f i) = π₂ (f i) := by
      fin_cases idx₁ <;> fin_cases idx₂
      · exact absurd rfl hne_idx
      · exact heq
      · exact heq.symm
      · exact absurd rfl hne_idx
    rw [hπ1_f i] at h12
    fin_cases i
    · have h2 := hπ2_f 0; simp [finRotate_apply] at h12 h2; rw [h2] at h12; exact hab_ne h12
    · have h2 := hπ2_f 3; simp [finRotate_apply] at h12 h2; rw [h2] at h12; exact hbc_ne h12
    · have h2 := hπ2_f 1; simp [finRotate_apply] at h12 h2; rw [h2] at h12; exact hcd_ne h12
    · have h2 := hπ2_f 4; simp [finRotate_apply] at h12 h2; rw [h2] at h12; exact h0d.symm h12
    · have h2 := hπ2_f 2; simp [finRotate_apply] at h12 h2; rw [h2] at h12; exact h0a h12
  · intro idx
    fin_cases idx
    · exact fullCycle_of_equiv (by omega : 2 ≤ 5) e
    · exact fullCycle_of_equiv (by omega : 2 ≤ 5) e₂

/-- Kelly's conjecture for circulant (rotational) `k`-regular tournaments on `2k + 1` vertices
with `k ≥ 3`. -/
def H1 : Prop :=
  ∀ (k : ℕ), 3 ≤ k →
    ∀ (T : Fin (2 * k + 1) → Fin (2 * k + 1) → Prop),
      (∀ x, ¬ T x x) → (∀ x y, T x y → ¬ T y x) → (∀ x y, x ≠ y → T x y ∨ T y x) →
      (∀ x, {y | T x y}.ncard = k) → (∀ y, {x | T x y}.ncard = k) →
      (∃ (e : Fin (2 * k + 1) ≃ ZMod (2 * k + 1)) (S : Set (ZMod (2 * k + 1))),
        ∀ x y, T x y ↔ e y - e x ∈ S) →
      ∃ π : Fin k → Equiv.Perm (Fin (2 * k + 1)),
        (∀ i x, T x (π i x)) ∧ (∀ i j x, i ≠ j → π i x ≠ π j x) ∧
        ∀ i, (π i).IsCycle ∧ (π i).support = Finset.univ

/-- Kelly's conjecture for non-circulant `k`-regular tournaments on `2k + 1` vertices
with `k ≥ 3`. -/
def H2 : Prop :=
  ∀ (k : ℕ), 3 ≤ k →
    ∀ (T : Fin (2 * k + 1) → Fin (2 * k + 1) → Prop),
      (∀ x, ¬ T x x) → (∀ x y, T x y → ¬ T y x) → (∀ x y, x ≠ y → T x y ∨ T y x) →
      (∀ x, {y | T x y}.ncard = k) → (∀ y, {x | T x y}.ncard = k) →
      (¬ ∃ (e : Fin (2 * k + 1) ≃ ZMod (2 * k + 1)) (S : Set (ZMod (2 * k + 1))),
        ∀ x y, T x y ↔ e y - e x ∈ S) →
      ∃ π : Fin k → Equiv.Perm (Fin (2 * k + 1)),
        (∀ i x, T x (π i x)) ∧ (∀ i j x, i ≠ j → π i x ≠ π j x) ∧
        ∀ i, (π i).IsCycle ∧ (π i).support = Finset.univ

theorem main : H1 → H2 → type_of% @OMA.S_mo_97194.main := by
  intro h1 h2 k adj μ hreg hgood
  obtain ⟨hirr, hasym, htot, hout, hin⟩ := relabel_regular_tournament adj μ hreg hgood
  let T : Fin (2 * k + 1) → Fin (2 * k + 1) → Prop := fun x y => adj x (μ y) ∧ x ≠ y
  have hdecomp : ∃ π : Fin k → Equiv.Perm (Fin (2 * k + 1)),
      (∀ i x, T x (π i x)) ∧ (∀ i j x, i ≠ j → π i x ≠ π j x) ∧
      ∀ i, (π i).IsCycle ∧ (π i).support = Finset.univ := by
    by_cases hk3 : 3 ≤ k
    · by_cases hcirc : ∃ (e : Fin (2 * k + 1) ≃ ZMod (2 * k + 1)) (S : Set (ZMod (2 * k + 1))),
          ∀ x y, T x y ↔ e y - e x ∈ S
      · exact h1 k hk3 T hirr hasym htot hout hin hcirc
      · exact h2 k hk3 T hirr hasym htot hout hin hcirc
    · interval_cases k
      · exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
      · exact kelly_k1 T hirr hasym htot hout
      · exact kelly_k2 T hirr hasym htot hout hin
  obtain ⟨π, harc, hdisj, hcyc⟩ := hdecomp
  exact of_tournament_decomp adj μ hreg hgood π harc hdisj hcyc

end OMA.R_mo_97194_R1
