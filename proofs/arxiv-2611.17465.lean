import OMAStatements.S_arxiv_2611_17465

namespace Arxiv261117465Proof

open OMA.S_arxiv_2611_17465

/-! ### Section 0: Generic Finite Poset, Topological Sort, and Order Dimension -/

lemma exists_minimal_finset {α : Type*} [DecidableEq α] (lt : α → α → Prop)
    (hirr : ∀ x, ¬ lt x x) (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    (s : Finset α) (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ x ∈ s, ¬ lt x m := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨m, hm, hmin⟩ := ih hne
      by_cases ham : lt a m
      · refine ⟨a, Finset.mem_insert_self a s, fun x hx hxa => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact hirr x hxa
        · exact hmin x hxs (htrans x a m hxa ham)
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx hxm => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact ham hxm
        · exact hmin x hxs hxm
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨a, Finset.mem_singleton_self a, fun x hx => by
        rw [Finset.mem_singleton.mp hx]; exact hirr a⟩

lemma topo_sort_finset {α : Type*} [DecidableEq α] (lt : α → α → Prop)
    (hirr : ∀ x, ¬ lt x x) (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    (s : Finset α) :
    ∃ f : α → ℕ, Set.InjOn f (s : Set α) ∧ ∀ x ∈ s, ∀ y ∈ s, lt x y → f x < f y := by
  classical
  induction hcard : s.card generalizing s with
  | zero =>
    rw [Finset.card_eq_zero] at hcard
    subst hcard
    exact ⟨fun _ => 0, by simp, by simp⟩
  | succ k ih =>
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hm, hmin⟩ := exists_minimal_finset lt hirr htrans s hs
    have hcard' : (s.erase m).card = k := by rw [Finset.card_erase_of_mem hm, hcard]; omega
    obtain ⟨g, hginj, hgmono⟩ := ih (s.erase m) hcard'
    refine ⟨fun x => if x = m then 0 else g x + 1, ?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe] at hx hy
      by_cases hxm : x = m <;> by_cases hym : y = m
      · rw [hxm, hym]
      · simp [hxm, hym] at hxy
      · simp [hxm, hym] at hxy
      · simp only [hxm, hym, ↓reduceIte, Nat.add_right_cancel_iff] at hxy
        exact hginj (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxm, hx⟩))
          (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hym, hy⟩)) hxy
    · intro x hx y hy hlt
      by_cases hxm : x = m
      · subst hxm
        have hym : y ≠ x := fun h => hirr x (h ▸ hlt)
        simp [hym]
      · have hym : y ≠ m := fun h => hmin x hx (h ▸ hlt)
        simp only [hxm, hym, ↓reduceIte]
        have := hgmono x (Finset.mem_erase.mpr ⟨hxm, hx⟩) y (Finset.mem_erase.mpr ⟨hym, hy⟩) hlt
        omega

lemma orderDimension_set_nonempty {P : Type} [Fintype P] [DecidableEq P]
    (r : P → P → Prop)
    (hrefl : ∀ x, r x x) (htrans : ∀ x y z, r x y → r y z → r x z)
    (hanti : ∀ x y, r x y → r y x → x = y) :
    {d : ℕ | ∃ code : P → Fin d → ℕ, Function.Injective code ∧
      ∀ x y, r x y ↔ ∀ i, code x i ≤ code y i}.Nonempty := by
  classical
  have hex : ∀ a : P, ∃ f : P → ℕ,
      (∀ x y, r x y → f x ≤ f y) ∧ (∀ x, ¬ r x a → f a < f x) := by
    intro a
    let lt : P → P → Prop := fun x y =>
      (r x a ∧ ¬ r y a) ∨ ((r x a ↔ r y a) ∧ r x y ∧ x ≠ y)
    have hirr : ∀ x, ¬ lt x x := by
      intro x h; rcases h with ⟨h1, h2⟩ | ⟨_, _, hne⟩
      · exact h2 h1
      · exact hne rfl
    have htr : ∀ x y z, lt x y → lt y z → lt x z := by
      intro x y z h1 h2
      rcases h1 with ⟨hxa, hnya⟩ | ⟨hxy_iff, hxy, hxy_ne⟩
      · rcases h2 with ⟨hya, _⟩ | ⟨hyz_iff, _, _⟩
        · exact absurd hya hnya
        · exact Or.inl ⟨hxa, fun hza => hnya (hyz_iff.mpr hza)⟩
      · rcases h2 with ⟨hya, hnza⟩ | ⟨hyz_iff, hyz, hyz_ne⟩
        · exact Or.inl ⟨hxy_iff.mpr hya, hnza⟩
        · refine Or.inr ⟨hxy_iff.trans hyz_iff, htrans x y z hxy hyz, fun hxz => ?_⟩
          subst hxz
          exact hxy_ne (hanti x y hxy hyz)
    obtain ⟨f, _, hfmono⟩ := topo_sort_finset lt hirr htr Finset.univ
    refine ⟨f, ?_, ?_⟩
    · intro x y hxy
      by_cases heq : x = y
      · rw [heq]
      · have hlt : lt x y := by
          by_cases hya : r y a
          · exact Or.inr ⟨⟨fun _ => hya, fun _ => htrans x y a hxy hya⟩, hxy, heq⟩
          · by_cases hxa : r x a
            · exact Or.inl ⟨hxa, hya⟩
            · exact Or.inr ⟨⟨fun h => absurd h hxa, fun h => absurd h hya⟩, hxy, heq⟩
        exact Nat.le_of_lt (hfmono x (Finset.mem_univ x) y (Finset.mem_univ y) hlt)
    · intro x hnxa
      exact hfmono a (Finset.mem_univ a) x (Finset.mem_univ x) (Or.inl ⟨hrefl a, hnxa⟩)
  let e := Fintype.equivFin P
  let code : P → Fin (Fintype.card P) → ℕ := fun x i => (hex (e.symm i)).choose x
  have hiff : ∀ x y, r x y ↔ ∀ i, code x i ≤ code y i := by
    intro x y
    constructor
    · intro hxy i
      exact (hex (e.symm i)).choose_spec.1 x y hxy
    · intro hle
      by_contra hnr
      have hlt := (hex y).choose_spec.2 x hnr
      have hle_y := hle (e y)
      dsimp only [code] at hle_y
      rw [Equiv.symm_apply_apply] at hle_y
      omega
  refine ⟨Fintype.card P, code, ?_, hiff⟩
  intro x y hxy
  apply hanti x y
  · exact (hiff x y).mpr (fun i => by rw [hxy])
  · exact (hiff y x).mpr (fun i => by rw [hxy])

lemma standard_example_le_orderDimension {P : Type} (r : P → P → Prop)
    (hne : {d : ℕ | ∃ code : P → Fin d → ℕ, Function.Injective code ∧
      ∀ x y, r x y ↔ ∀ i, code x i ≤ code y i}.Nonempty)
    {s : ℕ} (x y : Fin s → P)
    (hdiag : ∀ i : Fin s, ¬ r (x i) (y i))
    (hoff : ∀ i j : Fin s, i ≠ j → r (x i) (y j)) :
    s ≤ orderDimension r := by
  unfold orderDimension
  refine le_csInf hne ?_
  rintro d ⟨code, _, hcode⟩
  have hbad : ∀ i : Fin s, ∃ t : Fin d, code (y i) t < code (x i) t := by
    intro i
    have hnot : ¬ ∀ t : Fin d, code (x i) t ≤ code (y i) t := fun h =>
      hdiag i ((hcode (x i) (y i)).mpr h)
    push Not at hnot
    exact hnot
  let witness : Fin s → Fin d := fun i => (hbad i).choose
  have hw_spec : ∀ i, code (y i) (witness i) < code (x i) (witness i) :=
    fun i => (hbad i).choose_spec
  have hw_inj : Function.Injective witness := by
    intro i j hij
    by_contra hne_ij
    have h1 : code (x i) (witness j) ≤ code (y j) (witness j) :=
      (hcode (x i) (y j)).mp (hoff i j hne_ij) (witness j)
    have h2 : code (x j) (witness i) ≤ code (y i) (witness i) :=
      (hcode (x j) (y i)).mp (hoff j i (Ne.symm hne_ij)) (witness i)
    have h3 := hw_spec i
    have h4 := hw_spec j
    rw [hij] at h2 h3
    omega
  simpa using Fintype.card_le_of_injective witness hw_inj

lemma topo_sort_downset_path {α : Type*} [DecidableEq α]
    (edge : α → α → Prop)
    (hacyc : ∀ x, ¬ Relation.TransGen edge x x)
    (U V : Finset α) (hUV : U ⊆ V)
    (hU : ∀ a b, edge a b → b ∈ U → a ∈ U)
    (hV : ∀ a b, edge a b → b ∈ V → a ∈ V) :
    Relation.ReflTransGen
      (fun A B : {S : Finset α // ∀ a b, edge a b → b ∈ S → a ∈ S} =>
        ∃ t, t ∉ A.val ∧ B.val = insert t A.val)
      ⟨U, hU⟩ ⟨V, hV⟩ := by
  classical
  have htrans : ∀ x y z, Relation.TransGen edge x y → Relation.TransGen edge y z →
      Relation.TransGen edge x z := fun _ _ _ => Relation.TransGen.trans
  obtain ⟨rank, _, hrmono⟩ := topo_sort_finset (Relation.TransGen edge) hacyc htrans V
  suffices h : ∀ k : ℕ, ∀ (U : Finset α) (hUV : U ⊆ V)
      (hU : ∀ a b, edge a b → b ∈ U → a ∈ U),
      (V \ U).card = k →
      Relation.ReflTransGen
        (fun A B : {S : Finset α // ∀ a b, edge a b → b ∈ S → a ∈ S} =>
          ∃ t, t ∉ A.val ∧ B.val = insert t A.val)
        ⟨U, hU⟩ ⟨V, hV⟩ from h (V \ U).card U hUV hU rfl
  intro k
  induction k with
  | zero =>
    intro U hUV hU hk
    have hEq : U = V := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hk
      exact Finset.Subset.antisymm hUV hk
    have : (⟨U, hU⟩ : {S : Finset α // ∀ a b, edge a b → b ∈ S → a ∈ S}) = ⟨V, hV⟩ :=
      Subtype.ext hEq
    rw [this]
  | succ k ih =>
    intro U hUV hU hk
    have hne : (V \ U).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨t, ht_mem, ht_min⟩ := Finset.exists_min_image (V \ U) rank hne
    have htV : t ∈ V := (Finset.mem_sdiff.mp ht_mem).1
    have htU : t ∉ U := (Finset.mem_sdiff.mp ht_mem).2
    have hU' : ∀ a b, edge a b → b ∈ insert t U → a ∈ insert t U := by
      intro a b hab hb
      rcases Finset.mem_insert.mp hb with rfl | hbU
      · have haV : a ∈ V := hV a b hab htV
        by_cases haU : a ∈ U
        · exact Finset.mem_insert_of_mem haU
        · exfalso
          have hlt := hrmono a haV b htV (Relation.TransGen.single hab)
          have hle := ht_min a (Finset.mem_sdiff.mpr ⟨haV, haU⟩)
          omega
      · exact Finset.mem_insert_of_mem (hU a b hab hbU)
    have hUV' : insert t U ⊆ V := Finset.insert_subset htV hUV
    have hk' : (V \ insert t U).card = k := by
      have h1 : V \ insert t U = (V \ U).erase t := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        tauto
      rw [h1, Finset.card_erase_of_mem ht_mem, hk]; omega
    exact Relation.ReflTransGen.head ⟨t, htU, rfl⟩ (ih (insert t U) hUV' hU' hk')

lemma inclusion_orderDimension_nonempty (n k : ℕ) :
    {d : ℕ | ∃ code : Consistent n k → Fin d → ℕ, Function.Injective code ∧
      ∀ x y, inclusion x y ↔ ∀ i, code x i ≤ code y i}.Nonempty := by
  classical
  let : Fintype (Consistent n k) := Subtype.fintype _
  exact orderDimension_set_nonempty (@inclusion n k)
    (fun _ => Finset.Subset.refl _)
    (fun _ _ _ h1 h2 => Finset.Subset.trans h1 h2)
    (fun x y h1 h2 => Subtype.ext (Finset.Subset.antisymm h1 h2))

lemma flipOrder_subset {n k : ℕ} {A B : Consistent n k} (h : flipOrder A B) : A.val ⊆ B.val := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨T, _, hEq⟩
    intro x hx
    rw [hEq]
    exact Finset.mem_insert_of_mem (ih hx)

lemma flipOrder_orderDimension_nonempty (n k : ℕ) :
    {d : ℕ | ∃ code : Consistent n k → Fin d → ℕ, Function.Injective code ∧
      ∀ x y, flipOrder x y ↔ ∀ i, code x i ≤ code y i}.Nonempty := by
  classical
  let : Fintype (Consistent n k) := Subtype.fintype _
  exact orderDimension_set_nonempty (@flipOrder n k)
    (fun _ => Relation.ReflTransGen.refl)
    (fun _ _ _ h1 h2 => Relation.ReflTransGen.trans h1 h2)
    (fun x y h1 h2 => Subtype.ext (Finset.Subset.antisymm (flipOrder_subset h1) (flipOrder_subset h2)))

/-! ### Section 1: Theorem 14 Part 1 — Modular Sum Boolean Intervals (Proposition 2) -/

def sumFin {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  ∑ a ∈ A, a.val

lemma sumFin_erase_lt {n : ℕ} {M : Finset (Fin n)} {i j : Fin n}
    (hi : i ∈ M) (hj : j ∈ M) (hij : i < j) :
    sumFin (M.erase j) < sumFin (M.erase i) := by
  have h1 := Finset.add_sum_erase M (fun a : Fin n => a.val) hi
  have h2 := Finset.add_sum_erase M (fun a : Fin n => a.val) hj
  change i.val + sumFin (M.erase i) = sumFin M at h1
  change j.val + sumFin (M.erase j) = sumFin M at h2
  have : i.val < j.val := hij
  omega

lemma sumFin_erase_diff_lt {n : ℕ} {M : Finset (Fin n)} {i j : Fin n}
    (hi : i ∈ M) (hj : j ∈ M) (hij : i < j) :
    sumFin (M.erase i) - sumFin (M.erase j) < n := by
  have h1 := Finset.add_sum_erase M (fun a : Fin n => a.val) hi
  have h2 := Finset.add_sum_erase M (fun a : Fin n => a.val) hj
  change i.val + sumFin (M.erase i) = sumFin M at h1
  change j.val + sumFin (M.erase j) = sumFin M at h2
  have hjlt : j.val < n := j.isLt
  have : i.val < j.val := hij
  omega

def modLevel (n k : ℕ) (c : Fin n) : Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard (k + 1)).filter fun A => sumFin A % n = c.val

def modBase (n k : ℕ) (c : Fin n) : Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard (k + 1)).filter fun A =>
    sumFin A % n ≠ c.val ∧ Even ((sumFin A + n - c.val) / n)

lemma mod_interval_no_alternation {n c : ℕ} (hc : c < n)
    {s1 s2 s3 : ℕ} (h12 : s1 < s2) (h23 : s2 < s3) (hspan : s3 - s1 < n)
    (P : ℕ → Prop)
    (hP : ∀ s, s % n ≠ c → (P s ↔ Even ((s + n - c) / n))) :
    ¬ ((P s1 ∧ ¬ P s2 ∧ P s3) ∨ (¬ P s1 ∧ P s2 ∧ ¬ P s3)) := by
  have hn : 0 < n := by omega
  let q : ℕ → ℕ := fun s => (s + n - c) / n
  have hq_step : ∀ a b, a < b → b - a < n → a % n ≠ c → b % n ≠ c →
      q b = q a ∨ q b = q a + 1 := by
    intro a b hab hba _ _
    have hle : q a ≤ q b := Nat.div_le_div_right (by omega)
    have hlt2 : (b + n - c) < (q a + 2) * n := by
      have hdiv := Nat.div_add_mod (a + n - c) n
      have hmod := Nat.mod_lt (a + n - c) hn
      have : n * q a + (a + n - c) % n = a + n - c := hdiv
      have : (q a + 2) * n = n * q a + 2 * n := by ring
      omega
    have hle1 : q b < q a + 2 := (Nat.div_lt_iff_lt_mul hn).mpr hlt2
    omega
  have hq_same_mod : ∀ a b, a < b → b - a < n → a % n = c → b % n ≠ c := by
    intro a b hab hba ha hb
    have h1 := Nat.div_add_mod a n
    have h2 := Nat.div_add_mod b n
    rw [ha] at h1; rw [hb] at h2
    have hltq : a / n < b / n := by nlinarith
    have hge : n * (a / n + 1) ≤ n * (b / n) := Nat.mul_le_mul_left n hltq
    have hmul : n * (a / n + 1) = n * (a / n) + n := by ring
    omega
  have hq_eq_of_no_mid : ∀ a b, a < b → b - a < n → a % n ≠ c → b % n ≠ c →
      (∀ t, a < t → t < b → t % n ≠ c) → q a = q b := by
    intro a b hab hba ha hb hno
    rcases hq_step a b hab hba ha hb with h | h
    · exact h.symm
    · exfalso
      let t := n * (q a) + c
      have hdiv := Nat.div_add_mod (a + n - c) n
      have hmod := Nat.mod_lt (a + n - c) hn
      have hdiv_b := Nat.div_add_mod (b + n - c) n
      have hmod_b := Nat.mod_lt (b + n - c) hn
      have ha_mod_ne : (a + n - c) % n ≠ 0 := by
        intro h0
        have hdvd : n ∣ (a + n - c) := Nat.dvd_of_mod_eq_zero h0
        rcases hdvd with ⟨m, hm⟩
        have hm1 : 1 ≤ m := by
          cases m with
          | zero => simp at hm; omega
          | succ _ => omega
        have : a = n * (m - 1) + c := by
          have : n * m = n * (m - 1) + n := by
            cases m with
            | zero => omega
            | succ m' => simp [Nat.mul_succ]
          omega
        have : a % n = c := by rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
        exact ha this
      have hta : a < t := by
        have : n * q a + (a + n - c) % n = a + n - c := hdiv
        omega
      have htb : t < b := by
        have : n * (q a + 1) + (b + n - c) % n = b + n - c := by rw [← h]; exact hdiv_b
        have : (b + n - c) % n ≠ 0 := by
          intro h0
          have hdvd : n ∣ (b + n - c) := Nat.dvd_of_mod_eq_zero h0
          rcases hdvd with ⟨m, hm⟩
          have hm1 : 1 ≤ m := by
            cases m with
            | zero => simp at hm; omega
            | succ _ => omega
          have : b = n * (m - 1) + c := by
            cases m with
            | zero => omega
            | succ m' => simp [Nat.mul_succ] at hm ⊢; omega
          have : b % n = c := by rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
          exact hb this
        have : n * (q a + 1) = n * q a + n := by ring
        omega
      have htmod : t % n = c := by
        show (n * q a + c) % n = c
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
      exact hno t hta htb htmod
  have hq_jump_across : ∀ a m b, a < m → m < b → b - a < n → m % n = c →
      q b = q a + 1 := by
    intro a m b ham hmb hba hm
    have hdivm := Nat.div_add_mod m n
    rw [hm] at hdivm
    have hcomm : m / n * n = n * (m / n) := mul_comm _ _
    have hqa : q a = m / n := by
      apply Nat.div_eq_of_lt_le
      · omega
      · have : (m / n + 1) * n = n * (m / n) + n := by ring
        omega
    have hqb : q b = m / n + 1 := by
      apply Nat.div_eq_of_lt_le
      · have : (m / n + 1) * n = n * (m / n) + n := by ring
        omega
      · have : (m / n + 1 + 1) * n = n * (m / n) + 2 * n := by ring
        omega
    omega
  have hPq : ∀ s, s % n ≠ c → (P s ↔ Even (q s)) := hP
  intro halt
  by_cases h1 : s1 % n = c
  · have h2 : s2 % n ≠ c := hq_same_mod s1 s2 h12 (by omega) h1
    have h3 : s3 % n ≠ c := hq_same_mod s1 s3 (by omega) hspan h1
    have hno : ∀ t, s2 < t → t < s3 → t % n ≠ c := fun t ht1 ht2 =>
      hq_same_mod s1 t (by omega) (by omega) h1
    have hq23 := hq_eq_of_no_mid s2 s3 h23 (by omega) h2 h3 hno
    have heq23 : P s2 ↔ P s3 := by rw [hPq s2 h2, hPq s3 h3, hq23]
    tauto
  · by_cases h2 : s2 % n = c
    · have h3 : s3 % n ≠ c := hq_same_mod s2 s3 h23 (by omega) h2
      have hq13 := hq_jump_across s1 s2 s3 h12 h23 hspan h2
      have hnot : (P s1 ↔ ¬ P s3) := by
        rw [hPq s1 h1, hPq s3 h3, hq13, Nat.even_add_one]
        exact not_not.symm
      tauto
    · by_cases h3 : s3 % n = c
      · have hno : ∀ t, s1 < t → t < s2 → t % n ≠ c := fun t ht1 ht2 ht =>
          hq_same_mod t s3 (by omega) (by omega) ht h3
        have hq12 := hq_eq_of_no_mid s1 s2 h12 (by omega) h1 h2 hno
        have heq12 : P s1 ↔ P s2 := by rw [hPq s1 h1, hPq s2 h2, hq12]
        tauto
      · rcases hq_step s1 s2 h12 (by omega) h1 h2 with hq12 | hq12
        · have heq12 : P s1 ↔ P s2 := by rw [hPq s1 h1, hPq s2 h2, hq12]
          tauto
        · rcases hq_step s2 s3 h23 (by omega) h2 h3 with hq23 | hq23
          · have heq23 : P s2 ↔ P s3 := by rw [hPq s2 h2, hPq s3 h3, hq23]
            tauto
          · exfalso
            have hq13 := hq_step s1 s3 (by omega) hspan h1 h3
            omega

lemma modBase_union_consistent {n k : ℕ} (c : Fin n) {E : Finset (Finset (Fin n))}
    (hE : E ⊆ modLevel n k c) :
    IsConsistent n k (modBase n k c ∪ E) := by
  refine ⟨?_, ?_⟩
  · intro A hA
    rcases Finset.mem_union.mp hA with h | h
    · exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2
    · exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hE h)).1).2
  · intro M hM
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨⟨i1, hi1, j1, hj1, hij1, hmi1, hnj1⟩, ⟨i2, hi2, j2, hj2, hij2, hmj2, hni2⟩⟩
    -- Notice: deleting `x` gives sum `s(x) = sumFin (M.erase x)` strictly decreasing in `x`.
    -- We have `i1 < j1` with `erase i1 ∈ X`, `erase j1 ∉ X` (so `s(j1) < s(i1)`, `F` then `T`),
    -- and `i2 < j2` with `erase j2 ∈ X`, `erase i2 ∉ X` (so `s(j2) < s(i2)`, `T` then `F`).
    -- From these 4 points (at least 3 distinct sums), extract 3 elements with alternation!
    let X := modBase n k c ∪ E
    have hmem_iff : ∀ a ∈ M, sumFin (M.erase a) % n ≠ c.val →
        (M.erase a ∈ X ↔ Even ((sumFin (M.erase a) + n - c.val) / n)) := by
      intro a ha hne
      have hcard : (M.erase a).card = k + 1 := by rw [Finset.card_erase_of_mem ha, hM]; omega
      constructor
      · intro h
        rcases Finset.mem_union.mp h with h1 | h2
        · exact (Finset.mem_filter.mp h1).2.2
        · exact absurd (Finset.mem_filter.mp (hE h2)).2 hne
      · intro hev
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, hne, hev⟩)
    -- Define predicate on sums occurring in M
    let P : ℕ → Prop := fun s =>
      if h : ∃ a ∈ M, sumFin (M.erase a) = s then
        M.erase h.choose ∈ X
      else Even ((s + n - c.val) / n)
    have hP_at : ∀ a ∈ M, P (sumFin (M.erase a)) ↔ M.erase a ∈ X := by
      intro a ha
      have hex : ∃ b ∈ M, sumFin (M.erase b) = sumFin (M.erase a) := ⟨a, ha, rfl⟩
      simp only [P, dif_pos hex]
      have hb : hex.choose ∈ M := hex.choose_spec.1
      have heq_s : sumFin (M.erase hex.choose) = sumFin (M.erase a) := hex.choose_spec.2
      have hba : hex.choose = a := by
        rcases lt_trichotomy hex.choose a with hlt | heq | hgt
        · exact absurd heq_s (ne_of_gt (sumFin_erase_lt hb ha hlt))
        · exact heq
        · exact absurd heq_s (ne_of_lt (sumFin_erase_lt ha hb hgt))
      rw [hba]
    have hP_nonc : ∀ s, s % n ≠ c.val → (P s ↔ Even ((s + n - c.val) / n)) := by
      intro s hne
      by_cases hex : ∃ a ∈ M, sumFin (M.erase a) = s
      · simp only [P, dif_pos hex]
        have ha := hex.choose_spec.1
        have hs := hex.choose_spec.2
        have hne' : sumFin (M.erase hex.choose) % n ≠ c.val := hs.symm ▸ hne
        have h := hmem_iff hex.choose ha hne'
        rw [hs] at h
        exact h
      · simp only [P, dif_neg hex]
    have no_triple : ∀ a b d, a ∈ M → b ∈ M → d ∈ M → a < b → b < d →
        ¬ ((M.erase d ∈ X ∧ M.erase b ∉ X ∧ M.erase a ∈ X) ∨
           (M.erase d ∉ X ∧ M.erase b ∈ X ∧ M.erase a ∉ X)) := by
      intro a b d ha hb hd hab hbd
      have h12 := sumFin_erase_lt hb hd hbd
      have h23 := sumFin_erase_lt ha hb hab
      have hsp := sumFin_erase_diff_lt ha hd (lt_trans hab hbd)
      have hmod := mod_interval_no_alternation c.isLt h12 h23 hsp P hP_nonc
      rw [hP_at d hd, hP_at b hb, hP_at a ha] at hmod
      exact hmod
    -- Now compare i1, j1, i2, j2 using `no_triple`
    have hpi1 : M.erase i1 ∈ X := hmi1
    have hnj1' : M.erase j1 ∉ X := hnj1
    have hpj2 : M.erase j2 ∈ X := hmj2
    have hni2' : M.erase i2 ∉ X := hni2
    rcases lt_trichotomy i1 j2 with h | h | h
    · rcases lt_trichotomy j2 j1 with h' | h' | h'
      · rcases lt_trichotomy i2 i1 with h2 | h2 | h2
        · exact no_triple i2 i1 j1 hi2 hi1 hj1 h2 hij1 (Or.inr ⟨hnj1', hpi1, hni2'⟩)
        · subst h2; exact hni2' hpi1
        · exact no_triple i1 i2 j2 hi1 hi2 hj2 h2 hij2 (Or.inl ⟨hpj2, hni2', hpi1⟩)
      · subst h'; exact hnj1' hpj2
      · exact no_triple i1 j1 j2 hi1 hj1 hj2 hij1 h' (Or.inl ⟨hpj2, hnj1', hpi1⟩)
    · subst h
      exact no_triple i2 i1 j1 hi2 hi1 hj1 hij2 hij1 (Or.inr ⟨hnj1', hpi1, hni2'⟩)
    · exact no_triple i2 j2 j1 hi2 hj2 hj1 hij2 (lt_trans h hij1) (Or.inr ⟨hnj1', hpj2, hni2'⟩)

theorem inclusion_dim_lower_bound (n k : ℕ) (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    Nat.choose n (k + 1) ≤ n * orderDimension (@inclusion n k) := by
  classical
  have hn_pos : 0 < n := by omega
  have hsum : ∑ c : Fin n, (modLevel n k c).card = Nat.choose n (k + 1) := by
    have hpart : (Finset.univ.powersetCard (k + 1) : Finset (Finset (Fin n))) =
        Finset.univ.biUnion (fun c : Fin n => modLevel n k c) := by
      ext A
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, modLevel, Finset.mem_filter]
      constructor
      · intro hA
        exact ⟨⟨sumFin A % n, Nat.mod_lt _ hn_pos⟩, hA, rfl⟩
      · rintro ⟨_, hA, _⟩; exact hA
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) (modLevel n k) := by
      intro c1 _ c2 _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro A h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      exact hne (Fin.ext (e1.symm.trans e2))
    rw [← Finset.card_biUnion hdisj, ← hpart, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  have hex_c : ∃ c : Fin n, Nat.choose n (k + 1) ≤ n * (modLevel n k c).card := by
    by_contra hall
    push Not at hall
    have hlt : ∑ c : Fin n, (modLevel n k c).card * n <
        ∑ _c : Fin n, Nat.choose n (k + 1) := by
      apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn_pos⟩⟩)
      intro c _
      have := hall c
      linarith
    rw [← Finset.sum_mul, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨c, hc⟩ := hex_c
  let S := modLevel n k c
  let s := S.card
  let e : Fin s ≃ {A // A ∈ S} := (Fintype.equivFinOfCardEq (by simp [s])).symm
  let x : Fin s → Consistent n k := fun i =>
    ⟨modBase n k c ∪ {(e i).val},
      modBase_union_consistent c (Finset.singleton_subset_iff.mpr (e i).property)⟩
  let y : Fin s → Consistent n k := fun i =>
    ⟨modBase n k c ∪ S.erase (e i).val,
      modBase_union_consistent c (Finset.erase_subset _ _)⟩
  have hdiag : ∀ i : Fin s, ¬ inclusion (x i) (y i) := by
    intro i hsub
    have hmem : (e i).val ∈ (y i).val :=
      hsub (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    rcases Finset.mem_union.mp hmem with hb | he
    · exact (Finset.mem_filter.mp hb).2.1 (Finset.mem_filter.mp (e i).property).2
    · exact (Finset.mem_erase.mp he).1 rfl
  have hoff : ∀ i j : Fin s, i ≠ j → inclusion (x i) (y j) := by
    intro i j hij A hA
    rcases Finset.mem_union.mp hA with hb | hs
    · exact Finset.mem_union_left _ hb
    · rw [Finset.mem_singleton.mp hs]
      refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, (e i).property⟩)
      intro heq
      exact hij (e.injective (Subtype.ext heq))
  have hs_le : s ≤ orderDimension (@inclusion n k) :=
    standard_example_le_orderDimension (@inclusion n k) (inclusion_orderDimension_nonempty n k)
      x y hdiag hoff
  exact le_trans hc (Nat.mul_le_mul_left n hs_le)

/-! ### Section 2: Theorem 14 Part 2 — Long Coordinates & `d ≤ turanLR n k` (Lemma 5, Prop. 8) -/

def sumTwoPow {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ∑ x ∈ S, 2 ^ x.val

def sumTwoPowRev {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ∑ x ∈ S, 2 ^ (n - 1 - x.val)

lemma sum_two_pow_lt_bound (k : ℕ) : ∑ i ∈ Finset.range k, 2 ^ i < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

lemma exists_gt_of_sumTwoPow_le {n : ℕ} {S₁ S₂ : Finset (Fin n)} {x : Fin n}
    (hx1 : x ∈ S₁) (hx2 : x ∉ S₂) (hle : sumTwoPow S₁ ≤ sumTwoPow S₂) :
    ∃ b : Fin n, x < b ∧ b ∈ S₂ ∧ b ∉ S₁ := by
  by_contra hno
  push Not at hno
  have hsplit1 : sumTwoPow S₁ =
      ∑ y ∈ S₁.filter (fun y => x < y), 2 ^ y.val +
      ∑ y ∈ S₁.filter (fun y => ¬ x < y), 2 ^ y.val :=
    (Finset.sum_filter_add_sum_filter_not S₁ (fun y => x < y) (fun y => 2 ^ y.val)).symm
  have hsplit2 : sumTwoPow S₂ =
      ∑ y ∈ S₂.filter (fun y => x < y), 2 ^ y.val +
      ∑ y ∈ S₂.filter (fun y => ¬ x < y), 2 ^ y.val :=
    (Finset.sum_filter_add_sum_filter_not S₂ (fun y => x < y) (fun y => 2 ^ y.val)).symm
  have hhi : ∑ y ∈ S₂.filter (fun y => x < y), 2 ^ y.val ≤
      ∑ y ∈ S₁.filter (fun y => x < y), 2 ^ y.val := by
    apply Finset.sum_le_sum_of_subset
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hy2, hxy⟩
    exact Finset.mem_filter.mpr ⟨hno y hxy hy2, hxy⟩
  have hlo1 : 2 ^ x.val ≤ ∑ y ∈ S₁.filter (fun y => ¬ x < y), 2 ^ y.val :=
    Finset.single_le_sum (f := fun y : Fin n => 2 ^ y.val) (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨hx1, lt_irrefl x⟩)
  have hlo2 : ∑ y ∈ S₂.filter (fun y => ¬ x < y), 2 ^ y.val < 2 ^ x.val := by
    have hsub : (S₂.filter (fun y => ¬ x < y)).image Fin.val ⊆ Finset.range x.val := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨y, hy, rfl⟩
      rcases Finset.mem_filter.mp hy with ⟨hy2, hny⟩
      have hyx : y ≠ x := fun h => hx2 (h ▸ hy2)
      have : y < x := lt_of_le_of_ne (not_lt.mp hny) hyx
      exact Finset.mem_range.mpr this
    have himg : ∑ y ∈ S₂.filter (fun y => ¬ x < y), 2 ^ y.val =
        ∑ m ∈ (S₂.filter (fun y => ¬ x < y)).image Fin.val, 2 ^ m := by
      rw [Finset.sum_image]
      intro a _ b _ hab; exact Fin.ext hab
    rw [himg]
    exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset hsub) (sum_two_pow_lt_bound x.val)
  omega

lemma exists_lt_of_sumTwoPowRev_le {n : ℕ} {S₁ S₂ : Finset (Fin n)} {x : Fin n}
    (hx1 : x ∈ S₁) (hx2 : x ∉ S₂) (hle : sumTwoPowRev S₁ ≤ sumTwoPowRev S₂) :
    ∃ b : Fin n, b < x ∧ b ∈ S₂ ∧ b ∉ S₁ := by
  have hrev : ∀ S : Finset (Fin n), sumTwoPowRev S = sumTwoPow (S.image Fin.rev) := by
    intro S
    unfold sumTwoPowRev sumTwoPow
    rw [Finset.sum_image (fun a _ b _ h => Fin.rev_injective h)]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1; simp only [Fin.val_rev]; omega
  rw [hrev S₁, hrev S₂] at hle
  have hx1' : Fin.rev x ∈ S₁.image Fin.rev := Finset.mem_image_of_mem _ hx1
  have hx2' : Fin.rev x ∉ S₂.image Fin.rev := by
    intro h; rcases Finset.mem_image.mp h with ⟨y, hy, hyx⟩
    exact hx2 (Fin.rev_injective hyx ▸ hy)
  obtain ⟨b', hb'gt, hb'2, hb'1⟩ := exists_gt_of_sumTwoPow_le hx1' hx2' hle
  refine ⟨Fin.rev b', ?_, ?_, ?_⟩
  · have : Fin.rev b' < Fin.rev (Fin.rev x) := Fin.rev_lt_rev.mpr hb'gt
    simpa using this
  · rcases Finset.mem_image.mp hb'2 with ⟨y, hy, rfl⟩; simpa using hy
  · intro h; apply hb'1
    have : b' = Fin.rev (Fin.rev b') := (Fin.rev_rev b').symm
    rw [this]; exact Finset.mem_image_of_mem _ h

noncomputable def rhoCoord {n k : ℕ} (Q : Finset (Fin n)) (X : Consistent n k) : ℕ := by
  classical
  exact sumTwoPowRev (Finset.univ.filter fun x : Fin n =>
    x ∉ Q ∧ (∃ q ∈ Q, q < x) ∧ insert x Q ∈ X.val)

noncomputable def lamCoord {n k : ℕ} (Q : Finset (Fin n)) (X : Consistent n k) : ℕ := by
  classical
  exact sumTwoPow (Finset.univ.filter fun x : Fin n =>
    x ∉ Q ∧ (∃ q ∈ Q, x < q) ∧ insert x Q ∈ X.val)

lemma rhoCoord_mono {n k : ℕ} (Q : Finset (Fin n)) {X Y : Consistent n k}
    (h : inclusion X Y) : rhoCoord Q X ≤ rhoCoord Q Y := by
  classical
  unfold rhoCoord sumTwoPowRev
  apply Finset.sum_le_sum_of_subset
  intro x hx
  rcases Finset.mem_filter.mp hx with ⟨hu, h1, h2, h3⟩
  exact Finset.mem_filter.mpr ⟨hu, h1, h2, h h3⟩

lemma lamCoord_mono {n k : ℕ} (Q : Finset (Fin n)) {X Y : Consistent n k}
    (h : inclusion X Y) : lamCoord Q X ≤ lamCoord Q Y := by
  classical
  unfold lamCoord sumTwoPow
  apply Finset.sum_le_sum_of_subset
  intro x hx
  rcases Finset.mem_filter.mp hx with ⟨hu, h1, h2, h3⟩
  exact Finset.mem_filter.mpr ⟨hu, h1, h2, h h3⟩

def spanFin {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  if h : A.Nonempty then (A.max' h).val - (A.min' h).val else 0

lemma exists_coord_sep_of_not_subset {n k : ℕ} {X Y : Consistent n k}
    (hnot : ¬ inclusion X Y) :
    ∃ A ∈ X.val \ Y.val, A.card = k + 1 ∧
      ∀ x ∈ A,
        ((∃ y ∈ A, y < x) → rhoCoord (A.erase x) Y < rhoCoord (A.erase x) X) ∧
        ((∃ y ∈ A, x < y) → lamCoord (A.erase x) Y < lamCoord (A.erase x) X) := by
  classical
  have hne : (X.val \ Y.val).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hnot hemp
  obtain ⟨A, hA_mem, hA_min⟩ := Finset.exists_min_image (X.val \ Y.val) spanFin hne
  have hAX : A ∈ X.val := (Finset.mem_sdiff.mp hA_mem).1
  have hAY : A ∉ Y.val := (Finset.mem_sdiff.mp hA_mem).2
  have hAcard : A.card = k + 1 := X.property.1 A hAX
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨A, hA_mem, hAcard, fun x hxA => ⟨?_, ?_⟩⟩
  · -- Right coordinate
    rintro ⟨y, hyA, hyx⟩
    by_contra hle
    push Not at hle
    set Q := A.erase x
    have hxQ : x ∉ Q := Finset.notMem_erase x A
    have hqQ : ∃ q ∈ Q, q < x := ⟨y, Finset.mem_erase.mpr ⟨ne_of_lt hyx, hyA⟩, hyx⟩
    have hins : insert x Q = A := Finset.insert_erase hxA
    have hx1 : x ∈ Finset.univ.filter (fun z : Fin n => z ∉ Q ∧ (∃ q ∈ Q, q < z) ∧ insert z Q ∈ X.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxQ, hqQ, hins ▸ hAX⟩
    have hx2 : x ∉ Finset.univ.filter (fun z : Fin n => z ∉ Q ∧ (∃ q ∈ Q, q < z) ∧ insert z Q ∈ Y.val) := by
      intro h; exact hAY (hins ▸ (Finset.mem_filter.mp h).2.2.2)
    obtain ⟨b, hbx, hb2, hb1⟩ := exists_lt_of_sumTwoPowRev_le hx1 hx2 hle
    rcases Finset.mem_filter.mp hb2 with ⟨_, hbQ, ⟨q0, hq0Q, hq0b⟩, hbY⟩
    have hbX : insert b Q ∉ X.val := fun h =>
      hb1 (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbQ, ⟨q0, hq0Q, hq0b⟩, h⟩)
    have hbA : b ∉ A := fun h => hbQ (Finset.mem_erase.mpr ⟨ne_of_lt hbx, h⟩)
    set M := insert b A
    have hMcard : M.card = k + 2 := by rw [Finset.card_insert_of_notMem hbA, hAcard]
    have hMb : M.erase b = A := Finset.erase_insert hbA
    have hMx : M.erase x = insert b Q := by
      ext z; simp only [M, Q, Finset.mem_erase, Finset.mem_insert]
      have hne : b ≠ x := ne_of_lt hbx
      by_cases hzx : z = x <;> by_cases hzb : z = b <;> simp [hzx, hzb, hne, hne.symm]
    have ha1_mem : A.min' hAne ∈ M := Finset.mem_insert_of_mem (Finset.min'_mem A hAne)
    have ha1_lt_b : A.min' hAne < b := lt_of_le_of_lt (Finset.min'_le A q0 (Finset.mem_of_mem_erase hq0Q)) hq0b
    have hXseg : ∀ i ∈ M, ∀ j ∈ M, i < j → M.erase j ∈ X.val → M.erase i ∈ X.val := by
      rcases X.property.2 M hMcard with h1 | h2
      · exfalso
        exact hbX (hMx ▸ h1 b (Finset.mem_insert_self b A) x (Finset.mem_insert_of_mem hxA) hbx (hMb ▸ hAX))
      · exact h2
    have hYseg : ∀ i ∈ M, ∀ j ∈ M, i < j → M.erase i ∈ Y.val → M.erase j ∈ Y.val := by
      rcases Y.property.2 M hMcard with h1 | h2
      · exact h1
      · exfalso
        exact hAY (hMb ▸ h2 b (Finset.mem_insert_self b A) x (Finset.mem_insert_of_mem hxA) hbx (hMx ▸ hbY))
    have hMa1_X : M.erase (A.min' hAne) ∈ X.val :=
      hXseg (A.min' hAne) ha1_mem b (Finset.mem_insert_self b A) ha1_lt_b (hMb ▸ hAX)
    have hMa1_nY : M.erase (A.min' hAne) ∉ Y.val := fun h =>
      hAY (hMb ▸ hYseg (A.min' hAne) ha1_mem b (Finset.mem_insert_self b A) ha1_lt_b h)
    have hMa1_ne : (M.erase (A.min' hAne)).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha1_mem, hMcard]; omega)
    have hmin_gt : A.min' hAne < (M.erase (A.min' hAne)).min' hMa1_ne := by
      have hm := Finset.min'_mem (M.erase (A.min' hAne)) hMa1_ne
      rcases Finset.mem_erase.mp hm with ⟨hne, hmM⟩
      rcases Finset.mem_insert.mp hmM with hm_eq | hmA
      · rw [hm_eq]; exact ha1_lt_b
      · exact lt_of_le_of_ne (Finset.min'_le A _ hmA) (Ne.symm hne)
    have hmax_le : (M.erase (A.min' hAne)).max' hMa1_ne ≤ A.max' hAne := by
      apply Finset.max'_le
      intro z hz
      have hzM := Finset.mem_of_mem_erase hz
      rcases Finset.mem_insert.mp hzM with hz_eq | hzA
      · rw [hz_eq]; exact le_trans (le_of_lt hbx) (Finset.le_max' A x hxA)
      · exact Finset.le_max' A z hzA
    have hspan_lt : spanFin (M.erase (A.min' hAne)) < spanFin A := by
      simp only [spanFin, dif_pos hMa1_ne, dif_pos hAne]
      have h1 : (A.min' hAne).val < ((M.erase (A.min' hAne)).min' hMa1_ne).val := hmin_gt
      have h2 : ((M.erase (A.min' hAne)).max' hMa1_ne).val ≤ (A.max' hAne).val := hmax_le
      have h3 : ((M.erase (A.min' hAne)).min' hMa1_ne).val ≤ ((M.erase (A.min' hAne)).max' hMa1_ne).val :=
        Fin.le_iff_val_le_val.mp (Finset.min'_le _ _ (Finset.max'_mem _ hMa1_ne))
      omega
    have hle_min := hA_min (M.erase (A.min' hAne)) (Finset.mem_sdiff.mpr ⟨hMa1_X, hMa1_nY⟩)
    omega
  · -- Left coordinate
    rintro ⟨y, hyA, hxy⟩
    by_contra hle
    push Not at hle
    set Q := A.erase x
    have hxQ : x ∉ Q := Finset.notMem_erase x A
    have hqQ : ∃ q ∈ Q, x < q := ⟨y, Finset.mem_erase.mpr ⟨ne_of_gt hxy, hyA⟩, hxy⟩
    have hins : insert x Q = A := Finset.insert_erase hxA
    have hx1 : x ∈ Finset.univ.filter (fun z : Fin n => z ∉ Q ∧ (∃ q ∈ Q, z < q) ∧ insert z Q ∈ X.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxQ, hqQ, hins ▸ hAX⟩
    have hx2 : x ∉ Finset.univ.filter (fun z : Fin n => z ∉ Q ∧ (∃ q ∈ Q, z < q) ∧ insert z Q ∈ Y.val) := by
      intro h; exact hAY (hins ▸ (Finset.mem_filter.mp h).2.2.2)
    obtain ⟨b, hxb, hb2, hb1⟩ := exists_gt_of_sumTwoPow_le hx1 hx2 hle
    rcases Finset.mem_filter.mp hb2 with ⟨_, hbQ, ⟨q0, hq0Q, hbq0⟩, hbY⟩
    have hbX : insert b Q ∉ X.val := fun h =>
      hb1 (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbQ, ⟨q0, hq0Q, hbq0⟩, h⟩)
    have hbA : b ∉ A := fun h => hbQ (Finset.mem_erase.mpr ⟨ne_of_gt hxb, h⟩)
    set M := insert b A
    have hMcard : M.card = k + 2 := by rw [Finset.card_insert_of_notMem hbA, hAcard]
    have hMb : M.erase b = A := Finset.erase_insert hbA
    have hMx : M.erase x = insert b Q := by
      ext z; simp only [M, Q, Finset.mem_erase, Finset.mem_insert]
      have hne : b ≠ x := ne_of_gt hxb
      by_cases hzx : z = x <;> by_cases hzb : z = b <;> simp [hzx, hzb, hne, hne.symm]
    have hak_mem : A.max' hAne ∈ M := Finset.mem_insert_of_mem (Finset.max'_mem A hAne)
    have hb_lt_ak : b < A.max' hAne := lt_of_lt_of_le hbq0 (Finset.le_max' A q0 (Finset.mem_of_mem_erase hq0Q))
    have hXseg : ∀ i ∈ M, ∀ j ∈ M, i < j → M.erase i ∈ X.val → M.erase j ∈ X.val := by
      rcases X.property.2 M hMcard with h1 | h2
      · exact h1
      · exfalso
        exact hbX (hMx ▸ h2 x (Finset.mem_insert_of_mem hxA) b (Finset.mem_insert_self b A) hxb (hMb ▸ hAX))
    have hYseg : ∀ i ∈ M, ∀ j ∈ M, i < j → M.erase j ∈ Y.val → M.erase i ∈ Y.val := by
      rcases Y.property.2 M hMcard with h1 | h2
      · exfalso
        exact hAY (hMb ▸ h1 x (Finset.mem_insert_of_mem hxA) b (Finset.mem_insert_self b A) hxb (hMx ▸ hbY))
      · exact h2
    have hMak_X : M.erase (A.max' hAne) ∈ X.val :=
      hXseg b (Finset.mem_insert_self b A) (A.max' hAne) hak_mem hb_lt_ak (hMb ▸ hAX)
    have hMak_nY : M.erase (A.max' hAne) ∉ Y.val := fun h =>
      hAY (hMb ▸ hYseg b (Finset.mem_insert_self b A) (A.max' hAne) hak_mem hb_lt_ak h)
    have hMak_ne : (M.erase (A.max' hAne)).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hak_mem, hMcard]; omega)
    have hmax_lt : (M.erase (A.max' hAne)).max' hMak_ne < A.max' hAne := by
      have hm := Finset.max'_mem (M.erase (A.max' hAne)) hMak_ne
      rcases Finset.mem_erase.mp hm with ⟨hne, hmM⟩
      rcases Finset.mem_insert.mp hmM with hm_eq | hmA
      · rw [hm_eq]; exact hb_lt_ak
      · exact lt_of_le_of_ne (Finset.le_max' A _ hmA) hne
    have hmin_ge : A.min' hAne ≤ (M.erase (A.max' hAne)).min' hMak_ne := by
      apply Finset.le_min'
      intro z hz
      have hzM := Finset.mem_of_mem_erase hz
      rcases Finset.mem_insert.mp hzM with hz_eq | hzA
      · rw [hz_eq]; exact le_trans (Finset.min'_le A x hxA) (le_of_lt hxb)
      · exact Finset.min'_le A z hzA
    have hspan_lt : spanFin (M.erase (A.max' hAne)) < spanFin A := by
      simp only [spanFin, dif_pos hMak_ne, dif_pos hAne]
      have h1 : ((M.erase (A.max' hAne)).max' hMak_ne).val < (A.max' hAne).val := hmax_lt
      have h2 : (A.min' hAne).val ≤ ((M.erase (A.max' hAne)).min' hMak_ne).val := hmin_ge
      have h3 : ((M.erase (A.max' hAne)).min' hMak_ne).val ≤ ((M.erase (A.max' hAne)).max' hMak_ne).val :=
        Fin.le_iff_val_le_val.mp (Finset.min'_le _ _ (Finset.max'_mem _ hMak_ne))
      omega
    have hle_min := hA_min (M.erase (A.max' hAne)) (Finset.mem_sdiff.mpr ⟨hMak_X, hMak_nY⟩)
    omega

lemma coversLR_all_R (n k : ℕ) (hk : 1 ≤ k) :
    CoversLR n k ∅ (Finset.univ.powersetCard k) := by
  refine ⟨by simp, fun A hA => (Finset.mem_powersetCard.mp hA).2, ?_⟩
  intro A hA
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨A.max' hAne, Finset.max'_mem A hAne, Or.inr ⟨?_, ?_⟩⟩
  · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_erase_of_mem (Finset.max'_mem A hAne), hA]; omega⟩
  · refine ⟨A.min' hAne, Finset.min'_mem A hAne, ?_⟩
    by_contra hnot
    have hle : A.max' hAne ≤ A.min' hAne := not_lt.mp hnot
    have hsub : A ⊆ {A.min' hAne} := by
      intro z hz
      rw [Finset.mem_singleton]
      exact le_antisymm (le_trans (Finset.le_max' A z hz) hle) (Finset.min'_le A z hz)
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton, hA] at this
    omega

theorem inclusion_dim_le_turanLR (n k : ℕ) (hk : 2 ≤ k) :
    orderDimension (@inclusion n k) ≤ turanLR n k := by
  classical
  have hne_t : {d : ℕ | ∃ L R : Finset (Finset (Fin n)), CoversLR n k L R ∧ L.card + R.card = d}.Nonempty :=
    ⟨(Finset.univ.powersetCard k : Finset (Finset (Fin n))).card,
      ∅, Finset.univ.powersetCard k, coversLR_all_R n k (by omega), by simp⟩
  obtain ⟨L, R, hcov, hcard⟩ := Nat.sInf_mem hne_t
  unfold orderDimension
  refine Nat.sInf_le ?_
  let eL : Fin L.card ≃ {Q // Q ∈ L} := (Fintype.equivFinOfCardEq (by simp)).symm
  let eR : Fin R.card ≃ {Q // Q ∈ R} := (Fintype.equivFinOfCardEq (by simp)).symm
  let eSum : Fin (L.card + R.card) ≃ Fin L.card ⊕ Fin R.card := finSumFinEquiv.symm
  let code : Consistent n k → Fin (turanLR n k) → ℕ := fun X i =>
    match eSum (Fin.cast hcard.symm i) with
    | Sum.inl j => lamCoord (eL j).val X
    | Sum.inr j => rhoCoord (eR j).val X
  have hiff : ∀ X Y, inclusion X Y ↔ ∀ i, code X i ≤ code Y i := by
    intro X Y
    constructor
    · intro hXY i
      dsimp only [code]
      cases eSum (Fin.cast hcard.symm i) with
      | inl j => exact lamCoord_mono _ hXY
      | inr j => exact rhoCoord_mono _ hXY
    · intro hle
      by_contra hnot
      obtain ⟨A, _, hAcard, hsep⟩ := exists_coord_sep_of_not_subset hnot
      obtain ⟨x, hxA, ⟨hL, hy⟩ | ⟨hR, hy⟩⟩ := hcov.2.2 A hAcard
      · have hlt := (hsep x hxA).2 hy
        let j : Fin L.card := eL.symm ⟨A.erase x, hL⟩
        let i : Fin (turanLR n k) := Fin.cast hcard (eSum.symm (Sum.inl j))
        have hle_i := hle i
        dsimp only [code] at hle_i
        have hi : eSum (Fin.cast hcard.symm i) = Sum.inl j := by
          rw [show Fin.cast hcard.symm i = eSum.symm (Sum.inl j) from Fin.ext rfl,
            Equiv.apply_symm_apply]
        rw [hi] at hle_i
        dsimp only at hle_i
        have hj : (eL j).val = A.erase x := by simp [j]
        rw [hj] at hle_i
        omega
      · have hlt := (hsep x hxA).1 hy
        let j : Fin R.card := eR.symm ⟨A.erase x, hR⟩
        let i : Fin (turanLR n k) := Fin.cast hcard (eSum.symm (Sum.inr j))
        have hle_i := hle i
        dsimp only [code] at hle_i
        have hi : eSum (Fin.cast hcard.symm i) = Sum.inr j := by
          rw [show Fin.cast hcard.symm i = eSum.symm (Sum.inr j) from Fin.ext rfl,
            Equiv.apply_symm_apply]
        rw [hi] at hle_i
        dsimp only at hle_i
        have hj : (eR j).val = A.erase x := by simp [j]
        rw [hj] at hle_i
        omega
  refine ⟨code, ?_, hiff⟩
  intro X Y hXY
  apply Subtype.ext
  exact Finset.Subset.antisymm
    ((hiff X Y).mpr fun i => by rw [hXY])
    ((hiff Y X).mpr fun i => by rw [hXY])

/-! ### Section 3: Theorem 14 Part 3 — Gao–Kuang–Pikhurko–Wang LR Turán Bound -/

def firstJ {n : ℕ} (j : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  ((S.sort (· ≤ ·)).take j).toFinset

def lastJ {n : ℕ} (j : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  ((S.sort (· ≤ ·)).drop (S.card - j)).toFinset

lemma firstJ_subset {n : ℕ} (j : ℕ) (S : Finset (Fin n)) : firstJ j S ⊆ S := by
  intro x hx
  rw [firstJ, List.mem_toFinset] at hx
  exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hx)

lemma lastJ_subset {n : ℕ} (j : ℕ) (S : Finset (Fin n)) : lastJ j S ⊆ S := by
  intro x hx
  rw [lastJ, List.mem_toFinset] at hx
  exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_drop hx)

lemma firstJ_card {n : ℕ} {j : ℕ} {S : Finset (Fin n)} (hj : j ≤ S.card) :
    (firstJ j S).card = j := by
  rw [firstJ, List.toFinset_card_of_nodup ((S.sort_nodup (· ≤ ·)).take),
    List.length_take, Finset.length_sort, Nat.min_eq_left hj]

lemma lastJ_card {n : ℕ} {j : ℕ} {S : Finset (Fin n)} (hj : j ≤ S.card) :
    (lastJ j S).card = j := by
  rw [lastJ, List.toFinset_card_of_nodup ((S.sort_nodup (· ≤ ·)).drop),
    List.length_drop, Finset.length_sort]
  omega

lemma sort_getElem_lt {n : ℕ} (S : Finset (Fin n)) {i j : ℕ}
    (hi : i < (S.sort (· ≤ ·)).length) (hj : j < (S.sort (· ≤ ·)).length) (hij : i < j) :
    (S.sort (· ≤ ·))[i] < (S.sort (· ≤ ·))[j] := by
  have hpw := S.pairwise_sort (· ≤ ·)
  have hle : (S.sort (· ≤ ·))[i] ≤ (S.sort (· ≤ ·))[j] :=
    List.pairwise_iff_getElem.mp hpw i j hi hj hij
  have hnd := S.sort_nodup (· ≤ ·)
  have hne : (S.sort (· ≤ ·))[i] ≠ (S.sort (· ≤ ·))[j] :=
    fun h => Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hnd).mp h)
  exact lt_of_le_of_ne hle hne

lemma mem_firstJ_iff_lt_count {n : ℕ} {j : ℕ} {S : Finset (Fin n)} {x : Fin n} (hx : x ∈ S) :
    x ∈ firstJ j S ↔ (S.filter (· < x)).card < j := by
  have hsort_len : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort _
  have hxL : x ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hx
  obtain ⟨idx, hidx, hx_eq⟩ := List.getElem_of_mem hxL
  have hcnt : (S.filter (· < x)).card = idx := by
    have hflt : S.filter (· < x) = ((S.sort (· ≤ ·)).take idx).toFinset := by
      ext y
      rw [Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨hyS, hyx⟩
        obtain ⟨idy, hidy, hy_eq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hyS)
        have hid_lt : idy < idx := by
          by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hgt
          · rw [← hy_eq, hx_eq] at hyx; exact lt_irrefl _ hyx
          · have := sort_getElem_lt S hidx hidy hgt
            rw [hx_eq, hy_eq] at this; exact not_lt_of_gt hyx this
        exact List.mem_iff_getElem.mpr ⟨idy, by simp; omega, by rw [List.getElem_take]; exact hy_eq⟩
      · intro hy
        obtain ⟨idy, hidy, hy_eq⟩ := List.mem_iff_getElem.mp hy
        have hidy_lt : idy < idx := by
          rw [List.length_take] at hidy; omega
        have hidy_len : idy < (S.sort (· ≤ ·)).length := lt_trans hidy_lt hidx
        rw [List.getElem_take] at hy_eq
        refine ⟨(Finset.mem_sort (· ≤ ·)).mp (hy_eq ▸ List.getElem_mem hidy_len), ?_⟩
        rw [← hy_eq, ← hx_eq]
        exact sort_getElem_lt S hidy_len hidx hidy_lt
    rw [hflt, List.toFinset_card_of_nodup ((S.sort_nodup (· ≤ ·)).take),
      List.length_take, Nat.min_eq_left (le_of_lt hidx)]
  rw [hcnt, firstJ, List.mem_toFinset]
  constructor
  · intro h
    obtain ⟨idy, hidy, hy_eq⟩ := List.mem_iff_getElem.mp h
    have hidy_j : idy < j := by rw [List.length_take] at hidy; omega
    have hidy_len : idy < (S.sort (· ≤ ·)).length := by rw [List.length_take] at hidy; omega
    rw [List.getElem_take] at hy_eq
    have heq : idy = idx := (List.Nodup.getElem_inj_iff (S.sort_nodup (· ≤ ·))).mp (hy_eq.trans hx_eq.symm)
    omega
  · intro hlt
    exact List.mem_iff_getElem.mpr ⟨idx, by rw [List.length_take]; omega,
      by rw [List.getElem_take]; exact hx_eq⟩

lemma mem_lastJ_iff_gt_count {n : ℕ} {j : ℕ} {S : Finset (Fin n)} {x : Fin n} (hx : x ∈ S) :
    x ∈ lastJ j S ↔ (S.filter (fun y => x < y)).card < j := by
  have hsort_len : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort _
  have hxL : x ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hx
  obtain ⟨idx, hidx, hx_eq⟩ := List.getElem_of_mem hxL
  have hcnt : (S.filter (fun y => x < y)).card = S.card - 1 - idx := by
    have hdisj : Disjoint (S.filter (· < x)) (S.filter (fun y => x < y)) := by
      rw [Finset.disjoint_left]; intro y h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : S.filter (· < x) ∪ S.filter (fun y => x < y) = S.erase x := by
      ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨hyS, hlt⟩ | ⟨hyS, hgt⟩)
        · exact ⟨ne_of_lt hlt, hyS⟩
        · exact ⟨ne_of_gt hgt, hyS⟩
      · rintro ⟨hne, hyS⟩
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hyS, h⟩
        · exact Or.inr ⟨hyS, h⟩
    have hlt_cnt : (S.filter (· < x)).card = idx := by
      have h1 : x ∈ firstJ (idx + 1) S := by
        rw [firstJ, List.mem_toFinset]
        exact List.mem_iff_getElem.mpr ⟨idx, by rw [List.length_take]; omega,
          by rw [List.getElem_take]; exact hx_eq⟩
      have h2 : x ∉ firstJ idx S := by
        rw [firstJ, List.mem_toFinset]
        intro h
        obtain ⟨idy, hidy, hy_eq⟩ := List.mem_iff_getElem.mp h
        have hidy_lt : idy < idx := by rw [List.length_take] at hidy; omega
        rw [List.getElem_take] at hy_eq
        have := (List.Nodup.getElem_inj_iff (S.sort_nodup (· ≤ ·))).mp (hy_eq.trans hx_eq.symm)
        omega
      rw [mem_firstJ_iff_lt_count hx] at h1 h2
      omega
    have hcard_er := Finset.card_erase_of_mem hx
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hlt_cnt] at hcard_er
    omega
  rw [hcnt, lastJ, List.mem_toFinset]
  constructor
  · intro h
    obtain ⟨idy, hidy, hy_eq⟩ := List.mem_iff_getElem.mp h
    rw [List.length_drop, hsort_len] at hidy
    rw [List.getElem_drop] at hy_eq
    have heq : S.card - j + idy = idx :=
      (List.Nodup.getElem_inj_iff (S.sort_nodup (· ≤ ·))).mp (hy_eq.trans hx_eq.symm)
    omega
  · intro hlt
    have hge : S.card - j ≤ idx := by omega
    refine List.mem_iff_getElem.mpr ⟨idx - (S.card - j), ?_, ?_⟩
    · rw [List.length_drop, hsort_len]; omega
    · rw [List.getElem_drop]
      have hsum : S.card - j + (idx - (S.card - j)) = idx := by omega
      simpa [hsum] using hx_eq

lemma firstJ_lt_lastJ {n : ℕ} {j1 j2 : ℕ} {S : Finset (Fin n)} (hsum : j1 + j2 ≤ S.card)
    {a b : Fin n} (ha : a ∈ firstJ j1 S) (hb : b ∈ lastJ j2 S) : a < b := by
  have haS := firstJ_subset j1 S ha
  have hbS := lastJ_subset j2 S hb
  have h1 := (mem_firstJ_iff_lt_count haS).mp ha
  have h2 := (mem_lastJ_iff_gt_count hbS).mp hb
  by_contra hnot
  have hba : b ≤ a := not_lt.mp hnot
  -- Every element of S is either < a or > b or = b (if b = a)
  have hcov : S ⊆ S.filter (· < a) ∪ S.filter (fun y => b < y) ∪ {b} := by
    intro y hy
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
    rcases lt_trichotomy y b with hlt | rfl | hgt
    · exact Or.inl (Or.inl ⟨hy, lt_of_lt_of_le hlt hba⟩)
    · exact Or.inr rfl
    · exact Or.inl (Or.inr ⟨hy, hgt⟩)
  have hle := Finset.card_le_card hcov
  have hle2 := le_trans hle (Finset.card_union_le _ _)
  have hle3 := le_trans hle2 (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  rw [Finset.card_singleton] at hle3
  omega

lemma disjoint_firstJ_lastJ {n : ℕ} {j1 j2 : ℕ} {S : Finset (Fin n)} (hsum : j1 + j2 ≤ S.card) :
    Disjoint (firstJ j1 S) (lastJ j2 S) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  exact lt_irrefl x (firstJ_lt_lastJ hsum h1 h2)

lemma firstJ_erase_of_mem_firstJ {n : ℕ} {m : ℕ} {A : Finset (Fin n)} {x : Fin n}
    (hm : 1 ≤ m) (hx : x ∈ firstJ m A) :
    firstJ (m - 1) (A.erase x) = (firstJ m A).erase x := by
  have hxA := firstJ_subset m A hx
  have hxm := (mem_firstJ_iff_lt_count hxA).mp hx
  ext y
  by_cases hyx : y = x
  · subst hyx
    simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, iff_false]
    intro h; exact (Finset.mem_erase.mp (firstJ_subset _ _ h)).1 rfl
  · by_cases hyA : y ∈ A
    · have hyE : y ∈ A.erase x := Finset.mem_erase.mpr ⟨hyx, hyA⟩
      rw [mem_firstJ_iff_lt_count hyE, Finset.mem_erase, mem_firstJ_iff_lt_count hyA]
      simp only [ne_eq, hyx, not_false_eq_true, true_and]
      rcases lt_or_gt_of_ne hyx with hlt | hgt
      · have heq : (A.erase x).filter (· < y) = A.filter (· < y) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hzA⟩, hzy⟩; exact ⟨hzA, hzy⟩
          · rintro ⟨hzA, hzy⟩; exact ⟨⟨ne_of_lt (lt_trans hzy hlt), hzA⟩, hzy⟩
        rw [heq]
        -- Since y < x, `A.filter (· < y)` is strictly smaller than `A.filter (· < x)` (missing y itself!)
        have hsub : insert y (A.filter (· < y)) ⊆ A.filter (· < x) := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_filter.mpr ⟨hyA, hlt⟩
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz').1, lt_trans (Finset.mem_filter.mp hz').2 hlt⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [Finset.mem_filter])] at hcard
        omega
      · have heq : (A.erase x).filter (· < y) = (A.filter (· < y)).erase x := by
          ext z; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
        have hpos : 1 ≤ (A.filter (· < y)).card :=
          Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxA, hgt⟩⟩
        rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hxA, hgt⟩)]
        omega
    · have hyE : y ∉ A.erase x := fun h => hyA (Finset.mem_of_mem_erase h)
      simp only [Finset.mem_erase]
      constructor
      · intro h; exact absurd (firstJ_subset _ _ h) hyE
      · rintro ⟨_, h⟩; exact absurd (firstJ_subset _ _ h) hyA

lemma lastJ_erase_of_mem_firstJ {n : ℕ} {m : ℕ} {A : Finset (Fin n)} {x : Fin n}
    (h2m : m + m ≤ A.card) (hx : x ∈ firstJ m A) :
    lastJ m (A.erase x) = lastJ m A := by
  have hxA := firstJ_subset m A hx
  ext y
  by_cases hyx : y = x
  · subst hyx
    have hnot : y ∉ lastJ m A := Finset.disjoint_left.mp (disjoint_firstJ_lastJ h2m) hx
    have hnot2 : y ∉ lastJ m (A.erase y) := fun h =>
      (Finset.mem_erase.mp (lastJ_subset _ _ h)).1 rfl
    tauto
  · by_cases hyA : y ∈ A
    · have hyE : y ∈ A.erase x := Finset.mem_erase.mpr ⟨hyx, hyA⟩
      rw [mem_lastJ_iff_gt_count hyE, mem_lastJ_iff_gt_count hyA]
      rcases lt_or_gt_of_ne hyx with hlt | hgt
      · -- y < x, so y is NOT in lastJ m A, and even fewer > y in A.erase x? Wait:
        -- `y ∈ firstJ m A` because `A.filter (· < y) ⊆ A.filter (· < x)`!
        have hyf : y ∈ firstJ m A := by
          rw [mem_firstJ_iff_lt_count hyA]
          have hsub : A.filter (· < y) ⊆ A.filter (· < x) := fun z hz =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, lt_trans (Finset.mem_filter.mp hz).2 hlt⟩
          exact lt_of_le_of_lt (Finset.card_le_card hsub) ((mem_firstJ_iff_lt_count hxA).mp hx)
        have hnotA : y ∉ lastJ m A := Finset.disjoint_left.mp (disjoint_firstJ_lastJ h2m) hyf
        rw [mem_lastJ_iff_gt_count hyA] at hnotA
        -- Wait: `x ∈ A.filter (y < ·)` and `y ∉ lastJ m A` means `(A.filter (y < ·)).card ≥ m`.
        -- Could `(A.erase x).filter (y < ·)` have card `< m`?
        -- Every element of `lastJ m A` is `> x > y`, and `x ∉ lastJ m A`, so `lastJ m A ⊆ (A.erase x).filter (y < ·)`!
        have hsub : lastJ m A ⊆ (A.erase x).filter (fun z => y < z) := by
          intro z hz
          have hxz : x < z := firstJ_lt_lastJ h2m hx hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne_of_gt hxz, lastJ_subset m A hz⟩,
            lt_trans hlt hxz⟩
        have hge : m ≤ ((A.erase x).filter (fun z => y < z)).card := by
          rw [← lastJ_card (S := A) (by omega : m ≤ A.card)]
          exact Finset.card_le_card hsub
        omega
      · -- x < y: erasing x does NOT affect `{z ∈ A | y < z}`!
        have heq : (A.erase x).filter (fun z => y < z) = A.filter (fun z => y < z) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hzA⟩, hyz⟩; exact ⟨hzA, hyz⟩
          · rintro ⟨hzA, hyz⟩; exact ⟨⟨ne_of_gt (lt_trans hgt hyz), hzA⟩, hyz⟩
        rw [heq]
    · have hyE : y ∉ A.erase x := fun h => hyA (Finset.mem_of_mem_erase h)
      exact ⟨fun h => absurd (lastJ_subset _ _ h) hyE, fun h => absurd (lastJ_subset _ _ h) hyA⟩

lemma lastJ_erase_of_mem_lastJ {n : ℕ} {m : ℕ} {A : Finset (Fin n)} {x : Fin n}
    (hm : 1 ≤ m) (hx : x ∈ lastJ m A) :
    lastJ (m - 1) (A.erase x) = (lastJ m A).erase x := by
  have hxA := lastJ_subset m A hx
  have hxm := (mem_lastJ_iff_gt_count hxA).mp hx
  ext y
  by_cases hyx : y = x
  · subst hyx
    simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, iff_false]
    intro h; exact (Finset.mem_erase.mp (lastJ_subset _ _ h)).1 rfl
  · by_cases hyA : y ∈ A
    · have hyE : y ∈ A.erase x := Finset.mem_erase.mpr ⟨hyx, hyA⟩
      rw [mem_lastJ_iff_gt_count hyE, Finset.mem_erase, mem_lastJ_iff_gt_count hyA]
      simp only [ne_eq, hyx, not_false_eq_true, true_and]
      rcases lt_or_gt_of_ne hyx with hlt | hgt
      · have heq : (A.erase x).filter (fun z => y < z) = (A.filter (fun z => y < z)).erase x := by
          ext z; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
        have hpos : 1 ≤ (A.filter (fun z => y < z)).card :=
          Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxA, hlt⟩⟩
        have hcard_er : ((A.erase x).filter (fun z => y < z)).card = (A.filter (fun z => y < z)).card - 1 := by
          rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hxA, hlt⟩)]
        change ((A.erase x).filter (fun z => y < z)).card < m - 1 ↔ (A.filter (fun z => y < z)).card < m
        rw [hcard_er]
        omega
      · have heq : (A.erase x).filter (fun z => y < z) = A.filter (fun z => y < z) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hzA⟩, hyz⟩; exact ⟨hzA, hyz⟩
          · rintro ⟨hzA, hyz⟩; exact ⟨⟨ne_of_gt (lt_trans hgt hyz), hzA⟩, hyz⟩
        rw [heq]
        have hsub : insert y (A.filter (fun z => y < z)) ⊆ A.filter (fun z => x < z) := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_filter.mpr ⟨hyA, hgt⟩
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz').1, lt_trans hgt (Finset.mem_filter.mp hz').2⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [Finset.mem_filter])] at hcard
        omega
    · have hyE : y ∉ A.erase x := fun h => hyA (Finset.mem_of_mem_erase h)
      simp only [Finset.mem_erase]
      constructor
      · intro h; exact absurd (lastJ_subset _ _ h) hyE
      · rintro ⟨_, h⟩; exact absurd (lastJ_subset _ _ h) hyA

lemma firstJ_erase_of_mem_lastJ {n : ℕ} {m : ℕ} {A : Finset (Fin n)} {x : Fin n}
    (h2m : m + m ≤ A.card) (hx : x ∈ lastJ m A) :
    firstJ m (A.erase x) = firstJ m A := by
  have hxA := lastJ_subset m A hx
  ext y
  by_cases hyx : y = x
  · subst hyx
    have hnot : y ∉ firstJ m A := Finset.disjoint_right.mp (disjoint_firstJ_lastJ h2m) hx
    have hnot2 : y ∉ firstJ m (A.erase y) := fun h =>
      (Finset.mem_erase.mp (firstJ_subset _ _ h)).1 rfl
    tauto
  · by_cases hyA : y ∈ A
    · have hyE : y ∈ A.erase x := Finset.mem_erase.mpr ⟨hyx, hyA⟩
      rw [mem_firstJ_iff_lt_count hyE, mem_firstJ_iff_lt_count hyA]
      rcases lt_or_gt_of_ne hyx with hlt | hgt
      · have heq : (A.erase x).filter (· < y) = A.filter (· < y) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hzA⟩, hzy⟩; exact ⟨hzA, hzy⟩
          · rintro ⟨hzA, hzy⟩; exact ⟨⟨ne_of_lt (lt_trans hzy hlt), hzA⟩, hzy⟩
        rw [heq]
      · have hyl : y ∈ lastJ m A := by
          rw [mem_lastJ_iff_gt_count hyA]
          have hsub : A.filter (fun z => y < z) ⊆ A.filter (fun z => x < z) := fun z hz =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, lt_trans hgt (Finset.mem_filter.mp hz).2⟩
          exact lt_of_le_of_lt (Finset.card_le_card hsub) ((mem_lastJ_iff_gt_count hxA).mp hx)
        have hnotA : y ∉ firstJ m A := Finset.disjoint_right.mp (disjoint_firstJ_lastJ h2m) hyl
        rw [mem_firstJ_iff_lt_count hyA] at hnotA
        have hsub : firstJ m A ⊆ (A.erase x).filter (· < y) := by
          intro z hz
          have hzx : z < x := firstJ_lt_lastJ h2m hz hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne_of_lt hzx, firstJ_subset m A hz⟩,
            lt_trans hzx hgt⟩
        have hge : m ≤ ((A.erase x).filter (· < y)).card := by
          rw [← firstJ_card (S := A) (by omega : m ≤ A.card)]
          exact Finset.card_le_card hsub
        omega
    · have hyE : y ∉ A.erase x := fun h => hyA (Finset.mem_of_mem_erase h)
      exact ⟨fun h => absurd (firstJ_subset _ _ h) hyE, fun h => absurd (firstJ_subset _ _ h) hyA⟩

lemma perm_min_card_eq {V : Type*} [Fintype V] [DecidableEq V]
    (rank : V ≃ Fin (Fintype.card V)) (S : Finset V) {a : V} (ha : a ∈ S) :
    S.card * (Finset.univ.filter fun π : Equiv.Perm V =>
      ∀ b ∈ S, b ≠ a → rank (π a) < rank (π b)).card = Fintype.card (Equiv.Perm V) := by
  classical
  let E : V → Finset (Equiv.Perm V) := fun b =>
    Finset.univ.filter fun π : Equiv.Perm V => ∀ c ∈ S, c ≠ b → rank (π b) < rank (π c)
  have hcard_eq : ∀ b ∈ S, (E b).card = (E a).card := by
    intro b hb
    apply Finset.card_bij (fun π _ => π * Equiv.swap a b)
    · intro π hπ
      have hπ' := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c hc hca => ?_⟩
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
      by_cases hcb : c = b
      · subst hcb
        rw [Equiv.swap_apply_right]
        exact hπ' a ha (Ne.symm hca)
      · rw [Equiv.swap_apply_of_ne_of_ne hca hcb]
        exact hπ' c hc hcb
    · intro π₁ _ π₂ _ heq
      exact mul_right_cancel heq
    · intro σ hσ
      refine ⟨σ * Equiv.swap a b, ?_, by simp [mul_assoc]⟩
      have hσ' := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c hc hcb => ?_⟩
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right]
      by_cases hca : c = a
      · subst hca
        rw [Equiv.swap_apply_left]
        exact hσ' b hb (Ne.symm hcb)
      · rw [Equiv.swap_apply_of_ne_of_ne hca hcb]
        exact hσ' c hc hca
  have hdisj : Set.PairwiseDisjoint (S : Set V) E := by
    intro b1 hb1 b2 hb2 hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro π h1 h2
    have l1 := (Finset.mem_filter.mp h1).2 b2 hb2 (Ne.symm hne)
    have l2 := (Finset.mem_filter.mp h2).2 b1 hb1 hne
    exact lt_asymm l1 l2
  have hunion : S.biUnion E = Finset.univ := by
    ext π
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    obtain ⟨b, hbS, hbmin⟩ := Finset.exists_min_image S (fun x => (rank (π x)).val) ⟨a, ha⟩
    refine ⟨b, hbS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c hc hcb => ?_⟩⟩
    have hle := hbmin c hc
    have hne : rank (π b) ≠ rank (π c) := fun h => hcb (π.injective (rank.injective h)).symm
    exact Fin.lt_def.mpr (lt_of_le_of_ne hle (fun h => hne (Fin.ext h)))
  have htot : (S.biUnion E).card = Fintype.card (Equiv.Perm V) := by
    rw [hunion, Finset.card_univ]
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_eq, Finset.sum_const, smul_eq_mul] at htot
  exact htot

theorem turanLR_upper_bound (n k : ℕ) (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    (1 + (k + 1) / 2) * turanLR n k ≤ 2 * Nat.choose n k := by
  classical
  by_cases hk2 : k = 2
  · subst hk2
    have hle : turanLR n 2 ≤ Nat.choose n 2 := by
      unfold turanLR
      have hmem : (Finset.univ.powersetCard 2 : Finset (Finset (Fin n))).card ∈
          {d : ℕ | ∃ L R : Finset (Finset (Fin n)), CoversLR n 2 L R ∧ L.card + R.card = d} :=
        ⟨∅, Finset.univ.powersetCard 2, coversLR_all_R n 2 (by omega), by simp⟩
      have := Nat.sInf_le hmem
      simpa [Finset.card_powersetCard] using this
    norm_num
    omega
  · have hk3 : 3 ≤ k := by omega
    set m := (k + 1) / 2 with hm_def
    have hm2 : 2 ≤ m := by omega
    have h2m_le : m + m ≤ k + 1 := by omega
    have h2m1_le : (m - 1) + m ≤ k := by omega
    let V : Type := {Z : Finset (Fin n) // Z.card = m - 1}
    let : Fintype V := Subtype.fintype _
    let rank : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    have hchoose_m : m.choose (m - 1) = m := by
      obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [hm', Nat.succ_sub_one]
      exact Nat.choose_succ_self_right m'
    let P_k := (Finset.univ : Finset (Fin n)).powersetCard k
    let L_of : Equiv.Perm V → Finset (Finset (Fin n)) := fun π =>
      P_k.filter fun Q =>
        if hQ : Q.card = k then
          let z0 : V := ⟨firstJ (m - 1) Q, firstJ_card (by omega)⟩
          ∀ Z ∈ (lastJ m Q).powersetCard (m - 1),
            ∀ hZ : Z.card = m - 1, rank (π z0) < rank (π ⟨Z, hZ⟩)
        else False
    let R_of : Equiv.Perm V → Finset (Finset (Fin n)) := fun π =>
      P_k.filter fun Q =>
        if hQ : Q.card = k then
          let z0 : V := ⟨lastJ (m - 1) Q, lastJ_card (by omega)⟩
          ∀ Z ∈ (firstJ m Q).powersetCard (m - 1),
            ∀ hZ : Z.card = m - 1, rank (π z0) < rank (π ⟨Z, hZ⟩)
        else False
    -- Lemma 12: every π gives a valid CoversLR
    have hcov : ∀ π : Equiv.Perm V, CoversLR n k (L_of π) (R_of π) := by
      intro π
      refine ⟨fun Q hQ => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).2,
        fun Q hQ => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).2, ?_⟩
      intro A hA
      let AL : Finset V := ((firstJ m A).powersetCard (m - 1)).attach.image
        fun Z => ⟨Z.val, (Finset.mem_powersetCard.mp Z.property).2⟩
      let AR : Finset V := ((lastJ m A).powersetCard (m - 1)).attach.image
        fun Z => ⟨Z.val, (Finset.mem_powersetCard.mp Z.property).2⟩
      have hAL_ne : AL.Nonempty := by
        have h1 : (firstJ m A).card = m := firstJ_card (by omega)
        have hcard : ((firstJ m A).powersetCard (m - 1)).card = m := by
          rw [Finset.card_powersetCard, h1, hchoose_m]
        obtain ⟨Z, hZ⟩ := Finset.card_pos.mp (by omega : 0 < ((firstJ m A).powersetCard (m - 1)).card)
        exact ⟨⟨Z, (Finset.mem_powersetCard.mp hZ).2⟩,
          Finset.mem_image.mpr ⟨⟨Z, hZ⟩, Finset.mem_attach _ _, rfl⟩⟩
      obtain ⟨Zstar, hZstar_mem, hZstar_min⟩ :=
        Finset.exists_min_image (AL ∪ AR) (fun Z => (rank (π Z)).val) (hAL_ne.mono Finset.subset_union_left)
      have hAL_AR_disj : Disjoint AL AR := by
        rw [Finset.disjoint_left]
        intro Z h1 h2
        rcases Finset.mem_image.mp h1 with ⟨⟨Z1, hZ1⟩, _, hEq1⟩
        rcases Finset.mem_image.mp h2 with ⟨⟨Z2, hZ2⟩, _, hEq2⟩
        have hZ1_sub : Z1 ⊆ firstJ m A := (Finset.mem_powersetCard.mp hZ1).1
        have hZ2_sub : Z2 ⊆ lastJ m A := (Finset.mem_powersetCard.mp hZ2).1
        have hZ1_ne : Z1.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hZ1).2]; omega)
        obtain ⟨u, hu⟩ := hZ1_ne
        have hu2 : u ∈ Z2 := by
          have : Z1 = Z2 := congrArg Subtype.val (hEq1.trans hEq2.symm)
          rwa [← this]
        exact Finset.disjoint_left.mp (disjoint_firstJ_lastJ (by omega : m + m ≤ A.card))
          (hZ1_sub hu) (hZ2_sub hu2)
      rcases Finset.mem_union.mp hZstar_mem with hLstar | hRstar
      · rcases Finset.mem_image.mp hLstar with ⟨⟨Z0, hZ0⟩, _, hEqZ⟩
        have hZ0_sub : Z0 ⊆ firstJ m A := (Finset.mem_powersetCard.mp hZ0).1
        have hZ0_card : Z0.card = m - 1 := (Finset.mem_powersetCard.mp hZ0).2
        have hdiff_card : (firstJ m A \ Z0).card = 1 := by
          rw [Finset.card_sdiff_of_subset hZ0_sub, firstJ_card (by omega), hZ0_card]; omega
        obtain ⟨x, hx_sdiff⟩ := Finset.card_eq_one.mp hdiff_card
        have hx_in : x ∈ firstJ m A \ Z0 := by rw [hx_sdiff]; exact Finset.mem_singleton_self x
        have hx_f : x ∈ firstJ m A := (Finset.mem_sdiff.mp hx_in).1
        have hxA : x ∈ A := firstJ_subset m A hx_f
        have hZ0_eq : Z0 = (firstJ m A).erase x := by
          ext u
          by_cases hux : u = x
          · subst hux; simp [(Finset.mem_sdiff.mp hx_in).2]
          · simp only [Finset.mem_erase, ne_eq, hux, not_false_eq_true, true_and]
            constructor
            · exact fun h => hZ0_sub h
            · intro huf
              by_contra huZ
              have : u ∈ firstJ m A \ Z0 := Finset.mem_sdiff.mpr ⟨huf, huZ⟩
              rw [hx_sdiff, Finset.mem_singleton] at this
              exact hux this
        have hQcard : (A.erase x).card = k := by rw [Finset.card_erase_of_mem hxA, hA]; omega
        refine ⟨x, hxA, Or.inl ⟨?_, ?_⟩⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hQcard⟩, ?_⟩
          simp only [dif_pos hQcard]
          intro Z hZ hZc
          rw [lastJ_erase_of_mem_firstJ (by omega) hx_f] at hZ
          have hZ_AR : (⟨Z, hZc⟩ : V) ∈ AR :=
            Finset.mem_image.mpr ⟨⟨Z, hZ⟩, Finset.mem_attach _ _, rfl⟩
          have hZ_ne : Zstar ≠ ⟨Z, hZc⟩ := fun heq =>
            Finset.disjoint_left.mp hAL_AR_disj hLstar (heq ▸ hZ_AR)
          have hle := hZstar_min ⟨Z, hZc⟩ (Finset.mem_union_right _ hZ_AR)
          have hlt : rank (π Zstar) < rank (π ⟨Z, hZc⟩) :=
            Fin.lt_def.mpr (lt_of_le_of_ne hle (fun h => hZ_ne (π.injective (rank.injective (Fin.ext h)))))
          have hfirst_eq : (⟨firstJ (m - 1) (A.erase x), firstJ_card (by omega)⟩ : V) = Zstar := by
            apply Subtype.ext
            dsimp only
            rw [firstJ_erase_of_mem_firstJ (by omega) hx_f, ← hZ0_eq]
            exact congrArg Subtype.val hEqZ
          rwa [hfirst_eq]
        · obtain ⟨y, hy_last⟩ := Finset.card_pos.mp (by rw [lastJ_card (S := A) (by omega)]; omega : 0 < (lastJ m A).card)
          exact ⟨y, lastJ_subset m A hy_last, firstJ_lt_lastJ (by omega) hx_f hy_last⟩
      · rcases Finset.mem_image.mp hRstar with ⟨⟨Z0, hZ0⟩, _, hEqZ⟩
        have hZ0_sub : Z0 ⊆ lastJ m A := (Finset.mem_powersetCard.mp hZ0).1
        have hZ0_card : Z0.card = m - 1 := (Finset.mem_powersetCard.mp hZ0).2
        have hdiff_card : (lastJ m A \ Z0).card = 1 := by
          rw [Finset.card_sdiff_of_subset hZ0_sub, lastJ_card (by omega), hZ0_card]; omega
        obtain ⟨x, hx_sdiff⟩ := Finset.card_eq_one.mp hdiff_card
        have hx_in : x ∈ lastJ m A \ Z0 := by rw [hx_sdiff]; exact Finset.mem_singleton_self x
        have hx_l : x ∈ lastJ m A := (Finset.mem_sdiff.mp hx_in).1
        have hxA : x ∈ A := lastJ_subset m A hx_l
        have hZ0_eq : Z0 = (lastJ m A).erase x := by
          ext u
          by_cases hux : u = x
          · subst hux; simp [(Finset.mem_sdiff.mp hx_in).2]
          · simp only [Finset.mem_erase, ne_eq, hux, not_false_eq_true, true_and]
            constructor
            · exact fun h => hZ0_sub h
            · intro hul
              by_contra huZ
              have : u ∈ lastJ m A \ Z0 := Finset.mem_sdiff.mpr ⟨hul, huZ⟩
              rw [hx_sdiff, Finset.mem_singleton] at this
              exact hux this
        have hQcard : (A.erase x).card = k := by rw [Finset.card_erase_of_mem hxA, hA]; omega
        refine ⟨x, hxA, Or.inr ⟨?_, ?_⟩⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hQcard⟩, ?_⟩
          simp only [dif_pos hQcard]
          intro Z hZ hZc
          rw [firstJ_erase_of_mem_lastJ (by omega) hx_l] at hZ
          have hZ_AL : (⟨Z, hZc⟩ : V) ∈ AL :=
            Finset.mem_image.mpr ⟨⟨Z, hZ⟩, Finset.mem_attach _ _, rfl⟩
          have hZ_ne : Zstar ≠ ⟨Z, hZc⟩ := fun heq =>
            Finset.disjoint_right.mp hAL_AR_disj hRstar (heq ▸ hZ_AL)
          have hle := hZstar_min ⟨Z, hZc⟩ (Finset.mem_union_left _ hZ_AL)
          have hlt : rank (π Zstar) < rank (π ⟨Z, hZc⟩) :=
            Fin.lt_def.mpr (lt_of_le_of_ne hle (fun h => hZ_ne (π.injective (rank.injective (Fin.ext h)))))
          have hlast_eq : (⟨lastJ (m - 1) (A.erase x), lastJ_card (by omega)⟩ : V) = Zstar := by
            apply Subtype.ext
            dsimp only
            rw [lastJ_erase_of_mem_lastJ (by omega) hx_l, ← hZ0_eq]
            exact congrArg Subtype.val hEqZ
          rwa [hlast_eq]
        · obtain ⟨y, hy_first⟩ := Finset.card_pos.mp (by rw [firstJ_card (S := A) (by omega)]; omega : 0 < (firstJ m A).card)
          exact ⟨y, firstJ_subset m A hy_first, firstJ_lt_lastJ (by omega) hy_first hx_l⟩
    -- Lemma 13: Double counting over all permutations π : Equiv.Perm V
    have hL_cnt : ∀ Q ∈ P_k,
        (m + 1) * (Finset.univ.filter fun π : Equiv.Perm V => Q ∈ L_of π).card =
          Fintype.card (Equiv.Perm V) := by
      intro Q hQ
      have hQc : Q.card = k := (Finset.mem_powersetCard.mp hQ).2
      let z0 : V := ⟨firstJ (m - 1) Q, firstJ_card (by omega)⟩
      let fR : {Z // Z ∈ (lastJ m Q).powersetCard (m - 1)} → V :=
        fun Z => ⟨Z.val, (Finset.mem_powersetCard.mp Z.property).2⟩
      let SR : Finset V := ((lastJ m Q).powersetCard (m - 1)).attach.image fR
      have hz0_not : z0 ∉ SR := by
        intro h
        rcases Finset.mem_image.mp h with ⟨⟨Z, hZ⟩, _, heq⟩
        have hZsub : Z ⊆ lastJ m Q := (Finset.mem_powersetCard.mp hZ).1
        have hZne : Z.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hZ).2]; omega)
        obtain ⟨u, hu⟩ := hZne
        have hu1 : u ∈ firstJ (m - 1) Q := by
          have : Z = firstJ (m - 1) Q := congrArg Subtype.val heq
          rwa [← this]
        exact Finset.disjoint_left.mp (disjoint_firstJ_lastJ (by omega : (m - 1) + m ≤ Q.card))
          hu1 (hZsub hu)
      have hSR_card : SR.card = m := by
        have hfinj : Function.Injective fR := fun a b h =>
          Subtype.ext (show a.val = b.val from congrArg (fun v : V => v.val) h)
        dsimp only [SR]
        rw [Finset.card_image_of_injective _ hfinj,
          Finset.card_attach, Finset.card_powersetCard, lastJ_card (by omega), hchoose_m]
      let S := insert z0 SR
      have hScard : S.card = m + 1 := by rw [Finset.card_insert_of_notMem hz0_not, hSR_card]
      have hflt_eq : (Finset.univ.filter fun π : Equiv.Perm V => Q ∈ L_of π) =
          (Finset.univ.filter fun π : Equiv.Perm V => ∀ b ∈ S, b ≠ z0 → rank (π z0) < rank (π b)) := by
        ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, L_of, hQ, dif_pos hQc]
        constructor
        · intro h b hb hne
          rcases Finset.mem_insert.mp hb with rfl | hbSR
          · exact absurd rfl hne
          · rcases Finset.mem_image.mp hbSR with ⟨⟨Z, hZ⟩, _, rfl⟩
            exact h Z hZ (Finset.mem_powersetCard.mp hZ).2
        · intro h Z hZ hZc
          have hmem : (⟨Z, hZc⟩ : V) ∈ SR := Finset.mem_image.mpr ⟨⟨Z, hZ⟩, Finset.mem_attach _ _, rfl⟩
          exact h ⟨Z, hZc⟩ (Finset.mem_insert_of_mem hmem) (fun heq => hz0_not (heq ▸ hmem))
      rw [hflt_eq, ← hScard]
      exact perm_min_card_eq rank S (Finset.mem_insert_self z0 SR)
    have hR_cnt : ∀ Q ∈ P_k,
        (m + 1) * (Finset.univ.filter fun π : Equiv.Perm V => Q ∈ R_of π).card =
          Fintype.card (Equiv.Perm V) := by
      intro Q hQ
      have hQc : Q.card = k := (Finset.mem_powersetCard.mp hQ).2
      let z0 : V := ⟨lastJ (m - 1) Q, lastJ_card (by omega)⟩
      let fL : {Z // Z ∈ (firstJ m Q).powersetCard (m - 1)} → V :=
        fun Z => ⟨Z.val, (Finset.mem_powersetCard.mp Z.property).2⟩
      let SL : Finset V := ((firstJ m Q).powersetCard (m - 1)).attach.image fL
      have hz0_not : z0 ∉ SL := by
        intro h
        rcases Finset.mem_image.mp h with ⟨⟨Z, hZ⟩, _, heq⟩
        have hZsub : Z ⊆ firstJ m Q := (Finset.mem_powersetCard.mp hZ).1
        have hZne : Z.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hZ).2]; omega)
        obtain ⟨u, hu⟩ := hZne
        have hu1 : u ∈ lastJ (m - 1) Q := by
          have : Z = lastJ (m - 1) Q := congrArg Subtype.val heq
          rwa [← this]
        exact Finset.disjoint_left.mp (disjoint_firstJ_lastJ (by omega : m + (m - 1) ≤ Q.card))
          (hZsub hu) hu1
      have hSL_card : SL.card = m := by
        have hfinj : Function.Injective fL := fun a b h =>
          Subtype.ext (show a.val = b.val from congrArg (fun v : V => v.val) h)
        dsimp only [SL]
        rw [Finset.card_image_of_injective _ hfinj,
          Finset.card_attach, Finset.card_powersetCard, firstJ_card (by omega), hchoose_m]
      let S := insert z0 SL
      have hScard : S.card = m + 1 := by rw [Finset.card_insert_of_notMem hz0_not, hSL_card]
      have hflt_eq : (Finset.univ.filter fun π : Equiv.Perm V => Q ∈ R_of π) =
          (Finset.univ.filter fun π : Equiv.Perm V => ∀ b ∈ S, b ≠ z0 → rank (π z0) < rank (π b)) := by
        ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, R_of, hQ, dif_pos hQc]
        constructor
        · intro h b hb hne
          rcases Finset.mem_insert.mp hb with rfl | hbSL
          · exact absurd rfl hne
          · rcases Finset.mem_image.mp hbSL with ⟨⟨Z, hZ⟩, _, rfl⟩
            exact h Z hZ (Finset.mem_powersetCard.mp hZ).2
        · intro h Z hZ hZc
          have hmem : (⟨Z, hZc⟩ : V) ∈ SL := Finset.mem_image.mpr ⟨⟨Z, hZ⟩, Finset.mem_attach _ _, rfl⟩
          exact h ⟨Z, hZc⟩ (Finset.mem_insert_of_mem hmem) (fun heq => hz0_not (heq ▸ hmem))
      rw [hflt_eq, ← hScard]
      exact perm_min_card_eq rank S (Finset.mem_insert_self z0 SL)
    have hsumL : (m + 1) * ∑ π : Equiv.Perm V, (L_of π).card =
        Fintype.card (Equiv.Perm V) * Nat.choose n k := by
      have hswap : ∑ π : Equiv.Perm V, (L_of π).card =
          ∑ Q ∈ P_k, (Finset.univ.filter fun π : Equiv.Perm V => Q ∈ L_of π).card := by
        calc ∑ π : Equiv.Perm V, (L_of π).card
            = ∑ π : Equiv.Perm V, ∑ Q ∈ P_k, if Q ∈ L_of π then 1 else 0 := by
              refine Finset.sum_congr rfl fun π _ => ?_
              rw [Finset.sum_boole, Nat.cast_id]
              congr 1; ext Q; simp only [Finset.mem_filter]
              exact ⟨fun h => ⟨(Finset.mem_filter.mp h).1, h⟩, fun h => h.2⟩
          _ = ∑ Q ∈ P_k, ∑ π : Equiv.Perm V, if Q ∈ L_of π then 1 else 0 := Finset.sum_comm
          _ = ∑ Q ∈ P_k, (Finset.univ.filter fun π : Equiv.Perm V => Q ∈ L_of π).card := by
              refine Finset.sum_congr rfl fun Q _ => by simp
      rw [hswap, Finset.mul_sum, Finset.sum_congr rfl hL_cnt, Finset.sum_const, smul_eq_mul,
        mul_comm]
      congr 1
      simp [P_k, Finset.card_powersetCard]
    have hsumR : (m + 1) * ∑ π : Equiv.Perm V, (R_of π).card =
        Fintype.card (Equiv.Perm V) * Nat.choose n k := by
      have hswap : ∑ π : Equiv.Perm V, (R_of π).card =
          ∑ Q ∈ P_k, (Finset.univ.filter fun π : Equiv.Perm V => Q ∈ R_of π).card := by
        calc ∑ π : Equiv.Perm V, (R_of π).card
            = ∑ π : Equiv.Perm V, ∑ Q ∈ P_k, if Q ∈ R_of π then 1 else 0 := by
              refine Finset.sum_congr rfl fun π _ => ?_
              rw [Finset.sum_boole, Nat.cast_id]
              congr 1; ext Q; simp only [Finset.mem_filter]
              exact ⟨fun h => ⟨(Finset.mem_filter.mp h).1, h⟩, fun h => h.2⟩
          _ = ∑ Q ∈ P_k, ∑ π : Equiv.Perm V, if Q ∈ R_of π then 1 else 0 := Finset.sum_comm
          _ = ∑ Q ∈ P_k, (Finset.univ.filter fun π : Equiv.Perm V => Q ∈ R_of π).card := by
              refine Finset.sum_congr rfl fun Q _ => by simp
      rw [hswap, Finset.mul_sum, Finset.sum_congr rfl hR_cnt, Finset.sum_const, smul_eq_mul,
        mul_comm]
      congr 1
      simp [P_k, Finset.card_powersetCard]
    have hex_pi : ∃ π : Equiv.Perm V, (m + 1) * ((L_of π).card + (R_of π).card) ≤ 2 * Nat.choose n k := by
      by_contra hall
      push Not at hall
      have hlt : ∑ _π : Equiv.Perm V, (2 * Nat.choose n k) <
          ∑ π : Equiv.Perm V, (m + 1) * ((L_of π).card + (R_of π).card) := by
        apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨1⟩)
        intro π _; exact hall π
      have hrhs : ∑ π : Equiv.Perm V, (m + 1) * ((L_of π).card + (R_of π).card) =
          Fintype.card (Equiv.Perm V) * (2 * Nat.choose n k) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add, hsumL, hsumR]; ring
      rw [hrhs, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨π, hπ⟩ := hex_pi
    have htle : turanLR n k ≤ (L_of π).card + (R_of π).card :=
      Nat.sInf_le ⟨L_of π, R_of π, hcov π, rfl⟩
    have hm_eq : 1 + (k + 1) / 2 = m + 1 := by omega
    rw [hm_eq]
    exact le_trans (Nat.mul_le_mul_left (m + 1) htle) hπ

/-! ### Section 4: Ziegler's Acyclicity Theorem & `Fin.rev` Duality -/

def packetEdge {n : ℕ} (W : Finset (Finset (Fin n))) (r : ℕ) (U V : Finset (Fin n)) : Prop :=
  U.card = r ∧ V.card = r ∧
  ∃ H : Finset (Fin n), H.card = r + 1 ∧ ∃ i ∈ H, ∃ j ∈ H, i < j ∧
    ((H ∈ W ∧ U = H.erase j ∧ V = H.erase i) ∨
     (H ∉ W ∧ U = H.erase i ∧ V = H.erase j))

lemma transGen_exists_first {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.TransGen r a b) : ∃ c, r a c := by
  induction h with
  | single h => exact ⟨_, h⟩
  | tail _ _ ih => exact ih

lemma packetEdge_acyclic : ∀ (n r : ℕ) (W : Finset (Finset (Fin n))),
    IsConsistent n r W → ∀ U, ¬ Relation.TransGen (packetEdge W r) U U := by
  intro n
  induction n with
  | zero =>
    intro r W _ U hcyc
    rcases transGen_exists_first hcyc with ⟨_, _, _, H, _, i, _, _⟩
    exact Fin.elim0 i
  | succ n ih =>
    intro r W hW U hcyc
    cases r with
    | zero =>
      rcases transGen_exists_first hcyc with ⟨_, _, _, H, hH, i, hi, j, hj, hij, _⟩
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hH
      rw [ha, Finset.mem_singleton] at hi hj
      subst hi; subst hj; exact lt_irrefl _ hij
    | succ r' =>
      let x : Fin (n + 1) := Fin.last n
      let emb : Fin n ↪ Fin (n + 1) := Fin.castSuccEmb
      let toPrev : Finset (Fin (n + 1)) → Finset (Fin n) := fun S => S.preimage emb (by
        intro a _ b _ h; exact emb.injective h)
      have hmem_toPrev_iff : ∀ (S : Finset (Fin (n + 1))) (a : Fin n),
          a ∈ toPrev S ↔ emb a ∈ S := fun _ _ => Finset.mem_preimage
      have hmap_emb' : ∀ S : Finset (Fin n), toPrev (S.map emb) = S := by
        intro S; ext a; rw [hmem_toPrev_iff, Finset.mem_map]
        exact ⟨fun ⟨b, hb, h⟩ => emb.injective h ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩
      have hmem_toPrev : ∀ S : Finset (Fin (n + 1)), x ∉ S → (toPrev S).map emb = S := by
        intro S hxS
        ext a
        rw [Finset.mem_map]
        constructor
        · rintro ⟨b, hb, rfl⟩; exact (hmem_toPrev_iff S b).mp hb
        · intro haS
          have hne : a ≠ x := fun h => hxS (h ▸ haS)
          refine ⟨a.castPred hne, (hmem_toPrev_iff S _).mpr ?_, Fin.castSucc_castPred a hne⟩
          simpa [emb] using haS
      have hcard_toPrev : ∀ S : Finset (Fin (n + 1)), x ∉ S → (toPrev S).card = S.card := by
        intro S hxS
        have := congrArg Finset.card (hmem_toPrev S hxS)
        rwa [Finset.card_map] at this
      have herase_map : ∀ (S : Finset (Fin n)) (a : Fin n),
          (S.erase a).map emb = (S.map emb).erase (emb a) := by
        intro S a; ext b
        simp only [Finset.mem_map, Finset.mem_erase]
        constructor
        · rintro ⟨c, ⟨hca, hcS⟩, rfl⟩
          exact ⟨fun h => hca (emb.injective h), ⟨c, hcS, rfl⟩⟩
        · rintro ⟨hba, ⟨c, hcS, rfl⟩⟩
          exact ⟨c, ⟨fun h => hba (congrArg emb h), hcS⟩, rfl⟩
      let W0 : Finset (Finset (Fin n)) := (W.filter (fun H => x ∉ H)).image toPrev
      let W1 : Finset (Finset (Fin n)) := (W.filter (fun H => x ∈ H)).image (fun H => toPrev (H.erase x))
      have hmem_W0 : ∀ H' : Finset (Fin n), H' ∈ W0 ↔ H'.map emb ∈ W := by
        intro H'
        simp only [W0, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨H, ⟨hHW, hxH⟩, rfl⟩
          rwa [hmem_toPrev H hxH]
        · intro h
          refine ⟨H'.map emb, ⟨h, ?_⟩, hmap_emb' H'⟩
          intro hx; rcases Finset.mem_map.mp hx with ⟨a, _, ha⟩
          exact Fin.castSucc_ne_last a ha
      have hmem_W1 : ∀ H' : Finset (Fin n), H' ∈ W1 ↔ insert x (H'.map emb) ∈ W := by
        intro H'
        simp only [W1, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨H, ⟨hHW, hxH⟩, rfl⟩
          have h1 : (toPrev (H.erase x)).map emb = H.erase x := hmem_toPrev _ (Finset.notMem_erase x H)
          rw [h1, Finset.insert_erase hxH]
          exact hHW
        · intro h
          have hxnot : x ∉ H'.map emb := by
            intro hx; rcases Finset.mem_map.mp hx with ⟨a, _, ha⟩
            exact Fin.castSucc_ne_last a ha
          refine ⟨insert x (H'.map emb), ⟨h, Finset.mem_insert_self x _⟩, ?_⟩
          rw [Finset.erase_insert hxnot, hmap_emb']
      have hW0_cons : IsConsistent n (r' + 1) W0 := by
        refine ⟨?_, ?_⟩
        · intro H' hH'
          have h := hW.1 (H'.map emb) ((hmem_W0 H').mp hH')
          rwa [Finset.card_map] at h
        · intro M' hM'
          have hM : (M'.map emb).card = (r' + 1) + 2 := by rw [Finset.card_map]; exact hM'
          rcases hW.2 (M'.map emb) hM with h1 | h2
          · left; intro i hi j hj hij hmi
            rw [hmem_W0, herase_map] at hmi ⊢
            exact h1 (emb i) (Finset.mem_map_of_mem emb hi) (emb j) (Finset.mem_map_of_mem emb hj)
              (Fin.castSucc_lt_castSucc_iff.mpr hij) hmi
          · right; intro i hi j hj hij hmj
            rw [hmem_W0, herase_map] at hmj ⊢
            exact h2 (emb i) (Finset.mem_map_of_mem emb hi) (emb j) (Finset.mem_map_of_mem emb hj)
              (Fin.castSucc_lt_castSucc_iff.mpr hij) hmj
      have hW1_cons : IsConsistent n r' W1 := by
        refine ⟨?_, ?_⟩
        · intro H' hH'
          have h := hW.1 (insert x (H'.map emb)) ((hmem_W1 H').mp hH')
          have hxnot : x ∉ H'.map emb := by
            intro hx; rcases Finset.mem_map.mp hx with ⟨a, _, ha⟩
            exact Fin.castSucc_ne_last a ha
          rw [Finset.card_insert_of_notMem hxnot, Finset.card_map] at h
          omega
        · intro M' hM'
          have hxnot : x ∉ M'.map emb := by
            intro hx; rcases Finset.mem_map.mp hx with ⟨a, _, ha⟩
            exact Fin.castSucc_ne_last a ha
          have hM : (insert x (M'.map emb)).card = (r' + 1) + 2 := by
            rw [Finset.card_insert_of_notMem hxnot, Finset.card_map, hM']
          have herase_ins : ∀ a : Fin n,
              (insert x (M'.map emb)).erase (emb a) = insert x ((M'.erase a).map emb) := by
            intro a
            rw [herase_map]
            ext b; simp only [Finset.mem_erase, Finset.mem_insert]
            have hne : x ≠ emb a := (Fin.castSucc_ne_last a).symm
            by_cases hbx : b = x <;> by_cases hba : b = emb a <;> simp [hbx, hba, hne, hne.symm]
          rcases hW.2 (insert x (M'.map emb)) hM with h1 | h2
          · left; intro i hi j hj hij hmi
            rw [hmem_W1, ← herase_ins] at hmi ⊢
            exact h1 (emb i) (Finset.mem_insert_of_mem (Finset.mem_map_of_mem emb hi))
              (emb j) (Finset.mem_insert_of_mem (Finset.mem_map_of_mem emb hj))
              (Fin.castSucc_lt_castSucc_iff.mpr hij) hmi
          · right; intro i hi j hj hij hmj
            rw [hmem_W1, ← herase_ins] at hmj ⊢
            exact h2 (emb i) (Finset.mem_insert_of_mem (Finset.mem_map_of_mem emb hi))
              (emb j) (Finset.mem_insert_of_mem (Finset.mem_map_of_mem emb hj))
              (Fin.castSucc_lt_castSucc_iff.mpr hij) hmj
      let tier : Finset (Fin (n + 1)) → ℕ := fun F =>
        if x ∈ F then 1 else if insert x F ∈ W then 0 else 2
      have htier_mono : ∀ A B, packetEdge W (r' + 1) A B → tier A ≤ tier B := by
        intro A B ⟨hAc, hBc, H, hHc, i, hiH, j, hjH, hij, hdir⟩
        have hxi_lt : ∀ a : Fin (n + 1), a ≠ x → a < x := fun a hne =>
          lt_of_le_of_ne (Fin.le_last a) hne
        by_cases hxH : x ∈ H
        · by_cases hjx : j = x
          · subst hjx
            have hix : i ≠ x := ne_of_lt hij
            have hxe : x ∉ H.erase x := Finset.notMem_erase x H
            have hxi : x ∈ H.erase i := Finset.mem_erase.mpr ⟨Ne.symm hix, hxH⟩
            have hins : insert x (H.erase x) = H := Finset.insert_erase hxH
            rcases hdir with ⟨hHW, rfl, rfl⟩ | ⟨hHnW, rfl, rfl⟩
            · simp only [tier, hxe, ↓reduceIte, hins, hHW, hxi]; omega
            · simp only [tier, hxi, ↓reduceIte, hxe, hins, hHnW]; omega
          · have hix : i ≠ x := fun h => by
              subst h; exact not_lt_of_ge (Fin.le_last j) hij
            have h1 : x ∈ H.erase i := Finset.mem_erase.mpr ⟨Ne.symm hix, hxH⟩
            have h2 : x ∈ H.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjx, hxH⟩
            rcases hdir with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> simp [tier, h1, h2]
        · have hxA : x ∉ A := by
            rcases hdir with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> exact fun h => hxH (Finset.mem_of_mem_erase h)
          have hxB : x ∉ B := by
            rcases hdir with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact fun h => hxH (Finset.mem_of_mem_erase h)
          have hKcard : (insert x H).card = (r' + 1) + 2 := by
            rw [Finset.card_insert_of_notMem hxH, hHc]
          have hKer : ∀ a ∈ H, (insert x H).erase a = insert x (H.erase a) := by
            intro a ha
            have hne : x ≠ a := fun h => hxH (h ▸ ha)
            ext b; simp only [Finset.mem_erase, Finset.mem_insert]
            by_cases hbx : b = x <;> by_cases hba : b = a <;> simp [hbx, hba, hne, hne.symm]
          have himp : insert x B ∈ W → insert x A ∈ W := by
            intro hBW
            rcases hdir with ⟨hHW, rfl, rfl⟩ | ⟨hHnW, rfl, rfl⟩
            · rcases hW.2 (insert x H) hKcard with h1 | h2
              · rw [← hKer j hjH]
                rw [← hKer i hiH] at hBW
                exact h1 i (Finset.mem_insert_of_mem hiH) j (Finset.mem_insert_of_mem hjH) hij hBW
              · rw [← hKer j hjH]
                have hjx : j < x := hxi_lt j (fun h => hxH (h ▸ hjH))
                have hKx : (insert x H).erase x = H := Finset.erase_insert hxH
                have hKxW : (insert x H).erase x ∈ W := by rwa [hKx]
                exact h2 j (Finset.mem_insert_of_mem hjH) x (Finset.mem_insert_self x H) hjx hKxW
            · rcases hW.2 (insert x H) hKcard with h1 | h2
              · exfalso
                have hjx : j < x := hxi_lt j (fun h => hxH (h ▸ hjH))
                have hKx : (insert x H).erase x = H := Finset.erase_insert hxH
                rw [← hKer j hjH] at hBW
                have hKxW := h1 j (Finset.mem_insert_of_mem hjH) x (Finset.mem_insert_self x H) hjx hBW
                rw [hKx] at hKxW
                exact hHnW hKxW
              · rw [← hKer i hiH]
                rw [← hKer j hjH] at hBW
                exact h2 i (Finset.mem_insert_of_mem hiH) j (Finset.mem_insert_of_mem hjH) hij hBW
          simp only [tier, hxA, hxB, ↓reduceIte]
          by_cases hBW : insert x B ∈ W
          · simp [hBW, himp hBW]
          · by_cases hAW : insert x A ∈ W <;> simp [hBW, hAW]
      have htier_trans : ∀ A B, Relation.TransGen (packetEdge W (r' + 1)) A B → tier A ≤ tier B := by
        intro A B h
        induction h with
        | single hab => exact htier_mono _ _ hab
        | tail _ hbc ih => exact le_trans ih (htier_mono _ _ hbc)
      have hproj_step : ∀ A B, packetEdge W (r' + 1) A B →
          tier A = tier U → tier B = tier U →
          (if x ∈ U then
            packetEdge W1 r' (toPrev (A.erase x)) (toPrev (B.erase x))
          else
            packetEdge W0 (r' + 1) (toPrev A) (toPrev B)) := by
        intro A B hAB hA hB
        rcases hAB with ⟨hAc, hBc, H, hHc, i, hiH, j, hjH, hij, hdir⟩
        split_ifs with hxU
        · have hxA : x ∈ A := by
            by_contra h; simp only [tier, hxU, h, ↓reduceIte] at hA
            split_ifs at hA; all_goals omega
          have hxB : x ∈ B := by
            by_contra h; simp only [tier, hxU, h, ↓reduceIte] at hB
            split_ifs at hB; all_goals omega
          have hxH : x ∈ H := by
            rcases hdir with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> exact Finset.mem_of_mem_erase hxA
          have hix : i ≠ x := by
            intro h; subst h
            rcases hdir with ⟨_, _, rfl⟩ | ⟨_, rfl, _⟩
            · exact (Finset.mem_erase.mp hxB).1 rfl
            · exact (Finset.mem_erase.mp hxA).1 rfl
          have hjx : j ≠ x := by
            intro h; subst h
            rcases hdir with ⟨_, rfl, _⟩ | ⟨_, _, rfl⟩
            · exact (Finset.mem_erase.mp hxA).1 rfl
            · exact (Finset.mem_erase.mp hxB).1 rfl
          let i' : Fin n := i.castPred hix
          let j' : Fin n := j.castPred hjx
          let H' : Finset (Fin n) := toPrev (H.erase x)
          have hi'j' : i' < j' := by
            rw [← Fin.castSucc_lt_castSucc_iff]
            simpa [i', j'] using hij
          have hH'map : H'.map emb = H.erase x := hmem_toPrev _ (Finset.notMem_erase x H)
          have hH'card : H'.card = r' + 1 := by
            have := congrArg Finset.card hH'map
            rw [Finset.card_map, Finset.card_erase_of_mem hxH, hHc] at this; omega
          have hi'H' : i' ∈ H' := by
            rw [hmem_toPrev_iff, Finset.mem_erase]
            exact ⟨by simpa [emb, i'] using hix, by simpa [emb, i'] using hiH⟩
          have hj'H' : j' ∈ H' := by
            rw [hmem_toPrev_iff, Finset.mem_erase]
            exact ⟨by simpa [emb, j'] using hjx, by simpa [emb, j'] using hjH⟩
          have her_eq : ∀ a : Fin (n + 1), ∀ ha : a ≠ x,
              toPrev ((H.erase a).erase x) = H'.erase (a.castPred ha) := by
            intro a ha
            ext c
            rw [hmem_toPrev_iff, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase,
              hmem_toPrev_iff, Finset.mem_erase]
            constructor
            · rintro ⟨hcx, hca, hcH⟩
              exact ⟨fun h => hca (by rw [h]; exact Fin.castSucc_castPred a ha), hcx, hcH⟩
            · rintro ⟨hcne, hcx, hcH⟩
              refine ⟨hcx, fun h => hcne ?_, hcH⟩
              exact Fin.castSucc_injective n (by rw [Fin.castSucc_castPred]; exact h)
          refine ⟨?_, ?_, H', hH'card, i', hi'H', j', hj'H', hi'j', ?_⟩
          · rw [hcard_toPrev _ (Finset.notMem_erase x A), Finset.card_erase_of_mem hxA, hAc]; omega
          · rw [hcard_toPrev _ (Finset.notMem_erase x B), Finset.card_erase_of_mem hxB, hBc]; omega
          · rcases hdir with ⟨hHW, rfl, rfl⟩ | ⟨hHnW, rfl, rfl⟩
            · left
              refine ⟨(hmem_W1 H').mpr (by rw [hH'map, Finset.insert_erase hxH]; exact hHW),
                her_eq j hjx, her_eq i hix⟩
            · right
              refine ⟨fun h => hHnW (by
                have := (hmem_W1 H').mp h; rwa [hH'map, Finset.insert_erase hxH] at this),
                her_eq i hix, her_eq j hjx⟩
        · have hxA : x ∉ A := by
            intro h; simp only [tier, hxU, h, ↓reduceIte] at hA
            split_ifs at hA; all_goals omega
          have hxB : x ∉ B := by
            intro h; simp only [tier, hxU, h, ↓reduceIte] at hB
            split_ifs at hB; all_goals omega
          have hxH : x ∉ H := by
            intro hxH
            have h1 : x = i ∨ x = j := by
              rcases hdir with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
              · by_contra h; push Not at h
                exact hxA (Finset.mem_erase.mpr ⟨h.2, hxH⟩)
              · by_contra h; push Not at h
                exact hxA (Finset.mem_erase.mpr ⟨h.1, hxH⟩)
            rcases h1 with rfl | rfl
            · exact not_lt_of_ge (Fin.le_last j) hij
            · rcases hdir with ⟨_, _, rfl⟩ | ⟨_, rfl, _⟩
              · exact hxB (Finset.mem_erase.mpr ⟨ne_of_gt hij, hxH⟩)
              · exact hxA (Finset.mem_erase.mpr ⟨ne_of_gt hij, hxH⟩)
          have hix : i ≠ x := fun h => hxH (h ▸ hiH)
          have hjx : j ≠ x := fun h => hxH (h ▸ hjH)
          let i' : Fin n := i.castPred hix
          let j' : Fin n := j.castPred hjx
          let H' : Finset (Fin n) := toPrev H
          have hi'j' : i' < j' := by
            rw [← Fin.castSucc_lt_castSucc_iff]; simpa [i', j'] using hij
          have hH'map : H'.map emb = H := hmem_toPrev H hxH
          have hH'card : H'.card = (r' + 1) + 1 := by rw [hcard_toPrev H hxH, hHc]
          have hi'H' : i' ∈ H' := by rw [hmem_toPrev_iff]; simpa [emb, i'] using hiH
          have hj'H' : j' ∈ H' := by rw [hmem_toPrev_iff]; simpa [emb, j'] using hjH
          have her_eq : ∀ a : Fin (n + 1), ∀ ha : a ≠ x,
              toPrev (H.erase a) = H'.erase (a.castPred ha) := by
            intro a ha; ext c
            rw [hmem_toPrev_iff, Finset.mem_erase, Finset.mem_erase, hmem_toPrev_iff]
            constructor
            · rintro ⟨hca, hcH⟩
              exact ⟨fun h => hca (by rw [h]; exact Fin.castSucc_castPred a ha), hcH⟩
            · rintro ⟨hcne, hcH⟩
              exact ⟨fun h => hcne (Fin.castSucc_injective n (by rw [Fin.castSucc_castPred]; exact h)), hcH⟩
          refine ⟨hcard_toPrev A hxA ▸ hAc, hcard_toPrev B hxB ▸ hBc,
            H', hH'card, i', hi'H', j', hj'H', hi'j', ?_⟩
          rcases hdir with ⟨hHW, rfl, rfl⟩ | ⟨hHnW, rfl, rfl⟩
          · left
            exact ⟨(hmem_W0 H').mpr (by rw [hH'map]; exact hHW), her_eq j hjx, her_eq i hix⟩
          · right
            exact ⟨fun h => hHnW (by rw [← hH'map]; exact (hmem_W0 H').mp h),
              her_eq i hix, her_eq j hjx⟩
      have hproj_in_tier : ∀ A B, Relation.TransGen (packetEdge W (r' + 1)) A B →
          tier A = tier U → tier B = tier U →
          (∀ C, Relation.TransGen (packetEdge W (r' + 1)) A C →
            Relation.TransGen (packetEdge W (r' + 1)) C B → tier C = tier U) →
          (if x ∈ U then
            Relation.TransGen (packetEdge W1 r') (toPrev (A.erase x)) (toPrev (B.erase x))
          else
            Relation.TransGen (packetEdge W0 (r' + 1)) (toPrev A) (toPrev B)) := by
        intro A B hAB
        induction hAB with
        | @single B hAB =>
          intro hA hB _
          have hstep := hproj_step A B hAB hA hB
          split_ifs at hstep ⊢ <;> exact Relation.TransGen.single hstep
        | @tail b c hab hbc ih_ab =>
          intro hA hC hmid
          have hB : tier b = tier U := hmid b hab (Relation.TransGen.single hbc)
          have h1 := ih_ab hA hB (fun z haz hzb => hmid z haz (Relation.TransGen.tail hzb hbc))
          have h2 := hproj_step b c hbc hB hC
          split_ifs at h1 h2 ⊢ <;> exact Relation.TransGen.tail h1 h2
      have hmidU : ∀ C, Relation.TransGen (packetEdge W (r' + 1)) U C →
          Relation.TransGen (packetEdge W (r' + 1)) C U → tier C = tier U := fun C h1 h2 =>
        le_antisymm (htier_trans C U h2) (htier_trans U C h1)
      have hres := hproj_in_tier U U hcyc rfl rfl hmidU
      split_ifs at hres with hxU
      · exact ih r' W1 hW1_cons (toPrev (U.erase x)) hres
      · exact ih (r' + 1) W0 hW0_cons (toPrev U) hres

lemma flipOrder_of_consistent_orientation {n k : ℕ}
    (W : Finset (Finset (Fin n))) (hW : IsConsistent n (k + 1) W)
    (X Y : Consistent n k) (hXY : X.val ⊆ Y.val)
    (hX : ∀ a b, packetEdge W (k + 1) a b → b ∈ X.val → a ∈ X.val)
    (hY : ∀ a b, packetEdge W (k + 1) a b → b ∈ Y.val → a ∈ Y.val) :
    flipOrder X Y := by
  have hpath := topo_sort_downset_path (packetEdge W (k + 1)) (packetEdge_acyclic n (k + 1) W hW)
    X.val Y.val hXY hX hY
  have hcons : ∀ S : Finset (Finset (Fin n)), S ⊆ Y.val →
      (∀ a b, packetEdge W (k + 1) a b → b ∈ S → a ∈ S) → IsConsistent n k S := by
    intro S hSY hS
    refine ⟨fun A hA => Y.property.1 A (hSY hA), fun M hM => ?_⟩
    by_cases hMW : M ∈ W
    · left; intro i hi j hj hij hmi
      refine hS (M.erase j) (M.erase i) ?_ hmi
      refine ⟨by rw [Finset.card_erase_of_mem hj, hM]; omega,
        by rw [Finset.card_erase_of_mem hi, hM]; omega,
        M, hM, i, hi, j, hj, hij, Or.inl ⟨hMW, rfl, rfl⟩⟩
    · right; intro i hi j hj hij hmj
      refine hS (M.erase i) (M.erase j) ?_ hmj
      refine ⟨by rw [Finset.card_erase_of_mem hi, hM]; omega,
        by rw [Finset.card_erase_of_mem hj, hM]; omega,
        M, hM, i, hi, j, hj, hij, Or.inr ⟨hMW, rfl, rfl⟩⟩
  -- Lift the path of down-sets (all subsets of Y.val) to `flipOrder`
  suffices h : ∀ (A B : {S : Finset (Finset (Fin n)) // ∀ a b, packetEdge W (k + 1) a b → b ∈ S → a ∈ S}),
      Relation.ReflTransGen
        (fun P Q : {S : Finset (Finset (Fin n)) // ∀ a b, packetEdge W (k + 1) a b → b ∈ S → a ∈ S} =>
          ∃ t, t ∉ P.val ∧ Q.val = insert t P.val) A B →
      B.val ⊆ Y.val →
      ∀ (hAc : IsConsistent n k A.val) (hBc : IsConsistent n k B.val),
        flipOrder ⟨A.val, hAc⟩ ⟨B.val, hBc⟩ from
    h ⟨X.val, hX⟩ ⟨Y.val, hY⟩ hpath (Finset.Subset.refl _) X.property Y.property
  intro A B hp
  induction hp with
  | refl =>
    intro _ hAc hBc
    have : (⟨A.val, hAc⟩ : Consistent n k) = ⟨A.val, hBc⟩ := rfl
    rw [this]
    exact Relation.ReflTransGen.refl
  | @tail B C _ hBC ih =>
    intro hCY hAc hCc
    rcases hBC with ⟨t, htB, hEq⟩
    have hBY : B.val ⊆ Y.val := fun z hz => hCY (hEq ▸ Finset.mem_insert_of_mem hz)
    have hBc : IsConsistent n k B.val := hcons B.val hBY B.property
    exact Relation.ReflTransGen.tail (ih hBY hAc hBc) ⟨t, htB, hEq⟩

/-! ### `Fin.rev` Order-Reversing Duality for Consistency and Flip Order -/

def revSet {n : ℕ} (A : Finset (Fin n)) : Finset (Fin n) :=
  A.image Fin.rev

def revFamily {n : ℕ} (X : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  X.image revSet

lemma revSet_invol {n : ℕ} (A : Finset (Fin n)) : revSet (revSet A) = A := by
  ext x; simp only [revSet, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
  · intro hx; exact ⟨Fin.rev x, ⟨x, hx, rfl⟩, Fin.rev_rev x⟩

lemma revSet_injective {n : ℕ} : Function.Injective (@revSet n) :=
  Function.LeftInverse.injective revSet_invol

lemma revFamily_invol {n : ℕ} (X : Finset (Finset (Fin n))) : revFamily (revFamily X) = X := by
  ext A; simp only [revFamily, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩; rwa [revSet_invol]
  · intro hA; exact ⟨revSet A, ⟨A, hA, rfl⟩, revSet_invol A⟩

lemma revSet_card {n : ℕ} (A : Finset (Fin n)) : (revSet A).card = A.card :=
  Finset.card_image_of_injective A Fin.rev_injective

lemma revSet_erase {n : ℕ} (A : Finset (Fin n)) (a : Fin n) :
    revSet (A.erase a) = (revSet A).erase (Fin.rev a) := by
  ext x; simp only [revSet, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨y, ⟨hya, hyA⟩, rfl⟩
    exact ⟨fun h => hya (Fin.rev_injective h), ⟨y, hyA, rfl⟩⟩
  · rintro ⟨hxa, ⟨y, hyA, rfl⟩⟩
    exact ⟨y, ⟨fun h => hxa (congrArg Fin.rev h), hyA⟩, rfl⟩

lemma isConsistent_revFamily {n k : ℕ} {X : Finset (Finset (Fin n))}
    (hX : IsConsistent n k X) : IsConsistent n k (revFamily X) := by
  refine ⟨?_, ?_⟩
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨B, hBX, rfl⟩
    rw [revSet_card]; exact hX.1 B hBX
  · intro M hM
    have hMr : (revSet M).card = k + 2 := by rw [revSet_card]; exact hM
    have hmem : ∀ a ∈ M, M.erase a ∈ revFamily X ↔ (revSet M).erase (Fin.rev a) ∈ X := by
      intro a _
      simp only [revFamily, Finset.mem_image]
      constructor
      · rintro ⟨B, hBX, hEq⟩
        have h1 : revSet B = M.erase a := hEq
        have h2 : B = revSet (M.erase a) := by rw [← h1, revSet_invol]
        rwa [← revSet_erase, ← h2]
      · intro h
        exact ⟨(revSet M).erase (Fin.rev a), h, by
          rw [← revSet_erase, revSet_invol]⟩
    rcases hX.2 (revSet M) hMr with h1 | h2
    · right; intro i hi j hj hij hmj
      rw [hmem i hi]
      rw [hmem j hj] at hmj
      exact h1 (Fin.rev j) (Finset.mem_image_of_mem _ hj) (Fin.rev i) (Finset.mem_image_of_mem _ hi)
        (Fin.rev_lt_rev.mpr hij) hmj
    · left; intro i hi j hj hij hmi
      rw [hmem j hj]
      rw [hmem i hi] at hmi
      exact h2 (Fin.rev j) (Finset.mem_image_of_mem _ hj) (Fin.rev i) (Finset.mem_image_of_mem _ hi)
        (Fin.rev_lt_rev.mpr hij) hmi

def revConsistent {n k : ℕ} (X : Consistent n k) : Consistent n k :=
  ⟨revFamily X.val, isConsistent_revFamily X.property⟩

lemma revConsistent_invol {n k : ℕ} (X : Consistent n k) :
    revConsistent (revConsistent X) = X :=
  Subtype.ext (revFamily_invol X.val)

lemma flipOrder_revConsistent {n k : ℕ} {X Y : Consistent n k}
    (h : flipOrder X Y) : flipOrder (revConsistent X) (revConsistent Y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail B C _ hBC ih =>
    rcases hBC with ⟨T, hTB, hEq⟩
    refine Relation.ReflTransGen.tail ih ⟨revSet T, ?_, ?_⟩
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨U, hUB, hU⟩
      exact hTB (revSet_injective hU ▸ hUB)
    · show revFamily C.val = insert (revSet T) (revFamily B.val)
      rw [hEq, revFamily, Finset.image_insert]; rfl

/-! ### Section 5A: Coordinatewise Order `coordLe` and Closed-Form Left/Right Trails -/

def coordLe {n : ℕ} (F G : Finset (Fin n)) : Prop :=
  F.card = G.card ∧ ∀ t : Fin n, (G.filter (· ≤ t)).card ≤ (F.filter (· ≤ t)).card

lemma coordLe_refl {n : ℕ} (F : Finset (Fin n)) : coordLe F F :=
  ⟨rfl, fun _ => le_rfl⟩

lemma coordLe_trans {n : ℕ} {F G H : Finset (Fin n)}
    (h1 : coordLe F G) (h2 : coordLe G H) : coordLe F H :=
  ⟨h1.1.trans h2.1, fun t => le_trans (h2.2 t) (h1.2 t)⟩

lemma filter_lt_eq_filter_le_pred {n : ℕ} (F : Finset (Fin n)) (x : Fin n) :
    (F.filter (· < x)).card =
      if h : 0 < x.val then (F.filter (· ≤ ⟨x.val - 1, by omega⟩)).card else 0 := by
  split_ifs with h
  · congr 1; ext y; simp only [Finset.mem_filter, Fin.lt_def, Fin.le_def]
    refine and_congr_right fun _ => ?_; omega
  · have hx0 : x.val = 0 := by omega
    have hemp : F.filter (· < x) = ∅ := by
      ext y; simp only [Finset.mem_filter, Fin.lt_def, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.card_empty]

lemma filter_le_eq_filter_lt_add {n : ℕ} (F : Finset (Fin n)) (x : Fin n) :
    (F.filter (· ≤ x)).card = (F.filter (· < x)).card + if x ∈ F then 1 else 0 := by
  by_cases hx : x ∈ F
  · have hEq : F.filter (· ≤ x) = insert x (F.filter (· < x)) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hyF, hyx⟩
        rcases eq_or_lt_of_le hyx with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hyF, hlt⟩
      · rintro (rfl | ⟨hyF, hlt⟩)
        · exact ⟨hx, le_rfl⟩
        · exact ⟨hyF, le_of_lt hlt⟩
    rw [hEq, Finset.card_insert_of_notMem (by simp [Finset.mem_filter]), if_pos hx]
  · have hEq : F.filter (· ≤ x) = F.filter (· < x) := by
      ext y; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hyF, hyx⟩
        exact ⟨hyF, lt_of_le_of_ne hyx (fun h => hx (h ▸ hyF))⟩
      · rintro ⟨hyF, hlt⟩; exact ⟨hyF, le_of_lt hlt⟩
    rw [hEq, if_neg hx, add_zero]

lemma coordLe_antisymm {n : ℕ} {F G : Finset (Fin n)}
    (h1 : coordLe F G) (h2 : coordLe G F) : F = G := by
  have heq : ∀ t : Fin n, (F.filter (· ≤ t)).card = (G.filter (· ≤ t)).card :=
    fun t => le_antisymm (h2.2 t) (h1.2 t)
  ext x
  have hlt : (F.filter (· < x)).card = (G.filter (· < x)).card := by
    rw [filter_lt_eq_filter_le_pred, filter_lt_eq_filter_le_pred]
    split_ifs
    · exact heq _
    · rfl
  have h1' := filter_le_eq_filter_lt_add F x
  have h2' := filter_le_eq_filter_lt_add G x
  rw [heq x, hlt] at h1'
  by_cases hxF : x ∈ F <;> by_cases hxG : x ∈ G <;> simp [hxF, hxG] at h1' h2' ⊢ <;> omega

lemma coordLe_erase_of_lt {n : ℕ} {M : Finset (Fin n)} {i j : Fin n}
    (hi : i ∈ M) (hj : j ∈ M) (hij : i < j) :
    coordLe (M.erase j) (M.erase i) := by
  refine ⟨by rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi], fun t => ?_⟩
  have hcard_er : ∀ a ∈ M, ((M.erase a).filter (· ≤ t)).card =
      (M.filter (· ≤ t)).card - if a ≤ t then 1 else 0 := by
    intro a ha
    have hEq : (M.erase a).filter (· ≤ t) = (M.filter (· ≤ t)).erase a := by
      ext z; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    rw [hEq]
    by_cases hat : a ≤ t
    · rw [if_pos hat, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ha, hat⟩)]
    · rw [if_neg hat, Nat.sub_zero, Finset.erase_eq_of_notMem (by simp [Finset.mem_filter, hat])]
  rw [hcard_er i hi, hcard_er j hj]
  by_cases hjt : j ≤ t
  · have hit : i ≤ t := le_trans (le_of_lt hij) hjt
    simp [hit, hjt]
  · by_cases hit : i ≤ t <;> simp [hit, hjt]

lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

lemma filter_rev_le_card {n : ℕ} (S : Finset (Fin n)) (t : Fin n) :
    ((revSet S).filter (· ≤ t)).card = S.card - (S.filter (· < Fin.rev t)).card := by
  have hbij : ((revSet S).filter (· ≤ t)).card = (S.filter (fun y => Fin.rev t ≤ y)).card := by
    apply Finset.card_bij (fun x _ => Fin.rev x)
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxR, hxt⟩
      rcases Finset.mem_image.mp hxR with ⟨y, hyS, rfl⟩
      rw [Fin.rev_rev]
      refine Finset.mem_filter.mpr ⟨hyS, ?_⟩
      have := Fin.rev_le_rev.mpr hxt
      simpa using this
    · intro x₁ _ x₂ _ h; exact Fin.rev_injective h
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyS, hty⟩
      refine ⟨Fin.rev y, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hyS, ?_⟩, Fin.rev_rev y⟩
      have := Fin.rev_le_rev.mpr hty
      simpa using this
  rw [hbij]
  have hpart := card_filter_add_not S (fun y => y < Fin.rev t)
  have hneg : S.filter (fun y => ¬ y < Fin.rev t) = S.filter (fun y => Fin.rev t ≤ y) := by
    ext y; simp only [Finset.mem_filter, not_lt]
  rw [hneg] at hpart
  omega

lemma coordLe_revSet {n : ℕ} (F G : Finset (Fin n)) :
    coordLe F G ↔ coordLe (revSet G) (revSet F) := by
  have himp : ∀ A B : Finset (Fin n), coordLe A B → coordLe (revSet B) (revSet A) := by
    intro A B ⟨hcard, hle⟩
    refine ⟨by rw [revSet_card, revSet_card, hcard], fun t => ?_⟩
    rw [filter_rev_le_card, filter_rev_le_card, hcard]
    have hlt : (B.filter (· < Fin.rev t)).card ≤ (A.filter (· < Fin.rev t)).card := by
      rw [filter_lt_eq_filter_le_pred, filter_lt_eq_filter_le_pred]
      split_ifs
      · exact hle _
      · exact le_rfl
    omega
  exact ⟨himp F G, fun h => by simpa [revSet_invol] using himp (revSet G) (revSet F) h⟩

lemma sumFin_eq_sum_filter_gt {n : ℕ} (S : Finset (Fin n)) :
    sumFin S = ∑ t : Fin n, (S.filter (fun a => t < a)).card := by
  calc sumFin S
      = ∑ a ∈ S, ∑ t : Fin n, (if t < a then 1 else 0) := by
        unfold sumFin
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_boole, Nat.cast_id]
        have hEq : (Finset.univ.filter fun t : Fin n => t < a) =
            (Finset.range a.val).attach.image (fun m => ⟨m.val, lt_trans (Finset.mem_range.mp m.property) a.isLt⟩) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
            Fin.lt_def]
          constructor
          · intro hta
            exact ⟨⟨t.val, Finset.mem_range.mpr hta⟩, Fin.ext rfl⟩
          · rintro ⟨⟨m, hm⟩, rfl⟩
            exact Finset.mem_range.mp hm
        rw [hEq, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
    _ = ∑ t : Fin n, ∑ a ∈ S, (if t < a then 1 else 0) := Finset.sum_comm
    _ = ∑ t : Fin n, (S.filter (fun a => t < a)).card := by
        refine Finset.sum_congr rfl fun t _ => by simp

lemma sumFin_lt_of_coordLe_ne {n : ℕ} {F G : Finset (Fin n)}
    (hle : coordLe F G) (hne : F ≠ G) : sumFin F < sumFin G := by
  rw [sumFin_eq_sum_filter_gt, sumFin_eq_sum_filter_gt]
  have hcomp : ∀ (S : Finset (Fin n)) (t : Fin n),
      (S.filter (fun a => t < a)).card = S.card - (S.filter (· ≤ t)).card := by
    intro S t
    have h := card_filter_add_not S (fun a => a ≤ t)
    have hneg : S.filter (fun a => ¬ a ≤ t) = S.filter (fun a => t < a) := by
      ext a; simp only [Finset.mem_filter, not_le]
    rw [hneg] at h; omega
  have hpt : ∀ t : Fin n, (F.filter (fun a => t < a)).card ≤ (G.filter (fun a => t < a)).card := by
    intro t
    rw [hcomp F t, hcomp G t, hle.1]
    have := hle.2 t
    omega
  have hex : ∃ t : Fin n, (F.filter (fun a => t < a)).card < (G.filter (fun a => t < a)).card := by
    by_contra hall
    push Not at hall
    apply hne
    apply coordLe_antisymm hle
    refine ⟨hle.1.symm, fun t => ?_⟩
    have h1 := hall t
    rw [hcomp F t, hcomp G t, hle.1] at h1
    have hleF : (F.filter (· ≤ t)).card ≤ G.card := hle.1 ▸ Finset.card_filter_le F _
    have hleG : (G.filter (· ≤ t)).card ≤ G.card := Finset.card_filter_le G _
    omega
  obtain ⟨t0, ht0⟩ := hex
  exact Finset.sum_lt_sum (fun t _ => hpt t) ⟨t0, Finset.mem_univ t0, ht0⟩

/-! ### Closed-form Surplus and Left/Right Trails -/

def surplus {n : ℕ} (A P : Finset (Fin n)) (t : Fin n) : ℤ :=
  ((A.filter (· ≤ t)).card : ℤ) - ((P.filter (· ≤ t)).card : ℤ)

def surplusPrev {n : ℕ} (A P : Finset (Fin n)) (a : Fin n) : ℤ :=
  ((A.filter (· < a)).card : ℤ) - ((P.filter (· < a)).card : ℤ)

def hasLeftTrail {n : ℕ} (A P : Finset (Fin n)) : Prop :=
  ∀ t : Fin n, 0 ≤ surplus A P t

def tauLeft {n : ℕ} (A P : Finset (Fin n)) : Finset (Fin n) :=
  A.filter fun a => ∃ t : Fin n, a ≤ t ∧ surplus A P t ≤ surplusPrev A P a

lemma surplus_step {n : ℕ} (A P : Finset (Fin n)) (t : Fin n) :
    surplus A P t = surplusPrev A P t + (if t ∈ A then 1 else 0) - (if t ∈ P then 1 else 0) := by
  unfold surplus surplusPrev
  rw [filter_le_eq_filter_lt_add A t, filter_le_eq_filter_lt_add P t]
  split_ifs <;> push_cast <;> ring

lemma surplusPrev_zero {n : ℕ} (A P : Finset (Fin n)) (hn : 0 < n) :
    surplusPrev A P ⟨0, hn⟩ = 0 := by
  unfold surplusPrev
  rw [filter_lt_eq_filter_le_pred, filter_lt_eq_filter_le_pred]
  simp

lemma surplusPrev_succ {n : ℕ} (A P : Finset (Fin n)) (t : Fin n) (ht : t.val + 1 < n) :
    surplusPrev A P ⟨t.val + 1, ht⟩ = surplus A P t := by
  unfold surplusPrev surplus
  rw [filter_lt_eq_filter_le_pred, filter_lt_eq_filter_le_pred]
  have hpos : 0 < t.val + 1 := by omega
  simp only [hpos, ↓reduceDIte, Nat.add_sub_cancel]

lemma surplus_erase {n : ℕ} (A P : Finset (Fin n)) {p : Fin n} (hp : p ∈ P) (t : Fin n) :
    surplus A (P.erase p) t = surplus A P t + if p ≤ t then 1 else 0 := by
  unfold surplus
  have hEq : (P.erase p).filter (· ≤ t) = (P.filter (· ≤ t)).erase p := by
    ext z; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  rw [hEq]
  by_cases hpt : p ≤ t
  · rw [if_pos hpt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpt⟩)]
    have hpos : 1 ≤ (P.filter (· ≤ t)).card := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpt⟩⟩
    omega
  · rw [if_neg hpt, Finset.erase_eq_of_notMem (by simp [Finset.mem_filter, hpt])]; ring

lemma surplusPrev_erase {n : ℕ} (A P : Finset (Fin n)) {p : Fin n} (hp : p ∈ P) (a : Fin n) :
    surplusPrev A (P.erase p) a = surplusPrev A P a + if p < a then 1 else 0 := by
  unfold surplusPrev
  have hEq : (P.erase p).filter (· < a) = (P.filter (· < a)).erase p := by
    ext z; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  rw [hEq]
  by_cases hpa : p < a
  · rw [if_pos hpa, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpa⟩)]
    have hpos : 1 ≤ (P.filter (· < a)).card := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpa⟩⟩
    omega
  · rw [if_neg hpa, Finset.erase_eq_of_notMem (by simp [Finset.mem_filter, hpa])]; ring

lemma tauLeft_subset {n : ℕ} (A P : Finset (Fin n)) : tauLeft A P ⊆ A :=
  Finset.filter_subset _ A

lemma hasLeftTrail_of_subset {n : ℕ} {A P : Finset (Fin n)} (hPA : P ⊆ A) :
    hasLeftTrail A P ∧ tauLeft A P = P := by
  refine ⟨fun t => ?_, ?_⟩
  · unfold surplus
    have : (P.filter (· ≤ t)).card ≤ (A.filter (· ≤ t)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hPA)
    omega
  · ext a
    simp only [tauLeft, Finset.mem_filter]
    constructor
    · rintro ⟨haA, t, hat, hle⟩
      by_contra haP
      have hsub : P.filter (fun z => a < z ∧ z ≤ t) ⊆ A.filter (fun z => a < z ∧ z ≤ t) :=
        Finset.filter_subset_filter _ hPA
      have hA_split : (A.filter (· ≤ t)).card =
          (A.filter (· < a)).card + 1 + (A.filter (fun z => a < z ∧ z ≤ t)).card := by
        have h1 : A.filter (· ≤ t) = (A.filter (· < a)) ∪ insert a (A.filter (fun z => a < z ∧ z ≤ t)) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert]
          constructor
          · rintro ⟨hzA, hzt⟩
            rcases lt_trichotomy z a with h | rfl | h
            · exact Or.inl ⟨hzA, h⟩
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨hzA, h, hzt⟩)
          · rintro (⟨hzA, hza⟩ | rfl | ⟨hzA, _, hzt⟩)
            · exact ⟨hzA, le_trans (le_of_lt hza) hat⟩
            · exact ⟨haA, hat⟩
            · exact ⟨hzA, hzt⟩
        have hdisj : Disjoint (A.filter (· < a)) (insert a (A.filter (fun z => a < z ∧ z ≤ t))) := by
          rw [Finset.disjoint_left]; intro z h1' h2'
          have hza := (Finset.mem_filter.mp h1').2
          rcases Finset.mem_insert.mp h2' with rfl | hz'
          · exact lt_irrefl _ hza
          · exact lt_asymm hza (Finset.mem_filter.mp hz').2.1
        rw [h1, Finset.card_union_of_disjoint hdisj,
          Finset.card_insert_of_notMem (by simp [Finset.mem_filter])]; omega
      have hP_split : (P.filter (· ≤ t)).card =
          (P.filter (· < a)).card + (P.filter (fun z => a < z ∧ z ≤ t)).card := by
        have h1 : P.filter (· ≤ t) = (P.filter (· < a)) ∪ (P.filter (fun z => a < z ∧ z ≤ t)) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hzP, hzt⟩
            rcases lt_trichotomy z a with h | rfl | h
            · exact Or.inl ⟨hzP, h⟩
            · exact absurd hzP haP
            · exact Or.inr ⟨hzP, h, hzt⟩
          · rintro (⟨hzP, hza⟩ | ⟨hzP, _, hzt⟩)
            · exact ⟨hzP, le_trans (le_of_lt hza) hat⟩
            · exact ⟨hzP, hzt⟩
        have hdisj : Disjoint (P.filter (· < a)) (P.filter (fun z => a < z ∧ z ≤ t)) := by
          rw [Finset.disjoint_left]; intro z h1' h2'
          exact lt_asymm (Finset.mem_filter.mp h1').2 (Finset.mem_filter.mp h2').2.1
        rw [h1, Finset.card_union_of_disjoint hdisj]
      have hcard_le := Finset.card_le_card hsub
      unfold surplus surplusPrev at hle
      omega
    · intro haP
      refine ⟨hPA haP, a, le_rfl, ?_⟩
      rw [surplus_step, if_pos (hPA haP), if_pos haP]; omega

lemma hasLeftTrail_empty {n : ℕ} (A : Finset (Fin n)) :
    hasLeftTrail A ∅ ∧ tauLeft A ∅ = ∅ :=
  hasLeftTrail_of_subset (Finset.empty_subset A)

lemma hasLeftTrail_card_le {n : ℕ} {A P : Finset (Fin n)} (h : hasLeftTrail A P) :
    P.card ≤ A.card := by
  cases n with
  | zero =>
    have hP : P = ∅ := Finset.eq_empty_of_isEmpty P
    rw [hP]; simp
  | succ n' =>
    have hlast := h (Fin.last n')
    unfold surplus at hlast
    have hA : A.filter (· ≤ Fin.last n') = A := by ext z; simp [Fin.le_last]
    have hP : P.filter (· ≤ Fin.last n') = P := by ext z; simp [Fin.le_last]
    rw [hA, hP] at hlast
    omega

lemma hasLeftTrail_iff_coordLe {n : ℕ} {A P : Finset (Fin n)} (hcard : A.card = P.card) :
    hasLeftTrail A P ↔ coordLe A P := by
  unfold hasLeftTrail coordLe surplus
  constructor
  · intro h; exact ⟨hcard, fun t => by have := h t; omega⟩
  · intro ⟨_, h⟩ t; have := h t; omega

lemma tauLeft_erase_spec {n : ℕ} {A P : Finset (Fin n)}
    (h : hasLeftTrail A P) {p : Fin n} (hp : p ∈ P) :
    hasLeftTrail A (P.erase p) ∧
    ∃ astar ∈ tauLeft A P,
      astar ≤ p ∧
      (∀ t : Fin n, p ≤ t → surplusPrev A P astar ≤ surplus A P t) ∧
      (∃ t : Fin n, p ≤ t ∧ surplus A P t = surplusPrev A P astar) ∧
      (∀ t : Fin n, astar ≤ t → t < p → surplusPrev A P astar < surplus A P t) ∧
      tauLeft A (P.erase p) = (tauLeft A P).erase astar := by
  have htr' : hasLeftTrail A (P.erase p) := by
    intro t; rw [surplus_erase A P hp t]; have := h t; split_ifs <;> omega
  refine ⟨htr', ?_⟩
  have hge_ne : (Finset.univ.filter (fun t : Fin n => p ≤ t)).Nonempty :=
    ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, le_rfl⟩⟩
  obtain ⟨t_min, ht_min_mem, ht_min_le⟩ :=
    Finset.exists_min_image (Finset.univ.filter (fun t : Fin n => p ≤ t)) (surplus A P) hge_ne
  set μ : ℤ := surplus A P t_min
  have hμ_le : ∀ t : Fin n, p ≤ t → μ ≤ surplus A P t := fun t hpt =>
    ht_min_le t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hpt⟩)
  have ht_min_ge : p ≤ t_min := (Finset.mem_filter.mp ht_min_mem).2
  have hμ_nonneg : 0 ≤ μ := h t_min
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le p.val) p.isLt
  have hcand_ne : (Finset.univ.filter (fun x : Fin n => x ≤ p ∧ surplusPrev A P x ≤ μ)).Nonempty := by
    refine ⟨⟨0, hn_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (0 : ℕ) ≤ p.val from Nat.zero_le _, ?_⟩⟩
    rw [surplusPrev_zero A P hn_pos]; exact hμ_nonneg
  set astar : Fin n := (Finset.univ.filter (fun x : Fin n => x ≤ p ∧ surplusPrev A P x ≤ μ)).max' hcand_ne
  have hastar_mem : astar ∈ Finset.univ.filter (fun x : Fin n => x ≤ p ∧ surplusPrev A P x ≤ μ) :=
    Finset.max'_mem _ hcand_ne
  have hastar_le_p : astar ≤ p := (Finset.mem_filter.mp hastar_mem).2.1
  have hastar_prev_le : surplusPrev A P astar ≤ μ := (Finset.mem_filter.mp hastar_mem).2.2
  have hstrict_mid : ∀ t : Fin n, astar ≤ t → t < p → μ < surplus A P t := by
    intro t hat htp
    have ht1 : t.val + 1 < n := lt_of_le_of_lt htp p.isLt
    let t' : Fin n := ⟨t.val + 1, ht1⟩
    have ht'_le_p : t' ≤ p := by show t.val + 1 ≤ p.val; exact htp
    have hat' : astar < t' := by
      have : astar.val ≤ t.val := hat
      show astar.val < t.val + 1; omega
    by_contra hnot
    push Not at hnot
    have ht'_in : t' ∈ Finset.univ.filter (fun x : Fin n => x ≤ p ∧ surplusPrev A P x ≤ μ) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'_le_p, ?_⟩
      rw [surplusPrev_succ A P t ht1]; exact hnot
    exact not_lt_of_ge (Finset.le_max' _ t' ht'_in) hat'
  have hastar_A_and_eq : astar ∈ A ∧ surplusPrev A P astar = μ := by
    rcases eq_or_lt_of_le hastar_le_p with hEq | hlt
    · have hsp : μ ≤ surplus A P astar := hEq ▸ hμ_le p le_rfl
      have hstep := surplus_step A P astar
      have hastarP : astar ∈ P := hEq.symm ▸ hp
      by_cases hA : astar ∈ A
      · simp only [if_pos hA, if_pos hastarP] at hstep; exact ⟨hA, by omega⟩
      · simp only [if_neg hA, if_pos hastarP] at hstep; omega
    · have hgt := hstrict_mid astar le_rfl hlt
      have hstep := surplus_step A P astar
      by_cases hA : astar ∈ A
      · rw [if_pos hA] at hstep
        exact ⟨hA, by by_cases hP : astar ∈ P <;> simp [hP] at hstep <;> omega⟩
      · rw [if_neg hA] at hstep
        by_cases hP : astar ∈ P <;> simp [hP] at hstep <;> omega
  have hastar_tau : astar ∈ tauLeft A P := by
    refine Finset.mem_filter.mpr ⟨hastar_A_and_eq.1, t_min, le_trans hastar_le_p ht_min_ge, ?_⟩
    rw [hastar_A_and_eq.2]
  refine ⟨astar, hastar_tau, hastar_le_p,
    fun t hpt => hastar_A_and_eq.2 ▸ hμ_le t hpt,
    ⟨t_min, ht_min_ge, hastar_A_and_eq.2.symm⟩,
    fun t h1 h2 => hastar_A_and_eq.2 ▸ hstrict_mid t h1 h2, ?_⟩
  ext a
  simp only [tauLeft, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨haA, t, hat, hle⟩
    rw [surplus_erase A P hp t, surplusPrev_erase A P hp a] at hle
    have hmem : a ∈ A ∧ ∃ t', a ≤ t' ∧ surplus A P t' ≤ surplusPrev A P a := by
      refine ⟨haA, t, hat, ?_⟩
      by_cases hpa : p < a
      · have hpt : p ≤ t := le_trans (le_of_lt hpa) hat
        simp only [if_pos hpt, if_pos hpa] at hle; omega
      · simp only [if_neg hpa, add_zero] at hle
        split_ifs at hle <;> omega
    refine ⟨?_, hmem⟩
    rintro rfl
    have hpa : ¬ p < astar := not_lt.mpr hastar_le_p
    rw [if_neg hpa, add_zero, hastar_A_and_eq.2] at hle
    by_cases hpt : p ≤ t
    · rw [if_pos hpt] at hle; have := hμ_le t hpt; omega
    · rw [if_neg hpt, add_zero] at hle
      have := hstrict_mid t hat (not_le.mp hpt); omega
  · rintro ⟨hne, haA, t, hat, hle⟩
    refine ⟨haA, ?_⟩
    by_cases hpa : p < a
    · refine ⟨t, hat, ?_⟩
      rw [surplus_erase A P hp t, surplusPrev_erase A P hp a,
        if_pos (le_trans (le_of_lt hpa) hat), if_pos hpa]
      omega
    · have hap : a ≤ p := not_lt.mp hpa
      by_cases hlt_p : t < p
      · refine ⟨t, hat, ?_⟩
        rw [surplus_erase A P hp t, surplusPrev_erase A P hp a,
          if_neg (not_le.mpr hlt_p), if_neg hpa]
        omega
      · have hpt : p ≤ t := not_lt.mp hlt_p
        -- Notice `surplusPrev A P a ≥ surplus A P t ≥ μ`.
        have hprev_ge : μ ≤ surplusPrev A P a := le_trans (hμ_le t hpt) hle
        rcases eq_or_lt_of_le hprev_ge with hprev_eq | hprev_gt
        · -- `surplusPrev A P a = μ` and `a ≤ p`, `a ≠ astar`, so `a < astar`!
          have ha_in : a ∈ Finset.univ.filter (fun x : Fin n => x ≤ p ∧ surplusPrev A P x ≤ μ) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hap, le_of_eq hprev_eq.symm⟩
          have ha_lt : a < astar := lt_of_le_of_ne (Finset.le_max' _ a ha_in) hne
          have hastar_pos : 0 < astar.val := lt_of_le_of_lt (Nat.zero_le a.val) ha_lt
          let t' : Fin n := ⟨astar.val - 1, by omega⟩
          have hat' : a ≤ t' := by show a.val ≤ astar.val - 1; have : a.val < astar.val := ha_lt; omega
          have ht'_lt_p : t' < p := lt_of_lt_of_le (by show astar.val - 1 < astar.val; omega) hastar_le_p
          refine ⟨t', hat', ?_⟩
          rw [surplus_erase A P hp t', surplusPrev_erase A P hp a,
            if_neg (not_le.mpr ht'_lt_p), if_neg hpa, add_zero, add_zero]
          have hs_eq : surplus A P t' = surplusPrev A P astar := by
            have := surplusPrev_succ A P t' (by show astar.val - 1 + 1 < n; omega)
            have hfin : (⟨t'.val + 1, by show astar.val - 1 + 1 < n; omega⟩ : Fin n) = astar := by
              ext; simp [t']; omega
            rw [hfin] at this
            exact this.symm
          rw [hs_eq, hastar_A_and_eq.2, hprev_eq]
        · -- `μ < surplusPrev A P a`, so `surplus A P t_min + 1 = μ + 1 ≤ surplusPrev A P a`!
          refine ⟨t_min, le_trans hap ht_min_ge, ?_⟩
          rw [surplus_erase A P hp t_min, surplusPrev_erase A P hp a,
            if_pos ht_min_ge, if_neg hpa, add_zero]
          omega

lemma tauLeft_card {n : ℕ} {A P : Finset (Fin n)} (h : hasLeftTrail A P) :
    (tauLeft A P).card = P.card := by
  induction hcard : P.card generalizing P with
  | zero =>
    rw [Finset.card_eq_zero] at hcard; subst hcard
    rw [(hasLeftTrail_empty A).2, Finset.card_empty]
  | succ k ih =>
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
    obtain ⟨htr', astar, hastar_mem, _, _, _, _, her⟩ := tauLeft_erase_spec h hp
    have hcard' : (P.erase p).card = k := by rw [Finset.card_erase_of_mem hp, hcard]; omega
    have ih' := ih htr' hcard'
    rw [her, Finset.card_erase_of_mem hastar_mem] at ih'
    have hpos : 1 ≤ (tauLeft A P).card := Finset.card_pos.mpr ⟨astar, hastar_mem⟩
    omega

lemma tauLeft_eq_self_of_card_eq {n : ℕ} {A P : Finset (Fin n)}
    (h : hasLeftTrail A P) (hcard : P.card = A.card) : tauLeft A P = A :=
  Finset.eq_of_subset_of_card_le (tauLeft_subset A P) (by rw [tauLeft_card h, hcard])

lemma tauLeft_erase_mono {n : ℕ} {A P : Finset (Fin n)}
    (h : hasLeftTrail A P) {p1 p2 : Fin n} (hp1 : p1 ∈ P) (hp2 : p2 ∈ P) (hp12 : p1 < p2)
    {a1 a2 : Fin n} (ha1 : a1 ∈ tauLeft A P) (ha2 : a2 ∈ tauLeft A P)
    (he1 : tauLeft A (P.erase p1) = (tauLeft A P).erase a1)
    (he2 : tauLeft A (P.erase p2) = (tauLeft A P).erase a2) :
    a1 ≤ a2 := by
  obtain ⟨_, b1, hb1_mem, hb1_le, hb1_min, ⟨t1, ht1_ge, ht1_eq⟩, hb1_mid, hb1_er⟩ :=
    tauLeft_erase_spec h hp1
  obtain ⟨_, b2, hb2_mem, hb2_le, hb2_min, ⟨t2, ht2_ge, ht2_eq⟩, hb2_mid, hb2_er⟩ :=
    tauLeft_erase_spec h hp2
  have eq_of_erase : ∀ {S : Finset (Fin n)} {x y : Fin n},
      x ∈ S → y ∈ S → S.erase x = S.erase y → x = y := by
    intro S x y hx hy heq
    by_contra hne
    have : x ∈ S.erase y := Finset.mem_erase.mpr ⟨hne, hx⟩
    rw [← heq] at this
    exact (Finset.mem_erase.mp this).1 rfl
  have h1 : a1 = b1 := eq_of_erase ha1 hb1_mem (he1.symm.trans hb1_er)
  have h2 : a2 = b2 := eq_of_erase ha2 hb2_mem (he2.symm.trans hb2_er)
  subst h1; subst h2
  have hμ12 : surplusPrev A P a1 ≤ surplusPrev A P a2 := by
    rw [← ht2_eq]
    exact hb1_min t2 (le_trans (le_of_lt hp12) ht2_ge)
  by_contra hgt
  push Not at hgt
  have ha1_pos : 0 < a1.val := lt_of_le_of_lt (Nat.zero_le a2.val) hgt
  let t : Fin n := ⟨a1.val - 1, by omega⟩
  have ha2_le_t : a2 ≤ t := by show a2.val ≤ a1.val - 1; have : a2.val < a1.val := hgt; omega
  have ht_lt_p2 : t < p2 := lt_of_lt_of_le (by show a1.val - 1 < a1.val; omega)
    (le_trans hb1_le (le_of_lt hp12))
  have hstrict := hb2_mid t ha2_le_t ht_lt_p2
  have hs_eq : surplus A P t = surplusPrev A P a1 := by
    have := surplusPrev_succ A P t (by show a1.val - 1 + 1 < n; omega)
    have hfin : (⟨t.val + 1, by show a1.val - 1 + 1 < n; omega⟩ : Fin n) = a1 := by
      ext; simp [t]; omega
    rw [hfin] at this
    exact this.symm
  omega

lemma tauLeft_undefined_repair {n : ℕ} {A P : Finset (Fin n)} (hnot : ¬ hasLeftTrail A P) :
    ∃ d : Fin n,
      (∀ p ∈ P, d < p → ¬ hasLeftTrail A (P.erase p)) ∧
      (∀ p1 ∈ P, ∀ p2 ∈ P, p1 ≤ d → p2 ≤ d →
        (hasLeftTrail A (P.erase p1) ↔ hasLeftTrail A (P.erase p2)) ∧
        (hasLeftTrail A (P.erase p1) → tauLeft A (P.erase p1) = tauLeft A (P.erase p2))) := by
  unfold hasLeftTrail at hnot
  push Not at hnot
  have hbad_ne : (Finset.univ.filter (fun t : Fin n => surplus A P t < 0)).Nonempty := by
    obtain ⟨t, ht⟩ := hnot
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
  let d : Fin n := (Finset.univ.filter (fun t : Fin n => surplus A P t < 0)).min' hbad_ne
  have hd_neg : surplus A P d < 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hbad_ne)).2
  have hd_prev_nonneg : ∀ t : Fin n, t < d → 0 ≤ surplus A P t := by
    intro t htd
    by_contra hlt
    push Not at hlt
    have hmem : t ∈ Finset.univ.filter (fun u : Fin n => surplus A P u < 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ t, hlt⟩
    exact not_lt_of_ge (Finset.min'_le _ t hmem) htd
  have hprev_nonneg_le : ∀ a : Fin n, a ≤ d → 0 ≤ surplusPrev A P a := by
    intro a had
    by_cases ha0 : a.val = 0
    · have ha_eq : a = ⟨0, lt_of_le_of_lt (Nat.zero_le _) a.isLt⟩ := Fin.ext ha0
      rw [ha_eq, surplusPrev_zero]
    · have ha_pos : 0 < a.val := by omega
      let t : Fin n := ⟨a.val - 1, by omega⟩
      have htd : t < d := lt_of_lt_of_le (by show a.val - 1 < a.val; omega) had
      have hs := surplusPrev_succ A P t (by show a.val - 1 + 1 < n; omega)
      have hfin : (⟨t.val + 1, by show a.val - 1 + 1 < n; omega⟩ : Fin n) = a := by
        ext; simp [t]; omega
      rw [hfin] at hs
      rw [hs]; exact hd_prev_nonneg t htd
  have hd_eq_neg1 : surplus A P d = -1 := by
    have hstep := surplus_step A P d
    have h0 := hprev_nonneg_le d le_rfl
    split_ifs at hstep <;> omega
  refine ⟨d, ?_, ?_⟩
  · intro p hp hdp htr
    have hsd := htr d
    rw [surplus_erase A P hp d, if_neg (not_le.mpr hdp)] at hsd
    omega
  · intro p1 hp1 p2 hp2 hp1d hp2d
    have hiff : hasLeftTrail A (P.erase p1) ↔ hasLeftTrail A (P.erase p2) := by
      have himp : ∀ {q1 q2 : Fin n}, q1 ∈ P → q2 ∈ P → q1 ≤ d → q2 ≤ d →
          hasLeftTrail A (P.erase q1) → hasLeftTrail A (P.erase q2) := by
        intro q1 q2 hq1 hq2 hq1d hq2d htr t
        rw [surplus_erase A P hq2 t]
        by_cases htd : t < d
        · have := hd_prev_nonneg t htd; split_ifs <;> omega
        · have hdt : d ≤ t := not_lt.mp htd
          have h1 := htr t
          rw [surplus_erase A P hq1 t, if_pos (le_trans hq1d hdt)] at h1
          rw [if_pos (le_trans hq2d hdt)]
          exact h1
      exact ⟨himp hp1 hp2 hp1d hp2d, himp hp2 hp1 hp2d hp1d⟩
    refine ⟨hiff, fun htr1 => ?_⟩
    ext a
    simp only [tauLeft, Finset.mem_filter]
    by_cases had : a ≤ d
    · have hmem_le : ∀ {q : Fin n} (hq : q ∈ P), q ≤ d →
          ∃ t : Fin n, a ≤ t ∧ surplus A (P.erase q) t ≤ surplusPrev A (P.erase q) a := by
        intro q hq hqd
        refine ⟨d, had, ?_⟩
        rw [surplus_erase A P hq d, if_pos hqd, hd_eq_neg1, surplusPrev_erase A P hq a]
        have := hprev_nonneg_le a had
        split_ifs <;> omega
      exact ⟨fun ⟨haA, _⟩ => ⟨haA, hmem_le hp2 hp2d⟩, fun ⟨haA, _⟩ => ⟨haA, hmem_le hp1 hp1d⟩⟩
    · have hda : d < a := not_le.mp had
      have h1 : p1 < a := lt_of_le_of_lt hp1d hda
      have h2 : p2 < a := lt_of_le_of_lt hp2d hda
      have hcond : ∀ t : Fin n, a ≤ t →
          (surplus A (P.erase p1) t ≤ surplusPrev A (P.erase p1) a ↔
           surplus A (P.erase p2) t ≤ surplusPrev A (P.erase p2) a) := by
        intro t hat
        rw [surplus_erase A P hp1 t, surplusPrev_erase A P hp1 a,
          surplus_erase A P hp2 t, surplusPrev_erase A P hp2 a,
          if_pos (le_trans (le_of_lt h1) hat), if_pos h1,
          if_pos (le_trans (le_of_lt h2) hat), if_pos h2]
      constructor
      · rintro ⟨haA, t, hat, hle⟩; exact ⟨haA, t, hat, (hcond t hat).mp hle⟩
      · rintro ⟨haA, t, hat, hle⟩; exact ⟨haA, t, hat, (hcond t hat).mpr hle⟩

/-! ### Right Trail via `revSet` Duality -/

def hasRightTrail {n : ℕ} (B Q : Finset (Fin n)) : Prop :=
  hasLeftTrail (revSet B) (revSet Q)

def tauRight {n : ℕ} (B Q : Finset (Fin n)) : Finset (Fin n) :=
  revSet (tauLeft (revSet B) (revSet Q))

lemma tauRight_subset {n : ℕ} (B Q : Finset (Fin n)) : tauRight B Q ⊆ B := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
  have hyB := tauLeft_subset (revSet B) (revSet Q) hy
  rcases Finset.mem_image.mp hyB with ⟨z, hzB, hz⟩
  rw [← hz, Fin.rev_rev]; exact hzB

lemma hasRightTrail_of_subset {n : ℕ} {B Q : Finset (Fin n)} (hQB : Q ⊆ B) :
    hasRightTrail B Q ∧ tauRight B Q = Q := by
  have h := hasLeftTrail_of_subset (show revSet Q ⊆ revSet B from Finset.image_subset_image hQB)
  exact ⟨h.1, by unfold tauRight; rw [h.2, revSet_invol]⟩

lemma hasRightTrail_empty {n : ℕ} (B : Finset (Fin n)) :
    hasRightTrail B ∅ ∧ tauRight B ∅ = ∅ :=
  hasRightTrail_of_subset (Finset.empty_subset B)

lemma hasRightTrail_card_le {n : ℕ} {B Q : Finset (Fin n)} (h : hasRightTrail B Q) :
    Q.card ≤ B.card := by
  have := hasLeftTrail_card_le h
  rwa [revSet_card, revSet_card] at this

lemma tauRight_card {n : ℕ} {B Q : Finset (Fin n)} (h : hasRightTrail B Q) :
    (tauRight B Q).card = Q.card := by
  unfold tauRight; rw [revSet_card, tauLeft_card h, revSet_card]

lemma hasRightTrail_iff_coordLe {n : ℕ} {B Q : Finset (Fin n)} (hcard : B.card = Q.card) :
    hasRightTrail B Q ↔ coordLe Q B := by
  unfold hasRightTrail
  rw [hasLeftTrail_iff_coordLe (by rw [revSet_card, revSet_card, hcard]), ← coordLe_revSet]

lemma tauRight_eq_self_of_card_eq {n : ℕ} {B Q : Finset (Fin n)}
    (h : hasRightTrail B Q) (hcard : Q.card = B.card) : tauRight B Q = B := by
  unfold tauRight
  rw [tauLeft_eq_self_of_card_eq h (by rw [revSet_card, revSet_card, hcard]), revSet_invol]

lemma tauRight_erase_spec {n : ℕ} {B Q : Finset (Fin n)}
    (h : hasRightTrail B Q) {q : Fin n} (hq : q ∈ Q) :
    hasRightTrail B (Q.erase q) ∧
    ∃ bstar ∈ tauRight B Q, tauRight B (Q.erase q) = (tauRight B Q).erase bstar := by
  have hq' : Fin.rev q ∈ revSet Q := Finset.mem_image_of_mem _ hq
  obtain ⟨htr', astar, ha_mem, _, _, _, _, ha_er⟩ := tauLeft_erase_spec h hq'
  refine ⟨by unfold hasRightTrail; rwa [revSet_erase],
    Fin.rev astar, Finset.mem_image_of_mem _ ha_mem, ?_⟩
  unfold tauRight
  rw [revSet_erase, ha_er, revSet_erase]

lemma tauRight_erase_mono {n : ℕ} {B Q : Finset (Fin n)}
    (h : hasRightTrail B Q) {q1 q2 : Fin n} (hq1 : q1 ∈ Q) (hq2 : q2 ∈ Q) (hq12 : q1 < q2)
    {b1 b2 : Fin n} (hb1 : b1 ∈ tauRight B Q) (hb2 : b2 ∈ tauRight B Q)
    (he1 : tauRight B (Q.erase q1) = (tauRight B Q).erase b1)
    (he2 : tauRight B (Q.erase q2) = (tauRight B Q).erase b2) :
    b1 ≤ b2 := by
  have hq1' : Fin.rev q1 ∈ revSet Q := Finset.mem_image_of_mem _ hq1
  have hq2' : Fin.rev q2 ∈ revSet Q := Finset.mem_image_of_mem _ hq2
  have hlt' : Fin.rev q2 < Fin.rev q1 := Fin.rev_lt_rev.mpr hq12
  have hb1' : Fin.rev b1 ∈ tauLeft (revSet B) (revSet Q) := by
    rcases Finset.mem_image.mp hb1 with ⟨x, hx, rfl⟩; simpa using hx
  have hb2' : Fin.rev b2 ∈ tauLeft (revSet B) (revSet Q) := by
    rcases Finset.mem_image.mp hb2 with ⟨x, hx, rfl⟩; simpa using hx
  have her' : ∀ {q b : Fin n}, tauRight B (Q.erase q) = (tauRight B Q).erase b →
      tauLeft (revSet B) ((revSet Q).erase (Fin.rev q)) =
      (tauLeft (revSet B) (revSet Q)).erase (Fin.rev b) := by
    intro q b he
    have := congrArg revSet he
    unfold tauRight at this
    rwa [revSet_invol, revSet_erase, revSet_erase, revSet_invol] at this
  have hle' := tauLeft_erase_mono h hq2' hq1' hlt' hb2' hb1' (her' he2) (her' he1)
  have := Fin.rev_le_rev.mpr hle'
  simpa using this

lemma tauRight_undefined_repair {n : ℕ} {B Q : Finset (Fin n)} (hnot : ¬ hasRightTrail B Q) :
    ∃ d : Fin n,
      (∀ q ∈ Q, q < d → ¬ hasRightTrail B (Q.erase q)) ∧
      (∀ q1 ∈ Q, ∀ q2 ∈ Q, d ≤ q1 → d ≤ q2 →
        (hasRightTrail B (Q.erase q1) ↔ hasRightTrail B (Q.erase q2)) ∧
        (hasRightTrail B (Q.erase q1) → tauRight B (Q.erase q1) = tauRight B (Q.erase q2))) := by
  obtain ⟨d', hfail, hrep⟩ := tauLeft_undefined_repair hnot
  refine ⟨Fin.rev d', ?_, ?_⟩
  · intro q hq hqd htr
    apply hfail (Fin.rev q) (Finset.mem_image_of_mem _ hq) (by simpa using Fin.rev_lt_rev.mpr hqd)
    unfold hasRightTrail at htr; rwa [revSet_erase] at htr
  · intro q1 hq1 q2 hq2 h1 h2
    have hr := hrep (Fin.rev q1) (Finset.mem_image_of_mem _ hq1)
      (Fin.rev q2) (Finset.mem_image_of_mem _ hq2)
      (by simpa using Fin.rev_le_rev.mpr h1) (by simpa using Fin.rev_le_rev.mpr h2)
    refine ⟨?_, fun htr1 => ?_⟩
    · unfold hasRightTrail; rw [revSet_erase, revSet_erase]; exact hr.1
    · unfold tauRight; rw [revSet_erase, revSet_erase]
      unfold hasRightTrail at htr1; rw [revSet_erase] at htr1
      rw [hr.2 htr1]

/-! ### Section 5B: Local Gap `(X_AB, Y_AB)` (Lemmas 17 & 18) -/

lemma revSet_firstJ {n : ℕ} (j : ℕ) (S : Finset (Fin n)) :
    revSet (firstJ j S) = lastJ j (revSet S) := by
  ext x
  by_cases hxR : x ∈ revSet S
  · have hxrS : Fin.rev x ∈ S := by
      rcases Finset.mem_image.mp hxR with ⟨y, hy, rfl⟩; simpa using hy
    rw [mem_lastJ_iff_gt_count hxR]
    have hmem : x ∈ revSet (firstJ j S) ↔ Fin.rev x ∈ firstJ j S := by
      simp only [revSet, Finset.mem_image]
      exact ⟨fun ⟨y, hy, hEq⟩ => by rw [← hEq, Fin.rev_rev]; exact hy,
        fun h => ⟨Fin.rev x, h, Fin.rev_rev x⟩⟩
    rw [hmem, mem_firstJ_iff_lt_count hxrS]
    have hcard : ((revSet S).filter (fun y => x < y)).card = (S.filter (· < Fin.rev x)).card := by
      apply Finset.card_bij (fun y _ => Fin.rev y)
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyR, hxy⟩
        rcases Finset.mem_image.mp hyR with ⟨z, hzS, rfl⟩
        rw [Fin.rev_rev]
        exact Finset.mem_filter.mpr ⟨hzS, by simpa using Fin.rev_lt_rev.mpr hxy⟩
      · intro y₁ _ y₂ _ h; exact Fin.rev_injective h
      · intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzS, hzx⟩
        exact ⟨Fin.rev z, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hzS,
          by simpa using Fin.rev_lt_rev.mpr hzx⟩, Fin.rev_rev z⟩
    rw [hcard]
  · constructor
    · intro h
      rcases Finset.mem_image.mp h with ⟨y, hy, rfl⟩
      exact absurd (Finset.mem_image_of_mem _ (firstJ_subset j S hy)) hxR
    · intro h; exact absurd (lastJ_subset j (revSet S) h) hxR

lemma revSet_lastJ {n : ℕ} (j : ℕ) (S : Finset (Fin n)) :
    revSet (lastJ j S) = firstJ j (revSet S) := by
  have := congrArg revSet (revSet_firstJ j (revSet S))
  rw [revSet_invol, revSet_invol] at this
  exact this.symm

def isALeaning {n : ℕ} (A B F : Finset (Fin n)) : Prop :=
  (F ∩ A).Nonempty ∧ (F ∩ B).Nonempty ∧
  Disjoint F (lastJ 2 B) ∧
  (firstJ 2 A ⊆ F ∨ (F ∩ B).card = 1)

def isBLeaning {n : ℕ} (A B F : Finset (Fin n)) : Prop :=
  (F ∩ A).Nonempty ∧ (F ∩ B).Nonempty ∧
  Disjoint F (firstJ 2 A) ∧
  (lastJ 2 B ⊆ F ∨ (F ∩ A).card = 1)

def inYAB {n : ℕ} (A B F : Finset (Fin n)) : Prop :=
  ¬ isALeaning A B F ∧ ¬ isBLeaning A B F

lemma revSet_inter {n : ℕ} (S T : Finset (Fin n)) :
    revSet (S ∩ T) = revSet S ∩ revSet T := by
  ext x; simp only [revSet, Finset.mem_inter, Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨hyS, hyT⟩, rfl⟩; exact ⟨⟨y, hyS, rfl⟩, ⟨y, hyT, rfl⟩⟩
  · rintro ⟨⟨y1, hy1, h1⟩, ⟨y2, hy2, h2⟩⟩
    have : y1 = y2 := Fin.rev_injective (h1.trans h2.symm)
    subst this; exact ⟨y1, ⟨hy1, hy2⟩, h1⟩

lemma isBLeaning_iff_rev {n : ℕ} (A B F : Finset (Fin n)) :
    isBLeaning A B F ↔ isALeaning (revSet B) (revSet A) (revSet F) := by
  unfold isBLeaning isALeaning
  rw [← revSet_inter, ← revSet_inter, ← revSet_firstJ, ← revSet_lastJ]
  have hne1 : (F ∩ A).Nonempty ↔ (revSet (F ∩ A)).Nonempty := by simp [revSet]
  have hne2 : (F ∩ B).Nonempty ↔ (revSet (F ∩ B)).Nonempty := by simp [revSet]
  have hdisj : Disjoint F (firstJ 2 A) ↔ Disjoint (revSet F) (revSet (firstJ 2 A)) := by
    simp only [Finset.disjoint_left, revSet, Finset.mem_image]
    constructor
    · rintro h _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
      exact h hx (Fin.rev_injective heq ▸ hy)
    · intro h x hxF hxA
      exact h ⟨x, hxF, rfl⟩ ⟨x, hxA, rfl⟩
  have hsub : lastJ 2 B ⊆ F ↔ revSet (lastJ 2 B) ⊆ revSet F := by
    constructor
    · exact Finset.image_subset_image
    · intro h x hx
      have := h (Finset.mem_image_of_mem _ hx)
      rcases Finset.mem_image.mp this with ⟨y, hy, hyx⟩
      exact Fin.rev_injective hyx ▸ hy
  rw [hne1, hne2, hdisj, hsub, revSet_card]
  tauto

lemma inYAB_iff_rev {n : ℕ} (A B F : Finset (Fin n)) :
    inYAB A B F ↔ inYAB (revSet B) (revSet A) (revSet F) := by
  unfold inYAB
  have h1 := isBLeaning_iff_rev A B F
  have h2 := isBLeaning_iff_rev (revSet B) (revSet A) (revSet F)
  rw [revSet_invol, revSet_invol, revSet_invol] at h2
  tauto

lemma isALeaning_ext_downset {n k : ℕ} {A B F G : Finset (Fin n)}
    (hk : 3 ≤ k) (hAc : A.card = k + 1) (hBc : B.card = k + 1)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b)
    (hFsub : F ⊆ A ∪ B) (hGsub : G ⊆ A ∪ B)
    (hFcard : F.card = k + 1) (hGcard : G.card = k + 1)
    (hle : coordLe F G)
    (hG : G = A ∨ isALeaning A B G) :
    F = A ∨ isALeaning A B F := by
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB; exact lt_irrefl x (hAB x hxA x hxB)
  have hFA_eq : F ∩ A = F.filter (· ≤ A.max' hAne) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨hxF, hxA⟩; exact ⟨hxF, Finset.le_max' A x hxA⟩
    · rintro ⟨hxF, hxle⟩
      rcases Finset.mem_union.mp (hFsub hxF) with hxA | hxB
      · exact ⟨hxF, hxA⟩
      · exfalso; exact not_lt_of_ge hxle (hAB _ (Finset.max'_mem A hAne) x hxB)
  have hGA_eq : G ∩ A = G.filter (· ≤ A.max' hAne) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨hxG, hxA⟩; exact ⟨hxG, Finset.le_max' A x hxA⟩
    · rintro ⟨hxG, hxle⟩
      rcases Finset.mem_union.mp (hGsub hxG) with hxA | hxB
      · exact ⟨hxG, hxA⟩
      · exfalso; exact not_lt_of_ge hxle (hAB _ (Finset.max'_mem A hAne) x hxB)
  have hA_card_le : (G ∩ A).card ≤ (F ∩ A).card := by
    rw [hFA_eq, hGA_eq]; exact hle.2 (A.max' hAne)
  have hsplit : ∀ S : Finset (Fin n), S ⊆ A ∪ B → (S ∩ A).card + (S ∩ B).card = S.card := by
    intro S hS
    rw [← Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisjAB)]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
    · intro hx; rcases Finset.mem_union.mp (hS hx) with hA | hB
      · exact Or.inl ⟨hx, hA⟩
      · exact Or.inr ⟨hx, hB⟩
  have hFB_le : (F ∩ B).card ≤ (G ∩ B).card := by
    have sF := hsplit F hFsub; have sG := hsplit G hGsub; omega
  by_cases hFB0 : (F ∩ B).card = 0
  · left
    have hFA_c : (F ∩ A).card = k + 1 := by have := hsplit F hFsub; omega
    have hFA_eq_A : F ∩ A = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact Finset.eq_of_subset_of_card_le (by rw [← hFA_eq_A]; exact Finset.inter_subset_left) (by omega) |>.symm
  · right
    have hG_alean : isALeaning A B G := by
      rcases hG with hGA | hG'
      · exfalso
        rw [hGA] at hFB_le
        have : (A ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisjAB)
        omega
      · exact hG'
    have hFB_ne : (F ∩ B).Nonempty := Finset.card_pos.mp (by omega)
    have hFA_ne : (F ∩ A).Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr hG_alean.1) hA_card_le)
    -- Disjointness from `lastJ 2 B`:
    have hL2_ne : (lastJ 2 B).Nonempty := Finset.card_pos.mp (by rw [lastJ_card (by omega)]; omega)
    have hF_disj : Disjoint F (lastJ 2 B) := by
      rw [Finset.disjoint_left]
      intro x hxF hxL
      let mB := (lastJ 2 B).min' hL2_ne
      have hmB_pos : 0 < mB.val := by
        have ha0 := Finset.min'_mem A hAne
        have : A.min' hAne < mB := hAB _ ha0 _ (lastJ_subset 2 B (Finset.min'_mem _ hL2_ne))
        exact lt_of_le_of_lt (Nat.zero_le _) this
      let t : Fin n := ⟨mB.val - 1, by omega⟩
      have hG_le_t : G.filter (· ≤ t) = G := by
        ext z; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hzG
        have hz_not : z ∉ lastJ 2 B := Finset.disjoint_left.mp hG_alean.2.2.1 hzG
        have hz_lt : z < mB := by
          rcases Finset.mem_union.mp (hGsub hzG) with hzA | hzB
          · exact hAB z hzA mB (lastJ_subset 2 B (Finset.min'_mem _ hL2_ne))
          · by_contra hnot
            have hmB_le : mB ≤ z := not_lt.mp hnot
            have hz_gt_lt : (B.filter (fun w => z < w)).card ≤ (B.filter (fun w => mB < w)).card :=
              Finset.card_le_card fun w hw =>
                Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, lt_of_le_of_lt hmB_le (Finset.mem_filter.mp hw).2⟩
            have hmB_in : mB ∈ lastJ 2 B := Finset.min'_mem _ hL2_ne
            have hmB_cnt := (mem_lastJ_iff_gt_count (lastJ_subset 2 B hmB_in)).mp hmB_in
            exact hz_not ((mem_lastJ_iff_gt_count hzB).mpr (lt_of_le_of_lt hz_gt_lt hmB_cnt))
        show z.val ≤ mB.val - 1; have : z.val < mB.val := hz_lt; omega
      have hF_le_t := hle.2 t
      rw [hG_le_t, hGcard] at hF_le_t
      have hF_eq : F.filter (· ≤ t) = F :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ F) (by omega)
      have hxF' : x ∈ F.filter (· ≤ t) := by rwa [hF_eq]
      have hx_le : x ≤ t := (Finset.mem_filter.mp hxF').2
      have hmB_le_x : mB ≤ x := Finset.min'_le _ x hxL
      have : x.val ≤ mB.val - 1 := hx_le
      have : mB.val ≤ x.val := hmB_le_x
      omega
    refine ⟨hFA_ne, hFB_ne, hF_disj, ?_⟩
    rcases hG_alean.2.2.2 with h12 | h1B
    · left
      have hF2_ne : (firstJ 2 A).Nonempty := Finset.card_pos.mp (by rw [firstJ_card (by omega)]; omega)
      let t := (firstJ 2 A).max' hF2_ne
      have hG_ge : 2 ≤ (G.filter (· ≤ t)).card := by
        rw [← firstJ_card (S := A) (by omega : 2 ≤ A.card)]
        exact Finset.card_le_card fun z hz =>
          Finset.mem_filter.mpr ⟨h12 hz, Finset.le_max' _ z hz⟩
      have hF_ge : 2 ≤ (F.filter (· ≤ t)).card := le_trans hG_ge (hle.2 t)
      have hF_sub : F.filter (· ≤ t) ⊆ firstJ 2 A := by
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzF, hzt⟩
        have hzA : z ∈ A := by
          rcases Finset.mem_union.mp (hFsub hzF) with hA | hB
          · exact hA
          · exfalso; exact not_lt_of_ge hzt (hAB t (firstJ_subset 2 A (Finset.max'_mem _ hF2_ne)) z hB)
        rw [mem_firstJ_iff_lt_count hzA]
        have ht_in : t ∈ firstJ 2 A := Finset.max'_mem _ hF2_ne
        have ht_cnt := (mem_firstJ_iff_lt_count (firstJ_subset 2 A ht_in)).mp ht_in
        have hsub : A.filter (· < z) ⊆ A.filter (· < t) := fun w hw =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, lt_of_lt_of_le (Finset.mem_filter.mp hw).2 hzt⟩
        exact lt_of_le_of_lt (Finset.card_le_card hsub) ht_cnt
      have hEq : F.filter (· ≤ t) = firstJ 2 A :=
        Finset.eq_of_subset_of_card_le hF_sub (by rw [firstJ_card (by omega)]; exact hF_ge)
      rw [← hEq]; exact Finset.filter_subset _ F
    · right; have := Finset.card_pos.mpr hFB_ne; omega

lemma isALeaning_packet_consistent {n k : ℕ} {A B H : Finset (Fin n)}
    (hk : 3 ≤ k) (hAc : A.card = k + 1) (hBc : B.card = k + 1)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b)
    (hHsub : H ⊆ A ∪ B) (hHcard : H.card = k + 2) :
    (∀ i ∈ H, ∀ j ∈ H, i < j → isALeaning A B (H.erase i) → isALeaning A B (H.erase j)) ∨
    (∀ i ∈ H, ∀ j ∈ H, i < j → isALeaning A B (H.erase j) → isALeaning A B (H.erase i)) := by
  by_cases hAH : A ⊆ H
  · -- H = insert b A for unique b ∈ B
    have hdiff : (H \ A).card = 1 := by rw [Finset.card_sdiff_of_subset hAH, hHcard, hAc]; omega
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hdiff
    have hbH : b ∈ H := (Finset.mem_sdiff.mp (hb_eq.symm ▸ Finset.mem_singleton_self b)).1
    have hbA : b ∉ A := (Finset.mem_sdiff.mp (hb_eq.symm ▸ Finset.mem_singleton_self b)).2
    have hbB : b ∈ B := (Finset.mem_union.mp (hHsub hbH)).resolve_left hbA
    have hH_eq : H = insert b A := by
      ext z; simp only [Finset.mem_insert]
      by_cases hzA : z ∈ A
      · simp [hzA, hAH hzA]
      · constructor
        · intro hzH; left
          have : z ∈ H \ A := Finset.mem_sdiff.mpr ⟨hzH, hzA⟩
          rwa [hb_eq, Finset.mem_singleton] at this
        · rintro (rfl | hzA'); exact hbH; exact absurd hzA' hzA
    have hmax_b : ∀ a ∈ A, a < b := fun a ha => hAB a ha b hbB
    by_cases hbL : b ∈ lastJ 2 B
    · left; intro i hi j hj hij hmi
      exfalso
      rcases Finset.mem_insert.mp (hH_eq ▸ hi) with rfl | hiA
      · have hjA : j ∈ A := (Finset.mem_insert.mp (hH_eq ▸ hj)).resolve_left (ne_of_gt hij)
        exact not_lt_of_gt hij (hmax_b j hjA)
      · have hb_er : b ∈ H.erase i := Finset.mem_erase.mpr ⟨ne_of_gt (hmax_b i hiA), hbH⟩
        exact Finset.disjoint_left.mp hmi.2.2.1 hb_er hbL
    · right; intro i hi j hj hij hmj
      rcases Finset.mem_insert.mp (hH_eq ▸ hi) with rfl | hiA
      · exfalso
        have hjA : j ∈ A := (Finset.mem_insert.mp (hH_eq ▸ hj)).resolve_left (ne_of_gt hij)
        exact not_lt_of_gt hij (hmax_b j hjA)
      · have hbi : b ≠ i := ne_of_gt (hmax_b i hiA)
        have hErB : (H.erase i) ∩ B = {b} := by
          ext z; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_singleton, hH_eq, Finset.mem_insert]
          constructor
          · rintro ⟨⟨_, rfl | hzA⟩, hzB⟩
            · rfl
            · exact absurd (hAB z hzA z hzB) (lt_irrefl z)
          · rintro rfl; exact ⟨⟨hbi, Or.inl rfl⟩, hbB⟩
        have hErA : (H.erase i) ∩ A = A.erase i := by
          ext z; simp only [Finset.mem_inter, Finset.mem_erase, hH_eq, Finset.mem_insert]
          constructor
          · rintro ⟨⟨hzi, _⟩, hzA⟩; exact ⟨hzi, hzA⟩
          · rintro ⟨hzi, hzA⟩; exact ⟨⟨hzi, Or.inr hzA⟩, hzA⟩
        refine ⟨?_, ?_, ?_, Or.inr (by rw [hErB, Finset.card_singleton])⟩
        · rw [hErA]; exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hiA, hAc]; omega)
        · rw [hErB]; exact Finset.singleton_nonempty b
        · rw [Finset.disjoint_left]; intro z hz1 hz2
          have hzB : z ∈ B := lastJ_subset 2 B hz2
          have hz_eq : z = b := Finset.mem_singleton.mp (hErB ▸ Finset.mem_inter.mpr ⟨hz1, hzB⟩)
          exact hbL (hz_eq ▸ hz2)
  · -- A is NOT a subset of H, so no facet of H equals A; apply `isALeaning_ext_downset`!
    left; intro i hi j hj hij hmi
    have hF_ne_A : H.erase j ≠ A := fun heq => hAH (heq ▸ Finset.erase_subset j H)
    have hdown := isALeaning_ext_downset hk hAc hBc hAB
      (Finset.Subset.trans (Finset.erase_subset j H) hHsub)
      (Finset.Subset.trans (Finset.erase_subset i H) hHsub)
      (by rw [Finset.card_erase_of_mem hj, hHcard]; omega)
      (by rw [Finset.card_erase_of_mem hi, hHcard]; omega)
      (coordLe_erase_of_lt hi hj hij) (Or.inr hmi)
    exact hdown.resolve_left hF_ne_A

lemma no_packet_both_leaning {n k : ℕ} {A B H : Finset (Fin n)}
    (hk : 3 ≤ k) (hAc : A.card = k + 1) (hBc : B.card = k + 1)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b)
    (hHsub : H ⊆ A ∪ B) (hHcard : H.card = k + 2)
    {i j : Fin n} (hi : i ∈ H) (hj : j ∈ H) :
    ¬ (isALeaning A B (H.erase i) ∧ isBLeaning A B (H.erase j)) := by
  rintro ⟨hA, hB⟩
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB; exact lt_irrefl x (hAB x hxA x hxB)
  have hHA_no_f2 : ¬ firstJ 2 A ⊆ H.erase i := by
    intro hsub
    have hcard2 : (firstJ 2 A).card = 2 := firstJ_card (by omega)
    have hle1 : (H ∩ firstJ 2 A).card ≤ 1 := by
      have hsub' : H ∩ firstJ 2 A ⊆ {j} := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzH, hz2⟩
        rw [Finset.mem_singleton]
        by_contra hzj
        exact Finset.disjoint_left.mp hB.2.2.1 (Finset.mem_erase.mpr ⟨hzj, hzH⟩) hz2
      exact le_trans (Finset.card_le_card hsub') (by simp)
    have hge2 : (firstJ 2 A).card ≤ (H ∩ firstJ 2 A).card :=
      Finset.card_le_card fun z hz => Finset.mem_inter.mpr ⟨Finset.erase_subset i H (hsub hz), hz⟩
    omega
  have hHB_no_l2 : ¬ lastJ 2 B ⊆ H.erase j := by
    intro hsub
    have hcard2 : (lastJ 2 B).card = 2 := lastJ_card (by omega)
    have hle1 : (H ∩ lastJ 2 B).card ≤ 1 := by
      have hsub' : H ∩ lastJ 2 B ⊆ {i} := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzH, hz2⟩
        rw [Finset.mem_singleton]
        by_contra hzi
        exact Finset.disjoint_left.mp hA.2.2.1 (Finset.mem_erase.mpr ⟨hzi, hzH⟩) hz2
      exact le_trans (Finset.card_le_card hsub') (by simp)
    have hge2 : (lastJ 2 B).card ≤ (H ∩ lastJ 2 B).card :=
      Finset.card_le_card fun z hz => Finset.mem_inter.mpr ⟨Finset.erase_subset j H (hsub hz), hz⟩
    omega
  have hHB1 : (H.erase i ∩ B).card = 1 := hA.2.2.2.resolve_left hHA_no_f2
  have hHA1 : (H.erase j ∩ A).card = 1 := hB.2.2.2.resolve_left hHB_no_l2
  have hHB_le2 : (H ∩ B).card ≤ 2 := by
    have : H ∩ B ⊆ insert i (H.erase i ∩ B) := by
      intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzH, hzB⟩
      by_cases hzi : z = i
      · subst hzi; exact Finset.mem_insert_self z _
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hzi, hzH⟩, hzB⟩)
    exact le_trans (Finset.card_le_card this) (le_trans (Finset.card_insert_le _ _) (by omega))
  have hHA_le2 : (H ∩ A).card ≤ 2 := by
    have : H ∩ A ⊆ insert j (H.erase j ∩ A) := by
      intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzH, hzA⟩
      by_cases hzj : z = j
      · subst hzj; exact Finset.mem_insert_self z _
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hzj, hzH⟩, hzA⟩)
    exact le_trans (Finset.card_le_card this) (le_trans (Finset.card_insert_le _ _) (by omega))
  have hsum : (H ∩ A).card + (H ∩ B).card = H.card := by
    rw [← Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisjAB)]
    congr 1; ext z; simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
    · intro hz; rcases Finset.mem_union.mp (hHsub hz) with h1 | h2
      · exact Or.inl ⟨hz, h1⟩
      · exact Or.inr ⟨hz, h2⟩
  omega

lemma inYAB_packet_consistent {n k : ℕ} {A B H : Finset (Fin n)}
    (hk : 3 ≤ k) (hAc : A.card = k + 1) (hBc : B.card = k + 1)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b)
    (hHsub : H ⊆ A ∪ B) (hHcard : H.card = k + 2) :
    (∀ i ∈ H, ∀ j ∈ H, i < j → inYAB A B (H.erase i) → inYAB A B (H.erase j)) ∨
    (∀ i ∈ H, ∀ j ∈ H, i < j → inYAB A B (H.erase j) → inYAB A B (H.erase i)) := by
  have hAcons := isALeaning_packet_consistent hk hAc hBc hAB hHsub hHcard
  have hBcons :
      (∀ i ∈ H, ∀ j ∈ H, i < j → isBLeaning A B (H.erase i) → isBLeaning A B (H.erase j)) ∨
      (∀ i ∈ H, ∀ j ∈ H, i < j → isBLeaning A B (H.erase j) → isBLeaning A B (H.erase i)) := by
    have hABr : ∀ a ∈ revSet B, ∀ b ∈ revSet A, a < b := by
      intro a ha b hb
      rcases Finset.mem_image.mp ha with ⟨b0, hb0, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨a0, ha0, rfl⟩
      exact Fin.rev_lt_rev.mpr (hAB a0 ha0 b0 hb0)
    have hHsub' : revSet H ⊆ revSet B ∪ revSet A := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      rcases Finset.mem_union.mp (hHsub hy) with h1 | h2
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h1)
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h2)
    rcases isALeaning_packet_consistent hk (revSet_card B ▸ hBc) (revSet_card A ▸ hAc)
        hABr hHsub' (revSet_card H ▸ hHcard) with h1 | h2
    · right; intro i hi j hj hij hmj
      rw [isBLeaning_iff_rev, revSet_erase] at hmj ⊢
      exact h1 (Fin.rev j) (Finset.mem_image_of_mem _ hj) (Fin.rev i) (Finset.mem_image_of_mem _ hi)
        (Fin.rev_lt_rev.mpr hij) hmj
    · left; intro i hi j hj hij hmi
      rw [isBLeaning_iff_rev, revSet_erase] at hmi ⊢
      exact h2 (Fin.rev j) (Finset.mem_image_of_mem _ hj) (Fin.rev i) (Finset.mem_image_of_mem _ hi)
        (Fin.rev_lt_rev.mpr hij) hmi
  by_cases hexA : ∃ i ∈ H, isALeaning A B (H.erase i)
  · rcases hexA with ⟨i0, hi0, hA0⟩
    have hnoB : ∀ j ∈ H, ¬ isBLeaning A B (H.erase j) := fun j hj hBj =>
      no_packet_both_leaning hk hAc hBc hAB hHsub hHcard hi0 hj ⟨hA0, hBj⟩
    rcases hAcons with h1 | h2
    · right; intro i hi j hj hij hYj
      refine ⟨fun hAi => hYj.1 (h1 i hi j hj hij hAi), hnoB i hi⟩
    · left; intro i hi j hj hij hYi
      refine ⟨fun hAj => hYi.1 (h2 i hi j hj hij hAj), hnoB j hj⟩
  · push Not at hexA
    rcases hBcons with h1 | h2
    · right; intro i hi j hj hij hYj
      refine ⟨hexA i hi, fun hBi => hYj.2 (h1 i hi j hj hij hBi)⟩
    · left; intro i hi j hj hij hYi
      refine ⟨hexA j hj, fun hBj => hYi.2 (h2 i hi j hj hij hBj)⟩

lemma flipOrder_to_chain {n k : ℕ} {X Y : Consistent n k} (h : flipOrder X Y) :
    ∃ (len : ℕ) (γ : Fin (len + 1) → Consistent n k),
      γ 0 = X ∧ γ (Fin.last len) = Y ∧
      ∀ s : Fin len, elementaryFlip (γ s.castSucc) (γ s.succ) := by
  induction h with
  | refl =>
    exact ⟨0, fun _ => X, rfl, rfl, fun s => Fin.elim0 s⟩
  | @tail B C _ hBC ih =>
    rcases ih with ⟨len, γ, h0, hlast, hstep⟩
    refine ⟨len + 1, fun i => if h : i.val ≤ len then γ ⟨i.val, Nat.lt_succ_of_le h⟩ else C,
      ?_, ?_, ?_⟩
    · simp [h0]
    · simp [Fin.last]
    · intro s
      have hs1 : s.castSucc.val ≤ len := Nat.le_of_lt_succ s.isLt
      simp only [hs1, ↓reduceDIte]
      by_cases hsl : s.val + 1 ≤ len
      · have hs_lt : s.val < len := by omega
        simp only [Fin.val_succ, hsl, ↓reduceDIte]
        exact hstep ⟨s.val, hs_lt⟩
      · have hs_eq : s.val = len := by omega
        simp only [Fin.val_succ, hsl, ↓reduceDIte]
        have hfin : (⟨s.castSucc.val, Nat.lt_succ_of_le hs1⟩ : Fin (len + 1)) = Fin.last len := Fin.ext hs_eq
        rw [hfin, hlast]
        exact hBC

lemma eq_of_add_mod_eq {m t r1 r2 : ℕ} (h1 : r1 < m) (h2 : r2 < m)
    (hmod : (t + r1) % m = (t + r2) % m) : r1 = r2 := by
  have hd1 := Nat.div_add_mod (t + r1) m
  have hd2 := Nat.div_add_mod (t + r2) m
  set q1 := (t + r1) / m
  set q2 := (t + r2) / m
  have hq : q1 = q2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : m * (q1 + 1) ≤ m * q2 := Nat.mul_le_mul_left m hlt
      nlinarith
    · have : m * (q2 + 1) ≤ m * q1 := Nat.mul_le_mul_left m hgt
      nlinarith
  rw [hq, hmod] at hd1
  omega

/-- Lemma 18 (directly for any global consistent families whose restriction to `A ∪ B` is
`({A, B}, Y_AB)`): there is no flip path from `X` to `Y`. -/
lemma not_flipOrder_of_local_gap {n k : ℕ} {A B : Finset (Fin n)}
    (hk : 3 ≤ k) (hAc : A.card = k + 1) (hBc : B.card = k + 1)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b)
    {X Y : Consistent n k}
    (hX_loc : ∀ F ⊆ A ∪ B, F.card = k + 1 → (F ∈ X.val ↔ F = A ∨ F = B))
    (hY_loc : ∀ F ⊆ A ∪ B, F.card = k + 1 → (F ∈ Y.val ↔ inYAB A B F)) :
    ¬ flipOrder X Y := by
  classical
  intro hflip
  obtain ⟨len, γ, hγ0, hγlast, hγstep⟩ := flipOrder_to_chain hflip
  have hγ_mono : ∀ {s1 s2 : Fin (len + 1)}, s1 ≤ s2 → (γ s1).val ⊆ (γ s2).val := by
    intro s1 s2 h12
    have hgen : ∀ d : ℕ, ∀ (a : Fin (len + 1)) (h : a.val + d ≤ len),
        (γ a).val ⊆ (γ ⟨a.val + d, Nat.lt_succ_of_le h⟩).val := by
      intro d
      induction d with
      | zero => intro a _; exact Finset.Subset.refl _
      | succ d ih =>
        intro a ha
        have hprev := ih a (by omega)
        have hst := hγstep ⟨a.val + d, by omega⟩
        rcases hst with ⟨T, _, hEq⟩
        intro z hz
        have : z ∈ (γ ⟨a.val + d, by omega⟩).val := hprev hz
        show z ∈ (γ (⟨a.val + d, by omega⟩ : Fin len).succ).val
        rw [hEq]; exact Finset.mem_insert_of_mem this
    have := hgen (s2.val - s1.val) s1 (by have : s1.val ≤ s2.val := h12; omega)
    have hfin : (⟨s1.val + (s2.val - s1.val), by have : s1.val ≤ s2.val := h12; omega⟩ : Fin (len + 1)) = s2 :=
      Fin.ext (by dsimp; have : s1.val ≤ s2.val := h12; omega)
    rwa [hfin] at this
  have htime_ex : ∀ F ∈ Y.val, ∃ s : ℕ, ∃ hs : s ≤ len, F ∈ (γ ⟨s, Nat.lt_succ_of_le hs⟩).val :=
    fun F hF => ⟨len, le_rfl, hγlast.symm ▸ hF⟩
  let time : Finset (Fin n) → ℕ := fun F =>
    if h : F ∈ Y.val then Nat.find (htime_ex F h) else 0
  have htime_spec : ∀ F (hF : F ∈ Y.val),
      ∃ hs : time F ≤ len, F ∈ (γ ⟨time F, Nat.lt_succ_of_le hs⟩).val := by
    intro F hF
    simp only [time, dif_pos hF]
    exact Nat.find_spec (htime_ex F hF)
  have htime_min : ∀ F (hF : F ∈ Y.val) (s : ℕ) (hs : s ≤ len),
      F ∈ (γ ⟨s, Nat.lt_succ_of_le hs⟩).val → time F ≤ s := by
    intro F hF s hs hmem
    simp only [time, dif_pos hF]
    exact Nat.find_min' (htime_ex F hF) ⟨hs, hmem⟩
  have htime_ne : ∀ {F G : Finset (Fin n)}, F ∈ Y.val → G ∈ Y.val →
      F ∉ X.val → G ∉ X.val → F ≠ G → time F ≠ time G := by
    intro F G hFY hGY hFX hGX hne heq
    obtain ⟨hsF, hmemF⟩ := htime_spec F hFY
    obtain ⟨hsG, hmemG⟩ := htime_spec G hGY
    have hpos : 0 < time F := by
      by_contra h0
      have hz : time F = 0 := by omega
      have h0' : (⟨time F, Nat.lt_succ_of_le hsF⟩ : Fin (len + 1)) = 0 := Fin.ext hz
      rw [h0', hγ0] at hmemF; exact hFX hmemF
    let prev : Fin len := ⟨time F - 1, by omega⟩
    have hnotF : F ∉ (γ prev.castSucc).val := by
      intro h
      have hle := htime_min F hFY prev.val (by omega) h
      simp [prev] at hle; omega
    have hnotG : G ∉ (γ prev.castSucc).val := by
      intro h
      have hle := htime_min G hGY prev.val (by omega) h
      simp [prev] at hle; omega
    rcases hγstep prev with ⟨T, _, hEq⟩
    have hsuccF : (⟨time F, Nat.lt_succ_of_le hsF⟩ : Fin (len + 1)) = prev.succ := by
      ext; simp [prev]; omega
    have hsuccG : (⟨time G, Nat.lt_succ_of_le hsG⟩ : Fin (len + 1)) = prev.succ := by
      ext; simp [prev, ← heq]; omega
    rw [hsuccF, hEq, Finset.mem_insert] at hmemF
    rw [hsuccG, hEq, Finset.mem_insert] at hmemG
    exact hne ((hmemF.resolve_right hnotF).trans (hmemG.resolve_right hnotG).symm)
  -- Packet forcing lemmas!
  have hforce_fwd : ∀ {H : Finset (Fin n)} {i j : Fin n},
      H.card = k + 2 → i ∈ H → j ∈ H → i < j →
      H.erase j ∈ Y.val → H.erase i ∈ Y.val →
      H.erase j ∉ X.val → H.erase i ∉ X.val →
      ((∃ a ∈ H, j < a ∧ H.erase a ∈ X.val) ∨ (∃ a ∈ H, a < i ∧ H.erase a ∉ Y.val)) →
      time (H.erase j) < time (H.erase i) := by
    intro H i j hHc hi hj hij hFj hFi hnXj hnXi hcond
    have hne : H.erase j ≠ H.erase i := by
      intro heq
      have : i ∈ H.erase j := Finset.mem_erase.mpr ⟨ne_of_lt hij, hi⟩
      rw [heq] at this; exact (Finset.mem_erase.mp this).1 rfl
    obtain ⟨hs, hmem⟩ := htime_spec (H.erase i) hFi
    have hFj_in : H.erase j ∈ (γ ⟨time (H.erase i), Nat.lt_succ_of_le hs⟩).val := by
      set Z := γ ⟨time (H.erase i), Nat.lt_succ_of_le hs⟩
      have hXZ : X.val ⊆ Z.val := hγ0 ▸ hγ_mono (Fin.zero_le _)
      have hZY : Z.val ⊆ Y.val := hγlast ▸ hγ_mono (by show time (H.erase i) ≤ len; exact hs)
      rcases hcond with ⟨a, haH, hja, haX⟩ | ⟨a, haH, hai, haY⟩
      · rcases Z.property.2 H hHc with h1 | h2
        · exact h1 i hi j hj hij hmem
        · exact h2 j hj a haH hja (hXZ haX)
      · rcases Z.property.2 H hHc with h1 | h2
        · exact h1 i hi j hj hij hmem
        · exfalso; exact haY (hZY (h2 a haH i hi hai hmem))
    have hle := htime_min (H.erase j) hFj (time (H.erase i)) hs hFj_in
    exact lt_of_le_of_ne hle (htime_ne hFj hFi hnXj hnXi hne)
  have hforce_bwd : ∀ {H : Finset (Fin n)} {i j : Fin n},
      H.card = k + 2 → i ∈ H → j ∈ H → i < j →
      H.erase j ∈ Y.val → H.erase i ∈ Y.val →
      H.erase j ∉ X.val → H.erase i ∉ X.val →
      ((∃ a ∈ H, a < i ∧ H.erase a ∈ X.val) ∨ (∃ a ∈ H, j < a ∧ H.erase a ∉ Y.val)) →
      time (H.erase i) < time (H.erase j) := by
    intro H i j hHc hi hj hij hFj hFi hnXj hnXi hcond
    have hne : H.erase i ≠ H.erase j := by
      intro heq
      have : j ∈ H.erase i := Finset.mem_erase.mpr ⟨ne_of_gt hij, hj⟩
      rw [heq] at this; exact (Finset.mem_erase.mp this).1 rfl
    obtain ⟨hs, hmem⟩ := htime_spec (H.erase j) hFj
    have hFi_in : H.erase i ∈ (γ ⟨time (H.erase j), Nat.lt_succ_of_le hs⟩).val := by
      set Z := γ ⟨time (H.erase j), Nat.lt_succ_of_le hs⟩
      have hXZ : X.val ⊆ Z.val := hγ0 ▸ hγ_mono (Fin.zero_le _)
      have hZY : Z.val ⊆ Y.val := hγlast ▸ hγ_mono (by show time (H.erase j) ≤ len; exact hs)
      rcases hcond with ⟨a, haH, hai, haX⟩ | ⟨a, haH, hja, haY⟩
      · rcases Z.property.2 H hHc with h1 | h2
        · exact h1 a haH i hi hai (hXZ haX)
        · exact h2 i hi j hj hij hmem
      · rcases Z.property.2 H hHc with h1 | h2
        · exfalso; exact haY (hZY (h1 j hj a haH hja hmem))
        · exact h2 i hi j hj hij hmem
    have hle := htime_min (H.erase i) hFi (time (H.erase j)) hs hFi_in
    exact lt_of_le_of_ne hle (htime_ne hFi hFj hnXi hnXj hne)
  -- Construct the sorted elements a_0 < ... < a_k of A and b_0 < ... < b_k of B
  let la := A.sort (· ≤ ·)
  let lb := B.sort (· ≤ ·)
  have hla_len : la.length = k + 1 := by simp [la, hAc]
  have hlb_len : lb.length = k + 1 := by simp [lb, hBc]
  let a : Fin (k + 1) → Fin n := fun i => la[i.val]'(by omega)
  let b : Fin (k + 1) → Fin n := fun i => lb[i.val]'(by omega)
  have ha_mem : ∀ i, a i ∈ A := fun i => (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hb_mem : ∀ i, b i ∈ B := fun i => (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have ha_strict : StrictMono a := fun i j hij => sort_getElem_lt A _ _ hij
  have hb_strict : StrictMono b := fun i j hij => sort_getElem_lt B _ _ hij
  have ha_ab : ∀ i j, a i < b j := fun i j => hAB (a i) (ha_mem i) (b j) (hb_mem j)
  have hfirst2A : firstJ 2 A = {a ⟨0, by omega⟩, a ⟨1, by omega⟩} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have hx' : x ∈ la.take 2 := List.mem_toFinset.mp hx
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx'
      rw [List.length_take, hla_len] at hidx
      rw [List.getElem_take]
      have h01 : idx = 0 ∨ idx = 1 := by omega
      rcases h01 with rfl | rfl <;> simp [a]
    · rw [Finset.card_pair (ne_of_lt (ha_strict (show (⟨0, by omega⟩ : Fin (k + 1)) < ⟨1, by omega⟩ by
        show 0 < 1; omega))), firstJ_card (by omega)]
  have hlast2B : lastJ 2 B = {b ⟨k - 1, by omega⟩, b ⟨k, by omega⟩} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have hx' : x ∈ lb.drop (B.card - 2) := List.mem_toFinset.mp hx
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx'
      rw [List.length_drop, hlb_len, hBc] at hidx
      rw [List.getElem_drop]
      have h01 : idx = 0 ∨ idx = 1 := by omega
      rcases h01 with rfl | rfl
      · simp only [Finset.mem_insert, Finset.mem_singleton]; left
        congr 1; simp [hBc]
      · simp only [Finset.mem_insert, Finset.mem_singleton]; right
        congr 1; simp [hBc]; omega
    · rw [Finset.card_pair (ne_of_lt (hb_strict (show (⟨k - 1, by omega⟩ : Fin (k + 1)) < ⟨k, by omega⟩ by
        show k - 1 < k; omega))), lastJ_card (by omega)]
  -- Cyclic sequence `seq : ℕ → Fin n` of length `2 * k`:
  -- `0 .. k-1`: `a 1, a 2, ..., a k`
  -- `k .. 2k-1`: `b (k-1), b (k-2), ..., b 0`
  let seq : ℕ → Fin n := fun t =>
    let r := t % (2 * k)
    if h : r < k then a ⟨r + 1, by omega⟩ else b ⟨2 * k - 1 - r, by omega⟩
  have hseq_inj : ∀ r1 r2 : ℕ, r1 < 2 * k → r2 < 2 * k → seq r1 = seq r2 → r1 = r2 := by
    intro r1 r2 h1 h2 heq
    simp only [seq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq
    split_ifs at heq with hr1 hr2 hr2
    · have := ha_strict.injective heq; simp at this; omega
    · exact absurd heq (ne_of_lt (ha_ab _ _))
    · exact absurd heq (ne_of_gt (ha_ab _ _))
    · have := hb_strict.injective heq; simp at this; omega
  have hseq_ne_a0 : ∀ t : ℕ, seq t ≠ a ⟨0, by omega⟩ := by
    intro t; simp only [seq]
    split_ifs with hr
    · exact ne_of_gt (ha_strict (show (⟨0, by omega⟩ : Fin (k + 1)) < ⟨t % (2 * k) + 1, by omega⟩ by
        show 0 < t % (2 * k) + 1; omega))
    · exact ne_of_gt (ha_ab _ _)
  have hseq_ne_bk : ∀ t : ℕ, seq t ≠ b ⟨k, by omega⟩ := by
    intro t; simp only [seq]
    split_ifs with hr
    · exact ne_of_lt (ha_ab _ _)
    · exact ne_of_lt (hb_strict (show (⟨2 * k - 1 - t % (2 * k), by omega⟩ : Fin (k + 1)) < ⟨k, by omega⟩ by
        show 2 * k - 1 - t % (2 * k) < k; omega))
  have hseq_mem_AB : ∀ t : ℕ, seq t ∈ A ∪ B := by
    intro t; simp only [seq]
    split_ifs
    · exact Finset.mem_union_left _ (ha_mem _)
    · exact Finset.mem_union_right _ (hb_mem _)
  -- Define C t for t : ℕ (periodic mod 2k)
  let C : ℕ → Finset (Fin n) := fun t =>
    insert (a ⟨0, by omega⟩) (insert (b ⟨k, by omega⟩) ((Finset.range (k - 1)).image (fun r => seq (t + r))))
  have hC_sub : ∀ t, C t ⊆ A ∪ B := by
    intro t z hz
    rcases Finset.mem_insert.mp hz with rfl | hz1
    · exact Finset.mem_union_left _ (ha_mem _)
    · rcases Finset.mem_insert.mp hz1 with rfl | hz2
      · exact Finset.mem_union_right _ (hb_mem _)
      · rcases Finset.mem_image.mp hz2 with ⟨r, _, rfl⟩; exact hseq_mem_AB _
  have hC_card : ∀ t, (C t).card = k + 1 := by
    intro t
    have hinj : Set.InjOn (fun r => seq (t + r)) (Finset.range (k - 1) : Set ℕ) := by
      intro r1 hr1 r2 hr2 heq
      rw [Finset.mem_coe, Finset.mem_range] at hr1 hr2
      have h1 : (t + r1) % (2 * k) = (t + r2) % (2 * k) := by
        apply hseq_inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
        simpa [seq] using heq
      exact eq_of_add_mod_eq (by omega) (by omega) h1
    have hnot1 : a ⟨0, by omega⟩ ∉ insert (b ⟨k, by omega⟩) ((Finset.range (k - 1)).image (fun r => seq (t + r))) := by
      intro h; rcases Finset.mem_insert.mp h with h1 | h2
      · exact ne_of_lt (ha_ab _ _) h1
      · rcases Finset.mem_image.mp h2 with ⟨r, _, hr⟩; exact hseq_ne_a0 _ hr
    have hnot2 : b ⟨k, by omega⟩ ∉ (Finset.range (k - 1)).image (fun r => seq (t + r)) := by
      intro h; rcases Finset.mem_image.mp h with ⟨r, _, hr⟩; exact hseq_ne_bk _ hr
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
      Finset.card_image_of_injOn hinj, Finset.card_range]
    omega
  have hC_inY : ∀ t, C t ∈ Y.val := by
    intro t
    rw [hY_loc (C t) (hC_sub t) (hC_card t)]
    refine ⟨fun hAL => ?_, fun hBL => ?_⟩
    · exact Finset.disjoint_left.mp hAL.2.2.1
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (hlast2B.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · exact Finset.disjoint_left.mp hBL.2.2.1
        (Finset.mem_insert_self _ _)
        (hfirst2A.symm ▸ Finset.mem_insert_self _ _)
  have hC_notX : ∀ t, C t ∉ X.val := by
    intro t hmem
    rw [hX_loc (C t) (hC_sub t) (hC_card t)] at hmem
    rcases hmem with hA_eq | hB_eq
    · have hmemA : b ⟨k, by omega⟩ ∈ C t := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      rw [hA_eq] at hmemA
      exact lt_irrefl _ (hAB _ hmemA _ (hb_mem _))
    · have hmemB : a ⟨0, by omega⟩ ∈ C t := Finset.mem_insert_self _ _
      rw [hB_eq] at hmemB
      exact lt_irrefl _ (hAB _ (ha_mem _) _ hmemB)
  have hC_step : ∀ t, t < 2 * k → time (C t) < time (C (t + 1)) := by
    intro t ht
    let H : Finset (Fin n) := insert (a ⟨0, by omega⟩) (insert (b ⟨k, by omega⟩)
      ((Finset.range k).image (fun r => seq (t + r))))
    have hinjH : Set.InjOn (fun r => seq (t + r)) (Finset.range k : Set ℕ) := by
      intro r1 hr1 r2 hr2 heq
      rw [Finset.mem_coe, Finset.mem_range] at hr1 hr2
      have h1 := hseq_inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (by simpa [seq] using heq)
      exact eq_of_add_mod_eq (by omega) (by omega) h1
    have hH_card : H.card = k + 2 := by
      have hnot1 : a ⟨0, by omega⟩ ∉ insert (b ⟨k, by omega⟩) ((Finset.range k).image (fun r => seq (t + r))) := by
        intro h; rcases Finset.mem_insert.mp h with h1 | h2
        · exact ne_of_lt (ha_ab _ _) h1
        · rcases Finset.mem_image.mp h2 with ⟨r, _, hr⟩; exact hseq_ne_a0 _ hr
      have hnot2 : b ⟨k, by omega⟩ ∉ (Finset.range k).image (fun r => seq (t + r)) := by
        intro h; rcases Finset.mem_image.mp h with ⟨r, _, hr⟩; exact hseq_ne_bk _ hr
      rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
        Finset.card_image_of_injOn hinjH, Finset.card_range]
    have hH_sub : H ⊆ A ∪ B := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact Finset.mem_union_left _ (ha_mem _)
      · rcases Finset.mem_insert.mp hz1 with rfl | hz2
        · exact Finset.mem_union_right _ (hb_mem _)
        · rcases Finset.mem_image.mp hz2 with ⟨r, _, rfl⟩; exact hseq_mem_AB _
    have hH_er_last : H.erase (seq (t + (k - 1))) = C t := by
      ext z
      simp only [H, C, Finset.mem_erase, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hne, rfl | rfl | ⟨r, hr, rfl⟩⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · refine Or.inr (Or.inr ⟨r, ?_, rfl⟩)
          have : r ≠ k - 1 := fun h => hne (by rw [h])
          omega
      · rintro (rfl | rfl | ⟨r, hr, rfl⟩)
        · exact ⟨(hseq_ne_a0 _).symm, Or.inl rfl⟩
        · exact ⟨(hseq_ne_bk _).symm, Or.inr (Or.inl rfl)⟩
        · refine ⟨fun heq => ?_, Or.inr (Or.inr ⟨r, by omega, rfl⟩)⟩
          have := hinjH (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega : r < k)))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega : k - 1 < k))) heq
          omega
    have hH_er_first : H.erase (seq t) = C (t + 1) := by
      ext z
      simp only [H, C, Finset.mem_erase, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hne, rfl | rfl | ⟨r, hr, rfl⟩⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · have hr0 : r ≠ 0 := fun h => hne (by rw [h, add_zero])
          refine Or.inr (Or.inr ⟨r - 1, by omega, ?_⟩)
          congr 1; omega
      · rintro (rfl | rfl | ⟨r, hr, rfl⟩)
        · exact ⟨(hseq_ne_a0 _).symm, Or.inl rfl⟩
        · exact ⟨(hseq_ne_bk _).symm, Or.inr (Or.inl rfl)⟩
        · refine ⟨fun heq => ?_, Or.inr (Or.inr ⟨r + 1, by omega, by congr 1; omega⟩)⟩
          have := hinjH (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega : r + 1 < k)))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega : 0 < k)))
            (by dsimp only; rw [show t + (r + 1) = t + 1 + r by omega, Nat.add_zero]; exact heq)
          omega
    have hs0_H : seq t ∈ H :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩))
    have hsk_H : seq (t + (k - 1)) ∈ H :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩))
    by_cases ht0 : t = 0
    · subst ht0
      -- `H = insert (b k) A`: `seq 0 = a 1`, `seq (k-1) = a k`, `a 1 < a k < b k`, and `H.erase (b k) = A ∈ X`!
      have hlt : seq 0 < seq (0 + (k - 1)) := by
        simp only [seq, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 0 < 2 * k),
          Nat.mod_eq_of_lt (by omega : k - 1 < 2 * k),
          show (0 : ℕ) < k by omega, show k - 1 < k by omega, ↓reduceDIte]
        exact ha_strict (show (⟨0 + 1, by omega⟩ : Fin (k + 1)) < ⟨k - 1 + 1, by omega⟩ by show 1 < k - 1 + 1; omega)
      have hlt_b : seq (0 + (k - 1)) < b ⟨k, by omega⟩ := by
        simp only [seq, Nat.zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < 2 * k),
          show k - 1 < k by omega, ↓reduceDIte]
        exact ha_ab _ _
      have hHer_bk : H.erase (b ⟨k, by omega⟩) = A := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          rcases Finset.mem_erase.mp hz with ⟨hne, hzH⟩
          rcases Finset.mem_insert.mp hzH with rfl | hz1
          · exact ha_mem _
          · rcases Finset.mem_insert.mp hz1 with rfl | hz2
            · exact absurd rfl hne
            · rcases Finset.mem_image.mp hz2 with ⟨r, hr, rfl⟩
              rw [Finset.mem_range] at hr
              simp only [seq, Nat.zero_add, Nat.mod_eq_of_lt (by omega : r < 2 * k), hr, ↓reduceDIte]
              exact ha_mem _
        · rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hH_card, hAc]; omega
      rw [← hH_er_last, ← hH_er_first]
      exact hforce_fwd hH_card hs0_H hsk_H hlt
        (hH_er_last ▸ hC_inY 0) (hH_er_first ▸ hC_inY 1)
        (hH_er_last ▸ hC_notX 0) (hH_er_first ▸ hC_notX 1)
        (Or.inl ⟨b ⟨k, by omega⟩, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hlt_b,
          hHer_bk ▸ (hX_loc A Finset.subset_union_left hAc).mpr (Or.inl rfl)⟩)
    · by_cases htk : t < k
      · -- `1 ≤ t ≤ k - 1`: `seq t = a (t + 1) < b (...) = seq (t + k - 1)`,
        -- and `H.erase (a 0)` is B-leaning (not in Y)!
        have hlt : seq t < seq (t + (k - 1)) := by
          simp only [seq, Nat.mod_eq_of_lt (by omega : t < 2 * k),
            Nat.mod_eq_of_lt (by omega : t + (k - 1) < 2 * k),
            htk, show ¬ t + (k - 1) < k by omega, ↓reduceDIte]
          exact ha_ab _ _
        have ha0_lt : a ⟨0, by omega⟩ < seq t := by
          simp only [seq, Nat.mod_eq_of_lt (by omega : t < 2 * k), htk, ↓reduceDIte]
          exact ha_strict (show (⟨0, by omega⟩ : Fin (k + 1)) < ⟨t + 1, by omega⟩ by show 0 < t + 1; omega)
        have ha0_notY : H.erase (a ⟨0, by omega⟩) ∉ Y.val := by
          rw [hY_loc _ (Finset.Subset.trans (Finset.erase_subset _ H) hH_sub)
            (by rw [Finset.card_erase_of_mem (Finset.mem_insert_self _ _), hH_card]; omega)]
          intro hY; apply hY.2
          have hdisj : Disjoint (H.erase (a ⟨0, by omega⟩)) (firstJ 2 A) := by
            rw [hfirst2A, Finset.disjoint_left]
            intro z hz hz2
            rcases Finset.mem_erase.mp hz with ⟨hz_a0, hzH⟩
            rcases Finset.mem_insert.mp hz2 with rfl | hz1
            · exact hz_a0 rfl
            · rw [Finset.mem_singleton.mp hz1] at hzH
              rcases Finset.mem_insert.mp hzH with h | hzH1
              · exact ne_of_lt (ha_strict (show (⟨0, by omega⟩ : Fin (k + 1)) < ⟨1, by omega⟩ by
                  show 0 < 1; omega)) h.symm
              · rcases Finset.mem_insert.mp hzH1 with h | hzH2
                · exact ne_of_lt (ha_ab _ _) h
                · rcases Finset.mem_image.mp hzH2 with ⟨r, hr, hreq⟩
                  rw [Finset.mem_range] at hr
                  have := hseq_inj _ 0 (Nat.mod_lt _ (by omega)) (by omega)
                    (by simpa [seq, show (0 : ℕ) < k by omega] using hreq)
                  have hlt2k : t + r < 2 * k := by omega
                  rw [Nat.mod_eq_of_lt hlt2k] at this
                  omega
          have hl2_sub : lastJ 2 B ⊆ H.erase (a ⟨0, by omega⟩) := by
            rw [hlast2B]; intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · refine Finset.mem_erase.mpr ⟨ne_of_gt (ha_ab _ _),
                Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
                  ⟨k - t, Finset.mem_range.mpr (by omega), ?_⟩))⟩
              simp only [seq, show t + (k - t) = k by omega,
                Nat.mod_eq_of_lt (by omega : k < 2 * k), show ¬ k < k by omega, ↓reduceDIte]
              congr 1; ext; simp; omega
            · rw [Finset.mem_singleton.mp hz']
              exact Finset.mem_erase.mpr ⟨ne_of_gt (ha_ab _ _),
                Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
          refine ⟨⟨seq t, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨ne_of_gt ha0_lt, hs0_H⟩, ?_⟩⟩,
            ⟨b ⟨k, by omega⟩, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨ne_of_gt (ha_ab _ _),
              Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩, hb_mem _⟩⟩,
            hdisj, Or.inl hl2_sub⟩
          simp only [seq, Nat.mod_eq_of_lt (by omega : t < 2 * k), htk, ↓reduceDIte]; exact ha_mem _
        rw [← hH_er_last, ← hH_er_first]
        exact hforce_fwd hH_card hs0_H hsk_H hlt
          (hH_er_last ▸ hC_inY t) (hH_er_first ▸ hC_inY (t + 1))
          (hH_er_last ▸ hC_notX t) (hH_er_first ▸ hC_notX (t + 1))
          (Or.inr ⟨a ⟨0, by omega⟩, Finset.mem_insert_self _ _, ha0_lt, ha0_notY⟩)
      · by_cases hteqk : t = k
        · subst t
          -- `H = insert (a 0) B`: `seq (k + (k-1)) = b 0 < b (k-1) = seq k`, and `H.erase (a 0) = B ∈ X`!
          have hlt : seq (k + (k - 1)) < seq k := by
            simp only [seq, Nat.mod_eq_of_lt (by omega : k < 2 * k),
              Nat.mod_eq_of_lt (by omega : k + (k - 1) < 2 * k),
              show ¬ k < k by omega, show ¬ k + (k - 1) < k by omega, ↓reduceDIte]
            exact hb_strict (show (⟨2 * k - 1 - (k + (k - 1)), by omega⟩ : Fin (k + 1)) <
              ⟨2 * k - 1 - k, by omega⟩ by show 2 * k - 1 - (k + (k - 1)) < 2 * k - 1 - k; omega)
          have ha0_lt : a ⟨0, by omega⟩ < seq (k + (k - 1)) := by
            simp only [seq, Nat.mod_eq_of_lt (by omega : k + (k - 1) < 2 * k),
              show ¬ k + (k - 1) < k by omega, ↓reduceDIte]
            exact ha_ab _ _
          have hHer_a0 : H.erase (a ⟨0, by omega⟩) = B := by
            apply Finset.eq_of_subset_of_card_le
            · intro z hz
              rcases Finset.mem_erase.mp hz with ⟨hne, hzH⟩
              rcases Finset.mem_insert.mp hzH with rfl | hz1
              · exact absurd rfl hne
              · rcases Finset.mem_insert.mp hz1 with rfl | hz2
                · exact hb_mem _
                · rcases Finset.mem_image.mp hz2 with ⟨r, hr, rfl⟩
                  rw [Finset.mem_range] at hr
                  simp only [seq, Nat.mod_eq_of_lt (by omega : k + r < 2 * k),
                    show ¬ k + r < k by omega, ↓reduceDIte]
                  exact hb_mem _
            · rw [Finset.card_erase_of_mem (Finset.mem_insert_self _ _), hH_card, hBc]; omega
          rw [← hH_er_last, ← hH_er_first]
          exact hforce_bwd hH_card hsk_H hs0_H hlt
            (hH_er_first ▸ hC_inY (k + 1)) (hH_er_last ▸ hC_inY k)
            (hH_er_first ▸ hC_notX (k + 1)) (hH_er_last ▸ hC_notX k)
            (Or.inl ⟨a ⟨0, by omega⟩, Finset.mem_insert_self _ _, ha0_lt,
              hHer_a0 ▸ (hX_loc B Finset.subset_union_right hBc).mpr (Or.inr rfl)⟩)
        · -- `k + 1 ≤ t ≤ 2k - 1`: `seq (t + (k - 1)) = a (...) < b (...) = seq t`,
          -- and `H.erase (b k)` is A-leaning (not in Y)!
          have hlt : seq (t + (k - 1)) < seq t := by
            have hmod : (t + (k - 1)) % (2 * k) = t - k - 1 := by
              have : t + (k - 1) = (t - k - 1) + 2 * k := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            simp only [seq, hmod, Nat.mod_eq_of_lt ht,
              show t - k - 1 < k by omega, show ¬ t < k by omega, ↓reduceDIte]
            exact ha_ab _ _
          have hlt_bk : seq t < b ⟨k, by omega⟩ := by
            simp only [seq, Nat.mod_eq_of_lt ht, show ¬ t < k by omega, ↓reduceDIte]
            exact hb_strict (show (⟨2 * k - 1 - t, by omega⟩ : Fin (k + 1)) < ⟨k, by omega⟩ by
              show 2 * k - 1 - t < k; omega)
          have hbk_notY : H.erase (b ⟨k, by omega⟩) ∉ Y.val := by
            rw [hY_loc _ (Finset.Subset.trans (Finset.erase_subset _ H) hH_sub)
              (by rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hH_card]; omega)]
            intro hY; apply hY.1
            have hdisj : Disjoint (H.erase (b ⟨k, by omega⟩)) (lastJ 2 B) := by
              rw [hlast2B, Finset.disjoint_left]
              intro z hz hz2
              rcases Finset.mem_erase.mp hz with ⟨hz_bk, hzH⟩
              rcases Finset.mem_insert.mp hz2 with rfl | hz1
              · rcases Finset.mem_insert.mp hzH with h | hzH1
                · exact ne_of_lt (ha_ab _ _) h.symm
                · rcases Finset.mem_insert.mp hzH1 with h | hzH2
                  · exact ne_of_lt (hb_strict (show (⟨k - 1, by omega⟩ : Fin (k + 1)) < ⟨k, by omega⟩ by
                      show k - 1 < k; omega)) h
                  · rcases Finset.mem_image.mp hzH2 with ⟨r, hr, hreq⟩
                    rw [Finset.mem_range] at hr
                    have hseq_k : seq k = b ⟨k - 1, by omega⟩ := by
                      simp only [seq, Nat.mod_eq_of_lt (by omega : k < 2 * k),
                        show ¬ k < k by omega, ↓reduceDIte]
                      congr 1; ext; simp; omega
                    have := hseq_inj _ k (Nat.mod_lt _ (by omega)) (by omega)
                      (by simpa [seq] using hreq.trans hseq_k.symm)
                    by_cases hlt2k : t + r < 2 * k
                    · rw [Nat.mod_eq_of_lt hlt2k] at this; omega
                    · have hsub2k : (t + r) % (2 * k) = t + r - 2 * k :=
                        calc (t + r) % (2 * k)
                            = ((t + r - 2 * k) + 2 * k) % (2 * k) := by congr 1; omega
                          _ = (t + r - 2 * k) % (2 * k) := Nat.add_mod_right _ _
                          _ = t + r - 2 * k := Nat.mod_eq_of_lt (by omega)
                      rw [hsub2k] at this; omega
              · exact hz_bk (Finset.mem_singleton.mp hz1)
            have hf2_sub : firstJ 2 A ⊆ H.erase (b ⟨k, by omega⟩) := by
              rw [hfirst2A]; intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact Finset.mem_erase.mpr ⟨ne_of_lt (ha_ab _ _), Finset.mem_insert_self _ _⟩
              · rw [Finset.mem_singleton.mp hz']
                refine Finset.mem_erase.mpr ⟨ne_of_lt (ha_ab _ _),
                  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
                    ⟨2 * k - t, Finset.mem_range.mpr (by omega), ?_⟩))⟩
                have hmod0 : (t + (2 * k - t)) % (2 * k) = 0 := by
                  rw [show t + (2 * k - t) = 2 * k by omega, Nat.mod_self]
                simp only [seq, hmod0, show (0 : ℕ) < k by omega, ↓reduceDIte]
            refine ⟨⟨a ⟨0, by omega⟩, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨ne_of_lt (ha_ab _ _),
                Finset.mem_insert_self _ _⟩, ha_mem _⟩⟩,
              ⟨seq t, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨ne_of_lt hlt_bk, hs0_H⟩, ?_⟩⟩,
              hdisj, Or.inl hf2_sub⟩
            simp only [seq, Nat.mod_eq_of_lt ht, show ¬ t < k by omega, ↓reduceDIte]; exact hb_mem _
          rw [← hH_er_last, ← hH_er_first]
          exact hforce_bwd hH_card hsk_H hs0_H hlt
            (hH_er_first ▸ hC_inY (t + 1)) (hH_er_last ▸ hC_inY t)
            (hH_er_first ▸ hC_notX (t + 1)) (hH_er_last ▸ hC_notX t)
            (Or.inr ⟨b ⟨k, by omega⟩, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hlt_bk, hbk_notY⟩)
  -- Chain `time (C 0) < time (C 1) < ... < time (C (2k)) = time (C 0)`!
  have hchain : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * k → time (C 0) < time (C m) := by
    intro m hm1 hm2
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; exact hC_step 0 (by omega)
      · exact lt_trans (ih (by omega) (by omega)) (hC_step m (by omega))
  have hC_per : C (2 * k) = C 0 := by
    ext z; simp only [C, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    have hmod : ∀ r, seq (2 * k + r) = seq (0 + r) := fun r => by
      simp only [seq, Nat.zero_add, Nat.add_mod_left]
    simp only [hmod]
  have hcontra := hchain (2 * k) (by omega) le_rfl
  rw [hC_per] at hcontra
  exact lt_irrefl _ hcontra

/-! ### Section 5C: Global Gaps `(x_AB, y_AB)`, `z_A`, Packet Orientation `W`, and Lemma 25 -/

def L_block (n l : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n => x.val < l)

def R_block (n l : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n => l ≤ x.val)

lemma L_lt_R {n l : ℕ} {a b : Fin n} (ha : a ∈ L_block n l) (hb : b ∈ R_block n l) : a < b := by
  have ha' : a.val < l := (Finset.mem_filter.mp ha).2
  have hb' : l ≤ b.val := (Finset.mem_filter.mp hb).2
  show a.val < b.val; omega

lemma disjoint_L_R (n l : ℕ) : Disjoint (L_block n l) (R_block n l) := by
  rw [Finset.disjoint_left]; intro x hxL hxR
  exact lt_irrefl x (L_lt_R hxL hxR)

lemma mem_L_or_R (n l : ℕ) (x : Fin n) : x ∈ L_block n l ∨ x ∈ R_block n l := by
  simp only [L_block, R_block, Finset.mem_filter, Finset.mem_univ, true_and]; omega

lemma inter_L_union_R {n l : ℕ} (S : Finset (Fin n)) :
    (S ∩ L_block n l) ∪ (S ∩ R_block n l) = S := by
  ext x; simp only [Finset.mem_union, Finset.mem_inter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro hx; rcases mem_L_or_R n l x with hL | hR
    · exact Or.inl ⟨hx, hL⟩
    · exact Or.inr ⟨hx, hR⟩

lemma card_inter_L_add_R {n l : ℕ} (S : Finset (Fin n)) :
    (S ∩ L_block n l).card + (S ∩ R_block n l).card = S.card := by
  rw [← Finset.card_union_of_disjoint
    (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (disjoint_L_R n l)),
    inter_L_union_R]

lemma L_block_card {n l : ℕ} (hl : l ≤ n) : (L_block n l).card = l := by
  have hEq : L_block n l =
      (Finset.range l).attach.image (fun m => ⟨m.val, lt_of_lt_of_le (Finset.mem_range.mp m.property) hl⟩) := by
    ext x
    simp only [L_block, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]
    constructor
    · intro hx; exact ⟨⟨x.val, Finset.mem_range.mpr hx⟩, Fin.ext rfl⟩
    · rintro ⟨⟨m, hm⟩, rfl⟩; exact Finset.mem_range.mp hm
  rw [hEq, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Finset.card_range]

lemma R_block_card {n l : ℕ} (hl : l ≤ n) : (R_block n l).card = n - l := by
  have h := card_inter_L_add_R (n := n) (l := l) Finset.univ
  simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h
  rw [L_block_card hl] at h
  omega

lemma revSet_L_block {n l : ℕ} (hl : l ≤ n) : revSet (L_block n l) = R_block n (n - l) := by
  ext x
  simp only [revSet, L_block, R_block, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hyl, rfl⟩
    have hy := y.isLt
    simp only [Fin.val_rev]; omega
  · intro hx
    refine ⟨Fin.rev x, ?_, Fin.rev_rev x⟩
    have hxn := x.isLt
    simp only [Fin.val_rev]; omega

lemma revSet_R_block {n l : ℕ} (hl : l ≤ n) : revSet (R_block n l) = L_block n (n - l) := by
  have h := congrArg revSet (revSet_L_block (n := n) (l := n - l) (by omega))
  rw [revSet_invol, Nat.sub_sub_self hl] at h
  exact h.symm

lemma erase_inter_L_of_mem_L {n l : ℕ} {S : Finset (Fin n)} {x : Fin n} (hx : x ∈ L_block n l) :
    (S.erase x) ∩ L_block n l = (S ∩ L_block n l).erase x ∧
    (S.erase x) ∩ R_block n l = S ∩ R_block n l := by
  constructor
  · ext z; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
  · ext z; simp only [Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hzS⟩, hzR⟩; exact ⟨hzS, hzR⟩
    · rintro ⟨hzS, hzR⟩; exact ⟨⟨ne_of_gt (L_lt_R hx hzR), hzS⟩, hzR⟩

lemma erase_inter_R_of_mem_R {n l : ℕ} {S : Finset (Fin n)} {x : Fin n} (hx : x ∈ R_block n l) :
    (S.erase x) ∩ L_block n l = S ∩ L_block n l ∧
    (S.erase x) ∩ R_block n l = (S ∩ R_block n l).erase x := by
  constructor
  · ext z; simp only [Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hzS⟩, hzL⟩; exact ⟨hzS, hzL⟩
    · rintro ⟨hzS, hzL⟩; exact ⟨⟨ne_of_lt (L_lt_R hzL hx), hzS⟩, hzL⟩
  · ext z; simp only [Finset.mem_inter, Finset.mem_erase]; tauto

lemma isConsistent_pure_down_up {n k l : ℕ} (hk : 1 ≤ k)
    (P_L P_R : Finset (Fin n) → Prop) [DecidablePred P_L] [DecidablePred P_R]
    (hL_down : ∀ F G, F ⊆ L_block n l → G ⊆ L_block n l → F.card = k + 1 → G.card = k + 1 →
      coordLe F G → P_L G → P_L F)
    (hR_up : ∀ F G, F ⊆ R_block n l → G ⊆ R_block n l → F.card = k + 1 → G.card = k + 1 →
      coordLe F G → P_R F → P_R G) :
    IsConsistent n k
      (((L_block n l).powersetCard (k + 1)).filter P_L ∪
       ((R_block n l).powersetCard (k + 1)).filter P_R) := by
  set XL := ((L_block n l).powersetCard (k + 1)).filter P_L
  set XR := ((R_block n l).powersetCard (k + 1)).filter P_R
  refine ⟨?_, ?_⟩
  · intro F hF
    rcases Finset.mem_union.mp hF with h | h
    · exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2
    · exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2
  · intro M hMc
    have hsplit := card_inter_L_add_R (n := n) (l := l) M
    have hnot_R_of_L : ∀ F : Finset (Fin n), F.card = k + 1 → F ⊆ L_block n l → F ∉ XR := by
      intro F hFc hFL hFR
      have hsubR := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hFR).1).1
      obtain ⟨x, hxF⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
      exact Finset.disjoint_left.mp (disjoint_L_R n l) (hFL hxF) (hsubR hxF)
    have hnot_L_of_R : ∀ F : Finset (Fin n), F.card = k + 1 → F ⊆ R_block n l → F ∉ XL := by
      intro F hFc hFR hFL
      have hsubL := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hFL).1).1
      obtain ⟨x, hxF⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
      exact Finset.disjoint_left.mp (disjoint_L_R n l) (hsubL hxF) (hFR hxF)
    by_cases hMR0 : (M ∩ R_block n l).card = 0
    · -- M ⊆ L_block n l
      have hML : M ⊆ L_block n l := by
        intro x hxM
        rcases mem_L_or_R n l x with hL | hR
        · exact hL
        · exfalso; have := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxM, hR⟩⟩; omega
      left; intro i hi j hj hij hmi
      have hsub_i : M.erase i ⊆ L_block n l := Finset.Subset.trans (Finset.erase_subset i M) hML
      have hsub_j : M.erase j ⊆ L_block n l := Finset.Subset.trans (Finset.erase_subset j M) hML
      have hci : (M.erase i).card = k + 1 := by rw [Finset.card_erase_of_mem hi, hMc]; omega
      have hcj : (M.erase j).card = k + 1 := by rw [Finset.card_erase_of_mem hj, hMc]; omega
      have hmiL : M.erase i ∈ XL := (Finset.mem_union.mp hmi).resolve_right (hnot_R_of_L _ hci hsub_i)
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hsub_j, hcj⟩,
          hL_down _ _ hsub_j hsub_i hcj hci (coordLe_erase_of_lt hi hj hij) (Finset.mem_filter.mp hmiL).2⟩)
    · by_cases hML0 : (M ∩ L_block n l).card = 0
      · -- M ⊆ R_block n l
        have hMR : M ⊆ R_block n l := by
          intro x hxM
          rcases mem_L_or_R n l x with hL | hR
          · exfalso; have := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxM, hL⟩⟩; omega
          · exact hR
        right; intro i hi j hj hij hmj
        have hsub_i : M.erase i ⊆ R_block n l := Finset.Subset.trans (Finset.erase_subset i M) hMR
        have hsub_j : M.erase j ⊆ R_block n l := Finset.Subset.trans (Finset.erase_subset j M) hMR
        have hci : (M.erase i).card = k + 1 := by rw [Finset.card_erase_of_mem hi, hMc]; omega
        have hcj : (M.erase j).card = k + 1 := by rw [Finset.card_erase_of_mem hj, hMc]; omega
        have hmjR : M.erase j ∈ XR := (Finset.mem_union.mp hmj).resolve_left (hnot_L_of_R _ hcj hsub_j)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨hsub_i, hci⟩,
            hR_up _ _ hsub_j hsub_i hcj hci (coordLe_erase_of_lt hi hj hij) (Finset.mem_filter.mp hmjR).2⟩)
      · -- Mixed M: `(M ∩ L).card ≥ 1` and `(M ∩ R).card ≥ 1`
        by_cases hMR1 : (M ∩ R_block n l).card = 1
        · left; intro i hi j hj hij hmi
          exfalso
          rcases Finset.mem_union.mp hmi with hL | hR
          · have hsubL := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hL).1).1
            obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hMR1
            have hrM : r ∈ M := (Finset.mem_inter.mp (hr_eq.symm ▸ Finset.mem_singleton_self r)).1
            have hrR : r ∈ R_block n l := (Finset.mem_inter.mp (hr_eq.symm ▸ Finset.mem_singleton_self r)).2
            have hir : i = r := by
              by_contra hne
              have : r ∈ M.erase i := Finset.mem_erase.mpr ⟨Ne.symm hne, hrM⟩
              exact Finset.disjoint_left.mp (disjoint_L_R n l) (hsubL this) hrR
            subst hir
            rcases mem_L_or_R n l j with hjL | hjR
            · exact not_lt_of_gt hij (L_lt_R hjL hrR)
            · have : j ∈ M ∩ R_block n l := Finset.mem_inter.mpr ⟨hj, hjR⟩
              rw [hr_eq, Finset.mem_singleton] at this
              exact ne_of_lt hij this.symm
          · have hsubR := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR).1).1
            have hle : (M.erase i).card ≤ (M ∩ R_block n l).card :=
              Finset.card_le_card fun z hz => Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hz, hsubR hz⟩
            have hci : (M.erase i).card = k + 1 := by rw [Finset.card_erase_of_mem hi, hMc]; omega
            omega
        · by_cases hML1 : (M ∩ L_block n l).card = 1
          · right; intro i hi j hj hij hmj
            exfalso
            rcases Finset.mem_union.mp hmj with hL | hR
            · have hsubL := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hL).1).1
              have hle : (M.erase j).card ≤ (M ∩ L_block n l).card :=
                Finset.card_le_card fun z hz => Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hz, hsubL hz⟩
              have hcj : (M.erase j).card = k + 1 := by rw [Finset.card_erase_of_mem hj, hMc]; omega
              omega
            · have hsubR := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR).1).1
              obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hML1
              have haM : a ∈ M := (Finset.mem_inter.mp (ha_eq.symm ▸ Finset.mem_singleton_self a)).1
              have haL : a ∈ L_block n l := (Finset.mem_inter.mp (ha_eq.symm ▸ Finset.mem_singleton_self a)).2
              have hja : j = a := by
                by_contra hne
                have : a ∈ M.erase j := Finset.mem_erase.mpr ⟨Ne.symm hne, haM⟩
                exact Finset.disjoint_left.mp (disjoint_L_R n l) haL (hsubR this)
              subst hja
              rcases mem_L_or_R n l i with hiL | hiR
              · have : i ∈ M ∩ L_block n l := Finset.mem_inter.mpr ⟨hi, hiL⟩
                rw [ha_eq, Finset.mem_singleton] at this
                exact ne_of_lt hij this
              · exact not_lt_of_gt hij (L_lt_R haL hiR)
          · -- Both `|M ∩ L| ≥ 2` and `|M ∩ R| ≥ 2`, so no facet is pure!
            left; intro i hi _ _ _ hmi
            exfalso
            have hci : (M.erase i).card = k + 1 := by rw [Finset.card_erase_of_mem hi, hMc]; omega
            rcases Finset.mem_union.mp hmi with hL | hR
            · have hsubL := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hL).1).1
              have hle : (M.erase i).card ≤ (M ∩ L_block n l).card :=
                Finset.card_le_card fun z hz => Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hz, hsubL hz⟩
              omega
            · have hsubR := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR).1).1
              have hle : (M.erase i).card ≤ (M ∩ R_block n l).card :=
                Finset.card_le_card fun z hz => Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hz, hsubR hz⟩
              omega

lemma mem_revFamily_iff {n : ℕ} {X : Finset (Finset (Fin n))} {F : Finset (Fin n)} :
    F ∈ revFamily X ↔ revSet F ∈ X := by
  simp only [revFamily, Finset.mem_image]
  exact ⟨fun ⟨B, hB, hEq⟩ => by rw [← hEq, revSet_invol]; exact hB,
    fun h => ⟨revSet F, h, revSet_invol F⟩⟩

local instance instDecidableCoordLe {n : ℕ} (F G : Finset (Fin n)) : Decidable (coordLe F G) :=
  inferInstanceAs (Decidable (F.card = G.card ∧ ∀ t : Fin n, (G.filter (· ≤ t)).card ≤ (F.filter (· ≤ t)).card))

local instance instDecidableHasLeftTrail {n : ℕ} (A P : Finset (Fin n)) : Decidable (hasLeftTrail A P) :=
  inferInstanceAs (Decidable (∀ t : Fin n, 0 ≤ surplus A P t))

local instance instDecidableHasRightTrail {n : ℕ} (B Q : Finset (Fin n)) : Decidable (hasRightTrail B Q) :=
  inferInstanceAs (Decidable (hasLeftTrail (revSet B) (revSet Q)))

def xAB_set (n k l : ℕ) (A B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  ((L_block n l).powersetCard (k + 1)).filter (fun F => coordLe F A) ∪
  ((R_block n l).powersetCard (k + 1)).filter (fun F => coordLe B F)

lemma isConsistent_xAB {n k l : ℕ} (hk : 1 ≤ k) (A B : Finset (Fin n)) :
    IsConsistent n k (xAB_set n k l A B) := by
  unfold xAB_set
  exact isConsistent_pure_down_up hk (fun F => coordLe F A) (fun F => coordLe B F)
    (fun _ _ _ _ _ _ h1 h2 => coordLe_trans h1 h2)
    (fun _ _ _ _ _ _ h1 h2 => coordLe_trans h2 h1)

def xAB_cons {n k l : ℕ} (hk : 1 ≤ k) (A B : Finset (Fin n)) : Consistent n k :=
  ⟨xAB_set n k l A B, isConsistent_xAB hk A B⟩

lemma revFamily_xAB_set {n k l : ℕ} (hl : l ≤ n) (A B : Finset (Fin n)) :
    revFamily (xAB_set n k l A B) = xAB_set n k (n - l) (revSet B) (revSet A) := by
  ext F
  rw [mem_revFamily_iff]
  simp only [xAB_set, Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard,
    revSet_card, ← revSet_L_block hl, ← revSet_R_block hl]
  have hsub_rev : ∀ S T : Finset (Fin n), revSet S ⊆ T ↔ S ⊆ revSet T := by
    intro S T
    constructor
    · intro h x hx
      have hx' : Fin.rev x ∈ T := h (Finset.mem_image_of_mem _ hx)
      exact Finset.mem_image.mpr ⟨Fin.rev x, hx', Fin.rev_rev x⟩
    · intro h x hx
      rcases Finset.mem_image.mp hx with ⟨y, hyS, rfl⟩
      rcases Finset.mem_image.mp (h hyS) with ⟨z, hzT, hz⟩
      rw [← hz, Fin.rev_rev]; exact hzT
  rw [hsub_rev F (L_block n l), hsub_rev F (R_block n l),
    revSet_L_block hl, revSet_R_block hl,
    coordLe_revSet (revSet F) A, revSet_invol,
    coordLe_revSet B (revSet F), revSet_invol]
  exact or_comm

lemma xAB_loc_of_le {n k l : ℕ} {A B C D : Finset (Fin n)}
    (hAL : A ⊆ L_block n l) (hBR : B ⊆ R_block n l)
    (hAc : A.card = k + 1) (hBc : B.card = k + 1)
    (hAC : coordLe A C) (hDB : coordLe D B)
    {F : Finset (Fin n)} (hFsub : F ⊆ A ∪ B) (hFc : F.card = k + 1) :
    F ∈ xAB_set n k l C D ↔ F = A ∨ F = B := by
  simp only [xAB_set, Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro (⟨⟨hFL, _⟩, _⟩ | ⟨⟨hFR, _⟩, _⟩)
    · left
      have hFA : F ⊆ A := by
        intro x hx
        rcases Finset.mem_union.mp (hFsub hx) with hA | hB
        · exact hA
        · exfalso; exact Finset.disjoint_left.mp (disjoint_L_R n l) (hFL hx) (hBR hB)
      exact Finset.eq_of_subset_of_card_le hFA (by omega)
    · right
      have hFB : F ⊆ B := by
        intro x hx
        rcases Finset.mem_union.mp (hFsub hx) with hA | hB
        · exfalso; exact Finset.disjoint_left.mp (disjoint_L_R n l) (hAL hA) (hFR hx)
        · exact hB
      exact Finset.eq_of_subset_of_card_le hFB (by omega)
  · rintro (rfl | rfl)
    · exact Or.inl ⟨⟨hAL, hAc⟩, hAC⟩
    · exact Or.inr ⟨⟨hBR, hBc⟩, hDB⟩

/-! ### Global `y_AB` and Total-Trail Packet Order (Lemma 23) -/

def inYAB_global (n l : ℕ) (A B F : Finset (Fin n)) : Prop :=
  ¬ hasLeftTrail A (F ∩ L_block n l) ∨
  ¬ hasRightTrail B (F ∩ R_block n l) ∨
  inYAB A B (tauLeft A (F ∩ L_block n l) ∪ tauRight B (F ∩ R_block n l))

noncomputable def yAB_set (n k l : ℕ) (A B : Finset (Fin n)) : Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ.powersetCard (k + 1)).filter (inYAB_global n l A B)

lemma mem_yAB_set {n k l : ℕ} {A B F : Finset (Fin n)} :
    F ∈ yAB_set n k l A B ↔ F.card = k + 1 ∧ inYAB_global n l A B F := by
  classical
  unfold yAB_set
  simp [Finset.mem_filter, Finset.mem_powersetCard]

lemma revFamily_yAB_set {n k l : ℕ} (hl : l ≤ n) (A B : Finset (Fin n)) :
    revFamily (yAB_set n k l A B) = yAB_set n k (n - l) (revSet B) (revSet A) := by
  ext F
  rw [mem_revFamily_iff, mem_yAB_set, mem_yAB_set, revSet_card]
  refine and_congr_right fun _ => ?_
  have h1 : revSet F ∩ L_block n l = revSet (F ∩ R_block n (n - l)) := by
    rw [revSet_inter, ← revSet_L_block hl, revSet_invol]
  have h2 : revSet F ∩ R_block n l = revSet (F ∩ L_block n (n - l)) := by
    rw [revSet_inter, ← revSet_R_block hl, revSet_invol]
  have hL : hasLeftTrail A (revSet F ∩ L_block n l) ↔
      hasRightTrail (revSet A) (F ∩ R_block n (n - l)) := by
    rw [h1]; unfold hasRightTrail; rw [revSet_invol]
  have hR : hasRightTrail B (revSet F ∩ R_block n l) ↔
      hasLeftTrail (revSet B) (F ∩ L_block n (n - l)) := by
    rw [h2]; unfold hasRightTrail; rw [revSet_invol]
  have htL : tauLeft A (revSet F ∩ L_block n l) =
      revSet (tauRight (revSet A) (F ∩ R_block n (n - l))) := by
    rw [h1]; unfold tauRight; rw [revSet_invol, revSet_invol]
  have htR : tauRight B (revSet F ∩ R_block n l) =
      revSet (tauLeft (revSet B) (F ∩ L_block n (n - l))) := by
    rw [h2]; unfold tauRight; rw [revSet_invol]
  unfold inYAB_global
  rw [hL, hR, htL, htR]
  have hunion : revSet (tauRight (revSet A) (F ∩ R_block n (n - l))) ∪
      revSet (tauLeft (revSet B) (F ∩ L_block n (n - l))) =
      revSet (tauLeft (revSet B) (F ∩ L_block n (n - l)) ∪
        tauRight (revSet A) (F ∩ R_block n (n - l))) := by
    unfold revSet; rw [Finset.image_union, Finset.union_comm]
  rw [hunion]
  have hrev := inYAB_iff_rev A B (revSet (tauLeft (revSet B) (F ∩ L_block n (n - l)) ∪
    tauRight (revSet A) (F ∩ R_block n (n - l))))
  rw [revSet_invol] at hrev
  rw [hrev]
  tauto

lemma yAB_loc {n k l : ℕ} {A B : Finset (Fin n)}
    (hAL : A ⊆ L_block n l) (hBR : B ⊆ R_block n l)
    {F : Finset (Fin n)} (hFsub : F ⊆ A ∪ B) (hFc : F.card = k + 1) :
    F ∈ yAB_set n k l A B ↔ inYAB A B F := by
  rw [mem_yAB_set]
  have hFL : F ∩ L_block n l = F ∩ A := by
    ext x; simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hxF, hxL⟩
      rcases Finset.mem_union.mp (hFsub hxF) with hxA | hxB
      · exact ⟨hxF, hxA⟩
      · exfalso; exact Finset.disjoint_left.mp (disjoint_L_R n l) hxL (hBR hxB)
    · rintro ⟨hxF, hxA⟩; exact ⟨hxF, hAL hxA⟩
  have hFR : F ∩ R_block n l = F ∩ B := by
    ext x; simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hxF, hxR⟩
      rcases Finset.mem_union.mp (hFsub hxF) with hxA | hxB
      · exfalso; exact Finset.disjoint_left.mp (disjoint_L_R n l) (hAL hxA) hxR
      · exact ⟨hxF, hxB⟩
    · rintro ⟨hxF, hxB⟩; exact ⟨hxF, hBR hxB⟩
  have htrL := hasLeftTrail_of_subset (A := A) (P := F ∩ A) Finset.inter_subset_right
  have htrR := hasRightTrail_of_subset (B := B) (Q := F ∩ B) Finset.inter_subset_right
  have hun : (F ∩ A) ∪ (F ∩ B) = F := by
    rw [← hFL, ← hFR, inter_L_union_R]
  unfold inYAB_global
  rw [hFL, hFR, htrL.2, htrR.2, hun]
  simp [hFc, htrL.1, htrR.1]

/-- Reusable total-trail erasure & packet-order monotonicity lemma. -/
lemma totalTrail_erase_spec {n l : ℕ} {A B H : Finset (Fin n)}
    (hAL : A ⊆ L_block n l) (hBR : B ⊆ R_block n l)
    (htL : hasLeftTrail A (H ∩ L_block n l)) (htR : hasRightTrail B (H ∩ R_block n l)) :
    let T := tauLeft A (H ∩ L_block n l) ∪ tauRight B (H ∩ R_block n l)
    T ⊆ A ∪ B ∧ T.card = H.card ∧
    (∀ x ∈ H,
      hasLeftTrail A ((H.erase x) ∩ L_block n l) ∧
      hasRightTrail B ((H.erase x) ∩ R_block n l) ∧
      ∃ t ∈ T,
        tauLeft A ((H.erase x) ∩ L_block n l) ∪ tauRight B ((H.erase x) ∩ R_block n l) = T.erase t) ∧
    (∀ x1 ∈ H, ∀ x2 ∈ H, x1 < x2 →
      ∀ t1 ∈ T, ∀ t2 ∈ T,
        tauLeft A ((H.erase x1) ∩ L_block n l) ∪ tauRight B ((H.erase x1) ∩ R_block n l) = T.erase t1 →
        tauLeft A ((H.erase x2) ∩ L_block n l) ∪ tauRight B ((H.erase x2) ∩ R_block n l) = T.erase t2 →
        t1 ≤ t2) := by
  intro T
  have hdisjAB : Disjoint A B := Disjoint.mono hAL hBR (disjoint_L_R n l)
  have hdisjT : Disjoint (tauLeft A (H ∩ L_block n l)) (tauRight B (H ∩ R_block n l)) :=
    Disjoint.mono (tauLeft_subset _ _) (tauRight_subset _ _) hdisjAB
  have hTsub : T ⊆ A ∪ B :=
    Finset.union_subset_union (tauLeft_subset _ _) (tauRight_subset _ _)
  have hTcard : T.card = H.card := by
    rw [Finset.card_union_of_disjoint hdisjT, tauLeft_card htL, tauRight_card htR, card_inter_L_add_R]
  have her_union_L : ∀ {t : Fin n}, t ∈ tauLeft A (H ∩ L_block n l) →
      (tauLeft A (H ∩ L_block n l)).erase t ∪ tauRight B (H ∩ R_block n l) = T.erase t := by
    intro t ht
    have ht_notR : t ∉ tauRight B (H ∩ R_block n l) := Finset.disjoint_left.mp hdisjT ht
    ext z; simp only [T, Finset.mem_union, Finset.mem_erase]
    by_cases hzt : z = t
    · subst hzt; simp [ht_notR]
    · simp [hzt]
  have her_union_R : ∀ {t : Fin n}, t ∈ tauRight B (H ∩ R_block n l) →
      tauLeft A (H ∩ L_block n l) ∪ (tauRight B (H ∩ R_block n l)).erase t = T.erase t := by
    intro t ht
    have ht_notL : t ∉ tauLeft A (H ∩ L_block n l) := Finset.disjoint_right.mp hdisjT ht
    ext z; simp only [T, Finset.mem_union, Finset.mem_erase]
    by_cases hzt : z = t
    · subst hzt; simp [ht_notL]
    · simp [hzt]
  refine ⟨hTsub, hTcard, ?_, ?_⟩
  · intro x hxH
    rcases mem_L_or_R n l x with hxL | hxR
    · obtain ⟨h1, h2⟩ := erase_inter_L_of_mem_L (S := H) hxL
      rw [h1, h2]
      obtain ⟨htL', astar, ha_mem, _, _, _, _, ha_er⟩ :=
        tauLeft_erase_spec htL (Finset.mem_inter.mpr ⟨hxH, hxL⟩)
      exact ⟨htL', htR, astar, Finset.mem_union_left _ ha_mem, by rw [ha_er, her_union_L ha_mem]⟩
    · obtain ⟨h1, h2⟩ := erase_inter_R_of_mem_R (S := H) hxR
      rw [h1, h2]
      obtain ⟨htR', bstar, hb_mem, hb_er⟩ :=
        tauRight_erase_spec htR (Finset.mem_inter.mpr ⟨hxH, hxR⟩)
      exact ⟨htL, htR', bstar, Finset.mem_union_right _ hb_mem, by rw [hb_er, her_union_R hb_mem]⟩
  · intro x1 hx1 x2 hx2 h12 t1 ht1 t2 ht2 he1 he2
    have hprojL : ∀ {x t : Fin n}, x ∈ L_block n l → t ∈ T →
        tauLeft A ((H.erase x) ∩ L_block n l) ∪ tauRight B ((H.erase x) ∩ R_block n l) = T.erase t →
        t ∈ tauLeft A (H ∩ L_block n l) ∧
        tauLeft A ((H ∩ L_block n l).erase x) = (tauLeft A (H ∩ L_block n l)).erase t := by
      intro x t hxL ht he
      obtain ⟨h1, h2⟩ := erase_inter_L_of_mem_L (S := H) hxL
      rw [h1, h2] at he
      have ht_notR : t ∉ tauRight B (H ∩ R_block n l) := by
        intro hR
        have : t ∈ T.erase t := by rw [← he]; exact Finset.mem_union_right _ hR
        exact (Finset.mem_erase.mp this).1 rfl
      have htL_mem : t ∈ tauLeft A (H ∩ L_block n l) := (Finset.mem_union.mp ht).resolve_right ht_notR
      refine ⟨htL_mem, ?_⟩
      ext z
      have hdisj1 : Disjoint (tauLeft A ((H ∩ L_block n l).erase x)) (tauRight B (H ∩ R_block n l)) :=
        Disjoint.mono (tauLeft_subset _ _) (tauRight_subset _ _) hdisjAB
      constructor
      · intro hz
        have hz_notR : z ∉ tauRight B (H ∩ R_block n l) := Finset.disjoint_left.mp hdisj1 hz
        have hz_er : z ∈ T.erase t := by rw [← he]; exact Finset.mem_union_left _ hz
        rcases Finset.mem_erase.mp hz_er with ⟨hzt, hzT⟩
        exact Finset.mem_erase.mpr ⟨hzt, (Finset.mem_union.mp hzT).resolve_right hz_notR⟩
      · intro hz
        rcases Finset.mem_erase.mp hz with ⟨hzt, hzL⟩
        have hz_notR : z ∉ tauRight B (H ∩ R_block n l) := Finset.disjoint_left.mp hdisjT hzL
        have hz_er : z ∈ T.erase t := Finset.mem_erase.mpr ⟨hzt, Finset.mem_union_left _ hzL⟩
        rw [← he] at hz_er
        exact (Finset.mem_union.mp hz_er).resolve_right hz_notR
    have hprojR : ∀ {x t : Fin n}, x ∈ R_block n l → t ∈ T →
        tauLeft A ((H.erase x) ∩ L_block n l) ∪ tauRight B ((H.erase x) ∩ R_block n l) = T.erase t →
        t ∈ tauRight B (H ∩ R_block n l) ∧
        tauRight B ((H ∩ R_block n l).erase x) = (tauRight B (H ∩ R_block n l)).erase t := by
      intro x t hxR ht he
      obtain ⟨h1, h2⟩ := erase_inter_R_of_mem_R (S := H) hxR
      rw [h1, h2] at he
      have ht_notL : t ∉ tauLeft A (H ∩ L_block n l) := by
        intro hL
        have : t ∈ T.erase t := by rw [← he]; exact Finset.mem_union_left _ hL
        exact (Finset.mem_erase.mp this).1 rfl
      have htR_mem : t ∈ tauRight B (H ∩ R_block n l) := (Finset.mem_union.mp ht).resolve_left ht_notL
      refine ⟨htR_mem, ?_⟩
      ext z
      have hdisj1 : Disjoint (tauLeft A (H ∩ L_block n l)) (tauRight B ((H ∩ R_block n l).erase x)) :=
        Disjoint.mono (tauLeft_subset _ _) (tauRight_subset _ _) hdisjAB
      constructor
      · intro hz
        have hz_notL : z ∉ tauLeft A (H ∩ L_block n l) := Finset.disjoint_right.mp hdisj1 hz
        have hz_er : z ∈ T.erase t := by rw [← he]; exact Finset.mem_union_right _ hz
        rcases Finset.mem_erase.mp hz_er with ⟨hzt, hzT⟩
        exact Finset.mem_erase.mpr ⟨hzt, (Finset.mem_union.mp hzT).resolve_left hz_notL⟩
      · intro hz
        rcases Finset.mem_erase.mp hz with ⟨hzt, hzR⟩
        have hz_notL : z ∉ tauLeft A (H ∩ L_block n l) := Finset.disjoint_right.mp hdisjT hzR
        have hz_er : z ∈ T.erase t := Finset.mem_erase.mpr ⟨hzt, Finset.mem_union_right _ hzR⟩
        rw [← he] at hz_er
        exact (Finset.mem_union.mp hz_er).resolve_left hz_notL
    rcases mem_L_or_R n l x1 with hx1L | hx1R <;> rcases mem_L_or_R n l x2 with hx2L | hx2R
    · obtain ⟨ht1L, her1⟩ := hprojL hx1L ht1 he1
      obtain ⟨ht2L, her2⟩ := hprojL hx2L ht2 he2
      exact tauLeft_erase_mono htL (Finset.mem_inter.mpr ⟨hx1, hx1L⟩) (Finset.mem_inter.mpr ⟨hx2, hx2L⟩)
        h12 ht1L ht2L her1 her2
    · obtain ⟨ht1L, _⟩ := hprojL hx1L ht1 he1
      obtain ⟨ht2R, _⟩ := hprojR hx2R ht2 he2
      exact le_of_lt (L_lt_R (hAL (tauLeft_subset _ _ ht1L)) (hBR (tauRight_subset _ _ ht2R)))
    · exact absurd h12 (not_lt_of_gt (L_lt_R hx2L hx1R))
    · obtain ⟨ht1R, her1⟩ := hprojR hx1R ht1 he1
      obtain ⟨ht2R, her2⟩ := hprojR hx2R ht2 he2
      exact tauRight_erase_mono htR (Finset.mem_inter.mpr ⟨hx1, hx1R⟩) (Finset.mem_inter.mpr ⟨hx2, hx2R⟩)
        h12 ht1R ht2R her1 her2

lemma isConsistent_yAB {n k l : ℕ} {A B : Finset (Fin n)}
    (hk : 3 ≤ k) (hAL : A ⊆ L_block n l) (hBR : B ⊆ R_block n l)
    (hAc : A.card = k + 1) (hBc : B.card = k + 1) :
    IsConsistent n k (yAB_set n k l A B) := by
  have hAB : ∀ a ∈ A, ∀ b ∈ B, a < b := fun a ha b hb => L_lt_R (hAL ha) (hBR hb)
  refine ⟨fun F hF => (mem_yAB_set.mp hF).1, fun H hHc => ?_⟩
  by_cases htL : hasLeftTrail A (H ∩ L_block n l)
  · by_cases htR : hasRightTrail B (H ∩ R_block n l)
    · -- Both trails defined!
      obtain ⟨hTsub, hTcard, hspec, hmono⟩ := totalTrail_erase_spec hAL hBR htL htR
      set T := tauLeft A (H ∩ L_block n l) ∪ tauRight B (H ∩ R_block n l)
      rcases inYAB_packet_consistent hk hAc hBc hAB hTsub (hTcard.trans hHc) with h1 | h2
      · left; intro i hi j hj hij hmi
        rw [mem_yAB_set] at hmi ⊢
        refine ⟨by rw [Finset.card_erase_of_mem hj, hHc]; omega, ?_⟩
        obtain ⟨htLi, htRi, ti, htiT, hei⟩ := hspec i hi
        obtain ⟨htLj, htRj, tj, htjT, hej⟩ := hspec j hj
        unfold inYAB_global at hmi ⊢
        have hin_i : inYAB A B (T.erase ti) := by
          rw [← hei]; rcases hmi.2 with h | h | h
          · exact absurd htLi h
          · exact absurd htRi h
          · exact h
        right; right; rw [hej]
        have hle := hmono i hi j hj hij ti htiT tj htjT hei hej
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hin_i
        · exact h1 ti htiT tj htjT hlt hin_i
      · right; intro i hi j hj hij hmj
        rw [mem_yAB_set] at hmj ⊢
        refine ⟨by rw [Finset.card_erase_of_mem hi, hHc]; omega, ?_⟩
        obtain ⟨htLi, htRi, ti, htiT, hei⟩ := hspec i hi
        obtain ⟨htLj, htRj, tj, htjT, hej⟩ := hspec j hj
        unfold inYAB_global at hmj ⊢
        have hin_j : inYAB A B (T.erase tj) := by
          rw [← hej]; rcases hmj.2 with h | h | h
          · exact absurd htLj h
          · exact absurd htRj h
          · exact h
        right; right; rw [hei]
        have hle := hmono i hi j hj hij ti htiT tj htjT hei hej
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hin_j
        · exact h2 ti htiT tj htjT hlt hin_j
    · -- Left trail defined, right trail undefined -> RIGHT branch!
      obtain ⟨d, hfail, hrep⟩ := tauRight_undefined_repair htR
      right; intro i hi j hj hij hmj
      rw [mem_yAB_set] at hmj ⊢
      refine ⟨by rw [Finset.card_erase_of_mem hi, hHc]; omega, ?_⟩
      rcases mem_L_or_R n l i with hiL | hiR
      · obtain ⟨_, h2⟩ := erase_inter_L_of_mem_L (S := H) hiL
        exact Or.inr (Or.inl (by rw [h2]; exact htR))
      · obtain ⟨h1i, h2i⟩ := erase_inter_R_of_mem_R (S := H) hiR
        by_cases hid : i < d
        · exact Or.inr (Or.inl (by rw [h2i]; exact hfail i (Finset.mem_inter.mpr ⟨hi, hiR⟩) hid))
        · have hdi : d ≤ i := not_lt.mp hid
          have hjR : j ∈ R_block n l := by
            rcases mem_L_or_R n l j with hjL | hjR
            · exact absurd hij (not_lt_of_gt (L_lt_R hjL hiR))
            · exact hjR
          obtain ⟨h1j, h2j⟩ := erase_inter_R_of_mem_R (S := H) hjR
          have hr := hrep i (Finset.mem_inter.mpr ⟨hi, hiR⟩) j (Finset.mem_inter.mpr ⟨hj, hjR⟩)
            hdi (le_trans hdi (le_of_lt hij))
          unfold inYAB_global at hmj ⊢
          rw [h1i, h2i]; rw [h1j, h2j] at hmj
          by_cases hri : hasRightTrail B ((H ∩ R_block n l).erase i)
          · rw [hr.1, hr.2 hri]
            exact hmj.2
          · exact Or.inr (Or.inl hri)
  · by_cases htR : hasRightTrail B (H ∩ R_block n l)
    · -- Left trail undefined, right trail defined -> LEFT branch!
      obtain ⟨d, hfail, hrep⟩ := tauLeft_undefined_repair htL
      left; intro i hi j hj hij hmi
      rw [mem_yAB_set] at hmi ⊢
      refine ⟨by rw [Finset.card_erase_of_mem hj, hHc]; omega, ?_⟩
      rcases mem_L_or_R n l j with hjL | hjR
      · obtain ⟨h1j, h2j⟩ := erase_inter_L_of_mem_L (S := H) hjL
        by_cases hdj : d < j
        · exact Or.inl (by rw [h1j]; exact hfail j (Finset.mem_inter.mpr ⟨hj, hjL⟩) hdj)
        · have hjd : j ≤ d := not_lt.mp hdj
          have hiL : i ∈ L_block n l := by
            rcases mem_L_or_R n l i with hiL | hiR
            · exact hiL
            · exact absurd hij (not_lt_of_gt (L_lt_R hjL hiR))
          obtain ⟨h1i, h2i⟩ := erase_inter_L_of_mem_L (S := H) hiL
          have hr := hrep i (Finset.mem_inter.mpr ⟨hi, hiL⟩) j (Finset.mem_inter.mpr ⟨hj, hjL⟩)
            (le_trans (le_of_lt hij) hjd) hjd
          unfold inYAB_global at hmi ⊢
          rw [h1j, h2j]; rw [h1i, h2i] at hmi
          by_cases hli : hasLeftTrail A ((H ∩ L_block n l).erase i)
          · rw [← hr.1, ← hr.2 hli]; exact hmi.2
          · exact Or.inl (fun hlj => hli (hr.1.mpr hlj))
      · obtain ⟨h1, _⟩ := erase_inter_R_of_mem_R (S := H) hjR
        exact Or.inl (by rw [h1]; exact htL)
    · -- Both trails undefined: every facet fails at least one trail!
      left; intro i _ j hj _ _
      rw [mem_yAB_set]
      refine ⟨by rw [Finset.card_erase_of_mem hj, hHc]; omega, ?_⟩
      rcases mem_L_or_R n l j with hjL | hjR
      · obtain ⟨_, h2⟩ := erase_inter_L_of_mem_L (S := H) hjL
        exact Or.inr (Or.inl (by rw [h2]; exact htR))
      · obtain ⟨h1, _⟩ := erase_inter_R_of_mem_R (S := H) hjR
        exact Or.inl (by rw [h1]; exact htL)

noncomputable def yAB_cons {n k l : ℕ} {A B : Finset (Fin n)}
    (hk : 3 ≤ k) (hAL : A ⊆ L_block n l) (hBR : B ⊆ R_block n l)
    (hAc : A.card = k + 1) (hBc : B.card = k + 1) : Consistent n k :=
  ⟨yAB_set n k l A B, isConsistent_yAB hk hAL hBR hAc hBc⟩

/-! ### Auxiliary `z_A`, Flip Path `x_CD ≤_flip z_A`, Orientation `W`, and Lemma 25 -/

def zA_set (n k l : ℕ) (A : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  ((L_block n l).powersetCard (k + 1)).filter (fun F => ¬ coordLe A F) ∪
  (R_block n l).powersetCard (k + 1)

lemma isConsistent_zA {n k l : ℕ} (hk : 1 ≤ k) (A : Finset (Fin n)) :
    IsConsistent n k (zA_set n k l A) := by
  have hEq : zA_set n k l A =
      ((L_block n l).powersetCard (k + 1)).filter (fun F => ¬ coordLe A F) ∪
      ((R_block n l).powersetCard (k + 1)).filter (fun _ => True) := by
    simp [zA_set]
  rw [hEq]
  exact isConsistent_pure_down_up hk (fun F => ¬ coordLe A F) (fun _ => True)
    (fun _ _ _ _ _ _ h1 h2 h3 => h2 (coordLe_trans h3 h1))
    (fun _ _ _ _ _ _ _ _ => trivial)

def zA_cons {n k l : ℕ} (hk : 1 ≤ k) (A : Finset (Fin n)) : Consistent n k :=
  ⟨zA_set n k l A, isConsistent_zA hk A⟩

lemma xCD_flipOrder_zA {n k l : ℕ} (hk : 1 ≤ k) {A C D : Finset (Fin n)}
    (hnotAC : ¬ coordLe A C) :
    flipOrder (xAB_cons (n := n) (k := k) (l := l) hk C D)
              (zA_cons (n := n) (k := k) (l := l) hk A) := by
  classical
  set SL := (L_block n l).powersetCard (k + 1)
  set SR := (R_block n l).powersetCard (k + 1)
  have hdisj_LR_set : Disjoint SL SR := by
    rw [Finset.disjoint_left]; intro F hFL hFR
    have h1 := Finset.mem_powersetCard.mp hFL
    have h2 := Finset.mem_powersetCard.mp hFR
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
    exact Finset.disjoint_left.mp (disjoint_L_R n l) (h1.1 hx) (h2.1 hx)
  set UL := SL.filter (fun F => coordLe F C)
  set VL := SL.filter (fun F => ¬ coordLe A F)
  set UR := SR.filter (fun F => coordLe D F)
  set mid_set := VL ∪ UR
  have hmid_cons : IsConsistent n k mid_set :=
    isConsistent_pure_down_up hk (fun F => ¬ coordLe A F) (fun F => coordLe D F)
      (fun _ _ _ _ _ _ h1 h2 h3 => h2 (coordLe_trans h3 h1))
      (fun _ _ _ _ _ _ h1 h2 => coordLe_trans h2 h1)
  let mid : Consistent n k := ⟨mid_set, hmid_cons⟩
  -- Stage 1: xCD ≤_flip mid via `topo_sort_downset_path` on strict `coordLe` on `SL`
  let edgeL : Finset (Fin n) → Finset (Fin n) → Prop :=
    fun F G => F ∈ SL ∧ G ∈ SL ∧ coordLe F G ∧ F ≠ G
  have hacycL : ∀ F, ¬ Relation.TransGen edgeL F F := by
    have hlt : ∀ F G, Relation.TransGen edgeL F G → sumFin F < sumFin G := by
      intro F G h; induction h with
      | single h => exact sumFin_lt_of_coordLe_ne h.2.2.1 h.2.2.2
      | tail _ hbc ih => exact lt_trans ih (sumFin_lt_of_coordLe_ne hbc.2.2.1 hbc.2.2.2)
    intro F h; exact lt_irrefl _ (hlt F F h)
  have hUL_sub : UL ⊆ VL := by
    intro F hF
    rcases Finset.mem_filter.mp hF with ⟨hFS, hFC⟩
    exact Finset.mem_filter.mpr ⟨hFS, fun hAF => hnotAC (coordLe_trans hAF hFC)⟩
  have hUL_down : ∀ a b, edgeL a b → b ∈ UL → a ∈ UL := by
    intro a b hab hb
    exact Finset.mem_filter.mpr ⟨hab.1, coordLe_trans hab.2.2.1 (Finset.mem_filter.mp hb).2⟩
  have hVL_down : ∀ a b, edgeL a b → b ∈ VL → a ∈ VL := by
    intro a b hab hb
    exact Finset.mem_filter.mpr ⟨hab.1, fun hAa => (Finset.mem_filter.mp hb).2 (coordLe_trans hAa hab.2.2.1)⟩
  have hpathL := topo_sort_downset_path edgeL hacycL UL VL hUL_sub hUL_down hVL_down
  have hstage1 : flipOrder (xAB_cons (n := n) (k := k) (l := l) hk C D) mid := by
    have liftL : ∀ {W1 W2 : {S : Finset (Finset (Fin n)) // ∀ a b, edgeL a b → b ∈ S → a ∈ S}},
        W1.val ⊆ SL → W2.val ⊆ SL →
        Relation.ReflTransGen
          (fun A B : {S : Finset (Finset (Fin n)) // ∀ a b, edgeL a b → b ∈ S → a ∈ S} =>
            ∃ t, t ∉ A.val ∧ B.val = insert t A.val) W1 W2 →
        ∀ h1 : IsConsistent n k (W1.val ∪ UR), ∀ h2 : IsConsistent n k (W2.val ∪ UR),
          flipOrder ⟨W1.val ∪ UR, h1⟩ ⟨W2.val ∪ UR, h2⟩ := by
      intro W1 W2 hW1 hW2 hp
      induction hp with
      | refl => intro h1 h2; exact Relation.ReflTransGen.refl
      | @tail B C hAB hBC ih =>
        intro h1 h2
        rcases hBC with ⟨t, htB, hEq⟩
        have hBsub : B.val ⊆ SL := Finset.Subset.trans (by rw [hEq]; exact Finset.subset_insert t B.val) hW2
        have hBcons : IsConsistent n k (B.val ∪ UR) := by
          have hEqB : B.val ∪ UR =
              SL.filter (fun F => F ∈ B.val) ∪ SR.filter (fun F => coordLe D F) := by
            congr 1; ext F; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hBsub h, h⟩, fun h => h.2⟩
          rw [hEqB]
          refine isConsistent_pure_down_up hk (fun F => F ∈ B.val) (fun F => coordLe D F)
            (fun F G hFL hGL hFc hGc hFG hGB => ?_)
            (fun _ _ _ _ _ _ h1' h2' => coordLe_trans h2' h1')
          by_cases hEqFG : F = G
          · exact hEqFG ▸ hGB
          · exact B.property F G ⟨Finset.mem_powersetCard.mpr ⟨hFL, hFc⟩,
              Finset.mem_powersetCard.mpr ⟨hGL, hGc⟩, hFG, hEqFG⟩ hGB
        have htSL : t ∈ SL := hW2 (hEq ▸ Finset.mem_insert_self t B.val)
        have ht_notUR : t ∉ UR := fun h =>
          Finset.disjoint_left.mp hdisj_LR_set htSL (Finset.mem_filter.mp h).1
        refine Relation.ReflTransGen.tail (ih hBsub h1 hBcons) ⟨t, ?_, ?_⟩
        · intro h; rcases Finset.mem_union.mp h with hB | hR
          · exact htB hB
          · exact ht_notUR hR
        · show C.val ∪ UR = insert t (B.val ∪ UR)
          rw [hEq, Finset.insert_union]
    exact liftL (Finset.filter_subset _ SL) (Finset.filter_subset _ SL) hpathL
      (isConsistent_xAB hk C D) hmid_cons
  -- Stage 2: mid ≤_flip zA via `topo_sort_downset_path` on reverse `coordLe` on `SR`
  let edgeR : Finset (Fin n) → Finset (Fin n) → Prop :=
    fun F G => F ∈ SR ∧ G ∈ SR ∧ coordLe G F ∧ F ≠ G
  have hacycR : ∀ F, ¬ Relation.TransGen edgeR F F := by
    have hgt : ∀ F G, Relation.TransGen edgeR F G → sumFin G < sumFin F := by
      intro F G h; induction h with
      | single h => exact sumFin_lt_of_coordLe_ne h.2.2.1 h.2.2.2.symm
      | tail _ hbc ih => exact lt_trans (sumFin_lt_of_coordLe_ne hbc.2.2.1 hbc.2.2.2.symm) ih
    intro F h; exact lt_irrefl _ (hgt F F h)
  have hUR_down : ∀ a b, edgeR a b → b ∈ UR → a ∈ UR := by
    intro a b hab hb
    exact Finset.mem_filter.mpr ⟨hab.1, coordLe_trans (Finset.mem_filter.mp hb).2 hab.2.2.1⟩
  have hSR_down : ∀ a b, edgeR a b → b ∈ SR → a ∈ SR := fun _ _ hab _ => hab.1
  have hpathR := topo_sort_downset_path edgeR hacycR UR SR (Finset.filter_subset _ SR) hUR_down hSR_down
  have hstage2 : flipOrder mid (zA_cons (n := n) (k := k) (l := l) hk A) := by
    have liftR : ∀ {W1 W2 : {S : Finset (Finset (Fin n)) // ∀ a b, edgeR a b → b ∈ S → a ∈ S}},
        W1.val ⊆ SR → W2.val ⊆ SR →
        Relation.ReflTransGen
          (fun A B : {S : Finset (Finset (Fin n)) // ∀ a b, edgeR a b → b ∈ S → a ∈ S} =>
            ∃ t, t ∉ A.val ∧ B.val = insert t A.val) W1 W2 →
        ∀ h1 : IsConsistent n k (VL ∪ W1.val), ∀ h2 : IsConsistent n k (VL ∪ W2.val),
          flipOrder ⟨VL ∪ W1.val, h1⟩ ⟨VL ∪ W2.val, h2⟩ := by
      intro W1 W2 hW1 hW2 hp
      induction hp with
      | refl => intro h1 h2; exact Relation.ReflTransGen.refl
      | @tail B C hAB hBC ih =>
        intro h1 h2
        rcases hBC with ⟨t, htB, hEq⟩
        have hBsub : B.val ⊆ SR := Finset.Subset.trans (by rw [hEq]; exact Finset.subset_insert t B.val) hW2
        have hBcons : IsConsistent n k (VL ∪ B.val) := by
          have hEqB : VL ∪ B.val =
              SL.filter (fun F => ¬ coordLe A F) ∪ SR.filter (fun F => F ∈ B.val) := by
            congr 1; ext F; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hBsub h, h⟩, fun h => h.2⟩
          rw [hEqB]
          refine isConsistent_pure_down_up hk (fun F => ¬ coordLe A F) (fun F => F ∈ B.val)
            (fun _ _ _ _ _ _ h1' h2' h3' => h2' (coordLe_trans h3' h1'))
            (fun F G hFR hGR hFc hGc hFG hFB => ?_)
          by_cases hEqFG : F = G
          · exact hEqFG ▸ hFB
          · exact B.property G F ⟨Finset.mem_powersetCard.mpr ⟨hGR, hGc⟩,
              Finset.mem_powersetCard.mpr ⟨hFR, hFc⟩, hFG, Ne.symm hEqFG⟩ hFB
        have htSR : t ∈ SR := hW2 (hEq ▸ Finset.mem_insert_self t B.val)
        have ht_notVL : t ∉ VL := fun h =>
          Finset.disjoint_right.mp hdisj_LR_set htSR (Finset.mem_filter.mp h).1
        refine Relation.ReflTransGen.tail (ih hBsub h1 hBcons) ⟨t, ?_, ?_⟩
        · intro h; rcases Finset.mem_union.mp h with hL | hB
          · exact ht_notVL hL
          · exact htB hB
        · show VL ∪ C.val = insert t (VL ∪ B.val)
          rw [hEq, Finset.union_insert]
    exact liftR (Finset.filter_subset _ SR) (Finset.Subset.refl SR) hpathR
      hmid_cons (isConsistent_zA (l := l) hk A)
  exact Relation.ReflTransGen.trans hstage1 hstage2

/-! ### Packet Orientation `W` and `z_A ≤_flip y_AB` (Lemma 25 Steps 1–3) -/

def isPosLocal {n : ℕ} (k : ℕ) (A B J : Finset (Fin n)) : Prop :=
  (2 ≤ (J ∩ A).card ∧ (J ∩ A).card ≤ k ∧ ¬ firstJ 2 A ⊆ J ∧
    ((J ∩ A).card = 2 ∨ lastJ 2 B ⊆ J)) ∨
  (A ⊆ J ∧ Disjoint (J ∩ B) (lastJ 2 B))

def inW (n k l : ℕ) (A B H : Finset (Fin n)) : Prop :=
  if hasLeftTrail A (H ∩ L_block n l) then
    if hasRightTrail B (H ∩ R_block n l) then
      isPosLocal k A B (tauLeft A (H ∩ L_block n l) ∪ tauRight B (H ∩ R_block n l))
    else False
  else 2 ≤ (H ∩ L_block n l).card

noncomputable def W_orient (n k l : ℕ) (A B : Finset (Fin n)) : Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ.powersetCard (k + 2)).filter (inW n k l A B)

lemma mem_W_orient {n k l : ℕ} {A B H : Finset (Fin n)} :
    H ∈ W_orient n k l A B ↔ H.card = k + 2 ∧ inW n k l A B H := by
  classical
  unfold W_orient
  simp [Finset.mem_filter, Finset.mem_powersetCard]

lemma firstJ_downset {n : ℕ} {j : ℕ} {S : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ S) (hy : y ∈ firstJ j S) (hxy : x < y) : x ∈ firstJ j S := by
  have hyS := firstJ_subset j S hy
  rw [mem_firstJ_iff_lt_count hx]
  have hyc := (mem_firstJ_iff_lt_count hyS).mp hy
  have hsub : S.filter (· < x) ⊆ S.filter (· < y) := fun z hz =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, lt_trans (Finset.mem_filter.mp hz).2 hxy⟩
  exact lt_of_le_of_lt (Finset.card_le_card hsub) hyc

lemma lastJ_upset {n : ℕ} {j : ℕ} {S : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ lastJ j S) (hy : y ∈ S) (hxy : x < y) : y ∈ lastJ j S := by
  have hxS := lastJ_subset j S hx
  rw [mem_lastJ_iff_gt_count hy]
  have hxc := (mem_lastJ_iff_gt_count hxS).mp hx
  have hsub : S.filter (fun z => y < z) ⊆ S.filter (fun z => x < z) := fun z hz =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, lt_trans hxy (Finset.mem_filter.mp hz).2⟩
  exact lt_of_le_of_lt (Finset.card_le_card hsub) hxc

lemma card_inter_AB_split {n : ℕ} {A B S : Finset (Fin n)}
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b) (hsub : S ⊆ A ∪ B) :
    (S ∩ A).card + (S ∩ B).card = S.card := by
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB; exact lt_irrefl x (hAB x hxA x hxB)
  rw [← Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro hx; rcases Finset.mem_union.mp (hsub hx) with hA | hB
    · exact Or.inl ⟨hx, hA⟩
    · exact Or.inr ⟨hx, hB⟩

lemma yAB_local_of_isPosLocal {n k : ℕ} {A B T : Finset (Fin n)}
    (hk : 3 ≤ k) (hAc : A.card = k + 1) (hBc : B.card = k + 1)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b)
    (hTsub : T ⊆ A ∪ B) (hTcard : T.card = k + 2)
    (hpos : isPosLocal k A B T) :
    ∀ i ∈ T, ∀ j ∈ T, i < j → inYAB A B (T.erase i) → inYAB A B (T.erase j) := by
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB; exact lt_irrefl x (hAB x hxA x hxB)
  have hsplitT := card_inter_AB_split hAB hTsub
  rcases hpos with ⟨hTA_ge2, hTA_lek, hnoF2, h2_or_L2⟩ | ⟨hAT, hdisjL2⟩
  · -- Case (1): No facet of `T` is A-leaning, and `B ⊈ T` so `¬ isBLeaning` is LEFT-branch!
    have hnoA : ∀ x ∈ T, ¬ isALeaning A B (T.erase x) := by
      intro x hx hAL
      rcases h2_or_L2 with hTA2 | hL2
      · rcases hAL.2.2.2 with hf2 | hB1
        · exact hnoF2 (Finset.Subset.trans hf2 (Finset.erase_subset x T))
        · have hTB : (T ∩ B).card = k := by omega
          have hle : (T ∩ B).card - 1 ≤ (T.erase x ∩ B).card := by
            have hsub : (T ∩ B).erase x ⊆ T.erase x ∩ B := by
              intro z hz; rcases Finset.mem_erase.mp hz with ⟨hzx, hz'⟩
              rcases Finset.mem_inter.mp hz' with ⟨hzT, hzB⟩
              exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hzx, hzT⟩, hzB⟩
            have hce : (T ∩ B).card - 1 ≤ ((T ∩ B).erase x).card := by
              by_cases h : x ∈ T ∩ B
              · rw [Finset.card_erase_of_mem h]
              · rw [Finset.erase_eq_of_notMem h]; omega
            exact le_trans hce (Finset.card_le_card hsub)
          omega
      · have hcard2 : (lastJ 2 B).card = 2 := lastJ_card (by omega)
        have hsub : lastJ 2 B ⊆ {x} := by
          intro z hz
          rw [Finset.mem_singleton]
          by_contra hzx
          exact Finset.disjoint_left.mp hAL.2.2.1 (Finset.mem_erase.mpr ⟨hzx, hL2 hz⟩) hz
        have := Finset.card_le_card hsub
        simp [hcard2] at this
    have hnotBT : ¬ B ⊆ T := by
      intro hBT
      have : B.card ≤ (T ∩ B).card :=
        Finset.card_le_card fun z hz => Finset.mem_inter.mpr ⟨hBT hz, hz⟩
      omega
    intro i hi j hj hij hmi
    refine ⟨hnoA j hj, fun hBLj => hmi.2 ?_⟩
    -- Use `isALeaning_ext_downset` via `Fin.rev`!
    have hrevAB : ∀ a ∈ revSet B, ∀ b ∈ revSet A, a < b := by
      intro a ha b hb
      rcases Finset.mem_image.mp ha with ⟨x, hxB, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨y, hyA, rfl⟩
      exact Fin.rev_lt_rev.mpr (hAB y hyA x hxB)
    have hrevTsub : revSet T ⊆ revSet B ∪ revSet A := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨w, hwT, rfl⟩
      rcases Finset.mem_union.mp (hTsub hwT) with hA | hB
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hA)
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hB)
    have hdown := isALeaning_ext_downset hk (by rw [revSet_card]; exact hBc) (by rw [revSet_card]; exact hAc)
      hrevAB
      (Finset.Subset.trans (Finset.erase_subset (Fin.rev i) (revSet T)) hrevTsub)
      (Finset.Subset.trans (Finset.erase_subset (Fin.rev j) (revSet T)) hrevTsub)
      (by rw [Finset.card_erase_of_mem (show Fin.rev i ∈ revSet T from Finset.mem_image_of_mem _ hi), revSet_card, hTcard]; omega)
      (by rw [Finset.card_erase_of_mem (show Fin.rev j ∈ revSet T from Finset.mem_image_of_mem _ hj), revSet_card, hTcard]; omega)
      (coordLe_erase_of_lt (Finset.mem_image_of_mem _ hj) (Finset.mem_image_of_mem _ hi) (Fin.rev_lt_rev.mpr hij))
      (Or.inr (by rw [← revSet_erase]; exact (isBLeaning_iff_rev A B (T.erase j)).mp hBLj))
    have hne : (revSet T).erase (Fin.rev i) ≠ revSet B := by
      intro heq
      apply hnotBT
      intro z hz
      have hz' : Fin.rev z ∈ (revSet T).erase (Fin.rev i) := heq.symm ▸ Finset.mem_image_of_mem _ hz
      have hzT := Finset.mem_of_mem_erase hz'
      rcases Finset.mem_image.mp hzT with ⟨w, hwT, hweq⟩
      exact Fin.rev_injective hweq ▸ hwT
    have hAL_rev := hdown.resolve_left hne
    rw [← revSet_erase] at hAL_rev
    exact (isBLeaning_iff_rev A B (T.erase i)).mpr hAL_rev
  · -- Case (2): `A ⊆ T` and `Disjoint (T ∩ B) (lastJ 2 B)` -> `T = insert b A` with `b ∉ lastJ 2 B`!
    have hTB1 : (T ∩ B).card = 1 := by
      have hTA_eq : T ∩ A = A := Finset.inter_eq_right.mpr hAT
      rw [hTA_eq, hAc, hTcard] at hsplitT; omega
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hTB1
    have hbT : b ∈ T := (Finset.mem_inter.mp (hb_eq.symm ▸ Finset.mem_singleton_self b)).1
    have hbB : b ∈ B := (Finset.mem_inter.mp (hb_eq.symm ▸ Finset.mem_singleton_self b)).2
    have hb_notL2 : b ∉ lastJ 2 B :=
      Finset.disjoint_left.mp hdisjL2 (hb_eq.symm ▸ Finset.mem_singleton_self b)
    intro i hi j hj hij hmi
    by_cases hjb : j = b
    · subst j
      have hTj : T.erase b = A := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          rcases Finset.mem_erase.mp hz with ⟨hzb, hzT⟩
          rcases Finset.mem_union.mp (hTsub hzT) with hzA | hzB
          · exact hzA
          · exfalso
            have : z ∈ T ∩ B := Finset.mem_inter.mpr ⟨hzT, hzB⟩
            rw [hb_eq, Finset.mem_singleton] at this
            exact hzb this
        · rw [Finset.card_erase_of_mem hbT, hTcard, hAc]; omega
      rw [hTj]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨x, hx⟩ := h.2.1; exact Finset.disjoint_left.mp hdisjAB (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
      · obtain ⟨x, hx⟩ := h.2.1; exact Finset.disjoint_left.mp hdisjAB (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
    · exfalso
      have hiA : i ∈ A := by
        rcases Finset.mem_union.mp (hTsub hi) with hA | hB
        · exact hA
        · exfalso
          have hib : i = b := Finset.mem_singleton.mp (hb_eq ▸ Finset.mem_inter.mpr ⟨hi, hB⟩)
          have hjA : j ∈ A := by
            rcases Finset.mem_union.mp (hTsub hj) with hA | hB'
            · exact hA
            · exact absurd (Finset.mem_singleton.mp (hb_eq ▸ Finset.mem_inter.mpr ⟨hj, hB'⟩)) hjb
          exact not_lt_of_gt hij (hib ▸ hAB j hjA b hbB)
      have hbi : b ≠ i := ne_of_gt (hAB i hiA b hbB)
      apply hmi.1
      have hErB : T.erase i ∩ B = {b} := by
        ext z; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, hzT⟩, hzB⟩; exact Finset.mem_singleton.mp (hb_eq ▸ Finset.mem_inter.mpr ⟨hzT, hzB⟩)
        · rintro rfl; exact ⟨⟨hbi, hbT⟩, hbB⟩
      have hErA : T.erase i ∩ A = A.erase i := by
        ext z; simp only [Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, hAT h2⟩, h2⟩⟩
      refine ⟨?_, ?_, ?_, Or.inr (by rw [hErB, Finset.card_singleton])⟩
      · rw [hErA]; exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hiA, hAc]; omega)
      · rw [hErB]; exact Finset.singleton_nonempty b
      · rw [Finset.disjoint_left]; intro z hz1 hz2
        have hz_eq : z = b := Finset.mem_singleton.mp (hErB ▸ Finset.mem_inter.mpr ⟨hz1, lastJ_subset 2 B hz2⟩)
        exact hb_notL2 (hz_eq ▸ hz2)

lemma yAB_local_of_not_isPosLocal {n k : ℕ} {A B T : Finset (Fin n)}
    (hk : 3 ≤ k) (hAc : A.card = k + 1) (hBc : B.card = k + 1)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b)
    (hTsub : T ⊆ A ∪ B) (hTcard : T.card = k + 2)
    (hneg : ¬ isPosLocal k A B T) :
    ∀ i ∈ T, ∀ j ∈ T, i < j → inYAB A B (T.erase j) → inYAB A B (T.erase i) := by
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB; exact lt_irrefl x (hAB x hxA x hxB)
  have hsplitT := card_inter_AB_split hAB hTsub
  have hTA_le : (T ∩ A).card ≤ k + 1 := hAc ▸ Finset.card_le_card Finset.inter_subset_right
  have hTB_le : (T ∩ B).card ≤ k + 1 := hBc ▸ Finset.card_le_card Finset.inter_subset_right
  by_cases hTA1 : (T ∩ A).card = 1
  · -- `B ⊆ T`, `T = insert a B`
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hTA1
    have haT : a ∈ T := (Finset.mem_inter.mp (ha_eq.symm ▸ Finset.mem_singleton_self a)).1
    have haA : a ∈ A := (Finset.mem_inter.mp (ha_eq.symm ▸ Finset.mem_singleton_self a)).2
    have hBT : B ⊆ T := by
      have hTB_eq : T ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      rw [← hTB_eq]; exact Finset.inter_subset_left
    intro i hi j hj hij hmj
    by_cases hia : i = a
    · subst i
      have hTi : T.erase a = B := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          rcases Finset.mem_erase.mp hz with ⟨hza, hzT⟩
          rcases Finset.mem_union.mp (hTsub hzT) with hzA | hzB
          · exact absurd (Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_inter.mpr ⟨hzT, hzA⟩)) hza
          · exact hzB
        · rw [Finset.card_erase_of_mem haT, hTcard, hBc]; omega
      rw [hTi]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨x, hx⟩ := h.1; exact Finset.disjoint_left.mp hdisjAB (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hx).1
      · obtain ⟨x, hx⟩ := h.1; exact Finset.disjoint_left.mp hdisjAB (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hx).1
    · have hiB : i ∈ B := by
        rcases Finset.mem_union.mp (hTsub hi) with hA | hB
        · exact absurd (Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_inter.mpr ⟨hi, hA⟩)) hia
        · exact hB
      have hjB : j ∈ B := by
        rcases Finset.mem_union.mp (hTsub hj) with hA | hB
        · exfalso
          have hja : j = a := Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_inter.mpr ⟨hj, hA⟩)
          exact not_lt_of_gt hij (hja ▸ hAB a haA i hiB)
        · exact hB
      have ha_F2 : a ∈ firstJ 2 A := by
        by_contra ha_notF2
        apply hmj.2
        have hErA : T.erase j ∩ A = {a} := by
          ext z; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨_, hzT⟩, hzA⟩; exact Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_inter.mpr ⟨hzT, hzA⟩)
          · rintro hz; rw [hz]; exact ⟨⟨ne_of_lt (hAB a haA j hjB), haT⟩, haA⟩
        have hErB : T.erase j ∩ B = B.erase j := by
          ext z; simp only [Finset.mem_inter, Finset.mem_erase]
          exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, hBT h2⟩, h2⟩⟩
        refine ⟨?_, ?_, ?_, Or.inr (by rw [hErA, Finset.card_singleton])⟩
        · rw [hErA]; exact Finset.singleton_nonempty a
        · rw [hErB]; exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hjB, hBc]; omega)
        · rw [Finset.disjoint_left]; intro z hz1 hz2
          have hz_eq : z = a := Finset.mem_singleton.mp (hErA ▸ Finset.mem_inter.mpr ⟨hz1, firstJ_subset 2 A hz2⟩)
          exact ha_notF2 (hz_eq ▸ hz2)
      refine ⟨fun hAL => ?_, fun hBL => ?_⟩
      · rcases hAL.2.2.2 with hf2 | hB1
        · have hle : (firstJ 2 A).card ≤ (T ∩ A).card :=
            Finset.card_le_card fun z hz =>
              Finset.mem_inter.mpr ⟨Finset.erase_subset i T (hf2 hz), firstJ_subset 2 A hz⟩
          rw [firstJ_card (by omega)] at hle; omega
        · have hErB : T.erase i ∩ B = B.erase i := by
            ext z; simp only [Finset.mem_inter, Finset.mem_erase]
            exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, hBT h2⟩, h2⟩⟩
          rw [hErB, Finset.card_erase_of_mem hiB, hBc] at hB1; omega
      · exact Finset.disjoint_left.mp hBL.2.2.1 (Finset.mem_erase.mpr ⟨Ne.symm hia, haT⟩) ha_F2
  · by_cases hTA_top : (T ∩ A).card = k + 1
    · -- `A ⊆ T`, `T = insert b A`, and `b ∈ lastJ 2 B` (since `¬ isPosLocal`)!
      have hAT : A ⊆ T := by
        have hTA_eq : T ∩ A = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        rw [← hTA_eq]; exact Finset.inter_subset_left
      have hnotDisj : ¬ Disjoint (T ∩ B) (lastJ 2 B) := fun hd => hneg (Or.inr ⟨hAT, hd⟩)
      have hTB1 : (T ∩ B).card = 1 := by omega
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hTB1
      have hbT : b ∈ T := (Finset.mem_inter.mp (hb_eq.symm ▸ Finset.mem_singleton_self b)).1
      have hbB : b ∈ B := (Finset.mem_inter.mp (hb_eq.symm ▸ Finset.mem_singleton_self b)).2
      have hbL2 : b ∈ lastJ 2 B := by
        by_contra hbnot
        apply hnotDisj
        rw [hb_eq, Finset.disjoint_singleton_left]; exact hbnot
      -- Every facet of `T` is in `inYAB`!
      intro i hi _ _ _ _
      by_cases hib : i = b
      · subst i
        have hTi : T.erase b = A := by
          apply Finset.eq_of_subset_of_card_le
          · intro z hz
            rcases Finset.mem_erase.mp hz with ⟨hzb, hzT⟩
            rcases Finset.mem_union.mp (hTsub hzT) with hzA | hzB
            · exact hzA
            · exact absurd (Finset.mem_singleton.mp (hb_eq ▸ Finset.mem_inter.mpr ⟨hzT, hzB⟩)) hzb
          · rw [Finset.card_erase_of_mem hbT, hTcard, hAc]; omega
        rw [hTi]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · obtain ⟨x, hx⟩ := h.2.1; exact Finset.disjoint_left.mp hdisjAB (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
        · obtain ⟨x, hx⟩ := h.2.1; exact Finset.disjoint_left.mp hdisjAB (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
      · refine ⟨fun hAL => ?_, fun hBL => ?_⟩
        · exact Finset.disjoint_left.mp hAL.2.2.1 (Finset.mem_erase.mpr ⟨Ne.symm hib, hbT⟩) hbL2
        · rcases hBL.2.2.2 with hl2 | hA1
          · have hle : (lastJ 2 B).card ≤ (T ∩ B).card :=
              Finset.card_le_card fun z hz =>
                Finset.mem_inter.mpr ⟨Finset.erase_subset i T (hl2 hz), lastJ_subset 2 B hz⟩
            rw [lastJ_card (by omega)] at hle; omega
          · have hiA : i ∈ A := by
              rcases Finset.mem_union.mp (hTsub hi) with hA | hB
              · exact hA
              · exact absurd (Finset.mem_singleton.mp (hb_eq ▸ Finset.mem_inter.mpr ⟨hi, hB⟩)) hib
            have hErA : T.erase i ∩ A = A.erase i := by
              ext z; simp only [Finset.mem_inter, Finset.mem_erase]
              exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, hAT h2⟩, h2⟩⟩
            rw [hErA, Finset.card_erase_of_mem hiA, hAc] at hA1; omega
    · -- `2 ≤ (T ∩ A).card ≤ k`: NO facet is B-leaning, and `A ⊈ T` so `¬ isALeaning` is RIGHT-branch!
      have hTA_ge2 : 2 ≤ (T ∩ A).card := by omega
      have hTA_lek : (T ∩ A).card ≤ k := by omega
      have hnoB : ∀ x ∈ T, ¬ isBLeaning A B (T.erase x) := by
        intro x hx hBL
        by_cases hF2 : firstJ 2 A ⊆ T
        · have hcard2 : (firstJ 2 A).card = 2 := firstJ_card (by omega)
          have hsub : firstJ 2 A ⊆ {x} := by
            intro z hz; rw [Finset.mem_singleton]; by_contra hzx
            exact Finset.disjoint_left.mp hBL.2.2.1 (Finset.mem_erase.mpr ⟨hzx, hF2 hz⟩) hz
          have := Finset.card_le_card hsub; simp [hcard2] at this
        · have hnot2_notL2 : (T ∩ A).card ≠ 2 ∧ ¬ lastJ 2 B ⊆ T := by
            constructor
            · intro h2; exact hneg (Or.inl ⟨hTA_ge2, hTA_lek, hF2, Or.inl h2⟩)
            · intro hL2; exact hneg (Or.inl ⟨hTA_ge2, hTA_lek, hF2, Or.inr hL2⟩)
          rcases hBL.2.2.2 with hl2 | hA1
          · exact hnot2_notL2.2 (Finset.Subset.trans hl2 (Finset.erase_subset x T))
          · have hle : (T ∩ A).card - 1 ≤ (T.erase x ∩ A).card := by
              have hsub : (T ∩ A).erase x ⊆ T.erase x ∩ A := by
                intro z hz; rcases Finset.mem_erase.mp hz with ⟨hzx, hz'⟩
                rcases Finset.mem_inter.mp hz' with ⟨hzT, hzA⟩
                exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hzx, hzT⟩, hzA⟩
              have hce : (T ∩ A).card - 1 ≤ ((T ∩ A).erase x).card := by
                by_cases h : x ∈ T ∩ A
                · rw [Finset.card_erase_of_mem h]
                · rw [Finset.erase_eq_of_notMem h]; omega
              exact le_trans hce (Finset.card_le_card hsub)
            omega
      have hnotAT : ¬ A ⊆ T := by
        intro hAT
        have : A.card ≤ (T ∩ A).card := Finset.card_le_card fun z hz => Finset.mem_inter.mpr ⟨hAT hz, hz⟩
        omega
      intro i hi j hj hij hmj
      refine ⟨fun hALi => hmj.1 ?_, hnoB i hi⟩
      have hdown := isALeaning_ext_downset hk hAc hBc hAB
        (Finset.Subset.trans (Finset.erase_subset j T) hTsub)
        (Finset.Subset.trans (Finset.erase_subset i T) hTsub)
        (by rw [Finset.card_erase_of_mem hj, hTcard]; omega)
        (by rw [Finset.card_erase_of_mem hi, hTcard]; omega)
        (coordLe_erase_of_lt hi hj hij) (Or.inr hALi)
      exact hdown.resolve_left (fun heq => hnotAT (heq ▸ Finset.erase_subset j T))

lemma isPosLocal_packet_consistent {n k : ℕ} {A B T : Finset (Fin n)}
    (hk : 3 ≤ k) (hAc : A.card = k + 1) (hBc : B.card = k + 1)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b)
    (hTsub : T ⊆ A ∪ B) (hTcard : T.card = k + 3) :
    (∀ i ∈ T, ∀ j ∈ T, i < j → isPosLocal k A B (T.erase i) → isPosLocal k A B (T.erase j)) ∨
    (∀ i ∈ T, ∀ j ∈ T, i < j → isPosLocal k A B (T.erase j) → isPosLocal k A B (T.erase i)) := by
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB; exact lt_irrefl x (hAB x hxA x hxB)
  have hsplitT := card_inter_AB_split hAB hTsub
  have hTA_le : (T ∩ A).card ≤ k + 1 := hAc ▸ Finset.card_le_card Finset.inter_subset_right
  have hTB_le : (T ∩ B).card ≤ k + 1 := hBc ▸ Finset.card_le_card Finset.inter_subset_right
  have herA_of_A : ∀ {x : Fin n}, x ∈ T → x ∈ A → (T.erase x ∩ A).card = (T ∩ A).card - 1 := by
    intro x hxT hxA
    have hEq : T.erase x ∩ A = (T ∩ A).erase x := by ext z; simp [Finset.mem_inter, Finset.mem_erase]
    rw [hEq, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hxT, hxA⟩)]
  have herA_of_B : ∀ {x : Fin n}, x ∈ B → T.erase x ∩ A = T ∩ A := by
    intro x hxB; ext z; simp only [Finset.mem_inter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨ne_of_lt (hAB z h2 x hxB), h1⟩, h2⟩⟩
  have hF2_of_B : ∀ {x : Fin n}, x ∈ B → (firstJ 2 A ⊆ T.erase x ↔ firstJ 2 A ⊆ T) := by
    intro x hxB
    exact ⟨fun h => Finset.Subset.trans h (Finset.erase_subset x T),
      fun h z hz => Finset.mem_erase.mpr ⟨ne_of_lt (hAB z (firstJ_subset 2 A hz) x hxB), h hz⟩⟩
  have hL2_of_A : ∀ {x : Fin n}, x ∈ A → (lastJ 2 B ⊆ T.erase x ↔ lastJ 2 B ⊆ T) := by
    intro x hxA
    exact ⟨fun h => Finset.Subset.trans h (Finset.erase_subset x T),
      fun h z hz => Finset.mem_erase.mpr ⟨ne_of_gt (hAB x hxA z (lastJ_subset 2 B hz)), h hz⟩⟩
  by_cases hc2 : (T ∩ A).card = 2
  · -- `c = 2`: LEFT branch!
    left; intro i hi j hj hij hpi
    have hiB : i ∈ B := by
      rcases Finset.mem_union.mp (hTsub hi) with hiA | hiB
      · exfalso
        have h1 : (T.erase i ∩ A).card = 1 := by rw [herA_of_A hi hiA, hc2]
        rcases hpi with ⟨hge2, _, _, _⟩ | ⟨hAT, _⟩
        · omega
        · have : A.card ≤ (T.erase i ∩ A).card := Finset.card_le_card fun z hz => Finset.mem_inter.mpr ⟨hAT hz, hz⟩
          omega
      · exact hiB
    have hjB : j ∈ B := by
      rcases Finset.mem_union.mp (hTsub hj) with hjA | hjB
      · exact absurd hij (not_lt_of_gt (hAB j hjA i hiB))
      · exact hjB
    have hnoF2 : ¬ firstJ 2 A ⊆ T := by
      rcases hpi with ⟨_, _, hno, _⟩ | ⟨hAT, _⟩
      · rwa [hF2_of_B hiB] at hno
      · exfalso
        have : A.card ≤ (T.erase i ∩ A).card := Finset.card_le_card fun z hz => Finset.mem_inter.mpr ⟨hAT hz, hz⟩
        rw [herA_of_B hiB, hc2, hAc] at this; omega
    left
    rw [herA_of_B hjB, hc2, hF2_of_B hjB]
    exact ⟨by omega, by omega, hnoF2, Or.inl rfl⟩
  · by_cases hctop : (T ∩ A).card = k + 1
    · -- `c = k + 1`: `A ⊆ T` and `(T ∩ B).card = 2`!
      have hAT : A ⊆ T := by
        have hTA_eq : T ∩ A = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        rw [← hTA_eq]; exact Finset.inter_subset_left
      have hTB2 : (T ∩ B).card = 2 := by omega
      by_cases hL2T : lastJ 2 B ⊆ T
      · -- `T ∩ B = lastJ 2 B` -> RIGHT branch!
        have hTB_eq : T ∩ B = lastJ 2 B :=
          Finset.eq_of_subset_of_card_le (by
            have hcard2 : (lastJ 2 B).card = 2 := lastJ_card (by omega)
            intro z hz
            by_contra hznot
            have : (insert z (lastJ 2 B)).card ≤ (T ∩ B).card :=
              Finset.card_le_card (Finset.insert_subset hz (fun w hw => Finset.mem_inter.mpr ⟨hL2T hw, lastJ_subset 2 B hw⟩))
            rw [Finset.card_insert_of_notMem hznot, hcard2, hTB2] at this; omega)
            (by rw [lastJ_card (by omega), hTB2])
        right; intro i hi j hj hij hpj
        have hjA : j ∈ A := by
          rcases Finset.mem_union.mp (hTsub hj) with hjA | hjB
          · exact hjA
          · exfalso
            rcases hpj with ⟨_, hlek, _, _⟩ | ⟨_, hdisj⟩
            · rw [herA_of_B hjB, hctop] at hlek; omega
            · have hcard1 : ((T ∩ B).erase j).card = 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hj, hjB⟩), hTB2]
              obtain ⟨b', hb'⟩ := Finset.card_pos.mp (by omega : 0 < ((T ∩ B).erase j).card)
              rcases Finset.mem_erase.mp hb' with ⟨hb'j, hb'TB⟩
              have hb'L2 : b' ∈ lastJ 2 B := hTB_eq ▸ hb'TB
              have hb'er : b' ∈ T.erase j ∩ B :=
                Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hb'j, (Finset.mem_inter.mp hb'TB).1⟩,
                  (Finset.mem_inter.mp hb'TB).2⟩
              exact Finset.disjoint_left.mp hdisj hb'er hb'L2
        have hiA : i ∈ A := by
          rcases Finset.mem_union.mp (hTsub hi) with hiA | hiB
          · exact hiA
          · exact absurd hij (not_lt_of_gt (hAB j hjA i hiB))
        have hjF2 : j ∈ firstJ 2 A := by
          rcases hpj with ⟨_, _, hno, _⟩ | ⟨hAj, _⟩
          · by_contra hjnot
            apply hno; intro z hz
            exact Finset.mem_erase.mpr ⟨fun h => hjnot (h ▸ hz), hAT (firstJ_subset 2 A hz)⟩
          · exfalso; exact (Finset.mem_erase.mp (hAj hjA)).1 rfl
        have hiF2 : i ∈ firstJ 2 A := firstJ_downset hiA hjF2 hij
        left
        refine ⟨by rw [herA_of_A hi hiA, hctop]; omega,
          by rw [herA_of_A hi hiA, hctop]; omega,
          fun hsub => (Finset.mem_erase.mp (hsub hiF2)).1 rfl,
          Or.inr ((hL2_of_A hiA).mpr hL2T)⟩
      · -- `¬ lastJ 2 B ⊆ T` -> LEFT branch!
        left; intro i hi j hj hij hpi
        have hiB : i ∈ B := by
          rcases Finset.mem_union.mp (hTsub hi) with hiA | hiB
          · exfalso
            rcases hpi with ⟨_, _, _, h2 | hl2⟩ | ⟨hAi, _⟩
            · rw [herA_of_A hi hiA, hctop] at h2; omega
            · exact hL2T (Finset.Subset.trans hl2 (Finset.erase_subset i T))
            · exact (Finset.mem_erase.mp (hAi hiA)).1 rfl
          · exact hiB
        have hjB : j ∈ B := by
          rcases Finset.mem_union.mp (hTsub hj) with hjA | hjB
          · exact absurd hij (not_lt_of_gt (hAB j hjA i hiB))
          · exact hjB
        have hTB_pair : T ∩ B = {i, j} := by
          apply Finset.eq_of_subset_of_card_le
          · intro z hz
            by_contra hnot
            have hle : (insert z ({i, j} : Finset (Fin n))).card ≤ (T ∩ B).card :=
              Finset.card_le_card (Finset.insert_subset hz (Finset.insert_subset
                (Finset.mem_inter.mpr ⟨hi, hiB⟩)
                (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hj, hjB⟩))))
            rw [Finset.card_insert_of_notMem hnot, Finset.card_pair (ne_of_lt hij), hTB2] at hle; omega
          · rw [Finset.card_pair (ne_of_lt hij), hTB2]
        have hj_notL2 : j ∉ lastJ 2 B := by
          rcases hpi with ⟨_, hlek, _, _⟩ | ⟨_, hdisj⟩
          · rw [herA_of_B hiB, hctop] at hlek; omega
          · exact Finset.disjoint_left.mp hdisj
              (Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨ne_of_gt hij, hj⟩, hjB⟩)
        have hi_notL2 : i ∉ lastJ 2 B := fun hiL2 => hj_notL2 (lastJ_upset hiL2 hjB hij)
        right
        refine ⟨fun z hz => Finset.mem_erase.mpr ⟨ne_of_lt (hAB z hz j hjB), hAT hz⟩, ?_⟩
        rw [Finset.disjoint_left]; intro z hz1 hz2
        have hzTB : z ∈ T ∩ B := Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_inter.mp hz1).1,
          (Finset.mem_inter.mp hz1).2⟩
        rw [hTB_pair, Finset.mem_insert, Finset.mem_singleton] at hzTB
        rcases hzTB with rfl | rfl
        · exact hi_notL2 hz2
        · exact (Finset.mem_erase.mp (Finset.mem_inter.mp hz1).1).1 rfl
    · -- `3 ≤ c ≤ k`: RIGHT branch ALWAYS holds!
      have hc_ge3 : 3 ≤ (T ∩ A).card := by omega
      have hc_lek : (T ∩ A).card ≤ k := by omega
      have hnoAsub : ∀ x ∈ T, ¬ A ⊆ T.erase x := by
        intro x _ hAx
        have hle : A.card ≤ (T ∩ A).card :=
          Finset.card_le_card fun z hz => Finset.mem_inter.mpr ⟨Finset.erase_subset x T (hAx hz), hz⟩
        omega
      right; intro i hi j hj hij hpj
      have hpj1 := hpj.resolve_right (fun h => hnoAsub j hj h.1)
      rcases Finset.mem_union.mp (hTsub hi) with hiA | hiB <;>
      rcases Finset.mem_union.mp (hTsub hj) with hjA | hjB
      · -- `i, j ∈ T ∩ A`: `¬ firstJ 2 A ⊆ T.erase j` implies `¬ firstJ 2 A ⊆ T.erase i`!
        have hnoF2i : ¬ firstJ 2 A ⊆ T.erase i := by
          intro hsub
          apply hpj1.2.2.1
          by_cases hF2T : firstJ 2 A ⊆ T
          · have hjF2 : j ∈ firstJ 2 A := by
              by_contra hjnot
              exact hpj1.2.2.1 fun z hz => Finset.mem_erase.mpr ⟨fun h => hjnot (h ▸ hz), hF2T hz⟩
            have hiF2 : i ∈ firstJ 2 A := firstJ_downset hiA hjF2 hij
            exact absurd (hsub hiF2) (by simp)
          · exact absurd (Finset.Subset.trans hsub (Finset.erase_subset i T)) hF2T
        have hcond : (T.erase i ∩ A).card = 2 ∨ lastJ 2 B ⊆ T.erase i := by
          rw [herA_of_A hi hiA, hL2_of_A hiA]
          rw [herA_of_A hj hjA, hL2_of_A hjA] at hpj1
          exact hpj1.2.2.2
        left
        refine ⟨by rw [herA_of_A hi hiA]; omega, by rw [herA_of_A hi hiA]; omega, hnoF2i, hcond⟩
      · -- `i ∈ T ∩ A`, `j ∈ T ∩ B`: `hpj1` gives `¬ firstJ 2 A ⊆ T` and `lastJ 2 B ⊆ T`!
        have hnoF2T : ¬ firstJ 2 A ⊆ T := fun h => hpj1.2.2.1 ((hF2_of_B hjB).mpr h)
        have hL2T : lastJ 2 B ⊆ T := by
          rw [herA_of_B hjB] at hpj1
          have hL2j : lastJ 2 B ⊆ T.erase j := hpj1.2.2.2.resolve_left (by omega)
          exact Finset.Subset.trans hL2j (Finset.erase_subset j T)
        left
        refine ⟨by rw [herA_of_A hi hiA]; omega, by rw [herA_of_A hi hiA]; omega,
          fun hsub => hnoF2T (Finset.Subset.trans hsub (Finset.erase_subset i T)),
          Or.inr ((hL2_of_A hiA).mpr hL2T)⟩
      · exact absurd hij (not_lt_of_gt (hAB j hjA i hiB))
      · -- `i, j ∈ T ∩ B`: `hpj1` gives `¬ firstJ 2 A ⊆ T` and `lastJ 2 B ⊆ T.erase j`, so `j ∉ lastJ 2 B`, hence `i ∉ lastJ 2 B`!
        have hnoF2T : ¬ firstJ 2 A ⊆ T := fun h => hpj1.2.2.1 ((hF2_of_B hjB).mpr h)
        have hL2j : lastJ 2 B ⊆ T.erase j := by
          rw [herA_of_B hjB] at hpj1
          exact hpj1.2.2.2.resolve_left (by omega)
        have hj_notL2 : j ∉ lastJ 2 B := fun hjL => (Finset.mem_erase.mp (hL2j hjL)).1 rfl
        have hi_notL2 : i ∉ lastJ 2 B := fun hiL => hj_notL2 (lastJ_upset hiL hjB hij)
        have hL2i : lastJ 2 B ⊆ T.erase i := fun z hz =>
          Finset.mem_erase.mpr ⟨fun h => hi_notL2 (h ▸ hz), Finset.erase_subset j T (hL2j hz)⟩
        left
        refine ⟨by rw [herA_of_B hiB]; omega, by rw [herA_of_B hiB]; omega,
          by rwa [hF2_of_B hiB], Or.inr hL2i⟩

lemma W_orient_consistent {n k l : ℕ} {A B : Finset (Fin n)}
    (hk : 3 ≤ k) (hAL : A ⊆ L_block n l) (hBR : B ⊆ R_block n l)
    (hAc : A.card = k + 1) (hBc : B.card = k + 1) :
    IsConsistent n (k + 1) (W_orient n k l A B) := by
  have hAB : ∀ a ∈ A, ∀ b ∈ B, a < b := fun a ha b hb => L_lt_R (hAL ha) (hBR hb)
  have hdisjAB : Disjoint A B := Disjoint.mono hAL hBR (disjoint_L_R n l)
  refine ⟨fun H hH => (mem_W_orient.mp hH).1, fun K hKc => ?_⟩
  by_cases htL : hasLeftTrail A (K ∩ L_block n l)
  · by_cases htR : hasRightTrail B (K ∩ R_block n l)
    · -- Both trails defined on `K`!
      obtain ⟨hTsub, hTcard, hspec, hmono⟩ := totalTrail_erase_spec hAL hBR htL htR
      set T := tauLeft A (K ∩ L_block n l) ∪ tauRight B (K ∩ R_block n l)
      rcases isPosLocal_packet_consistent hk hAc hBc hAB hTsub (hTcard.trans hKc) with h1 | h2
      · left; intro i hi j hj hij hmi
        rw [mem_W_orient] at hmi ⊢
        refine ⟨by rw [Finset.card_erase_of_mem hj, hKc]; omega, ?_⟩
        obtain ⟨htLi, htRi, ti, htiT, hei⟩ := hspec i hi
        obtain ⟨htLj, htRj, tj, htjT, hej⟩ := hspec j hj
        unfold inW at hmi ⊢
        simp only [htLi, htRi, htLj, htRj, ↓reduceIte] at hmi ⊢
        rw [hei] at hmi; rw [hej]
        have hle := hmono i hi j hj hij ti htiT tj htjT hei hej
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hmi.2
        · exact h1 ti htiT tj htjT hlt hmi.2
      · right; intro i hi j hj hij hmj
        rw [mem_W_orient] at hmj ⊢
        refine ⟨by rw [Finset.card_erase_of_mem hi, hKc]; omega, ?_⟩
        obtain ⟨htLi, htRi, ti, htiT, hei⟩ := hspec i hi
        obtain ⟨htLj, htRj, tj, htjT, hej⟩ := hspec j hj
        unfold inW at hmj ⊢
        simp only [htLi, htRi, htLj, htRj, ↓reduceIte] at hmj ⊢
        rw [hej] at hmj; rw [hei]
        have hle := hmono i hi j hj hij ti htiT tj htjT hei hej
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hmj.2
        · exact h2 ti htiT tj htjT hlt hmj.2
    · -- Left trail defined, right trail undefined -> LEFT branch!
      obtain ⟨d, hfail, hrep⟩ := tauRight_undefined_repair htR
      left; intro i hi j hj hij hmi
      rw [mem_W_orient] at hmi ⊢
      refine ⟨by rw [Finset.card_erase_of_mem hj, hKc]; omega, ?_⟩
      have hiR : i ∈ R_block n l := by
        rcases mem_L_or_R n l i with hiL | hiR
        · exfalso
          obtain ⟨h1i, h2i⟩ := erase_inter_L_of_mem_L (S := K) hiL
          have htLi := (tauLeft_erase_spec htL (Finset.mem_inter.mpr ⟨hi, hiL⟩)).1
          have hW := hmi.2
          unfold inW at hW
          rw [h1i, h2i] at hW
          simp only [htLi, htR, ↓reduceIte] at hW
        · exact hiR
      have hdi : d ≤ i := by
        by_contra hnot
        have hid : i < d := not_le.mp hnot
        obtain ⟨h1i, h2i⟩ := erase_inter_R_of_mem_R (S := K) hiR
        have hW := hmi.2
        unfold inW at hW
        rw [h1i, h2i] at hW
        simp only [htL, hfail i (Finset.mem_inter.mpr ⟨hi, hiR⟩) hid, ↓reduceIte] at hW
      have hjR : j ∈ R_block n l := by
        rcases mem_L_or_R n l j with hjL | hjR
        · exact absurd hij (not_lt_of_gt (L_lt_R hjL hiR))
        · exact hjR
      obtain ⟨h1i, h2i⟩ := erase_inter_R_of_mem_R (S := K) hiR
      obtain ⟨h1j, h2j⟩ := erase_inter_R_of_mem_R (S := K) hjR
      have hr := hrep i (Finset.mem_inter.mpr ⟨hi, hiR⟩) j (Finset.mem_inter.mpr ⟨hj, hjR⟩)
        hdi (le_trans hdi (le_of_lt hij))
      have hW := hmi.2
      unfold inW at hW ⊢
      rw [h1i, h2i] at hW; rw [h1j, h2j]
      simp only [htL, ↓reduceIte] at hW ⊢
      by_cases hri : hasRightTrail B ((K ∩ R_block n l).erase i)
      · have hrj := hr.1.mp hri
        simp only [hri, hrj, ↓reduceIte] at hW ⊢
        rwa [← hr.2 hri]
      · simp only [hri, ↓reduceIte] at hW
  · -- Left trail undefined on `K`: `s := (K ∩ L_block n l).card ≥ 1`!
    have hs_pos : 1 ≤ (K ∩ L_block n l).card := by
      by_contra h0
      have hemp : K ∩ L_block n l = ∅ := Finset.card_eq_zero.mp (by omega)
      exact htL (hemp ▸ (hasLeftTrail_empty A).1)
    by_cases hs1 : (K ∩ L_block n l).card = 1
    · -- `s = 1`: NO facet of `K` is in `W`!
      left; intro i hi _ _ _ hmi
      exfalso
      have hW := (mem_W_orient.mp hmi).2
      unfold inW at hW
      rcases mem_L_or_R n l i with hiL | hiR
      · obtain ⟨h1i, h2i⟩ := erase_inter_L_of_mem_L (S := K) hiL
        have hemp : (K ∩ L_block n l).erase i = ∅ := by
          have : ((K ∩ L_block n l).erase i).card = 0 := by
            rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hi, hiL⟩), hs1]
          exact Finset.card_eq_zero.mp this
        have hKR_card : (K ∩ R_block n l).card = k + 2 := by
          have := card_inter_L_add_R (n := n) (l := l) K; omega
        have hnotR : ¬ hasRightTrail B (K ∩ R_block n l) := fun hr => by
          have := hasRightTrail_card_le hr; omega
        rw [h1i, h2i, hemp] at hW
        simp only [(hasLeftTrail_empty A).1, hnotR, ↓reduceIte] at hW
      · obtain ⟨h1i, h2i⟩ := erase_inter_R_of_mem_R (S := K) hiR
        rw [h1i] at hW
        simp only [htL, ↓reduceIte] at hW
        omega
    · by_cases hs2 : (K ∩ L_block n l).card = 2
      · -- `s = 2`: `inW (K.erase x) ↔ x ∈ R`, so LEFT branch!
        left; intro i hi j hj hij hmi
        rw [mem_W_orient] at hmi ⊢
        refine ⟨by rw [Finset.card_erase_of_mem hj, hKc]; omega, ?_⟩
        have hiR : i ∈ R_block n l := by
          rcases mem_L_or_R n l i with hiL | hiR
          · exfalso
            obtain ⟨h1i, h2i⟩ := erase_inter_L_of_mem_L (S := K) hiL
            have hcard1 : ((K ∩ L_block n l).erase i).card = 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hi, hiL⟩), hs2]
            have hW := hmi.2
            unfold inW at hW
            rw [h1i, h2i] at hW
            split_ifs at hW with hLi hRi
            · have hTA1 : ((tauLeft A ((K ∩ L_block n l).erase i) ∪ tauRight B (K ∩ R_block n l)) ∩ A).card = 1 := by
                have hEq : (tauLeft A ((K ∩ L_block n l).erase i) ∪ tauRight B (K ∩ R_block n l)) ∩ A =
                    tauLeft A ((K ∩ L_block n l).erase i) := by
                  ext z; simp only [Finset.mem_inter, Finset.mem_union]
                  constructor
                  · rintro ⟨h1 | h2, hzA⟩
                    · exact h1
                    · exact absurd hzA (Finset.disjoint_right.mp hdisjAB (tauRight_subset _ _ h2))
                  · intro hz; exact ⟨Or.inl hz, tauLeft_subset _ _ hz⟩
                rw [hEq, tauLeft_card hLi, hcard1]
              rcases hW with ⟨hge2, _, _, _⟩ | ⟨hAT, _⟩
              · omega
              · have hle : A.card ≤ ((tauLeft A ((K ∩ L_block n l).erase i) ∪
                    tauRight B (K ∩ R_block n l)) ∩ A).card :=
                  Finset.card_le_card fun z hz => Finset.mem_inter.mpr ⟨hAT hz, hz⟩
                omega
            · omega
          · exact hiR
        have hjR : j ∈ R_block n l := by
          rcases mem_L_or_R n l j with hjL | hjR
          · exact absurd hij (not_lt_of_gt (L_lt_R hjL hiR))
          · exact hjR
        obtain ⟨h1j, _⟩ := erase_inter_R_of_mem_R (S := K) hjR
        unfold inW; rw [h1j]; simp only [htL, ↓reduceIte]; omega
      · -- `s ≥ 3`: LEFT branch via `tauLeft_undefined_repair`!
        have hs3 : 3 ≤ (K ∩ L_block n l).card := by omega
        obtain ⟨d, hfail, hrep⟩ := tauLeft_undefined_repair htL
        left; intro i hi j hj hij hmi
        rw [mem_W_orient] at hmi ⊢
        refine ⟨by rw [Finset.card_erase_of_mem hj, hKc]; omega, ?_⟩
        rcases mem_L_or_R n l j with hjL | hjR
        · obtain ⟨h1j, h2j⟩ := erase_inter_L_of_mem_L (S := K) hjL
          have hcardj : ((K ∩ L_block n l).erase j).card = (K ∩ L_block n l).card - 1 :=
            Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hj, hjL⟩)
          by_cases hdj : d < j
          · unfold inW; rw [h1j]
            simp only [hfail j (Finset.mem_inter.mpr ⟨hj, hjL⟩) hdj, ↓reduceIte]; omega
          · have hjd : j ≤ d := not_lt.mp hdj
            have hiL : i ∈ L_block n l := by
              rcases mem_L_or_R n l i with hiL | hiR
              · exact hiL
              · exact absurd hij (not_lt_of_gt (L_lt_R hjL hiR))
            obtain ⟨h1i, h2i⟩ := erase_inter_L_of_mem_L (S := K) hiL
            have hr := hrep i (Finset.mem_inter.mpr ⟨hi, hiL⟩) j (Finset.mem_inter.mpr ⟨hj, hjL⟩)
              (le_trans (le_of_lt hij) hjd) hjd
            have hW := hmi.2
            unfold inW at hW ⊢
            rw [h1i, h2i] at hW; rw [h1j, h2j]
            by_cases hlj : hasLeftTrail A ((K ∩ L_block n l).erase j)
            · have hli := hr.1.mpr hlj
              simp only [hli, hlj, ↓reduceIte] at hW ⊢
              rwa [← hr.2 hli]
            · simp only [hlj, ↓reduceIte]; omega
        · obtain ⟨h1j, _⟩ := erase_inter_R_of_mem_R (S := K) hjR
          unfold inW; rw [h1j]; simp only [htL, ↓reduceIte]; omega

lemma zA_subset_yAB {n k l : ℕ} {A B : Finset (Fin n)}
    (hAL : A ⊆ L_block n l) (hBR : B ⊆ R_block n l)
    (hAc : A.card = k + 1) (hBc : B.card = k + 1) :
    zA_set n k l A ⊆ yAB_set n k l A B := by
  have hdisjAB : Disjoint A B := Disjoint.mono hAL hBR (disjoint_L_R n l)
  intro F hF
  rw [mem_yAB_set]
  rcases Finset.mem_union.mp hF with hL | hR
  · rcases Finset.mem_filter.mp hL with ⟨hFP, hnotA⟩
    rcases Finset.mem_powersetCard.mp hFP with ⟨hFL, hFc⟩
    refine ⟨hFc, Or.inl ?_⟩
    have hFL_eq : F ∩ L_block n l = F := Finset.inter_eq_left.mpr hFL
    rw [hFL_eq, hasLeftTrail_iff_coordLe (by omega)]
    exact hnotA
  · rcases Finset.mem_powersetCard.mp hR with ⟨hFR, hFc⟩
    refine ⟨hFc, ?_⟩
    have hFL_eq : F ∩ L_block n l = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hFR (disjoint_L_R n l).symm)
    have hFR_eq : F ∩ R_block n l = F := Finset.inter_eq_left.mpr hFR
    unfold inYAB_global
    rw [hFL_eq, hFR_eq, (hasLeftTrail_empty A).2, Finset.empty_union]
    by_cases htR : hasRightTrail B F
    · right; right
      rw [tauRight_eq_self_of_card_eq htR (by omega)]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨x, hx⟩ := h.1; exact Finset.disjoint_left.mp hdisjAB (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hx).1
      · obtain ⟨x, hx⟩ := h.1; exact Finset.disjoint_left.mp hdisjAB (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hx).1
    · exact Or.inr (Or.inl htR)

lemma zA_downset_W {n k l : ℕ} {A B : Finset (Fin n)}
    (hk : 3 ≤ k) (hAL : A ⊆ L_block n l) (hBR : B ⊆ R_block n l)
    (hAc : A.card = k + 1) (hBc : B.card = k + 1) :
    ∀ a b, packetEdge (W_orient n k l A B) (k + 1) a b → b ∈ zA_set n k l A → a ∈ zA_set n k l A := by
  have hdisjAB : Disjoint A B := Disjoint.mono hAL hBR (disjoint_L_R n l)
  intro a b hab hb
  rcases hab with ⟨hac, hbc, H, hHc, i, hiH, j, hjH, hij, hdir⟩
  have hsplit := card_inter_L_add_R (n := n) (l := l) H
  by_cases hHR0 : (H ∩ R_block n l).card = 0
  · -- `H ⊆ L_block n l`: `H ∈ W`!
    have hHL : H ⊆ L_block n l := by
      intro x hx; rcases mem_L_or_R n l x with hL | hR
      · exact hL
      · exfalso; have := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hR⟩⟩; omega
    have hHL_eq : H ∩ L_block n l = H := Finset.inter_eq_left.mpr hHL
    have hH_inW : H ∈ W_orient n k l A B := by
      rw [mem_W_orient]; refine ⟨hHc, ?_⟩
      unfold inW; rw [hHL_eq]
      have hnotL : ¬ hasLeftTrail A H := fun h => by have := hasLeftTrail_card_le h; omega
      simp only [hnotL, ↓reduceIte]; omega
    rcases hdir with ⟨_, rfl, rfl⟩ | ⟨hHnW, _, _⟩
    · have hsub_j : H.erase j ⊆ L_block n l := Finset.Subset.trans (Finset.erase_subset j H) hHL
      have hnotR : H.erase i ∉ (R_block n l).powersetCard (k + 1) := by
        intro hR
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (H.erase i).card)
        exact Finset.disjoint_left.mp (disjoint_L_R n l)
          (hHL (Finset.mem_of_mem_erase hx)) ((Finset.mem_powersetCard.mp hR).1 hx)
      have hbL := (Finset.mem_union.mp hb).resolve_right hnotR
      have hnotA := (Finset.mem_filter.mp hbL).2
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hsub_j, hac⟩, fun hAj => hnotA (coordLe_trans hAj (coordLe_erase_of_lt hiH hjH hij))⟩)
    · exact absurd hH_inW hHnW
  · by_cases hHL0 : (H ∩ L_block n l).card = 0
    · -- `H ⊆ R_block n l`: every facet is in `zA_set`!
      have hHR : H ⊆ R_block n l := by
        intro x hx; rcases mem_L_or_R n l x with hL | hR
        · exfalso; have := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hL⟩⟩; omega
        · exact hR
      rcases hdir with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
      · exact Finset.mem_union_right _ (Finset.mem_powersetCard.mpr
          ⟨Finset.Subset.trans (Finset.erase_subset j H) hHR, hac⟩)
      · exact Finset.mem_union_right _ (Finset.mem_powersetCard.mpr
          ⟨Finset.Subset.trans (Finset.erase_subset i H) hHR, hac⟩)
    · by_cases hHR1 : (H ∩ R_block n l).card = 1
      · -- Only possible facet in `zA` is `H ∩ L` (erasing unique `r ∈ R`, which is max of `H`).
        obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hHR1
        have hrH : r ∈ H := (Finset.mem_inter.mp (hr_eq.symm ▸ Finset.mem_singleton_self r)).1
        have hrR : r ∈ R_block n l := (Finset.mem_inter.mp (hr_eq.symm ▸ Finset.mem_singleton_self r)).2
        have honly_r : ∀ x ∈ H, H.erase x ∈ zA_set n k l A → x = r ∧ ¬ coordLe A (H ∩ L_block n l) := by
          intro x hxH hxZ
          rcases Finset.mem_union.mp hxZ with hL | hR
          · rcases Finset.mem_filter.mp hL with ⟨hP, hnotA⟩
            have hsubL := (Finset.mem_powersetCard.mp hP).1
            have hxr : x = r := by
              by_contra hne
              exact Finset.disjoint_left.mp (disjoint_L_R n l) (hsubL (Finset.mem_erase.mpr ⟨Ne.symm hne, hrH⟩)) hrR
            subst hxr
            have hEr : H.erase x = H ∩ L_block n l := by
              ext z; simp only [Finset.mem_erase, Finset.mem_inter]
              constructor
              · rintro ⟨hzx, hzH⟩; exact ⟨hzH, hsubL (Finset.mem_erase.mpr ⟨hzx, hzH⟩)⟩
              · rintro ⟨hzH, hzL⟩; exact ⟨ne_of_lt (L_lt_R hzL hrR), hzH⟩
            exact ⟨rfl, hEr ▸ hnotA⟩
          · exfalso
            have hsubR := (Finset.mem_powersetCard.mp hR).1
            have hle : (H.erase x).card ≤ (H ∩ R_block n l).card :=
              Finset.card_le_card fun z hz => Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hz, hsubR hz⟩
            have hcx : (H.erase x).card = k + 1 := by rw [Finset.card_erase_of_mem hxH, hHc]; omega
            omega
        rcases hdir with ⟨_, rfl, rfl⟩ | ⟨hHnW, rfl, rfl⟩
        · exfalso
          obtain ⟨hir, _⟩ := honly_r i hiH hb
          subst hir
          rcases mem_L_or_R n l j with hjL | hjR
          · exact not_lt_of_gt hij (L_lt_R hjL hrR)
          · exact ne_of_lt hij (Finset.mem_singleton.mp (hr_eq ▸ Finset.mem_inter.mpr ⟨hjH, hjR⟩)).symm
        · exfalso
          obtain ⟨_, hnotA⟩ := honly_r j hjH hb
          apply hHnW
          rw [mem_W_orient]; refine ⟨hHc, ?_⟩
          unfold inW
          have hnotL : ¬ hasLeftTrail A (H ∩ L_block n l) := by
            rw [hasLeftTrail_iff_coordLe (by omega)]; exact hnotA
          simp only [hnotL, ↓reduceIte]; omega
      · by_cases hHL1 : (H ∩ L_block n l).card = 1
        · -- Only possible facet in `zA` is `H ∩ R` (erasing unique `p ∈ L`, min of `H`), and `H ∉ W`!
          obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hHL1
          have hpH : p ∈ H := (Finset.mem_inter.mp (hp_eq.symm ▸ Finset.mem_singleton_self p)).1
          have hpL : p ∈ L_block n l := (Finset.mem_inter.mp (hp_eq.symm ▸ Finset.mem_singleton_self p)).2
          have hH_notW : H ∉ W_orient n k l A B := by
            intro hW
            have hin := (mem_W_orient.mp hW).2
            unfold inW at hin
            split_ifs at hin with htL htR
            · have hTA1 : ((tauLeft A (H ∩ L_block n l) ∪ tauRight B (H ∩ R_block n l)) ∩ A).card = 1 := by
                have hEq : (tauLeft A (H ∩ L_block n l) ∪ tauRight B (H ∩ R_block n l)) ∩ A =
                    tauLeft A (H ∩ L_block n l) := by
                  ext z; simp only [Finset.mem_inter, Finset.mem_union]
                  constructor
                  · rintro ⟨h1 | h2, hzA⟩
                    · exact h1
                    · exact absurd hzA (Finset.disjoint_right.mp hdisjAB (tauRight_subset _ _ h2))
                  · intro hz; exact ⟨Or.inl hz, tauLeft_subset _ _ hz⟩
                rw [hEq, tauLeft_card htL, hHL1]
              rcases hin with ⟨hge2, _, _, _⟩ | ⟨hAT, _⟩
              · omega
              · have hle : A.card ≤ ((tauLeft A (H ∩ L_block n l) ∪ tauRight B (H ∩ R_block n l)) ∩ A).card :=
                  Finset.card_le_card fun z hz => Finset.mem_inter.mpr ⟨hAT hz, hz⟩
                omega
            · omega
          rcases hdir with ⟨hHW, _, _⟩ | ⟨_, rfl, rfl⟩
          · exact absurd hHW hH_notW
          · exfalso
            have hjp : j = p := by
              rcases Finset.mem_union.mp hb with hL | hR
              · have hsubL := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hL).1).1
                have hle : (H.erase j).card ≤ (H ∩ L_block n l).card :=
                  Finset.card_le_card fun z hz => Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hz, hsubL hz⟩
                omega
              · have hsubR := (Finset.mem_powersetCard.mp hR).1
                by_contra hne
                exact Finset.disjoint_left.mp (disjoint_L_R n l) hpL (hsubR (Finset.mem_erase.mpr ⟨Ne.symm hne, hpH⟩))
            subst hjp
            rcases mem_L_or_R n l i with hiL | hiR
            · exact ne_of_lt hij (Finset.mem_singleton.mp (hp_eq ▸ Finset.mem_inter.mpr ⟨hiH, hiL⟩))
            · exact not_lt_of_gt hij (L_lt_R hpL hiR)
        · -- Both `|H ∩ L| ≥ 2` and `|H ∩ R| ≥ 2`: NO facet is in `zA`!
          exfalso
          have hb_sub : b ⊆ H := by
            rcases hdir with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact Finset.erase_subset _ H
          rcases Finset.mem_union.mp hb with hL | hR
          · have hsubL := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hL).1).1
            have hle : b.card ≤ (H ∩ L_block n l).card :=
              Finset.card_le_card fun z hz => Finset.mem_inter.mpr ⟨hb_sub hz, hsubL hz⟩
            omega
          · have hsubR := (Finset.mem_powersetCard.mp hR).1
            have hle : b.card ≤ (H ∩ R_block n l).card :=
              Finset.card_le_card fun z hz => Finset.mem_inter.mpr ⟨hb_sub hz, hsubR hz⟩
            omega

lemma yAB_downset_W {n k l : ℕ} {A B : Finset (Fin n)}
    (hk : 3 ≤ k) (hAL : A ⊆ L_block n l) (hBR : B ⊆ R_block n l)
    (hAc : A.card = k + 1) (hBc : B.card = k + 1) :
    ∀ a b, packetEdge (W_orient n k l A B) (k + 1) a b → b ∈ yAB_set n k l A B → a ∈ yAB_set n k l A B := by
  have hAB : ∀ a ∈ A, ∀ b ∈ B, a < b := fun a ha b hb => L_lt_R (hAL ha) (hBR hb)
  have hdisjAB : Disjoint A B := Disjoint.mono hAL hBR (disjoint_L_R n l)
  intro a b hab hb
  rcases hab with ⟨hac, hbc, H, hHc, i, hiH, j, hjH, hij, hdir⟩
  by_cases htL : hasLeftTrail A (H ∩ L_block n l)
  · by_cases htR : hasRightTrail B (H ∩ R_block n l)
    · -- Both trails defined on `H`!
      obtain ⟨hTsub, hTcard, hspec, hmono⟩ := totalTrail_erase_spec hAL hBR htL htR
      set T := tauLeft A (H ∩ L_block n l) ∪ tauRight B (H ∩ R_block n l)
      obtain ⟨htLi, htRi, ti, htiT, hei⟩ := hspec i hiH
      obtain ⟨htLj, htRj, tj, htjT, hej⟩ := hspec j hjH
      have hle := hmono i hiH j hjH hij ti htiT tj htjT hei hej
      rcases hdir with ⟨hHW, rfl, rfl⟩ | ⟨hHnW, rfl, rfl⟩
      · have hpos : isPosLocal k A B T := by
          have := (mem_W_orient.mp hHW).2
          unfold inW at this; simp only [htL, htR, ↓reduceIte] at this; exact this
        rw [mem_yAB_set] at hb ⊢
        refine ⟨hac, Or.inr (Or.inr ?_)⟩
        have hin_i : inYAB A B (T.erase ti) := by
          rw [← hei]; unfold inYAB_global at hb
          rcases hb.2 with h | h | h
          · exact absurd htLi h
          · exact absurd htRi h
          · exact h
        rw [hej]
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hin_i
        · exact yAB_local_of_isPosLocal hk hAc hBc hAB hTsub (hTcard.trans hHc) hpos ti htiT tj htjT hlt hin_i
      · have hneg : ¬ isPosLocal k A B T := by
          intro hp; apply hHnW; rw [mem_W_orient]; refine ⟨hHc, ?_⟩
          unfold inW; simp only [htL, htR, ↓reduceIte]; exact hp
        rw [mem_yAB_set] at hb ⊢
        refine ⟨hac, Or.inr (Or.inr ?_)⟩
        have hin_j : inYAB A B (T.erase tj) := by
          rw [← hej]; unfold inYAB_global at hb
          rcases hb.2 with h | h | h
          · exact absurd htLj h
          · exact absurd htRj h
          · exact h
        rw [hei]
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hin_j
        · exact yAB_local_of_not_isPosLocal hk hAc hBc hAB hTsub (hTcard.trans hHc) hneg ti htiT tj htjT hlt hin_j
    · -- Left trail defined, right trail undefined -> `H ∉ W` -> RIGHT branch!
      have hH_notW : H ∉ W_orient n k l A B := by
        intro hW; have := (mem_W_orient.mp hW).2
        unfold inW at this; simp only [htL, htR, ↓reduceIte] at this
      rcases hdir with ⟨hHW, _, _⟩ | ⟨_, rfl, rfl⟩
      · exact absurd hHW hH_notW
      · obtain ⟨d, hfail, hrep⟩ := tauRight_undefined_repair htR
        rw [mem_yAB_set] at hb ⊢
        refine ⟨hac, ?_⟩
        rcases mem_L_or_R n l i with hiL | hiR
        · obtain ⟨_, h2⟩ := erase_inter_L_of_mem_L (S := H) hiL
          exact Or.inr (Or.inl (by rw [h2]; exact htR))
        · obtain ⟨h1i, h2i⟩ := erase_inter_R_of_mem_R (S := H) hiR
          by_cases hid : i < d
          · exact Or.inr (Or.inl (by rw [h2i]; exact hfail i (Finset.mem_inter.mpr ⟨hiH, hiR⟩) hid))
          · have hdi : d ≤ i := not_lt.mp hid
            have hjR : j ∈ R_block n l := by
              rcases mem_L_or_R n l j with hjL | hjR
              · exact absurd hij (not_lt_of_gt (L_lt_R hjL hiR))
              · exact hjR
            obtain ⟨h1j, h2j⟩ := erase_inter_R_of_mem_R (S := H) hjR
            have hr := hrep i (Finset.mem_inter.mpr ⟨hiH, hiR⟩) j (Finset.mem_inter.mpr ⟨hjH, hjR⟩)
              hdi (le_trans hdi (le_of_lt hij))
            unfold inYAB_global at hb ⊢
            rw [h1i, h2i]; rw [h1j, h2j] at hb
            by_cases hri : hasRightTrail B ((H ∩ R_block n l).erase i)
            · rw [hr.1, hr.2 hri]; exact hb.2
            · exact Or.inr (Or.inl hri)
  · -- Left trail undefined!
    by_cases hHL2 : 2 ≤ (H ∩ L_block n l).card
    · -- `H ∈ W` -> LEFT branch!
      have hH_inW : H ∈ W_orient n k l A B := by
        rw [mem_W_orient]; refine ⟨hHc, ?_⟩
        unfold inW; simp only [htL, ↓reduceIte]; exact hHL2
      rcases hdir with ⟨_, rfl, rfl⟩ | ⟨hHnW, _, _⟩
      · obtain ⟨d, hfail, hrep⟩ := tauLeft_undefined_repair htL
        rw [mem_yAB_set] at hb ⊢
        refine ⟨hac, ?_⟩
        rcases mem_L_or_R n l j with hjL | hjR
        · obtain ⟨h1j, h2j⟩ := erase_inter_L_of_mem_L (S := H) hjL
          by_cases hdj : d < j
          · exact Or.inl (by rw [h1j]; exact hfail j (Finset.mem_inter.mpr ⟨hjH, hjL⟩) hdj)
          · have hjd : j ≤ d := not_lt.mp hdj
            have hiL : i ∈ L_block n l := by
              rcases mem_L_or_R n l i with hiL | hiR
              · exact hiL
              · exact absurd hij (not_lt_of_gt (L_lt_R hjL hiR))
            obtain ⟨h1i, h2i⟩ := erase_inter_L_of_mem_L (S := H) hiL
            have hr := hrep i (Finset.mem_inter.mpr ⟨hiH, hiL⟩) j (Finset.mem_inter.mpr ⟨hjH, hjL⟩)
              (le_trans (le_of_lt hij) hjd) hjd
            unfold inYAB_global at hb ⊢
            rw [h1j, h2j]; rw [h1i, h2i] at hb
            by_cases hli : hasLeftTrail A ((H ∩ L_block n l).erase i)
            · rw [← hr.1, ← hr.2 hli]; exact hb.2
            · exact Or.inl (fun hlj => hli (hr.1.mpr hlj))
        · obtain ⟨h1j, _⟩ := erase_inter_R_of_mem_R (S := H) hjR
          exact Or.inl (by rw [h1j]; exact htL)
      · exact absurd hH_inW hHnW
    · -- `|H ∩ L| = 1`: EVERY facet of `H` is in `yAB_set`!
      have hHL1 : (H ∩ L_block n l).card = 1 := by
        have hpos : 1 ≤ (H ∩ L_block n l).card := by
          by_contra h0
          have hemp : H ∩ L_block n l = ∅ := Finset.card_eq_zero.mp (by omega)
          exact htL (hemp ▸ (hasLeftTrail_empty A).1)
        omega
      have hall : ∀ x ∈ H, H.erase x ∈ yAB_set n k l A B := by
        intro x hxH
        rw [mem_yAB_set]
        refine ⟨by rw [Finset.card_erase_of_mem hxH, hHc]; omega, ?_⟩
        rcases mem_L_or_R n l x with hxL | hxR
        · obtain ⟨h1, h2⟩ := erase_inter_L_of_mem_L (S := H) hxL
          have hemp : (H ∩ L_block n l).erase x = ∅ := by
            have : ((H ∩ L_block n l).erase x).card = 0 := by
              rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hxH, hxL⟩), hHL1]
            exact Finset.card_eq_zero.mp this
          have hHR_card : (H ∩ R_block n l).card = k + 1 := by
            have := card_inter_L_add_R (n := n) (l := l) H; omega
          unfold inYAB_global
          rw [h1, h2, hemp, (hasLeftTrail_empty A).2, Finset.empty_union]
          by_cases htR : hasRightTrail B (H ∩ R_block n l)
          · right; right
            rw [tauRight_eq_self_of_card_eq htR (by omega)]
            refine ⟨fun h => ?_, fun h => ?_⟩
            · obtain ⟨z, hz⟩ := h.1; exact Finset.disjoint_left.mp hdisjAB (Finset.mem_inter.mp hz).2 (Finset.mem_inter.mp hz).1
            · obtain ⟨z, hz⟩ := h.1; exact Finset.disjoint_left.mp hdisjAB (Finset.mem_inter.mp hz).2 (Finset.mem_inter.mp hz).1
          · exact Or.inr (Or.inl htR)
        · obtain ⟨h1, _⟩ := erase_inter_R_of_mem_R (S := H) hxR
          exact Or.inl (by rw [h1]; exact htL)
      rcases hdir with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
      · exact hall j hjH
      · exact hall i hiH

lemma zA_flipOrder_yAB {n k l : ℕ} {A B : Finset (Fin n)}
    (hk : 3 ≤ k) (hAL : A ⊆ L_block n l) (hBR : B ⊆ R_block n l)
    (hAc : A.card = k + 1) (hBc : B.card = k + 1) :
    flipOrder (zA_cons (n := n) (k := k) (l := l) (by omega) A)
              (yAB_cons (n := n) (k := k) (l := l) hk hAL hBR hAc hBc) :=
  flipOrder_of_consistent_orientation
    (W_orient n k l A B)
    (W_orient_consistent hk hAL hBR hAc hBc)
    (zA_cons (by omega) A)
    (yAB_cons hk hAL hBR hAc hBc)
    (zA_subset_yAB hAL hBR hAc hBc)
    (zA_downset_W hk hAL hBR hAc hBc)
    (yAB_downset_W hk hAL hBR hAc hBc)

/-- Lemma 25 (cross-comparison direction): if `¬ coordLe A C ∨ ¬ coordLe D B`, then `x_CD ≤_flip y_AB`. -/
lemma xCD_flipOrder_yAB {n k l : ℕ} {A B C D : Finset (Fin n)}
    (hk : 3 ≤ k) (hl : l ≤ n)
    (hAL : A ⊆ L_block n l) (hBR : B ⊆ R_block n l)
    (hAc : A.card = k + 1) (hBc : B.card = k + 1)
    (hcond : ¬ coordLe A C ∨ ¬ coordLe D B) :
    flipOrder (xAB_cons (n := n) (k := k) (l := l) (by omega) C D)
              (yAB_cons (n := n) (k := k) (l := l) hk hAL hBR hAc hBc) := by
  rcases hcond with hnotAC | hnotDB
  · exact Relation.ReflTransGen.trans
      (xCD_flipOrder_zA (by omega) hnotAC)
      (zA_flipOrder_yAB hk hAL hBR hAc hBc)
  · -- Symmetric case `¬ coordLe D B` via `revConsistent` and `flipOrder_revConsistent`!
    have hrevB_L : revSet B ⊆ L_block n (n - l) := by
      rw [← revSet_R_block hl]; exact Finset.image_subset_image hBR
    have hrevA_R : revSet A ⊆ R_block n (n - l) := by
      rw [← revSet_L_block hl]; exact Finset.image_subset_image hAL
    have hrevBc : (revSet B).card = k + 1 := by rw [revSet_card, hBc]
    have hrevAc : (revSet A).card = k + 1 := by rw [revSet_card, hAc]
    have hnot_rev : ¬ coordLe (revSet B) (revSet D) := fun h =>
      hnotDB ((coordLe_revSet D B).mpr h)
    have hrev_flip :
        flipOrder (xAB_cons (n := n) (k := k) (l := n - l) (by omega) (revSet D) (revSet C))
                  (yAB_cons (n := n) (k := k) (l := n - l) hk hrevB_L hrevA_R hrevBc hrevAc) :=
      Relation.ReflTransGen.trans
        (xCD_flipOrder_zA (by omega) hnot_rev)
        (zA_flipOrder_yAB hk hrevB_L hrevA_R hrevBc hrevAc)
    have hrev_back := flipOrder_revConsistent hrev_flip
    have hEqX : revConsistent (xAB_cons (n := n) (k := k) (l := n - l) (by omega) (revSet D) (revSet C)) =
        xAB_cons (n := n) (k := k) (l := l) (by omega) C D := by
      apply Subtype.ext
      show revFamily (xAB_set n k (n - l) (revSet D) (revSet C)) = xAB_set n k l C D
      rw [revFamily_xAB_set (by omega), revSet_invol, revSet_invol, Nat.sub_sub_self hl]
    have hEqY : revConsistent (yAB_cons (n := n) (k := k) (l := n - l) hk hrevB_L hrevA_R hrevBc hrevAc) =
        yAB_cons (n := n) (k := k) (l := l) hk hAL hBR hAc hBc := by
      apply Subtype.ext
      show revFamily (yAB_set n k (n - l) (revSet B) (revSet A)) = yAB_set n k l A B
      rw [revFamily_yAB_set (by omega), revSet_invol, revSet_invol, Nat.sub_sub_self hl]
    rwa [hEqX, hEqY] at hrev_back

/-! ### Section 5D: Theorem 15 (Flip-Order Dimension Lower Bound) and Final `solution_main` -/

lemma sumFin_bounds_in_interval {n a b r : ℕ} {S : Finset (Fin n)}
    (hcard : S.card = r) (hmem : ∀ x ∈ S, a ≤ x.val ∧ x.val < b) (hab : a + r ≤ b) :
    r * a + ∑ j : Fin r, j.val ≤ sumFin S ∧
    sumFin S ≤ r * (b - r) + ∑ j : Fin r, j.val := by
  let ls := S.sort (· ≤ ·)
  have hlen : ls.length = r := by simp [ls, hcard]
  have hsum_eq : sumFin S = ∑ j : Fin r, (ls[j.val]'(by omega)).val := by
    unfold sumFin
    have hnodup : ls.Nodup := Finset.sort_nodup S (· ≤ ·)
    have hS : S = ls.toFinset := by ext x; simp [ls]
    calc ∑ x ∈ S, x.val
        = (ls.map Fin.val).sum := by
          rw [hS, List.sum_toFinset _ hnodup]
      _ = ∑ j : Fin ls.length, (ls[j.val]'j.isLt).val := by
          rw [← List.sum_ofFn]; congr 1
          apply List.ext_getElem (by simp)
          intro i hi1 hi2; simp
      _ = ∑ j : Fin r, (ls[j.val]'(by omega)).val := by
          symm
          refine Finset.sum_bij (fun j _ => (⟨j.val, by omega⟩ : Fin ls.length))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin ls.length → ℕ) h))
            (fun x _ => ⟨⟨x.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)
  have hlow : ∀ j (hj : j < r), a + j ≤ (ls[j]'(by omega)).val := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hmem0 : ls[0]'(by omega) ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      have := (hmem _ hmem0).1; omega
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hlt : ls[j]'(by omega) < ls[j + 1]'(by omega) := sort_getElem_lt S _ _ (by omega)
      have : (ls[j]'(by omega)).val < (ls[j + 1]'(by omega)).val := hlt
      omega
  have hhigh : ∀ d (hd : d < r), (ls[r - 1 - d]'(by omega)).val ≤ b - 1 - d := by
    intro d
    induction d with
    | zero =>
      intro hd
      have hmemL : ls[r - 1]'(by omega) ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      have := (hmem _ hmemL).2; simp; omega
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hlt : ls[r - 1 - (d + 1)]'(by omega) < ls[r - 1 - d]'(by omega) :=
        sort_getElem_lt S _ _ (by omega)
      have : (ls[r - 1 - (d + 1)]'(by omega)).val < (ls[r - 1 - d]'(by omega)).val := hlt
      omega
  have hhigh' : ∀ j (hj : j < r), (ls[j]'(by omega)).val ≤ (b - r) + j := by
    intro j hj
    have := hhigh (r - 1 - j) (by omega)
    have hval : (ls[j]'(by omega)).val = (ls[r - 1 - (r - 1 - j)]'(by omega)).val := by
      congr 1; congr 1; omega
    rw [hval]; omega
  rw [hsum_eq]
  constructor
  · calc r * a + ∑ j : Fin r, j.val
        = ∑ j : Fin r, (a + j.val) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ j : Fin r, (ls[j.val]'(by omega)).val := by
          refine Finset.sum_le_sum fun j _ => hlow j.val j.isLt
  · calc ∑ j : Fin r, (ls[j.val]'(by omega)).val
        ≤ ∑ j : Fin r, ((b - r) + j.val) := by
          refine Finset.sum_le_sum fun j _ => hhigh' j.val j.isLt
      _ = r * (b - r) + ∑ j : Fin r, j.val := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Theorem 15 (Poliakova): lower bound on the order dimension of the flip order on `B(n, k)`. -/
theorem flip_dim_lower_bound (n k : ℕ) (hk : 3 ≤ k) (hn : 2 * k + 2 ≤ n) :
    Nat.choose (n / 2) (k + 1) * Nat.choose ((n + 1) / 2) (k + 1) ≤
      ((k + 1) * (n - (2 * k + 2)) + 1) * orderDimension (@flipOrder n k) := by
  classical
  set l := n / 2
  set m := (n + 1) / 2
  have hlm : l + m = n := by omega
  have hl_le : l ≤ n := by omega
  have hl_ge : k + 1 ≤ l := by omega
  have hm_ge : k + 1 ≤ m := by omega
  set U := (L_block n l).powersetCard (k + 1)
  set V := (R_block n l).powersetCard (k + 1)
  have hU_card : U.card = Nat.choose l (k + 1) := by rw [Finset.card_powersetCard, L_block_card hl_le]
  have hV_card : V.card = Nat.choose m (k + 1) := by
    rw [Finset.card_powersetCard, R_block_card hl_le, show n - l = m by omega]
  set M := (k + 1) * (n - (2 * k + 2)) + 1
  have hM_pos : 0 < M := by omega
  let f : Finset (Fin n) × Finset (Fin n) → ℕ :=
    fun p => sumFin p.2 - sumFin p.1 - (k + 1) * (k + 1)
  have hf_bounds : ∀ p ∈ U ×ˢ V,
      sumFin p.1 + (k + 1) * (k + 1) ≤ sumFin p.2 ∧ f p < M := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hpU, hpV⟩
    rcases Finset.mem_powersetCard.mp hpU with ⟨hAL, hAc⟩
    rcases Finset.mem_powersetCard.mp hpV with ⟨hBR, hBc⟩
    have hA_b := sumFin_bounds_in_interval (a := 0) (b := l) hAc
      (fun x hx => ⟨Nat.zero_le _, (Finset.mem_filter.mp (hAL hx)).2⟩) (by omega)
    have hB_b := sumFin_bounds_in_interval (a := l) (b := n) hBc
      (fun x hx => ⟨(Finset.mem_filter.mp (hBR hx)).2, x.isLt⟩) (by omega)
    have h1 : (k + 1) * (l - (k + 1)) + (k + 1) * (k + 1) = (k + 1) * l := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hl_ge]
    have h2 : (k + 1) * (n - (k + 1)) = (k + 1) * (n - (2 * k + 2)) + (k + 1) * (k + 1) := by
      rw [← Nat.mul_add]; congr 1; omega
    constructor
    · omega
    · simp only [f]; omega
  -- Pigeonhole over `Finset.range M`
  have hsum_fibers : ∑ v ∈ Finset.range M, ((U ×ˢ V).filter (fun p => f p = v)).card = (U ×ˢ V).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨f p, (hf_bounds p hp).2, hp, rfl⟩⟩
    · intro v1 _ v2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hrange_ne : (Finset.range M).Nonempty := ⟨0, Finset.mem_range.mpr hM_pos⟩
  obtain ⟨v0, hv0_mem, hv0_max⟩ :=
    Finset.exists_max_image (Finset.range M) (fun v => ((U ×ˢ V).filter (fun p => f p = v)).card) hrange_ne
  set Iv := (U ×ˢ V).filter (fun p => f p = v0)
  have hpigeon : Nat.choose l (k + 1) * Nat.choose m (k + 1) ≤ M * Iv.card := by
    have hle : ∑ v ∈ Finset.range M, ((U ×ˢ V).filter (fun p => f p = v)).card ≤
        ∑ _v ∈ Finset.range M, Iv.card := Finset.sum_le_sum hv0_max
    rw [hsum_fibers, Finset.card_product, hU_card, hV_card, Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
    exact hle
  -- Show `Iv.card ≤ orderDimension (@flipOrder n k)` via standard example `(xAB, yAB)`!
  have hIv_le : Iv.card ≤ orderDimension (@flipOrder n k) := by
    let e := Iv.equivFin.symm
    let xSeq : Fin Iv.card → Consistent n k := fun i =>
      xAB_cons (n := n) (k := k) (l := l) (by omega) (e i).val.1 (e i).val.2
    let ySeq : Fin Iv.card → Consistent n k := fun i =>
      have hp : (e i).val ∈ U ×ˢ V := (Finset.mem_filter.mp (e i).property).1
      have hA := Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1
      have hB := Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2
      yAB_cons (n := n) (k := k) (l := l) hk hA.1 hB.1 hA.2 hB.2
    refine standard_example_le_orderDimension (@flipOrder n k)
      (flipOrder_orderDimension_nonempty n k) xSeq ySeq ?_ ?_
    · intro i
      have hp : (e i).val ∈ U ×ˢ V := (Finset.mem_filter.mp (e i).property).1
      have hA := Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1
      have hB := Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2
      exact not_flipOrder_of_local_gap hk hA.2 hB.2
        (fun a ha b hb => L_lt_R (hA.1 ha) (hB.1 hb))
        (fun F hFsub hFc => xAB_loc_of_le hA.1 hB.1 hA.2 hB.2 (coordLe_refl _) (coordLe_refl _) hFsub hFc)
        (fun F hFsub hFc => yAB_loc hA.1 hB.1 hFsub hFc)
    · intro i j hij
      have hpi_mem : (e i).val ∈ U ×ˢ V := (Finset.mem_filter.mp (e i).property).1
      have hpj_mem : (e j).val ∈ U ×ˢ V := (Finset.mem_filter.mp (e j).property).1
      have hfi : f (e i).val = v0 := (Finset.mem_filter.mp (e i).property).2
      have hfj : f (e j).val = v0 := (Finset.mem_filter.mp (e j).property).2
      have hne_pair : (e i).val ≠ (e j).val := fun h => hij (e.injective (Subtype.ext h))
      have hbi := (hf_bounds _ hpi_mem).1
      have hbj := (hf_bounds _ hpj_mem).1
      have hsum_eq : sumFin (e i).val.2 + sumFin (e j).val.1 = sumFin (e j).val.2 + sumFin (e i).val.1 := by
        simp only [f] at hfi hfj; omega
      -- We need `xSeq i ≤_flip ySeq j`, i.e., `¬ coordLe A_j A_i ∨ ¬ coordLe B_i B_j`!
      have hcond : ¬ coordLe (e j).val.1 (e i).val.1 ∨ ¬ coordLe (e i).val.2 (e j).val.2 := by
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨hAji, hBij⟩
        by_cases hAeq : (e j).val.1 = (e i).val.1
        · have hBne : (e i).val.2 ≠ (e j).val.2 := fun hB => hne_pair (Prod.ext hAeq.symm hB)
          have hBlt := sumFin_lt_of_coordLe_ne hBij hBne
          rw [hAeq] at hsum_eq; omega
        · have hAlt := sumFin_lt_of_coordLe_ne hAji hAeq
          have hBle : sumFin (e i).val.2 ≤ sumFin (e j).val.2 := by
            by_cases hBeq : (e i).val.2 = (e j).val.2
            · rw [hBeq]
            · exact le_of_lt (sumFin_lt_of_coordLe_ne hBij hBeq)
          omega
      exact xCD_flipOrder_yAB hk hl_le
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp hpj_mem).1).1
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp hpj_mem).2).1
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp hpj_mem).1).2
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp hpj_mem).2).2
        hcond
  exact le_trans hpigeon (Nat.mul_le_mul_left M hIv_le)

theorem solution_main :
    (∀ n k : ℕ, 2 ≤ k → k + 1 ≤ n →
      let d := orderDimension (@inclusion n k)
      let t := turanLR n k
      Nat.choose n (k + 1) ≤ n * d ∧
        d ≤ t ∧ (1 + (k + 1) / 2) * t ≤ 2 * Nat.choose n k) ∧
    (∀ n k : ℕ, 3 ≤ k → 2 * k + 2 ≤ n →
      let l := n / 2
      let m := (n + 1) / 2
      let d := orderDimension (@flipOrder n k)
      Nat.choose l (k + 1) * Nat.choose m (k + 1) ≤
        ((k + 1) * (n - (2 * k + 2)) + 1) * d) :=
  ⟨fun n k hk hn =>
    ⟨inclusion_dim_lower_bound n k hk hn,
     inclusion_dim_le_turanLR n k hk,
     turanLR_upper_bound n k hk hn⟩,
   fun n k hk hn => flip_dim_lower_bound n k hk hn⟩

end Arxiv261117465Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_17465.main :=
  Arxiv261117465Proof.solution_main
