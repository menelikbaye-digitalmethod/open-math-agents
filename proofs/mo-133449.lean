import OMAStatements.S_mo_133449

/-!
# mo-133449: Signless Stirling numbers of the first kind and probabilistic descent

Source: https://mathoverflow.net/questions/133449
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain
Credit: the bijection is the one in ARupinski's answer on MathOverflow (answer 133585): order the
cycles of a permutation by the largest label not yet used and record the cycle sizes as the drops.

Proof outline.
* The descent of a permutation `σ` is forced: at each step the largest remaining label `m` is
  unique, so the next drop is the size of the orbit of `m` and the rest of the descent is the
  descent of `σ` restricted to the complement of that orbit. Existence and uniqueness follow by
  induction, and the number of steps is the number of orbits because removing one orbit lowers the
  orbit count by exactly one.
* Counting: for a fixed set `s` containing `m` with `|s| = d`, the permutations whose orbit of `m`
  is `s` and whose restriction to the complement follows `ds` are in bijection with
  (cyclic permutations of `s`) x (permutations of the complement following `ds`). There are
  `(d-1)!` cyclic permutations of `s` (Mathlib's count of permutations of cycle type `{d}`) and
  `C(n-1, d-1)` such sets `s`, so the count is `(n-1)!` times the count for the complement, which
  is the recursion `pathProb n (d :: ds) = (1/n) * pathProb (n-d) ds` after dividing by `n!`.
-/

open OMA.S_mo_133449 Equiv

namespace OMA.P_mo_133449

/-! ## Orbits -/

section orbits

variable {α : Type} [Fintype α]

theorem mem_orbit {σ : Perm α} {a x : α} : x ∈ orbit σ a ↔ σ.SameCycle a x := by
  unfold orbit
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem self_mem_orbit (σ : Perm α) (a : α) : a ∈ orbit σ a :=
  mem_orbit.2 (Perm.SameCycle.refl σ a)

theorem orbit_eq_of_mem {σ : Perm α} {a x : α} (h : x ∈ orbit σ a) : orbit σ x = orbit σ a := by
  rw [mem_orbit] at h
  ext y
  rw [mem_orbit, mem_orbit]
  exact ⟨fun hy => h.trans hy, fun hy => h.symm.trans hy⟩

theorem apply_mem_orbit {σ : Perm α} {a x : α} : σ x ∈ orbit σ a ↔ x ∈ orbit σ a := by
  rw [mem_orbit, mem_orbit, Perm.sameCycle_apply_right]

theorem inv_of_orbit {σ : Perm α} {a : α} {s : Finset α} (h : orbit σ a = s) :
    ∀ x, σ x ∈ s ↔ x ∈ s := by
  subst h
  intro x
  exact apply_mem_orbit

theorem cycleCount_inst_irrel (i1 i2 : DecidableEq α) (σ : Perm α) :
    @cycleCount α _ i1 σ = @cycleCount α _ i2 σ := by
  cases Subsingleton.elim i1 i2
  rfl

theorem pow_mem_of_inv {g : Perm α} {s : Finset α} (hs : ∀ y, g y ∈ s ↔ y ∈ s) {a : α}
    (ha : a ∈ s) (i : ℕ) : (g ^ i) a ∈ s := by
  induction i with
  | zero => simpa using ha
  | succ i ih =>
    rw [pow_succ', Perm.mul_apply]
    exact (hs _).2 ih

end orbits

/-! ## Cyclic permutations of a finite type -/

theorem trans_iff {β : Type} [Fintype β] [DecidableEq β] (b : β) (τ : Perm β)
    (h2 : 2 ≤ Fintype.card β) :
    (∀ y, τ.SameCycle b y) ↔ τ.cycleType = {Fintype.card β} := by
  constructor
  · intro h
    have hmove : ∀ y, τ y ≠ y := by
      intro y hy
      have hall : ∀ z, z = y := by
        intro z
        obtain ⟨k, hk⟩ := (h y).symm.trans (h z)
        rw [Perm.zpow_apply_eq_self_of_apply_eq_self hy k] at hk
        exact hk.symm
      obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card h2
      exact huv ((hall u).trans (hall v).symm)
    have hsupp : τ.support = Finset.univ :=
      Finset.eq_univ_of_forall fun y => Perm.mem_support.2 (hmove y)
    have hcyc : τ.IsCycle := ⟨b, hmove b, fun y _ => h y⟩
    rw [hcyc.cycleType, hsupp, Finset.card_univ]
  · intro h y
    have hcyc : τ.IsCycle := Perm.card_cycleType_eq_one.1 (by rw [h, Multiset.card_singleton])
    have hsum := Perm.sum_cycleType τ
    rw [h, Multiset.sum_singleton] at hsum
    have hsupp : τ.support = Finset.univ := Finset.eq_univ_of_card _ hsum.symm
    have hb : b ∈ τ.support := by rw [hsupp]; exact Finset.mem_univ b
    have hy : y ∈ τ.support := by rw [hsupp]; exact Finset.mem_univ y
    exact hcyc.sameCycle (Perm.mem_support.1 hb) (Perm.mem_support.1 hy)

theorem cyc_count {β : Type} [Fintype β] (b : β) :
    Nat.card {τ : Perm β // ∀ y, τ.SameCycle b y} = (Fintype.card β - 1).factorial := by
  classical
  by_cases h2 : 2 ≤ Fintype.card β
  · have h1 := Equiv.Perm.card_of_cycleType_singleton (α := β) h2 le_rfl
    rw [Nat.choose_self, mul_one] at h1
    rw [← h1, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact trans_iff b τ h2
  · have hsub : Subsingleton β := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hall : ∀ τ : Perm β, ∀ y, τ.SameCycle b y := fun τ y => by
      obtain rfl := Subsingleton.elim b y
      exact Perm.SameCycle.refl τ b
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_perm, Nat.card_eq_fintype_card]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : Fintype.card β ≤ 1) with h | h <;>
      rw [h] <;> rfl

/-! ## Linearly ordered types -/

section ordered

variable {α : Type} [Fintype α] [LinearOrder α]

theorem orbit_inv (σ : Perm α) (a : α) :
    ∀ x, σ x ∈ (orbit σ a)ᶜ ↔ x ∈ (orbit σ a)ᶜ := by
  intro x
  rw [Finset.mem_compl, Finset.mem_compl, apply_mem_orbit]

theorem invc_of_orbit {σ : Perm α} {a : α} {s : Finset α} (h : orbit σ a = s) :
    ∀ x, σ x ∈ sᶜ ↔ x ∈ sᶜ := by
  subst h
  exact orbit_inv σ a

theorem follows_cons_iff {m : α} (hm : ∀ x, x ≤ m) (d : ℕ) (ds : List ℕ) (σ : Perm α) :
    follows (d :: ds) α σ ↔ (orbit σ m).card = d ∧
      ∃ h : ∀ x, σ x ∈ (orbit σ m)ᶜ ↔ x ∈ (orbit σ m)ᶜ,
        follows ds ↥(orbit σ m)ᶜ (σ.subtypePerm h) := by
  constructor
  · rintro ⟨a, ha, s, rfl, hd, h, hf⟩
    obtain rfl : a = m := le_antisymm (hm a) (ha m)
    exact ⟨hd, h, hf⟩
  · rintro ⟨hd, h, hf⟩
    refine Exists.intro m ?_
    exact ⟨hm, _, rfl, hd, h, hf⟩

theorem follows_cons_iff' {m : α} (hm : ∀ x, x ≤ m) (d : ℕ) (ds : List ℕ) (σ : Perm α)
    (s : Finset α) (hs : s.card = d) :
    (follows (d :: ds) α σ ∧ orbit σ m = s) ↔
      (orbit σ m = s ∧ ∀ h : ∀ x, σ x ∈ sᶜ ↔ x ∈ sᶜ, follows ds ↥sᶜ (σ.subtypePerm h)) := by
  constructor
  · rintro ⟨hf, rfl⟩
    obtain ⟨-, h, hf⟩ := (follows_cons_iff hm d ds σ).1 hf
    exact ⟨rfl, fun _ => hf⟩
  · rintro ⟨rfl, hf⟩
    exact ⟨(follows_cons_iff hm d ds σ).2 ⟨hs, orbit_inv σ m, hf _⟩, rfl⟩

theorem follows_unique : ∀ (ds ds' : List ℕ) (α : Type) [Fintype α] [LinearOrder α]
    (σ : Perm α), follows ds α σ → follows ds' α σ → ds = ds'
  | [], [], _, _, _, _, _, _ => rfl
  | [], _ :: _, α, _, _, _, h1, h2 => by
    obtain ⟨a, -⟩ := h2
    exact ((h1 : IsEmpty α).false a).elim
  | _ :: _, [], α, _, _, _, h1, h2 => by
    obtain ⟨a, -⟩ := h1
    exact ((h2 : IsEmpty α).false a).elim
  | d :: ds, d' :: ds', α, _, _, σ, h1, h2 => by
    obtain ⟨a, ha, s, rfl, hd, h, hf⟩ := h1
    obtain ⟨a', ha', s', rfl, hd', h', hf'⟩ := h2
    obtain rfl : a' = a := le_antisymm (ha a') (ha' a)
    subst hd hd'
    exact congrArg _ (follows_unique ds ds' _ _ hf hf')

theorem cycleCount_empty [IsEmpty α] (σ : Perm α) : cycleCount σ = 0 := by
  unfold cycleCount
  rw [Finset.univ_eq_empty, Finset.image_empty, Finset.card_empty]

theorem map_orbit (σ : Perm α) (m : α) (y : ↥(orbit σ m)ᶜ) :
    (orbit (σ.subtypePerm (orbit_inv σ m)) y).map (Function.Embedding.subtype _) =
      orbit σ (y : α) := by
  ext z
  simp only [Finset.mem_map, Function.Embedding.coe_subtype, mem_orbit,
    Perm.sameCycle_subtypePerm]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro hz
    have hzc : z ∈ (orbit σ m)ᶜ := by
      rw [Finset.mem_compl, mem_orbit]
      intro hmz
      have hy := y.2
      rw [Finset.mem_compl, mem_orbit] at hy
      exact hy (hmz.trans hz.symm)
    exact ⟨⟨z, hzc⟩, hz, rfl⟩

theorem cycleCount_split (σ : Perm α) (m : α) :
    cycleCount σ = cycleCount (σ.subtypePerm (orbit_inv σ m)) + 1 := by
  unfold cycleCount
  have key : (Finset.univ.image (orbit σ)) = insert (orbit σ m)
      ((Finset.univ.image (orbit (σ.subtypePerm (orbit_inv σ m)))).image
        (fun t => t.map (Function.Embedding.subtype _))) := by
    ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x ∈ orbit σ m
      · left
        exact orbit_eq_of_mem hx
      · right
        exact ⟨_, ⟨⟨x, Finset.mem_compl.2 hx⟩, rfl⟩, map_orbit σ m _⟩
    · rintro (rfl | ⟨t, ⟨y, rfl⟩, rfl⟩)
      · exact ⟨m, rfl⟩
      · exact ⟨y, (map_orbit σ m y).symm⟩
  rw [key, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (Finset.map_injective _)]
  intro hmem
  rw [Finset.mem_image] at hmem
  obtain ⟨t, -, ht⟩ := hmem
  have hm : m ∈ t.map (Function.Embedding.subtype _) := by
    rw [ht]
    exact self_mem_orbit σ m
  rw [Finset.mem_map] at hm
  obtain ⟨w, -, hw⟩ := hm
  have hw2 := w.2
  rw [Finset.mem_compl] at hw2
  apply hw2
  rw [show (w : α) = m from hw]
  exact self_mem_orbit σ m

theorem exists_follows : ∀ (n : ℕ) (α : Type) [Fintype α] [LinearOrder α],
    Fintype.card α = n → ∀ σ : Perm α, ∃ ds : List ℕ, (∀ d ∈ ds, 0 < d) ∧
      ds.sum = Fintype.card α ∧ ds.length = cycleCount σ ∧ follows ds α σ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro α _ _ hn σ
  rcases isEmpty_or_nonempty α with hα | hα
  · refine ⟨[], by simp, ?_, ?_, hα⟩
    · rw [List.sum_nil]
      exact (Fintype.card_eq_zero_iff.2 hα).symm
    · rw [List.length_nil]
      exact (@cycleCount_empty α _ _ hα σ).symm
  · have hm : ∀ x : α, x ≤ (Finset.univ : Finset α).max' Finset.univ_nonempty :=
      fun x => Finset.le_max' _ x (Finset.mem_univ x)
    generalize (Finset.univ : Finset α).max' Finset.univ_nonempty = m at hm
    have hpos : 0 < (orbit σ m).card := Finset.card_pos.2 ⟨m, self_mem_orbit σ m⟩
    have hle : (orbit σ m).card ≤ Fintype.card α := Finset.card_le_univ _
    have hlt : Fintype.card ↥(orbit σ m)ᶜ < n := by
      rw [Fintype.card_coe, Finset.card_compl, ← hn]
      omega
    obtain ⟨ds, hpos', hsum, hlen, hf⟩ :=
      ih _ hlt (↥(orbit σ m)ᶜ) rfl (σ.subtypePerm (orbit_inv σ m))
    refine ⟨(orbit σ m).card :: ds, ?_, ?_, ?_, ?_⟩
    · intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact hpos
      · exact hpos' d hd
    · rw [List.sum_cons, hsum, Fintype.card_coe, Finset.card_compl]
      omega
    · rw [List.length_cons, hlen, cycleCount_split σ m]
      all_goals exact congrArg (· + 1) (cycleCount_inst_irrel _ _ _)
    · exact (follows_cons_iff hm _ ds σ).2 ⟨rfl, orbit_inv σ m, hf⟩

/-! ## Gluing a permutation of `s` and one of its complement -/

def glue (s : Finset α) (τ : Perm ↥s) (ρ : Perm ↥sᶜ) : Perm α where
  toFun x := if hx : x ∈ s then (τ ⟨x, hx⟩ : α) else (ρ ⟨x, Finset.mem_compl.2 hx⟩ : α)
  invFun x := if hx : x ∈ s then (τ.symm ⟨x, hx⟩ : α)
    else (ρ.symm ⟨x, Finset.mem_compl.2 hx⟩ : α)
  left_inv x := by
    by_cases hx : x ∈ s
    · have h1 : ((τ ⟨x, hx⟩ : ↥s) : α) ∈ s := (τ ⟨x, hx⟩).2
      simp [hx, h1]
    · have h1 : ((ρ ⟨x, Finset.mem_compl.2 hx⟩ : ↥sᶜ) : α) ∉ s :=
        Finset.mem_compl.1 (ρ ⟨x, Finset.mem_compl.2 hx⟩).2
      simp [hx, h1]
  right_inv x := by
    by_cases hx : x ∈ s
    · have h1 : ((τ.symm ⟨x, hx⟩ : ↥s) : α) ∈ s := (τ.symm ⟨x, hx⟩).2
      simp [hx, h1]
    · have h1 : ((ρ.symm ⟨x, Finset.mem_compl.2 hx⟩ : ↥sᶜ) : α) ∉ s :=
        Finset.mem_compl.1 (ρ.symm ⟨x, Finset.mem_compl.2 hx⟩).2
      simp [hx, h1]

theorem glue_mem {s : Finset α} (τ : Perm ↥s) (ρ : Perm ↥sᶜ) {x : α} (hx : x ∈ s) :
    glue s τ ρ x = τ ⟨x, hx⟩ := by
  show (if hx : x ∈ s then (τ ⟨x, hx⟩ : α) else (ρ ⟨x, Finset.mem_compl.2 hx⟩ : α)) = _
  rw [dif_pos hx]

theorem glue_nmem {s : Finset α} (τ : Perm ↥s) (ρ : Perm ↥sᶜ) {x : α} (hx : x ∉ s) :
    glue s τ ρ x = ρ ⟨x, Finset.mem_compl.2 hx⟩ := by
  show (if hx : x ∈ s then (τ ⟨x, hx⟩ : α) else (ρ ⟨x, Finset.mem_compl.2 hx⟩ : α)) = _
  rw [dif_neg hx]

theorem glue_inv {s : Finset α} (τ : Perm ↥s) (ρ : Perm ↥sᶜ) :
    ∀ x, glue s τ ρ x ∈ s ↔ x ∈ s := by
  intro x
  by_cases hx : x ∈ s
  · rw [glue_mem τ ρ hx]
    exact iff_of_true (τ ⟨x, hx⟩).2 hx
  · rw [glue_nmem τ ρ hx]
    exact iff_of_false (Finset.mem_compl.1 (ρ ⟨x, Finset.mem_compl.2 hx⟩).2) hx

theorem glue_invc {s : Finset α} (τ : Perm ↥s) (ρ : Perm ↥sᶜ) :
    ∀ x, glue s τ ρ x ∈ sᶜ ↔ x ∈ sᶜ := by
  intro x
  rw [Finset.mem_compl, Finset.mem_compl]
  exact not_congr (glue_inv τ ρ x)

theorem glue_sub {s : Finset α} (τ : Perm ↥s) (ρ : Perm ↥sᶜ)
    (h : ∀ x, glue s τ ρ x ∈ s ↔ x ∈ s) : (glue s τ ρ).subtypePerm h = τ := by
  refine Equiv.ext fun y => Subtype.ext ?_
  exact glue_mem τ ρ y.2

theorem glue_subc {s : Finset α} (τ : Perm ↥s) (ρ : Perm ↥sᶜ)
    (h : ∀ x, glue s τ ρ x ∈ sᶜ ↔ x ∈ sᶜ) : (glue s τ ρ).subtypePerm h = ρ := by
  refine Equiv.ext fun y => Subtype.ext ?_
  exact glue_nmem τ ρ (Finset.mem_compl.1 y.2)

theorem orbit_glue {s : Finset α} (τ : Perm ↥s) (ρ : Perm ↥sᶜ) {m : α} (hms : m ∈ s)
    (ht : ∀ y, τ.SameCycle ⟨m, hms⟩ y) : orbit (glue s τ ρ) m = s := by
  ext x
  rw [mem_orbit]
  constructor
  · intro hx
    obtain ⟨i, -, hi⟩ := hx.exists_pow_eq'
    rw [← hi]
    exact pow_mem_of_inv (glue_inv τ ρ) hms i
  · intro hx
    have h1 := ht ⟨x, hx⟩
    rw [← glue_sub τ ρ (glue_inv τ ρ)] at h1
    exact Perm.sameCycle_subtypePerm.1 h1

theorem sub_trans {σ : Perm α} {m : α} {s : Finset α} (hms : m ∈ s) (h : orbit σ m = s) :
    ∀ y : ↥s, (σ.subtypePerm (inv_of_orbit h)).SameCycle ⟨m, hms⟩ y := by
  intro y
  rw [Perm.sameCycle_subtypePerm]
  have hy : (y : α) ∈ orbit σ m := by
    rw [h]
    exact y.2
  exact mem_orbit.1 hy

noncomputable def splitEquiv (ds : List ℕ) (m : α) (s : Finset α) (hms : m ∈ s) :
    {σ : Perm α // orbit σ m = s ∧
      ∀ h : ∀ x, σ x ∈ sᶜ ↔ x ∈ sᶜ, follows ds ↥sᶜ (σ.subtypePerm h)} ≃
    {τ : Perm ↥s // ∀ y, τ.SameCycle ⟨m, hms⟩ y} × {ρ : Perm ↥sᶜ // follows ds ↥sᶜ ρ} where
  toFun σ := (⟨σ.1.subtypePerm (inv_of_orbit σ.2.1), sub_trans hms σ.2.1⟩,
    ⟨σ.1.subtypePerm (invc_of_orbit σ.2.1), σ.2.2 _⟩)
  invFun p := ⟨glue s p.1.1 p.2.1, orbit_glue p.1.1 p.2.1 hms p.1.2, fun h => by
    rw [glue_subc]
    exact p.2.2⟩
  left_inv σ := by
    refine Subtype.ext (Equiv.ext fun x => ?_)
    by_cases hx : x ∈ s
    · exact glue_mem _ _ hx
    · exact glue_nmem _ _ hx
  right_inv p := by
    obtain ⟨⟨τ, hτ⟩, ⟨ρ, hρ⟩⟩ := p
    exact Prod.ext (Subtype.ext (glue_sub τ ρ (glue_inv τ ρ)))
      (Subtype.ext (glue_subc τ ρ (glue_invc τ ρ)))

/-! ## Counting -/

theorem count : ∀ (ds : List ℕ) (α : Type) [Fintype α] [LinearOrder α], (∀ d ∈ ds, 0 < d) →
    ds.sum = Fintype.card α →
    (Nat.card {σ : Perm α // follows ds α σ} : ℚ) =
      ((Fintype.card α).factorial : ℚ) * pathProb (Fintype.card α) ds
  | [], α, _, _, _, hsum => by
    have hα : IsEmpty α := Fintype.card_eq_zero_iff.1 (hsum.symm.trans List.sum_nil)
    have h1 : Nat.card {σ : Perm α // follows [] α σ} = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun a b => Subtype.ext (Equiv.ext fun x => hα.elim x)⟩, ⟨⟨1, hα⟩⟩⟩
    rw [h1, Fintype.card_eq_zero_iff.2 hα]
    simp [pathProb]
  | d :: ds, α, _, _, hpos, hsum => by
    have hd : 0 < d := hpos d (by simp)
    have hds : ∀ x ∈ ds, 0 < x := fun x hx => hpos x (by simp [hx])
    have hsum' : d + ds.sum = Fintype.card α := by
      rw [List.sum_cons] at hsum
      exact hsum
    haveI : Nonempty α := Fintype.card_pos_iff.1 (by omega)
    have hm : ∀ x : α, x ≤ (Finset.univ : Finset α).max' Finset.univ_nonempty :=
      fun x => Finset.le_max' _ x (Finset.mem_univ x)
    generalize (Finset.univ : Finset α).max' Finset.univ_nonempty = m at hm
    classical
    obtain ⟨S, hSmem⟩ : ∃ S : Finset (Finset α), ∀ s, s ∈ S ↔ m ∈ s ∧ s.card = d :=
      ⟨Finset.univ.filter (fun s => m ∈ s ∧ s.card = d), fun s => by simp⟩
    have step1 : Nat.card {σ : Perm α // follows (d :: ds) α σ} =
        ∑ s ∈ S, Nat.card {σ : Perm α // orbit σ m = s ∧
          ∀ h : ∀ x, σ x ∈ sᶜ ↔ x ∈ sᶜ, follows ds ↥sᶜ (σ.subtypePerm h)} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine (Finset.card_eq_sum_card_fiberwise (f := fun σ => orbit σ m) (t := S) ?_).trans ?_
      · intro σ hσ
        rw [Finset.mem_coe, Finset.mem_filter] at hσ
        simp only [Finset.mem_coe, hSmem]
        exact ⟨self_mem_orbit σ m, ((follows_cons_iff hm d ds σ).1 hσ.2).1⟩
      · refine Finset.sum_congr rfl (fun s hs => ?_)
        rw [hSmem] at hs
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
        congr 1
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact follows_cons_iff' hm d ds σ s hs.2
    have step2 : ∀ s ∈ S, (Nat.card {σ : Perm α // orbit σ m = s ∧
          ∀ h : ∀ x, σ x ∈ sᶜ ↔ x ∈ sᶜ, follows ds ↥sᶜ (σ.subtypePerm h)} : ℚ) =
        ((d - 1).factorial : ℚ) *
          (((Fintype.card α - d).factorial : ℚ) * pathProb (Fintype.card α - d) ds) := by
      intro s hs
      rw [hSmem] at hs
      have hcs : Fintype.card ↥sᶜ = Fintype.card α - d := by
        rw [Fintype.card_coe, Finset.card_compl, hs.2]
      rw [Nat.card_congr (splitEquiv ds m s hs.1), Nat.card_prod, Nat.cast_mul,
        count ds ↥sᶜ hds (by rw [hcs]; omega), hcs, cyc_count, Fintype.card_coe, hs.2]
    have hScard : S.card = (Fintype.card α - 1).choose (d - 1) := by
      rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ m),
        ← Finset.card_powersetCard]
      apply Finset.card_nbij' (fun s => s.erase m) (fun t => insert m t)
      · intro s hs
        simp only [Finset.mem_coe, hSmem] at hs
        simp only [Finset.mem_coe, Finset.mem_powersetCard]
        refine ⟨Finset.erase_subset_erase m (Finset.subset_univ s), ?_⟩
        rw [Finset.card_erase_of_mem hs.1, hs.2]
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_powersetCard] at ht
        have hmt : m ∉ t := fun h => by simpa using ht.1 h
        simp only [Finset.mem_coe, hSmem]
        refine ⟨Finset.mem_insert_self m t, ?_⟩
        rw [Finset.card_insert_of_notMem hmt, ht.2]
        omega
      · intro s hs
        simp only [Finset.mem_coe, hSmem] at hs
        exact Finset.insert_erase hs.1
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_powersetCard] at ht
        have hmt : m ∉ t := fun h => by simpa using ht.1 h
        exact Finset.erase_insert hmt
    rw [step1, Nat.cast_sum, Finset.sum_congr rfl step2, Finset.sum_const, nsmul_eq_mul, hScard]
    have hfac := Nat.choose_mul_factorial_mul_factorial
      (show d - 1 ≤ Fintype.card α - 1 by omega)
    rw [show Fintype.card α - 1 - (d - 1) = Fintype.card α - d by omega] at hfac
    have hfacQ : ((Fintype.card α - 1).choose (d - 1) : ℚ) * ((d - 1).factorial : ℚ) *
        ((Fintype.card α - d).factorial : ℚ) = ((Fintype.card α - 1).factorial : ℚ) := by
      exact_mod_cast hfac
    have hnfac : ((Fintype.card α).factorial : ℚ) =
        (Fintype.card α : ℚ) * ((Fintype.card α - 1).factorial : ℚ) := by
      exact_mod_cast (Nat.mul_factorial_pred (show Fintype.card α ≠ 0 by omega)).symm
    have hnQ : (Fintype.card α : ℚ) ≠ 0 := by
      exact_mod_cast (show Fintype.card α ≠ 0 by omega)
    have hP : pathProb (Fintype.card α) (d :: ds) =
        1 / (Fintype.card α : ℚ) * pathProb (Fintype.card α - d) ds := rfl
    rw [hnfac, hP]
    calc ((Fintype.card α - 1).choose (d - 1) : ℚ) * (((d - 1).factorial : ℚ) *
          (((Fintype.card α - d).factorial : ℚ) * pathProb (Fintype.card α - d) ds))
        = (((Fintype.card α - 1).choose (d - 1) : ℚ) * ((d - 1).factorial : ℚ) *
          ((Fintype.card α - d).factorial : ℚ)) * pathProb (Fintype.card α - d) ds := by ring
      _ = ((Fintype.card α - 1).factorial : ℚ) * pathProb (Fintype.card α - d) ds := by
          rw [hfacQ]
      _ = ((Fintype.card α : ℚ) * (1 / (Fintype.card α : ℚ))) *
          (((Fintype.card α - 1).factorial : ℚ) * pathProb (Fintype.card α - d) ds) := by
          rw [mul_one_div_cancel hnQ, one_mul]
      _ = (Fintype.card α : ℚ) * ((Fintype.card α - 1).factorial : ℚ) *
          (1 / (Fintype.card α : ℚ) * pathProb (Fintype.card α - d) ds) := by ring

end ordered

end OMA.P_mo_133449

open OMA.P_mo_133449

theorem OMA.solution : type_of% @OMA.S_mo_133449.main := by
  refine ⟨fun n σ => ?_, fun n ds hpos hsum => ?_⟩
  · obtain ⟨ds, hpos, hsum, hlen, hf⟩ := exists_follows n (Fin n) (Fintype.card_fin n) σ
    refine ⟨ds, ⟨hpos, hsum.trans (Fintype.card_fin n), hlen.trans
      (cycleCount_inst_irrel _ _ σ), hf⟩, ?_⟩
    intro ds' h'
    exact follows_unique ds' ds (Fin n) σ h'.2.2.2 hf
  · have h := count ds (Fin n) hpos (hsum.trans (Fintype.card_fin n).symm)
    rw [Fintype.card_fin] at h
    rw [h]
    have hne : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    exact mul_div_cancel_left₀ _ hne
