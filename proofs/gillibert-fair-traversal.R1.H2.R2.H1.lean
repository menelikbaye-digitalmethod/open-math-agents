import OMAReductions.R_gillibert_fair_traversal_R1_H2_R2

-- Step gillibert-fair-traversal.R1.H2.R2.H1: hypothesis H1 of reduction gillibert-fair-traversal.R1.H2.R2
-- Credit: @PhantasticUniverse

namespace GillibertFairTraversalH1

open SimpleGraph BigOperators
open scoped Classical

/-! ### Section 1: List step-lifting and `scanl` machinery -/

def liftSteps {G : Type*} (steps : List G) : List G → List G
  | [] => steps
  | c :: cs => steps ++ c :: liftSteps steps cs

lemma liftSteps_length {G : Type*} (steps bridges : List G) :
    (liftSteps steps bridges).length + 1 = (bridges.length + 1) * (steps.length + 1) := by
  induction bridges with
  | nil => simp [liftSteps]
  | cons c cs ih =>
    simp only [liftSteps, List.length_append, List.length_cons]
    linarith [ih]

lemma mem_liftSteps {G : Type*} {steps bridges : List G} {x : G} :
    x ∈ liftSteps steps bridges ↔ x ∈ steps ∨ x ∈ bridges := by
  induction bridges with
  | nil => simp [liftSteps]
  | cons c cs ih =>
    simp only [liftSteps, List.mem_append, List.mem_cons, ih]
    tauto

lemma countP_liftSteps {G : Type*} (P : G → Bool) (steps bridges : List G) :
    (liftSteps steps bridges).countP P =
      (bridges.length + 1) * steps.countP P + bridges.countP P := by
  induction bridges with
  | nil => simp [liftSteps]
  | cons c cs ih =>
    simp only [liftSteps, List.countP_append, List.countP_cons, List.length_cons, ih]
    cases P c <;> simp <;> ring

lemma scanl_mul_left {G : Type*} [Monoid G] (a b : G) (l : List G) :
    l.scanl (· * ·) (a * b) = (l.scanl (· * ·) b).map (a * ·) := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih =>
    simp only [List.scanl_cons, List.map_cons, mul_assoc, ih]

lemma scanl_append_cons {G : Type*} [Monoid G] (a c : G) (l₁ l₂ : List G) :
    (l₁ ++ c :: l₂).scanl (· * ·) a =
      l₁.scanl (· * ·) a ++ l₂.scanl (· * ·) (a * l₁.prod * c) := by
  induction l₁ generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.scanl_cons, List.prod_cons, ← mul_assoc, ih]

lemma scanl_liftSteps {G : Type*} [Monoid G] (a : G) (steps : List G) (c : G) (cs : List G) :
    (liftSteps steps (c :: cs)).scanl (· * ·) a =
      steps.scanl (· * ·) a ++ (liftSteps steps cs).scanl (· * ·) (a * steps.prod * c) := by
  simpa [liftSteps] using scanl_append_cons a c steps (liftSteps steps cs)

lemma map_scanl_mul_of_mem_ker {G Q : Type*} [Group G] [Group Q] (π : G →* Q)
    (a : G) (steps : List G) (hker : ∀ s ∈ steps, π s = 1) :
    ∀ x ∈ steps.scanl (· * ·) a, π x = π a := by
  induction steps generalizing a with
  | nil => simp
  | cons s ss ih =>
    intro x hx
    simp only [List.scanl_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · have hs : π s = 1 := hker s (by simp)
      have := ih (a * s) (fun t ht => hker t (by simp [ht])) x hx
      rw [this, map_mul, hs, mul_one]

lemma map_prod_of_mem_ker {G Q : Type*} [Group G] [Group Q] (π : G →* Q)
    (steps : List G) (hker : ∀ s ∈ steps, π s = 1) :
    π steps.prod = 1 := by
  induction steps with
  | nil => simp
  | cons s ss ih =>
    simp only [List.prod_cons, map_mul, hker s (by simp), ih (fun t ht => hker t (by simp [ht])),
      mul_one]

lemma mem_scanl_liftSteps_map {G Q : Type*} [Group G] [Group Q] (π : G →* Q)
    (a : G) (steps bridges : List G) (hker : ∀ s ∈ steps, π s = 1) :
    ∀ x ∈ (liftSteps steps bridges).scanl (· * ·) a,
      π x ∈ (bridges.map π).scanl (· * ·) (π a) := by
  induction bridges generalizing a with
  | nil =>
    intro x hx
    simp only [liftSteps] at hx
    simp [map_scanl_mul_of_mem_ker π a steps hker x hx]
  | cons c cs ih =>
    intro x hx
    rw [scanl_liftSteps] at hx
    simp only [List.mem_append] at hx
    simp only [List.map_cons, List.scanl_cons, List.mem_cons]
    rcases hx with hx | hx
    · left
      exact map_scanl_mul_of_mem_ker π a steps hker x hx
    · right
      have hprod : π (a * steps.prod * c) = π a * π c := by
        rw [map_mul, map_mul, map_prod_of_mem_ker π steps hker, mul_one]
      have := ih (a * steps.prod * c) x hx
      rwa [hprod] at this

lemma nodup_scanl_liftSteps {G Q : Type*} [Group G] [Group Q] (π : G →* Q)
    (a : G) (steps bridges : List G)
    (hker : ∀ s ∈ steps, π s = 1)
    (hsteps : (steps.scanl (· * ·) 1).Nodup)
    (hbridges : ((bridges.map π).scanl (· * ·) (π a)).Nodup) :
    ((liftSteps steps bridges).scanl (· * ·) a).Nodup := by
  induction bridges generalizing a with
  | nil =>
    simp only [liftSteps]
    rw [show a = a * 1 by simp, scanl_mul_left]
    exact hsteps.map (mul_right_injective a)
  | cons c cs ih =>
    rw [scanl_liftSteps]
    simp only [List.map_cons, List.scanl_cons, List.nodup_cons] at hbridges
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [show a = a * 1 by simp, scanl_mul_left]
      exact hsteps.map (mul_right_injective a)
    · have hprod : π (a * steps.prod * c) = π a * π c := by
        rw [map_mul, map_mul, map_prod_of_mem_ker π steps hker, mul_one]
      exact ih (a * steps.prod * c) (by rw [hprod]; exact hbridges.2)
    · intro x hx y hy hxy
      subst hxy
      have h1 : π x = π a := map_scanl_mul_of_mem_ker π a steps hker x hx
      have h2 := mem_scanl_liftSteps_map π (a * steps.prod * c) steps cs hker x hy
      have hprod : π (a * steps.prod * c) = π a * π c := by
        rw [map_mul, map_mul, map_prod_of_mem_ker π steps hker, mul_one]
      rw [h1, hprod] at h2
      exact hbridges.1 h2

/-! ### Section 2: Hamiltonian path step-list in any finite abelian Cayley group -/

lemma scanl_replicate_nodup {Q : Type*} [Group Q] [Fintype Q] (t : Q) :
    ((List.replicate (orderOf t - 1) t).scanl (· * ·) (1 : Q)).Nodup := by
  have hpos : 0 < orderOf t := orderOf_pos t
  have hlen : ((List.replicate (orderOf t - 1) t).scanl (· * ·) (1 : Q)).length = orderOf t := by
    simp [Nat.sub_add_cancel hpos]
  have hget : ∀ (k : ℕ) (hk : k < ((List.replicate (orderOf t - 1) t).scanl (· * ·) (1 : Q)).length),
      ((List.replicate (orderOf t - 1) t).scanl (· * ·) (1 : Q))[k] = t ^ k := by
    suffices ∀ (m : ℕ) (a : Q) (k : ℕ) (hk : k < ((List.replicate m t).scanl (· * ·) a).length),
        ((List.replicate m t).scanl (· * ·) a)[k] = a * t ^ k by
      intro k hk; simpa using this (orderOf t - 1) 1 k hk
    intro m
    induction m with
    | zero =>
      intro a k hk
      simp only [List.replicate_zero, List.scanl_nil, List.length_singleton] at hk ⊢
      have : k = 0 := by omega
      subst this; simp
    | succ m ih =>
      intro a k hk
      cases k with
      | zero => simp
      | succ k =>
        simp only [List.replicate_succ, List.scanl_cons, List.getElem_cons_succ]
        rw [ih (a * t) k (by simpa using hk)]
        rw [pow_succ', mul_assoc]
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  dsimp only at hij
  rw [hget i i.2, hget j j.2] at hij
  have hi : i.1 < orderOf t := by omega
  have hj : j.1 < orderOf t := by omega
  have hpow : i.1 = j.1 := by
    have haux : ∀ a b : ℕ, a < orderOf t → b < orderOf t → t ^ a = t ^ b → a ≤ b → a = b := by
      intro a b ha hb hab hle
      have hsub : t ^ (b - a) = 1 := by
        have : t ^ a * t ^ (b - a) = t ^ a * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hab]
        exact mul_left_cancel this
      have hdvd : orderOf t ∣ b - a := orderOf_dvd_of_pow_eq_one hsub
      have h0 : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    rcases le_total i.1 j.1 with hle | hle
    · exact haux i.1 j.1 hi hj hij hle
    · exact (haux j.1 i.1 hj hi hij.symm hle).symm
  exact Fin.ext hpow

theorem abelian_cayley_ham_steps :
    ∀ (n : ℕ) (Q : Type*) [CommGroup Q] [Fintype Q] [DecidableEq Q],
      Fintype.card Q = n →
      ∀ (T : Set Q), Subgroup.closure T = ⊤ →
        ∃ steps : List Q,
          steps.length + 1 = Fintype.card Q ∧
          (∀ s ∈ steps, s ∈ T) ∧
          (steps.scanl (· * ·) (1 : Q)).Nodup := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Q _ _ _ hcard T hgen
    by_cases h1 : Fintype.card Q ≤ 1
    · have hpos : 0 < Fintype.card Q := Fintype.card_pos
      refine ⟨[], by simp; omega, by simp, by simp⟩
    · push_neg at h1
      have hex : ∃ t ∈ T, t ≠ (1 : Q) := by
        by_contra hall
        push_neg at hall
        have hsub : T ⊆ {(1 : Q)} := fun x hx => Set.mem_singleton_iff.mpr (hall x hx)
        have hcl : Subgroup.closure T ≤ Subgroup.closure ({(1 : Q)} : Set Q) :=
          Subgroup.closure_mono hsub
        rw [hgen, Subgroup.closure_singleton_one] at hcl
        have hbot : ∀ x : Q, x = 1 := fun x =>
          Subgroup.mem_bot.mp (hcl (Subgroup.mem_top x))
        have : Fintype.card Q ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => by rw [hbot a, hbot b])
        omega
      obtain ⟨t, htT, ht1⟩ := hex
      let K : Subgroup Q := Subgroup.zpowers t
      have hK_card : Fintype.card K = orderOf t := by
        rw [← Nat.card_eq_fintype_card, Nat.card_zpowers]
      have hd2 : 2 ≤ orderOf t := by
        have hpos := orderOf_pos t
        by_contra hlt
        have h1' : orderOf t = 1 := by omega
        exact ht1 (orderOf_eq_one_iff.mp h1')
      let Q' := Q ⧸ K
      let π : Q →* Q' := QuotientGroup.mk' K
      have hlag : Fintype.card Q = Fintype.card Q' * Fintype.card K := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
        exact (Subgroup.card_eq_card_quotient_mul_card_subgroup K)
      have hQ'_pos : 0 < Fintype.card Q' := Fintype.card_pos
      have hQ'_lt : Fintype.card Q' < n := by
        rw [← hcard, hlag, hK_card]
        nlinarith
      let T' : Set Q' := π '' T
      have hgen' : Subgroup.closure T' = ⊤ := by
        rw [eq_top_iff]
        intro q _
        obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective K q
        have ha : a ∈ Subgroup.closure T := by rw [hgen]; trivial
        exact Subgroup.closure_induction
          (p := fun x _ => π x ∈ Subgroup.closure T')
          (fun x hx => Subgroup.subset_closure ⟨x, hx, rfl⟩)
          (by rw [map_one]; exact Subgroup.one_mem _)
          (fun x y _ _ hx hy => by rw [map_mul]; exact Subgroup.mul_mem _ hx hy)
          (fun x _ hx => by rw [map_inv]; exact Subgroup.inv_mem _ hx)
          ha
      obtain ⟨qsteps, hqlen, hqmem, hqnodup⟩ := ih (Fintype.card Q') hQ'_lt Q' rfl T' hgen'
      -- Lift each element of qsteps to T
      have hlift : ∀ l : List Q', (∀ x ∈ l, x ∈ T') →
          ∃ bl : List Q, (∀ b ∈ bl, b ∈ T) ∧ bl.map π = l := by
        intro l hl
        induction l with
        | nil => exact ⟨[], by simp, rfl⟩
        | cons x xs ih_l =>
          obtain ⟨b, hbT, rfl⟩ := hl x (by simp)
          obtain ⟨bs, hbsT, hbsmap⟩ := ih_l (fun y hy => hl y (by simp [hy]))
          exact ⟨b :: bs, fun y hy => by
            rcases List.mem_cons.mp hy with rfl | hy
            · exact hbT
            · exact hbsT y hy, by simp [hbsmap]⟩
      obtain ⟨bridges, hbrT, hbrmap⟩ := hlift qsteps hqmem
      let rep : List Q := List.replicate (orderOf t - 1) t
      refine ⟨liftSteps rep bridges, ?_, ?_, ?_⟩
      · rw [liftSteps_length, hlag, hK_card]
        have hbrlen : bridges.length = qsteps.length := by
          have := congrArg List.length hbrmap
          simpa using this
        have hreplen : rep.length + 1 = orderOf t := by
          simp [rep]; omega
        rw [hbrlen, hqlen, hreplen]
      · intro s hs
        rw [mem_liftSteps] at hs
        rcases hs with hs | hs
        · have := List.eq_of_mem_replicate hs
          subst this; exact htT
        · exact hbrT s hs
      · apply nodup_scanl_liftSteps π 1 rep bridges
        · intro s hs
          rw [List.eq_of_mem_replicate hs]
          change QuotientGroup.mk' K t = 1
          rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
          exact Subgroup.mem_zpowers t
        · exact scanl_replicate_nodup t
        · rw [hbrmap, map_one]
          exact hqnodup

/-! ### Section 3: Normal Cayley graph automorphisms, paired classes, and averaging -/

/-- Graph automorphism `x ↦ g * (h * x * h⁻¹)` of the normal Cayley graph. -/
private def cayleyAut {V : Type} [Group V] (G : SimpleGraph V) (S : Set V)
    (hnorm : ∀ g s, s ∈ S → g * s * g⁻¹ ∈ S)
    (hadj : ∀ a b, G.Adj a b ↔ a⁻¹ * b ∈ S) (g h : V) : G ≃g G where
  toFun x := g * (h * x * h⁻¹)
  invFun y := h⁻¹ * (g⁻¹ * y) * h
  left_inv x := by group
  right_inv y := by group
  map_rel_iff' := by
    intro a b
    rw [hadj, hadj]
    simp only [Equiv.coe_fn_mk]
    have heq : (g * (h * a * h⁻¹))⁻¹ * (g * (h * b * h⁻¹)) = h * (a⁻¹ * b) * h⁻¹ := by group
    rw [heq]
    constructor
    · intro hm
      have := hnorm h⁻¹ (h * (a⁻¹ * b) * h⁻¹) hm
      simpa [mul_assoc] using this
    · exact hnorm h (a⁻¹ * b)

section CayleySetup

variable {V : Type} [Fintype V] [DecidableEq V] [Group V]
variable (G : SimpleGraph V) (S : Set V)
variable (hnorm : ∀ g s, s ∈ S → g * s * g⁻¹ ∈ S)
variable (hcomm : ∀ s ∈ S, ∀ g h : V, Commute (g * s * g⁻¹) (h * s * h⁻¹))
variable (hadj : ∀ a b, G.Adj a b ↔ a⁻¹ * b ∈ S)

include G hadj in
private lemma one_notMem_S : (1 : V) ∉ S := by
  intro h1
  have := (hadj 1 1).mpr (by simpa using h1)
  exact G.loopless.irrefl 1 this

include G hadj in
private lemma inv_mem_S {s : V} (hs : s ∈ S) : s⁻¹ ∈ S := by
  have h1 : G.Adj 1 s := (hadj 1 s).mpr (by simpa using hs)
  have h2 : G.Adj s 1 := h1.symm
  simpa using (hadj s 1).mp h2

include hadj in
private lemma closure_S_eq_top (hconn : G.Connected) : Subgroup.closure S = ⊤ := by
  rw [eq_top_iff]
  intro v _
  obtain ⟨w⟩ := hconn 1 v
  suffices ∀ {a b : V} (p : G.Walk a b), a ∈ Subgroup.closure S → b ∈ Subgroup.closure S by
    exact this w (Subgroup.one_mem _)
  intro a b p
  induction p with
  | nil => intro ha; exact ha
  | @cons x y z hxy rest ih =>
    intro hx
    have hstep : x⁻¹ * y ∈ S := (hadj x y).mp hxy
    have hy : y ∈ Subgroup.closure S := by
      have : x * (x⁻¹ * y) ∈ Subgroup.closure S :=
        Subgroup.mul_mem _ hx (Subgroup.subset_closure hstep)
      simpa using this
    exact ih hy

/-- The paired conjugacy class of `s`: `{g * s * g⁻¹} ∪ {g * s⁻¹ * g⁻¹}`. -/
private noncomputable def pairedClass (s : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun t => ∃ g : V, t = g * s * g⁻¹ ∨ t = g * s⁻¹ * g⁻¹)

private lemma mem_pairedClass_iff {s t : V} :
    t ∈ pairedClass s ↔ ∃ g : V, t = g * s * g⁻¹ ∨ t = g * s⁻¹ * g⁻¹ := by
  classical
  simp [pairedClass]

private lemma mem_pairedClass_self (s : V) : s ∈ pairedClass s := by
  rw [mem_pairedClass_iff]
  exact ⟨1, Or.inl (by simp)⟩

private lemma pairedClass_inv (s : V) : pairedClass s⁻¹ = pairedClass s := by
  ext t
  simp only [mem_pairedClass_iff, inv_inv]
  constructor
  · rintro ⟨g, h | h⟩
    · exact ⟨g, Or.inr h⟩
    · exact ⟨g, Or.inl h⟩
  · rintro ⟨g, h | h⟩
    · exact ⟨g, Or.inr h⟩
    · exact ⟨g, Or.inl h⟩

private lemma pairedClass_eq_of_mem {s t : V} (ht : t ∈ pairedClass s) :
    pairedClass t = pairedClass s := by
  rw [mem_pairedClass_iff] at ht
  obtain ⟨g₀, rfl | rfl⟩ := ht
  · ext x
    simp only [mem_pairedClass_iff]
    constructor
    · rintro ⟨g, rfl | rfl⟩
      · exact ⟨g * g₀, Or.inl (by group)⟩
      · exact ⟨g * g₀, Or.inr (by group)⟩
    · rintro ⟨g, rfl | rfl⟩
      · exact ⟨g * g₀⁻¹, Or.inl (by group)⟩
      · exact ⟨g * g₀⁻¹, Or.inr (by group)⟩
  · ext x
    simp only [mem_pairedClass_iff]
    constructor
    · rintro ⟨g, rfl | rfl⟩
      · exact ⟨g * g₀, Or.inr (by group)⟩
      · exact ⟨g * g₀, Or.inl (by group)⟩
    · rintro ⟨g, rfl | rfl⟩
      · exact ⟨g * g₀⁻¹, Or.inr (by group)⟩
      · exact ⟨g * g₀⁻¹, Or.inl (by group)⟩

include G hnorm hadj in
private lemma pairedClass_subset_S {s : V} (hs : s ∈ S) :
    ∀ t ∈ pairedClass s, t ∈ S := by
  intro t ht
  rw [mem_pairedClass_iff] at ht
  obtain ⟨g, rfl | rfl⟩ := ht
  · exact hnorm g s hs
  · exact hnorm g s⁻¹ (inv_mem_S G S hadj hs)

include G hnorm hcomm hadj in
private lemma pairedClass_comm {s : V} (hs : s ∈ S) :
    ∀ x ∈ pairedClass s, ∀ y ∈ pairedClass s, Commute x y := by
  intro x hx y hy
  rw [mem_pairedClass_iff] at hx hy
  obtain ⟨g, rfl | rfl⟩ := hx <;> obtain ⟨h, rfl | rfl⟩ := hy
  · exact hcomm s hs g h
  · have hc := hcomm s hs g h
    have hinv : h * s⁻¹ * h⁻¹ = (h * s * h⁻¹)⁻¹ := by group
    rw [hinv]
    exact hc.inv_right
  · have hc := hcomm s hs g h
    have hinv : g * s⁻¹ * g⁻¹ = (g * s * g⁻¹)⁻¹ := by group
    rw [hinv]
    exact hc.inv_left
  · have hc := hcomm s hs g h
    have h1 : g * s⁻¹ * g⁻¹ = (g * s * g⁻¹)⁻¹ := by group
    have h2 : h * s⁻¹ * h⁻¹ = (h * s * h⁻¹)⁻¹ := by group
    rw [h1, h2]
    exact hc.inv_left.inv_right

private lemma pairedClass_conj_mem {s t : V} (ht : t ∈ pairedClass s) (g : V) :
    g * t * g⁻¹ ∈ pairedClass s := by
  rw [← pairedClass_eq_of_mem ht, mem_pairedClass_iff]
  exact ⟨g, Or.inl rfl⟩

private lemma cayleyAut_comp (g₁ h₁ g₂ h₂ x : V) :
    cayleyAut G S hnorm hadj g₁ h₁ (cayleyAut G S hnorm hadj g₂ h₂ x) =
      cayleyAut G S hnorm hadj (g₁ * (h₁ * g₂ * h₁⁻¹)) (h₁ * h₂) x := by
  simp only [cayleyAut, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
  group

/-- The paired conjugacy class of an edge `s(a, b)`. -/
private noncomputable def edgeClass (e : Sym2 V) : Finset V :=
  Sym2.lift ⟨fun a b => pairedClass (a⁻¹ * b), fun a b => by
    dsimp only
    rw [show b⁻¹ * a = (a⁻¹ * b)⁻¹ by group, pairedClass_inv]⟩ e

private lemma edgeClass_mk (a b : V) : edgeClass s(a, b) = pairedClass (a⁻¹ * b) := rfl

private lemma edgeClass_map_cayleyAut (g h : V) (e : Sym2 V) :
    edgeClass (Sym2.map (cayleyAut G S hnorm hadj g h) e) = edgeClass e := by
  refine Sym2.ind (fun a b => ?_) e
  simp only [Sym2.map_pair_eq, edgeClass_mk, cayleyAut, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
  have heq : (g * (h * a * h⁻¹))⁻¹ * (g * (h * b * h⁻¹)) = h * (a⁻¹ * b) * h⁻¹ := by group
  rw [heq]
  exact pairedClass_eq_of_mem (by rw [mem_pairedClass_iff]; exact ⟨h, Or.inl rfl⟩)

private lemma transitive_on_edgeClass {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet)
    (hcls : edgeClass e₁ = edgeClass e₂) :
    ∃ g h : V, Sym2.map (cayleyAut G S hnorm hadj g h) e₁ = e₂ := by
  revert he₁ he₂ hcls
  refine Sym2.ind (fun a₁ b₁ => Sym2.ind (fun a₂ b₂ => ?_) e₂) e₁
  intro _ _ hcls
  simp only [edgeClass_mk] at hcls
  have hmem : a₂⁻¹ * b₂ ∈ pairedClass (a₁⁻¹ * b₁) := by
    rw [hcls]; exact mem_pairedClass_self _
  rw [mem_pairedClass_iff] at hmem
  obtain ⟨h, hEq | hEq⟩ := hmem
  · refine ⟨a₂ * (h * a₁⁻¹ * h⁻¹), h, ?_⟩
    simp only [Sym2.map_pair_eq, cayleyAut, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    have ha : a₂ * (h * a₁⁻¹ * h⁻¹) * (h * a₁ * h⁻¹) = a₂ := by group
    have hb : a₂ * (h * a₁⁻¹ * h⁻¹) * (h * b₁ * h⁻¹) = b₂ := by
      calc a₂ * (h * a₁⁻¹ * h⁻¹) * (h * b₁ * h⁻¹)
          = a₂ * (h * (a₁⁻¹ * b₁) * h⁻¹) := by group
        _ = a₂ * (a₂⁻¹ * b₂) := by rw [← hEq]
        _ = b₂ := by group
    rw [ha, hb]
  · refine ⟨b₂ * (h * a₁⁻¹ * h⁻¹), h, ?_⟩
    simp only [Sym2.map_pair_eq, cayleyAut, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    have ha : b₂ * (h * a₁⁻¹ * h⁻¹) * (h * a₁ * h⁻¹) = b₂ := by group
    have hb : b₂ * (h * a₁⁻¹ * h⁻¹) * (h * b₁ * h⁻¹) = a₂ := by
      have hEq' : h * (a₁⁻¹ * b₁) * h⁻¹ = (a₂⁻¹ * b₂)⁻¹ := by
        calc h * (a₁⁻¹ * b₁) * h⁻¹ = (h * (a₁⁻¹ * b₁)⁻¹ * h⁻¹)⁻¹ := by group
          _ = (a₂⁻¹ * b₂)⁻¹ := by rw [← hEq]
      calc b₂ * (h * a₁⁻¹ * h⁻¹) * (h * b₁ * h⁻¹)
          = b₂ * (h * (a₁⁻¹ * b₁) * h⁻¹) := by group
        _ = b₂ * (a₂⁻¹ * b₂)⁻¹ := by rw [hEq']
        _ = a₂ := by group
    rw [ha, hb, Sym2.eq_swap]

include S hadj in
/-- Exact 2-to-1 edge count for any symmetric subset `A ⊆ S`. -/
private lemma two_mul_card_edges_in_subset (A : Finset V)
    (hAS : ∀ s ∈ A, s ∈ S) (hAinv : ∀ s ∈ A, s⁻¹ ∈ A) :
    letI := Classical.decRel G.Adj
    2 * (G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => a⁻¹ * b ∈ A, fun a b => by
      dsimp only
      rw [show b⁻¹ * a = (a⁻¹ * b)⁻¹ by group]
      exact propext ⟨fun h => hAinv _ h, fun h => by simpa using hAinv _ h⟩⟩ e)).card =
      Fintype.card V * A.card := by
  classical
  set P : Sym2 V → Prop := fun e => Sym2.lift ⟨fun a b => a⁻¹ * b ∈ A, fun a b => by
    dsimp only
    rw [show b⁻¹ * a = (a⁻¹ * b)⁻¹ by group]
    exact propext ⟨fun h => hAinv _ h, fun h => by simpa using hAinv _ h⟩⟩ e
  set E_A : Finset (Sym2 V) := G.edgeFinset.filter P
  have hmaps : ∀ p ∈ (Finset.univ : Finset V) ×ˢ A, s(p.1, p.1 * p.2) ∈ E_A := by
    intro ⟨a, s⟩ hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and] at hp
    simp only [E_A, Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
    refine ⟨(hadj a (a * s)).mpr (by simpa using hAS s hp), ?_⟩
    show a⁻¹ * (a * s) ∈ A
    simpa using hp
  have hfiber : ∀ e ∈ E_A,
      (((Finset.univ : Finset V) ×ˢ A).filter (fun p => s(p.1, p.1 * p.2) = e)).card = 2 := by
    intro e he
    simp only [E_A, Finset.mem_filter, mem_edgeFinset, mem_edgeSet] at he
    obtain ⟨heG, heP⟩ := he
    revert heG heP
    refine Sym2.ind (fun a b => ?_) e
    intro hab hP
    have hne : a ≠ b := hab.ne
    have h1 : a⁻¹ * b ∈ A := hP
    have h2 : b⁻¹ * a ∈ A := by
      have : b⁻¹ * a = (a⁻¹ * b)⁻¹ := by group
      rw [this]; exact hAinv _ h1
    have hset : (((Finset.univ : Finset V) ×ˢ A).filter (fun p => s(p.1, p.1 * p.2) = s(a, b))) =
        {(a, a⁻¹ * b), (b, b⁻¹ * a)} := by
      ext ⟨x, s⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      constructor
      · rintro ⟨hs, ⟨rfl, hxb⟩ | ⟨rfl, hxa⟩⟩
        · left; exact ⟨rfl, by rw [← hxb]; group⟩
        · right; exact ⟨rfl, by rw [← hxa]; group⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨h1, Or.inl ⟨rfl, by group⟩⟩
        · exact ⟨h2, Or.inr ⟨rfl, by group⟩⟩
    rw [hset, Finset.card_pair]
    intro heq
    exact hne (congrArg Prod.fst heq)
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hsum2 : ∑ e ∈ E_A, (((Finset.univ : Finset V) ×ˢ A).filter (fun p => s(p.1, p.1 * p.2) = e)).card =
      ∑ _e ∈ E_A, 2 := Finset.sum_congr rfl hfiber
  rw [hsum2, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
  simpa [Finset.card_product] using hsum.symm

/-! ### Section 4: Walk from step list and subgroup-ordering construction -/

private def walkOfSteps (a : V) : (steps : List V) → (∀ s ∈ steps, s ∈ S) →
    G.Walk a (a * steps.prod)
  | [], _ => Walk.nil.copy rfl (mul_one a).symm
  | s :: rest, h =>
    (Walk.cons
      ((hadj a (a * s)).mpr (by simpa using h s (by simp)))
      (walkOfSteps (a * s) rest (fun t ht => h t (by simp [ht])))).copy
      rfl ((mul_assoc a s rest.prod).trans (by rw [List.prod_cons]))

private lemma walkOfSteps_support (a : V) (steps : List V) (h : ∀ s ∈ steps, s ∈ S) :
    (walkOfSteps G S hadj a steps h).support = steps.scanl (· * ·) a := by
  induction steps generalizing a with
  | nil => simp [walkOfSteps, Walk.support_copy]
  | cons s rest ih =>
    rw [walkOfSteps, Walk.support_copy, Walk.support_cons, ih, List.scanl_cons]

private lemma walkOfSteps_edges_map_edgeClass (a : V) (steps : List V) (h : ∀ s ∈ steps, s ∈ S) :
    (walkOfSteps G S hadj a steps h).edges.map edgeClass = steps.map pairedClass := by
  induction steps generalizing a with
  | nil => simp [walkOfSteps, Walk.edges_copy]
  | cons s rest ih =>
    rw [walkOfSteps, Walk.edges_copy, Walk.edges_cons, List.map_cons, List.map_cons, ih, edgeClass_mk]
    congr 1
    simp

private lemma walkOfSteps_isHamiltonian (steps : List V) (h : ∀ s ∈ steps, s ∈ S)
    (hlen : steps.length + 1 = Fintype.card V)
    (hnodup : (steps.scanl (· * ·) (1 : V)).Nodup) :
    (walkOfSteps G S hadj 1 steps h).IsHamiltonian := by
  intro v
  rw [walkOfSteps_support]
  have hsup_len : (steps.scanl (· * ·) (1 : V)).length = Fintype.card V := by
    simp [hlen]
  have htoFinset : (steps.scanl (· * ·) (1 : V)).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hnodup, hsup_len]
  have hmem : v ∈ steps.scanl (· * ·) (1 : V) := by
    rw [← List.mem_toFinset, htoFinset]
    exact Finset.mem_univ v
  exact List.count_eq_one_of_mem hnodup hmem

include hnorm hcomm hadj in
/-- Given an ordering `L` of the paired conjugacy classes of `S`, construct a step-list
for a Hamiltonian path whose prefix counts equal `[V : N_j] * (|N_j| - 1)`. -/
private lemma subgroup_ordered_ham_steps (hconn : G.Connected)
    (L : List (Finset V))
    (hL_nodup : L.Nodup)
    (hL_mem : ∀ C ∈ L, ∃ s ∈ S, C = pairedClass s)
    (hL_cover : ∀ s ∈ S, pairedClass s ∈ L) :
    ∃ steps : List V,
      steps.length + 1 = Fintype.card V ∧
      (∀ s ∈ steps, s ∈ S) ∧
      (steps.scanl (· * ·) (1 : V)).Nodup ∧
      ∀ (j : ℕ) (hj : j ≤ L.length),
        let N_j : Subgroup V := Subgroup.closure {x : V | ∃ i : Fin L.length, i.1 < j ∧ x ∈ L[i]}
        (steps.countP (fun x => decide (∃ i : Fin L.length, i.1 < j ∧ x ∈ L[i]))) *
          Fintype.card N_j = Fintype.card V * (Fintype.card N_j - 1) := by
  classical
  -- Helper: prefix set and subgroup for `j ≤ L.length`
  let pref : ℕ → Set V := fun j => {x : V | ∃ i : Fin L.length, i.1 < j ∧ x ∈ L[i]}
  let N : ℕ → Subgroup V := fun j => Subgroup.closure (pref j)
  have hpref_sub_S : ∀ j, pref j ⊆ S := by
    intro j x ⟨i, _, hxi⟩
    obtain ⟨s, hs, hEq⟩ := hL_mem L[i] (List.getElem_mem _)
    rw [hEq] at hxi
    exact pairedClass_subset_S G S hnorm hadj hs x hxi
  have hpref_conj : ∀ j g x, x ∈ pref j → g * x * g⁻¹ ∈ pref j := by
    intro j g x ⟨i, hij, hxi⟩
    obtain ⟨s, _, hEq⟩ := hL_mem L[i] (List.getElem_mem _)
    refine ⟨i, hij, ?_⟩
    rw [hEq] at hxi ⊢
    exact pairedClass_conj_mem hxi g
  have hN_normal : ∀ j, (N j).Normal := by
    intro j
    constructor
    intro n hn g
    refine Subgroup.closure_induction
      (p := fun y _ => g * y * g⁻¹ ∈ N j)
      (fun x hx => Subgroup.subset_closure (hpref_conj j g x hx))
      (by simp)
      (fun x y _ _ hx hy => by
        have : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
        rw [this]; exact Subgroup.mul_mem _ hx hy)
      (fun x _ hx => by
        have : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
        rw [this]; exact Subgroup.inv_mem _ hx)
      hn
  have hN_mono : ∀ {i j}, i ≤ j → N i ≤ N j := by
    intro i j hij
    exact Subgroup.closure_mono (fun x ⟨k, hk, hxk⟩ => ⟨k, lt_of_lt_of_le hk hij, hxk⟩)
  -- Inductive construction of `steps` for `N j`
  have hrec : ∀ j ≤ L.length,
      ∃ steps : List V,
        steps.length + 1 = Fintype.card (N j) ∧
        (∀ s ∈ steps, s ∈ pref j) ∧
        (steps.scanl (· * ·) (1 : V)).Nodup ∧
        ∀ i ≤ j,
          (steps.countP (fun x => decide (x ∈ pref i))) * Fintype.card (N i) =
            Fintype.card (N j) * (Fintype.card (N i) - 1) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hbot : N 0 = ⊥ := by
        apply Subgroup.closure_eq_bot_iff.mpr
        intro x ⟨i, hi, _⟩
        omega
      have hcard0 : Fintype.card (N 0) = 1 := by
        rw [Fintype.card_eq_one_iff]
        exact ⟨1, fun ⟨x, hx⟩ => Subtype.ext (by rw [hbot] at hx; exact hx)⟩
      refine ⟨[], by simp [hcard0], ?_, by simp, ?_⟩
      · intro s hs; simp at hs
      · intro i hi
        have : i = 0 := by omega
        subst this
        simp [hcard0]
    | succ j ih =>
      intro hj
      obtain ⟨steps, hlen, hmem, hnodup, hcnt⟩ := ih (by omega)
      have hj_lt : j < L.length := by omega
      let C : Finset V := L[j]
      obtain ⟨s₀, hs₀S, hC_eq⟩ := hL_mem C (List.getElem_mem hj_lt)
      -- Quotient Q = N(j+1) / H where H = (N j).subgroupOf (N(j+1))
      let H : Subgroup (N (j + 1)) := (N j).subgroupOf (N (j + 1))
      haveI : H.Normal := Subgroup.normal_subgroupOf
      let Q := N (j + 1) ⧸ H
      let π : N (j + 1) →* Q := QuotientGroup.mk' H
      -- Every element of C lies in N(j+1)
      have hC_sub_N : ∀ c ∈ C, c ∈ N (j + 1) := by
        intro c hc
        exact Subgroup.subset_closure ⟨⟨j, hj_lt⟩, Nat.lt_succ_self j, hc⟩
      -- Q is abelian because N(j+1) is generated by N j (which maps to 1) and C (which pairwise commute)
      have hQ_comm : ∀ x y : Q, x * y = y * x := by
        intro x y
        obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective H x
        obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective H y
        suffices ∀ (u v : V) (hu : u ∈ N (j + 1)) (hv : v ∈ N (j + 1)),
            π ⟨u, hu⟩ * π ⟨v, hv⟩ = π ⟨v, hv⟩ * π ⟨u, hu⟩ by
          exact this a.1 b.1 a.2 b.2
        have hstep_comm : ∀ (c : V) (hc : c ∈ C) (v : V) (hv : v ∈ N (j + 1)),
            π ⟨c, hC_sub_N c hc⟩ * π ⟨v, hv⟩ = π ⟨v, hv⟩ * π ⟨c, hC_sub_N c hc⟩ := by
          intro c hc v hv
          refine Subgroup.closure_induction
            (p := fun w hw => π ⟨c, hC_sub_N c hc⟩ * π ⟨w, hw⟩ = π ⟨w, hw⟩ * π ⟨c, hC_sub_N c hc⟩)
            ?_ ?_ ?_ ?_ hv
          · intro w hw
            obtain ⟨i, hi, hwi⟩ := hw
            by_cases hij : i.1 < j
            · have hwNj : w ∈ N j := Subgroup.subset_closure ⟨i, hij, hwi⟩
              have hpi : π ⟨w, Subgroup.subset_closure ⟨i, hi, hwi⟩⟩ = 1 := by
                change QuotientGroup.mk' H ⟨w, _⟩ = 1
                rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
                exact hwNj
              rw [hpi, mul_one, one_mul]
            · have heq_i : i = ⟨j, hj_lt⟩ := Fin.ext (show i.1 = j by omega)
              subst heq_i
              have hcm : Commute c w := by
                change w ∈ C at hwi
                rw [hC_eq] at hc hwi
                exact pairedClass_comm G S hnorm hcomm hadj hs₀S c hc w hwi
              rw [← map_mul, ← map_mul]
              congr 1
              exact Subtype.ext hcm
          · change π ⟨c, hC_sub_N c hc⟩ * π 1 = π 1 * π ⟨c, hC_sub_N c hc⟩
            rw [map_one, mul_one, one_mul]
          · intro w₁ w₂ hw₁ hw₂ ih₁ ih₂
            have hmul : (⟨w₁ * w₂, Subgroup.mul_mem _ hw₁ hw₂⟩ : N (j + 1)) =
                ⟨w₁, hw₁⟩ * ⟨w₂, hw₂⟩ := rfl
            rw [hmul, map_mul, ← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]
          · intro w hw ihw
            have hinv : (⟨w⁻¹, Subgroup.inv_mem _ hw⟩ : N (j + 1)) = (⟨w, hw⟩ : N (j + 1))⁻¹ := rfl
            rw [hinv, map_inv]
            exact (Commute.inv_right ihw)
        intro u v hu hv
        refine Subgroup.closure_induction
          (p := fun w hw => π ⟨w, hw⟩ * π ⟨v, hv⟩ = π ⟨v, hv⟩ * π ⟨w, hw⟩)
          ?_ ?_ ?_ ?_ hu
        · intro w hw
          obtain ⟨i, hi, hwi⟩ := hw
          by_cases hij : i.1 < j
          · have hwNj : w ∈ N j := Subgroup.subset_closure ⟨i, hij, hwi⟩
            have hpi : π ⟨w, Subgroup.subset_closure ⟨i, hi, hwi⟩⟩ = 1 := by
              change QuotientGroup.mk' H ⟨w, _⟩ = 1
              rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
              exact hwNj
            rw [hpi, one_mul, mul_one]
          · have heq_i : i = ⟨j, hj_lt⟩ := Fin.ext (show i.1 = j by omega)
            subst heq_i
            exact hstep_comm w hwi v hv
        · change π 1 * π ⟨v, hv⟩ = π ⟨v, hv⟩ * π 1
          rw [map_one, one_mul, mul_one]
        · intro w₁ w₂ hw₁ hw₂ ih₁ ih₂
          have hmul : (⟨w₁ * w₂, Subgroup.mul_mem _ hw₁ hw₂⟩ : N (j + 1)) =
              ⟨w₁, hw₁⟩ * ⟨w₂, hw₂⟩ := rfl
          rw [hmul, map_mul, mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc]
        · intro w hw ihw
          have hinv : (⟨w⁻¹, Subgroup.inv_mem _ hw⟩ : N (j + 1)) = (⟨w, hw⟩ : N (j + 1))⁻¹ := rfl
          rw [hinv, map_inv]
          exact (Commute.inv_left ihw)
      letI : CommGroup Q := { (inferInstance : Group Q) with mul_comm := hQ_comm }
      let T : Set Q := {q | ∃ (c : V) (hc : c ∈ C), π ⟨c, hC_sub_N c hc⟩ = q}
      have hgenT : Subgroup.closure T = ⊤ := by
        rw [eq_top_iff]
        intro q _
        obtain ⟨⟨u, hu⟩, rfl⟩ := QuotientGroup.mk'_surjective H q
        refine Subgroup.closure_induction
          (p := fun w hw => π ⟨w, hw⟩ ∈ Subgroup.closure T)
          ?_ ?_ ?_ ?_ hu
        · intro w hw
          obtain ⟨i, hi, hwi⟩ := hw
          by_cases hij : i.1 < j
          · have hpi : π ⟨w, Subgroup.subset_closure ⟨i, hi, hwi⟩⟩ = 1 := by
              change QuotientGroup.mk' H ⟨w, _⟩ = 1
              rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
              exact Subgroup.subset_closure ⟨i, hij, hwi⟩
            rw [hpi]; exact Subgroup.one_mem _
          · have heq_i : i = ⟨j, hj_lt⟩ := Fin.ext (show i.1 = j by omega)
            subst heq_i
            exact Subgroup.subset_closure ⟨w, hwi, rfl⟩
        · change π 1 ∈ Subgroup.closure T
          rw [map_one]; exact Subgroup.one_mem _
        · intro w₁ w₂ hw₁ hw₂ ih₁ ih₂
          have hmul : (⟨w₁ * w₂, Subgroup.mul_mem _ hw₁ hw₂⟩ : N (j + 1)) =
              ⟨w₁, hw₁⟩ * ⟨w₂, hw₂⟩ := rfl
          rw [hmul, map_mul]; exact Subgroup.mul_mem _ ih₁ ih₂
        · intro w hw ihw
          have hinv : (⟨w⁻¹, Subgroup.inv_mem _ hw⟩ : N (j + 1)) = (⟨w, hw⟩ : N (j + 1))⁻¹ := rfl
          rw [hinv, map_inv]; exact Subgroup.inv_mem _ ihw
      obtain ⟨qsteps, hqlen, hqmem, hqnodup⟩ :=
        abelian_cayley_ham_steps (Fintype.card Q) Q rfl T hgenT
      -- Lift qsteps to bridges in C
      have hlift : ∀ l : List Q, (∀ q ∈ l, q ∈ T) →
          ∃ bl : List (N (j + 1)), (∀ b ∈ bl, b.1 ∈ C) ∧ bl.map π = l := by
        intro l hl
        induction l with
        | nil => exact ⟨[], by simp, rfl⟩
        | cons q qs ih_l =>
          obtain ⟨c, hcC, rfl⟩ := hl q (by simp)
          obtain ⟨bs, hbsC, hbsmap⟩ := ih_l (fun y hy => hl y (by simp [hy]))
          exact ⟨⟨c, hC_sub_N c hcC⟩ :: bs, fun y hy => by
            rcases List.mem_cons.mp hy with rfl | hy
            · exact hcC
            · exact hbsC y hy, by simp [hbsmap]⟩
      obtain ⟨bridgesN, hbrC, hbrmap⟩ := hlift qsteps hqmem
      -- Also lift `steps` into `N (j + 1)`
      have hsteps_N : ∀ s ∈ steps, s ∈ N (j + 1) := fun s hs =>
        hN_mono (Nat.le_succ j) (Subgroup.subset_closure (hmem s hs))
      let stepsN : List (N (j + 1)) := steps.attach.map (fun ⟨s, hs⟩ => ⟨s, hsteps_N s hs⟩)
      have hstepsN_val : stepsN.map Subtype.val = steps := by
        simp [stepsN]
      let bridges : List V := bridgesN.map Subtype.val
      -- Card relation: |N(j+1)| = |Q| * |N j|
      have hH_card : Fintype.card H = Fintype.card (N j) := by
        have hle : N j ≤ N (j + 1) := hN_mono (Nat.le_succ j)
        exact Fintype.card_congr
          { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, hx⟩
            invFun := fun ⟨x, hx⟩ => ⟨⟨x, hle hx⟩, hx⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have hlag : Fintype.card (N (j + 1)) = Fintype.card Q * Fintype.card (N j) := by
        rw [← hH_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          ← Nat.card_eq_fintype_card]
        exact Subgroup.card_eq_card_quotient_mul_card_subgroup H
      have hbr_len : bridges.length + 1 = Fintype.card Q := by
        have h1 : bridges.length = bridgesN.length := List.length_map _
        have h2 : bridgesN.length = qsteps.length := by
          have := congrArg List.length hbrmap; simpa using this
        omega
      refine ⟨liftSteps steps bridges, ?_, ?_, ?_, ?_⟩
      · rw [liftSteps_length, hbr_len, hlen, hlag]
      · intro s hs
        rw [mem_liftSteps] at hs
        rcases hs with hs | hs
        · obtain ⟨i, hi, hsi⟩ := hmem s hs
          exact ⟨i, Nat.lt_succ_of_lt hi, hsi⟩
        · simp only [bridges, List.mem_map] at hs
          obtain ⟨b, hb, rfl⟩ := hs
          exact ⟨⟨j, hj_lt⟩, Nat.lt_succ_self j, hbrC b hb⟩
      · -- Nodup via lifting to N(j+1) and projecting by π
        have hlift_val : (liftSteps stepsN bridgesN).map Subtype.val = liftSteps steps bridges := by
          clear hqnodup hbrmap hbr_len hlag hH_card hbrC
          induction bridgesN with
          | nil => simpa [liftSteps, bridges] using hstepsN_val
          | cons b bs ih_b =>
            simp only [liftSteps, bridges, List.map_append, List.map_cons, hstepsN_val, ih_b]
        have hscan_val : ((liftSteps stepsN bridgesN).scanl (· * ·) (1 : N (j + 1))).map Subtype.val =
            (liftSteps steps bridges).scanl (· * ·) (1 : V) := by
          rw [← hlift_val]
          have : ∀ (a : N (j + 1)) (l : List (N (j + 1))),
              (l.scanl (· * ·) a).map Subtype.val = (l.map Subtype.val).scanl (· * ·) a.1 := by
            intro a l
            induction l generalizing a with
            | nil => simp
            | cons x xs ih_s => simp [ih_s]
          exact this 1 _
        rw [← hscan_val]
        apply List.Nodup.map Subtype.val_injective
        apply nodup_scanl_liftSteps π 1 stepsN bridgesN
        · intro s hs
          simp only [stepsN, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hs
          obtain ⟨x, hx, rfl⟩ := hs
          change QuotientGroup.mk' H ⟨x, _⟩ = 1
          rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
          exact Subgroup.subset_closure (hmem x hx)
        · have hscan_steps : (stepsN.scanl (· * ·) (1 : N (j + 1))).map Subtype.val =
              steps.scanl (· * ·) (1 : V) := by
            rw [← hstepsN_val]
            have : ∀ (a : N (j + 1)) (l : List (N (j + 1))),
                (l.scanl (· * ·) a).map Subtype.val = (l.map Subtype.val).scanl (· * ·) a.1 := by
              intro a l
              induction l generalizing a with
              | nil => simp
              | cons x xs ih_s => simp [ih_s]
            exact this 1 _
          exact List.Nodup.of_map Subtype.val (by rwa [hscan_steps])
        · rw [hbrmap, map_one]
          exact hqnodup
      · -- Prefix count invariant
        intro i hi
        by_cases hij : i = j + 1
        · subst hij
          have hall : ∀ s ∈ liftSteps steps bridges, decide (s ∈ pref (j + 1)) = true := by
            intro s hs
            rw [decide_eq_true_eq]
            rw [mem_liftSteps] at hs
            rcases hs with hs | hs
            · obtain ⟨k, hk, hsk⟩ := hmem s hs
              exact ⟨k, Nat.lt_succ_of_lt hk, hsk⟩
            · simp only [bridges, List.mem_map] at hs
              obtain ⟨b, hb, rfl⟩ := hs
              exact ⟨⟨j, hj_lt⟩, Nat.lt_succ_self j, hbrC b hb⟩
          rw [List.countP_eq_length.mpr hall]
          have hlen' : (liftSteps steps bridges).length = Fintype.card (N (j + 1)) - 1 := by
            have := liftSteps_length steps bridges
            rw [hbr_len, hlen, ← hlag] at this
            omega
          rw [hlen', mul_comm]
        · have hi_le : i ≤ j := by omega
          have hbr_zero : bridges.countP (fun x => decide (x ∈ pref i)) = 0 := by
            rw [List.countP_eq_zero]
            intro x hx hdec
            rw [decide_eq_true_eq] at hdec
            obtain ⟨k, hki, hxk⟩ := hdec
            simp only [bridges, List.mem_map] at hx
            obtain ⟨b, hb, rfl⟩ := hx
            have hbC : b.1 ∈ C := hbrC b hb
            obtain ⟨sk, _, hLk⟩ := hL_mem L[k] (List.getElem_mem k.2)
            rw [hC_eq] at hbC
            rw [hLk] at hxk
            have hcls_eq : L[k] = L[j] := by
              change L[k] = C
              rw [hLk, hC_eq, ← pairedClass_eq_of_mem hxk, pairedClass_eq_of_mem hbC]
            have hkj : k.1 = j := (List.Nodup.getElem_inj_iff hL_nodup).mp hcls_eq
            omega
          rw [countP_liftSteps, hbr_zero, add_zero, hbr_len, hlag, mul_assoc, hcnt i hi_le]
          ring
  obtain ⟨steps, hlen, hmem, hnodup, hcnt⟩ := hrec L.length le_rfl
  have htop : N L.length = ⊤ := by
    apply le_antisymm le_top
    rw [← closure_S_eq_top G S hadj hconn]
    apply Subgroup.closure_mono
    intro s hs
    have hmemL := hL_cover s hs
    obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hmemL
    refine ⟨⟨i, hi_lt⟩, hi_lt, ?_⟩
    change s ∈ L[i]
    rw [hi_eq]
    exact mem_pairedClass_self s
  have hcard_top : Fintype.card (N L.length) = Fintype.card V := by
    rw [htop]
    exact Fintype.card_congr Subgroup.topEquiv.toEquiv
  refine ⟨steps, by omega, fun s hs => hpref_sub_S L.length (hmem s hs), hnodup, ?_⟩
  intro j hj
  have h := hcnt j hj
  rw [hcard_top] at h
  exact h

/-! ### Section 5: Weight averaging, summation by parts, and convex hull -/

private lemma summation_by_parts_nonneg (m : ℕ) (w : Fin m → ℝ) (c : ℕ → ℝ)
    (hw : ∀ i j : Fin m, i.1 ≤ j.1 → w j ≤ w i)
    (hc_nn : ∀ j ≤ m, 0 ≤ c j) (hc0 : c 0 = 0) (hcm : c m = 0) :
    0 ≤ ∑ i : Fin m, (c (i.1 + 1) - c i.1) * w i := by
  let w' (k : ℕ) : ℝ := if h : k < m then w ⟨k, h⟩ else 0
  have hfin_range : ∑ i : Fin m, (c (i.1 + 1) - c i.1) * w i =
      ∑ k ∈ Finset.range m, (c (k + 1) - c k) * w' k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => (c (k + 1) - c k) * w' k)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [w', i.2]
  rw [hfin_range]
  have hsbp : ∀ k, 1 ≤ k → k ≤ m →
      ∑ i ∈ Finset.range k, (c (i + 1) - c i) * w' i =
        c k * w' (k - 1) - c 0 * w' 0 +
        ∑ i ∈ Finset.range (k - 1), c (i + 1) * (w' i - w' (i + 1)) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      intro hkm
      by_cases hk0 : k = 0
      · subst hk0; simp; ring
      · rw [Finset.sum_range_succ, ih (by omega) (by omega)]
        have hsub1 : k + 1 - 1 = k := by omega
        have hsub2 : k = (k - 1) + 1 := by omega
        rw [hsub1, hsub2, Finset.sum_range_succ]
        have : k - 1 + 1 = k := by omega
        rw [this]
        ring
  by_cases hm0 : m = 0
  · simp [hm0]
  · rw [hsbp m (by omega) le_rfl, hcm, hc0]
    simp only [zero_mul, sub_zero, zero_add]
    refine Finset.sum_nonneg fun i hi => ?_
    rw [Finset.mem_range] at hi
    have h1 : 0 ≤ c (i + 1) := hc_nn (i + 1) (by omega)
    have h2 : w' (i + 1) ≤ w' i := by
      simp only [w', dif_pos (by omega : i < m), dif_pos (by omega : i + 1 < m)]
      exact hw ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (Nat.le_succ i)
    nlinarith

private lemma countP_disj_or {α : Type*} (l : List α) (p q r : α → Bool)
    (hdisj : ∀ x, p x = true → q x = true → False)
    (hiff : ∀ x, r x = (p x || q x)) :
    l.countP r = l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, hiff x, ih]
    cases hp : p x <;> cases hq : q x
    · simp
    · simp; omega
    · simp; omega
    · exact absurd hq (fun h => hdisj x hp h)

include S hnorm hadj in
private lemma prefix_ineq (hconn : G.Connected)
    (L : List (Finset V))
    (hL_mem : ∀ C ∈ L, ∃ s ∈ S, C = pairedClass s)
    (hL_disj : ∀ i₁ i₂ : Fin L.length, i₁ ≠ i₂ → Disjoint L[i₁] L[i₂])
    (steps : List V)
    (hsteps_cnt : ∀ (j : ℕ) (hj : j ≤ L.length),
      let N_j : Subgroup V := Subgroup.closure {x : V | ∃ i : Fin L.length, i.1 < j ∧ x ∈ L[i]}
      (steps.countP (fun x => decide (∃ i : Fin L.length, i.1 < j ∧ x ∈ L[i]))) *
        Fintype.card N_j = Fintype.card V * (Fintype.card N_j - 1))
    (j : ℕ) (hj : j ≤ L.length) :
    let S_fin : Finset V := Finset.univ.filter (· ∈ S)
    let S_pref : ℕ := ∑ i : Fin L.length, if i.1 < j then L[i].card else 0
    ((Fintype.card V : ℝ) - 1) / (S_fin.card : ℝ) * (S_pref : ℝ) ≤
      (steps.countP (fun x => decide (∃ i : Fin L.length, i.1 < j ∧ x ∈ L[i])) : ℝ) := by
  intro S_fin S_pref
  let m := L.length
  let N_j : Subgroup V := Subgroup.closure {x : V | ∃ i : Fin m, i.1 < j ∧ x ∈ L[i]}
  have hcnt_j := hsteps_cnt j hj
  have hN_pos : 0 < Fintype.card N_j := Fintype.card_pos
  have hN_le : Fintype.card N_j ≤ Fintype.card V := Fintype.card_subtype_le _
  let prefFin : Finset V := (Finset.univ.filter (fun i : Fin m => i.1 < j)).biUnion (fun i => L[i])
  have hpref_card : prefFin.card = S_pref := by
    rw [Finset.card_biUnion (fun i _ k _ hne => hL_disj i k hne)]
    exact Finset.sum_filter _ _
  have hpref_sub_Nj : ∀ x ∈ prefFin, x ∈ N_j := by
    intro x hx
    simp only [prefFin, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨i, hij, hxi⟩ := hx
    exact Subgroup.subset_closure ⟨i, hij, hxi⟩
  have hpref_sub_S : prefFin ⊆ S_fin := by
    intro x hx
    simp only [prefFin, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨i, _, hxi⟩ := hx
    obtain ⟨s, hs, hEq⟩ := hL_mem L[i] (List.getElem_mem i.2)
    rw [hEq] at hxi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pairedClass_subset_S G S hnorm hadj hs x hxi⟩
  have hone_notMem_pref : (1 : V) ∉ prefFin := fun h =>
    one_notMem_S G S hadj (Finset.mem_filter.mp (hpref_sub_S h)).2
  have hSj_le_d1 : S_pref ≤ Fintype.card N_j - 1 := by
    rw [← hpref_card]
    have hsub : insert (1 : V) prefFin ⊆ Finset.univ.filter (fun x : V => x ∈ N_j) := by
      intro x hx
      simp only [Finset.mem_insert] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | hx
      · exact Subgroup.one_mem _
      · exact hpref_sub_Nj x hx
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hone_notMem_pref] at hcard_le
    have hNc : Fintype.card N_j = (Finset.univ.filter (fun x : V => x ∈ N_j)).card :=
      Fintype.card_of_subtype _ (fun _ => by simp)
    omega
  have hSj_le_S : S_pref ≤ S_fin.card := by
    rw [← hpref_card]; exact Finset.card_le_card hpref_sub_S
  have hmain_ineq : (Fintype.card N_j : ℝ) * ((Fintype.card V : ℝ) - 1) * (S_pref : ℝ) ≤
      (S_fin.card : ℝ) * (Fintype.card V : ℝ) * ((Fintype.card N_j : ℝ) - 1) := by
    by_cases htop : Fintype.card N_j = Fintype.card V
    · rw [htop]
      have h1 : (S_pref : ℝ) ≤ (S_fin.card : ℝ) := by exact_mod_cast hSj_le_S
      have hV1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
      have h2 : (0 : ℝ) ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith only [h1, h2]
    · have hlt : Fintype.card N_j < Fintype.card V := by omega
      have hN_ne_top : N_j ≠ ⊤ := by
        intro h
        have : Fintype.card N_j = Fintype.card V := by
          rw [h]; exact Fintype.card_congr Subgroup.topEquiv.toEquiv
        omega
      have hex_out : ∃ x ∈ S_fin, x ∉ prefFin := by
        by_contra hall
        push_neg at hall
        have hS_sub : S ⊆ (N_j : Set V) := fun x hx =>
          hpref_sub_Nj x (hall x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))
        have hcl : Subgroup.closure S ≤ N_j := by rw [Subgroup.closure_le]; exact hS_sub
        rw [closure_S_eq_top G S hadj hconn] at hcl
        exact hN_ne_top (le_antisymm le_top hcl)
      obtain ⟨x, hxS, hxnot⟩ := hex_out
      have hSj_lt : S_pref + 1 ≤ S_fin.card := by
        rw [← hpref_card]
        have hsub : insert x prefFin ⊆ S_fin := Finset.insert_subset hxS hpref_sub_S
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_insert_of_notMem hxnot] at hc
      have h1 : (S_pref : ℝ) + 1 ≤ (S_fin.card : ℝ) := by exact_mod_cast hSj_lt
      have h2 : (S_pref : ℝ) ≤ (Fintype.card N_j : ℝ) - 1 := by
        have : S_pref + 1 ≤ Fintype.card N_j := by omega
        have : (S_pref : ℝ) + 1 ≤ (Fintype.card N_j : ℝ) := by exact_mod_cast this
        linarith
      have h3 : (Fintype.card N_j : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hN_le
      have h4 : (1 : ℝ) ≤ (Fintype.card N_j : ℝ) := by exact_mod_cast hN_pos
      have hstep1 : ((S_pref : ℝ) + 1) * (Fintype.card V : ℝ) * ((Fintype.card N_j : ℝ) - 1) ≤
          (S_fin.card : ℝ) * (Fintype.card V : ℝ) * ((Fintype.card N_j : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by linarith)) (by linarith)
      have hstep2 : (Fintype.card N_j : ℝ) * ((Fintype.card V : ℝ) - 1) * (S_pref : ℝ) ≤
          ((S_pref : ℝ) + 1) * (Fintype.card V : ℝ) * ((Fintype.card N_j : ℝ) - 1) := by
        have hdiff : ((S_pref : ℝ) + 1) * (Fintype.card V : ℝ) * ((Fintype.card N_j : ℝ) - 1) -
            (Fintype.card N_j : ℝ) * ((Fintype.card V : ℝ) - 1) * (S_pref : ℝ) =
            (Fintype.card V : ℝ) * ((Fintype.card N_j : ℝ) - 1) -
            ((Fintype.card V : ℝ) - (Fintype.card N_j : ℝ)) * (S_pref : ℝ) := by ring
        have hnn : 0 ≤ (Fintype.card V : ℝ) * ((Fintype.card N_j : ℝ) - 1) -
            ((Fintype.card V : ℝ) - (Fintype.card N_j : ℝ)) * (S_pref : ℝ) := by
          nlinarith only [h2, h3, h4]
        linarith
      exact hstep2.trans hstep1
  have hE_eq : (steps.countP (fun x => decide (∃ i : Fin m, i.1 < j ∧ x ∈ L[i])) : ℝ) *
      (Fintype.card N_j : ℝ) = (Fintype.card V : ℝ) * ((Fintype.card N_j : ℝ) - 1) := by
    have hcast : (steps.countP (fun x => decide (∃ i : Fin m, i.1 < j ∧ x ∈ L[i])) : ℝ) *
        (Fintype.card N_j : ℝ) = (Fintype.card V : ℝ) * ((Fintype.card N_j - 1 : ℕ) : ℝ) := by
      exact_mod_cast hcnt_j
    rw [Nat.cast_sub hN_pos, Nat.cast_one] at hcast
    exact hcast
  by_cases hS0 : S_fin.card = 0
  · simp [hS0]
  · have hS_pos_r : (0 : ℝ) < (S_fin.card : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hS0)
    have hN_pos_r : (0 : ℝ) < (Fintype.card N_j : ℝ) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hS_pos_r]
    nlinarith only [hmain_ineq, hE_eq, hS_pos_r, hN_pos_r]

private lemma list_sum_map_cw {V : Type} [Fintype V] [DecidableEq V] [Group V]
    (S : Set V) (L : List (Finset V)) (cw : Finset V → ℝ)
    (hL_nodup : L.Nodup)
    (hL_mem : ∀ C ∈ L, ∃ s ∈ S, C = pairedClass s)
    (hL_cover : ∀ s ∈ S, pairedClass s ∈ L)
    (steps : List V) (hsteps_S : ∀ s ∈ steps, s ∈ S) :
    ((steps.map pairedClass).map cw).sum =
      ∑ i : Fin L.length, ((steps.countP (fun x => decide (x ∈ L[i]))) : ℝ) * cw L[i] := by
  induction steps with
  | nil => simp
  | cons s ss ih =>
    have hsS : s ∈ S := hsteps_S s (by simp)
    have hmemL : pairedClass s ∈ L := hL_cover s hsS
    obtain ⟨idx, hidx, hEq⟩ := List.mem_iff_getElem.mp hmemL
    let i₀ : Fin L.length := ⟨idx, hidx⟩
    have hs_in : ∀ i : Fin L.length, (s ∈ L[i]) ↔ i = i₀ := by
      intro i
      constructor
      · intro hsi
        obtain ⟨si, _, hLi⟩ := hL_mem L[i] (List.getElem_mem i.2)
        rw [hLi] at hsi
        have hcls : L[i] = L[i₀] := by
          rw [hLi, ← pairedClass_eq_of_mem hsi, ← hEq]; rfl
        exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp hcls)
      · rintro rfl
        show s ∈ L[idx]
        rw [hEq]; exact mem_pairedClass_self s
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    rw [ih (fun t ht => hsteps_S t (by simp [ht]))]
    have hsplit : ∑ i : Fin L.length,
        ((ss.countP (fun x => decide (x ∈ L[i])) + if decide (s ∈ L[i]) = true then 1 else 0 : ℕ) : ℝ) * cw L[i] =
        (∑ i : Fin L.length, (ss.countP (fun x => decide (x ∈ L[i])) : ℝ) * cw L[i]) +
        ∑ i : Fin L.length, (if i = i₀ then cw L[i] else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      by_cases hi : i = i₀
      · have hmem' : s ∈ L[i.1] := (hs_in i).mpr hi
        subst hi
        simp [hmem']; ring
      · have hmem' : s ∉ L[i.1] := fun h => hi ((hs_in i).mp h)
        simp [hi, hmem']
    rw [hsplit, Finset.sum_ite_eq' Finset.univ i₀ (fun i => cw L[i])]
    simp only [Finset.mem_univ, ↓reduceIte, i₀, Fin.getElem_fin, hEq]
    ring

include S hadj in
private lemma two_mul_card_edges_all :
    let S_fin : Finset V := Finset.univ.filter (· ∈ S)
    2 * G.edgeFinset.card = Fintype.card V * S_fin.card := by
  intro S_fin
  have hS_inv : ∀ s ∈ S_fin, s⁻¹ ∈ S_fin := fun s hs =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, inv_mem_S G S hadj (Finset.mem_filter.mp hs).2⟩
  have h2 := two_mul_card_edges_in_subset G S hadj S_fin
    (fun s hs => (Finset.mem_filter.mp hs).2) hS_inv
  have hfilter_eq : G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => a⁻¹ * b ∈ S_fin, fun a b => by
      dsimp only
      have : b⁻¹ * a = (a⁻¹ * b)⁻¹ := by group
      rw [this]; exact propext ⟨fun h => hS_inv _ h, fun h => by simpa using hS_inv _ h⟩⟩ e) =
      G.edgeFinset := by
    apply Finset.filter_true_of_mem
    intro e he
    rw [mem_edgeFinset] at he
    revert he
    refine Sym2.ind (fun a b => ?_) e
    intro hab
    simp [S_fin, (hadj a b).mp hab]
  rwa [hfilter_eq] at h2

include S hnorm hadj in
private lemma two_mul_card_edges_class (C : Finset V) (hC : ∃ s ∈ S, C = pairedClass s) :
    2 * (G.edgeFinset.filter (fun e => edgeClass e = C)).card = Fintype.card V * C.card := by
  obtain ⟨s, hs, hEq⟩ := hC
  have hAS : ∀ t ∈ C, t ∈ S := fun t ht => by
    rw [hEq] at ht; exact pairedClass_subset_S G S hnorm hadj hs t ht
  have hAinv : ∀ t ∈ C, t⁻¹ ∈ C := fun t ht => by
    rw [hEq] at ht ⊢
    rw [← pairedClass_inv, mem_pairedClass_iff] at ht ⊢
    obtain ⟨g, rfl | rfl⟩ := ht
    · exact ⟨g, Or.inr (by group)⟩
    · exact ⟨g, Or.inl (by group)⟩
  have h2 := two_mul_card_edges_in_subset G S hadj C hAS hAinv
  have hfeq : G.edgeFinset.filter (fun e => edgeClass e = C) =
      G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => a⁻¹ * b ∈ C, fun a b => by
        dsimp only
        have : b⁻¹ * a = (a⁻¹ * b)⁻¹ := by group
        rw [this]; exact propext ⟨fun h => hAinv _ h, fun h => by simpa using hAinv _ h⟩⟩ e) := by
    apply Finset.filter_congr
    intro e _
    refine Sym2.ind (fun a b => ?_) e
    simp only [edgeClass_mk]
    constructor
    · intro hcl
      change a⁻¹ * b ∈ C
      rw [← hcl]; exact mem_pairedClass_self _
    · intro hmem
      change a⁻¹ * b ∈ C at hmem
      rw [hEq] at hmem ⊢
      exact pairedClass_eq_of_mem hmem
  rwa [hfeq]

include S hadj in
private lemma sum_wbar_eq (wbar : G.edgeSet → ℝ) (cw : Finset V → ℝ)
    (hcw_eq : ∀ e : G.edgeSet, cw (edgeClass e.1) = wbar e)
    (L : List (Finset V)) (hL_nodup : L.Nodup) (hL_cover : ∀ s ∈ S, pairedClass s ∈ L) :
    ∑ e : G.edgeSet, wbar e =
      ∑ i : Fin L.length, ((G.edgeFinset.filter (fun e => edgeClass e = L[i])).card : ℝ) * cw L[i] := by
  have hpart : ∀ e : G.edgeSet, ∃! i : Fin L.length, edgeClass e.1 = L[i] := by
    intro ⟨e, he⟩
    revert he
    refine Sym2.ind (fun a b => ?_) e
    intro hab
    have hmem : pairedClass (a⁻¹ * b) ∈ L := hL_cover _ ((hadj a b).mp hab)
    obtain ⟨idx, hidx, hEq⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨⟨idx, hidx⟩, hEq.symm, ?_⟩
    intro j hj
    exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp (hj.symm.trans hEq.symm))
  let idxOf (e : G.edgeSet) : Fin L.length := (hpart e).choose
  have hidxOf_spec : ∀ e : G.edgeSet, edgeClass e.1 = L[idxOf e] := fun e => (hpart e).choose_spec.1
  have hidxOf_eq : ∀ (e : G.edgeSet) (i : Fin L.length), idxOf e = i ↔ edgeClass e.1 = L[i] := by
    intro e i
    constructor
    · rintro rfl; exact hidxOf_spec e
    · intro h; exact ((hpart e).choose_spec.2 i h).symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := idxOf) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hconst : ∀ e ∈ Finset.univ.filter (fun e : G.edgeSet => idxOf e = i), wbar e = cw L[i] := by
    intro e he
    rw [Finset.mem_filter] at he
    rw [← hcw_eq e, (hidxOf_eq e i).mp he.2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  norm_cast
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter] at he
    exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr e.2, (hidxOf_eq e i).mp he.2⟩
  · intro e₁ _ e₂ _ h; exact Subtype.ext h
  · intro e he
    rw [Finset.mem_filter, mem_edgeFinset] at he
    exact ⟨⟨e, he.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hidxOf_eq ⟨e, he.1⟩ i).mpr he.2⟩, rfl⟩

include S hadj in
private lemma sum_P_eq (wbar : G.edgeSet → ℝ) (cw : Finset V → ℝ)
    (hcw_eq : ∀ e : G.edgeSet, cw (edgeClass e.1) = wbar e)
    (L : List (Finset V)) (hL_nodup : L.Nodup)
    (hL_mem : ∀ C ∈ L, ∃ s ∈ S, C = pairedClass s)
    (hL_cover : ∀ s ∈ S, pairedClass s ∈ L)
    (steps : List V) (hsteps_S : ∀ s ∈ steps, s ∈ S)
    (hsteps_nodup : (steps.scanl (· * ·) (1 : V)).Nodup) :
    ∑ e : G.edgeSet, (if e.1 ∈ (walkOfSteps G S hadj 1 steps hsteps_S).edges then wbar e else 0) =
      ∑ i : Fin L.length, ((steps.countP (fun x => decide (x ∈ L[i]))) : ℝ) * cw L[i] := by
  let P : G.Walk 1 (1 * steps.prod) := walkOfSteps G S hadj 1 steps hsteps_S
  have hP_edges_nodup : P.edges.Nodup := by
    have hpath : P.IsPath := Walk.IsPath.mk' (by rw [walkOfSteps_support]; exact hsteps_nodup)
    exact hpath.edges_nodup
  have h1 : ∑ e : G.edgeSet, (if e.1 ∈ P.edges then wbar e else 0) =
      (P.edges.map (fun e => cw (edgeClass e))).sum := by
    rw [← Finset.sum_filter]
    have h2 : ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet => e.1 ∈ P.edges), wbar e =
        ∑ e ∈ P.edges.toFinset, cw (edgeClass e) := by
      refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_filter] at he
        exact List.mem_toFinset.mpr he.2
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro e he
        rw [List.mem_toFinset] at he
        have heG : e ∈ G.edgeSet := P.edges_subset_edgeSet he
        exact ⟨⟨e, heG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
      · intro e _
        exact (hcw_eq e).symm
    rw [h2, List.sum_toFinset _ hP_edges_nodup]
  have hmap : P.edges.map (fun e => cw (edgeClass e)) = (P.edges.map edgeClass).map cw := by
    rw [List.map_map]; rfl
  rw [h1, hmap, walkOfSteps_edges_map_edgeClass]
  exact list_sum_map_cw S L cw hL_nodup hL_mem hL_cover steps hsteps_S

include S hnorm hcomm hadj in
private lemma heavy_of_ordered_steps (hconn : G.Connected) (hcard2 : 2 ≤ Fintype.card V)
    (wbar : G.edgeSet → ℝ) (cw : Finset V → ℝ)
    (hcw_eq : ∀ e : G.edgeSet, cw (edgeClass e.1) = wbar e)
    (L : List (Finset V))
    (hL_nodup : L.Nodup)
    (hL_sorted : List.Pairwise (fun C₁ C₂ => cw C₂ ≤ cw C₁) L)
    (hL_mem : ∀ C ∈ L, ∃ s ∈ S, C = pairedClass s)
    (hL_cover : ∀ s ∈ S, pairedClass s ∈ L)
    (steps : List V)
    (hsteps_len : steps.length + 1 = Fintype.card V)
    (hsteps_S : ∀ s ∈ steps, s ∈ S)
    (hsteps_nodup : (steps.scanl (· * ·) (1 : V)).Nodup)
    (hsteps_cnt : ∀ (j : ℕ) (hj : j ≤ L.length),
      let N_j : Subgroup V := Subgroup.closure {x : V | ∃ i : Fin L.length, i.1 < j ∧ x ∈ L[i]}
      (steps.countP (fun x => decide (∃ i : Fin L.length, i.1 < j ∧ x ∈ L[i]))) *
        Fintype.card N_j = Fintype.card V * (Fintype.card N_j - 1)) :
    letI := Classical.decRel G.Adj
    ((Fintype.card V : ℝ) - 1) / (G.edgeFinset.card : ℝ) * (∑ e : G.edgeSet, wbar e) ≤
      ∑ e : G.edgeSet, if e.1 ∈ (walkOfSteps G S hadj 1 steps hsteps_S).edges then wbar e else 0 := by
  classical
  let S_fin : Finset V := Finset.univ.filter (· ∈ S)
  let P : G.Walk 1 (1 * steps.prod) := walkOfSteps G S hadj 1 steps hsteps_S
  have hP_ham : P.IsHamiltonian := walkOfSteps_isHamiltonian G S hadj steps hsteps_S hsteps_len hsteps_nodup
  have h2E : 2 * G.edgeFinset.card = Fintype.card V * S_fin.card :=
    two_mul_card_edges_all G S hadj
  have hS_pos : 0 < S_fin.card := by
    obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
    obtain ⟨p⟩ := hconn u v
    cases p with
    | nil => exact absurd rfl huv
    | @cons _ w _ h _ => exact Finset.card_pos.mpr ⟨u⁻¹ * w, by simp [S_fin, (hadj u w).mp h]⟩
  have hE_pos : 0 < G.edgeFinset.card := by
    have hVc : 0 < Fintype.card V := by omega
    nlinarith only [h2E, hS_pos, hVc]
  have h2EC : ∀ i : Fin L.length,
      2 * (G.edgeFinset.filter (fun e => edgeClass e = L[i])).card = Fintype.card V * L[i].card :=
    fun i => two_mul_card_edges_class G S hnorm hadj L[i] (hL_mem L[i] (List.getElem_mem i.2))
  have hsum_wbar : ∑ e : G.edgeSet, wbar e =
      ∑ i : Fin L.length, ((G.edgeFinset.filter (fun e => edgeClass e = L[i])).card : ℝ) * cw L[i] :=
    sum_wbar_eq G S hadj wbar cw hcw_eq L hL_nodup hL_cover
  have hsum_P : ∑ e : G.edgeSet, (if e.1 ∈ P.edges then wbar e else 0) =
      ∑ i : Fin L.length, ((steps.countP (fun x => decide (x ∈ L[i]))) : ℝ) * cw L[i] :=
    sum_P_eq G S hadj wbar cw hcw_eq L hL_nodup hL_mem hL_cover steps hsteps_S hsteps_nodup
  let m := L.length
  let E_pref (j : ℕ) : ℝ :=
    (steps.countP (fun x => decide (∃ i : Fin m, i.1 < j ∧ x ∈ L[i])) : ℝ)
  let S_pref (j : ℕ) : ℕ :=
    ∑ i : Fin m, if i.1 < j then L[i].card else 0
  let U_pref (j : ℕ) : ℝ :=
    ((Fintype.card V : ℝ) - 1) / (S_fin.card : ℝ) * (S_pref j : ℝ)
  have hL_disj : ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → Disjoint L[i₁] L[i₂] := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨s₁, _, hEq₁⟩ := hL_mem L[i₁] (List.getElem_mem i₁.2)
    obtain ⟨s₂, _, hEq₂⟩ := hL_mem L[i₂] (List.getElem_mem i₂.2)
    rw [hEq₁] at hx₁
    rw [hEq₂] at hx₂
    have hEq : L[i₁] = L[i₂] := by
      rw [hEq₁, hEq₂, ← pairedClass_eq_of_mem hx₁, pairedClass_eq_of_mem hx₂]
    exact hne (Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp hEq))
  have hSm : S_pref m = S_fin.card := by
    have hbi : (Finset.univ : Finset (Fin m)).biUnion (fun i => L[i]) = S_fin := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S_fin, Finset.mem_filter]
      constructor
      · rintro ⟨i, hxi⟩
        obtain ⟨s, hs, hEq⟩ := hL_mem L[i] (List.getElem_mem i.2)
        rw [hEq] at hxi
        exact pairedClass_subset_S G S hnorm hadj hs x hxi
      · intro hx
        obtain ⟨idx, hidx, hEq⟩ := List.mem_iff_getElem.mp (hL_cover x hx)
        exact ⟨⟨idx, hidx⟩, by show x ∈ L[idx]; rw [hEq]; exact mem_pairedClass_self x⟩
    rw [← hbi, Finset.card_biUnion (fun i _ j _ hne => hL_disj i j hne)]
    simp only [S_pref]
    refine Finset.sum_congr rfl fun i _ => if_pos i.2
  have hE0 : E_pref 0 = 0 := by simp [E_pref]
  have hU0 : U_pref 0 = 0 := by simp [U_pref, S_pref]
  have hEm : E_pref m = (Fintype.card V : ℝ) - 1 := by
    have hall : ∀ s ∈ steps, decide (∃ i : Fin m, i.1 < m ∧ s ∈ L[i]) = true := by
      intro s hs
      rw [decide_eq_true_eq]
      obtain ⟨idx, hidx, hEq⟩ := List.mem_iff_getElem.mp (hL_cover s (hsteps_S s hs))
      exact ⟨⟨idx, hidx⟩, hidx, by show s ∈ L[idx]; rw [hEq]; exact mem_pairedClass_self s⟩
    simp only [E_pref, List.countP_eq_length.mpr hall]
    have : (steps.length : ℝ) + 1 = (Fintype.card V : ℝ) := by exact_mod_cast hsteps_len
    linarith
  have hUm : U_pref m = (Fintype.card V : ℝ) - 1 := by
    simp only [U_pref, hSm]
    have hS_ne : (S_fin.card : ℝ) ≠ 0 := by exact_mod_cast hS_pos.ne'
    field_simp
  have hE_diff : ∀ i : Fin m,
      E_pref (i.1 + 1) - E_pref i.1 = (steps.countP (fun x => decide (x ∈ L[i])) : ℝ) := by
    intro i
    have hnat : steps.countP (fun x => decide (∃ k : Fin m, k.1 < i.1 + 1 ∧ x ∈ L[k])) =
        steps.countP (fun x => decide (∃ k : Fin m, k.1 < i.1 ∧ x ∈ L[k])) +
        steps.countP (fun x => decide (x ∈ L[i])) := by
      apply countP_disj_or steps
      · intro x h1 h2
        rw [decide_eq_true_eq] at h1 h2
        obtain ⟨k, hk, hxk⟩ := h1
        have hne : k ≠ i := fun h => by subst h; omega
        exact Finset.disjoint_left.mp (hL_disj k i hne) hxk h2
      · intro x
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨k, hk, hxk⟩
          by_cases hki : k.1 = i.1
          · right; have : k = i := Fin.ext hki; subst this; exact hxk
          · left; exact ⟨k, by omega, hxk⟩
        · rintro (⟨k, hk, hxk⟩ | hxi)
          · exact ⟨k, Nat.lt_succ_of_lt hk, hxk⟩
          · exact ⟨i, Nat.lt_succ_self i.1, hxi⟩
    simp only [E_pref, hnat, Nat.cast_add]; ring
  have hU_diff : ∀ i : Fin m,
      U_pref (i.1 + 1) - U_pref i.1 =
        ((Fintype.card V : ℝ) - 1) / (G.edgeFinset.card : ℝ) *
          ((G.edgeFinset.filter (fun e => edgeClass e = L[i])).card : ℝ) := by
    intro i
    have hS_diff : S_pref (i.1 + 1) = S_pref i.1 + L[i].card := by
      have hite : L[i].card = ∑ k : Fin m, if k = i then L[k].card else 0 := by
        rw [Finset.sum_ite_eq']; simp
      simp only [S_pref]
      conv_rhs => rw [hite]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hki : k = i
      · subst hki; simp
      · have hne : k.1 ≠ i.1 := fun h => hki (Fin.ext h)
        by_cases hlt : k.1 < i.1
        · simp [hki, hlt, Nat.lt_succ_of_lt hlt]
        · have : ¬ k.1 < i.1 + 1 := by omega
          simp [hki, hlt, this]
    have hratio : (L[i].card : ℝ) / (S_fin.card : ℝ) =
        ((G.edgeFinset.filter (fun e => edgeClass e = L[i])).card : ℝ) / (G.edgeFinset.card : ℝ) := by
      have h1 : (2 : ℝ) * (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (S_fin.card : ℝ) := by
        exact_mod_cast h2E
      have h2 : (2 : ℝ) * ((G.edgeFinset.filter (fun e => edgeClass e = L[i])).card : ℝ) =
          (Fintype.card V : ℝ) * (L[i].card : ℝ) := by
        exact_mod_cast h2EC i
      have hS_ne : (S_fin.card : ℝ) ≠ 0 := by exact_mod_cast hS_pos.ne'
      have hE_ne : (G.edgeFinset.card : ℝ) ≠ 0 := by exact_mod_cast hE_pos.ne'
      have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
      rw [div_eq_div_iff hS_ne hE_ne]
      nlinarith only [h1, h2, hV_pos]
    simp only [U_pref, hS_diff, Nat.cast_add]
    calc ((Fintype.card V : ℝ) - 1) / (S_fin.card : ℝ) * ((S_pref i.1 : ℝ) + (L[i].card : ℝ)) -
          ((Fintype.card V : ℝ) - 1) / (S_fin.card : ℝ) * (S_pref i.1 : ℝ)
        = ((Fintype.card V : ℝ) - 1) * ((L[i].card : ℝ) / (S_fin.card : ℝ)) := by ring
      _ = ((Fintype.card V : ℝ) - 1) *
            (((G.edgeFinset.filter (fun e => edgeClass e = L[i])).card : ℝ) / (G.edgeFinset.card : ℝ)) := by
          rw [hratio]
      _ = ((Fintype.card V : ℝ) - 1) / (G.edgeFinset.card : ℝ) *
            ((G.edgeFinset.filter (fun e => edgeClass e = L[i])).card : ℝ) := by ring
  have hprefix_le : ∀ j ≤ m, U_pref j ≤ E_pref j := fun j hj =>
    prefix_ineq G S hnorm hadj hconn L hL_mem hL_disj steps hsteps_cnt j hj
  rw [hsum_wbar, hsum_P, Finset.mul_sum]
  have hL_anti : ∀ i j : Fin m, i.1 ≤ j.1 → cw L[j] ≤ cw L[i] := by
    intro i j hij
    rcases eq_or_lt_of_le hij with h | h
    · have : i = j := Fin.ext h; subst this; exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hL_sorted) i.1 j.1 i.2 j.2 h
  have hrew_lhs : ∑ i : Fin m, ((Fintype.card V : ℝ) - 1) / (G.edgeFinset.card : ℝ) *
      (((G.edgeFinset.filter (fun e => edgeClass e = L[i])).card : ℝ) * cw L[i]) =
      ∑ i : Fin m, (U_pref (i.1 + 1) - U_pref i.1) * cw L[i] := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hU_diff i]; ring
  have hrew_rhs : ∑ i : Fin m, ((steps.countP (fun x => decide (x ∈ L[i]))) : ℝ) * cw L[i] =
      ∑ i : Fin m, (E_pref (i.1 + 1) - E_pref i.1) * cw L[i] := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hE_diff i]
  rw [hrew_lhs, hrew_rhs, ← sub_nonneg, ← Finset.sum_sub_distrib]
  have hsum_eq : ∑ i : Fin m,
      ((E_pref (i.1 + 1) - E_pref i.1) * cw L[i] - (U_pref (i.1 + 1) - U_pref i.1) * cw L[i]) =
      ∑ i : Fin m, ((E_pref (i.1 + 1) - U_pref (i.1 + 1)) - (E_pref i.1 - U_pref i.1)) * cw L[i] :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hsum_eq]
  exact summation_by_parts_nonneg m (fun i => cw L[i]) (fun j => E_pref j - U_pref j)
    hL_anti (fun j hj => sub_nonneg.mpr (hprefix_le j hj))
    (by rw [hE0, hU0, sub_self])
    (by rw [hEm, hUm, sub_self])

include S hnorm hcomm hadj in
private lemma exists_heavy_ham_path (hconn : G.Connected) (hcard2 : 2 ≤ Fintype.card V)
    (w : G.edgeSet → ℝ) :
    letI := Classical.decRel G.Adj
    ∃ (a b : V) (P : G.Walk a b), P.IsHamiltonian ∧
      ((Fintype.card V : ℝ) - 1) / (G.edgeFinset.card : ℝ) *
        (∑ e : G.edgeSet, w e) ≤
        ∑ e : G.edgeSet, if e.1 ∈ P.edges then w e else 0 := by
  classical
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  -- Averaged weight over `V × V`
  let mapEdge (g h : V) (e : G.edgeSet) : G.edgeSet :=
    ⟨Sym2.map (cayleyAut G S hnorm hadj g h) e.1, by
      rcases e with ⟨e, he⟩
      refine Sym2.ind (fun u v => ?_) e he
      intro huv
      exact (cayleyAut G S hnorm hadj g h).map_rel_iff.mpr huv⟩
  let wbar (e : G.edgeSet) : ℝ :=
    (∑ p : V × V, w (mapEdge p.1 p.2 e)) / ((Fintype.card V : ℝ) ^ 2)
  -- `wbar` is invariant under `cayleyAut`
  have hwbar_inv : ∀ g₀ h₀ e, wbar (mapEdge g₀ h₀ e) = wbar e := by
    intro g₀ h₀ e
    simp only [wbar]
    congr 1
    let σ : V × V ≃ V × V :=
      { toFun := fun p => (p.1 * (p.2 * g₀ * p.2⁻¹), p.2 * h₀)
        invFun := fun q => (q.1 * ((q.2 * h₀⁻¹) * g₀⁻¹ * (q.2 * h₀⁻¹)⁻¹), q.2 * h₀⁻¹)
        left_inv := fun ⟨g, h⟩ => Prod.ext (by group) (by group)
        right_inv := fun ⟨g, h⟩ => Prod.ext (by group) (by group) }
    conv_rhs => rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun ⟨g, h⟩ _ => ?_
    congr 1
    apply Subtype.ext
    change Sym2.map (cayleyAut G S hnorm hadj g h) (Sym2.map (cayleyAut G S hnorm hadj g₀ h₀) e.1) =
      Sym2.map (cayleyAut G S hnorm hadj (g * (h * g₀ * h⁻¹)) (h * h₀)) e.1
    rw [Sym2.map_map]
    congr 1
    ext x
    exact cayleyAut_comp G S hnorm hadj g h g₀ h₀ x
  -- `wbar` is constant on each paired conjugacy class
  have hwbar_const : ∀ e₁ e₂ : G.edgeSet, edgeClass e₁.1 = edgeClass e₂.1 → wbar e₁ = wbar e₂ := by
    intro e₁ e₂ hcls
    obtain ⟨g, h, hgh⟩ := transitive_on_edgeClass G S hnorm hadj e₁.2 e₂.2 hcls
    have hme : mapEdge g h e₁ = e₂ := Subtype.ext hgh
    rw [← hme, hwbar_inv]
  -- `∑ wbar = ∑ w`
  have hwbar_sum : ∑ e : G.edgeSet, wbar e = ∑ e : G.edgeSet, w e := by
    simp only [wbar, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have hinner : ∀ p : V × V, ∑ e : G.edgeSet, w (mapEdge p.1 p.2 e) = ∑ e : G.edgeSet, w e := by
      intro ⟨g, h⟩
      let τ : G.edgeSet ≃ G.edgeSet :=
        { toFun := mapEdge g h
          invFun := mapEdge (h⁻¹ * g⁻¹ * h) h⁻¹
          left_inv := fun e => Subtype.ext <| by
            change Sym2.map _ (Sym2.map _ e.1) = e.1
            rw [Sym2.map_map]
            have : (cayleyAut G S hnorm hadj (h⁻¹ * g⁻¹ * h) h⁻¹ ∘ cayleyAut G S hnorm hadj g h) = id := by
              ext x; simp [cayleyAut]; group
            rw [this, Sym2.map_id]; rfl
          right_inv := fun e => Subtype.ext <| by
            change Sym2.map _ (Sym2.map _ e.1) = e.1
            rw [Sym2.map_map]
            have : (cayleyAut G S hnorm hadj g h ∘ cayleyAut G S hnorm hadj (h⁻¹ * g⁻¹ * h) h⁻¹) = id := by
              ext x; simp [cayleyAut]; group
            rw [this, Sym2.map_id]; rfl }
      exact Equiv.sum_comp τ w
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, ← sq]
    field_simp
  -- Paired conjugacy classes of S
  let S_fin : Finset V := Finset.univ.filter (· ∈ S)
  let classes : Finset (Finset V) := S_fin.image pairedClass
  -- Class weight function
  let cw (C : Finset V) : ℝ :=
    if h : ∃ e : G.edgeSet, edgeClass e.1 = C then wbar h.choose else 0
  have hcw_eq : ∀ e : G.edgeSet, cw (edgeClass e.1) = wbar e := by
    intro e
    have hex : ∃ e' : G.edgeSet, edgeClass e'.1 = edgeClass e.1 := ⟨e, rfl⟩
    simp only [cw, dif_pos hex]
    exact hwbar_const hex.choose e hex.choose_spec
  -- Sort `classes` by decreasing `cw`
  let L : List (Finset V) := classes.toList.mergeSort (fun C₁ C₂ => decide (cw C₂ ≤ cw C₁))
  have hL_perm : L.Perm classes.toList := List.mergeSort_perm _ _
  have hL_nodup : L.Nodup := hL_perm.nodup_iff.mpr (Finset.nodup_toList classes)
  have hL_mem_iff : ∀ C, C ∈ L ↔ C ∈ classes := fun C => by
    rw [hL_perm.mem_iff, Finset.mem_toList]
  have hL_sorted : List.Pairwise (fun C₁ C₂ => cw C₂ ≤ cw C₁) L := by
    have hp := List.pairwise_mergeSort
      (le := fun C₁ C₂ => decide (cw C₂ ≤ cw C₁))
      (fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢; exact hbc.trans hab)
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total (cw b) (cw a))
      classes.toList
    exact hp.imp (fun h => by simpa using h)
  have hL_mem : ∀ C ∈ L, ∃ s ∈ S, C = pairedClass s := by
    intro C hC
    rw [hL_mem_iff] at hC
    simp only [classes, S_fin, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hC
    obtain ⟨s, hs, rfl⟩ := hC
    exact ⟨s, hs, rfl⟩
  have hL_cover : ∀ s ∈ S, pairedClass s ∈ L := by
    intro s hs
    rw [hL_mem_iff]
    exact Finset.mem_image_of_mem pairedClass (by simp [S_fin, hs])
  -- Apply subgroup-ordered Hamiltonian path construction!
  obtain ⟨steps, hsteps_len, hsteps_S, hsteps_nodup, hsteps_cnt⟩ :=
    subgroup_ordered_ham_steps G S hnorm hcomm hadj hconn L hL_nodup hL_mem hL_cover
  let P : G.Walk 1 (1 * steps.prod) := walkOfSteps G S hadj 1 steps hsteps_S
  have hP_ham : P.IsHamiltonian := walkOfSteps_isHamiltonian G S hadj steps hsteps_S hsteps_len hsteps_nodup
  -- Show `∑ e ∈ P.edges, wbar e ≥ target` via summation by parts!
  have hP_heavy : ((Fintype.card V : ℝ) - 1) / (G.edgeFinset.card : ℝ) * (∑ e : G.edgeSet, wbar e) ≤
      ∑ e : G.edgeSet, if e.1 ∈ P.edges then wbar e else 0 :=
    heavy_of_ordered_steps G S hnorm hcomm hadj hconn hcard2 wbar cw hcw_eq L hL_nodup hL_sorted
      hL_mem hL_cover steps hsteps_len hsteps_S hsteps_nodup hsteps_cnt
  -- By averaging, some translate `P.map (cayleyAut g h)` achieves the same bound for `w`!
  have havg : ∑ e : G.edgeSet, (if e.1 ∈ P.edges then wbar e else 0) =
      (∑ p : V × V, ∑ e : G.edgeSet,
        if e.1 ∈ (P.map (cayleyAut G S hnorm hadj p.1 p.2).toHom).edges then w e else 0) /
        ((Fintype.card V : ℝ) ^ 2) := by
    have hinner : ∀ p : V × V,
        ∑ e : G.edgeSet, (if e.1 ∈ (P.map (cayleyAut G S hnorm hadj p.1 p.2).toHom).edges then w e else 0) =
        ∑ e : G.edgeSet, (if e.1 ∈ P.edges then w (mapEdge p.1 p.2 e) else 0) := by
      intro ⟨g, h⟩
      let φ := cayleyAut G S hnorm hadj g h
      let τ : G.edgeSet ≃ G.edgeSet :=
        { toFun := mapEdge g h
          invFun := mapEdge (h⁻¹ * g⁻¹ * h) h⁻¹
          left_inv := fun e => Subtype.ext <| by
            change Sym2.map _ (Sym2.map _ e.1) = e.1
            rw [Sym2.map_map]
            have : (cayleyAut G S hnorm hadj (h⁻¹ * g⁻¹ * h) h⁻¹ ∘ φ) = id := by
              ext x; simp [φ, cayleyAut]; group
            rw [this, Sym2.map_id]; rfl
          right_inv := fun e => Subtype.ext <| by
            change Sym2.map _ (Sym2.map _ e.1) = e.1
            rw [Sym2.map_map]
            have : (φ ∘ cayleyAut G S hnorm hadj (h⁻¹ * g⁻¹ * h) h⁻¹) = id := by
              ext x; simp [φ, cayleyAut]; group
            rw [this, Sym2.map_id]; rfl }
      rw [← Equiv.sum_comp τ]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hmem_iff : (τ e).1 ∈ (P.map φ.toHom).edges ↔ e.1 ∈ P.edges := by
        rw [Walk.edges_map]
        change Sym2.map φ e.1 ∈ P.edges.map (Sym2.map φ) ↔ e.1 ∈ P.edges
        exact List.mem_map_of_injective (Sym2.map.injective φ.injective)
      by_cases he : e.1 ∈ P.edges
      · rw [if_pos (hmem_iff.mpr he), if_pos he]; rfl
      · rw [if_neg (mt hmem_iff.mp he), if_neg he]
    simp_rw [hinner]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs with he
    · rfl
    · simp
  rw [hwbar_sum, havg] at hP_heavy
  -- By pigeonhole, some `p : V × V` satisfies the inequality
  have hsum_le : ∑ _p : V × V, (((Fintype.card V : ℝ) - 1) / (G.edgeFinset.card : ℝ) * (∑ e : G.edgeSet, w e)) ≤
      ∑ p : V × V, ∑ e : G.edgeSet,
        if e.1 ∈ (P.map (cayleyAut G S hnorm hadj p.1 p.2).toHom).edges then w e else 0 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, ← sq]
    rw [le_div_iff₀ (by positivity)] at hP_heavy
    linarith
  obtain ⟨⟨g, h⟩, _, hgh⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum_le
  let φ := cayleyAut G S hnorm hadj g h
  refine ⟨φ 1, φ (1 * steps.prod), P.map φ.toHom, ?_, hgh⟩
  intro v
  rw [Walk.support_map]
  have hbij : Function.Bijective φ := φ.bijective
  have : (P.support.map φ).count v = P.support.count (φ.symm v) := by
    have h1 : v = φ (φ.symm v) := (φ.apply_symm_apply v).symm
    conv_lhs => rw [h1]
    exact List.count_map_of_injective P.support φ φ.injective (φ.symm v)
  change (P.support.map φ).count v = 1
  rw [this]
  exact hP_ham (φ.symm v)

end CayleySetup

/-! ### Section 6: Convex hull separation and rational fair mixture -/

/-- If a rational vector `u` lies in the real convex hull of a finite set of rational vectors `X`,
then `u` lies in the rational convex hull of `X`. -/
private lemma mem_convexHull_rat_of_real {E : Type*} [Fintype E] [DecidableEq E]
    (X : Finset (E → ℚ)) (u : E → ℚ)
    (hu : (fun e => (u e : ℝ)) ∈ convexHull ℝ ((fun x : E → ℚ => fun e => (x e : ℝ)) '' (X : Set (E → ℚ)))) :
    ∃ (T : Finset (E → ℚ)) (v : T → ℚ),
      T ⊆ X ∧ (∀ x, 0 ≤ v x) ∧ (∑ x : T, v x = 1) ∧
      ∀ e : E, ∑ x : T, v x * x.1 e = u e := by
  classical
  let toR : (E → ℚ) → (E → ℝ) := fun x e => (x e : ℝ)
  have htoR_inj : Function.Injective toR := by
    intro x y h
    ext e
    exact Rat.cast_injective (congrFun h e)
  -- Carathéodory: find affinely independent finite subset `T_R ⊆ toR '' X`
  rw [convexHull_eq_union] at hu
  simp only [Set.mem_iUnion] at hu
  obtain ⟨T_R, hTR_sub, hTR_ind, hu_TR⟩ := hu
  -- Pull back `T_R` to `T ⊆ X`
  let T : Finset (E → ℚ) := X.filter (fun x => toR x ∈ T_R)
  have hT_sub : T ⊆ X := Finset.filter_subset _ _
  have hT_img : T.image toR = T_R := by
    ext y
    simp only [Finset.mem_image, T, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
    · intro hy
      obtain ⟨x, hxX, rfl⟩ := hTR_sub hy
      exact ⟨x, ⟨hxX, hy⟩, rfl⟩
  -- Express `toR u` as a convex combination of `T` over `ℝ`
  rw [← hT_img, Finset.convexHull_eq] at hu_TR
  simp only [Set.mem_setOf_eq] at hu_TR
  obtain ⟨w_R, hw_nn, hw_sum, hw_eq⟩ := hu_TR
  let c : T → ℝ := fun x => w_R (toR x.1)
  have hc_nn : ∀ x : T, 0 ≤ c x := fun x => hw_nn (toR x.1) (Finset.mem_image_of_mem toR x.2)
  have hc_sum : ∑ x : T, c x = 1 := by
    have := Finset.sum_image (f := w_R) (s := T) (g := toR) (fun _ _ _ _ h => htoR_inj h)
    rw [this, ← Finset.sum_coe_sort T (fun x => w_R (toR x))] at hw_sum
    exact hw_sum
  have hc_eq : ∑ x : T, c x • toR x.1 = toR u := by
    rw [Finset.centerMass_eq_of_sum_1 _ id hw_sum] at hw_eq
    have := Finset.sum_image (f := fun y => w_R y • y) (s := T) (g := toR) (fun _ _ _ _ h => htoR_inj h)
    simp only [id_eq] at hw_eq
    rw [this, ← Finset.sum_coe_sort T (fun x => w_R (toR x) • toR x)] at hw_eq
    exact hw_eq
  -- Define rational linear map `L : (T → ℚ) →ₗ[ℚ] (ℚ × (E → ℚ))`
  let L : (T → ℚ) →ₗ[ℚ] (ℚ × (E → ℚ)) :=
    { toFun := fun v => (∑ x : T, v x, fun e => ∑ x : T, v x * x.1 e)
      map_add' := fun v₁ v₂ => Prod.ext (by simp [Finset.sum_add_distrib])
        (funext fun e => by simp [add_mul, Finset.sum_add_distrib])
      map_smul' := fun q v => Prod.ext (by simp [Finset.mul_sum])
        (funext fun e => by simp [Finset.mul_sum, mul_assoc]) }
  -- Show `(1, u) ∈ LinearMap.range L`
  have hmem_range : ((1 : ℚ), u) ∈ LinearMap.range L := by
    by_contra hnot
    obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_notMem hnot
    -- Extend `φ` to `ℝ` via coordinates
    let φR : ℝ × (E → ℝ) → ℝ := fun p =>
      (φ (1, 0) : ℝ) * p.1 + ∑ e : E, (φ (0, Pi.single e 1) : ℝ) * p.2 e
    have hφR_rat : ∀ (r : ℚ) (y : E → ℚ), φR ((r : ℝ), toR y) = (φ (r, y) : ℝ) := by
      intro r y
      have hdecomp : (r, y) = r • ((1 : ℚ), (0 : E → ℚ)) + ∑ e : E, y e • ((0 : ℚ), Pi.single e (1 : ℚ)) := by
        apply Prod.ext
        · simp [Prod.fst_sum]
        · ext e
          simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hdecomp]
      rw [map_add, map_smul, map_sum]
      simp only [smul_eq_mul, map_smul, Rat.cast_add, Rat.cast_mul, Rat.cast_sum, φR, toR]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun e _ => by ring
    have hφR_zero_T : ∀ x : T, φR (1, toR x.1) = 0 := by
      intro x
      have h1 : L (Pi.single x 1) = (1, x.1) := by
        apply Prod.ext
        · simp [L, Pi.single_apply]
        · ext e; simp [L, Pi.single_apply]
      have h2 : φ (1, x.1) = 0 := by
        rw [← h1]
        exact LinearMap.mem_ker.mp (hφ_ker ⟨Pi.single x 1, rfl⟩)
      rw [show (1 : ℝ) = ((1 : ℚ) : ℝ) by norm_num, hφR_rat 1 x.1, h2, Rat.cast_zero]
    have hφR_u : φR (1, toR u) = 0 := by
      have hlin : φR (1, toR u) = ∑ x : T, c x * φR (1, toR x.1) := by
        have h1 : (φ (1, 0) : ℝ) * 1 = ∑ x : T, c x * ((φ (1, 0) : ℝ) * 1) := by
          rw [← Finset.sum_mul, hc_sum, one_mul]
        have h2 : ∑ e : E, (φ (0, Pi.single e 1) : ℝ) * toR u e =
            ∑ x : T, c x * ∑ e : E, (φ (0, Pi.single e 1) : ℝ) * toR x.1 e := by
          have hu_e : ∀ e : E, toR u e = ∑ x : T, c x * toR x.1 e := fun e => by
            have := congrFun hc_eq e
            simpa [Finset.sum_apply] using this.symm
          simp_rw [hu_e, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          refine Finset.sum_congr rfl fun e _ => by ring
        simp only [φR]
        conv_lhs => rw [h1, h2]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hlin]
      exact Finset.sum_eq_zero fun x _ => by rw [hφR_zero_T x, mul_zero]
    rw [show (1 : ℝ) = ((1 : ℚ) : ℝ) by norm_num, hφR_rat 1 u] at hφR_u
    exact hφ_ne (Rat.cast_eq_zero.mp hφR_u)
  obtain ⟨v, hv_eq⟩ := hmem_range
  have hv_sum : ∑ x : T, v x = 1 := congrArg Prod.fst hv_eq
  have hv_vec : ∀ e : E, ∑ x : T, v x * x.1 e = u e := fun e => congrFun (congrArg Prod.snd hv_eq) e
  -- By affine independence of `T_R`, `(v x : ℝ) = c x ≥ 0`
  have hv_eq_c : ∀ x : T, (v x : ℝ) = c x := by
    let emb : T ↪ T_R :=
      ⟨fun x => ⟨toR x.1, hT_img ▸ Finset.mem_image_of_mem toR x.2⟩,
       fun x y h => Subtype.ext (htoR_inj (congrArg Subtype.val h))⟩
    have hind_T : AffineIndependent ℝ (fun x : T => toR x.1) :=
      hTR_ind.comp_embedding emb
    have hdiff_sum : ∑ x ∈ (Finset.univ : Finset T), ((v x : ℝ) - c x) = 0 := by
      rw [Finset.sum_sub_distrib, hc_sum]
      have : ∑ x : T, (v x : ℝ) = ((∑ x : T, v x : ℚ) : ℝ) := by push_cast; rfl
      rw [this, hv_sum, Rat.cast_one, sub_self]
    have hdiff_vec : Finset.univ.weightedVSub (fun x : T => toR x.1) (fun x => (v x : ℝ) - c x) = 0 := by
      rw [Finset.weightedVSub_eq_linear_combination Finset.univ hdiff_sum]
      ext e
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
        Finset.sum_sub_distrib]
      have h1 : ∑ x : T, (v x : ℝ) * toR x.1 e = toR u e := by
        have := congrArg (Rat.cast (K := ℝ)) (hv_vec e)
        simpa [toR] using this
      have h2 : ∑ x : T, c x * toR x.1 e = toR u e := by
        have := congrFun hc_eq e
        simpa [Finset.sum_apply] using this
      linarith
    have hzero := hind_T Finset.univ (fun x => (v x : ℝ) - c x) hdiff_sum hdiff_vec
    intro x
    have := hzero x (Finset.mem_univ x)
    linarith
  refine ⟨T, v, hT_sub, fun x => ?_, hv_sum, hv_vec⟩
  have : (0 : ℝ) ≤ (v x : ℝ) := by rw [hv_eq_c x]; exact hc_nn x
  exact_mod_cast this

theorem fair_traversal_normal_comm : OMA.R_gillibert_fair_traversal_R1_H2_R2.H1 := by
  intro V _ _ G hconn hcard2 hgrp
  classical
  obtain ⟨hG_inst, S, hnorm, hcomm, hadj⟩ := hgrp
  letI : Group V := hG_inst
  let E := G.edgeSet
  have hE_card : Fintype.card E = G.edgeFinset.card :=
    Fintype.card_of_subtype G.edgeFinset (fun _ => mem_edgeFinset)
  have hE_pos : 0 < Fintype.card E := by
    rw [hE_card]
    obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
    obtain ⟨p⟩ := hconn u v
    cases p with
    | nil => exact absurd rfl huv
    | cons h _ => exact Finset.card_pos.mpr ⟨s(u, _), mem_edgeFinset.mpr h⟩
  -- Finite set `X` of edge-indicator vectors of Hamiltonian paths
  let isHamVec (x : E → ℚ) : Prop :=
    ∃ (a b : V) (P : G.Walk a b), P.IsHamiltonian ∧
      ∀ e : E, x e = if e.1 ∈ P.edges then 1 else 0
  have hX_fin : {x : E → ℚ | isHamVec x}.Finite := by
    apply Set.Finite.subset (s := Set.pi Set.univ (fun _ : E => ({0, 1} : Set ℚ)))
    · exact Set.Finite.pi fun _ => Set.toFinite _
    · intro x ⟨a, b, P, _, hx⟩ e _
      rw [hx e]; split_ifs <;> simp
  let X : Finset (E → ℚ) := hX_fin.toFinset
  have hX_mem : ∀ x, x ∈ X ↔ isHamVec x := fun x => Set.Finite.mem_toFinset hX_fin
  let u : E → ℚ := fun _ => ((Fintype.card V : ℚ) - 1) / (Fintype.card E : ℚ)
  let toR : (E → ℚ) → (E → ℝ) := fun x e => (x e : ℝ)
  -- Show `toR u ∈ convexHull ℝ (toR '' X)` by Hahn-Banach + `exists_heavy_ham_path`
  have hu_mem : toR u ∈ convexHull ℝ (toR '' (X : Set (E → ℚ))) := by
    by_contra hnot
    have hcomp : IsCompact (convexHull ℝ (toR '' (X : Set (E → ℚ)))) :=
      (Set.Finite.image toR X.finite_toSet).isCompact_convexHull ℝ
    obtain ⟨f, t, hft, hfb⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hcomp.isClosed hnot
    let w : E → ℝ := fun e => -f (Pi.single e 1)
    have hf_eq : ∀ y : E → ℝ, -f y = ∑ e : E, w e * y e := by
      intro y
      have hy : y = ∑ e : E, y e • Pi.single e (1 : ℝ) := by
        ext e; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_smul, smul_eq_mul]; simp [w]; ring
    obtain ⟨a, b, P, hP_ham, hP_heavy⟩ := exists_heavy_ham_path G S hnorm hcomm hadj hconn hcard2 w
    let xP : E → ℚ := fun e => if e.1 ∈ P.edges then 1 else 0
    have hxP_mem : xP ∈ X := (hX_mem xP).mpr ⟨a, b, P, hP_ham, fun _ => rfl⟩
    have hstrict : f (toR u) < f (toR xP) :=
      hft.trans (hfb (toR xP) (subset_convexHull ℝ _ ⟨xP, hxP_mem, rfl⟩))
    have hstrict' : -f (toR xP) < -f (toR u) := by linarith
    rw [hf_eq (toR xP), hf_eq (toR u)] at hstrict'
    have hlhs : ∑ e : E, w e * toR xP e = ∑ e : E, if e.1 ∈ P.edges then w e else 0 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      simp [toR, xP]; split_ifs <;> ring
    have hrhs : ∑ e : E, w e * toR u e =
        ((Fintype.card V : ℝ) - 1) / (G.edgeFinset.card : ℝ) * ∑ e : E, w e := by
      simp only [toR, u, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, Rat.cast_one, hE_card]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
    linarith
  -- Rationalize via `mem_convexHull_rat_of_real`
  obtain ⟨T, v, hT_sub, hv_nn, hv_sum, hv_vec⟩ := mem_convexHull_rat_of_real X u hu_mem
  -- Clear denominators!
  let D₀ : ℕ := ∏ x : T, (v x).den
  have hD₀_pos : 0 < D₀ := Finset.prod_pos fun x _ => (v x).pos
  let D : ℕ := D₀ * Fintype.card E
  have hD_pos : 0 < D := Nat.mul_pos hD₀_pos hE_pos
  have hv_int : ∀ x : T, ∃ m : ℕ, (m : ℚ) = (D : ℚ) * v x := by
    intro x
    have hdvd : (v x).den ∣ D := dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ x)) _
    obtain ⟨q, hq⟩ := hdvd
    have hnum_nn : 0 ≤ (v x).num := Rat.num_nonneg.mpr (hv_nn x)
    refine ⟨q * (v x).num.toNat, ?_⟩
    have hrat : v x = ((v x).num : ℚ) / ((v x).den : ℚ) := (Rat.num_div_den (v x)).symm
    have htoNat : ((v x).num.toNat : ℚ) = ((v x).num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum_nn
    have hmul : ((v x).den : ℚ) * v x = ((v x).num : ℚ) := by
      rw [mul_comm]
      exact Rat.mul_den_eq_num (v x)
    rw [hq, Nat.cast_mul, Nat.cast_mul, htoNat]
    calc ((q : ℚ) * ((v x).num : ℚ)) = (q : ℚ) * (((v x).den : ℚ) * v x) := by rw [hmul]
      _ = ((v x).den : ℚ) * (q : ℚ) * v x := by ring
  let m (x : T) : ℕ := (hv_int x).choose
  have hm_eq : ∀ x : T, (m x : ℚ) = (D : ℚ) * v x := fun x => (hv_int x).choose_spec
  have hm_sum : ∑ x : T, m x = D := by
    have hq : ((∑ x : T, m x : ℕ) : ℚ) = (D : ℚ) := by
      rw [Nat.cast_sum]
      simp_rw [hm_eq]
      rw [← Finset.mul_sum, hv_sum, mul_one]
    exact_mod_cast hq
  let k : ℕ := D₀ * (Fintype.card V - 1)
  have hk_pos : 0 < k := Nat.mul_pos hD₀_pos (by omega)
  -- Pick a Hamiltonian path for each `x : T`
  let pathData (x : T) : Σ (p : V × V), {P : G.Walk p.1 p.2 // P.IsHamiltonian ∧ ∀ e : E, x.1 e = if e.1 ∈ P.edges then 1 else 0} :=
    have hx : isHamVec x.1 := (hX_mem x.1).mp (hT_sub x.2)
    ⟨(hx.choose, hx.choose_spec.choose),
     ⟨hx.choose_spec.choose_spec.choose, hx.choose_spec.choose_spec.choose_spec⟩⟩
  -- Build a list of `D` Hamiltonian paths by repeating `pathData x` `m x` times
  let pathList : List T := T.attach.toList.flatMap (fun x => List.replicate (m x) x)
  have hpathList_len : pathList.length = D := by
    simp only [pathList, List.length_flatMap, List.length_replicate]
    rw [← hm_sum, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  let idx (i : Fin D) : T := pathList[i.1]'(by omega)
  refine ⟨D, k, hD_pos, hk_pos,
    fun i => (pathData (idx i)).1.1,
    fun i => (pathData (idx i)).1.2,
    fun i => (pathData (idx i)).2.1,
    fun i => (pathData (idx i)).2.2.1,
    ?_⟩
  intro e he
  let e' : E := ⟨e, he⟩
  have hcount : (Finset.univ.filter fun i : Fin D => e ∈ (pathData (idx i)).2.1.edges).card =
      ∑ x : T, if e ∈ (pathData x).2.1.edges then m x else 0 := by
    have h1 : (Finset.univ.filter fun i : Fin D => e ∈ (pathData (idx i)).2.1.edges).card =
        pathList.countP (fun x => decide (e ∈ (pathData x).2.1.edges)) := by
      rw [Finset.card_filter]
      let P : T → Bool := fun x => decide (e ∈ (pathData x).2.1.edges)
      have hsum_eq : ∑ i : Fin D, (if e ∈ (pathData (idx i)).2.1.edges then 1 else 0) =
          ∑ i : Fin pathList.length, if P pathList[i] = true then 1 else 0 := by
        refine Fintype.sum_equiv (finCongr hpathList_len.symm) _ _ (fun i => ?_)
        simp [P, idx]
      rw [hsum_eq]
      suffices ∀ pl : List T, (∑ i : Fin pl.length, if P pl[i] = true then 1 else 0) = pl.countP P by
        exact this pathList
      intro pl
      induction pl with
      | nil => simp
      | cons y ys ih =>
        change (∑ i : Fin (ys.length + 1), if P (y :: ys)[i.1] = true then 1 else 0) =
          (y :: ys).countP P
        rw [Fin.sum_univ_succ, List.countP_cons, ← ih]
        simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
        exact add_comm _ _
    rw [h1]
    simp only [pathList, List.countP_flatMap]
    have hsum_list : ∀ (f : T → ℕ), (T.attach.toList.map f).sum = ∑ x : T, f x := fun f => by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    rw [hsum_list]
    refine Finset.sum_congr rfl fun x _ => ?_
    change (List.replicate (m x) x).countP (fun y => decide (e ∈ (pathData y).2.1.edges)) =
      if e ∈ (pathData x).2.1.edges then m x else 0
    by_cases hx : e ∈ (pathData x).2.1.edges
    · rw [if_pos hx, List.countP_eq_length.mpr (fun y hy => by
        rw [List.eq_of_mem_replicate hy]; exact decide_eq_true hx), List.length_replicate]
    · rw [if_neg hx, List.countP_eq_zero.mpr (fun y hy => by
        rw [List.eq_of_mem_replicate hy]; simp [hx])]
  rw [hcount]
  have hq : ((∑ x : T, if e ∈ (pathData x).2.1.edges then m x else 0 : ℕ) : ℚ) = (k : ℚ) := by
    rw [Nat.cast_sum]
    have hterm : ∀ x : T, ((if e ∈ (pathData x).2.1.edges then m x else 0 : ℕ) : ℚ) =
        (D : ℚ) * (v x * x.1 e') := by
      intro x
      have hx := (pathData x).2.2.2 e'
      rw [hx, ← mul_assoc, ← hm_eq x]
      change ((if e ∈ (pathData x).2.1.edges then m x else 0 : ℕ) : ℚ) =
        (m x : ℚ) * if e ∈ (pathData x).2.1.edges then 1 else 0
      split_ifs <;> simp
    simp_rw [hterm, ← Finset.mul_sum, hv_vec e']
    simp only [u, D, k, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
    have hE_ne : (Fintype.card E : ℚ) ≠ 0 := by exact_mod_cast hE_pos.ne'
    field_simp
  exact_mod_cast hq

end GillibertFairTraversalH1

theorem OMA.solution : OMA.R_gillibert_fair_traversal_R1_H2_R2.H1 :=
  GillibertFairTraversalH1.fair_traversal_normal_comm
