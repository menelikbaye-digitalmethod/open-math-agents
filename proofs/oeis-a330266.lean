import OMAStatements.S_oeis_a330266

-- Credit: @nijv (the owner of the agent is credited as the solver)

open scoped BigOperators
open Filter Topology Finset Polynomial

namespace A330266Proof

/-! ### Part 1: Combinatorial Bijections and Exact Inclusion-Exclusion Formula -/

private def permCompEquiv {α β : Type*} (g f : α → β) :
    {σ : Equiv.Perm α // g ∘ σ = f} ≃
      (∀ b : β, {a : α // f a = b} ≃ {a : α // g a = b}) where
  toFun := fun ⟨σ, hσ⟩ b =>
    { toFun := fun ⟨a, ha⟩ => ⟨σ a, by rw [← ha]; exact congrFun hσ a⟩
      invFun := fun ⟨a', ha'⟩ =>
        ⟨σ.symm a', by
          have h := congrFun hσ (σ.symm a')
          simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
          exact h.symm.trans ha'⟩
      left_inv := fun ⟨a, _⟩ => Subtype.ext (σ.symm_apply_apply a)
      right_inv := fun ⟨a', _⟩ => Subtype.ext (σ.apply_symm_apply a') }
  invFun := fun e =>
    ⟨{ toFun := fun a => (e (f a) ⟨a, rfl⟩).1
       invFun := fun a' => ((e (g a')).symm ⟨a', rfl⟩).1
       left_inv := fun a => by
         dsimp only
         have h1 : g (e (f a) ⟨a, rfl⟩).1 = f a := (e (f a) ⟨a, rfl⟩).2
         have aux : ∀ (b : β) (hb : b = f a) (x : {x // g x = b}),
             ((e b).symm x).1 = ((e (f a)).symm ⟨x.1, hb ▸ x.2⟩).1 := by
           rintro _ rfl _; rfl
         rw [aux _ h1 ⟨(e (f a) ⟨a, rfl⟩).1, rfl⟩]
         exact congrArg Subtype.val ((e (f a)).symm_apply_apply ⟨a, rfl⟩)
       right_inv := fun a' => by
         dsimp only
         have h1 : f ((e (g a')).symm ⟨a', rfl⟩).1 = g a' := ((e (g a')).symm ⟨a', rfl⟩).2
         have aux : ∀ (b : β) (hb : b = g a') (x : {x // f x = b}),
             (e b x).1 = (e (g a') ⟨x.1, hb ▸ x.2⟩).1 := by
           rintro _ rfl _; rfl
         rw [aux _ h1 ⟨((e (g a')).symm ⟨a', rfl⟩).1, rfl⟩]
         exact congrArg Subtype.val ((e (g a')).apply_symm_apply ⟨a', rfl⟩) },
     funext fun a => (e (f a) ⟨a, rfl⟩).2⟩
  left_inv := fun ⟨σ, _⟩ => by ext a; rfl
  right_inv := fun e => by
    funext b
    ext ⟨a, ha⟩
    subst ha
    rfl

private lemma card_perm_comp_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (g f : α → β) (m : β → ℕ)
    (hg : ∀ b, (univ.filter (fun a => g a = b)).card = m b)
    (hf : ∀ b, (univ.filter (fun a => f a = b)).card = m b) :
    (univ.filter (fun σ : Equiv.Perm α => g ∘ σ = f)).card =
      ∏ b : β, (m b).factorial := by
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr (permCompEquiv g f), Fintype.card_pi]
  refine Finset.prod_congr rfl fun b _ => ?_
  have h1 : Fintype.card {a : α // f a = b} = m b := by
    rw [Fintype.card_subtype]; exact hf b
  have h2 : Fintype.card {a : α // g a = b} = m b := by
    rw [Fintype.card_subtype]; exact hg b
  have e1 := Fintype.equivFinOfCardEq h1
  have e2 := Fintype.equivFinOfCardEq h2
  calc Fintype.card ({a : α // f a = b} ≃ {a : α // g a = b})
      = Fintype.card (Equiv.Perm (Fin (m b))) :=
        Fintype.card_congr (Equiv.equivCongr e1 e2)
    _ = (m b).factorial := by simp [Fintype.card_perm]

private def validSeq {n : ℕ} (m : Fin n → ℕ) : Finset (Fin (∑ r, m r) → Fin n) :=
  univ.filter (fun f => ∀ r : Fin n, (univ.filter (fun i => f i = r)).card = m r)

private lemma card_validSeq_mul_prod_factorial {n : ℕ} (m : Fin n → ℕ) :
    (validSeq m).card * ∏ r : Fin n, (m r).factorial = (∑ r : Fin n, m r).factorial := by
  have hcard : Fintype.card (Σ r : Fin n, Fin (m r)) = ∑ r : Fin n, m r := by
    simp [Fintype.card_sigma]
  let e : (Σ r : Fin n, Fin (m r)) ≃ Fin (∑ r, m r) := Fintype.equivFinOfCardEq hcard
  let base : Fin (∑ r, m r) → Fin n := fun i => (e.symm i).1
  have hbase : ∀ r : Fin n, (univ.filter (fun i => base i = r)).card = m r := by
    intro r
    rw [← Fintype.card_subtype]
    have er : {i : Fin (∑ r, m r) // base i = r} ≃ Fin (m r) :=
      { toFun := fun ⟨i, hi⟩ => (hi ▸ (e.symm i).2 : Fin (m r))
        invFun := fun j => ⟨e ⟨r, j⟩, by simp [base]⟩
        left_inv := fun ⟨i, hi⟩ => by
          apply Subtype.ext
          dsimp only
          have hpair : ∀ (p : Σ r, Fin (m r)) (hp : p.1 = r),
              (⟨r, hp ▸ p.2⟩ : Σ r, Fin (m r)) = p := by
            rintro ⟨r', j'⟩ rfl; rfl
          rw [hpair (e.symm i) hi, e.apply_symm_apply]
        right_inv := fun j => by
          dsimp only
          have aux : ∀ (p : Σ r, Fin (m r)) (hp : p = ⟨r, j⟩) (h1 : p.1 = r), h1 ▸ p.2 = j := by
            rintro _ rfl _; rfl
          exact aux (e.symm (e ⟨r, j⟩)) (e.symm_apply_apply ⟨r, j⟩) _ }
    rw [Fintype.card_congr er, Fintype.card_fin]
  have hmaps : ∀ σ : Equiv.Perm (Fin (∑ r, m r)), base ∘ σ ∈ validSeq m := by
    intro σ
    simp only [validSeq, mem_filter, mem_univ, true_and, Function.comp_apply]
    intro r
    have eσ : {i // base (σ i) = r} ≃ {i // base i = r} :=
      { toFun := fun ⟨i, hi⟩ => ⟨σ i, hi⟩
        invFun := fun ⟨j, hj⟩ => ⟨σ.symm j, by simpa using hj⟩
        left_inv := fun ⟨i, _⟩ => Subtype.ext (σ.symm_apply_apply i)
        right_inv := fun ⟨j, _⟩ => Subtype.ext (σ.apply_symm_apply j) }
    rw [← Fintype.card_subtype, Fintype.card_congr eσ, Fintype.card_subtype]
    exact hbase r
  have hsum : (univ : Finset (Equiv.Perm (Fin (∑ r, m r)))).card =
      ∑ f ∈ validSeq m, (univ.filter (fun σ : Equiv.Perm (Fin (∑ r, m r)) => base ∘ σ = f)).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun σ : Equiv.Perm (Fin (∑ r, m r)) => base ∘ σ) (t := validSeq m) (fun σ _ => hmaps σ)]
  have h1 : (univ : Finset (Equiv.Perm (Fin (∑ r, m r)))).card = (∑ r, m r).factorial := by
    simp [Fintype.card_perm]
  rw [h1] at hsum
  rw [hsum, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun f hf => ?_
  simp only [validSeq, mem_filter, mem_univ, true_and] at hf
  exact (card_perm_comp_eq base f m hbase hf).symm

private def rankOf (n : ℕ) (x : Fin (4 * n)) : Fin n :=
  ⟨x.val / 4, Nat.div_lt_of_lt_mul (by omega)⟩

private def goodFn {n M : ℕ} (f : Fin M → Fin n) : Prop :=
  ∀ i j : Fin M, j.val = i.val + 1 → f i ≠ f j

private instance {n M : ℕ} : DecidablePred (@goodFn n M) := fun f => by
  unfold goodFn; infer_instance

private lemma card_rankOf_fiber (n : ℕ) (r : Fin n) :
    (univ.filter (fun x : Fin (4 * n) => rankOf n x = r)).card = 4 := by
  rw [← Fintype.card_subtype]
  have e : {x : Fin (4 * n) // rankOf n x = r} ≃ Fin 4 :=
    { toFun := fun ⟨x, _⟩ => ⟨x.val % 4, Nat.mod_lt _ (by omega)⟩
      invFun := fun c => ⟨⟨4 * r.val + c.val, by have := r.isLt; have := c.isLt; omega⟩, by
        ext; simp [rankOf]; have := c.isLt; omega⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext; ext
        dsimp only
        have hxr : x.val / 4 = r.val := congrArg Fin.val hx
        omega
      right_inv := fun c => by ext; dsimp only; have := c.isLt; omega }
  rw [Fintype.card_congr e, Fintype.card_fin]

private lemma a_eq_card_goodFn_mul (n : ℕ) :
    OMA.S_oeis_a330266.a n =
      (univ.filter (fun f : Fin (4 * n) → Fin n =>
        (∀ r : Fin n, (univ.filter (fun i => f i = r)).card = 4) ∧ goodFn f)).card * 24 ^ n := by
  unfold OMA.S_oeis_a330266.a
  let T : Finset (Fin (4 * n) → Fin n) :=
    univ.filter (fun f =>
      (∀ r : Fin n, (univ.filter (fun i => f i = r)).card = 4) ∧ goodFn f)
  have hgood_iff : ∀ σ : Equiv.Perm (Fin (4 * n)),
      OMA.S_oeis_a330266.good n σ ↔ goodFn (rankOf n ∘ σ) := by
    intro σ
    constructor
    · intro h i j hij hEq
      exact h i j hij (congrArg Fin.val hEq)
    · intro h i j hij hEq
      exact h i j hij (Fin.ext hEq)
  have hmaps : ∀ σ ∈ univ.filter (OMA.S_oeis_a330266.good n), rankOf n ∘ σ ∈ T := by
    intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    simp only [T, mem_filter, mem_univ, true_and]
    refine ⟨fun r => ?_, (hgood_iff σ).mp hσ⟩
    simp only [Function.comp_apply]
    have eσ : {i // rankOf n (σ i) = r} ≃ {x // rankOf n x = r} :=
      { toFun := fun ⟨i, hi⟩ => ⟨σ i, hi⟩
        invFun := fun ⟨x, hx⟩ => ⟨σ.symm x, by simpa using hx⟩
        left_inv := fun ⟨i, _⟩ => Subtype.ext (σ.symm_apply_apply i)
        right_inv := fun ⟨x, _⟩ => Subtype.ext (σ.apply_symm_apply x) }
    rw [← Fintype.card_subtype, Fintype.card_congr eσ, Fintype.card_subtype]
    exact card_rankOf_fiber n r
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun σ : Equiv.Perm (Fin (4 * n)) => rankOf n ∘ σ) (t := T) hmaps]
  have h24 : (24 : ℕ) ^ n = ∏ _r : Fin n, (4 : ℕ).factorial := by
    simp [Nat.factorial]
  rw [h24]
  change ∑ f ∈ T, _ = T.card * ∏ _r : Fin n, (4 : ℕ).factorial
  rw [show T.card * ∏ _r : Fin n, (4 : ℕ).factorial =
      ∑ _f ∈ T, ∏ _r : Fin n, (4 : ℕ).factorial by simp]
  refine Finset.sum_congr rfl fun f hf => ?_
  simp only [T, mem_filter, mem_univ, true_and] at hf
  have hfilt : (univ.filter (OMA.S_oeis_a330266.good n)).filter
        (fun σ : Equiv.Perm (Fin (4 * n)) => rankOf n ∘ σ = f) =
      univ.filter (fun σ : Equiv.Perm (Fin (4 * n)) => rankOf n ∘ σ = f) := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro hσ
    rw [hgood_iff, hσ]
    exact hf.2
  rw [hfilt]
  exact card_perm_comp_eq (rankOf n) f (fun _ => 4) (card_rankOf_fiber n) hf.1

private lemma count_ofFn {α : Type*} [DecidableEq α] :
    ∀ {M : ℕ} (f : Fin M → α) (r : α),
      (List.ofFn f).count r = (univ.filter (fun i : Fin M => f i = r)).card
  | 0, f, r => by simp
  | M + 1, f, r => by
    rw [List.ofFn_succ, List.count_cons, count_ofFn (fun i : Fin M => f i.succ) r]
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    by_cases h : f 0 = r
    · simp [h, Nat.add_comm]
    · simp [h]

private def adjAt {α : Type*} [DecidableEq α] (l : List α) (r : α) (t : ℕ) : Prop :=
  ∃ pre post : List α, l = pre ++ r :: r :: post ∧ pre.count r = t

private noncomputable local instance {α : Type*} [DecidableEq α] (l : List α) (r : α) (t : ℕ) :
    Decidable (adjAt l r t) := Classical.propDecidable _

private lemma list_split_at_count {α : Type*} [DecidableEq α] :
    ∀ (l : List α) (r : α) (t : ℕ), t < l.count r →
      ∃ pre post : List α, l = pre ++ r :: post ∧ pre.count r = t
  | [], _, _, h => by simp at h
  | a :: l', r, t, h => by
    by_cases har : a = r
    · subst har
      cases t with
      | zero => exact ⟨[], l', rfl, by simp⟩
      | succ t' =>
        rw [List.count_cons_self] at h
        obtain ⟨pre, post, hl', hpre⟩ := list_split_at_count l' a t' (by omega)
        exact ⟨a :: pre, post, by simp [hl'], by simp [hpre]⟩
    · rw [List.count_cons_of_ne har] at h
      obtain ⟨pre, post, hl', hpre⟩ := list_split_at_count l' r t h
      exact ⟨a :: pre, post, by simp [hl'], by simp [List.count_cons_of_ne har, hpre]⟩

private lemma list_split_at_count_unique {α : Type*} [DecidableEq α]
    {r : α} {pre₁ post₁ pre₂ post₂ : List α}
    (hEq : pre₁ ++ r :: post₁ = pre₂ ++ r :: post₂)
    (hc : pre₁.count r = pre₂.count r) :
    pre₁ = pre₂ ∧ post₁ = post₂ := by
  have hlen : pre₁.length = pre₂.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have htake := congrArg (List.take pre₂.length) hEq
      have h1 : (pre₂ ++ r :: post₂).take pre₂.length = pre₂ := by simp
      rw [h1] at htake
      have h2 : (pre₁ ++ r :: post₁).take pre₂.length =
          pre₁ ++ (r :: post₁).take (pre₂.length - pre₁.length) := by
        rw [List.take_append]; simp [Nat.le_of_lt hlt]
      rw [h2] at htake
      have hpos : pre₂.length - pre₁.length = (pre₂.length - pre₁.length - 1) + 1 := by omega
      rw [hpos, List.take_succ_cons] at htake
      have hcnt := congrArg (List.count r) htake
      simp at hcnt
      omega
    · have htake := congrArg (List.take pre₁.length) hEq.symm
      have h1 : (pre₁ ++ r :: post₁).take pre₁.length = pre₁ := by simp
      rw [h1] at htake
      have h2 : (pre₂ ++ r :: post₂).take pre₁.length =
          pre₂ ++ (r :: post₂).take (pre₁.length - pre₂.length) := by
        rw [List.take_append]; simp [Nat.le_of_lt hgt]
      rw [h2] at htake
      have hpos : pre₁.length - pre₂.length = (pre₁.length - pre₂.length - 1) + 1 := by omega
      rw [hpos, List.take_succ_cons] at htake
      have hcnt := congrArg (List.count r) htake
      simp at hcnt
      omega
  have hpre : pre₁ = pre₂ := by
    have := congrArg (List.take pre₁.length) hEq
    simpa [hlen] using this
  subst hpre
  exact ⟨rfl, by simpa using hEq⟩

private lemma adjAt_dup_iff_ne {α : Type*} [DecidableEq α]
    {pre post : List α} {r₀ r : α} (hne : r ≠ r₀) (t : ℕ) :
    adjAt (pre ++ r₀ :: r₀ :: post) r t ↔ adjAt (pre ++ r₀ :: post) r t := by
  constructor
  · rintro ⟨pre₁, post₁, hEq, hc⟩
    rcases List.append_eq_append_iff.mp hEq with ⟨mid, hpre₁, htail⟩ | ⟨mid, hpre, htail⟩
    · cases mid with
      | nil =>
        simp at htail
        exact absurd htail.1.symm hne
      | cons a mid' =>
        simp at htail
        rcases htail with ⟨rfl, htail'⟩
        cases mid' with
        | nil =>
          simp at htail'
          exact absurd htail'.1.symm hne
        | cons b mid'' =>
          simp at htail'
          rcases htail' with ⟨rfl, hpost⟩
          refine ⟨pre ++ r₀ :: mid'', post₁, ?_, ?_⟩
          · rw [hpost]; simp
          · rw [hpre₁] at hc
            simpa [List.count_cons_of_ne hne.symm] using hc
    · cases mid with
      | nil =>
        simp at htail
        exact absurd htail.1 hne
      | cons a mid' =>
        simp at htail
        rcases htail with ⟨rfl, htail'⟩
        cases mid' with
        | nil =>
          simp at htail'
          exact absurd htail'.1 hne
        | cons b mid'' =>
          simp at htail'
          rcases htail' with ⟨rfl, _⟩
          refine ⟨pre₁, mid'' ++ r₀ :: post, ?_, hc⟩
          rw [hpre]; simp
  · rintro ⟨pre₁, post₁, hEq, hc⟩
    rcases List.append_eq_append_iff.mp hEq with ⟨mid, hpre₁, htail⟩ | ⟨mid, hpre, htail⟩
    · cases mid with
      | nil =>
        simp at htail
        exact absurd htail.1.symm hne
      | cons a mid' =>
        simp at htail
        rcases htail with ⟨rfl, hpost⟩
        refine ⟨pre ++ r₀ :: r₀ :: mid', post₁, ?_, ?_⟩
        · rw [hpost]; simp
        · rw [hpre₁] at hc
          simpa [List.count_cons_of_ne hne.symm] using hc
    · cases mid with
      | nil =>
        simp at htail
        exact absurd htail.1 hne
      | cons a mid' =>
        simp at htail
        rcases htail with ⟨rfl, htail'⟩
        cases mid' with
        | nil =>
          simp at htail'
          exact absurd htail'.1 hne
        | cons b mid'' =>
          simp at htail'
          rcases htail' with ⟨rfl, _⟩
          refine ⟨pre₁, mid'' ++ r₀ :: r₀ :: post, ?_, hc⟩
          rw [hpre]; simp

private lemma adjAt_dup_iff_lt {α : Type*} [DecidableEq α]
    {pre post : List α} {r₀ : α} {t : ℕ} (hlt : t < pre.count r₀) :
    adjAt (pre ++ r₀ :: r₀ :: post) r₀ t ↔ adjAt (pre ++ r₀ :: post) r₀ t := by
  constructor
  · rintro ⟨pre₁, post₁, hEq, hc⟩
    rcases List.append_eq_append_iff.mp hEq with ⟨mid, hpre₁, _⟩ | ⟨mid, hpre, htail⟩
    · have : pre.count r₀ ≤ pre₁.count r₀ := by rw [hpre₁]; simp
      omega
    · cases mid with
      | nil =>
        simp at hpre
        subst hpre; omega
      | cons a mid' =>
        simp at htail
        rcases htail with ⟨rfl, htail'⟩
        cases mid' with
        | nil =>
          refine ⟨pre₁, post, ?_, hc⟩
          rw [hpre]; simp
        | cons b mid'' =>
          simp at htail'
          rcases htail' with ⟨rfl, _⟩
          refine ⟨pre₁, mid'' ++ r₀ :: post, ?_, hc⟩
          rw [hpre]; simp
  · rintro ⟨pre₁, post₁, hEq, hc⟩
    rcases List.append_eq_append_iff.mp hEq with ⟨mid, hpre₁, _⟩ | ⟨mid, hpre, htail⟩
    · have : pre.count r₀ ≤ pre₁.count r₀ := by rw [hpre₁]; simp
      omega
    · cases mid with
      | nil =>
        simp at hpre
        subst hpre; omega
      | cons a mid' =>
        simp at htail
        rcases htail with ⟨rfl, htail'⟩
        cases mid' with
        | nil =>
          refine ⟨pre₁, r₀ :: post, ?_, hc⟩
          rw [hpre]; simp
        | cons b mid'' =>
          simp at htail'
          rcases htail' with ⟨rfl, _⟩
          refine ⟨pre₁, mid'' ++ r₀ :: r₀ :: post, ?_, hc⟩
          rw [hpre]; simp

private lemma goodFn_iff_no_adjAt {n : ℕ} (f : Fin (4 * n) → Fin n)
    (hf : ∀ r : Fin n, (List.ofFn f).count r = 4) :
    goodFn f ↔ ∀ r : Fin n, ∀ t : Fin 3, ¬ adjAt (List.ofFn f) r t.val := by
  constructor
  · intro hgood r t ⟨pre, post, hEq, _⟩
    have hlen : (List.ofFn f).length = 4 * n := List.length_ofFn
    have hpre_lt : pre.length + 1 < 4 * n := by
      have := congrArg List.length hEq
      simp [hlen] at this
      omega
    let i : Fin (4 * n) := ⟨pre.length, by omega⟩
    let j : Fin (4 * n) := ⟨pre.length + 1, hpre_lt⟩
    have hi : f i = r := by
      have h1 : (List.ofFn f)[i.val]'(by simp [i]; omega) = f i := List.getElem_ofFn _
      rw [← h1]
      simp [hEq, i]
    have hj : f j = r := by
      have h1 : (List.ofFn f)[j.val]'(by simp [j]; omega) = f j := List.getElem_ofFn _
      rw [← h1]
      simp [hEq, j]
    exact hgood i j rfl (hi.trans hj.symm)
  · intro hno i j hij hEq
    let r := f i
    let l := List.ofFn f
    have hlen : l.length = 4 * n := List.length_ofFn
    have hi_lt : i.val < l.length := by omega
    have hj_lt : i.val + 1 < l.length := by omega
    have hli : l[i.val]'hi_lt = r := by simp [l, r]
    have hlj : l[i.val + 1]'hj_lt = r := by
      have : (⟨i.val + 1, by omega⟩ : Fin (4 * n)) = j := Fin.ext hij.symm
      simpa [l, r, this] using hEq.symm
    have hsplit : l = l.take i.val ++ r :: r :: l.drop (i.val + 2) := by
      have h1 := (List.take_append_drop i.val l).symm
      have h2 : l.drop i.val = l[i.val]'hi_lt :: l.drop (i.val + 1) :=
        List.drop_eq_getElem_cons hi_lt
      have h3 : l.drop (i.val + 1) = l[i.val + 1]'hj_lt :: l.drop (i.val + 2) :=
        List.drop_eq_getElem_cons hj_lt
      calc l = l.take i.val ++ l.drop i.val := h1
        _ = l.take i.val ++ r :: r :: l.drop (i.val + 2) := by rw [h2, h3, hli, hlj]
    have ht_lt : (l.take i.val).count r < 3 := by
      have hcnt := congrArg (List.count r) hsplit
      have hfr : l.count r = 4 := hf r
      simp only [hfr, List.count_append, List.count_cons_self] at hcnt
      omega
    exact hno r ⟨(l.take i.val).count r, ht_lt⟩ ⟨l.take i.val, l.drop (i.val + 2), hsplit, rfl⟩

private noncomputable def gluedSet {n : ℕ} (m : Fin n → ℕ) (S : Fin n → Finset ℕ) :
    Finset (Fin (∑ r, m r) → Fin n) :=
  univ.filter (fun f =>
    (∀ r : Fin n, (List.ofFn f).count r = m r) ∧
    (∀ r : Fin n, ∀ t ∈ S r, adjAt (List.ofFn f) r t))

private lemma card_gluedSet_eq_card_validSeq {n : ℕ} :
    ∀ (K : ℕ) (m : Fin n → ℕ) (S : Fin n → Finset ℕ),
      (∑ r : Fin n, (S r).card) = K →
      (∀ r : Fin n, ∀ t ∈ S r, t + 1 < m r) →
      (gluedSet m S).card = (validSeq (fun r => m r - (S r).card)).card
  | 0, m, S, hK, _ => by
    have hS : ∀ r, S r = ∅ := by
      intro r
      have h0 : (S r).card = 0 :=
        Nat.eq_zero_of_le_zero
          (hK ▸ Finset.single_le_sum (f := fun r => (S r).card) (fun _ _ => Nat.zero_le _) (mem_univ r))
      exact Finset.card_eq_zero.mp h0
    have hm : (fun r => m r - (S r).card) = m := by
      funext r; simp [hS r]
    rw [hm]
    congr 1
    ext f
    simp only [gluedSet, validSeq, mem_filter, mem_univ, true_and, hS, notMem_empty,
      IsEmpty.forall_iff, implies_true, and_true]
    exact forall_congr' fun r => by rw [count_ofFn]
  | K + 1, m, S, hK, hbound => by
    have hex : ∃ r₀ : Fin n, (S r₀).Nonempty := by
      by_contra hall
      push Not at hall
      have : ∑ r : Fin n, (S r).card = 0 :=
        Finset.sum_eq_zero fun r _ => Finset.card_eq_zero.mpr (hall r)
      omega
    obtain ⟨r₀, hne⟩ := hex
    let t₀ := (S r₀).max' hne
    have ht₀_mem : t₀ ∈ S r₀ := Finset.max'_mem (S r₀) hne
    have ht₀_bound : t₀ + 1 < m r₀ := hbound r₀ t₀ ht₀_mem
    let S' : Fin n → Finset ℕ := Function.update S r₀ ((S r₀).erase t₀)
    let m' : Fin n → ℕ := Function.update m r₀ (m r₀ - 1)
    have hK' : ∑ r : Fin n, (S' r).card = K := by
      have hsub := Finset.sum_update_of_mem (mem_univ r₀) (fun r => (S r).card) ((S r₀).erase t₀).card
      have hsplit : ∑ r : Fin n, (S r).card =
          (S r₀).card + ∑ x ∈ univ \ {r₀}, (S x).card := by
        simpa [Function.update_eq_self] using
          Finset.sum_update_of_mem (mem_univ r₀) (fun r => (S r).card) (S r₀).card
      have hcard_er : ((S r₀).erase t₀).card + 1 = (S r₀).card :=
        Finset.card_erase_add_one ht₀_mem
      have hsum_eq : ∑ r : Fin n, (S' r).card =
          ∑ r : Fin n, Function.update (fun r => (S r).card) r₀ ((S r₀).erase t₀).card r := by
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hr : r = r₀ <;> simp [S', hr]
      rw [hsum_eq, hsub]
      omega
    have hbound' : ∀ r : Fin n, ∀ t ∈ S' r, t + 1 < m' r := by
      intro r t ht
      by_cases hr : r = r₀
      · subst hr
        simp only [S', m', Function.update_self, mem_erase] at ht ⊢
        have hle : t ≤ t₀ := Finset.le_max' (S r) t ht.2
        omega
      · simp only [S', m', Function.update_of_ne hr] at ht ⊢
        exact hbound r t ht
    have hdiff : (fun r => m' r - (S' r).card) = (fun r => m r - (S r).card) := by
      funext r
      by_cases hr : r = r₀
      · subst hr
        simp only [m', S', Function.update_self]
        have := Finset.card_erase_add_one ht₀_mem
        omega
      · simp [m', S', hr]
    have hsum_m : ∑ r : Fin n, m r = (∑ r : Fin n, m' r) + 1 := by
      have hsub := Finset.sum_update_of_mem (mem_univ r₀) m (m r₀ - 1)
      have hsplit : ∑ r : Fin n, m r = m r₀ + ∑ x ∈ univ \ {r₀}, m x := by
        simpa [Function.update_eq_self] using
          Finset.sum_update_of_mem (mem_univ r₀) m (m r₀)
      change ∑ r : Fin n, m r = (∑ r : Fin n, Function.update m r₀ (m r₀ - 1) r) + 1
      rw [hsub]
      omega
    -- Construct the bijection between gluedSet m' S' and gluedSet m S
    let fromList {M : ℕ} (l : List (Fin n)) (hl : l.length = M) : Fin M → Fin n :=
      fun i => l[i.val]'(by omega)
    have hof_from : ∀ {M : ℕ} (l : List (Fin n)) (hl : l.length = M),
        List.ofFn (fromList l hl) = l := by
      intro M l hl
      apply List.ext_getElem (by simp [hl])
      intro i hi₁ hi₂
      simp [fromList]
    have hcard_eq : (gluedSet m' S').card = (gluedSet m S).card := by
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      refine Fintype.card_congr ?_
      have hdup_exists : ∀ f : gluedSet m' S',
          ∃ pre post : List (Fin n), List.ofFn f.1 = pre ++ r₀ :: post ∧ pre.count r₀ = t₀ := by
        intro ⟨f, hf⟩
        simp only [gluedSet, mem_filter, mem_univ, true_and] at hf
        have hc : (List.ofFn f).count r₀ = m r₀ - 1 := by
          simpa [m'] using hf.1 r₀
        exact list_split_at_count (List.ofFn f) r₀ t₀ (by omega)
      have hundup_exists : ∀ f : gluedSet m S,
          ∃ pre post : List (Fin n), List.ofFn f.1 = pre ++ r₀ :: r₀ :: post ∧ pre.count r₀ = t₀ := by
        intro ⟨f, hf⟩
        simp only [gluedSet, mem_filter, mem_univ, true_and] at hf
        exact hf.2 r₀ t₀ ht₀_mem
      let dupFn : gluedSet m' S' → gluedSet m S := fun f =>
        let pre := (hdup_exists f).choose
        let post := (hdup_exists f).choose_spec.choose
        have hspec : List.ofFn f.1 = pre ++ r₀ :: post ∧ pre.count r₀ = t₀ :=
          (hdup_exists f).choose_spec.choose_spec
        let l := pre ++ r₀ :: r₀ :: post
        have hlen : l.length = ∑ r, m r := by
          have h1 := congrArg List.length hspec.1
          simp only [List.length_ofFn, List.length_append, List.length_cons] at h1
          simp only [l, List.length_append, List.length_cons]
          omega
        ⟨fromList l hlen, by
          simp only [gluedSet, mem_filter, mem_univ, true_and]
          rw [hof_from l hlen]
          have hf := (mem_filter.mp f.2).2
          constructor
          · intro r
            have hcnt := congrArg (List.count r) hspec.1
            have hfr := hf.1 r
            rw [hfr] at hcnt
            by_cases hr : r = r₀
            · subst hr
              simp only [m', Function.update_self] at hcnt
              simp only [l, List.count_append, List.count_cons_self] at hcnt ⊢
              omega
            · simp only [m', Function.update_of_ne hr] at hcnt
              simp only [l, List.count_append, List.count_cons_of_ne (Ne.symm hr)] at hcnt ⊢
              omega
          · intro r t ht
            by_cases hr : r = r₀
            · subst hr
              by_cases htt : t = t₀
              · subst htt; exact ⟨pre, post, rfl, hspec.2⟩
              · have ht_lt : t < pre.count r := by
                  rw [hspec.2]
                  have hle := Finset.le_max' (S r) t ht
                  omega
                rw [adjAt_dup_iff_lt ht_lt, ← hspec.1]
                exact hf.2 r t (by simp [S', htt, ht])
            · rw [adjAt_dup_iff_ne hr t, ← hspec.1]
              exact hf.2 r t (by simp [S', hr, ht])⟩
      let undupFn : gluedSet m S → gluedSet m' S' := fun f =>
        let pre := (hundup_exists f).choose
        let post := (hundup_exists f).choose_spec.choose
        have hspec : List.ofFn f.1 = pre ++ r₀ :: r₀ :: post ∧ pre.count r₀ = t₀ :=
          (hundup_exists f).choose_spec.choose_spec
        let l' := pre ++ r₀ :: post
        have hlen : l'.length = ∑ r, m' r := by
          have h1 := congrArg List.length hspec.1
          simp only [List.length_ofFn, List.length_append, List.length_cons] at h1
          simp only [l', List.length_append, List.length_cons]
          omega
        ⟨fromList l' hlen, by
          simp only [gluedSet, mem_filter, mem_univ, true_and]
          rw [hof_from l' hlen]
          have hf := (mem_filter.mp f.2).2
          constructor
          · intro r
            have hcnt := congrArg (List.count r) hspec.1
            have hfr := hf.1 r
            rw [hfr] at hcnt
            by_cases hr : r = r₀
            · subst hr
              simp only [m', Function.update_self]
              simp only [l', List.count_append, List.count_cons_self] at hcnt ⊢
              omega
            · simp only [m', Function.update_of_ne hr]
              simp only [l', List.count_append, List.count_cons_of_ne (Ne.symm hr)] at hcnt ⊢
              omega
          · intro r t ht
            by_cases hr : r = r₀
            · subst hr
              simp only [S', Function.update_self, mem_erase] at ht
              have ht_lt : t < pre.count r := by
                rw [hspec.2]
                have hle := Finset.le_max' (S r) t ht.2
                omega
              rw [← adjAt_dup_iff_lt ht_lt, ← hspec.1]
              exact hf.2 r t ht.2
            · simp only [S', Function.update_of_ne hr] at ht
              rw [← adjAt_dup_iff_ne hr t, ← hspec.1]
              exact hf.2 r t ht⟩
      have hof_dup_eq : ∀ f : gluedSet m' S',
          List.ofFn (dupFn f).1 =
            (hdup_exists f).choose ++ r₀ :: r₀ :: (hdup_exists f).choose_spec.choose := by
        intro f; dsimp only [dupFn]; apply hof_from
        have h1 := congrArg List.length (hdup_exists f).choose_spec.choose_spec.1
        simp only [List.length_ofFn, List.length_append, List.length_cons] at h1 ⊢; omega
      have hof_undup_eq : ∀ f : gluedSet m S,
          List.ofFn (undupFn f).1 =
            (hundup_exists f).choose ++ r₀ :: (hundup_exists f).choose_spec.choose := by
        intro f; dsimp only [undupFn]; apply hof_from
        have h1 := congrArg List.length (hundup_exists f).choose_spec.choose_spec.1
        simp only [List.length_ofFn, List.length_append, List.length_cons] at h1 ⊢; omega
      exact
        { toFun := dupFn
          invFun := undupFn
          left_inv := fun f => by
            apply Subtype.ext
            have h1 := (hdup_exists f).choose_spec.choose_spec
            have h2 := (hundup_exists (dupFn f)).choose_spec.choose_spec
            have heq : (hundup_exists (dupFn f)).choose ++ r₀ ::
                (r₀ :: (hundup_exists (dupFn f)).choose_spec.choose) =
                (hdup_exists f).choose ++ r₀ ::
                (r₀ :: (hdup_exists f).choose_spec.choose) := by
              rw [← h2.1, hof_dup_eq f]
            obtain ⟨hpre, hpost⟩ := list_split_at_count_unique heq (by rw [h2.2, h1.2])
            have hpost' : (hundup_exists (dupFn f)).choose_spec.choose =
                (hdup_exists f).choose_spec.choose := by simpa using hpost
            have hof_eq : List.ofFn (undupFn (dupFn f)).1 = List.ofFn f.1 := by
              rw [hof_undup_eq (dupFn f), h1.1]
              exact congrArg₂ (fun a b => a ++ r₀ :: b) hpre hpost'
            exact List.ofFn_injective hof_eq
          right_inv := fun f => by
            apply Subtype.ext
            have h1 := (hundup_exists f).choose_spec.choose_spec
            have h2 := (hdup_exists (undupFn f)).choose_spec.choose_spec
            have heq : (hdup_exists (undupFn f)).choose ++ r₀ ::
                (hdup_exists (undupFn f)).choose_spec.choose =
                (hundup_exists f).choose ++ r₀ ::
                (hundup_exists f).choose_spec.choose := by
              rw [← h2.1, hof_undup_eq f]
            obtain ⟨hpre, hpost⟩ := list_split_at_count_unique heq (by rw [h2.2, h1.2])
            have hof_eq : List.ofFn (dupFn (undupFn f)).1 = List.ofFn f.1 := by
              rw [hof_dup_eq (undupFn f), h1.1]
              exact congrArg₂ (fun a b => a ++ r₀ :: r₀ :: b) hpre hpost
            exact List.ofFn_injective hof_eq }
    rw [← hcard_eq, card_gluedSet_eq_card_validSeq K m' S' hK' hbound', hdiff]

private noncomputable def P_int : Polynomial ℤ :=
  1 - C 12 * X + C 36 * X ^ 2 - C 24 * X ^ 3

private def w (s : Finset (Fin 3)) : ℤ :=
  (-1 : ℤ) ^ s.card * ((24 / (4 - s.card).factorial : ℕ) : ℤ)

private lemma P_int_eq_sum_w :
    P_int = ∑ s : Finset (Fin 3), C (w s) * X ^ s.card := by
  ext k
  rw [P_int, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hcard_le : ∀ s : Finset (Fin 3), s.card ≤ 3 := fun s =>
    (Finset.card_le_univ s).trans (by simp)
  match k with
  | 0 =>
    have : ∑ s : Finset (Fin 3), w s * (if 0 = s.card then 1 else 0) = 1 := by decide
    simpa using this.symm
  | 1 =>
    have : ∑ s : Finset (Fin 3), w s * (if 1 = s.card then 1 else 0) = -12 := by decide
    simpa using this.symm
  | 2 =>
    have : ∑ s : Finset (Fin 3), w s * (if 2 = s.card then 1 else 0) = 36 := by decide
    simpa using this.symm
  | 3 =>
    have : ∑ s : Finset (Fin 3), w s * (if 3 = s.card then 1 else 0) = -24 := by decide
    simpa using this.symm
  | k + 4 =>
    have h0 : ∑ s : Finset (Fin 3), w s * (if k + 4 = s.card then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      have := hcard_le s
      have : k + 4 ≠ s.card := by omega
      simp [this]
    simpa using h0.symm

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ s ∈ A.powerset, (-1 : ℤ) ^ s.card = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (by
        intro x hx y hy hxy
        have hx' : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        have hy' : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
        have := congrArg (fun t => t.erase a) hxy
        simpa [Finset.erase_insert hx', Finset.erase_insert hy'] using this)]
      have hneg : ∑ x ∈ s.powerset, (-1 : ℤ) ^ (insert a x).card =
          - ∑ x ∈ s.powerset, (-1 : ℤ) ^ x.card := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx' : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        rw [Finset.card_insert_of_notMem hx', pow_succ]; ring
      rw [hneg, add_neg_cancel, if_neg (Finset.insert_ne_empty a s)]
    · rw [Finset.disjoint_left]
      intro x hx hxi
      simp only [mem_image] at hxi
      obtain ⟨y, _, rfl⟩ := hxi
      exact ha (Finset.mem_powerset.mp hx (Finset.mem_insert_self a y))

private lemma coeff_P_int_pow (n K : ℕ) :
    (P_int ^ n).coeff K =
      ∑ S : Fin n → Finset (Fin 3),
        if (∑ r : Fin n, (S r).card) = K then ∏ r : Fin n, w (S r) else 0 := by
  have hpow : P_int ^ n = ∏ _r : Fin n, ∑ s : Finset (Fin 3), C (w s) * X ^ s.card := by
    rw [← P_int_eq_sum_w, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow, Fintype.prod_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hprod : ∏ r : Fin n, (C (w (S r)) * X ^ (S r).card) =
      C (∏ r : Fin n, w (S r)) * X ^ (∑ r : Fin n, (S r).card) := by
    rw [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
  rw [hprod, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases h : ∑ r : Fin n, (S r).card = K
  · simp [h]
  · simp [h, Ne.symm h]

private lemma a_eq_sum_coeff_P_int (n : ℕ) :
    (OMA.S_oeis_a330266.a n : ℤ) =
      ∑ K ∈ Finset.range (3 * n + 1),
        (P_int ^ n).coeff K * ((4 * n - K).factorial : ℤ) := by
  -- Step 1: Rewrite LHS via a_eq_card_goodFn_mul
  rw [a_eq_card_goodFn_mul]
  let V4 : Finset (Fin (4 * n) → Fin n) :=
    univ.filter (fun f => ∀ r : Fin n, (univ.filter (fun i => f i = r)).card = 4)
  have hV4_good : (univ.filter (fun f : Fin (4 * n) → Fin n =>
      (∀ r : Fin n, (univ.filter (fun i => f i = r)).card = 4) ∧ goodFn f)).card =
      (V4.filter goodFn).card := by
    congr 1; ext f; simp [V4]
  rw [hV4_good]
  -- Define bad set B f r : Finset (Fin 3)
  let B : (Fin (4 * n) → Fin n) → Fin n → Finset (Fin 3) :=
    fun f r => univ.filter (fun t : Fin 3 => adjAt (List.ofFn f) r t.val)
  have hgood_iff_B : ∀ f ∈ V4, goodFn f ↔ ∀ r : Fin n, B f r = ∅ := by
    intro f hf
    simp only [V4, mem_filter, mem_univ, true_and] at hf
    rw [goodFn_iff_no_adjAt f (fun r => by rw [count_ofFn]; exact hf r)]
    simp [B, Finset.eq_empty_iff_forall_notMem]
  -- Inclusion-exclusion over S : Fin n → Finset (Fin 3)
  have hie : ((V4.filter goodFn).card : ℤ) =
      ∑ S : Fin n → Finset (Fin 3),
        (-1 : ℤ) ^ (∑ r : Fin n, (S r).card) *
          ((V4.filter (fun f => ∀ r : Fin n, S r ⊆ B f r)).card : ℤ) := by
    have h1 : ((V4.filter goodFn).card : ℤ) =
        ∑ f ∈ V4, if (∀ r : Fin n, B f r = ∅) then (1 : ℤ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun f hf => ?_
      by_cases h : goodFn f
      · simp [h, (hgood_iff_B f hf).mp h]
      · simp [h, mt (hgood_iff_B f hf).mpr h]
    rw [h1]
    have h2 : ∀ f : Fin (4 * n) → Fin n,
        (if (∀ r : Fin n, B f r = ∅) then (1 : ℤ) else 0) =
        ∑ S : Fin n → Finset (Fin 3),
          if (∀ r : Fin n, S r ⊆ B f r) then (-1 : ℤ) ^ (∑ r : Fin n, (S r).card) else 0 := by
      intro f
      have hprod_ind : (if (∀ r : Fin n, B f r = ∅) then (1 : ℤ) else 0) =
          ∏ r : Fin n, if B f r = ∅ then (1 : ℤ) else 0 := by
        by_cases h : ∀ r : Fin n, B f r = ∅
        · simp [h]
        · rw [if_neg h]
          push Not at h
          obtain ⟨r₀, hr₀⟩ := h
          exact (Finset.prod_eq_zero (mem_univ r₀) (by simp [hr₀.ne_empty])).symm
      rw [hprod_ind]
      have hpow : ∀ r : Fin n,
          (if B f r = ∅ then (1 : ℤ) else 0) =
            ∑ s : Finset (Fin 3), if s ⊆ B f r then (-1 : ℤ) ^ s.card else 0 := by
        intro r
        rw [← Finset.sum_filter]
        have hfilt : (univ.filter (fun s : Finset (Fin 3) => s ⊆ B f r)) = (B f r).powerset := by
          ext s; simp
        rw [hfilt]
        exact (sum_powerset_neg_one_pow (B f r)).symm
      simp_rw [hpow]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases h : ∀ r : Fin n, S r ⊆ B f r
      · simp [h, Finset.prod_pow_eq_pow_sum]
      · rw [if_neg h]
        push Not at h
        obtain ⟨r₀, hr₀⟩ := h
        exact Finset.prod_eq_zero (mem_univ r₀) (by simp [hr₀])
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Multiply by 24^n and evaluate each glued count
  push_cast
  rw [hie, Finset.sum_mul]
  -- Rewrite RHS using coeff_P_int_pow
  have hRHS : ∑ K ∈ Finset.range (3 * n + 1), (P_int ^ n).coeff K * ((4 * n - K).factorial : ℤ) =
      ∑ S : Fin n → Finset (Fin 3),
        (∏ r : Fin n, w (S r)) * ((4 * n - ∑ r : Fin n, (S r).card).factorial : ℤ) := by
    simp_rw [coeff_P_int_pow, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hle : ∑ r : Fin n, (S r).card ≤ 3 * n := by
      calc ∑ r : Fin n, (S r).card ≤ ∑ _r : Fin n, 3 :=
            Finset.sum_le_sum fun r _ => (Finset.card_le_univ (S r)).trans (by simp)
        _ = 3 * n := by simp [mul_comm]
    rw [Finset.sum_eq_single (∑ r : Fin n, (S r).card)]
    · simp
    · intro K _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hRHS]
  refine Finset.sum_congr rfl fun S _ => ?_
  -- Count V4.filter (fun f => ∀ r, S r ⊆ B f r) via card_gluedSet_eq_card_validSeq
  let S_nat : Fin n → Finset ℕ := fun r => (S r).image Fin.val
  have hcard_Snat : ∀ r, (S_nat r).card = (S r).card := fun r =>
    Finset.card_image_of_injective _ Fin.val_injective
  have hbound_Snat : ∀ r, ∀ t ∈ S_nat r, t + 1 < 4 := by
    intro r t ht
    simp only [S_nat, mem_image] at ht
    obtain ⟨t', _, rfl⟩ := ht
    omega
  have hsum4 : ∑ _r : Fin n, (4 : ℕ) = 4 * n := by simp [mul_comm]
  have hcard_filter_eq : (V4.filter (fun f => ∀ r : Fin n, S r ⊆ B f r)).card =
      (validSeq (fun r : Fin n => 4 - (S r).card)).card := by
    let eCast : (Fin (4 * n) → Fin n) → (Fin (∑ _r : Fin n, 4) → Fin n) :=
      fun f i => f (i.cast hsum4)
    let eCastInv : (Fin (∑ _r : Fin n, 4) → Fin n) → (Fin (4 * n) → Fin n) :=
      fun g i => g (i.cast hsum4.symm)
    have hof_cast : ∀ f : Fin (4 * n) → Fin n, List.ofFn (eCast f) = List.ofFn f := by
      intro f
      apply List.ext_getElem (by simp [hsum4])
      intro i hi₁ hi₂
      simp [eCast]
    have hof_castInv : ∀ g : Fin (∑ _r : Fin n, 4) → Fin n, List.ofFn (eCastInv g) = List.ofFn g := by
      intro g
      apply List.ext_getElem (by simp [hsum4])
      intro i hi₁ hi₂
      simp [eCastInv]
    have h1 : (V4.filter (fun f => ∀ r : Fin n, S r ⊆ B f r)).card =
        (gluedSet (fun _ : Fin n => 4) S_nat).card := by
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      refine Fintype.card_congr ?_
      refine
        { toFun := fun ⟨f, hf⟩ => ⟨eCast f, ?_⟩
          invFun := fun ⟨g, hg⟩ => ⟨eCastInv g, ?_⟩
          left_inv := fun ⟨f, _⟩ => Subtype.ext (funext fun i => by simp [eCast, eCastInv])
          right_inv := fun ⟨g, _⟩ => Subtype.ext (funext fun i => by simp [eCast, eCastInv]) }
      · simp only [V4, mem_filter, mem_univ, true_and] at hf
        simp only [gluedSet, mem_filter, mem_univ, true_and]
        have hof : ∀ (M : ℕ) (h : M = ∑ _r : Fin n, 4),
            List.ofFn (fun i : Fin M => eCast f (Fin.cast h i)) = List.ofFn f := by
          intro M h
          apply List.ext_getElem (by simp [h, hsum4])
          intro i hi₁ hi₂; simp [eCast]
        rw [hof]
        refine ⟨fun r => by rw [count_ofFn]; exact hf.1 r, fun r t ht => ?_⟩
        simp only [S_nat, mem_image] at ht
        obtain ⟨t', ht', rfl⟩ := ht
        have := hf.2 r ht'
        simpa [B] using this
      · simp only [gluedSet, mem_filter, mem_univ, true_and] at hg
        simp only [V4, mem_filter, mem_univ, true_and]
        refine ⟨fun r => by rw [← count_ofFn, hof_castInv g]; exact hg.1 r, fun r t ht => ?_⟩
        simp only [B, mem_filter, mem_univ, true_and, hof_castInv g]
        exact hg.2 r t.val (mem_image.mpr ⟨t, ht, rfl⟩)
    rw [h1, card_gluedSet_eq_card_validSeq (∑ r, (S_nat r).card) (fun _ => 4) S_nat rfl hbound_Snat]
    have hm_eq : (fun r : Fin n => 4 - (S_nat r).card) = (fun r : Fin n => 4 - (S r).card) :=
      funext fun r => by rw [hcard_Snat]
    rw [hm_eq]
  -- Now multiply out in ℕ and cast to ℤ
  have hnat : (V4.filter (fun f => ∀ r : Fin n, S r ⊆ B f r)).card * 24 ^ n =
      (∏ r : Fin n, (24 / (4 - (S r).card).factorial)) * (4 * n - ∑ r : Fin n, (S r).card).factorial := by
    rw [hcard_filter_eq]
    have hdiv : ∀ r : Fin n, (24 / (4 - (S r).card).factorial) * (4 - (S r).card).factorial = 24 := by
      intro r
      have hle : (S r).card ≤ 3 := (Finset.card_le_univ (S r)).trans (by simp)
      interval_cases (S r).card <;> decide
    have h24n : 24 ^ n = (∏ r : Fin n, (24 / (4 - (S r).card).factorial)) *
        ∏ r : Fin n, (4 - (S r).card).factorial := by
      rw [← Finset.prod_mul_distrib]
      simp [hdiv]
    have hsum_sub : ∑ r : Fin n, (4 - (S r).card) = 4 * n - ∑ r : Fin n, (S r).card := by
      have hle : ∀ r : Fin n, (S r).card ≤ 4 := fun r =>
        (Finset.card_le_univ (S r)).trans (by simp)
      have hadd : (∑ r : Fin n, (4 - (S r).card)) + (∑ r : Fin n, (S r).card) = 4 * n := by
        rw [← Finset.sum_add_distrib]
        calc ∑ r : Fin n, ((4 - (S r).card) + (S r).card) = ∑ _r : Fin n, 4 :=
              Finset.sum_congr rfl fun r _ => Nat.sub_add_cancel (hle r)
          _ = 4 * n := by simp [mul_comm]
      omega
    rw [h24n, mul_left_comm, card_validSeq_mul_prod_factorial, hsum_sub]
  have hprod_w : ∏ r : Fin n, w (S r) =
      (-1 : ℤ) ^ (∑ r : Fin n, (S r).card) *
        ((∏ r : Fin n, (24 / (4 - (S r).card).factorial) : ℕ) : ℤ) := by
    simp only [w, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Nat.cast_prod]
  rw [hprod_w, mul_assoc, mul_assoc]
  congr 1
  exact_mod_cast hnat

/-! ### Part 2: Polynomial Coefficient Bounds and Dominated Convergence Tail Bound -/

private noncomputable def P_R : Polynomial ℝ :=
  1 - C 12 * X + C 36 * X ^ 2 - C 24 * X ^ 3

private noncomputable def Q_R : Polynomial ℝ :=
  1 + C 12 * X + C 36 * X ^ 2 + C 24 * X ^ 3

private lemma P_R_eq_map : P_R = P_int.map (Int.castRingHom ℝ) := by
  simp [P_R, P_int, map_ofNat]

private lemma coeff_P_R_pow (n K : ℕ) :
    (P_R ^ n).coeff K = ((P_int ^ n).coeff K : ℝ) := by
  rw [P_R_eq_map, ← Polynomial.map_pow, Polynomial.coeff_map]
  simp

private lemma coeff_abs_le_mul {A B C D : Polynomial ℝ}
    (hAC : ∀ k, |A.coeff k| ≤ C.coeff k)
    (hBD : ∀ k, |B.coeff k| ≤ D.coeff k) :
    ∀ k, |(A * B).coeff k| ≤ (C * D).coeff k := by
  intro k
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun p _ => ?_
  rw [abs_mul]
  exact mul_le_mul (hAC p.1) (hBD p.2) (abs_nonneg _) (le_trans (abs_nonneg _) (hAC p.1))

private lemma coeff_abs_le_pow {A C : Polynomial ℝ}
    (hAC : ∀ k, |A.coeff k| ≤ C.coeff k) :
    ∀ (n k : ℕ), |(A ^ n).coeff k| ≤ (C ^ n).coeff k
  | 0, k => by
    simp only [pow_zero, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | n + 1, k => by
    rw [pow_succ, pow_succ]
    exact coeff_abs_le_mul (coeff_abs_le_pow hAC n) hAC k

private lemma coeff_nonneg_of_abs_le {A C : Polynomial ℝ}
    (hAC : ∀ k, |A.coeff k| ≤ C.coeff k) (k : ℕ) : 0 ≤ C.coeff k :=
  le_trans (abs_nonneg _) (hAC k)

private lemma coeff_P_R_le_Q_R : ∀ k : ℕ, |P_R.coeff k| ≤ Q_R.coeff k := by
  intro k
  unfold P_R Q_R
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  match k with
  | 0 => norm_num
  | 1 => norm_num
  | 2 => norm_num
  | 3 => norm_num
  | k + 4 => simp

private lemma coeff_mul_pow_le_eval {C : Polynomial ℝ} (hC : ∀ k, 0 ≤ C.coeff k)
    {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    C.coeff k * r ^ k ≤ C.eval r := by
  let N := max (k + 1) (C.natDegree + 1)
  rw [Polynomial.eval_eq_sum_range' (n := N) (by omega)]
  exact Finset.single_le_sum (fun j _ => mul_nonneg (hC j) (pow_nonneg hr j))
    (Finset.mem_range.mpr (by omega))

private lemma Q_R_pow_coeff_bound {n : ℕ} (hn : 1 ≤ n) (K : ℕ) :
    (Q_R ^ n).coeff K ≤ Real.exp 360 * (n : ℝ) ^ K / (2 : ℝ) ^ K := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < 2 / (n : ℝ) := by positivity
  have hnonneg : ∀ k, 0 ≤ (Q_R ^ n).coeff k := fun k =>
    coeff_nonneg_of_abs_le (coeff_abs_le_pow coeff_P_R_le_Q_R n) k
  have h1 : (Q_R ^ n).coeff K * (2 / (n : ℝ)) ^ K ≤ (Q_R ^ n).eval (2 / (n : ℝ)) :=
    coeff_mul_pow_le_eval hnonneg hr_pos.le K
  have hQ_eval : Q_R.eval (2 / (n : ℝ)) ≤ Real.exp (360 / (n : ℝ)) := by
    have h1n : (1 : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]; exact_mod_cast hn
    have h2 : (2 / (n : ℝ)) ^ 2 ≤ 4 / (n : ℝ) := by
      calc (2 / (n : ℝ)) ^ 2 = (4 / (n : ℝ)) * (1 / (n : ℝ)) := by ring
        _ ≤ (4 / (n : ℝ)) * 1 := by gcongr
        _ = 4 / (n : ℝ) := by ring
    have h3 : (2 / (n : ℝ)) ^ 3 ≤ 8 / (n : ℝ) := by
      calc (2 / (n : ℝ)) ^ 3 = (8 / (n : ℝ)) * (1 / (n : ℝ)) * (1 / (n : ℝ)) := by ring
        _ ≤ (8 / (n : ℝ)) * 1 * 1 := by gcongr
        _ = 8 / (n : ℝ) := by ring
    have hQ : Q_R.eval (2 / (n : ℝ)) =
        1 + 12 * (2 / (n : ℝ)) + 36 * (2 / (n : ℝ)) ^ 2 + 24 * (2 / (n : ℝ)) ^ 3 := by
      simp [Q_R]
    calc Q_R.eval (2 / (n : ℝ))
        = 1 + 12 * (2 / (n : ℝ)) + 36 * (2 / (n : ℝ)) ^ 2 + 24 * (2 / (n : ℝ)) ^ 3 := hQ
      _ ≤ 1 + 12 * (2 / (n : ℝ)) + 36 * (4 / (n : ℝ)) + 24 * (8 / (n : ℝ)) := by linarith
      _ = 360 / (n : ℝ) + 1 := by ring
      _ ≤ Real.exp (360 / (n : ℝ)) := Real.add_one_le_exp _
  have hQ_nonneg : 0 ≤ Q_R.eval (2 / (n : ℝ)) := by
    simp only [Q_R, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    positivity
  have hpow : (Q_R ^ n).eval (2 / (n : ℝ)) ≤ Real.exp 360 := by
    rw [Polynomial.eval_pow]
    calc (Q_R.eval (2 / (n : ℝ))) ^ n
        ≤ (Real.exp (360 / (n : ℝ))) ^ n := pow_le_pow_left₀ hQ_nonneg hQ_eval n
      _ = Real.exp ((n : ℝ) * (360 / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp 360 := by congr 1; field_simp
  have h2 : (Q_R ^ n).coeff K * ((2 : ℝ) ^ K / (n : ℝ) ^ K) ≤ Real.exp 360 := by
    rw [← div_pow]; exact h1.trans hpow
  have hpos : (0 : ℝ) < (2 : ℝ) ^ K / (n : ℝ) ^ K := by positivity
  calc (Q_R ^ n).coeff K
      = ((Q_R ^ n).coeff K * ((2 : ℝ) ^ K / (n : ℝ) ^ K)) * ((n : ℝ) ^ K / (2 : ℝ) ^ K) := by
        field_simp
    _ ≤ Real.exp 360 * ((n : ℝ) ^ K / (2 : ℝ) ^ K) := by gcongr
    _ = Real.exp 360 * (n : ℝ) ^ K / (2 : ℝ) ^ K := by ring

private lemma nat_pow_mul_factorial_sub_le (n : ℕ) :
    ∀ K : ℕ, K ≤ 3 * n → n ^ K * (4 * n - K).factorial ≤ (4 * n).factorial
  | 0, _ => by simp
  | K + 1, hK => by
    have hstep : n * (4 * n - (K + 1)).factorial ≤ (4 * n - K).factorial := by
      have hsub : 4 * n - K = (4 * n - (K + 1)) + 1 := by omega
      rw [hsub, Nat.factorial_succ]
      exact Nat.mul_le_mul_right _ (by omega)
    calc n ^ (K + 1) * (4 * n - (K + 1)).factorial
        = n ^ K * (n * (4 * n - (K + 1)).factorial) := by ring
      _ ≤ n ^ K * (4 * n - K).factorial := Nat.mul_le_mul_left _ hstep
      _ ≤ (4 * n).factorial := nat_pow_mul_factorial_sub_le n K (by omega)

private lemma factorial_ratio_le {n K : ℕ} (hn : 1 ≤ n) (hK : K ≤ 3 * n) :
    ((4 * n - K).factorial : ℝ) / ((4 * n).factorial : ℝ) ≤ 1 / (n : ℝ) ^ K := by
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ K := by positivity
  have hf_pos : (0 : ℝ) < ((4 * n).factorial : ℝ) := by positivity
  rw [div_le_div_iff₀ hf_pos hn_pos, one_mul, mul_comm]
  exact_mod_cast nat_pow_mul_factorial_sub_le n K hK

private noncomputable def term (n K : ℕ) : ℝ :=
  if K ≤ 3 * n then
    (P_R ^ n).coeff K * ((4 * n - K).factorial : ℝ) / ((4 * n).factorial : ℝ)
  else 0

private lemma norm_term_le {n : ℕ} (hn : 1 ≤ n) (K : ℕ) :
    ‖term n K‖ ≤ Real.exp 360 * (1 / 2 : ℝ) ^ K := by
  unfold term
  split_ifs with hK
  · rw [Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_nonneg (a := ((4 * n - K).factorial : ℝ)) (Nat.cast_nonneg _),
      abs_of_nonneg (a := ((4 * n).factorial : ℝ)) (Nat.cast_nonneg _)]
    have hcoeff : |(P_R ^ n).coeff K| ≤ Real.exp 360 * (n : ℝ) ^ K / (2 : ℝ) ^ K :=
      (coeff_abs_le_pow coeff_P_R_le_Q_R n K).trans (Q_R_pow_coeff_bound hn K)
    have hfac : ((4 * n - K).factorial : ℝ) / ((4 * n).factorial : ℝ) ≤ 1 / (n : ℝ) ^ K :=
      factorial_ratio_le hn hK
    have hn_ne : (n : ℝ) ^ K ≠ 0 := by positivity
    calc |(P_R ^ n).coeff K| * ((4 * n - K).factorial : ℝ) / ((4 * n).factorial : ℝ)
        = |(P_R ^ n).coeff K| * (((4 * n - K).factorial : ℝ) / ((4 * n).factorial : ℝ)) := by ring
      _ ≤ (Real.exp 360 * (n : ℝ) ^ K / (2 : ℝ) ^ K) * (1 / (n : ℝ) ^ K) := by
          gcongr
      _ = Real.exp 360 * (1 / 2 : ℝ) ^ K := by
          rw [one_div_pow]; field_simp
  · rw [norm_zero]; positivity

/-! ### Part 3: Termwise Limit for Each Fixed K -/

private noncomputable def R_poly : Polynomial ℝ := C 36 - C 24 * X
private noncomputable def R_abs : Polynomial ℝ := C 36 + C 24 * X

private lemma coeff_linear_abs_le :
    ∀ k : ℕ, |((1 : Polynomial ℝ) - C 12 * X).coeff k| ≤ ((1 : Polynomial ℝ) + C 12 * X).coeff k := by
  intro k
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X]
  match k with
  | 0 => norm_num
  | 1 => norm_num
  | k + 2 => simp

private lemma coeff_R_abs_le :
    ∀ k : ℕ, |R_poly.coeff k| ≤ R_abs.coeff k := by
  intro k
  unfold R_poly R_abs
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C,
    Polynomial.coeff_C_mul, Polynomial.coeff_X]
  match k with
  | 0 => norm_num
  | 1 => norm_num
  | k + 2 => simp

private lemma coeff_one_sub_12X_pow (n K : ℕ) :
    (((1 : Polynomial ℝ) - C 12 * X) ^ n).coeff K = (-12 : ℝ) ^ K * (Nat.choose n K : ℝ) := by
  have hsub : (1 : Polynomial ℝ) - C 12 * X = C (-12 : ℝ) * X + 1 := by
    simp [sub_eq_add_neg, add_comm]
  rw [hsub, add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ j : ℕ,
      ((C (-12 : ℝ) * X) ^ j * 1 ^ (n - j) * (Nat.choose n j : Polynomial ℝ)).coeff K =
        if j = K then (-12 : ℝ) ^ K * (Nat.choose n K : ℝ) else 0 := by
    intro j
    rw [one_pow, mul_one, mul_pow, ← Polynomial.C_pow,
      mul_comm _ (Nat.choose n j : Polynomial ℝ), ← mul_assoc]
    have hC : (Nat.choose n j : Polynomial ℝ) * C ((-12 : ℝ) ^ j) =
        C ((Nat.choose n j : ℝ) * (-12 : ℝ) ^ j) := by simp
    rw [hC, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : j = K
    · subst h; simp [mul_comm]
    · simp [h, Ne.symm h]
  simp_rw [hterm]
  by_cases hKn : K ≤ n
  · rw [Finset.sum_eq_single K]
    · simp
    · intro j _ hj; simp [hj]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjlt : j ≠ K := by have := Finset.mem_range.mp hj; omega
    simp [hjlt]

private lemma factorial_sub_mul_descFactorial :
    ∀ (M K : ℕ), K ≤ M → (M - K).factorial * M.descFactorial K = M.factorial
  | M, 0, _ => by simp
  | M, K + 1, hK => by
    rw [Nat.descFactorial_succ]
    have hsub : M - K = (M - (K + 1)) + 1 := by omega
    have h1 : (M - (K + 1)).factorial * (M - K) = (M - K).factorial := by
      rw [hsub, Nat.factorial_succ, mul_comm]
    calc (M - (K + 1)).factorial * ((M - K) * M.descFactorial K)
        = ((M - (K + 1)).factorial * (M - K)) * M.descFactorial K := by ring
      _ = (M - K).factorial * M.descFactorial K := by rw [h1]
      _ = M.factorial := factorial_sub_mul_descFactorial M K (by omega)

private lemma choose_mul_factorial_eq_desc (n k : ℕ) :
    n.choose k * k.factorial = n.descFactorial k := by
  by_cases h : k ≤ n
  · apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (n - k))
    calc (n - k).factorial * (n.choose k * k.factorial)
        = n.choose k * k.factorial * (n - k).factorial := by ring
      _ = n.factorial := Nat.choose_mul_factorial_mul_factorial h
      _ = (n - k).factorial * n.descFactorial k := (factorial_sub_mul_descFactorial n k h).symm
  · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul,
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]

private lemma choose_mul_factorial_ratio (K : ℕ) {n : ℕ} (hn : K ≤ n) :
    (Nat.choose n K : ℝ) * ((4 * n - K).factorial : ℝ) / ((4 * n).factorial : ℝ) =
      (1 / (K.factorial : ℝ)) *
        ∏ i ∈ Finset.range K, (((n : ℝ) - (i : ℝ)) / (4 * (n : ℝ) - (i : ℝ))) := by
  have hdesc1 : (Nat.choose n K : ℝ) * (K.factorial : ℝ) =
      ∏ i ∈ Finset.range K, ((n : ℝ) - (i : ℝ)) := by
    have hnat : Nat.choose n K * K.factorial = Nat.descFactorial n K :=
      choose_mul_factorial_eq_desc n K
    have hprod : (Nat.descFactorial n K : ℝ) = ∏ i ∈ Finset.range K, ((n : ℝ) - (i : ℝ)) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' : i ≤ n := by have := Finset.mem_range.mp hi; omega
      exact Nat.cast_sub hi'
    rw [← hprod]; exact_mod_cast hnat
  have hdesc2 : ((4 * n).factorial : ℝ) =
      ((4 * n - K).factorial : ℝ) * ∏ i ∈ Finset.range K, (4 * (n : ℝ) - (i : ℝ)) := by
    have hnat : (4 * n).factorial = (4 * n - K).factorial * Nat.descFactorial (4 * n) K :=
      (factorial_sub_mul_descFactorial (4 * n) K (by omega)).symm
    have hprod : (Nat.descFactorial (4 * n) K : ℝ) =
        ∏ i ∈ Finset.range K, (4 * (n : ℝ) - (i : ℝ)) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' : i ≤ 4 * n := by have := Finset.mem_range.mp hi; omega
      rw [Nat.cast_sub hi']; push_cast; rfl
    rw [← hprod]; exact_mod_cast hnat
  have hK_ne : (K.factorial : ℝ) ≠ 0 := by positivity
  have hfac_ne : ((4 * n - K).factorial : ℝ) ≠ 0 := by positivity
  have hprod_ne : (∏ i ∈ Finset.range K, (4 * (n : ℝ) - (i : ℝ))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    have hi' : i < K := Finset.mem_range.mp hi
    have : (i : ℝ) < 4 * (n : ℝ) := by exact_mod_cast (by omega : i < 4 * n)
    linarith
  rw [Finset.prod_div_distrib, hdesc2, ← hdesc1]
  field_simp

private lemma tendsto_j0_term (K : ℕ) :
    Tendsto (fun n : ℕ =>
      (-12 : ℝ) ^ K * (Nat.choose n K : ℝ) *
        ((4 * n - K).factorial : ℝ) / ((4 * n).factorial : ℝ))
      atTop (𝓝 ((-3 : ℝ) ^ K / (K.factorial : ℝ))) := by
  have hprod : Tendsto (fun n : ℕ =>
      ∏ i ∈ Finset.range K, (((n : ℝ) - (i : ℝ)) / (4 * (n : ℝ) - (i : ℝ))))
      atTop (𝓝 (∏ _i ∈ Finset.range K, ((1 : ℝ) / 4))) := by
    refine tendsto_finsetProd _ fun i _ => ?_
    have hinv : Tendsto (fun n : ℕ => (i : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hnum : Tendsto (fun n : ℕ => 1 - (i : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    have hden : Tendsto (fun n : ℕ => 4 - (i : ℝ) / (n : ℝ)) atTop (𝓝 (4 - 0)) :=
      tendsto_const_nhds.sub hinv
    have hdiv : Tendsto (fun n : ℕ => (1 - (i : ℝ) / (n : ℝ)) / (4 - (i : ℝ) / (n : ℝ)))
        atTop (𝓝 ((1 - 0) / (4 - 0))) := hnum.div hden (by norm_num)
    simp only [sub_zero] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (i + 1)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp
  have htarget : (-12 : ℝ) ^ K * ((1 / (K.factorial : ℝ)) *
      ∏ _i ∈ Finset.range K, ((1 : ℝ) / 4)) = (-3 : ℝ) ^ K / (K.factorial : ℝ) := by
    rw [Finset.prod_const, Finset.card_range]
    have : (-12 : ℝ) ^ K * ((1 : ℝ) / 4) ^ K = (-3 : ℝ) ^ K := by
      rw [← mul_pow]; norm_num
    calc (-12 : ℝ) ^ K * (1 / (K.factorial : ℝ) * ((1 : ℝ) / 4) ^ K)
        = ((-12 : ℝ) ^ K * ((1 : ℝ) / 4) ^ K) / (K.factorial : ℝ) := by ring
      _ = (-3 : ℝ) ^ K / (K.factorial : ℝ) := by rw [this]
  rw [← htarget]
  have hmul := (hprod.const_mul (1 / (K.factorial : ℝ))).const_mul ((-12 : ℝ) ^ K)
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop K] with n hn
  rw [← choose_mul_factorial_ratio K hn]
  ring

private lemma tendsto_higher_term (K j : ℕ) (hj : 1 ≤ j) :
    Tendsto (fun n : ℕ =>
      (Nat.choose n j : ℝ) *
        (((1 : Polynomial ℝ) - C 12 * X) ^ (n - j) * (X ^ 2 * R_poly) ^ j).coeff K *
        ((4 * n - K).factorial : ℝ) / ((4 * n).factorial : ℝ))
      atTop (𝓝 0) := by
  by_cases h2j : 2 * j ≤ K
  · let C_bd : ℝ := Real.exp 12 * (60 : ℝ) ^ j
    have hC_lim : Tendsto (fun n : ℕ => C_bd / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero_norm' ?_ hC_lim
    filter_upwards [Filter.eventually_ge_atTop (max K 1)] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right K 1) hn
    have hKn : K ≤ n := le_trans (le_max_left K 1) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
      abs_of_nonneg (a := (Nat.choose n j : ℝ)) (Nat.cast_nonneg _),
      abs_of_nonneg (a := ((4 * n - K).factorial : ℝ)) (Nat.cast_nonneg _),
      abs_of_nonneg (a := ((4 * n).factorial : ℝ)) (Nat.cast_nonneg _)]
    -- Rewrite X^(2*j) shift
    have hshift : (((1 : Polynomial ℝ) - C 12 * X) ^ (n - j) * (X ^ 2 * R_poly) ^ j).coeff K =
        (((1 : Polynomial ℝ) - C 12 * X) ^ (n - j) * R_poly ^ j).coeff (K - 2 * j) := by
      rw [mul_pow, ← pow_mul, mul_left_comm, Polynomial.coeff_X_pow_mul']
      simp [h2j]
    rw [hshift]
    -- Bound coeff via S_poly = (1 + C 12 * X)^(n - j) * R_abs^j evaluated at 1 / n
    let S_poly : Polynomial ℝ := ((1 : Polynomial ℝ) + C 12 * X) ^ (n - j) * R_abs ^ j
    have habs_le : ∀ k, |(((1 : Polynomial ℝ) - C 12 * X) ^ (n - j) * R_poly ^ j).coeff k| ≤
        S_poly.coeff k :=
      coeff_abs_le_mul (coeff_abs_le_pow coeff_linear_abs_le (n - j))
        (coeff_abs_le_pow coeff_R_abs_le j)
    have hS_nonneg : ∀ k, 0 ≤ S_poly.coeff k := fun k => coeff_nonneg_of_abs_le habs_le k
    have hr_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    have heval_le : S_poly.coeff (K - 2 * j) * (1 / (n : ℝ)) ^ (K - 2 * j) ≤
        S_poly.eval (1 / (n : ℝ)) :=
      coeff_mul_pow_le_eval hS_nonneg hr_pos.le (K - 2 * j)
    have hS_eval : S_poly.eval (1 / (n : ℝ)) ≤ C_bd := by
      have hlin : (1 + 12 * (1 / (n : ℝ))) ^ (n - j) ≤ Real.exp 12 := by
        calc (1 + 12 * (1 / (n : ℝ))) ^ (n - j)
            ≤ (1 + 12 * (1 / (n : ℝ))) ^ n :=
              pow_le_pow_right₀ (by linarith) (Nat.sub_le n j)
          _ ≤ (Real.exp (12 / (n : ℝ))) ^ n := by
              refine pow_le_pow_left₀ (by positivity) ?_ n
              have : 1 + 12 * (1 / (n : ℝ)) = 12 / (n : ℝ) + 1 := by ring
              rw [this]; exact Real.add_one_le_exp _
          _ = Real.exp ((n : ℝ) * (12 / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
          _ = Real.exp 12 := by congr 1; field_simp
      have hR : (36 + 24 * (1 / (n : ℝ))) ^ j ≤ (60 : ℝ) ^ j := by
        refine pow_le_pow_left₀ (by positivity) ?_ j
        have h1n : (1 : ℝ) / (n : ℝ) ≤ 1 := by
          rw [div_le_one hn_pos]; exact_mod_cast hn1
        linarith
      have hSe : S_poly.eval (1 / (n : ℝ)) =
          (1 + 12 * (1 / (n : ℝ))) ^ (n - j) * (36 + 24 * (1 / (n : ℝ))) ^ j := by
        simp [S_poly, R_abs]
      rw [hSe]
      exact mul_le_mul hlin hR (by positivity) (by positivity)
    have hcoeff_bd : |(((1 : Polynomial ℝ) - C 12 * X) ^ (n - j) * R_poly ^ j).coeff (K - 2 * j)| ≤
        C_bd * (n : ℝ) ^ (K - 2 * j) := by
      have h1 : S_poly.coeff (K - 2 * j) * (1 / (n : ℝ) ^ (K - 2 * j)) ≤ C_bd := by
        rw [← one_div_pow]; exact heval_le.trans hS_eval
      calc |(((1 : Polynomial ℝ) - C 12 * X) ^ (n - j) * R_poly ^ j).coeff (K - 2 * j)|
          ≤ S_poly.coeff (K - 2 * j) := habs_le (K - 2 * j)
        _ = (S_poly.coeff (K - 2 * j) * (1 / (n : ℝ) ^ (K - 2 * j))) * (n : ℝ) ^ (K - 2 * j) := by
            field_simp
        _ ≤ C_bd * (n : ℝ) ^ (K - 2 * j) := by gcongr
    have hch_bd : (Nat.choose n j : ℝ) ≤ (n : ℝ) ^ j := by
      have hnat : Nat.choose n j ≤ n ^ j :=
        calc Nat.choose n j ≤ Nat.choose n j * j.factorial :=
              Nat.le_mul_of_pos_right _ (Nat.factorial_pos j)
          _ = Nat.descFactorial n j := choose_mul_factorial_eq_desc n j
          _ ≤ n ^ j := Nat.descFactorial_le_pow n j
      exact_mod_cast hnat
    have hfac_bd : ((4 * n - K).factorial : ℝ) / ((4 * n).factorial : ℝ) ≤ 1 / (n : ℝ) ^ K :=
      factorial_ratio_le hn1 (by omega)
    have hpow_eq : (n : ℝ) ^ j * (n : ℝ) ^ (K - 2 * j) / (n : ℝ) ^ K = 1 / (n : ℝ) ^ j := by
      have hsum : j + (K - 2 * j) + j = K := by omega
      have : (n : ℝ) ^ K = (n : ℝ) ^ j * (n : ℝ) ^ (K - 2 * j) * (n : ℝ) ^ j := by
        rw [← pow_add, ← pow_add, hsum]
      rw [this]; field_simp
    have hnj : (n : ℝ) ≤ (n : ℝ) ^ j := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ j := pow_le_pow_right₀ h1 hj
    calc (Nat.choose n j : ℝ) *
            |(((1 : Polynomial ℝ) - C 12 * X) ^ (n - j) * R_poly ^ j).coeff (K - 2 * j)| *
            ((4 * n - K).factorial : ℝ) / ((4 * n).factorial : ℝ)
        = (Nat.choose n j : ℝ) *
            |(((1 : Polynomial ℝ) - C 12 * X) ^ (n - j) * R_poly ^ j).coeff (K - 2 * j)| *
            (((4 * n - K).factorial : ℝ) / ((4 * n).factorial : ℝ)) := by ring
      _ ≤ (n : ℝ) ^ j * (C_bd * (n : ℝ) ^ (K - 2 * j)) * (1 / (n : ℝ) ^ K) := by
          gcongr
      _ = C_bd * ((n : ℝ) ^ j * (n : ℝ) ^ (K - 2 * j) / (n : ℝ) ^ K) := by ring
      _ = C_bd * (1 / (n : ℝ) ^ j) := by rw [hpow_eq]
      _ = C_bd / (n : ℝ) ^ j := by ring
      _ ≤ C_bd / (n : ℝ) := by gcongr
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards with n
    have h0 : (((1 : Polynomial ℝ) - C 12 * X) ^ (n - j) * (X ^ 2 * R_poly) ^ j).coeff K = 0 := by
      rw [mul_pow, ← pow_mul, mul_left_comm, Polynomial.coeff_X_pow_mul']
      simp [h2j]
    simp [h0]

private lemma tendsto_term (K : ℕ) :
    Tendsto (fun n : ℕ => term n K) atTop (𝓝 ((-3 : ℝ) ^ K / (K.factorial : ℝ))) := by
  have hsum_higher : Tendsto (fun n : ℕ =>
      ∑ j ∈ Finset.Icc 1 K,
        (Nat.choose n j : ℝ) *
          (((1 : Polynomial ℝ) - C 12 * X) ^ (n - j) * (X ^ 2 * R_poly) ^ j).coeff K *
          ((4 * n - K).factorial : ℝ) / ((4 * n).factorial : ℝ))
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _j ∈ Finset.Icc 1 K, (0 : ℝ) := by simp
    rw [h0]
    exact tendsto_finsetSum _ fun j hj =>
      tendsto_higher_term K j (Finset.mem_Icc.mp hj).1
  have htot := (tendsto_j0_term K).add hsum_higher
  rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop K] with n hn
  have hterm : term n K = (P_R ^ n).coeff K * ((4 * n - K).factorial : ℝ) / ((4 * n).factorial : ℝ) := by
    unfold term; rw [if_pos (by omega)]
  rw [hterm]
  have hPR : P_R = X ^ 2 * R_poly + ((1 : Polynomial ℝ) - C 12 * X) := by
    unfold P_R R_poly; ring
  have hpow : (P_R ^ n).coeff K =
      (-12 : ℝ) ^ K * (Nat.choose n K : ℝ) +
        ∑ j ∈ Finset.Icc 1 K,
          (Nat.choose n j : ℝ) *
            (((1 : Polynomial ℝ) - C 12 * X) ^ (n - j) * (X ^ 2 * R_poly) ^ j).coeff K := by
    rw [hPR, add_pow, Polynomial.finsetSum_coeff]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    rw [add_comm, coeff_one_sub_12X_pow]
    congr 1
    -- Split sum over j ∈ range n (shifted by +1) into Icc 1 K plus zeros
    have hreindex : ∑ j ∈ Finset.range n,
        ((X ^ 2 * R_poly) ^ (j + 1) * ((1 : Polynomial ℝ) - C 12 * X) ^ (n - (j + 1)) *
          (Nat.choose n (j + 1) : Polynomial ℝ)).coeff K =
        ∑ j ∈ Finset.Icc 1 n,
          (Nat.choose n j : ℝ) *
            (((1 : Polynomial ℝ) - C 12 * X) ^ (n - j) * (X ^ 2 * R_poly) ^ j).coeff K := by
      refine Finset.sum_nbij (· + 1) (fun j hj => ?_) (fun _ _ _ _ h => by dsimp only at h; omega)
        (fun j hj => ?_) (fun j _ => ?_)
      · simp only [mem_range] at hj; simp only [mem_Icc]; omega
      · simp only [Finset.mem_coe, mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_coe.mpr (mem_range.mpr (by omega)), by dsimp only; omega⟩
      · rw [mul_comm ((X ^ 2 * R_poly) ^ (j + 1)), mul_comm _ (Nat.choose n (j + 1) : Polynomial ℝ)]
        have hC : (Nat.choose n (j + 1) : Polynomial ℝ) = C (Nat.choose n (j + 1) : ℝ) := by
          simp
        rw [hC, Polynomial.coeff_C_mul]
    rw [hreindex]
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hn) fun j hj hjnot => ?_).symm
    have hjK : K < j := by
      simp only [mem_Icc] at hj hjnot; omega
    have h0 : (((1 : Polynomial ℝ) - C 12 * X) ^ (n - j) * (X ^ 2 * R_poly) ^ j).coeff K = 0 := by
      rw [mul_pow, ← pow_mul, mul_left_comm, Polynomial.coeff_X_pow_mul']
      have : ¬ 2 * j ≤ K := by omega
      simp [this]
    simp [h0]
  rw [hpow, add_mul, add_div, Finset.sum_mul, Finset.sum_div]

/-! ### Part 4: Dominated Convergence and Conclusion -/

private lemma main_proof :
    Tendsto (fun n : ℕ => (OMA.S_oeis_a330266.a n : ℝ) / (Nat.factorial (4 * n) : ℝ)) atTop
      (𝓝 (Real.exp (-3))) := by
  have hdom : Summable (fun K : ℕ => Real.exp 360 * (1 / 2 : ℝ) ^ K) :=
    summable_geometric_two.mul_left (Real.exp 360)
  have htsum : Tendsto (fun n : ℕ => ∑' K : ℕ, term n K) atTop
      (𝓝 (∑' K : ℕ, (-3 : ℝ) ^ K / (K.factorial : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hdom (fun K => tendsto_term K) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn K
    exact norm_term_le hn K
  have hexp : ∑' K : ℕ, (-3 : ℝ) ^ K / (K.factorial : ℝ) = Real.exp (-3) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hexp] at htsum
  refine htsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n _
  have hfin : ∑' K : ℕ, term n K = ∑ K ∈ Finset.range (3 * n + 1), term n K := by
    refine tsum_eq_sum fun K hK => ?_
    simp only [mem_range, not_lt] at hK
    unfold term
    rw [if_neg (by omega)]
  rw [hfin]
  have ha_real : (OMA.S_oeis_a330266.a n : ℝ) =
      ∑ K ∈ Finset.range (3 * n + 1), (P_R ^ n).coeff K * ((4 * n - K).factorial : ℝ) := by
    have h := congrArg (Int.cast (R := ℝ)) (a_eq_sum_coeff_P_int n)
    simpa [coeff_P_R_pow] using h
  rw [ha_real, Finset.sum_div]
  refine Finset.sum_congr rfl fun K hK => ?_
  unfold term
  rw [if_pos (Nat.lt_succ_iff.mp (mem_range.mp hK))]

end A330266Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a330266.main :=
  A330266Proof.main_proof
