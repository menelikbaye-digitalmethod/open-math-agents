import OMAStatements.S_arxiv_2611_20784

open scoped BigOperators
open OMA.S_arxiv_2611_20784

namespace Disproof_2611_20784

/-! ### Section 1: ZMod 2 helpers, permutation parity, and order-based hypertournament builder -/

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

lemma zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  calc
    x = x + 0 := (add_zero x).symm
    _ = x + (y + y) := by rw [zmod2_add_self]
    _ = (x + y) + y := (add_assoc x y y).symm
    _ = 0 + y := by rw [h]
    _ = y := zero_add y

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

lemma natCast_zmod2 (n : ℕ) : (n : ZMod 2) = if n % 2 = 0 then 0 else 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, ih]
      by_cases hk : k % 2 = 0
      · have hk1 : (k + 1) % 2 ≠ 0 := by omega
        simp [hk, hk1]
      · have hk1 : (k + 1) % 2 = 0 := by omega
        simp [hk, hk1, zmod2_add_self]

lemma finset_erase_insert_ne {α : Type} [DecidableEq α] {a b : α} (S : Finset α)
    (hab : b ≠ a) : (insert a S).erase b = insert a (S.erase b) := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert]
  constructor
  · rintro ⟨hxb, rfl | hxS⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hxb, hxS⟩
  · rintro (rfl | ⟨hxb, hxS⟩)
    · exact ⟨hab.symm, Or.inl rfl⟩
    · exact ⟨hxb, Or.inr hxS⟩

lemma hypertournament_ext {m : ℕ} {V : Type} {H₁ H₂ : Hypertournament m V}
    (h : ∀ t : Fin m ↪ V, H₁.orient t = H₂.orient t) :
    H₁ = H₂ := by
  cases H₁
  cases H₂
  congr
  ext t
  exact h t

lemma parity_one {m : ℕ} : parity (1 : Equiv.Perm (Fin m)) = 0 := by
  simp [parity]

lemma parity_mul {m : ℕ} (p q : Equiv.Perm (Fin m)) :
    parity (p * q) = parity p + parity q := by
  simp only [parity, map_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with hp | hp <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign q) with hq | hq
  · simp [hp, hq]
  · simp [hp, hq]
  · simp [hp, hq]
  · simp [hp, hq]; decide

lemma parity_inv {m : ℕ} (p : Equiv.Perm (Fin m)) :
    parity p⁻¹ = parity p := by
  apply zmod2_eq_of_add_eq_zero
  rw [← parity_mul, inv_mul_cancel, parity_one]

lemma parity_symm {m : ℕ} (p : Equiv.Perm (Fin m)) :
    parity p.symm = parity p :=
  parity_inv p

lemma parity_swap {m : ℕ} {a b : Fin m} (hab : a ≠ b) :
    parity (Equiv.swap a b) = 1 := by
  simp only [parity, Equiv.Perm.sign_swap hab]
  decide

lemma parity_neg_one_pow :
    ∀ k : ℕ, (if (-1 : ℤˣ) ^ k = 1 then (0 : ZMod 2) else 1) = (k : ZMod 2)
  | 0 => rfl
  | k + 1 => by
      rw [pow_succ, Nat.cast_add, Nat.cast_one, ← parity_neg_one_pow k]
      rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ k) with h | h
      · simp [h]
      · simp [h]; decide

lemma parity_cycleRange {m : ℕ} (i : Fin m) :
    parity i.cycleRange = (i.val : ZMod 2) := by
  simp only [parity, Fin.sign_cycleRange]
  exact parity_neg_one_pow i.val

lemma card_image_emb {m : ℕ} {V : Type} [DecidableEq V] (t : Fin m ↪ V) :
    (Finset.univ.image t).card = m := by
  rw [Finset.card_image_of_injective _ t.injective, Finset.card_fin]

lemma image_comp_perm {m : ℕ} {V : Type} [DecidableEq V]
    (t : Fin m ↪ V) (p : Equiv.Perm (Fin m)) :
    Finset.univ.image (p.toEmbedding.trans t) = Finset.univ.image t := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding]
  exact ⟨fun ⟨i, hi⟩ => ⟨p i, hi⟩, fun ⟨j, hj⟩ => ⟨p.symm j, by simpa using hj⟩⟩

noncomputable def sortedEmb {m : ℕ} {V : Type} [LinearOrder V] (t : Fin m ↪ V) : Fin m ↪ V :=
  ((Finset.univ.image t).orderEmbOfFin (card_image_emb t)).toEmbedding

lemma sortedEmb_strictMono {m : ℕ} {V : Type} [LinearOrder V] (t : Fin m ↪ V) :
    StrictMono (sortedEmb t) :=
  ((Finset.univ.image t).orderEmbOfFin (card_image_emb t)).strictMono

lemma sortedEmb_mem_image {m : ℕ} {V : Type} [LinearOrder V] (t : Fin m ↪ V) (i : Fin m) :
    sortedEmb t i ∈ Finset.univ.image t :=
  Finset.orderEmbOfFin_mem (Finset.univ.image t) (card_image_emb t) i

noncomputable def permOfEmb {m : ℕ} {V : Type} [LinearOrder V] (t : Fin m ↪ V) :
    Equiv.Perm (Fin m) := by
  let S := Finset.univ.image t
  let f : Fin m → S := fun i => ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j hij => t.injective (Subtype.ext_iff.mp hij), ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨i, rfl⟩
  exact (Equiv.ofBijective f hf).trans (S.orderIsoOfFin (card_image_emb t)).toEquiv.symm

lemma sortedEmb_apply_permOfEmb {m : ℕ} {V : Type} [LinearOrder V]
    (t : Fin m ↪ V) (i : Fin m) :
    sortedEmb t (permOfEmb t i) = t i := by
  unfold sortedEmb permOfEmb
  let S := Finset.univ.image t
  let hS := card_image_emb t
  let x : S := ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩
  change S.orderEmbOfFin hS ((S.orderIsoOfFin hS).symm x) = (x : V)
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

lemma eq_permOfEmb_trans_sortedEmb {m : ℕ} {V : Type} [LinearOrder V] (t : Fin m ↪ V) :
    t = (permOfEmb t).toEmbedding.trans (sortedEmb t) :=
  DFunLike.ext _ _ fun i => (sortedEmb_apply_permOfEmb t i).symm

lemma permOfEmb_of_strictMono {m : ℕ} {V : Type} [LinearOrder V]
    {t : Fin m ↪ V} (ht : StrictMono t) :
    permOfEmb t = 1 := by
  have heq : (t : Fin m → V) = sortedEmb t := by
    apply Finset.orderEmbOfFin_unique (card_image_emb t)
    · intro i; exact Finset.mem_image_of_mem t (Finset.mem_univ i)
    · exact ht
  refine Equiv.ext fun i => (sortedEmb t).injective ?_
  rw [sortedEmb_apply_permOfEmb, Equiv.Perm.one_apply, ← heq]

lemma permOfEmb_comp_perm {m : ℕ} {V : Type} [LinearOrder V]
    (t : Fin m ↪ V) (p : Equiv.Perm (Fin m)) :
    permOfEmb (p.toEmbedding.trans t) = permOfEmb t * p := by
  have hsort : (sortedEmb (p.toEmbedding.trans t) : Fin m → V) = sortedEmb t := by
    apply Finset.orderEmbOfFin_unique (card_image_emb t)
    · intro i
      rw [← image_comp_perm t p]
      exact sortedEmb_mem_image (p.toEmbedding.trans t) i
    · exact sortedEmb_strictMono (p.toEmbedding.trans t)
  refine Equiv.ext fun i => (sortedEmb t).injective ?_
  have lhs := sortedEmb_apply_permOfEmb (p.toEmbedding.trans t) i
  rw [show sortedEmb (p.toEmbedding.trans t) (permOfEmb (p.toEmbedding.trans t) i) =
      sortedEmb t (permOfEmb (p.toEmbedding.trans t) i) from
      congr_fun hsort _] at lhs
  rw [lhs, Equiv.Perm.mul_apply, sortedEmb_apply_permOfEmb]
  rfl

lemma exists_perm_of_image_eq {m : ℕ} {V : Type} [LinearOrder V]
    {s s₀ : Fin m ↪ V} (h : Finset.univ.image s = Finset.univ.image s₀) :
    ∃ p : Equiv.Perm (Fin m), s = p.toEmbedding.trans s₀ := by
  have hsort : (sortedEmb s : Fin m → V) = sortedEmb s₀ := by
    apply Finset.orderEmbOfFin_unique (card_image_emb s₀)
    · intro i
      rw [← h]
      exact sortedEmb_mem_image s i
    · exact sortedEmb_strictMono s
  have hsort_emb : sortedEmb s = sortedEmb s₀ := DFunLike.ext _ _ (congr_fun hsort)
  let p : Equiv.Perm (Fin m) := (permOfEmb s₀).symm * permOfEmb s
  refine ⟨p, DFunLike.ext _ _ fun i => ?_⟩
  have hs := sortedEmb_apply_permOfEmb s i
  have hs0 := sortedEmb_apply_permOfEmb s₀ (p i)
  have hp_apply : permOfEmb s₀ (p i) = permOfEmb s i := by
    dsimp [p]
    exact Equiv.apply_symm_apply (permOfEmb s₀) (permOfEmb s i)
  rw [hp_apply] at hs0
  rw [hsort_emb] at hs
  exact hs.symm.trans hs0

lemma eq_orderEmbOfFin_of_strictMono_image {m : ℕ} {V : Type} [LinearOrder V]
    {S : Finset V} (hS : S.card = m) {e : Fin m ↪ V}
    (he : StrictMono e) (himg : Finset.univ.image e = S) :
    e = (S.orderEmbOfFin hS).toEmbedding := by
  have hfun : (e : Fin m → V) = S.orderEmbOfFin hS := by
    apply Finset.orderEmbOfFin_unique hS
    · intro i; rw [← himg]; exact Finset.mem_image_of_mem e (Finset.mem_univ i)
    · exact he
  exact DFunLike.ext _ _ (congr_fun hfun)

noncomputable def mkHyper {m : ℕ} {V : Type} [LinearOrder V] (g : Finset V → ZMod 2) :
    Hypertournament m V where
  orient t := parity (permOfEmb t) + g (Finset.univ.image t)
  alternate t p := by
    simp only [permOfEmb_comp_perm, image_comp_perm, parity_mul]
    ring

lemma mkHyper_orient_of_strictMono {m : ℕ} {V : Type} [LinearOrder V]
    (g : Finset V → ZMod 2) {t : Fin m ↪ V} (ht : StrictMono t) :
    (mkHyper g).orient t = g (Finset.univ.image t) := by
  simp [mkHyper, permOfEmb_of_strictMono ht, parity_one]

lemma hypertournament_ext_strictMono {m : ℕ} {V : Type} [LinearOrder V]
    {H₁ H₂ : Hypertournament m V}
    (h : ∀ t : Fin m ↪ V, StrictMono t → H₁.orient t = H₂.orient t) :
    H₁ = H₂ := by
  apply hypertournament_ext
  intro t
  rw [eq_permOfEmb_trans_sortedEmb t, H₁.alternate, H₂.alternate,
      h (sortedEmb t) (sortedEmb_strictMono t)]

/-! ### Section 2: Local 6-vertex 5-hypertournaments, OMA PairCancelling, and IsEven omission -/

def pullback {m : ℕ} {V W : Type} (H : Hypertournament m W) (f : V ↪ W) :
    Hypertournament m V where
  orient t := H.orient (t.trans f)
  alternate t p := H.alternate (t.trans f) p

lemma image_succAboveEmb {m : ℕ} (i : Fin (m + 1)) :
    Finset.univ.image i.succAboveEmb = {i}ᶜ := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.succAboveEmb_apply,
    Finset.mem_compl, Finset.mem_singleton]
  exact ⟨fun ⟨y, hy⟩ => hy ▸ Fin.succAbove_ne i y, Fin.exists_succAbove_eq⟩

lemma image_succAboveEmb_trans {m : ℕ} {V : Type} [DecidableEq V]
    (t : Fin (m + 1) ↪ V) (i : Fin (m + 1)) :
    Finset.univ.image (i.succAboveEmb.trans t) = (Finset.univ.image t).erase (t i) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
    Fin.succAboveEmb_apply, Finset.mem_erase, ne_eq]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨fun h => Fin.succAbove_ne i j (t.injective h), ⟨i.succAbove j, rfl⟩⟩
  · rintro ⟨hne, ⟨k, rfl⟩⟩
    have hki : k ≠ i := fun h => hne (congr_arg t h)
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
    exact ⟨j, rfl⟩

lemma eq_succAboveEmb_of_strictMono {m : ℕ} {t : Fin m ↪ Fin (m + 1)} (ht : StrictMono t) :
    ∃ i : Fin (m + 1), t = i.succAboveEmb := by
  let S := Finset.univ.image t
  have hS : S.card = m := card_image_emb t
  have hSc : Sᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hS]
    omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hSc
  have hSi : S = {i}ᶜ := by
    rw [← compl_compl S, hi]
  refine ⟨i, ?_⟩
  have h1 := eq_orderEmbOfFin_of_strictMono_image hS ht rfl
  have h2 := eq_orderEmbOfFin_of_strictMono_image hS
    (show StrictMono i.succAboveEmb from Fin.strictMono_succAbove i)
    ((image_succAboveEmb i).trans hSi.symm)
  exact h1.trans h2.symm

lemma ext_succAbove {m : ℕ} {X Y : Hypertournament m (Fin (m + 1))}
    (h : ∀ i : Fin (m + 1), X.orient i.succAboveEmb = Y.orient i.succAboveEmb) :
    X = Y := by
  apply hypertournament_ext_strictMono
  intro t ht
  obtain ⟨i, rfl⟩ := eq_succAboveEmb_of_strictMono ht
  exact h i

def tVec {m : ℕ} (X : Hypertournament m (Fin (m + 1))) (i : Fin (m + 1)) : ZMod 2 :=
  X.orient i.succAboveEmb + (i.val : ZMod 2)

lemma ext_tVec {m : ℕ} {X Y : Hypertournament m (Fin (m + 1))}
    (h : ∀ i : Fin (m + 1), tVec X i = tVec Y i) :
    X = Y := by
  apply ext_succAbove
  intro i
  have hi := h i
  unfold tVec at hi
  calc
    X.orient i.succAboveEmb
        = (X.orient i.succAboveEmb + (i.val : ZMod 2)) + (i.val : ZMod 2) := by
            rw [add_assoc, zmod2_add_self, add_zero]
    _ = (Y.orient i.succAboveEmb + (i.val : ZMod 2)) + (i.val : ZMod 2) := by rw [hi]
    _ = Y.orient i.succAboveEmb := by
            rw [add_assoc, zmod2_add_self, add_zero]

lemma tVec_pullback {m : ℕ} (X : Hypertournament m (Fin (m + 1)))
    (π : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1)) :
    tVec (pullback X π.toEmbedding) i = tVec X (π i) + parity π := by
  let σ : Equiv.Perm (Fin (m + 1)) := (π i).cycleRange * π * i.cycleRange.symm
  have hσ0 : σ 0 = 0 := by
    simp [σ, Equiv.Perm.mul_apply]
  let q : Equiv.Perm (Fin m) := (Equiv.Perm.decomposeFin σ).2
  have hσ_decomp : σ = Equiv.Perm.decomposeFin.symm (0, q) := by
    have h1 : (Equiv.Perm.decomposeFin σ).1 = 0 := by
      have := Equiv.Perm.decomposeFin_symm_apply_zero
        (Equiv.Perm.decomposeFin σ).1 (Equiv.Perm.decomposeFin σ).2
      rw [Prod.mk.eta, Equiv.symm_apply_apply] at this
      exact this.symm.trans hσ0
    conv_lhs => rw [← Equiv.symm_apply_apply Equiv.Perm.decomposeFin σ]
    congr 1
    exact Prod.ext h1 rfl
  have hemb : i.succAboveEmb.trans π.toEmbedding = q.toEmbedding.trans (π i).succAboveEmb := by
    refine DFunLike.ext _ _ fun j => ((π i).cycleRange).injective ?_
    have lhs : (π i).cycleRange (π (i.succAbove j)) = σ j.succ := by
      simp [σ, Equiv.Perm.mul_apply]
    have rhs : σ j.succ = (π i).cycleRange ((π i).succAbove (q j)) := by
      rw [hσ_decomp, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self,
          Equiv.refl_apply, Fin.cycleRange_succAbove]
    exact lhs.trans rhs
  have hpar : parity q = ((π i).val : ZMod 2) + parity π + (i.val : ZMod 2) := by
    have hsign : Equiv.Perm.sign σ = Equiv.Perm.sign q := by
      rw [hσ_decomp, Equiv.Perm.decomposeFin.symm_sign]
      simp
    have hpar_σ : parity σ = parity q := by
      simp [parity, hsign]
    rw [← hpar_σ]
    simp only [σ, parity_mul, parity_cycleRange, parity_symm]
  unfold tVec pullback
  simp only
  rw [hemb, X.alternate, hpar]
  calc
    X.orient (π i).succAboveEmb + (((π i).val : ZMod 2) + parity π + (i.val : ZMod 2)) +
        (i.val : ZMod 2)
        = (X.orient (π i).succAboveEmb + ((π i).val : ZMod 2) + parity π) +
            ((i.val : ZMod 2) + (i.val : ZMod 2)) := by ring
    _ = X.orient (π i).succAboveEmb + ((π i).val : ZMod 2) + parity π := by
            rw [zmod2_add_self, add_zero]

def gB0 (S : Finset (Fin 6)) : ZMod 2 :=
  ∑ x ∈ Sᶜ, (x.val : ZMod 2)

def gB2 (S : Finset (Fin 6)) : ZMod 2 :=
  ∑ x ∈ Sᶜ, ((if x.val < 2 then (1 : ZMod 2) else 0) + (x.val : ZMod 2))

noncomputable def B0_hyper : Hypertournament 5 (Fin 6) := mkHyper gB0
noncomputable def B2_hyper : Hypertournament 5 (Fin 6) := mkHyper gB2

noncomputable def B0 : FiniteHypertournament 5 := ⟨6, B0_hyper⟩
noncomputable def B2 : FiniteHypertournament 5 := ⟨6, B2_hyper⟩

lemma B0_orient_succAbove (i : Fin 6) :
    B0.2.orient i.succAboveEmb = (i.val : ZMod 2) := by
  have hsm : StrictMono i.succAboveEmb := Fin.strictMono_succAbove i
  have h := mkHyper_orient_of_strictMono gB0 hsm
  unfold gB0 at h
  rw [image_succAboveEmb, compl_compl, Finset.sum_singleton] at h
  exact h

lemma B2_orient_succAbove (i : Fin 6) :
    B2.2.orient i.succAboveEmb = (if i.val < 2 then (1 : ZMod 2) else 0) + (i.val : ZMod 2) := by
  have hsm : StrictMono i.succAboveEmb := Fin.strictMono_succAbove i
  have h := mkHyper_orient_of_strictMono gB2 hsm
  unfold gB2 at h
  rw [image_succAboveEmb, compl_compl, Finset.sum_singleton] at h
  exact h

lemma tVec_B0 (i : Fin 6) : tVec B0.2 i = 0 := by
  unfold tVec
  rw [B0_orient_succAbove, zmod2_add_self]

lemma tVec_B2 (i : Fin 6) : tVec B2.2 i = if i.val < 2 then 1 else 0 := by
  unfold tVec
  rw [B2_orient_succAbove, add_assoc, zmod2_add_self, add_zero]

lemma sum_fin6_val : (∑ i : Fin 6, (i.val : ZMod 2)) = 1 := by
  rw [Fin.sum_univ_six]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 6).val = 3 from rfl,
    show (4 : Fin 6).val = 4 from rfl,
    show (5 : Fin 6).val = 5 from rfl, natCast_zmod2]
  decide

lemma sum_B0_facets : (∑ i : Fin 6, B0.2.orient i.succAboveEmb) = 1 := by
  simp only [B0_orient_succAbove]
  exact sum_fin6_val

lemma sum_B2_facets : (∑ i : Fin 6, B2.2.orient i.succAboveEmb) = 1 := by
  simp only [B2_orient_succAbove]
  rw [Finset.sum_add_distrib, sum_fin6_val, Fin.sum_univ_six]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 6).val = 3 from rfl,
    show (4 : Fin 6).val = 4 from rfl,
    show (5 : Fin 6).val = 5 from rfl]
  decide

lemma link_perm_exists {u v : Fin 6} (huv : u ≠ v) :
    ∃ (y : Fin 4 ↪o Fin 6) (π : Equiv.Perm (Fin 6)),
      π 0 = u ∧ π 1 = v ∧ (∀ j : Fin 4, π ⟨j.val + 2, by omega⟩ = y j) := by
  let R : Finset (Fin 6) := ({u, v}ᶜ : Finset (Fin 6))
  have hR : R.card = 4 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair huv]
  let y : Fin 4 ↪o Fin 6 := R.orderEmbOfFin hR
  let f : Fin 6 → Fin 6 := fun i =>
    if i.val = 0 then u
    else if i.val = 1 then v
    else y ⟨i.val - 2, by omega⟩
  have hsurj : Function.Surjective f := by
    intro x
    by_cases hxu : x = u
    · exact ⟨0, by simp [f, hxu]⟩
    · by_cases hxv : x = v
      · exact ⟨1, by simp [f, hxv]⟩
      · have hxR : x ∈ R := by
          simp [R, hxu, hxv]
        have hxImg : x ∈ Finset.univ.image y.toEmbedding := by
          have heq : Finset.univ.image y.toEmbedding = R := by
            simp [y, Finset.image_orderEmbOfFin_univ]
          rwa [heq]
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxImg
        refine ⟨⟨j.val + 2, by omega⟩, ?_⟩
        simp [f]
  refine ⟨y, Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hsurj), ?_, ?_, ?_⟩
  · simp [f]
  · simp [f]
  · intro j; simp [f]

def linkEmb (π : Equiv.Perm (Fin 6)) (j : Fin 4) : Fin 5 ↪ Fin 6 :=
  (⟨j.val + 2, by omega⟩ : Fin 6).succAboveEmb.trans π.toEmbedding

lemma link_emb_props {u v : Fin 6} {y : Fin 4 ↪o Fin 6} {π : Equiv.Perm (Fin 6)}
    (h0 : π 0 = u) (h1 : π 1 = v) (hy : ∀ j : Fin 4, π ⟨j.val + 2, by omega⟩ = y j)
    (X : Hypertournament 5 (Fin 6)) (j : Fin 4) :
    linkEmb π j 0 = u ∧ linkEmb π j 1 = v ∧
    (∀ a b : Fin 5, 2 ≤ a.val → a < b → linkEmb π j a < linkEmb π j b) ∧
    X.orient (linkEmb π j) = tVec X (y j) + parity π + (j.val : ZMod 2) := by
  let idx : Fin 6 := ⟨j.val + 2, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change π (idx.succAbove 0) = u
    have : idx.succAbove 0 = 0 :=
      Fin.succAbove_of_castSucc_lt idx 0 (Fin.lt_def.mpr (by dsimp [idx]; omega))
    rw [this, h0]
  · change π (idx.succAbove 1) = v
    have : idx.succAbove 1 = 1 :=
      Fin.succAbove_of_castSucc_lt idx 1 (Fin.lt_def.mpr (by dsimp [idx]; omega))
    rw [this, h1]
  · intro a b ha hab
    change π (idx.succAbove a) < π (idx.succAbove b)
    have hlt : idx.succAbove a < idx.succAbove b := Fin.strictMono_succAbove idx hab
    have ha2 : 2 ≤ (idx.succAbove a).val := by
      by_cases h : a.castSucc < idx
      · rw [Fin.succAbove_of_castSucc_lt idx a h]; exact ha
      · rw [Fin.succAbove_of_le_castSucc idx a (le_of_not_gt h)]
        simp only [Fin.val_succ]; omega
    have hb2 : 2 ≤ (idx.succAbove b).val := le_trans ha2 (le_of_lt hlt)
    let ja : Fin 4 := ⟨(idx.succAbove a).val - 2, by omega⟩
    let jb : Fin 4 := ⟨(idx.succAbove b).val - 2, by omega⟩
    have hja : idx.succAbove a = ⟨ja.val + 2, by omega⟩ := by ext; dsimp [ja]; omega
    have hjb : idx.succAbove b = ⟨jb.val + 2, by omega⟩ := by ext; dsimp [jb]; omega
    rw [hja, hjb, hy ja, hy jb]
    exact y.strictMono (Fin.lt_def.mpr (by dsimp [ja, jb]; omega))
  · have hpull := tVec_pullback X π idx
    unfold tVec at hpull
    have hπidx : π idx = y j := hy j
    rw [hπidx] at hpull
    have hcast : (idx.val : ZMod 2) = (j.val : ZMod 2) := by
      rw [natCast_zmod2, natCast_zmod2]
      dsimp [idx]
      have : (j.val + 2) % 2 = j.val % 2 := by omega
      rw [this]
    unfold linkEmb tVec
    change (pullback X π.toEmbedding).orient idx.succAboveEmb = _
    calc
      (pullback X π.toEmbedding).orient idx.succAboveEmb
          = ((pullback X π.toEmbedding).orient idx.succAboveEmb + (idx.val : ZMod 2)) +
              (idx.val : ZMod 2) := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = (X.orient (y j).succAboveEmb + ((y j).val : ZMod 2) + parity π) +
              (idx.val : ZMod 2) := by rw [hpull]
      _ = X.orient (y j).succAboveEmb + ((y j).val : ZMod 2) + parity π + (j.val : ZMod 2) := by
              rw [hcast]

lemma pairCancelling_B0 : PairCancelling (n := 2) B0 := by
  refine ⟨by decide, fun u v huv _order => ?_⟩
  obtain ⟨y, π, h0, h1, hy⟩ := link_perm_exists huv
  have p0 := link_emb_props h0 h1 hy B0.2 0
  have p1 := link_emb_props h0 h1 hy B0.2 1
  refine ⟨linkEmb π 0, linkEmb π 1, p0.1, p0.2.1, p1.1, p1.2.1, p0.2.2.1, p1.2.2.1, ?_⟩
  rw [p0.2.2.2, p1.2.2.2, tVec_B0, tVec_B0]
  intro heq
  simp only [zero_add, Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one] at heq
  exact absurd (add_left_cancel heq) (by decide)

lemma pairCancelling_B2 : PairCancelling (n := 2) B2 := by
  refine ⟨by decide, fun u v huv _order => ?_⟩
  obtain ⟨y, π, h0, h1, hy⟩ := link_perm_exists huv
  have p0 := link_emb_props h0 h1 hy B2.2 0
  have p1 := link_emb_props h0 h1 hy B2.2 1
  have p2 := link_emb_props h0 h1 hy B2.2 2
  by_contra! hall
  have e01 : B2.2.orient (linkEmb π 0) = B2.2.orient (linkEmb π 1) :=
    hall (linkEmb π 0) (linkEmb π 1) p0.1 p0.2.1 p1.1 p1.2.1 p0.2.2.1 p1.2.2.1
  have e12 : B2.2.orient (linkEmb π 1) = B2.2.orient (linkEmb π 2) :=
    hall (linkEmb π 1) (linkEmb π 2) p1.1 p1.2.1 p2.1 p2.2.1 p1.2.2.1 p2.2.2.1
  rw [p0.2.2.2, p1.2.2.2, tVec_B2, tVec_B2] at e01
  rw [p1.2.2.2, p2.2.2.2, tVec_B2, tVec_B2] at e12
  have h01 : (y 0).val < (y 1).val := y.strictMono (by decide : (0 : Fin 4) < 1)
  have h12 : (y 1).val < (y 2).val := y.strictMono (by decide : (1 : Fin 4) < 2)
  by_cases hy1 : (y 1).val < 2
  · have hy0 : (y 0).val < 2 := lt_trans h01 hy1
    simp only [hy0, hy1, ↓reduceIte, Fin.val_zero, Nat.cast_zero, Fin.val_one,
      Nat.cast_one] at e01
    have h0_eq_1 : (0 : ZMod 2) = 1 := add_left_cancel e01
    exact absurd h0_eq_1 (by decide)
  · have hy2 : ¬ (y 2).val < 2 := by omega
    have h2z : (((2 : Fin 4).val : ℕ) : ZMod 2) = 0 := by rw [natCast_zmod2]; simp
    simp only [hy1, hy2, ↓reduceIte, zero_add, Fin.val_one, Nat.cast_one, h2z] at e12
    have h1_eq_0 : (1 : ZMod 2) = 0 := add_left_cancel e12
    exact absurd h1_eq_0 (by decide)

lemma perm_of_card_two {S : Finset (Fin 6)} (hS : S.card = 2) :
    ∃ π : Equiv.Perm (Fin 6), ∀ i : Fin 6, π i ∈ S ↔ i.val < 2 := by
  have hSc : Sᶜ.card = 4 := by
    rw [Finset.card_compl, Fintype.card_fin, hS]
  let e1 : Fin 2 ↪o Fin 6 := S.orderEmbOfFin hS
  let e2 : Fin 4 ↪o Fin 6 := Sᶜ.orderEmbOfFin hSc
  let f : Fin 6 → Fin 6 := fun i =>
    if h : i.val < 2 then e1 ⟨i.val, h⟩ else e2 ⟨i.val - 2, by omega⟩
  have hsurj : Function.Surjective f := by
    intro x
    by_cases hx : x ∈ S
    · have hxImg : x ∈ Finset.univ.image e1.toEmbedding := by
        have heq : Finset.univ.image e1.toEmbedding = S := by
          simp [e1, Finset.image_orderEmbOfFin_univ]
        rwa [heq]
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxImg
      refine ⟨⟨j.val, by omega⟩, ?_⟩
      dsimp only [f]
      rw [dif_pos j.isLt]
      rfl
    · have hxc : x ∈ Sᶜ := Finset.mem_compl.mpr hx
      have hxImg : x ∈ Finset.univ.image e2.toEmbedding := by
        have heq : Finset.univ.image e2.toEmbedding = Sᶜ := by
          simp [e2, Finset.image_orderEmbOfFin_univ]
        rwa [heq]
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxImg
      refine ⟨⟨j.val + 2, by omega⟩, ?_⟩
      have hnot : ¬ j.val + 2 < 2 := by omega
      dsimp only [f]
      rw [dif_neg hnot]
      have hj_eq : (⟨j.val + 2 - 2, by omega⟩ : Fin 4) = j := by ext; simp
      rw [hj_eq]
      rfl
  refine ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hsurj), fun i => ?_⟩
  change f i ∈ S ↔ i.val < 2
  by_cases hi : i.val < 2
  · simp only [f, hi, ↓reduceDIte, iff_true]
    exact Finset.orderEmbOfFin_mem S hS ⟨i.val, hi⟩
  · simp only [f, hi, ↓reduceDIte, iff_false]
    exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ hSc ⟨i.val - 2, by omega⟩)

lemma ite_swap23_lt_two (i : Fin 6) :
    (if (Equiv.swap (2 : Fin 6) 3 i).val < 2 then (1 : ZMod 2) else 0) =
      if i.val < 2 then 1 else 0 := by
  fin_cases i <;> decide

lemma embeds_B0_or_B2_of_odd_fin6 {X : Hypertournament 5 (Fin 6)}
    (hodd : (∑ i : Fin 6, X.orient i.succAboveEmb) ≠ 0) :
    Embeds B0 X ∨ Embeds B2 X := by
  have hsum1 : (∑ i : Fin 6, X.orient i.succAboveEmb) = 1 := by
    rcases zmod2_eq_zero_or_one (∑ i : Fin 6, X.orient i.succAboveEmb) with h0 | h1
    · exact absurd h0 hodd
    · exact h1
  have htVec_sum : (∑ i : Fin 6, tVec X i) = 0 := by
    unfold tVec
    rw [Finset.sum_add_distrib, hsum1, sum_fin6_val]
    decide
  let Ones : Finset (Fin 6) := Finset.univ.filter (fun i => tVec X i = 1)
  have htVec_ite : ∀ i : Fin 6, tVec X i = if i ∈ Ones then 1 else 0 := by
    intro i
    rcases zmod2_eq_zero_or_one (tVec X i) with h0 | h1
    · have hnot : i ∉ Ones := by simp [Ones, h0]
      simp [hnot, h0]
    · have hmem : i ∈ Ones := by simp [Ones, h1]
      simp [hmem, h1]
  have hcard_zmod : (Ones.card : ZMod 2) = 0 := by
    have : (∑ i : Fin 6, tVec X i) = (Ones.card : ZMod 2) := by
      simp_rw [htVec_ite]
      simp
    exact this.symm.trans htVec_sum
  have hcard_even : Ones.card % 2 = 0 := by
    rw [natCast_zmod2] at hcard_zmod
    by_contra hrem
    simp [hrem] at hcard_zmod
  have hcard_le : Ones.card ≤ 6 := by
    simpa using Finset.card_le_univ Ones
  have hcases : Ones.card = 0 ∨ Ones.card = 2 ∨ Ones.card = 4 ∨ Ones.card = 6 := by
    omega
  rcases hcases with hc0 | hc2 | hc4 | hc6
  · left
    have hempty : Ones = ∅ := Finset.card_eq_zero.mp hc0
    have hX : B0.2 = X := ext_tVec fun i => by rw [tVec_B0, htVec_ite, hempty]; simp
    exact ⟨Function.Embedding.refl _, fun t => by rw [hX]; rfl⟩
  · right
    obtain ⟨π, hπ⟩ := perm_of_card_two hc2
    have hπ_val : ∀ i : Fin 6, tVec X (π i) = tVec B2.2 i := by
      intro i
      rw [htVec_ite, tVec_B2]
      by_cases hi : i.val < 2
      · simp [hi, (hπ i).mpr hi]
      · simp [hi, mt (hπ i).mp hi]
    rcases zmod2_eq_zero_or_one (parity π) with hp0 | hp1
    · have hB2 : B2.2 = pullback X π.toEmbedding := ext_tVec fun i => by
        rw [tVec_pullback, hπ_val, hp0, add_zero]
      exact ⟨π.toEmbedding, fun t => by rw [hB2]; rfl⟩
    · let π' : Equiv.Perm (Fin 6) := π * Equiv.swap 2 3
      have hB2 : B2.2 = pullback X π'.toEmbedding := ext_tVec fun i => by
        rw [tVec_pullback]
        change tVec B2.2 i = tVec X (π (Equiv.swap 2 3 i)) + parity (π * Equiv.swap 2 3)
        rw [hπ_val, parity_mul, hp1, parity_swap (by decide : (2 : Fin 6) ≠ 3), zmod2_add_self,
            add_zero, tVec_B2, tVec_B2, ite_swap23_lt_two]
      exact ⟨π'.toEmbedding, fun t => by rw [hB2]; rfl⟩
  · right
    have hc2' : Onesᶜ.card = 2 := by
      rw [Finset.card_compl, Fintype.card_fin, hc4]
    obtain ⟨π, hπ⟩ := perm_of_card_two hc2'
    have hπ_val : ∀ i : Fin 6, tVec X (π i) = tVec B2.2 i + 1 := by
      intro i
      rw [htVec_ite, tVec_B2]
      by_cases hi : i.val < 2
      · have hnot : π i ∉ Ones := Finset.mem_compl.mp ((hπ i).mpr hi)
        simp [hi, hnot, zmod2_add_self]
      · have hmem : π i ∈ Ones := by
          by_contra hnot
          exact hi ((hπ i).mp (Finset.mem_compl.mpr hnot))
        simp [hi, hmem]
    rcases zmod2_eq_zero_or_one (parity π) with hp0 | hp1
    · let π' : Equiv.Perm (Fin 6) := π * Equiv.swap 2 3
      have hB2 : B2.2 = pullback X π'.toEmbedding := ext_tVec fun i => by
        rw [tVec_pullback]
        change tVec B2.2 i = tVec X (π (Equiv.swap 2 3 i)) + parity (π * Equiv.swap 2 3)
        rw [hπ_val, parity_mul, hp0, zero_add, parity_swap (by decide : (2 : Fin 6) ≠ 3),
            add_assoc, zmod2_add_self, add_zero, tVec_B2, tVec_B2, ite_swap23_lt_two]
      exact ⟨π'.toEmbedding, fun t => by rw [hB2]; rfl⟩
    · have hB2 : B2.2 = pullback X π.toEmbedding := ext_tVec fun i => by
        rw [tVec_pullback, hπ_val, hp1, add_assoc, zmod2_add_self, add_zero]
      exact ⟨π.toEmbedding, fun t => by rw [hB2]; rfl⟩
  · left
    have huniv : Ones = Finset.univ := Finset.eq_univ_of_card Ones hc6
    let π : Equiv.Perm (Fin 6) := Equiv.swap 0 1
    have hB0 : B0.2 = pullback X π.toEmbedding := ext_tVec fun i => by
      rw [tVec_B0, tVec_pullback, htVec_ite, huniv, parity_swap (by decide : (0 : Fin 6) ≠ 1)]
      simp [zmod2_add_self]
    exact ⟨π.toEmbedding, fun t => by rw [hB0]; rfl⟩

lemma isEven_iff_omits_B0_B2 (A : FiniteHypertournament 5) :
    IsEven A.2 ↔ (¬ Embeds B0 A.2 ∧ ¬ Embeds B2 A.2) := by
  constructor
  · intro hEven
    refine ⟨?_, ?_⟩
    · rintro ⟨f, hf⟩
      have h0 := hEven f
      have heq : ∀ i : Fin 6, A.2.orient (i.succAboveEmb.trans f) = B0.2.orient i.succAboveEmb :=
        fun i => hf i.succAboveEmb
      simp_rw [heq] at h0
      rw [sum_B0_facets] at h0
      exact absurd h0 (by decide)
    · rintro ⟨f, hf⟩
      have h0 := hEven f
      have heq : ∀ i : Fin 6, A.2.orient (i.succAboveEmb.trans f) = B2.2.orient i.succAboveEmb :=
        fun i => hf i.succAboveEmb
      simp_rw [heq] at h0
      rw [sum_B2_facets] at h0
      exact absurd h0 (by decide)
  · rintro ⟨hno0, hno2⟩ t
    by_contra hne
    have hpull : ¬ Embeds B0 (pullback A.2 t) ∧ ¬ Embeds B2 (pullback A.2 t) := by
      refine ⟨?_, ?_⟩
      · rintro ⟨g, hg⟩; exact hno0 ⟨g.trans t, fun s => hg s⟩
      · rintro ⟨g, hg⟩; exact hno2 ⟨g.trans t, fun s => hg s⟩
    rcases embeds_B0_or_B2_of_odd_fin6 (X := pullback A.2 t) hne with h0 | h2
    · exact hpull.1 h0
    · exact hpull.2 h2

/-! ### Section 3: Coboundary, potentials, and switching for even 5-hypertournaments -/

def coboundary4 {V : Type} (Ψ : Hypertournament 4 V) : Hypertournament 5 V where
  orient t := ∑ i : Fin 5, Ψ.orient (i.succAboveEmb.trans t)
  alternate t p := by
    let X : Hypertournament 4 (Fin 5) := pullback Ψ t
    have hsum : (∑ i : Fin 5, tVec (pullback X p.toEmbedding) i) =
        ∑ i : Fin 5, (tVec X (p i) + parity p) :=
      Finset.sum_congr rfl fun i _ => tVec_pullback X p i
    rw [Finset.sum_add_distrib, Equiv.sum_comp p (tVec X), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin] at hsum
    have h5 : (5 : ℕ) • parity p = parity p := by
      rw [nsmul_eq_mul, natCast_zmod2]
      simp
    rw [h5] at hsum
    unfold tVec at hsum
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hcancel : (∑ i : Fin 5, (pullback X p.toEmbedding).orient i.succAboveEmb) =
        (∑ i : Fin 5, X.orient i.succAboveEmb) + parity p := by
      have := congr_arg (· + ∑ i : Fin 5, (i.val : ZMod 2)) hsum
      calc
        (∑ i : Fin 5, (pullback X p.toEmbedding).orient i.succAboveEmb)
            = ((∑ i : Fin 5, (pullback X p.toEmbedding).orient i.succAboveEmb) +
                ∑ i : Fin 5, (i.val : ZMod 2)) + ∑ i : Fin 5, (i.val : ZMod 2) := by
                  rw [add_assoc, zmod2_add_self, add_zero]
        _ = ((∑ i : Fin 5, X.orient i.succAboveEmb) + ∑ i : Fin 5, (i.val : ZMod 2) +
                parity p) + ∑ i : Fin 5, (i.val : ZMod 2) := this
        _ = ((∑ i : Fin 5, X.orient i.succAboveEmb) + parity p) +
                ((∑ i : Fin 5, (i.val : ZMod 2)) + ∑ i : Fin 5, (i.val : ZMod 2)) := by ring
        _ = (∑ i : Fin 5, X.orient i.succAboveEmb) + parity p := by
                rw [zmod2_add_self, add_zero]
    exact hcancel

lemma isEven_coboundary4 {V : Type} (Ψ : Hypertournament 4 V) : IsEven (coboundary4 Ψ) := by
  intro t
  change ∑ i : Fin 6, ∑ j : Fin 5, Ψ.orient (j.succAboveEmb.trans (i.succAboveEmb.trans t)) = 0
  rw [← Fintype.sum_prod_type']
  let f : Fin 6 × Fin 5 → ZMod 2 := fun x =>
    Ψ.orient ((x.2.succAboveEmb.trans x.1.succAboveEmb).trans t)
  change ∑ x : Fin 6 × Fin 5, f x = 0
  let posPairs : Finset (Fin 6 × Fin 5) := Finset.univ.filter (fun x => x.2.val < x.1.val)
  let negPairs : Finset (Fin 6 × Fin 5) := Finset.univ.filter (fun x => ¬ x.2.val < x.1.val)
  have hsplit : (∑ x : Fin 6 × Fin 5, f x) =
      (∑ x ∈ posPairs, f x) + (∑ x ∈ negPairs, f x) := by
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Fin 6 × Fin 5 => x.2.val < x.1.val) f).symm
  rw [hsplit]
  let swapPair : Fin 6 × Fin 5 → Fin 6 × Fin 5 := fun x =>
    if h : x.2.val < x.1.val then
      (⟨x.2.val, by omega⟩, ⟨x.1.val - 1, by omega⟩)
    else
      (⟨x.2.val + 1, by omega⟩, ⟨x.1.val, by omega⟩)
  have hbij : (∑ x ∈ posPairs, f x) = ∑ y ∈ negPairs, f y := by
    refine Finset.sum_nbij swapPair ?_ ?_ ?_ ?_
    · intro x hx
      have hlt : x.2.val < x.1.val := (Finset.mem_filter.mp hx).2
      simp only [negPairs, Finset.mem_filter, Finset.mem_univ, true_and, swapPair, hlt, ↓reduceDIte]
      omega
    · intro x1 hx1 x2 hx2 heq
      have h1 : x1.2.val < x1.1.val := (Finset.mem_filter.mp hx1).2
      have h2 : x2.2.val < x2.1.val := (Finset.mem_filter.mp hx2).2
      simp only [swapPair, h1, h2, ↓reduceDIte, Prod.mk.injEq, Fin.ext_iff] at heq
      ext <;> omega
    · intro y hy
      have hge : ¬ y.2.val < y.1.val := (Finset.mem_filter.mp hy).2
      let x : Fin 6 × Fin 5 := (⟨y.2.val + 1, by omega⟩, ⟨y.1.val, by omega⟩)
      have hx : x ∈ posPairs := by
        simp only [posPairs, Finset.mem_filter, Finset.mem_univ, true_and, x]
        omega
      refine ⟨x, hx, ?_⟩
      have hlt : x.2.val < x.1.val := (Finset.mem_filter.mp hx).2
      simp only [swapPair, hlt, ↓reduceDIte, x]
      ext <;> simp
    · intro x hx
      have hlt : x.2.val < x.1.val := (Finset.mem_filter.mp hx).2
      dsimp only [f]
      congr 2
      refine DFunLike.ext _ _ fun k => ?_
      simp only [Function.Embedding.trans_apply, Fin.succAboveEmb_apply, swapPair, hlt, ↓reduceDIte]
      let i' : Fin 6 := ⟨x.2.val, by omega⟩
      let j' : Fin 5 := ⟨x.1.val - 1, by omega⟩
      change x.1.succAbove (x.2.succAbove k) = i'.succAbove (j'.succAbove k)
      ext
      by_cases hk1 : k.val < x.2.val
      · have a1 : x.2.succAbove k = ⟨k.val, by omega⟩ := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by change k.val < x.2.val; exact hk1))]
          rfl
        have a2 : x.1.succAbove ⟨k.val, by omega⟩ = ⟨k.val, by omega⟩ := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by change k.val < x.1.val; omega))]
          rfl
        have b1 : j'.succAbove k = ⟨k.val, by omega⟩ := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by change k.val < j'.val; dsimp [j']; omega))]
          rfl
        have b2 : i'.succAbove ⟨k.val, by omega⟩ = ⟨k.val, by omega⟩ := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by change k.val < i'.val; dsimp [i']; omega))]
          rfl
        rw [a1, a2, b1, b2]
      · have a1 : x.2.succAbove k = k.succ :=
          Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by change x.2.val ≤ k.val; omega))
        rw [a1]
        by_cases hk2 : k.val + 1 < x.1.val
        · have a2 : x.1.succAbove k.succ = ⟨k.val + 1, by omega⟩ := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by change k.val + 1 < x.1.val; exact hk2))]
            rfl
          have b1 : j'.succAbove k = ⟨k.val, by omega⟩ := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by change k.val < j'.val; dsimp [j']; omega))]
            rfl
          have b2 : i'.succAbove ⟨k.val, by omega⟩ = ⟨k.val + 1, by omega⟩ := by
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by change i'.val ≤ k.val; dsimp [i']; omega))]
            rfl
          rw [a2, b1, b2]
        · have a2 : x.1.succAbove k.succ = k.succ.succ :=
            Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by change x.1.val ≤ k.val + 1; omega))
          have b1 : j'.succAbove k = k.succ :=
            Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by change j'.val ≤ k.val; dsimp [j']; omega))
          have b2 : i'.succAbove k.succ = k.succ.succ :=
            Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by change i'.val ≤ k.val + 1; dsimp [i']; omega))
          rw [a2, b1, b2]
  rw [← hbij, zmod2_add_self]

lemma exists_potential_of_isEven {m : ℕ} (H : Hypertournament 5 (Fin (m + 1)))
    (hEven : IsEven H) :
    ∃ ψ : Hypertournament 4 (Fin (m + 1)), coboundary4 ψ = H := by
  let v0 : Fin (m + 1) := 0
  let gPsi : Finset (Fin (m + 1)) → ZMod 2 := fun S =>
    if hS : S.card = 4 ∧ v0 ∉ S then
      H.orient ((insert v0 S).orderEmbOfFin
        (by rw [Finset.card_insert_of_notMem hS.2, hS.1])).toEmbedding
    else 0
  let ψ : Hypertournament 4 (Fin (m + 1)) := mkHyper gPsi
  refine ⟨ψ, hypertournament_ext_strictMono fun t ht => ?_⟩
  let T : Finset (Fin (m + 1)) := Finset.univ.image t
  have hT : T.card = 5 := card_image_emb t
  have hterm : ∀ i : Fin 5, ψ.orient (i.succAboveEmb.trans t) = gPsi (T.erase (t i)) := by
    intro i
    have hsm : StrictMono (i.succAboveEmb.trans t) := ht.comp (Fin.strictMono_succAbove i)
    have h := mkHyper_orient_of_strictMono gPsi hsm
    rw [image_succAboveEmb_trans] at h
    exact h
  change (∑ i : Fin 5, ψ.orient (i.succAboveEmb.trans t)) = H.orient t
  simp_rw [hterm]
  by_cases hv0 : v0 ∈ T
  · obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp hv0
    have hi0_eq : i0 = 0 := by
      by_contra hne
      have hpos : (0 : Fin 5) < i0 := Fin.pos_iff_ne_zero.mpr hne
      have hlt : t 0 < t i0 := ht hpos
      rw [hi0] at hlt
      exact not_lt_of_ge (Fin.zero_le (t 0)) hlt
    subst hi0_eq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 5))]
    have h0_val : gPsi (T.erase (t 0)) = H.orient t := by
      rw [hi0]
      have hc4 : (T.erase v0).card = 4 := by rw [Finset.card_erase_of_mem hv0, hT]
      have hnot : v0 ∉ T.erase v0 := Finset.notMem_erase v0 T
      have hcond : (T.erase v0).card = 4 ∧ v0 ∉ T.erase v0 := ⟨hc4, hnot⟩
      dsimp only [gPsi]
      rw [dif_pos hcond]
      congr 1
      symm
      exact eq_orderEmbOfFin_of_strictMono_image
        (by rw [Finset.card_insert_of_notMem hnot, hc4]) ht (Finset.insert_erase hv0).symm
    have hrest : (∑ x ∈ Finset.univ.erase (0 : Fin 5), gPsi (T.erase (t x))) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hne : i ≠ 0 := (Finset.mem_erase.mp hi).1
      have htne : v0 ≠ t i := by
        rw [← hi0]
        exact fun h => hne (t.injective h).symm
      have hv0_mem : v0 ∈ T.erase (t i) := Finset.mem_erase.mpr ⟨htne, hv0⟩
      have hnot : ¬ ((T.erase (t i)).card = 4 ∧ v0 ∉ T.erase (t i)) := fun h => h.2 hv0_mem
      dsimp only [gPsi]
      exact dif_neg hnot
    rw [h0_val, hrest, add_zero]
  · let U : Finset (Fin (m + 1)) := insert v0 T
    have hU : U.card = 6 := by rw [Finset.card_insert_of_notMem hv0, hT]
    let u : Fin 6 ↪ Fin (m + 1) := (U.orderEmbOfFin hU).toEmbedding
    have hu_sm : StrictMono u := (U.orderEmbOfFin hU).strictMono
    have hu_img : Finset.univ.image u = U := by
      simp [u, Finset.image_orderEmbOfFin_univ]
    have hv0_U : v0 ∈ Finset.univ.image u := by
      rw [hu_img]; exact Finset.mem_insert_self v0 T
    obtain ⟨j0, _, hj0⟩ := Finset.mem_image.mp hv0_U
    have hj0_eq : j0 = 0 := by
      by_contra hne
      have hpos : (0 : Fin 6) < j0 := Fin.pos_iff_ne_zero.mpr hne
      have hlt : u 0 < u j0 := hu_sm hpos
      rw [hj0] at hlt
      exact not_lt_of_ge (Fin.zero_le (u 0)) hlt
    subst hj0_eq
    have hu0_emb : (0 : Fin 6).succAboveEmb.trans u = t := by
      have hsm0 : StrictMono ((0 : Fin 6).succAboveEmb.trans u) :=
        hu_sm.comp (Fin.strictMono_succAbove 0)
      have himg0 : Finset.univ.image ((0 : Fin 6).succAboveEmb.trans u) = T := by
        rw [image_succAboveEmb_trans, hu_img, hj0, Finset.erase_insert hv0]
      have h1 := eq_orderEmbOfFin_of_strictMono_image hT hsm0 himg0
      have h2 := eq_orderEmbOfFin_of_strictMono_image hT ht rfl
      exact h1.trans h2.symm
    have hu_succ : ∀ i : Fin 5, u i.succ = t i := by
      intro i
      have := DFunLike.congr_fun hu0_emb i
      simpa using this
    have hev := hEven u
    rw [Fin.sum_univ_succ, hu0_emb] at hev
    have hsucc_eq : ∀ i : Fin 5,
        H.orient (i.succ.succAboveEmb.trans u) = gPsi (T.erase (t i)) := by
      intro i
      have ht_mem : t i ∈ T := Finset.mem_image_of_mem t (Finset.mem_univ i)
      have ht_ne : t i ≠ v0 := fun h => hv0 (h ▸ ht_mem)
      have hc4 : (T.erase (t i)).card = 4 := by rw [Finset.card_erase_of_mem ht_mem, hT]
      have hnot : v0 ∉ T.erase (t i) := fun h => hv0 (Finset.mem_of_mem_erase h)
      have hcond : (T.erase (t i)).card = 4 ∧ v0 ∉ T.erase (t i) := ⟨hc4, hnot⟩
      dsimp only [gPsi]
      rw [dif_pos hcond]
      congr 1
      have hsm_i : StrictMono (i.succ.succAboveEmb.trans u) :=
        hu_sm.comp (Fin.strictMono_succAbove i.succ)
      have himg_i : Finset.univ.image (i.succ.succAboveEmb.trans u) = insert v0 (T.erase (t i)) := by
        rw [image_succAboveEmb_trans, hu_img, hu_succ, finset_erase_insert_ne T ht_ne]
      exact eq_orderEmbOfFin_of_strictMono_image
        (by rw [Finset.card_insert_of_notMem hnot, hc4]) hsm_i himg_i
    simp_rw [hsucc_eq] at hev
    exact (zmod2_eq_of_add_eq_zero hev).symm

def switchHyper {V : Type} [DecidableEq V] (Ψ : Hypertournament 4 V)
    (σ : Finset V → ZMod 2) : Hypertournament 4 V where
  orient s := Ψ.orient s + ∑ x ∈ Finset.univ.image s, σ ((Finset.univ.image s).erase x)
  alternate s p := by
    rw [image_comp_perm, Ψ.alternate]
    ring

lemma coboundary4_switchHyper {V : Type} [DecidableEq V] (Ψ : Hypertournament 4 V)
    (σ : Finset V → ZMod 2) :
    coboundary4 (switchHyper Ψ σ) = coboundary4 Ψ := by
  apply hypertournament_ext
  intro t
  let T : Finset V := Finset.univ.image t
  change ∑ i : Fin 5, (switchHyper Ψ σ).orient (i.succAboveEmb.trans t) =
    ∑ i : Fin 5, Ψ.orient (i.succAboveEmb.trans t)
  have hterm : ∀ i : Fin 5, (switchHyper Ψ σ).orient (i.succAboveEmb.trans t) =
      Ψ.orient (i.succAboveEmb.trans t) +
        ∑ j ∈ Finset.univ.erase i, σ ((T.erase (t i)).erase (t j)) := by
    intro i
    unfold switchHyper
    simp only [image_succAboveEmb_trans]
    congr 1
    refine (Finset.sum_nbij (fun j : Fin 5 => t j) ?_ ?_ ?_ ?_).symm
    · intro j hj
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      exact Finset.mem_erase.mpr ⟨fun h => hne (t.injective h),
        Finset.mem_image_of_mem t (Finset.mem_univ j)⟩
    · intro j1 _ j2 _ heq; exact t.injective heq
    · intro x hx
      obtain ⟨hne, hxT⟩ := Finset.mem_erase.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxT
      exact ⟨j, Finset.mem_erase.mpr ⟨fun h => hne (congr_arg t h), Finset.mem_univ j⟩, rfl⟩
    · intro j _; rfl
  simp_rw [hterm, Finset.sum_add_distrib]
  suffices hzero : (∑ x : Fin 5, ∑ j ∈ Finset.univ.erase x, σ ((T.erase (t x)).erase (t j))) = 0 by
    rw [hzero, add_zero]
  let P : Finset (Fin 5 × Fin 5) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hP_eq : (∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, σ ((T.erase (t i)).erase (t j))) =
      ∑ p ∈ P, σ ((T.erase (t p.1)).erase (t p.2)) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij (fun s => (s.1, s.2)) ?_ ?_ ?_ ?_
    · intro s hs
      have hne : s.2 ≠ s.1 := (Finset.mem_erase.mp (Finset.mem_sigma.mp hs).2).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩
    · intro s1 _ s2 _ h
      cases s1; cases s2; cases h; rfl
    · intro p hp
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩⟩, rfl⟩
    · intro _ _; rfl
  rw [hP_eq]
  let P1 : Finset (Fin 5 × Fin 5) := P.filter (fun p => p.1 < p.2)
  let P2 : Finset (Fin 5 × Fin 5) := P.filter (fun p => ¬ p.1 < p.2)
  rw [← Finset.sum_filter_add_sum_filter_not P (fun p : Fin 5 × Fin 5 => p.1 < p.2)]
  have hbij : (∑ p ∈ P1, σ ((T.erase (t p.1)).erase (t p.2))) =
      ∑ q ∈ P2, σ ((T.erase (t q.1)).erase (t q.2)) := by
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro p hp
      have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hpP).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩,
        not_lt_of_gt hlt⟩
    · intro p1 _ p2 _ h; exact Prod.swap_injective h
    · intro q hq
      have hqP : q ∈ P := (Finset.mem_filter.mp hq).1
      have hnot : ¬ q.1 < q.2 := (Finset.mem_filter.mp hq).2
      have hne : q.1 ≠ q.2 := (Finset.mem_filter.mp hqP).2
      have hlt : q.2 < q.1 := lt_of_le_of_ne (le_of_not_gt hnot) hne.symm
      exact ⟨q.swap, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩,
        hlt⟩, Prod.swap_swap q⟩
    · intro p _
      simp only [Prod.fst_swap, Prod.snd_swap, Finset.erase_right_comm]
  change (∑ p ∈ P1, σ ((T.erase (t p.1)).erase (t p.2))) +
      (∑ q ∈ P2, σ ((T.erase (t q.1)).erase (t q.2))) = 0
  rw [← hbij, zmod2_add_self]

lemma potential_diff_switch {k : ℕ} (ψ₁ ψ₂ : Hypertournament 4 (Fin k))
    (h : coboundary4 ψ₁ = coboundary4 ψ₂) :
    ∃ σ : Finset (Fin k) → ZMod 2, switchHyper ψ₁ σ = ψ₂ := by
  cases k with
  | zero =>
      exact ⟨fun _ => 0, hypertournament_ext fun s => (IsEmpty.false (s 0)).elim⟩
  | succ m =>
      let v0 : Fin (m + 1) := 0
      let d : Finset (Fin (m + 1)) → ZMod 2 := fun F =>
        if hF : F.card = 4 then
          ψ₁.orient (F.orderEmbOfFin hF).toEmbedding + ψ₂.orient (F.orderEmbOfFin hF).toEmbedding
        else 0
      have hd_emb : ∀ s : Fin 4 ↪ Fin (m + 1),
          ψ₁.orient s + ψ₂.orient s = d (Finset.univ.image s) := by
        intro s
        let F := Finset.univ.image s
        have hF : F.card = 4 := card_image_emb s
        dsimp only [d]
        rw [dif_pos hF]
        change ψ₁.orient s + ψ₂.orient s = ψ₁.orient (sortedEmb s) + ψ₂.orient (sortedEmb s)
        conv_lhs => rw [eq_permOfEmb_trans_sortedEmb s, ψ₁.alternate, ψ₂.alternate]
        calc
          (ψ₁.orient (sortedEmb s) + parity (permOfEmb s)) +
              (ψ₂.orient (sortedEmb s) + parity (permOfEmb s))
              = (ψ₁.orient (sortedEmb s) + ψ₂.orient (sortedEmb s)) +
                  (parity (permOfEmb s) + parity (permOfEmb s)) := by ring
          _ = ψ₁.orient (sortedEmb s) + ψ₂.orient (sortedEmb s) := by
                  rw [zmod2_add_self, add_zero]
      have hd_cocycle : ∀ T : Finset (Fin (m + 1)), T.card = 5 →
          (∑ x ∈ T, d (T.erase x)) = 0 := by
        intro T hT
        let t : Fin 5 ↪ Fin (m + 1) := (T.orderEmbOfFin hT).toEmbedding
        have ht_img : Finset.univ.image t = T := by
          simp [t, Finset.image_orderEmbOfFin_univ]
        have hcb : (coboundary4 ψ₁).orient t + (coboundary4 ψ₂).orient t = 0 := by
          rw [h, zmod2_add_self]
        change (∑ i : Fin 5, ψ₁.orient (i.succAboveEmb.trans t)) +
            (∑ i : Fin 5, ψ₂.orient (i.succAboveEmb.trans t)) = 0 at hcb
        rw [← Finset.sum_add_distrib] at hcb
        have hsum_eq : (∑ i : Fin 5, (ψ₁.orient (i.succAboveEmb.trans t) +
            ψ₂.orient (i.succAboveEmb.trans t))) = ∑ x ∈ T, d (T.erase x) := by
          simp_rw [hd_emb, image_succAboveEmb_trans, ht_img]
          refine Finset.sum_nbij (fun i : Fin 5 => t i) ?_ ?_ ?_ ?_
          · intro i _; rw [← ht_img]; exact Finset.mem_image_of_mem t (Finset.mem_univ i)
          · intro i1 _ i2 _ heq; exact t.injective heq
          · intro x hx; rw [← ht_img] at hx
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
            exact ⟨i, Finset.mem_univ i, rfl⟩
          · intro _ _; rfl
        exact hsum_eq.symm.trans hcb
      let σ : Finset (Fin (m + 1)) → ZMod 2 := fun E =>
        if E.card = 3 ∧ v0 ∉ E then d (insert v0 E) else 0
      refine ⟨σ, hypertournament_ext fun s => ?_⟩
      let F : Finset (Fin (m + 1)) := Finset.univ.image s
      have hF : F.card = 4 := card_image_emb s
      suffices hsum_F : (∑ x ∈ F, σ (F.erase x)) = d F by
        unfold switchHyper
        change ψ₁.orient s + ∑ x ∈ F, σ (F.erase x) = ψ₂.orient s
        rw [hsum_F, ← hd_emb s, ← add_assoc, zmod2_add_self, zero_add]
      by_cases hv0 : v0 ∈ F
      · rw [← Finset.add_sum_erase _ _ hv0]
        have h0 : σ (F.erase v0) = d F := by
          have hc3 : (F.erase v0).card = 3 := by rw [Finset.card_erase_of_mem hv0, hF]
          have hnot : v0 ∉ F.erase v0 := Finset.notMem_erase v0 F
          dsimp only [σ]
          rw [if_pos ⟨hc3, hnot⟩, Finset.insert_erase hv0]
        have hrest : (∑ x ∈ F.erase v0, σ (F.erase x)) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          have hx_ne : x ≠ v0 := (Finset.mem_erase.mp hx).1
          have hv0_in : v0 ∈ F.erase x := Finset.mem_erase.mpr ⟨hx_ne.symm, hv0⟩
          dsimp only [σ]
          exact if_neg fun h => h.2 hv0_in
        rw [h0, hrest, add_zero]
      · let T : Finset (Fin (m + 1)) := insert v0 F
        have hT : T.card = 5 := by rw [Finset.card_insert_of_notMem hv0, hF]
        have hcoc := hd_cocycle T hT
        rw [Finset.sum_insert hv0, Finset.erase_insert hv0] at hcoc
        have hterms : ∀ x ∈ F, d (T.erase x) = σ (F.erase x) := by
          intro x hx
          have hx_ne : x ≠ v0 := fun h => hv0 (h ▸ hx)
          have hc3 : (F.erase x).card = 3 := by rw [Finset.card_erase_of_mem hx, hF]
          have hnot : v0 ∉ F.erase x := fun h => hv0 (Finset.mem_of_mem_erase h)
          dsimp only [T, σ]
          rw [if_pos ⟨hc3, hnot⟩, finset_erase_insert_ne F hx_ne]
        rw [Finset.sum_congr rfl hterms] at hcoc
        exact (zmod2_eq_of_add_eq_zero hcoc).symm

/-! ### Section 4: Generic 4-hypertournament Phi and back-and-forth isomorphism -/

def snocEmb {m : ℕ} {V : Type} (w : Fin m ↪ V) (y : V) (hy : ∀ i : Fin m, w i ≠ y) :
    Fin (m + 1) ↪ V where
  toFun a := if h : a.val < m then w ⟨a.val, h⟩ else y
  inj' a b hab := by
    by_cases ha : a.val < m <;> by_cases hb : b.val < m
    · simp only [ha, hb, ↓reduceDIte] at hab
      have hmk : (⟨a.val, ha⟩ : Fin m) = ⟨b.val, hb⟩ := w.injective hab
      exact Fin.ext (Fin.mk.inj_iff.mp hmk)
    · simp only [ha, hb, ↓reduceDIte] at hab
      exact (hy ⟨a.val, ha⟩ hab).elim
    · simp only [ha, hb, ↓reduceDIte] at hab
      exact (hy ⟨b.val, hb⟩ hab.symm).elim
    · exact Fin.ext (by omega)

@[simp]
lemma snocEmb_castSucc {m : ℕ} {V : Type} (w : Fin m ↪ V) (y : V)
    (hy : ∀ i : Fin m, w i ≠ y) (i : Fin m) :
    snocEmb w y hy i.castSucc = w i := by
  change (if h : i.val < m then w ⟨i.val, h⟩ else y) = w i
  rw [dif_pos i.isLt]

@[simp]
lemma snocEmb_last {m : ℕ} {V : Type} (w : Fin m ↪ V) (y : V)
    (hy : ∀ i : Fin m, w i ≠ y) :
    snocEmb w y hy (Fin.last m) = y := by
  change (if h : m < m then w ⟨m, h⟩ else y) = y
  rw [dif_neg (lt_irrefl m)]

lemma snocEmb_castLE_succ {m : ℕ} {V : Type} {w : Fin m ↪ V} {y : V}
    {hy : ∀ i : Fin m, w i ≠ y} (i : Fin m) :
    snocEmb w y hy (Fin.castLE (Nat.le_succ m) i) = w i := by
  change (if h : i.val < m then w ⟨i.val, h⟩ else y) = w i
  rw [dif_pos i.isLt]

lemma snocEmb_strictMono {m : ℕ} {V : Type} [LinearOrder V] {w : Fin m ↪ V} {y : V}
    (hw : StrictMono w) (hlt : ∀ i : Fin m, w i < y) (hy : ∀ i : Fin m, w i ≠ y) :
    StrictMono (snocEmb w y hy) := by
  intro a b
  refine a.lastCases ?_ (fun i => ?_) <;> refine b.lastCases ?_ (fun j => ?_)
  · intro hab; exact (lt_irrefl _ hab).elim
  · intro hab; exact (not_lt_of_ge (Fin.le_last j.castSucc) hab).elim
  · intro _; rw [snocEmb_castSucc, snocEmb_last]; exact hlt i
  · intro hab
    rw [snocEmb_castSucc, snocEmb_castSucc]
    exact hw (Fin.castSucc_lt_castSucc_iff.mp hab)

lemma image_snocEmb {m : ℕ} {V : Type} [DecidableEq V] (w : Fin m ↪ V) (y : V)
    (hy : ∀ i : Fin m, w i ≠ y) :
    Finset.univ.image (snocEmb w y hy) = insert y (Finset.univ.image w) := by
  ext z
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨a, rfl⟩
    exact a.lastCases (Or.inl (snocEmb_last w y hy))
      (fun i => Or.inr ⟨i, (snocEmb_castSucc w y hy i).symm⟩)
  · rintro (hzy | ⟨i, hzi⟩)
    · rw [hzy]; exact ⟨Fin.last m, snocEmb_last w y hy⟩
    · rw [← hzi]; exact ⟨i.castSucc, snocEmb_castSucc w y hy i⟩

def ExtProp4 (Ψ : Hypertournament 4 ℕ) : Prop :=
  ∀ (V : Finset ℕ) (τ : Finset ℕ → ZMod 2),
    ∃ y : ℕ, (∀ z ∈ V, z < y) ∧
      ∀ (w : Fin 3 ↪ ℕ), StrictMono w → (∀ i, w i ∈ V) →
        ∀ hy : ∀ i, w i ≠ y,
          Ψ.orient (snocEmb w y hy) = τ (Finset.univ.image w)

noncomputable def gPhi (S : Finset ℕ) : ZMod 2 :=
  if h : S.Nonempty then
    let m := S.max' h
    match Encodable.decode (α := Finset (Finset ℕ)) (Nat.unpair m).1 with
    | some F => if S.erase m ∈ F then 1 else 0
    | none => 0
  else 0

noncomputable def Phi : Hypertournament 4 ℕ := mkHyper gPhi

lemma extProp4_Phi : ExtProp4 Phi := by
  intro V τ
  let F : Finset (Finset ℕ) := V.powerset.filter (fun W => τ W = 1)
  let B : ℕ := V.sup id + 1
  let y : ℕ := Nat.pair (Encodable.encode F) B
  have hy_lt : ∀ z ∈ V, z < y := by
    intro z hz
    have h1 : z ≤ V.sup id := Finset.le_sup (f := id) hz
    have h2 : B ≤ y := Nat.right_le_pair (Encodable.encode F) B
    omega
  refine ⟨y, hy_lt, fun w hw hV hy => ?_⟩
  let W : Finset ℕ := Finset.univ.image w
  have hW_sub : W ⊆ V := Finset.image_subset_iff.mpr fun i _ => hV i
  have hw_lt : ∀ i : Fin 3, w i < y := fun i => hy_lt (w i) (hV i)
  have hsm : StrictMono (snocEmb w y hy) := snocEmb_strictMono hw hw_lt hy
  have horient := mkHyper_orient_of_strictMono gPhi hsm
  rw [image_snocEmb] at horient
  change (mkHyper gPhi).orient (snocEmb w y hy) = τ W
  rw [horient]
  have hne : (insert y W).Nonempty := Finset.insert_nonempty y W
  have hmax : (insert y W).max' hne = y := by
    apply le_antisymm
    · refine Finset.max'_le (insert y W) hne y fun z hz => ?_
      rcases Finset.mem_insert.mp hz with rfl | hzW
      · exact le_rfl
      · exact le_of_lt (hy_lt z (hW_sub hzW))
    · exact Finset.le_max' (insert y W) y (Finset.mem_insert_self y W)
  have hy_not_W : y ∉ W := fun h => lt_irrefl y (hy_lt y (hW_sub h))
  unfold gPhi
  rw [dif_pos hne]
  dsimp only
  rw [hmax, Nat.unpair_pair, Encodable.encodek, Finset.erase_insert hy_not_W]
  have hW_pow : W ∈ V.powerset := Finset.mem_powerset.mpr hW_sub
  rcases zmod2_eq_zero_or_one (τ W) with h0 | h1
  · have hnot : W ∉ F := by simp [F, h0]
    simp [hnot, h0]
  · have hmem : W ∈ F := Finset.mem_filter.mpr ⟨hW_pow, h1⟩
    simp [hmem, h1]

lemma extProp4_switchHyper {Ψ : Hypertournament 4 ℕ} (hΨ : ExtProp4 Ψ)
    (A₀ : Finset ℕ) (σ₀ : Finset ℕ → ZMod 2)
    (hsupp : ∀ E : Finset ℕ, ¬ E ⊆ A₀ → σ₀ E = 0) :
    ExtProp4 (switchHyper Ψ σ₀) := by
  intro V τ
  obtain ⟨y, hy_lt, hy_orient⟩ := hΨ (V ∪ A₀) (fun W => τ W + σ₀ W)
  have hyV : ∀ z ∈ V, z < y := fun z hz => hy_lt z (Finset.mem_union_left A₀ hz)
  have hyA_not : y ∉ A₀ := fun hyA => lt_irrefl y (hy_lt y (Finset.mem_union_right V hyA))
  refine ⟨y, hyV, fun w hw hV hy => ?_⟩
  let W : Finset ℕ := Finset.univ.image w
  have hW_sub : W ⊆ V := Finset.image_subset_iff.mpr fun i _ => hV i
  have hVA : ∀ i, w i ∈ V ∪ A₀ := fun i => Finset.mem_union_left A₀ (hV i)
  have hy_not_W : y ∉ W := fun h => lt_irrefl y (hyV y (hW_sub h))
  unfold switchHyper
  simp only [image_snocEmb]
  rw [hy_orient w hw hVA hy, Finset.sum_insert hy_not_W, Finset.erase_insert hy_not_W]
  have hrest : (∑ x ∈ W, σ₀ ((insert y W).erase x)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hxy : y ≠ x := fun h => hy_not_W (h ▸ hx)
    have hy_in : y ∈ (insert y W).erase x :=
      Finset.mem_erase.mpr ⟨hxy, Finset.mem_insert_self y W⟩
    exact hsupp _ fun hsub => hyA_not (hsub hy_in)
  rw [hrest, add_zero, add_assoc, zmod2_add_self, add_zero]

def liftLast {k : ℕ} (c : Fin 3 ↪ Fin k) : Fin 4 ↪ Fin (k + 1) :=
  snocEmb (c.trans Fin.castSuccEmb) (Fin.last k)
    (fun i => show (c.trans Fin.castSuccEmb) i ≠ Fin.last k from Fin.castSucc_ne_last (c i))

@[simp]
lemma liftLast_last {k : ℕ} (c : Fin 3 ↪ Fin k) :
    liftLast c (Fin.last 3) = Fin.last k :=
  snocEmb_last _ _ _

@[simp]
lemma liftLast_castSucc {k : ℕ} (c : Fin 3 ↪ Fin k) (i : Fin 3) :
    liftLast c i.castSucc = (c i).castSucc :=
  snocEmb_castSucc _ _ _ i

lemma image_liftLast {k : ℕ} (c : Fin 3 ↪ Fin k) :
    Finset.univ.image (liftLast c) = insert (Fin.last k) (Finset.univ.image (c.trans Fin.castSuccEmb)) :=
  image_snocEmb _ _ _

lemma extend_emb_one_point {Ψ₂ : Hypertournament 4 ℕ} (hΨ₂ : ExtProp4 Ψ₂)
    {k : ℕ} (ψ₁ : Hypertournament 4 (Fin (k + 1)))
    (v : Fin k ↪ ℕ) (hv : Preserves (pullback ψ₁ Fin.castSuccEmb) Ψ₂ v) :
    ∃ (y : ℕ) (hy : ∀ i : Fin k, v i ≠ y),
      Preserves ψ₁ Ψ₂ (snocEmb v y hy) := by
  let V : Finset ℕ := Finset.univ.image v
  let Good : Finset ℕ → (Fin 3 ↪ Fin k) → Prop := fun W c =>
    StrictMono (c.trans v) ∧ Finset.univ.image (c.trans v) = W
  have hGood_uniq : ∀ {W c₁ c₂}, Good W c₁ → Good W c₂ → c₁ = c₂ := by
    intro W c₁ c₂ h1 h2
    have hW_card : W.card = 3 := by rw [← h1.2]; exact card_image_emb _
    have hf1 : (c₁.trans v : Fin 3 → ℕ) = W.orderEmbOfFin hW_card := by
      apply Finset.orderEmbOfFin_unique hW_card _ h1.1
      intro i; rw [← h1.2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hf2 : (c₂.trans v : Fin 3 → ℕ) = W.orderEmbOfFin hW_card := by
      apply Finset.orderEmbOfFin_unique hW_card _ h2.1
      intro i; rw [← h2.2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact DFunLike.ext _ _ fun i => v.injective (congr_fun (hf1.trans hf2.symm) i)
  let τ : Finset ℕ → ZMod 2 := fun W =>
    if h : ∃ c : Fin 3 ↪ Fin k, Good W c then
      ψ₁.orient (liftLast (Classical.choose h))
    else 0
  obtain ⟨y, hy_lt, hy_orient⟩ := hΨ₂ V τ
  have hy : ∀ i : Fin k, v i ≠ y := fun i =>
    ne_of_lt (hy_lt (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i)))
  refine ⟨y, hy, fun s => ?_⟩
  let S : Finset (Fin (k + 1)) := Finset.univ.image s
  have hS : S.card = 4 := card_image_emb s
  by_cases hlast : Fin.last k ∈ S
  · let E' : Finset (Fin (k + 1)) := S.erase (Fin.last k)
    have hE' : E'.card = 3 := by rw [Finset.card_erase_of_mem hlast, hS]
    let E : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => j.castSucc ∈ E')
    have hE_img : E.image Fin.castSuccEmb = E' := by
      ext z
      simp only [E, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hz
        have hne : z ≠ Fin.last k := (Finset.mem_erase.mp hz).1
        have hlt : z.val < k := Nat.lt_of_le_of_ne (Fin.le_last z) (Fin.val_ne_of_ne hne)
        have hcast_z : (⟨z.val, hlt⟩ : Fin k).castSucc = z := Fin.ext rfl
        refine ⟨⟨z.val, hlt⟩, ?_, hcast_z⟩
        rw [hcast_z]
        exact hz
    have hE_card : E.card = 3 := by
      rw [← Finset.card_image_of_injective E Fin.castSuccEmb.injective, hE_img, hE']
    let W : Finset ℕ := E.image v
    have hW_card : W.card = 3 := by
      rw [Finset.card_image_of_injective E v.injective, hE_card]
    let w : Fin 3 ↪ ℕ := (W.orderEmbOfFin hW_card).toEmbedding
    have hw_sm : StrictMono w := (W.orderEmbOfFin hW_card).strictMono
    have hw_img : Finset.univ.image w = W := by
      simp [w, Finset.image_orderEmbOfFin_univ]
    have hw_in_W : ∀ i : Fin 3, ∃ j ∈ E, v j = w i := by
      intro i
      have hi : w i ∈ W := by rw [← hw_img]; exact Finset.mem_image_of_mem w (Finset.mem_univ i)
      exact Finset.mem_image.mp hi
    let c₀Fun : Fin 3 → Fin k := fun i => Classical.choose (hw_in_W i)
    have hc₀_mem : ∀ i : Fin 3, c₀Fun i ∈ E := fun i => (Classical.choose_spec (hw_in_W i)).1
    have hc₀_val : ∀ i : Fin 3, v (c₀Fun i) = w i := fun i => (Classical.choose_spec (hw_in_W i)).2
    have hc₀_inj : Function.Injective c₀Fun := fun i1 i2 h =>
      w.injective ((hc₀_val i1).symm.trans ((congr_arg v h).trans (hc₀_val i2)))
    let c₀ : Fin 3 ↪ Fin k := ⟨c₀Fun, hc₀_inj⟩
    have hc₀_v : c₀.trans v = w := DFunLike.ext _ _ hc₀_val
    have hc₀_img : Finset.univ.image c₀ = E := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.image_subset_iff.mpr fun i _ => hc₀_mem i
      · rw [hE_card, card_image_emb c₀]
    have hGood_c₀ : Good W c₀ := by
      refine ⟨?_, ?_⟩
      · rw [hc₀_v]; exact hw_sm
      · rw [hc₀_v, hw_img]
    have hex : ∃ c : Fin 3 ↪ Fin k, Good W c := ⟨c₀, hGood_c₀⟩
    have hchoose : Classical.choose hex = c₀ :=
      hGood_uniq (Classical.choose_spec hex) hGood_c₀
    have hτW : τ W = ψ₁.orient (liftLast c₀) := by
      dsimp only [τ]
      rw [dif_pos hex, hchoose]
    have hw_V : ∀ i : Fin 3, w i ∈ V := fun i => by
      rw [← hc₀_val i]; exact Finset.mem_image_of_mem v (Finset.mem_univ _)
    have hw_ne_y : ∀ i : Fin 3, w i ≠ y := fun i => by
      rw [← hc₀_val i]; exact hy (c₀ i)
    have h_base := hy_orient w hw_sm hw_V hw_ne_y
    rw [hw_img, hτW] at h_base
    have h_lift_v : (liftLast c₀).trans (snocEmb v y hy) = snocEmb w y hw_ne_y := by
      refine DFunLike.ext _ _ fun a => a.lastCases ?_ (fun i => ?_)
      · change snocEmb v y hy (liftLast c₀ (Fin.last 3)) = snocEmb w y hw_ne_y (Fin.last 3)
        rw [liftLast_last, snocEmb_last, snocEmb_last]
      · change snocEmb v y hy (liftLast c₀ i.castSucc) = snocEmb w y hw_ne_y i.castSucc
        rw [liftLast_castSucc, snocEmb_castSucc, snocEmb_castSucc]
        exact hc₀_val i
    rw [← h_lift_v] at h_base
    have himg_lift : Finset.univ.image (liftLast c₀) = S := by
      rw [image_liftLast]
      have hcast_img : Finset.univ.image (c₀.trans Fin.castSuccEmb) = E' := by
        rw [← hE_img, ← hc₀_img, Finset.image_image]
        rfl
      rw [hcast_img, Finset.insert_erase hlast]
    obtain ⟨p, hp⟩ := exists_perm_of_image_eq (s := s) (s₀ := liftLast c₀) himg_lift.symm
    rw [hp]
    change Ψ₂.orient (p.toEmbedding.trans ((liftLast c₀).trans (snocEmb v y hy))) =
        ψ₁.orient (p.toEmbedding.trans (liftLast c₀))
    rw [Ψ₂.alternate, ψ₁.alternate, h_base]
  · have hs_ne : ∀ i : Fin 4, s i ≠ Fin.last k := fun i h =>
      hlast (h ▸ Finset.mem_image_of_mem s (Finset.mem_univ i))
    let cFun : Fin 4 → Fin k := fun i =>
      ⟨(s i).val, Nat.lt_of_le_of_ne (Fin.le_last (s i)) (Fin.val_ne_of_ne (hs_ne i))⟩
    have hc_inj : Function.Injective cFun := by
      intro i1 i2 h
      have hv_eq : (cFun i1).val = (cFun i2).val := congr_arg Fin.val h
      exact s.injective (Fin.ext hv_eq)
    let c : Fin 4 ↪ Fin k := ⟨cFun, hc_inj⟩
    have hcs : c.trans Fin.castSuccEmb = s := DFunLike.ext _ _ fun i => Fin.ext rfl
    have htrans : s.trans (snocEmb v y hy) = c.trans v := by
      rw [← hcs]
      exact DFunLike.ext _ _ fun i => snocEmb_castSucc v y hy (c i)
    rw [htrans, hv c]
    change ψ₁.orient (c.trans Fin.castSuccEmb) = ψ₁.orient s
    rw [hcs]

lemma embeds4_of_extProp4 {Ψ : Hypertournament 4 ℕ} (hΨ : ExtProp4 Ψ) :
    ∀ (k : ℕ) (ψ : Hypertournament 4 (Fin k)), ∃ f : Fin k ↪ ℕ, Preserves ψ Ψ f
  | 0, _ => ⟨Function.Embedding.ofIsEmpty, fun t => (IsEmpty.false (t 0)).elim⟩
  | k + 1, ψ => by
      obtain ⟨v, hv⟩ := embeds4_of_extProp4 hΨ k (pullback ψ Fin.castSuccEmb)
      obtain ⟨y, hy, hpres⟩ := extend_emb_one_point hΨ ψ v hv
      exact ⟨snocEmb v y hy, hpres⟩

structure BFState (Ψ₁ Ψ₂ : Hypertournament 4 ℕ) where
  len : ℕ
  u : Fin len ↪ ℕ
  v : Fin len ↪ ℕ
  iso : Preserves (pullback Ψ₁ u) Ψ₂ v

def BFState.swap {Ψ₁ Ψ₂ : Hypertournament 4 ℕ} (S : BFState Ψ₁ Ψ₂) : BFState Ψ₂ Ψ₁ where
  len := S.len
  u := S.v
  v := S.u
  iso s := (S.iso s).symm

def BFSub {Ψ₁ Ψ₂ : Hypertournament 4 ℕ} (S T : BFState Ψ₁ Ψ₂) : Prop :=
  ∃ h : S.len ≤ T.len,
    (∀ i : Fin S.len, T.u (Fin.castLE h i) = S.u i) ∧
    (∀ i : Fin S.len, T.v (Fin.castLE h i) = S.v i)

lemma BFSub.refl {Ψ₁ Ψ₂ : Hypertournament 4 ℕ} (S : BFState Ψ₁ Ψ₂) : BFSub S S :=
  ⟨le_rfl, fun _ => rfl, fun _ => rfl⟩

lemma BFSub.trans {Ψ₁ Ψ₂ : Hypertournament 4 ℕ} {A B C : BFState Ψ₁ Ψ₂}
    (h1 : BFSub A B) (h2 : BFSub B C) : BFSub A C := by
  obtain ⟨hab, hu1, hv1⟩ := h1
  obtain ⟨hbc, hu2, hv2⟩ := h2
  refine ⟨le_trans hab hbc, fun i => ?_, fun i => ?_⟩
  · rw [← hu1 i, ← hu2 (Fin.castLE hab i)]; rfl
  · rw [← hv1 i, ← hv2 (Fin.castLE hab i)]; rfl

lemma BFSub.swap {Ψ₁ Ψ₂ : Hypertournament 4 ℕ} {S T : BFState Ψ₁ Ψ₂}
    (h : BFSub S T) : BFSub S.swap T.swap := by
  obtain ⟨hle, hu, hv⟩ := h
  exact ⟨hle, hv, hu⟩

noncomputable def forthStep {Ψ₁ Ψ₂ : Hypertournament 4 ℕ} (h2 : ExtProp4 Ψ₂)
    (n : ℕ) (S : BFState Ψ₁ Ψ₂) : BFState Ψ₁ Ψ₂ :=
  if hn : ∀ i : Fin S.len, S.u i ≠ n then
    have hv_compat : Preserves (pullback (pullback Ψ₁ (snocEmb S.u n hn)) Fin.castSuccEmb) Ψ₂ S.v := by
      intro s
      have heq : (s.trans Fin.castSuccEmb).trans (snocEmb S.u n hn) = s.trans S.u :=
        DFunLike.ext _ _ fun i => snocEmb_castSucc S.u n hn (s i)
      change Ψ₂.orient (s.trans S.v) = Ψ₁.orient ((s.trans Fin.castSuccEmb).trans (snocEmb S.u n hn))
      rw [heq]
      exact S.iso s
    let ext := extend_emb_one_point h2 (pullback Ψ₁ (snocEmb S.u n hn)) S.v hv_compat
    let y := Classical.choose ext
    let hy := Classical.choose (Classical.choose_spec ext)
    let hiso := Classical.choose_spec (Classical.choose_spec ext)
    ⟨S.len + 1, snocEmb S.u n hn, snocEmb S.v y hy, hiso⟩
  else S

lemma forthStep_sub {Ψ₁ Ψ₂ : Hypertournament 4 ℕ} (h2 : ExtProp4 Ψ₂)
    (n : ℕ) (S : BFState Ψ₁ Ψ₂) :
    BFSub S (forthStep h2 n S) := by
  unfold forthStep
  by_cases hn : ∀ i : Fin S.len, S.u i ≠ n
  · rw [dif_pos hn]
    refine ⟨Nat.le_succ S.len, fun i => ?_, fun i => ?_⟩
    · dsimp only
      exact snocEmb_castLE_succ i
    · dsimp only
      exact snocEmb_castLE_succ i
  · rw [dif_neg hn]
    exact BFSub.refl S

lemma forthStep_mem_u {Ψ₁ Ψ₂ : Hypertournament 4 ℕ} (h2 : ExtProp4 Ψ₂)
    (n : ℕ) (S : BFState Ψ₁ Ψ₂) :
    ∃ i : Fin (forthStep h2 n S).len, (forthStep h2 n S).u i = n := by
  unfold forthStep
  by_cases hn : ∀ i : Fin S.len, S.u i ≠ n
  · rw [dif_pos hn]
    exact ⟨Fin.last S.len, snocEmb_last S.u n hn⟩
  · rw [dif_neg hn]
    obtain ⟨i, hi⟩ := Classical.not_forall.mp hn
    exact ⟨i, of_not_not hi⟩

noncomputable def bfStep {Ψ₁ Ψ₂ : Hypertournament 4 ℕ}
    (h1 : ExtProp4 Ψ₁) (h2 : ExtProp4 Ψ₂) (n : ℕ) (S : BFState Ψ₁ Ψ₂) :
    BFState Ψ₁ Ψ₂ :=
  (forthStep h1 n (forthStep h2 n S).swap).swap

lemma bfStep_sub {Ψ₁ Ψ₂ : Hypertournament 4 ℕ}
    (h1 : ExtProp4 Ψ₁) (h2 : ExtProp4 Ψ₂) (n : ℕ) (S : BFState Ψ₁ Ψ₂) :
    BFSub S (bfStep h1 h2 n S) :=
  (forthStep_sub h2 n S).trans (forthStep_sub h1 n (forthStep h2 n S).swap).swap

lemma bfStep_mem_u {Ψ₁ Ψ₂ : Hypertournament 4 ℕ}
    (h1 : ExtProp4 Ψ₁) (h2 : ExtProp4 Ψ₂) (n : ℕ) (S : BFState Ψ₁ Ψ₂) :
    ∃ i : Fin (bfStep h1 h2 n S).len, (bfStep h1 h2 n S).u i = n := by
  obtain ⟨i0, hi0⟩ := forthStep_mem_u h2 n S
  obtain ⟨hle, hu, _⟩ := (forthStep_sub h1 n (forthStep h2 n S).swap).swap
  exact ⟨Fin.castLE hle i0, (hu i0).trans hi0⟩

lemma bfStep_mem_v {Ψ₁ Ψ₂ : Hypertournament 4 ℕ}
    (h1 : ExtProp4 Ψ₁) (h2 : ExtProp4 Ψ₂) (n : ℕ) (S : BFState Ψ₁ Ψ₂) :
    ∃ j : Fin (bfStep h1 h2 n S).len, (bfStep h1 h2 n S).v j = n :=
  forthStep_mem_u h1 n (forthStep h2 n S).swap

lemma iso_of_extProp4 {Ψ₁ Ψ₂ : Hypertournament 4 ℕ}
    (h1 : ExtProp4 Ψ₁) (h2 : ExtProp4 Ψ₂)
    {k₀ : ℕ} (a b : Fin k₀ ↪ ℕ) (hab : Preserves (pullback Ψ₁ a) Ψ₂ b) :
    ∃ g : Equiv.Perm ℕ, Preserves Ψ₁ Ψ₂ g.toEmbedding ∧ ∀ i : Fin k₀, g (a i) = b i := by
  let chain : ℕ → BFState Ψ₁ Ψ₂ := fun n =>
    Nat.rec ⟨k₀, a, b, hab⟩ (fun m S => bfStep h1 h2 m S) n
  have hchain_succ : ∀ n, chain (n + 1) = bfStep h1 h2 n (chain n) := fun _ => rfl
  have hchain_sub : ∀ {m n : ℕ}, m ≤ n → BFSub (chain m) (chain n) := by
    intro m n hmn
    induction hmn with
    | refl => exact BFSub.refl _
    | step _ ih => exact ih.trans (bfStep_sub h1 h2 _ _)
  have hu_surj : ∀ x : ℕ, ∃ i : Fin (chain (x + 1)).len, (chain (x + 1)).u i = x :=
    fun x => bfStep_mem_u h1 h2 x (chain x)
  have hv_surj : ∀ y : ℕ, ∃ j : Fin (chain (y + 1)).len, (chain (y + 1)).v j = y :=
    fun y => bfStep_mem_v h1 h2 y (chain y)
  have hcoh_uv : ∀ {M N : ℕ} (i : Fin (chain M).len) (j : Fin (chain N).len),
      (chain M).u i = (chain N).u j → (chain M).v i = (chain N).v j := by
    intro M N i j heq
    let K := max M N
    obtain ⟨hMK, huM, hvM⟩ := hchain_sub (Nat.le_max_left M N)
    obtain ⟨hNK, huN, hvN⟩ := hchain_sub (Nat.le_max_right M N)
    have hidx : Fin.castLE hMK i = Fin.castLE hNK j :=
      (chain K).u.injective ((huM i).trans (heq.trans (huN j).symm))
    rw [← hvM i, hidx, hvN j]
  have hcoh_vu : ∀ {M N : ℕ} (i : Fin (chain M).len) (j : Fin (chain N).len),
      (chain M).v i = (chain N).v j → (chain M).u i = (chain N).u j := by
    intro M N i j heq
    let K := max M N
    obtain ⟨hMK, huM, hvM⟩ := hchain_sub (Nat.le_max_left M N)
    obtain ⟨hNK, huN, hvN⟩ := hchain_sub (Nat.le_max_right M N)
    have hidx : Fin.castLE hMK i = Fin.castLE hNK j :=
      (chain K).v.injective ((hvM i).trans (heq.trans (hvN j).symm))
    rw [← huM i, hidx, huN j]
  let gFun : ℕ → ℕ := fun x => (chain (x + 1)).v (Classical.choose (hu_surj x))
  let gInv : ℕ → ℕ := fun y => (chain (y + 1)).u (Classical.choose (hv_surj y))
  have hgFun_apply : ∀ (N : ℕ) (i : Fin (chain N).len),
      gFun ((chain N).u i) = (chain N).v i := by
    intro N i
    dsimp only [gFun]
    exact @hcoh_uv ((chain N).u i + 1) N
      (Classical.choose (hu_surj ((chain N).u i))) i
      (Classical.choose_spec (hu_surj ((chain N).u i)))
  have hgInv_apply : ∀ (N : ℕ) (j : Fin (chain N).len),
      gInv ((chain N).v j) = (chain N).u j := by
    intro N j
    dsimp only [gInv]
    exact @hcoh_vu ((chain N).v j + 1) N
      (Classical.choose (hv_surj ((chain N).v j))) j
      (Classical.choose_spec (hv_surj ((chain N).v j)))
  let g : Equiv.Perm ℕ :=
    { toFun := gFun
      invFun := gInv
      left_inv := fun x => by
        let i := Classical.choose (hu_surj x)
        have hi : (chain (x + 1)).u i = x := Classical.choose_spec (hu_surj x)
        calc
          gInv (gFun x) = gInv (gFun ((chain (x + 1)).u i)) := by rw [hi]
          _ = gInv ((chain (x + 1)).v i) := congr_arg gInv (hgFun_apply (x + 1) i)
          _ = (chain (x + 1)).u i := hgInv_apply (x + 1) i
          _ = x := hi
      right_inv := fun y => by
        let j := Classical.choose (hv_surj y)
        have hj : (chain (y + 1)).v j = y := Classical.choose_spec (hv_surj y)
        calc
          gFun (gInv y) = gFun (gInv ((chain (y + 1)).v j)) := by rw [hj]
          _ = gFun ((chain (y + 1)).u j) := congr_arg gFun (hgInv_apply (y + 1) j)
          _ = (chain (y + 1)).v j := hgFun_apply (y + 1) j
          _ = y := hj }
  refine ⟨g, ?_, fun i => hgFun_apply 0 i⟩
  intro t
  let N : ℕ := Finset.univ.sup t + 1
  have ht_in : ∀ r : Fin 4, ∃ i : Fin (chain N).len, (chain N).u i = t r := by
    intro r
    have hle : t r + 1 ≤ N := by
      have : t r ≤ Finset.univ.sup t := Finset.le_sup (f := t) (Finset.mem_univ r)
      omega
    obtain ⟨i0, hi0⟩ := hu_surj (t r)
    obtain ⟨hsub, hu, _⟩ := hchain_sub hle
    exact ⟨Fin.castLE hsub i0, (hu i0).trans hi0⟩
  let sFun : Fin 4 → Fin (chain N).len := fun r => Classical.choose (ht_in r)
  have hs_val : ∀ r : Fin 4, (chain N).u (sFun r) = t r :=
    fun r => Classical.choose_spec (ht_in r)
  have hs_inj : Function.Injective sFun := fun r1 r2 h =>
    t.injective ((hs_val r1).symm.trans ((congr_arg (chain N).u h).trans (hs_val r2)))
  let s : Fin 4 ↪ Fin (chain N).len := ⟨sFun, hs_inj⟩
  have hsu : s.trans (chain N).u = t := DFunLike.ext _ _ hs_val
  have hsv : s.trans (chain N).v = t.trans g.toEmbedding := by
    refine DFunLike.ext _ _ fun r => ?_
    change (chain N).v (sFun r) = gFun (t r)
    rw [← hs_val r]
    exact (hgFun_apply N (sFun r)).symm
  have hiso := (chain N).iso s
  change Ψ₂.orient (s.trans (chain N).v) = Ψ₁.orient (s.trans (chain N).u) at hiso
  rw [hsv, hsu] at hiso
  exact hiso

/-! ### Section 5: Generic even 5-hypertournament M and refutation of Conjecture 1.4 formalization -/

noncomputable def M_even5 : Hypertournament 5 ℕ := coboundary4 Phi

lemma evenAge_M_even5 : EvenAge M_even5 := by
  refine ⟨⟨2, rfl⟩, fun A => ?_⟩
  constructor
  · rintro ⟨f, hf⟩ t
    have h := isEven_coboundary4 Phi (t.trans f)
    have hterm : ∀ i : Fin 6, M_even5.orient (i.succAboveEmb.trans (t.trans f)) =
        A.2.orient (i.succAboveEmb.trans t) := fun i => hf (i.succAboveEmb.trans t)
    change (∑ i : Fin 6, M_even5.orient (i.succAboveEmb.trans (t.trans f))) = 0 at h
    simp_rw [hterm] at h
    exact h
  · intro hEven
    rcases A with ⟨k, H⟩
    cases k with
    | zero =>
        exact ⟨Function.Embedding.ofIsEmpty, fun t => (IsEmpty.false (t 0)).elim⟩
    | succ m =>
        obtain ⟨ψ, rfl⟩ := exists_potential_of_isEven H hEven
        obtain ⟨f, hf⟩ := embeds4_of_extProp4 extProp4_Phi (m + 1) ψ
        refine ⟨f, fun t => ?_⟩
        change (∑ i : Fin 5, Phi.orient (i.succAboveEmb.trans (t.trans f))) =
          ∑ i : Fin 5, ψ.orient (i.succAboveEmb.trans t)
        exact Finset.sum_congr rfl fun i _ => hf (i.succAboveEmb.trans t)

lemma forbiddingAge_M_even5 : ForbiddingAge (n := 2) M_even5 := by
  refine ⟨({B0, B2} : Set (FiniteHypertournament 5)), ?_, ?_⟩
  · intro A hA
    rcases hA with rfl | rfl
    · exact pairCancelling_B0
    · exact pairCancelling_B2
  · intro A
    rw [evenAge_M_even5.2 A, isEven_iff_omits_B0_B2 A]
    simp

lemma isHomogeneous_M_even5 : IsHomogeneous M_even5 := by
  intro k a b hab
  let ψ₁ : Hypertournament 4 (Fin k) := pullback Phi a
  let ψ₂ : Hypertournament 4 (Fin k) := pullback Phi b
  have hcb : coboundary4 ψ₁ = coboundary4 ψ₂ := by
    apply hypertournament_ext
    intro t
    exact hab t
  obtain ⟨σ, hσ⟩ := potential_diff_switch ψ₁ ψ₂ hcb
  let A₀ : Finset ℕ := Finset.univ.image a
  let σ₀ : Finset ℕ → ZMod 2 := fun U =>
    if h : ∃ E : Finset (Fin k), E.image a = U then σ (Classical.choose h) else 0
  have hsupp : ∀ U : Finset ℕ, ¬ U ⊆ A₀ → σ₀ U = 0 := by
    intro U hnot
    dsimp only [σ₀]
    refine dif_neg ?_
    rintro ⟨E, rfl⟩
    exact hnot (Finset.image_subset_iff.mpr fun j _ => Finset.mem_image_of_mem a (Finset.mem_univ j))
  have hσ₀_image : ∀ E : Finset (Fin k), σ₀ (E.image a) = σ E := by
    intro E
    have hex : ∃ E' : Finset (Fin k), E'.image a = E.image a := ⟨E, rfl⟩
    have heq : Classical.choose hex = E :=
      Finset.image_injective a.injective (Classical.choose_spec hex)
    dsimp only [σ₀]
    rw [dif_pos hex, heq]
  let Phi' : Hypertournament 4 ℕ := switchHyper Phi σ₀
  have hExt' : ExtProp4 Phi' := extProp4_switchHyper extProp4_Phi A₀ σ₀ hsupp
  have hcb_Phi' : coboundary4 Phi' = M_even5 := coboundary4_switchHyper Phi σ₀
  have hiso_ab : Preserves (pullback Phi' a) Phi b := by
    intro s
    have himg : Finset.univ.image (s.trans a) = (Finset.univ.image s).image a := by
      rw [Finset.image_image]; rfl
    have hsum_eq : (∑ x ∈ Finset.univ.image (s.trans a),
        σ₀ ((Finset.univ.image (s.trans a)).erase x)) =
        ∑ j ∈ Finset.univ.image s, σ ((Finset.univ.image s).erase j) := by
      rw [himg, Finset.sum_image (fun j1 _ j2 _ h => a.injective h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.image_erase a.injective, hσ₀_image]
    have hsw_s : (switchHyper ψ₁ σ).orient s = ψ₂.orient s := by rw [hσ]
    change Phi.orient (s.trans b) = (switchHyper Phi σ₀).orient (s.trans a)
    unfold switchHyper at hsw_s ⊢
    dsimp only at hsw_s ⊢
    rw [hsum_eq]
    exact hsw_s.symm
  obtain ⟨g, hg_pres, hg_ab⟩ := iso_of_extProp4 hExt' extProp4_Phi a b hiso_ab
  refine ⟨g, ?_, hg_ab⟩
  intro t
  have hcb_pres : (coboundary4 Phi).orient (t.trans g.toEmbedding) = (coboundary4 Phi').orient t := by
    change (∑ i : Fin 5, Phi.orient ((i.succAboveEmb.trans t).trans g.toEmbedding)) =
      ∑ i : Fin 5, Phi'.orient (i.succAboveEmb.trans t)
    exact Finset.sum_congr rfl fun i _ => hg_pres (i.succAboveEmb.trans t)
  rw [hcb_Phi'] at hcb_pres
  exact hcb_pres

theorem disproof_main : ¬ (∀ (n : ℕ) (M : Hypertournament (n + 3) ℕ), IsHomogeneous M →
    ExactlyOne (ForbiddingAge M) (EvenAge M) (IsCyclicOrder M)) := by
  intro hmain
  have hex := hmain 2 M_even5 isHomogeneous_M_even5
  have hForb := forbiddingAge_M_even5
  have hEven := evenAge_M_even5
  rcases hex with ⟨_, hnotEven, _⟩ | ⟨_, hnotForb, _⟩ | ⟨_, hnotForb, _⟩
  · exact hnotEven hEven
  · exact hnotForb hForb
  · exact hnotForb hForb

end Disproof_2611_20784

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2611_20784.main) :=
  Disproof_2611_20784.disproof_main
