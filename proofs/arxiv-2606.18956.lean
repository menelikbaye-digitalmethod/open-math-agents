import OMAStatements.S_arxiv_2606_18956

namespace OMA.S_arxiv_2606_18956_Proof

open OMA.S_arxiv_2606_18956
open scoped Classical

/-! ### Part 1: Recurrence for `RProb` -/

private lemma RProb_recurrence (q n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * RProb q n = 1 + ∑ m ∈ Finset.range (n - q), RProb q m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [RProb]
  have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc, mul_one_div_cancel hne, one_mul]
  rw [Finset.sum_range_succ, if_pos rfl]
  have hsub :
      (∑ j ∈ Finset.range k,
          if j = k then (1 : ℝ) else if k - j ≤ q then 0 else RProb q (k - j - q)) =
      ∑ m ∈ Finset.range (k + 1 - q), RProb q m := by
    have h1 :
        (∑ j ∈ Finset.range k,
            if j = k then (1 : ℝ) else if k - j ≤ q then 0 else RProb q (k - j - q)) =
        ∑ j ∈ Finset.range k, if k - j ≤ q then 0 else RProb q (k - j - q) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [if_neg (by omega)]
    rw [h1]
    by_cases hkq : k ≤ q
    · have hzero : k + 1 - q ≤ 1 := by omega
      have hL : (∑ j ∈ Finset.range k, if k - j ≤ q then (0 : ℝ) else RProb q (k - j - q)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [if_pos (by omega)]
      rw [hL]
      cases hcase : k + 1 - q with
      | zero => simp
      | succ d =>
        have hd : d = 0 := by omega
        subst hd
        simp [RProb]
    · push Not at hkq
      have hsplit : Finset.range (k + 1 - q) = insert 0 ((Finset.range (k - q)).map ⟨(· + 1), Nat.succ_injective⟩) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · intro hx
          cases x with
          | zero => left; rfl
          | succ y => right; exact ⟨y, by omega, rfl⟩
        · rintro (rfl | ⟨y, hy, rfl⟩) <;> omega
      rw [hsplit, Finset.sum_insert (by simp), RProb, zero_add, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      have hfilt :
          (∑ j ∈ Finset.range k, if k - j ≤ q then (0 : ℝ) else RProb q (k - j - q)) =
          ∑ j ∈ Finset.range (k - q), RProb q (k - j - q) := by
        rw [← Finset.sum_filter_ne_zero]
        symm
        rw [← Finset.sum_filter_ne_zero]
        refine Finset.sum_congr ?_ (fun j hj => ?_)
        · ext j
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hj, hne0⟩
            refine ⟨by omega, ?_⟩
            rw [if_neg (by omega)]; exact hne0
          · rintro ⟨hj, hne0⟩
            by_cases hle : k - j ≤ q
            · rw [if_pos hle] at hne0; exact absurd rfl hne0
            · rw [if_neg hle] at hne0
              exact ⟨by omega, hne0⟩
        · rw [Finset.mem_filter, Finset.mem_range] at hj
          by_cases hle : k - j ≤ q
          · rw [if_pos hle] at hj; exact absurd rfl hj.2
          · rw [if_neg hle]
      rw [hfilt]
      refine Finset.sum_bij (fun j _ => k - q - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
      · intro b hb; rw [Finset.mem_range] at hb
        exact ⟨k - q - 1 - b, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj; rw [Finset.mem_range] at hj
        congr 1; omega
  rw [hsub, add_comm]

/-! ### Part 2: Cycle Decomposition & Exact Coupling (Theorem 1) -/

private lemma cycleLen_pos {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : 0 < cycleLen π i := by
  unfold cycleLen
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl π i⟩⟩

private lemma cycleLen_eq_one_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    cycleLen π i = 1 ↔ π i = i := by
  unfold cycleLen
  constructor
  · intro hcard
    have hi : i ∈ Finset.univ.filter (fun j : Fin n => π.SameCycle i j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl π i⟩
    have hpi : π i ∈ Finset.univ.filter (fun j : Fin n => π.SameCycle i j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, by simp⟩⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    rw [ha, Finset.mem_singleton] at hi hpi
    exact hpi.trans hi.symm
  · intro hfix
    have hset : Finset.univ.filter (fun j : Fin n => π.SameCycle i j) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨m, rfl⟩
        have hpow : ∀ z : ℤ, (π ^ z) i = i := by
          intro z
          induction z using Int.induction_on with
          | zero => rfl
          | succ k ih => rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hfix, ih]
          | pred k ih =>
            have hinv : π⁻¹ i = i := by
              have := congrArg (fun x => π⁻¹ x) hfix
              simpa using this.symm
            rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv, ih]
        exact hpow m
      · rintro rfl; exact Equiv.Perm.SameCycle.refl π j
    rw [hset, Finset.card_singleton]

private lemma cycleLen_of_sameCycle {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n}
    (h : π.SameCycle i j) : cycleLen π i = cycleLen π j := by
  unfold cycleLen
  congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩

private lemma cycleLen_conj {n : ℕ} (σ π : Equiv.Perm (Fin n)) (i : Fin n) :
    cycleLen (σ * π * σ⁻¹) (σ i) = cycleLen π i := by
  unfold cycleLen
  refine Finset.card_bij (fun j _ => σ⁻¹ j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hj with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [conj_zpow] at hm
    have := congrArg (fun x => σ⁻¹ x) hm
    simpa [Equiv.Perm.mul_apply] using this
  · intro a _ b _ hab; exact σ⁻¹.injective hab
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨σ b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    rcases hb with ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    rw [conj_zpow]
    simp [Equiv.Perm.mul_apply]

private lemma sameCycle_set_eq_pow_image {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    let C := Finset.univ.filter (fun j : Fin n => π.SameCycle x j)
    (∀ k : ℕ, (π ^ k) x ∈ C) ∧
    (∀ a b : Fin C.card, (π ^ a.val) x = (π ^ b.val) x → a = b) ∧
    (π ^ C.card) x = x ∧
    (∀ y ∈ C, ∃ k : Fin C.card, (π ^ k.val) x = y) := by
  intro C
  have hmem : ∀ k : ℕ, (π ^ k) x ∈ C := fun k =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(k : ℤ), by simp⟩⟩
  -- Let `d` be the minimal positive integer with `(π ^ d) x = x`.
  have hex : ∃ d : ℕ, 0 < d ∧ (π ^ d) x = x := by
    have hnotinj : ¬ Function.Injective (fun k : ℕ => (π ^ k) x) := by
      intro hinj
      have : Finite ℕ := Finite.of_injective _ hinj
      exact not_finite ℕ
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨a, b, hab, hne⟩ := hnotinj
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm hne.symm (by omega)
    refine ⟨b - a, by omega, ?_⟩
    have h1 : (π ^ a) ((π ^ (b - a)) x) = (π ^ a) x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, show a + (b - a) = b by omega, hab]
    exact (π ^ a).injective h1
  let d := Nat.find hex
  have hd_spec : 0 < d ∧ (π ^ d) x = x := Nat.find_spec hex
  have hd_min : ∀ k, 0 < k → k < d → (π ^ k) x ≠ x := fun k hk1 hk2 h =>
    Nat.find_min hex hk2 ⟨hk1, h⟩
  have hpow_mod : ∀ k : ℕ, (π ^ k) x = (π ^ (k % d)) x := by
    intro k
    have hdiv : k = k % d + d * (k / d) := by have := Nat.div_add_mod k d; omega
    conv_lhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply]
    have hd_mul : ∀ m : ℕ, (π ^ (d * m)) x = x := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hd_spec.2, ih]
    rw [hd_mul]
  have hpow_zmod : ∀ z : ℤ, ∃ k < d, (π ^ z) x = (π ^ k) x := by
    intro z
    have hne0 : (d : ℤ) ≠ 0 := by omega
    refine ⟨(z % (d : ℤ)).toNat, ?_, ?_⟩
    · have h1 : 0 ≤ z % (d : ℤ) := Int.emod_nonneg z hne0
      have h2 : z % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos z (by omega)
      omega
    · have h1 : 0 ≤ z % (d : ℤ) := Int.emod_nonneg z hne0
      have hq : z = z % (d : ℤ) + (d : ℤ) * (z / (d : ℤ)) := by
        linarith [Int.mul_ediv_add_emod z (d : ℤ)]
      have hz_d : (π ^ (d : ℤ)) x = x := by simpa using hd_spec.2
      have hz_dmul : ∀ m : ℤ, (π ^ ((d : ℤ) * m)) x = x := by
        intro m
        induction m using Int.induction_on with
        | zero => simp
        | succ k ih =>
          rw [mul_add, mul_one, zpow_add, Equiv.Perm.mul_apply, hz_d, ih]
        | pred k ih =>
          have hinv : (π ^ (-(d : ℤ))) x = x := by
            have := congrArg (π ^ (-(d : ℤ))) hz_d
            simpa [← Equiv.Perm.mul_apply, ← zpow_add] using this.symm
          rw [mul_sub, mul_one, sub_eq_add_neg, zpow_add, Equiv.Perm.mul_apply, hinv, ih]
      conv_lhs => rw [hq, zpow_add, Equiv.Perm.mul_apply, hz_dmul]
      rw [← zpow_natCast, Int.toNat_of_nonneg h1]
  have hinj_d : ∀ a b : ℕ, a < d → b < d → (π ^ a) x = (π ^ b) x → a = b := by
    intro a b ha hb hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b a hb ha hab.symm (Ne.symm hne) (by omega)
    have h1 : (π ^ a) ((π ^ (b - a)) x) = (π ^ a) x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, show a + (b - a) = b by omega, hab]
    exact hd_min (b - a) (by omega) (by omega) ((π ^ a).injective h1)
  have hC_eq : C = (Finset.range d).image (fun k => (π ^ k) x) := by
    ext y
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨k, hk, hzk⟩ := hpow_zmod z
      exact ⟨k, hk, hzk.symm⟩
    · rintro ⟨k, _, rfl⟩
      exact ⟨(k : ℤ), by simp⟩
  have hcard : C.card = d := by
    rw [hC_eq, Finset.card_image_of_injOn]
    · exact Finset.card_range d
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      exact hinj_d a b ha hb hab
  refine ⟨hmem, fun a b hab => Fin.ext (hinj_d a.val b.val (by omega) (by omega) hab),
    by rw [hcard]; exact hd_spec.2, ?_⟩
  intro y hy
  rw [hC_eq, Finset.mem_image] at hy
  obtain ⟨k, hk, rfl⟩ := hy
  rw [Finset.mem_range] at hk
  exact ⟨⟨k, by omega⟩, rfl⟩

/-- Winning permutations in `Equiv.Perm (Fin n)` for parameter `q`. -/
private noncomputable def winSet (q n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun π : Equiv.Perm (Fin n) => firstShortCycleIsFixed q π)

/-- Bijection between permutations on `Fin n` whose 0-cycle is a fixed `ℓ`-set `C` (`0 ∈ C`)
    and `Equiv.Perm (Fin (ℓ - 1)) × Equiv.Perm (Fin (n - ℓ))`. -/
private noncomputable def permCycleSplit {n ℓ : ℕ} (hn : 0 < n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n)
    (C : Finset (Fin n)) (h0C : (⟨0, hn⟩ : Fin n) ∈ C) (hCcard : C.card = ℓ) :
    (Equiv.Perm (Fin (ℓ - 1)) × Equiv.Perm (Fin (n - ℓ))) → Equiv.Perm (Fin n) := fun ⟨τ, ρ⟩ =>
  let S : Finset (Fin n) := C.erase ⟨0, hn⟩
  let R : Finset (Fin n) := Cᶜ
  have hScard : S.card = ℓ - 1 := by rw [Finset.card_erase_of_mem h0C, hCcard]
  have hRcard : R.card = n - ℓ := by rw [Finset.card_compl, Fintype.card_fin, hCcard]
  let eS : Fin (ℓ - 1) ≃o S := S.orderIsoOfFin hScard
  let eR : Fin (n - ℓ) ≃o R := R.orderIsoOfFin hRcard
  let eC : Fin ℓ ≃ C :=
    { toFun := fun k =>
        if hk : k.val = 0 then ⟨⟨0, hn⟩, h0C⟩
        else
          let s := eS (τ ⟨k.val - 1, by omega⟩)
          ⟨s.val, Finset.mem_of_mem_erase s.prop⟩
      invFun := fun c =>
        if hc : c.val = ⟨0, hn⟩ then ⟨0, by omega⟩
        else
          let k := τ.symm (eS.symm ⟨c.val, Finset.mem_erase.mpr ⟨hc, c.prop⟩⟩)
          ⟨k.val + 1, by omega⟩
      left_inv := fun k => by
        by_cases hk : k.val = 0
        · simp only [hk, ↓reduceDIte]; exact Fin.ext hk.symm
        · simp only [hk, ↓reduceDIte]
          have hne : (eS (τ ⟨k.val - 1, by omega⟩)).val ≠ ⟨0, hn⟩ :=
            (Finset.mem_erase.mp (eS (τ ⟨k.val - 1, by omega⟩)).prop).1
          simp only [hne, ↓reduceDIte, Subtype.coe_eta, OrderIso.symm_apply_apply,
            Equiv.symm_apply_apply]
          exact Fin.ext (by dsimp only; omega)
      right_inv := fun c => by
        by_cases hc : c.val = ⟨0, hn⟩
        · simp only [hc, ↓reduceDIte]; exact Subtype.ext hc.symm
        · simp only [hc, ↓reduceDIte]
          have hne0 : ((τ.symm (eS.symm ⟨c.val, Finset.mem_erase.mpr ⟨hc, c.prop⟩⟩)).val + 1) ≠ 0 := by omega
          simp only [hne0, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta, Equiv.apply_symm_apply,
            OrderIso.apply_symm_apply] }
  let stepC : Equiv.Perm (Fin ℓ) :=
    { toFun := fun k => ⟨(k.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩
      invFun := fun k => ⟨(k.val + (ℓ - 1)) % ℓ, Nat.mod_lt _ (by omega)⟩
      left_inv := fun k => Fin.ext (by
        dsimp only
        rw [Nat.mod_add_mod, show k.val + 1 + (ℓ - 1) = k.val + ℓ by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt])
      right_inv := fun k => Fin.ext (by
        dsimp only
        rw [Nat.mod_add_mod, show k.val + (ℓ - 1) + 1 = k.val + ℓ by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]) }
  let πC : Equiv.Perm C := (eC.symm.trans stepC).trans eC
  let πR : Equiv.Perm R := (eR.toEquiv.symm.trans ρ).trans eR.toEquiv
  let eSum : Fin n ≃ C ⊕ R :=
    { toFun := fun x => if hx : x ∈ C then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
      invFun := fun s => match s with | Sum.inl c => c.val | Sum.inr r => r.val
      left_inv := fun x => by by_cases hx : x ∈ C <;> simp [hx]
      right_inv := fun s => by
        cases s with
        | inl c => simp [c.prop]
        | inr r =>
          have hnot : r.val ∉ C := Finset.mem_compl.mp r.prop
          simp [hnot] }
  (eSum.trans (Equiv.sumCongr πC πR)).trans eSum.symm

private lemma permCycleSplit_props {n ℓ : ℕ} (hn : 0 < n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n)
    (C : Finset (Fin n)) (h0C : (⟨0, hn⟩ : Fin n) ∈ C) (hCcard : C.card = ℓ)
    (τ : Equiv.Perm (Fin (ℓ - 1))) (ρ : Equiv.Perm (Fin (n - ℓ))) :
    let π := permCycleSplit hn hℓ2 hℓn C h0C hCcard (τ, ρ)
    let S := C.erase ⟨0, hn⟩
    let eS := S.orderIsoOfFin (by rw [Finset.card_erase_of_mem h0C, hCcard])
    let eR := Cᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hCcard])
    (∀ k : Fin (ℓ - 1), (π ^ (k.val + 1)) ⟨0, hn⟩ = (eS (τ k)).val) ∧
    (∀ u : Fin (n - ℓ), π (eR u).val = (eR (ρ u)).val) ∧
    (Finset.univ.filter (fun j : Fin n => π.SameCycle ⟨0, hn⟩ j) = C) ∧
    (∀ x ∈ C, cycleLen π x = ℓ) ∧
    (∀ u : Fin (n - ℓ), cycleLen π (eR u).val = cycleLen ρ u) := by
  dsimp only
  set S := C.erase ⟨0, hn⟩
  have hScard : S.card = ℓ - 1 := by rw [Finset.card_erase_of_mem h0C, hCcard]
  have hRcard : Cᶜ.card = n - ℓ := by rw [Finset.card_compl, Fintype.card_fin, hCcard]
  set eS := S.orderIsoOfFin hScard
  set eR := Cᶜ.orderIsoOfFin hRcard
  set π := permCycleSplit hn hℓ2 hℓn C h0C hCcard (τ, ρ)
  -- Explicit action of `π` on `C` and `Cᶜ`:
  let eC : Fin ℓ ≃ C :=
    { toFun := fun k =>
        if hk : k.val = 0 then ⟨⟨0, hn⟩, h0C⟩
        else ⟨(eS (τ ⟨k.val - 1, by omega⟩)).val, Finset.mem_of_mem_erase (eS (τ ⟨k.val - 1, by omega⟩)).prop⟩
      invFun := fun c =>
        if hc : c.val = ⟨0, hn⟩ then ⟨0, by omega⟩
        else ⟨(τ.symm (eS.symm ⟨c.val, Finset.mem_erase.mpr ⟨hc, c.prop⟩⟩)).val + 1, by omega⟩
      left_inv := fun k => by
        by_cases hk : k.val = 0
        · simp only [hk, ↓reduceDIte]; exact Fin.ext hk.symm
        · simp only [hk, ↓reduceDIte]
          have hne : (eS (τ ⟨k.val - 1, by omega⟩)).val ≠ ⟨0, hn⟩ :=
            (Finset.mem_erase.mp (eS (τ ⟨k.val - 1, by omega⟩)).prop).1
          simp only [hne, ↓reduceDIte, Subtype.coe_eta, OrderIso.symm_apply_apply,
            Equiv.symm_apply_apply]
          exact Fin.ext (by dsimp only; omega)
      right_inv := fun c => by
        by_cases hc : c.val = ⟨0, hn⟩
        · simp only [hc, ↓reduceDIte]; exact Subtype.ext hc.symm
        · simp only [hc, ↓reduceDIte]
          have hne0 : ((τ.symm (eS.symm ⟨c.val, Finset.mem_erase.mpr ⟨hc, c.prop⟩⟩)).val + 1) ≠ 0 := by omega
          simp only [hne0, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta, Equiv.apply_symm_apply,
            OrderIso.apply_symm_apply] }
  have hπC : ∀ k : Fin ℓ, π (eC k).val = (eC ⟨(k.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩).val := by
    intro k
    have hmem : (eC k).val ∈ C := (eC k).prop
    dsimp only [π, permCycleSplit]
    simp only [Equiv.trans_apply, Equiv.coe_fn_mk, hmem, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inl]
    have hinv : (eC.symm ⟨(eC k).val, hmem⟩) = k := by
      rw [Subtype.coe_eta]; exact eC.symm_apply_apply k
    exact congrArg Subtype.val (congrArg eC (congrArg (fun x : Fin ℓ => (⟨(x.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ)) hinv))
  have hπR : ∀ u : Fin (n - ℓ), π (eR u).val = (eR (ρ u)).val := by
    intro u
    have hmem : (eR u).val ∉ C := Finset.mem_compl.mp (eR u).prop
    dsimp only [π, permCycleSplit]
    simp only [Equiv.trans_apply, Equiv.coe_fn_mk, hmem, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inr]
    change (eR (ρ (eR.symm ⟨(eR u).val, Finset.mem_compl.mpr hmem⟩))).val = (eR (ρ u)).val
    rw [Subtype.coe_eta, OrderIso.symm_apply_apply]
  have hπC_pow : ∀ m : ℕ, (π ^ m) ⟨0, hn⟩ = (eC ⟨m % ℓ, Nat.mod_lt _ (by omega)⟩).val := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, Equiv.Perm.one_apply]
      have h0 : (⟨0 % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) = ⟨0, by omega⟩ := Fin.ext (Nat.zero_mod ℓ)
      rw [h0]
      simp only [eC, Equiv.coe_fn_mk, ↓reduceDIte]
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hπC]
      congr 2; apply Fin.ext; simp [Nat.mod_add_mod]
  have hπC_k : ∀ k : Fin (ℓ - 1), (π ^ (k.val + 1)) ⟨0, hn⟩ = (eS (τ k)).val := by
    intro k
    rw [hπC_pow]
    have hfin : (⟨(k.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) = ⟨k.val + 1, by omega⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hfin]
    have hne : k.val + 1 ≠ 0 := by omega
    simp only [eC, Equiv.coe_fn_mk, hne, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
  have hπR_zpow : ∀ z : ℤ, ∀ u : Fin (n - ℓ), (π ^ z) (eR u).val = (eR ((ρ ^ z) u)).val := by
    intro z
    induction z using Int.induction_on with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      rw [zpow_add, zpow_one, zpow_add, zpow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          hπR, ih]
    | pred k ih =>
      intro u
      have hinvR : ∀ v : Fin (n - ℓ), π⁻¹ (eR v).val = (eR (ρ⁻¹ v)).val := by
        intro v
        have h1 := hπR (ρ⁻¹ v)
        have hρv : ρ (ρ⁻¹ v) = v := by change (ρ * ρ⁻¹) v = v; simp
        rw [hρv] at h1
        have := congrArg (fun x => π⁻¹ x) h1
        simpa using this.symm
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, zpow_add, zpow_neg_one,
          Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinvR, ih]
  have hπC_pres : ∀ z : ℤ, ∀ x ∈ C, (π ^ z) x ∈ C := by
    intro z
    have h1 : ∀ x ∈ C, π x ∈ C := by
      intro x hx
      have heq : x = (eC (eC.symm ⟨x, hx⟩)).val := by simp
      rw [heq, hπC]; exact (eC _).prop
    have h1inv : ∀ x ∈ C, π⁻¹ x ∈ C := by
      intro x hx
      by_contra hnot
      have hmem := hπR (eR.symm ⟨π⁻¹ x, Finset.mem_compl.mpr hnot⟩)
      have h1' : (eR (eR.symm ⟨π⁻¹ x, Finset.mem_compl.mpr hnot⟩)).val = π⁻¹ x := by simp
      rw [h1'] at hmem
      have h2' : π (π⁻¹ x) = x := by change (π * π⁻¹) x = x; simp
      rw [h2'] at hmem
      exact (Finset.mem_compl.mp (eR _).prop) (hmem ▸ hx)
    induction z using Int.induction_on with
    | zero => intro x hx; simpa using hx
    | succ k ih => intro x hx; rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]; exact ih _ (h1 x hx)
    | pred k ih => intro x hx; rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]; exact ih _ (h1inv x hx)
  have hfilt : Finset.univ.filter (fun j : Fin n => π.SameCycle ⟨0, hn⟩ j) = C := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, rfl⟩; exact hπC_pres z ⟨0, hn⟩ h0C
    · intro hy
      let k := eC.symm ⟨y, hy⟩
      refine ⟨(k.val : ℤ), ?_⟩
      rw [zpow_natCast, hπC_pow]
      have hfin : (⟨k.val % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) = k :=
        Fin.ext (Nat.mod_eq_of_lt k.isLt)
      rw [hfin]
      simp [k]
  have hlenC : ∀ x ∈ C, cycleLen π x = ℓ := by
    intro x hx
    have hsc : π.SameCycle ⟨0, hn⟩ x := by
      have : x ∈ Finset.univ.filter (fun j : Fin n => π.SameCycle ⟨0, hn⟩ j) := hfilt.symm ▸ hx
      exact (Finset.mem_filter.mp this).2
    rw [← cycleLen_of_sameCycle π hsc]
    unfold cycleLen; rw [hfilt, hCcard]
  have hlenR : ∀ u : Fin (n - ℓ), cycleLen π (eR u).val = cycleLen ρ u := by
    intro u
    unfold cycleLen
    refine Finset.card_bij (fun j hj => eR.symm ⟨j, ?_⟩) ?_ ?_ ?_
    · rw [Finset.mem_filter] at hj
      rcases hj.2 with ⟨z, rfl⟩
      rw [hπR_zpow]; exact (eR _).prop
    · intro j hj
      rw [Finset.mem_filter] at hj
      rcases hj.2 with ⟨z, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, ?_⟩⟩
      simp only [hπR_zpow, Subtype.coe_eta, OrderIso.symm_apply_apply]
    · intro a ha b hb hab
      have := congrArg (fun x => (eR x).val) hab
      simpa only [OrderIso.apply_symm_apply] using this
    · intro v hv
      rw [Finset.mem_filter] at hv
      rcases hv.2 with ⟨z, rfl⟩
      refine ⟨(eR ((ρ ^ z) u)).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hπR_zpow z u⟩⟩, ?_⟩
      simp only [Subtype.coe_eta, OrderIso.symm_apply_apply]
  exact ⟨hπC_k, hπR, hfilt, hlenC, hlenR⟩

private lemma card_winSet_recurrence (q n : ℕ) (hq : 1 ≤ q) (hn : 1 ≤ n) :
    (winSet q n).card =
      (n - 1).factorial +
        ∑ ℓ ∈ Finset.Icc (q + 1) (n - 1),
          (n - 1).choose (ℓ - 1) * (ℓ - 1).factorial * (winSet q (n - ℓ)).card := by
  have hn0 : 0 < n := by omega
  let zero : Fin n := ⟨0, hn0⟩
  -- Partition `winSet q n` by `cycleLen π zero ∈ Icc 1 n`:
  have hpart : (winSet q n).card =
      ∑ ℓ ∈ Finset.Icc 1 n, ((winSet q n).filter (fun π => cycleLen π zero = ℓ)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext π
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
      constructor
      · intro hπ
        have hpos := cycleLen_pos π zero
        have hle : cycleLen π zero ≤ n := by
          unfold cycleLen
          exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        exact ⟨cycleLen π zero, ⟨hpos, hle⟩, hπ, rfl⟩
      · rintro ⟨_, _, hπ, _⟩; exact hπ
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro π ha hb
      rw [Finset.mem_filter] at ha hb
      exact hab (ha.2.symm.trans hb.2)
  rw [hpart]
  -- Split off `ℓ = 1`, `2 ≤ ℓ ≤ q`, `q + 1 ≤ ℓ ≤ n - 1`, and `ℓ = n` (if `n ≥ 2`):
  have hlen1 : ((winSet q n).filter (fun π => cycleLen π zero = 1)).card = (n - 1).factorial := by
    have hset : (winSet q n).filter (fun π => cycleLen π zero = 1) =
        Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π zero = zero) := by
      ext π
      simp only [winSet, Finset.mem_filter, Finset.mem_univ, true_and, cycleLen_eq_one_iff]
      constructor
      · exact And.right
      · intro hfix
        exact ⟨⟨zero, (cycleLen_eq_one_iff π zero).mpr hfix, fun j hj => by
          change j.val < (0 : ℕ) at hj; omega⟩, hfix⟩
    rw [hset]
    -- Bijection between `{π | π 0 = 0}` and `Equiv.Perm (Fin (n - 1))`:
    let R : Finset (Fin n) := Finset.univ.erase zero
    have hRcard : R.card = n - 1 := by simp [R]
    let eR : Fin (n - 1) ≃o R := R.orderIsoOfFin hRcard
    have hbij : (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π zero = zero)).card =
        (Finset.univ : Finset (Equiv.Perm (Fin (n - 1)))).card := by
      symm
      refine Finset.card_bij
        (fun ρ _ =>
          let eSum : Fin n ≃ Unit ⊕ Fin (n - 1) :=
            { toFun := fun x => if hx : x = zero then Sum.inl () else Sum.inr (eR.symm ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩⟩)
              invFun := fun s => match s with | Sum.inl () => zero | Sum.inr u => (eR u).val
              left_inv := fun x => by
                by_cases hx : x = zero
                · simp [hx]
                · simp [hx]
              right_inv := fun s => by
                cases s with
                | inl u => cases u; simp
                | inr u =>
                  have hne : (eR u).val ≠ zero := (Finset.mem_erase.mp (eR u).prop).1
                  simp [hne] }
          (eSum.trans (Equiv.sumCongr (Equiv.refl Unit) ρ)).trans eSum.symm)
        ?_ ?_ ?_
      · intro ρ _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp
      · intro ρ₁ _ ρ₂ _ heq
        ext u
        have h1 := Equiv.Perm.congr_fun heq (eR u).val
        have hne : (eR u).val ≠ zero := (Finset.mem_erase.mp (eR u).prop).1
        simp only [Equiv.trans_apply, Equiv.coe_fn_mk, hne, ↓reduceDIte, Subtype.coe_eta,
          OrderIso.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr] at h1
        exact congrArg Fin.val (eR.injective (Subtype.ext h1))
      · intro π hπ
        rw [Finset.mem_filter] at hπ
        have hfix := hπ.2
        let ρ : Equiv.Perm (Fin (n - 1)) :=
          { toFun := fun u => eR.symm ⟨π (eR u).val, Finset.mem_erase.mpr ⟨fun h =>
              (Finset.mem_erase.mp (eR u).prop).1 (π.injective (h.trans hfix.symm)), Finset.mem_univ _⟩⟩
            invFun := fun u => eR.symm ⟨π⁻¹ (eR u).val, Finset.mem_erase.mpr ⟨fun h => by
              have hinv : π⁻¹ zero = zero := by
                have := congrArg (fun x => π⁻¹ x) hfix; simpa using this.symm
              exact (Finset.mem_erase.mp (eR u).prop).1 (π⁻¹.injective (h.trans hinv.symm)), Finset.mem_univ _⟩⟩
            left_inv := fun u => by simp
            right_inv := fun u => by simp }
        refine ⟨ρ, Finset.mem_univ _, ?_⟩
        ext x
        by_cases hx : x = zero
        · subst hx; simp [hfix]
        · simp [ρ, hx]
    rw [hbij, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  -- For `2 ≤ ℓ ≤ q`, no winning perm has `cycleLen π zero = ℓ`:
  have hmid_zero : ∀ ℓ, 2 ≤ ℓ → ℓ ≤ q → ((winSet q n).filter (fun π => cycleLen π zero = ℓ)).card = 0 := by
    intro ℓ hℓ2 hℓq
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π hπ hlen
    rw [winSet, Finset.mem_filter] at hπ
    obtain ⟨i, hi1, hmin⟩ := hπ.2
    by_cases hi0 : i = zero
    · rw [hi0, hlen] at hi1; omega
    · have hlt : zero < i := by
        change (0 : ℕ) < i.val
        by_contra h; exact hi0 (Fin.ext (show i.val = 0 by omega))
      have := hmin zero hlt
      omega
  -- For `ℓ = n` (when `n ≥ 2`), no winning perm has `cycleLen π zero = n`:
  have htop_zero : 2 ≤ n → ((winSet q n).filter (fun π => cycleLen π zero = n)).card = 0 := by
    intro hn2
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π hπ hlen
    rw [winSet, Finset.mem_filter] at hπ
    obtain ⟨i, hi1, _⟩ := hπ.2
    have hall : Finset.univ.filter (fun j : Fin n => π.SameCycle zero j) = Finset.univ :=
      Finset.eq_univ_of_card _ (by unfold cycleLen at hlen; rw [hlen, Fintype.card_fin])
    have hsc : π.SameCycle zero i := (Finset.mem_filter.mp (hall.symm ▸ Finset.mem_univ i)).2
    rw [← cycleLen_of_sameCycle π hsc] at hi1
    omega
  -- For `q + 1 ≤ ℓ ≤ n - 1`, exact count via `permCycleSplit`!
  have hbulk : ∀ ℓ ∈ Finset.Icc (q + 1) (n - 1),
      ((winSet q n).filter (fun π => cycleLen π zero = ℓ)).card =
        (n - 1).choose (ℓ - 1) * (ℓ - 1).factorial * (winSet q (n - ℓ)).card := by
    intro ℓ hℓ
    rw [Finset.mem_Icc] at hℓ
    have hℓ2 : 2 ≤ ℓ := by omega
    have hℓn : ℓ ≤ n := by omega
    let subsets := (Finset.univ.erase zero).powersetCard (ℓ - 1)
    have hsub_part : ((winSet q n).filter (fun π => cycleLen π zero = ℓ)).card =
        ∑ S ∈ subsets,
          ((winSet q n).filter (fun π => Finset.univ.filter (fun j => π.SameCycle zero j) = insert zero S)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext π
        simp only [Finset.mem_biUnion, Finset.mem_filter, subsets, Finset.mem_powersetCard]
        constructor
        · rintro ⟨hπ, hlen⟩
          let C := Finset.univ.filter (fun j : Fin n => π.SameCycle zero j)
          have h0C : zero ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl π zero⟩
          refine ⟨C.erase zero, ⟨Finset.erase_subset_erase zero (Finset.subset_univ _), ?_⟩, hπ, ?_⟩
          · rw [Finset.card_erase_of_mem h0C]; exact congrArg (· - 1) hlen
          · exact (Finset.insert_erase h0C).symm
        · rintro ⟨S, ⟨hSsub, hScard⟩, hπ, hCeq⟩
          have h0nS : zero ∉ S := fun h => (Finset.mem_erase.mp (hSsub h)).1 rfl
          refine ⟨hπ, ?_⟩
          unfold cycleLen; rw [hCeq, Finset.card_insert_of_notMem h0nS, hScard]; omega
      · intro S₁ _ S₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro π h1 h2
        rw [Finset.mem_filter] at h1 h2
        have heq : insert zero S₁ = insert zero S₂ := h1.2.symm.trans h2.2
        have h01 : zero ∉ S₁ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (by assumption)).1 h)).1 rfl
        have h02 : zero ∉ S₂ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (by assumption)).1 h)).1 rfl
        have : S₁ = S₂ := by
          have := congrArg (fun T => T.erase zero) heq
          simpa [Finset.erase_insert h01, Finset.erase_insert h02] using this
        exact hne this
    rw [hsub_part]
    have hper_S : ∀ S ∈ subsets,
        ((winSet q n).filter (fun π => Finset.univ.filter (fun j => π.SameCycle zero j) = insert zero S)).card =
          (ℓ - 1).factorial * (winSet q (n - ℓ)).card := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      have h0nS : zero ∉ S := fun h => (Finset.mem_erase.mp (hS.1 h)).1 rfl
      let C := insert zero S
      let R : Finset (Fin n) := Cᶜ
      have h0C : zero ∈ C := Finset.mem_insert_self zero S
      have hCcard : C.card = ℓ := by rw [Finset.card_insert_of_notMem h0nS, hS.2]; omega
      have hRcard : R.card = n - ℓ := by rw [Finset.card_compl, Fintype.card_fin, hCcard]
      let eR : Fin (n - ℓ) ≃o R := R.orderIsoOfFin hRcard
      have hbij :
          ((winSet q n).filter (fun π => Finset.univ.filter (fun j => π.SameCycle zero j) = C)).card =
          ((Finset.univ : Finset (Equiv.Perm (Fin (ℓ - 1)))) ×ˢ winSet q (n - ℓ)).card := by
        symm
        refine Finset.card_bij (fun p _ => permCycleSplit hn0 hℓ2 hℓn C h0C hCcard p) ?_ ?_ ?_
        · rintro ⟨τ, ρ⟩ hp
          rw [Finset.mem_product] at hp
          have hprops := permCycleSplit_props hn0 hℓ2 hℓn C h0C hCcard τ ρ
          dsimp only at hprops
          rw [Finset.mem_filter]
          refine ⟨?_, hprops.2.2.1⟩
          rw [winSet, Finset.mem_filter] at hp ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          obtain ⟨u, hu1, humin⟩ := hp.2.2
          refine ⟨(eR u).val, ?_, ?_⟩
          · rw [hprops.2.2.2.2 u]; exact hu1
          · intro j hj
            by_cases hjC : j ∈ C
            · rw [hprops.2.2.2.1 j hjC]; omega
            · let v := eR.symm ⟨j, Finset.mem_compl.mpr hjC⟩
              have hv_eq : (eR v).val = j := by simp [v]
              rw [← hv_eq, hprops.2.2.2.2 v]
              apply humin v
              have hltR : eR v < eR u := by
                change (eR v).val < (eR u).val; rw [hv_eq]; exact hj
              exact eR.lt_iff_lt.mp hltR
        · rintro ⟨τ₁, ρ₁⟩ _ ⟨τ₂, ρ₂⟩ _ heq
          have hp1 := permCycleSplit_props hn0 hℓ2 hℓn C h0C hCcard τ₁ ρ₁
          have hp2 := permCycleSplit_props hn0 hℓ2 hℓn C h0C hCcard τ₂ ρ₂
          dsimp only at hp1 hp2
          ext k
          · have h1 := hp1.1 k
            have h2 := hp2.1 k
            rw [heq] at h1
            have := h1.symm.trans h2
            exact congrArg Fin.val ((C.erase zero |>.orderIsoOfFin (by rw [Finset.card_erase_of_mem h0C, hCcard])).injective (Subtype.ext this))
          · have h1 := hp1.2.1 k
            have h2 := hp2.2.1 k
            rw [heq] at h1
            have := h1.symm.trans h2
            exact congrArg Fin.val (eR.injective (Subtype.ext this))
        · intro π hπ
          rw [Finset.mem_filter] at hπ
          obtain ⟨hπwin, hπC⟩ := hπ
          have hsc_props := sameCycle_set_eq_pow_image π zero
          dsimp only at hsc_props
          rw [hπC, hCcard] at hsc_props
          -- Build `τ : Equiv.Perm (Fin (ℓ - 1))` and `ρ : Equiv.Perm (Fin (n - ℓ))` from `π`:
          have hScard : (C.erase zero).card = ℓ - 1 := by rw [Finset.card_erase_of_mem h0C, hCcard]
          let eS := (C.erase zero).orderIsoOfFin hScard
          have hpow_memS : ∀ k : Fin (ℓ - 1), (π ^ (k.val + 1)) zero ∈ C.erase zero := by
            intro k
            refine Finset.mem_erase.mpr ⟨?_, hsc_props.1 (k.val + 1)⟩
            intro heq0
            have h00 : (π ^ (⟨k.val + 1, by omega⟩ : Fin ℓ).val) zero = (π ^ (⟨0, by omega⟩ : Fin ℓ).val) zero := by
              simpa using heq0
            have := hsc_props.2.1 ⟨k.val + 1, by omega⟩ ⟨0, by omega⟩ h00
            have : k.val + 1 = 0 := congrArg Fin.val this
            omega
          let fτ : Fin (ℓ - 1) → Fin (ℓ - 1) := fun k => eS.symm ⟨(π ^ (k.val + 1)) zero, hpow_memS k⟩
          have hfτ_inj : Function.Injective fτ := by
            intro a b hab
            have h1 := congrArg (fun x => (eS x).val) hab
            simp only [fτ, OrderIso.apply_symm_apply] at h1
            have h2 := hsc_props.2.1 ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩ h1
            exact Fin.ext (by have := congrArg Fin.val h2; dsimp only at this; omega)
          let τ : Equiv.Perm (Fin (ℓ - 1)) := Equiv.ofBijective fτ (Finite.injective_iff_bijective.mp hfτ_inj)
          have hπ_Rmem : ∀ u : Fin (n - ℓ), π (eR u).val ∈ Cᶜ := by
            intro u
            rw [Finset.mem_compl]
            intro hmem
            have hsc1 : π.SameCycle zero (π (eR u).val) := (Finset.mem_filter.mp (hπC.symm ▸ hmem)).2
            have hsc2 : π.SameCycle zero (eR u).val := hsc1.trans ⟨-1, by simp⟩
            have hmem' : (eR u).val ∈ C := hπC ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc2⟩
            exact (Finset.mem_compl.mp (eR u).prop) hmem'
          let fρ : Fin (n - ℓ) → Fin (n - ℓ) := fun u => eR.symm ⟨π (eR u).val, hπ_Rmem u⟩
          have hfρ_inj : Function.Injective fρ := by
            intro a b hab
            have h1 := congrArg (fun x => (eR x).val) hab
            simp only [fρ, OrderIso.apply_symm_apply] at h1
            exact eR.injective (Subtype.ext (π.injective h1))
          let ρ : Equiv.Perm (Fin (n - ℓ)) := Equiv.ofBijective fρ (Finite.injective_iff_bijective.mp hfρ_inj)
          -- Verify `permCycleSplit ... (τ, ρ) = π`:
          have hsplit_eq : permCycleSplit hn0 hℓ2 hℓn C h0C hCcard (τ, ρ) = π := by
            have hp := permCycleSplit_props hn0 hℓ2 hℓn C h0C hCcard τ ρ
            dsimp only at hp
            apply Equiv.ext
            intro x
            by_cases hxC : x ∈ C
            · obtain ⟨k, hk⟩ := hsc_props.2.2.2 x hxC
              rw [← hk]
              have hτ_pow : ∀ j : Fin ℓ, (permCycleSplit hn0 hℓ2 hℓn C h0C hCcard (τ, ρ) ^ j.val) zero = (π ^ j.val) zero := by
                intro j
                cases hj : j.val with
                | zero => simp
                | succ m =>
                  have hm : m < ℓ - 1 := by omega
                  have h1 := hp.1 ⟨m, hm⟩
                  have hτ_val : τ ⟨m, hm⟩ = eS.symm ⟨(π ^ (m + 1)) zero, hpow_memS ⟨m, hm⟩⟩ := rfl
                  rw [hτ_val] at h1
                  change (permCycleSplit hn0 hℓ2 hℓn C h0C hCcard (τ, ρ) ^ (m + 1)) zero =
                    (eS (eS.symm ⟨(π ^ (m + 1)) zero, hpow_memS ⟨m, hm⟩⟩)).val at h1
                  rw [OrderIso.apply_symm_apply] at h1
                  exact h1
              by_cases hlast : k.val + 1 < ℓ
              · calc (permCycleSplit hn0 hℓ2 hℓn C h0C hCcard (τ, ρ)) ((π ^ k.val) zero)
                    = (permCycleSplit hn0 hℓ2 hℓn C h0C hCcard (τ, ρ))
                        ((permCycleSplit hn0 hℓ2 hℓn C h0C hCcard (τ, ρ) ^ k.val) zero) := by rw [hτ_pow k]
                  _ = (permCycleSplit hn0 hℓ2 hℓn C h0C hCcard (τ, ρ) ^ (k.val + 1)) zero := by
                        rw [pow_succ', Equiv.Perm.mul_apply]
                  _ = (π ^ (k.val + 1)) zero := hτ_pow ⟨k.val + 1, hlast⟩
                  _ = π ((π ^ k.val) zero) := by rw [pow_succ', Equiv.Perm.mul_apply]
              · have hk_last : k.val = ℓ - 1 := by omega
                have hπ_back : π ((π ^ k.val) zero) = zero := by
                  rw [← Equiv.Perm.mul_apply, ← pow_succ', show k.val + 1 = ℓ by omega]; exact hsc_props.2.2.1
                have hsp_props := sameCycle_set_eq_pow_image (permCycleSplit hn0 hℓ2 hℓn C h0C hCcard (τ, ρ)) zero
                dsimp only at hsp_props
                rw [hp.2.2.1, hCcard] at hsp_props
                calc (permCycleSplit hn0 hℓ2 hℓn C h0C hCcard (τ, ρ)) ((π ^ k.val) zero)
                    = (permCycleSplit hn0 hℓ2 hℓn C h0C hCcard (τ, ρ))
                        ((permCycleSplit hn0 hℓ2 hℓn C h0C hCcard (τ, ρ) ^ k.val) zero) := by rw [hτ_pow k]
                  _ = (permCycleSplit hn0 hℓ2 hℓn C h0C hCcard (τ, ρ) ^ ℓ) zero := by
                        rw [← Equiv.Perm.mul_apply, ← pow_succ', show k.val + 1 = ℓ by omega]
                  _ = zero := hsp_props.2.2.1
                  _ = π ((π ^ k.val) zero) := hπ_back.symm
            · let u := eR.symm ⟨x, Finset.mem_compl.mpr hxC⟩
              have hu : (eR u).val = x := by simp [u]
              rw [← hu, hp.2.1 u]
              have hρ_val : ρ u = eR.symm ⟨π (eR u).val, hπ_Rmem u⟩ := rfl
              rw [hρ_val]
              change (eR (eR.symm ⟨π (eR u).val, hπ_Rmem u⟩)).val = π (eR u).val
              rw [OrderIso.apply_symm_apply]
          refine ⟨(τ, ρ), Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, hsplit_eq⟩
          have hp := permCycleSplit_props hn0 hℓ2 hℓn C h0C hCcard τ ρ
          dsimp only at hp
          rw [hsplit_eq] at hp
          rw [winSet, Finset.mem_filter] at hπwin ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          obtain ⟨i, hi1, himin⟩ := hπwin.2
          have hi_notC : i ∉ C := fun hiC => by
            have := hp.2.2.2.1 i hiC; omega
          let u := eR.symm ⟨i, Finset.mem_compl.mpr hi_notC⟩
          have hu_eq : (eR u).val = i := by simp [u]
          refine ⟨u, ?_, ?_⟩
          · rw [← hp.2.2.2.2 u, hu_eq]; exact hi1
          · intro v hv
            rw [← hp.2.2.2.2 v]
            apply himin (eR v).val
            have hlt : eR v < eR u := eR.lt_iff_lt.mpr hv
            change (eR v).val < (eR u).val at hlt
            rwa [hu_eq] at hlt
      rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [Finset.sum_congr rfl hper_S, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_assoc]
  -- Assemble the sum over `ℓ ∈ Icc 1 n`:
  have h1_mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  rw [← Finset.add_sum_erase _ _ h1_mem, hlen1]
  congr 1
  have hrest :
      (∑ ℓ ∈ (Finset.Icc 1 n).erase 1, ((winSet q n).filter (fun π => cycleLen π zero = ℓ)).card) =
      ∑ ℓ ∈ Finset.Icc (q + 1) (n - 1), ((winSet q n).filter (fun π => cycleLen π zero = ℓ)).card := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro ℓ hℓ
      rw [Finset.mem_Icc] at hℓ
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    · intro ℓ hℓ1 hℓ2
      rw [Finset.mem_erase, Finset.mem_Icc] at hℓ1
      rw [Finset.mem_Icc] at hℓ2
      by_cases hle : ℓ ≤ q
      · exact hmid_zero ℓ (by omega) hle
      · have hℓn : ℓ = n := by omega
        subst hℓn
        exact htop_zero (by omega)
  rw [hrest]
  exact Finset.sum_congr rfl hbulk

private lemma theorem1_coupling (q n : ℕ) (hq : 1 ≤ q) (hn : 1 ≤ n) :
    RProb q n = ((winSet q n).card : ℝ) / (Nat.factorial n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hrec := RProb_recurrence q n hn
    have hcard := card_winSet_recurrence q n hq hn
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hfac_ne : (Nat.factorial n : ℝ) ≠ 0 := by positivity
    have hfac_pred : (Nat.factorial n : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
      cases n with
      | zero => omega
      | succ k => simp [Nat.factorial_succ]
    -- Show `n * ((winSet q n).card / n!) = 1 + ∑ m ∈ range (n - q), RProb q m`:
    have hwin_rec : (n : ℝ) * (((winSet q n).card : ℝ) / (Nat.factorial n : ℝ)) =
        1 + ∑ m ∈ Finset.range (n - q), RProb q m := by
      rw [hcard]
      push_cast
      rw [mul_div_assoc', hfac_pred, mul_div_mul_left _ _ hn_ne]
      rw [add_div, div_self (by positivity : ((n - 1).factorial : ℝ) ≠ 0)]
      congr 1
      rw [Finset.sum_div]
      -- Each term `C(n-1, ℓ-1) * (ℓ-1)! * |winSet q (n-ℓ)| / (n-1)!` equals `RProb q (n-ℓ)`!
      have hterm : ∀ ℓ ∈ Finset.Icc (q + 1) (n - 1),
          (((n - 1).choose (ℓ - 1) : ℝ) * ((ℓ - 1).factorial : ℝ) * ((winSet q (n - ℓ)).card : ℝ)) /
            ((n - 1).factorial : ℝ) = RProb q (n - ℓ) := by
        intro ℓ hℓ
        rw [Finset.mem_Icc] at hℓ
        have hchoose := Nat.choose_mul_factorial_mul_factorial (show ℓ - 1 ≤ n - 1 by omega)
        have hsub : n - 1 - (ℓ - 1) = n - ℓ := by omega
        rw [hsub] at hchoose
        have hchooseR : ((n - 1).choose (ℓ - 1) : ℝ) * ((ℓ - 1).factorial : ℝ) * ((n - ℓ).factorial : ℝ) =
            ((n - 1).factorial : ℝ) := by exact_mod_cast hchoose
        rw [ih (n - ℓ) (by omega) (by omega)]
        have hne1 : ((n - ℓ).factorial : ℝ) ≠ 0 := by positivity
        have hne2 : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
        rw [div_eq_div_iff hne2 hne1]
        linear_combination ((winSet q (n - ℓ)).card : ℝ) * hchooseR
      rw [Finset.sum_congr rfl hterm]
      -- Reindex `m = n - ℓ` (`ℓ ∈ Icc (q + 1) (n - 1)` ↔ `m ∈ Icc 1 (n - q - 1)`):
      by_cases hnq : n ≤ q + 1
      · have hL : Finset.Icc (q + 1) (n - 1) = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hL, Finset.sum_empty]
        cases h : n - q with
        | zero => simp
        | succ d =>
          have hd : d = 0 := by omega
          subst hd; simp [RProb]
      · push Not at hnq
        have hsplit : Finset.range (n - q) = insert 0 ((Finset.range (n - q - 1)).map ⟨(· + 1), Nat.succ_injective⟩) := by
          ext x
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
          constructor
          · intro hx; cases x with | zero => left; rfl | succ y => right; exact ⟨y, by omega, rfl⟩
          · rintro (rfl | ⟨y, hy, rfl⟩) <;> omega
        rw [hsplit, Finset.sum_insert (by simp), RProb, zero_add, Finset.sum_map]
        simp only [Function.Embedding.coeFn_mk]
        refine Finset.sum_bij (fun ℓ _ => n - ℓ - 1) ?_ ?_ ?_ ?_
        · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ; rw [Finset.mem_range]; omega
        · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
        · intro b hb; rw [Finset.mem_range] at hb
          exact ⟨n - 1 - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ; congr 1; omega
    exact mul_left_cancel₀ hn_ne (hrec.trans hwin_rec.symm)

/-! ### Part 3: Corollary 1 (Derangements for `q = 1`) -/

private lemma corollary1_derangements (n : ℕ) (hn : 1 ≤ n) :
    DProb 1 n = (numDerangements n : ℝ) / (Nat.factorial n : ℝ) := by
  rw [DProb, theorem1_coupling 1 n le_rfl hn]
  have hcompl : (winSet 1 n)ᶜ = Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π ∈ derangements (Fin n)) := by
    ext π
    rw [Finset.mem_compl, winSet, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, mem_derangements_iff_fixedPoints_eq_empty, firstShortCycleIsFixed]
    constructor
    · intro hnot
      rw [Set.eq_empty_iff_forall_notMem]
      intro i hi
      rw [Function.mem_fixedPoints] at hi
      -- Let `i₀` be the minimal fixed point of `π`:
      let Ffix : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => π j = j)
      have hne : Ffix.Nonempty :=
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      let i₀ := Ffix.min' hne
      have hi₀_fix : π i₀ = i₀ := (Finset.mem_filter.mp (Finset.min'_mem Ffix hne)).2
      apply hnot
      refine ⟨i₀, (cycleLen_eq_one_iff π i₀).mpr hi₀_fix, fun j hj => ?_⟩
      have hj_pos := cycleLen_pos π j
      by_contra hle
      have hj1 : cycleLen π j = 1 := by omega
      have hj_fix : π j = j := (cycleLen_eq_one_iff π j).mp hj1
      have hle' : i₀ ≤ j := Finset.min'_le Ffix j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_fix⟩)
      exact not_le.mpr hj hle'
    · intro hder ⟨i, hi1, _⟩
      have hfix := (cycleLen_eq_one_iff π i).mp hi1
      have : i ∈ Function.fixedPoints π := hfix
      rw [hder] at this
      exact Set.notMem_empty i this
  have hder_card : (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π ∈ derangements (Fin n))).card =
      numDerangements n := by
    rw [← Fintype.card_subtype]
    simpa [Fintype.card_fin] using card_derangements_eq_numDerangements (Fin n)
  have hsum : (winSet 1 n).card + (winSet 1 n)ᶜ.card = Nat.factorial n := by
    rw [Finset.card_add_card_compl, Fintype.card_perm, Fintype.card_fin]
  rw [hcompl, hder_card] at hsum
  have hfac_ne : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  rw [one_sub_div hfac_ne]
  congr 1
  have hsumR : ((winSet 1 n).card : ℝ) + (numDerangements n : ℝ) = (Nat.factorial n : ℝ) := by
    exact_mod_cast hsum
  linarith

/-! ### Part 4: Section 7 Exact Finite Expectation Formula -/

private lemma section7_exact_expectation (q n : ℕ) (hq : 1 ≤ q) (hn : 1 ≤ n) :
    RProb q n =
      (1 / (Nat.factorial n : ℝ)) *
        ∑ π : Equiv.Perm (Fin n),
          if 0 < shortCycleElts q π then
            ((fixedPointCount π : ℝ) / (shortCycleElts q π : ℝ))
          else 0 := by
  rw [theorem1_coupling q n hq hn, one_div_mul_eq_div]
  congr 1
  have hfac_ne : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hfac_ne
  -- Double count `(σ, π)` such that `firstShortCycleIsFixed q (σ * π * σ⁻¹)`:
  have hLHS : (Nat.factorial n : ℝ) * ((winSet q n).card : ℝ) =
      ∑ σ : Equiv.Perm (Fin n),
        ∑ π : Equiv.Perm (Fin n), if firstShortCycleIsFixed q (σ * π * σ⁻¹) then (1 : ℝ) else 0 := by
    have hinner : ∀ σ : Equiv.Perm (Fin n),
        (∑ π : Equiv.Perm (Fin n), if firstShortCycleIsFixed q (σ * π * σ⁻¹) then (1 : ℝ) else 0) =
          ((winSet q n).card : ℝ) := by
      intro σ
      rw [Finset.sum_boole]
      congr 1
      refine Finset.card_bij (fun π _ => σ * π * σ⁻¹) ?_ ?_ ?_
      · intro π hπ; rw [Finset.mem_filter] at hπ; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ.2⟩
      · intro a _ b _ hab
        have h1 := congrArg (fun x => σ⁻¹ * x * σ) hab
        simpa [mul_assoc] using h1
      · intro τ hτ
        rw [winSet, Finset.mem_filter] at hτ
        refine ⟨σ⁻¹ * τ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa [mul_assoc] using hτ.2
        · group
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [hLHS, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => cycleLen π i ≤ q)
  have hScard : S.card = shortCycleElts q π := rfl
  by_cases hM0 : shortCycleElts q π = 0
  · rw [if_neg (by omega), mul_zero]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [if_neg]
    rintro ⟨i, hi1, _⟩
    have hmem : σ⁻¹ i ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hc := cycleLen_conj σ π (σ⁻¹ i)
      have hinv : σ (σ⁻¹ i) = i := by change (σ * σ⁻¹) i = i; simp
      rw [hinv] at hc
      rw [← hc, hi1]; exact hq
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨σ⁻¹ i, hmem⟩
    omega
  · have hMpos : 0 < shortCycleElts q π := by omega
    rw [if_pos hMpos]
    -- For each `a ∈ S`, let `A(a) = { σ : Equiv.Perm (Fin n) | ∀ b ∈ S, σ a ≤ σ b }`.
    let A : Fin n → Finset (Equiv.Perm (Fin n)) := fun a =>
      Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ b ∈ S, σ a ≤ σ b)
    -- Every `A a` for `a ∈ S` has the same cardinality!
    have hA_eq : ∀ a ∈ S, ∀ a' ∈ S, (A a).card = (A a').card := by
      intro a ha a' ha'
      refine Finset.card_bij (fun σ _ => σ * Equiv.swap a a') ?_ ?_ ?_
      · intro σ hσ
        rw [Finset.mem_filter] at hσ
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb => ?_⟩
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        have hswap_mem : Equiv.swap a a' b ∈ S := by
          by_cases hba : b = a
          · subst hba; simpa using ha'
          · by_cases hba' : b = a'
            · subst hba'; simpa using ha
            · rwa [Equiv.swap_apply_of_ne_of_ne hba hba']
        exact hσ.2 _ hswap_mem
      · intro σ₁ _ σ₂ _ heq; exact mul_right_cancel heq
      · intro τ hτ
        rw [Finset.mem_filter] at hτ
        refine ⟨τ * Equiv.swap a a', Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb => ?_⟩, by simp [mul_assoc]⟩
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        have hswap_mem : Equiv.swap a a' b ∈ S := by
          by_cases hba : b = a
          · subst hba; simpa using ha'
          · by_cases hba' : b = a'
            · subst hba'; simpa using ha
            · rwa [Equiv.swap_apply_of_ne_of_ne hba hba']
        exact hτ.2 _ hswap_mem
    -- The `A a` (`a ∈ S`) partition `Finset.univ : Finset (Equiv.Perm (Fin n))`:
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hpart : (∑ a ∈ S, (A a).card) = Nat.factorial n := by
      rw [← Finset.card_biUnion]
      · have huniv : S.biUnion A = Finset.univ := by
          ext σ
          simp only [Finset.mem_biUnion, A, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have himg_ne : (S.image σ).Nonempty := hS_ne.image σ
          let m := (S.image σ).min' himg_ne
          have hm : m ∈ S.image σ := Finset.min'_mem _ himg_ne
          obtain ⟨a, haS, haeq⟩ := Finset.mem_image.mp hm
          exact ⟨a, haS, fun b hb => haeq.symm ▸ Finset.min'_le _ (σ b) (Finset.mem_image_of_mem σ hb)⟩
        rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      · intro a ha b hb hab
        rw [Function.onFun, Finset.disjoint_left]
        intro σ h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact hab (σ.injective (le_antisymm (h1.2 b hb) (h2.2 a ha)))
    obtain ⟨a₀, ha₀⟩ := hS_ne
    have hcard_each : ∀ a ∈ S, ((A a).card : ℝ) * (shortCycleElts q π : ℝ) = (Nat.factorial n : ℝ) := by
      intro a ha
      have hsum_eq : ∑ b ∈ S, (A b).card = S.card * (A a).card := by
        rw [Finset.sum_congr rfl (fun b hb => hA_eq b hb a ha), Finset.sum_const, smul_eq_mul]
      have hnat : (A a).card * shortCycleElts q π = Nat.factorial n := by
        rw [mul_comm, ← hScard, ← hsum_eq, hpart]
      exact_mod_cast hnat
    -- Now characterize `{ σ | firstShortCycleIsFixed q (σ * π * σ⁻¹) }` as `F.biUnion A` where `F = fixed points of π`:
    let F : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => π i = i)
    have hFS : F ⊆ S := by
      intro i hi
      rw [Finset.mem_filter] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [(cycleLen_eq_one_iff π i).mpr hi.2]; exact hq⟩
    have hwin_eq : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => firstShortCycleIsFixed q (σ * π * σ⁻¹)) =
        F.biUnion A := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, A, F]
      constructor
      · rintro ⟨i, hi1, himin⟩
        let a := σ⁻¹ i
        have ha_eq : σ a = i := by change (σ * σ⁻¹) i = i; simp
        have hc : cycleLen π a = 1 := by
          have := cycleLen_conj σ π a; rw [ha_eq] at this; exact this.symm.trans hi1
        refine ⟨a, (cycleLen_eq_one_iff π a).mp hc, fun b hb => ?_⟩
        by_contra hlt
        push Not at hlt
        rw [ha_eq] at hlt
        have := himin (σ b) hlt
        rw [cycleLen_conj] at this
        have hb_le : cycleLen π b ≤ q := (Finset.mem_filter.mp hb).2
        omega
      · rintro ⟨a, ha_fix, hamin⟩
        refine ⟨σ a, ?_, ?_⟩
        · rw [cycleLen_conj]; exact (cycleLen_eq_one_iff π a).mpr ha_fix
        · intro j hj
          have hnotS : σ⁻¹ j ∉ S := fun hmem => not_le.mpr hj (by simpa using hamin (σ⁻¹ j) hmem)
          have hgt : q < cycleLen π (σ⁻¹ j) := by
            by_contra hle; push Not at hle
            exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
          have hcj := cycleLen_conj σ π (σ⁻¹ j)
          have hinv : σ (σ⁻¹ j) = j := by change (σ * σ⁻¹) j = j; simp
          rw [hinv] at hcj
          rw [hcj]
          exact hgt
    have hdisj : Set.PairwiseDisjoint (F : Set (Fin n)) A := by
      intro a ha b hb hab
      rw [Function.onFun, Finset.disjoint_left]
      intro σ h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hab (σ.injective (le_antisymm (h1.2 b (hFS hb)) (h2.2 a (hFS ha))))
    have hsum_win :
        (∑ σ : Equiv.Perm (Fin n), if firstShortCycleIsFixed q (σ * π * σ⁻¹) then (1 : ℝ) else 0) =
        ((F.biUnion A).card : ℝ) := by
      rw [← hwin_eq, Finset.sum_boole]
    rw [hsum_win, Finset.card_biUnion hdisj]
    have hMne : (shortCycleElts q π : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sum, Finset.sum_congr rfl (fun a ha => show ((A a).card : ℝ) =
        (Nat.factorial n : ℝ) / (shortCycleElts q π : ℝ) from
          eq_div_of_mul_eq hMne (hcard_each a (hFS ha)))]
    rw [Finset.sum_const, nsmul_eq_mul]
    change (fixedPointCount π : ℝ) * ((Nat.factorial n : ℝ) / (shortCycleElts q π : ℝ)) =
      (Nat.factorial n : ℝ) * ((fixedPointCount π : ℝ) / (shortCycleElts q π : ℝ))
    ring

/-! ### Part 5: Section 8 Exact Integral Limit `RProb q n → ρ_q` -/

/-- Differences `c_q(0) = 0`, `c_q(n) = RProb q n - RProb q (n - 1)` for `n ≥ 1`. -/
private noncomputable def diffSeq (q : ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => RProb q (n + 1) - RProb q n

private lemma sum_diffSeq (q n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), diffSeq q k) = RProb q n := by
  induction n with
  | zero => simp [diffSeq, RProb]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, diffSeq]; ring

private lemma diffSeq_one (q : ℕ) : diffSeq q 1 = 1 := by
  have h1 := RProb_recurrence q 1 le_rfl
  rw [Nat.cast_one, one_mul] at h1
  have h0 : RProb q 0 = 0 := by simp [RProb]
  change RProb q 1 - RProb q 0 = 1
  rw [h0, sub_zero, h1]
  cases h : 1 - q with
  | zero => simp
  | succ d =>
    have hd : d = 0 := by omega
    subst hd; simp [RProb]

private lemma diffSeq_recurrence (q n : ℕ) (hq : 1 ≤ q) (hn : 2 ≤ n) :
    (n : ℝ) * diffSeq q n = - ∑ j ∈ Finset.Icc 1 q, if j ≤ n then diffSeq q (n - j) else 0 := by
  have h1 := RProb_recurrence q n (by omega)
  have h2 := RProb_recurrence q (n - 1) (by omega)
  have hdiff : diffSeq q n = RProb q n - RProb q (n - 1) := by
    cases n with
    | zero => omega
    | succ k => rfl
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  -- Subtract `h2` from `h1`:
  have hsub_eq : (n : ℝ) * diffSeq q n =
      (∑ m ∈ Finset.range (n - q), RProb q m) - (∑ m ∈ Finset.range (n - 1 - q), RProb q m) - RProb q (n - 1) := by
    rw [hdiff]
    rw [hn_cast] at h2
    linarith
  rw [hsub_eq]
  by_cases hnq : n ≤ q
  · have h0a : n - q = 0 := by omega
    have h0b : n - 1 - q = 0 := by omega
    rw [h0a, h0b, Finset.range_zero, Finset.sum_empty, sub_self, zero_sub]
    rw [← sum_diffSeq q (n - 1)]
    congr 1
    have hfilt : (∑ j ∈ Finset.Icc 1 q, if j ≤ n then diffSeq q (n - j) else 0) =
        ∑ j ∈ Finset.Icc 1 n, diffSeq q (n - j) := by
      rw [← Finset.sum_filter_ne_zero]
      symm; rw [← Finset.sum_filter_ne_zero]
      refine Finset.sum_congr ?_ (fun j hj => by
        rw [Finset.mem_filter, Finset.mem_Icc] at hj
        by_cases hjn : j ≤ n
        · rw [if_pos hjn]
        · rw [if_neg hjn] at hj; exact absurd rfl hj.2)
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hj1, hj2⟩, hne⟩; exact ⟨⟨hj1, by omega⟩, by rw [if_pos hj2]; exact hne⟩
      · rintro ⟨⟨hj1, hj2⟩, hne⟩
        by_cases hjn : j ≤ n
        · rw [if_pos hjn] at hne; exact ⟨⟨hj1, hjn⟩, hne⟩
        · rw [if_neg hjn] at hne; exact absurd rfl hne
    rw [hfilt]
    refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk; rw [Finset.mem_range] at hk; congr 1; omega
  · push Not at hnq
    have hrange : n - q = (n - 1 - q) + 1 := by omega
    rw [hrange, Finset.sum_range_succ, add_sub_cancel_left]
    rw [← sum_diffSeq q (n - 1 - q), ← sum_diffSeq q (n - 1)]
    have hIcc_eq : (∑ j ∈ Finset.Icc 1 q, if j ≤ n then diffSeq q (n - j) else 0) =
        ∑ j ∈ Finset.Icc 1 q, diffSeq q (n - j) :=
      Finset.sum_congr rfl fun j hj => by rw [Finset.mem_Icc] at hj; rw [if_pos (by omega)]
    rw [hIcc_eq]
    have hsplit : Finset.range ((n - 1) + 1) =
        Finset.range ((n - 1 - q) + 1) ∪ (Finset.Icc 1 q).image (fun j => n - j) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
      constructor
      · intro hk
        by_cases hle : k < n - 1 - q + 1
        · exact Or.inl hle
        · exact Or.inr ⟨n - k, ⟨by omega, by omega⟩, by omega⟩
      · rintro (hk | ⟨j, ⟨hj1, hj2⟩, rfl⟩) <;> omega
    have hdisj : Disjoint (Finset.range ((n - 1 - q) + 1)) ((Finset.Icc 1 q).image (fun j => n - j)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_range] at hk1
      rw [Finset.mem_image] at hk2
      rcases hk2 with ⟨j, hj, rfl⟩
      rw [Finset.mem_Icc] at hj
      omega
    have hinj : Set.InjOn (fun j => n - j) (Finset.Icc 1 q : Set ℕ) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
      dsimp only at hab
      omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image hinj]
    ring

/-- Exponential decay `|diffSeq q n| ≤ C * (1 / 2) ^ n` (so `∑ diffSeq q n * x ^ n` has radius `≥ 2`). -/
private lemma diffSeq_exp_bound (q : ℕ) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |diffSeq q n| ≤ C * ((1 / 2 : ℝ) ^ n) := by
  let N : ℕ := 2 * q * 2 ^ q + 2
  let C : ℝ := ∑ m ∈ Finset.range (N + 1), |diffSeq q m| * (2 : ℝ) ^ m
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun m _ => by positivity
  refine ⟨C, hC0, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hle : n ≤ N
    · have hterm : |diffSeq q n| * (2 : ℝ) ^ n ≤ C :=
        Finset.single_le_sum (f := fun m : ℕ => |diffSeq q m| * (2 : ℝ) ^ m)
          (fun m _ => by positivity) (Finset.mem_range.mpr (by omega))
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      calc |diffSeq q n| = (|diffSeq q n| * (2 : ℝ) ^ n) * ((1 / 2 : ℝ) ^ n) := by
            rw [mul_assoc, ← mul_pow]; norm_num
        _ ≤ C * ((1 / 2 : ℝ) ^ n) := mul_le_mul_of_nonneg_right hterm (by positivity)
    · push Not at hle
      have h2q : 1 ≤ 2 ^ q := Nat.one_le_two_pow
      have hq_le_mul : q ≤ 2 * q * 2 ^ q := by nlinarith
      have hq_lt_n : q < n := by omega
      have hn2 : 2 ≤ n := by omega
      have hrec := diffSeq_recurrence q n hq hn2
      have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
      have habs : (n : ℝ) * |diffSeq q n| ≤ ∑ j ∈ Finset.Icc 1 q, |diffSeq q (n - j)| := by
        calc (n : ℝ) * |diffSeq q n| = |(n : ℝ) * diffSeq q n| := by rw [abs_mul, abs_of_pos hnpos]
          _ = |∑ j ∈ Finset.Icc 1 q, if j ≤ n then diffSeq q (n - j) else 0| := by rw [hrec, abs_neg]
          _ ≤ ∑ j ∈ Finset.Icc 1 q, |if j ≤ n then diffSeq q (n - j) else 0| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ Finset.Icc 1 q, |diffSeq q (n - j)| := by
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [Finset.mem_Icc] at hj
              rw [if_pos (by omega)]
      have hsum_le : (∑ j ∈ Finset.Icc 1 q, |diffSeq q (n - j)|) ≤
          (q : ℝ) * (C * ((1 / 2 : ℝ) ^ (n - q))) := by
        calc (∑ j ∈ Finset.Icc 1 q, |diffSeq q (n - j)|)
            ≤ ∑ j ∈ Finset.Icc 1 q, C * ((1 / 2 : ℝ) ^ (n - j)) := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [Finset.mem_Icc] at hj
              exact ih (n - j) (by omega)
          _ ≤ ∑ _j ∈ Finset.Icc 1 q, C * ((1 / 2 : ℝ) ^ (n - q)) := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [Finset.mem_Icc] at hj
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)) hC0
          _ = (q : ℝ) * (C * ((1 / 2 : ℝ) ^ (n - q))) := by
              rw [Finset.sum_const, Nat.card_Icc, show q + 1 - 1 = q by omega, nsmul_eq_mul]
      have hpow_split : ((1 / 2 : ℝ) ^ (n - q)) = (2 : ℝ) ^ q * ((1 / 2 : ℝ) ^ n) := by
        have h1 : (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ (n - q) * (1 / 2 : ℝ) ^ q := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [h1, ← mul_assoc, mul_comm ((2 : ℝ) ^ q) _, mul_assoc, ← mul_pow]
        norm_num
      have hq2le : (q : ℝ) * (2 : ℝ) ^ q ≤ (n : ℝ) := by
        have hnat : q * 2 ^ q ≤ n := by
          have : q * 2 ^ q ≤ 2 * q * 2 ^ q := by nlinarith
          omega
        exact_mod_cast hnat
      have hbound : (n : ℝ) * |diffSeq q n| ≤ (n : ℝ) * (C * ((1 / 2 : ℝ) ^ n)) := by
        calc (n : ℝ) * |diffSeq q n|
            ≤ (q : ℝ) * (C * ((1 / 2 : ℝ) ^ (n - q))) := habs.trans hsum_le
          _ = ((q : ℝ) * (2 : ℝ) ^ q) * (C * ((1 / 2 : ℝ) ^ n)) := by rw [hpow_split]; ring
          _ ≤ (n : ℝ) * (C * ((1 / 2 : ℝ) ^ n)) := mul_le_mul_of_nonneg_right hq2le (by positivity)
      exact le_of_mul_le_mul_left hbound hnpos

private lemma hasDerivAt_truncLogPoly (q : ℕ) (x : ℝ) :
    HasDerivAt (truncLogPoly q) (∑ j ∈ Finset.Icc 1 q, x ^ (j - 1)) x := by
  unfold truncLogPoly
  have hterm : ∀ j ∈ Finset.Icc 1 q, HasDerivAt (fun y : ℝ => y ^ j / (j : ℝ)) (x ^ (j - 1)) x := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hjpos : 0 < j := by omega
    have hjne : (j : ℝ) ≠ 0 := by positivity
    have h1 := (hasDerivAt_pow j x).div_const (j : ℝ)
    have heq : (j : ℝ) * x ^ (j - 1) / (j : ℝ) = x ^ (j - 1) := mul_div_cancel_left₀ _ hjne
    rwa [heq] at h1
  exact HasDerivAt.fun_sum hterm

private lemma section8_bound_deriv (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ n ≤ 64 * (7 / 8 : ℝ) ^ n := by
  have haux : ((n + 1 : ℕ) : ℝ) * (6 / 7 : ℝ) ^ n ≤ 64 := by
    have hstep : ∀ k : ℕ, (1 : ℝ) + (k : ℝ) * (1 / 6 : ℝ) ≤ (7 / 6 : ℝ) ^ k := by
      intro k
      have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 6 by norm_num) k
      rw [show (1 : ℝ) + 1 / 6 = 7 / 6 by norm_num] at h1
      exact h1
    have hle : ((n + 1 : ℕ) : ℝ) ≤ 6 * ((7 / 6 : ℝ) ^ n) := by
      have := hstep n
      push_cast; linarith
    calc ((n + 1 : ℕ) : ℝ) * (6 / 7 : ℝ) ^ n
        ≤ (6 * (7 / 6 : ℝ) ^ n) * (6 / 7 : ℝ) ^ n := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = 6 := by rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ 64 := by norm_num
  have hmul : (3 / 4 : ℝ) ^ n = (6 / 7 : ℝ) ^ n * (7 / 8 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  rw [hmul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right haux (by positivity)

private lemma section8_hasDerivAt_F (q : ℕ) (C : ℝ) (hC0 : 0 ≤ C)
    (hCbnd : ∀ n : ℕ, |diffSeq q n| ≤ C * ((1 / 2 : ℝ) ^ n))
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun y : ℝ => ∑' n : ℕ, diffSeq q n * y ^ n)
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * diffSeq q (n + 1) * x ^ n) x := by
  have hsumm0 : Summable (fun n : ℕ => diffSeq q n * (0 : ℝ) ^ n) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => C * ((1 / 2 : ℝ) ^ n))
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |diffSeq q n| * |(0 : ℝ)| ^ n
        ≤ (C * (1 / 2 : ℝ) ^ n) * 1 :=
          mul_le_mul (hCbnd n) (by cases n <;> simp) (by positivity) (by positivity)
      _ = C * (1 / 2 : ℝ) ^ n := mul_one _
  have hball : x ∈ Metric.ball (0 : ℝ) (3 / 2) := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; linarith [hx.2]
  let f' : ℕ → ℝ → ℝ := fun n y => diffSeq q n * ((n : ℝ) * y ^ (n - 1))
  let u : ℕ → ℝ := fun n => if n = 0 then 0 else C * 32 * (7 / 8 : ℝ) ^ (n - 1)
  have h_u : ∀ n : ℕ, ∀ y ∈ Metric.ball (0 : ℝ) (3 / 2), ‖f' n y‖ ≤ u n := by
    intro n y hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    cases n with
    | zero => simp [f', u]
    | succ m =>
      simp only [f', u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)), abs_pow]
      have hpow : (1 / 2 : ℝ) ^ m * (3 / 2 : ℝ) ^ m = (3 / 4 : ℝ) ^ m := by rw [← mul_pow]; norm_num
      calc |diffSeq q (m + 1)| * (((m + 1 : ℕ) : ℝ) * |y| ^ m)
          ≤ (C * (1 / 2 : ℝ) ^ (m + 1)) * (((m + 1 : ℕ) : ℝ) * (3 / 2 : ℝ) ^ m) :=
            mul_le_mul (hCbnd (m + 1))
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) (le_of_lt hy) m) (by positivity))
              (by positivity) (by positivity)
        _ = (C / 2) * (((m + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ m) := by
            rw [pow_succ]
            linear_combination (C / 2 * ((m + 1 : ℕ) : ℝ)) * hpow
        _ ≤ (C / 2) * (64 * (7 / 8 : ℝ) ^ m) := mul_le_mul_of_nonneg_left (section8_bound_deriv m) (by positivity)
        _ = C * 32 * (7 / 8 : ℝ) ^ m := by ring
  have hsum_u : Summable u := by
    rw [← summable_nat_add_iff 1]
    simpa [u] using (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (C * 32)
  have hhd := hasDerivAt_tsum_of_isPreconnected (g := fun n y => diffSeq q n * y ^ n) (g' := f')
    (u := u) hsum_u Metric.isOpen_ball (convex_ball (0 : ℝ) (3 / 2)).isPreconnected
    (fun n y _ => (hasDerivAt_pow n y).const_mul (diffSeq q n))
    h_u (y₀ := 0) (Metric.mem_ball_self (by norm_num)) hsumm0 hball
  have hterm_eq : (∑' n : ℕ, f' n x) =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * diffSeq q (n + 1) * x ^ n := by
    rw [Summable.tsum_eq_zero_add (Summable.of_norm_bounded hsum_u fun n => h_u n x hball)]
    simp only [f', Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    congr 1; ext n; ring
  rwa [hterm_eq] at hhd

private lemma section8_limit (q : ℕ) (hq : 1 ≤ q) :
    Filter.Tendsto (fun n => RProb q n) Filter.atTop (nhds (rho q)) ∧
    Filter.Tendsto (fun n => DProb q n) Filter.atTop (nhds (1 - rho q)) := by
  obtain ⟨C, hC0, hCbnd⟩ := diffSeq_exp_bound q hq
  let F : ℝ → ℝ := fun x => ∑' n : ℕ, diffSeq q n * x ^ n
  -- Radius of convergence `≥ 2`, so on `[0, 3/2]` both `∑ c_n x^n` and `∑ n c_n x^{n-1}` converge uniformly!
  have hsumm_F : ∀ x : ℝ, |x| ≤ 3 / 2 → Summable (fun n : ℕ => diffSeq q n * x ^ n) := by
    intro x hx
    refine Summable.of_norm_bounded (g := fun n : ℕ => C * ((3 / 4 : ℝ) ^ n))
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |diffSeq q n| * |x| ^ n
        ≤ (C * (1 / 2 : ℝ) ^ n) * (3 / 2 : ℝ) ^ n :=
          mul_le_mul (hCbnd n) (pow_le_pow_left₀ (abs_nonneg x) hx n) (by positivity) (by positivity)
      _ = C * ((3 / 4 : ℝ) ^ n) := by rw [mul_assoc, ← mul_pow]; norm_num
  have hderiv_F : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt F (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * diffSeq q (n + 1) * x ^ n) x :=
    fun x hx => section8_hasDerivAt_F q C hC0 hCbnd x hx
  -- Prove the exact ODE `F'(x) = 1 - P_q'(x) * F(x)` on `[0, 1]`:
  have hode : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * diffSeq q (n + 1) * x ^ n) =
        1 - (∑ j ∈ Finset.Icc 1 q, x ^ (j - 1)) * F x := by
    intro x hx
    have hsumm_d : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * diffSeq q (n + 1) * x ^ n) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ => C * 32 * (7 / 8 : ℝ) ^ n)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (C * 32)) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)), abs_pow]
      have hxle : |x| ≤ 3 / 2 := by rw [abs_of_nonneg hx.1]; linarith [hx.2]
      have hpow : (1 / 2 : ℝ) ^ n * (3 / 2 : ℝ) ^ n = (3 / 4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      calc ((n + 1 : ℕ) : ℝ) * |diffSeq q (n + 1)| * |x| ^ n
          ≤ ((n + 1 : ℕ) : ℝ) * (C * (1 / 2 : ℝ) ^ (n + 1)) * (3 / 2 : ℝ) ^ n := by
            gcongr; exact hCbnd (n + 1)
        _ = (C / 2) * (((n + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ n) := by
            rw [pow_succ]
            linear_combination (C / 2 * ((n + 1 : ℕ) : ℝ)) * hpow
        _ ≤ (C / 2) * (64 * (7 / 8 : ℝ) ^ n) := mul_le_mul_of_nonneg_left (section8_bound_deriv n) (by positivity)
        _ = C * 32 * (7 / 8 : ℝ) ^ n := by ring
    rw [Summable.tsum_eq_zero_add hsumm_d]
    simp only [Nat.zero_add, Nat.cast_one, pow_zero, mul_one, diffSeq_one]
    have hshift :
        (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * diffSeq q (n + 2) * x ^ (n + 1)) =
        - ∑ j ∈ Finset.Icc 1 q, (∑' n : ℕ, (if j ≤ n + 2 then diffSeq q (n + 2 - j) else 0) * x ^ (n + 1)) := by
      have hterm : ∀ n : ℕ, ((n + 2 : ℕ) : ℝ) * diffSeq q (n + 2) * x ^ (n + 1) =
          - ∑ j ∈ Finset.Icc 1 q, (if j ≤ n + 2 then diffSeq q (n + 2 - j) else 0) * x ^ (n + 1) := by
        intro n
        rw [diffSeq_recurrence q (n + 2) hq (by omega), neg_mul, Finset.sum_mul]
      simp_rw [hterm, tsum_neg]
      congr 1
      rw [Summable.tsum_finsetSum]
      intro j hj
      rw [Finset.mem_Icc] at hj
      refine Summable.of_norm_bounded (g := fun n : ℕ => C * (2 : ℝ) ^ q * (1 / 2 : ℝ) ^ n)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (C * (2 : ℝ) ^ q)) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx.1]
      split_ifs with hle
      · calc |diffSeq q (n + 2 - j)| * x ^ (n + 1)
            ≤ (C * (1 / 2 : ℝ) ^ (n + 2 - j)) * 1 :=
              mul_le_mul (hCbnd _) (pow_le_one₀ hx.1 hx.2) (pow_nonneg hx.1 _) (mul_nonneg hC0 (pow_nonneg (by norm_num) _))
          _ ≤ C * (2 : ℝ) ^ q * (1 / 2 : ℝ) ^ n := by
              rw [mul_one, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ hC0
              have h1 : (1 / 2 : ℝ) ^ (n + 2 - j) ≤ (1 / 2 : ℝ) ^ (n - q) :=
                pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
              have h2 : (1 / 2 : ℝ) ^ (n - q) ≤ (2 : ℝ) ^ q * (1 / 2 : ℝ) ^ n := by
                by_cases hnq : q ≤ n
                · have h3 : (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ (n - q) * (1 / 2 : ℝ) ^ q := by
                    rw [← pow_add, Nat.sub_add_cancel hnq]
                  rw [h3, ← mul_assoc, mul_comm ((2 : ℝ) ^ q) _, mul_assoc, ← mul_pow]; norm_num
                · have h0 : n - q = 0 := by omega
                  rw [h0, pow_zero]
                  have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (q - n) := one_le_pow₀ (by norm_num)
                  have h4 : (2 : ℝ) ^ q * (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (q - n) := by
                    rw [show q = (q - n) + n by omega, pow_add, mul_assoc, ← mul_pow]; norm_num
                  linarith
              exact h1.trans h2
      · simp; positivity
    rw [hshift, sub_eq_add_neg]
    congr 1; congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    -- Show `∑' n, (if j ≤ n + 2 then diffSeq q (n + 2 - j) else 0) * x^(n+1) = x^(j-1) * F x`:
    have hsumm_j : Summable (fun m : ℕ => diffSeq q m * x ^ (m + j - 1)) := by
      have h1 := (hsumm_F x (by rw [abs_of_nonneg hx.1]; linarith [hx.2])).mul_left (x ^ (j - 1))
      refine h1.congr fun m => ?_
      cases m with
      | zero => simp [diffSeq]
      | succ k =>
        rw [show k + 1 + j - 1 = (k + 1) + (j - 1) by omega, pow_add]; ring
    have hFmul : x ^ (j - 1) * F x = ∑' m : ℕ, diffSeq q (m + 1) * x ^ (m + j) := by
      dsimp only [F]
      rw [Summable.tsum_eq_zero_add (hsumm_F x (by rw [abs_of_nonneg hx.1]; linarith [hx.2]))]
      simp only [diffSeq, zero_mul, zero_add, ← tsum_mul_left]
      congr 1; ext m
      rw [show m + j = (j - 1) + (m + 1) by omega, pow_add]; ring
    rw [hFmul]
    -- Reindex `n = m + j - 1`: terms with `n + 2 < j` (i.e. `n < j - 2`) vanish, and `n = j - 2` gives `diffSeq q 0 = 0`!
    have htsum_split : ∀ K : ℕ, ∀ g : ℕ → ℝ, Summable g →
        (∀ k < K, g k = 0) → (∑' n, g n) = ∑' m, g (m + K) := by
      intro K g hg h0
      rw [← Summable.sum_add_tsum_nat_add K hg]
      rw [Finset.sum_eq_zero (fun k hk => h0 k (Finset.mem_range.mp hk)), zero_add]
    have hsumm_lhs : Summable (fun n : ℕ => (if j ≤ n + 2 then diffSeq q (n + 2 - j) else 0) * x ^ (n + 1)) := by
      rw [← summable_nat_add_iff (j - 1)]
      have h1 := (hsumm_F x (by rw [abs_of_nonneg hx.1]; linarith [hx.2])).mul_left (x ^ (j - 1))
      rw [← summable_nat_add_iff 1] at h1
      refine h1.congr fun m => ?_
      rw [if_pos (by omega), show m + (j - 1) + 2 - j = m + 1 by omega,
          show m + (j - 1) + 1 = (j - 1) + (m + 1) by omega, pow_add]; ring
    rw [htsum_split (j - 1) _ hsumm_lhs (fun k hk => by
      by_cases hle : j ≤ k + 2
      · have h0 : k + 2 - j = 0 := by omega
        rw [if_pos hle, h0, diffSeq, zero_mul]
      · rw [if_neg hle, zero_mul])]
    congr 1; ext m
    rw [if_pos (by omega), show m + (j - 1) + 2 - j = m + 1 by omega, show m + (j - 1) + 1 = m + j by omega]
  -- Apply Fundamental Theorem of Calculus to `G x = exp (truncLogPoly q x) * F x`:
  have hderiv_G : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y => Real.exp (truncLogPoly q y) * F y) (Real.exp (truncLogPoly q x)) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have h1 := (hasDerivAt_truncLogPoly q x).exp
    have h2 := hderiv_F x hx
    rw [hode x hx] at h2
    have h3 := h1.mul h2
    have heq : Real.exp (truncLogPoly q x) * (∑ j ∈ Finset.Icc 1 q, x ^ (j - 1)) * F x +
        Real.exp (truncLogPoly q x) * (1 - (∑ j ∈ Finset.Icc 1 q, x ^ (j - 1)) * F x) =
        Real.exp (truncLogPoly q x) := by ring
    rwa [heq] at h3
  have hint_cont : IntervalIntegrable (fun x => Real.exp (truncLogPoly q x)) MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    unfold truncLogPoly
    exact Real.continuous_exp.comp (continuous_finsetSum _ fun j _ => (continuous_pow j).div_const _)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_G hint_cont
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    rw [Summable.tsum_eq_zero_add (hsumm_F 0 (by norm_num))]
    simp [diffSeq]
  have hP1 : truncLogPoly q 1 = harmonicR q := by
    unfold truncLogPoly harmonicR
    refine Finset.sum_congr rfl fun j _ => by simp
  have hF1 : F 1 = rho q := by
    rw [hF0, mul_zero, sub_zero, hP1] at hFTC
    unfold rho
    rw [hFTC, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  -- Finally, `RProb q n = ∑_{k < n + 1} diffSeq q k → ∑' k, diffSeq q k = F 1 = rho q`:
  have hsumm_1 : Summable (diffSeq q) := by
    simpa using hsumm_F 1 (by norm_num)
  have htend_R : Filter.Tendsto (fun n => RProb q n) Filter.atTop (nhds (rho q)) := by
    have htsum : HasSum (diffSeq q) (rho q) := by
      rw [← hF1]
      simpa [F] using hsumm_1.hasSum
    have h1 := htsum.tendsto_sum_nat
    have h2 : Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), diffSeq q k) Filter.atTop (nhds (rho q)) :=
      h1.comp (Filter.tendsto_add_atTop_nat 1)
    exact h2.congr (fun n => sum_diffSeq q n)
  refine ⟨htend_R, ?_⟩
  simpa [DProb] using tendsto_const_nhds.sub htend_R

/-! ### Part 6: Corollary 2 (`rho q → 0` as `q → ∞`) -/

private lemma harmonicR_ge_log_succ (q : ℕ) : Real.log ((q + 1 : ℕ) : ℝ) ≤ harmonicR q := by
  induction q with
  | zero => simp [harmonicR]
  | succ q ih =>
    have hsplit : Finset.Icc 1 (q + 1) = insert (q + 1) (Finset.Icc 1 q) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    unfold harmonicR at ih ⊢
    rw [hsplit, Finset.sum_insert (by simp)]
    have hstep : Real.log (((q + 2 : ℕ) : ℝ)) - Real.log (((q + 1 : ℕ) : ℝ)) ≤ 1 / ((q + 1 : ℕ) : ℝ) := by
      have hpos1 : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((q + 2 : ℕ) : ℝ) := by positivity
      rw [← Real.log_div (ne_of_gt hpos2) (ne_of_gt hpos1)]
      have hle := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
      have heq : ((q + 2 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ) - 1 = 1 / ((q + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [ne_of_gt hpos1]; ring
      linarith
    push_cast at hstep ih ⊢
    rw [show (q : ℝ) + 1 + 1 = (q : ℝ) + 2 by ring]
    linarith

private lemma truncLogPoly_le_neg_log (q : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    truncLogPoly q x ≤ -Real.log (1 - x) := by
  -- Both vanish at `0`, and `P_q'(t) = ∑_{j=1}^q t^{j-1} ≤ 1/(1-t) = (-log(1-t))'` on `[0, x]`:
  have h1 : (∫ t in (0 : ℝ)..x, ∑ j ∈ Finset.Icc 1 q, t ^ (j - 1)) = truncLogPoly q x := by
    have h0 : truncLogPoly q 0 = 0 := by
      unfold truncLogPoly
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      rw [zero_pow (by omega), zero_div]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_truncLogPoly q t)
      ((continuous_finsetSum _ fun j _ => continuous_pow (j - 1)).intervalIntegrable _ _), h0, sub_zero]
  have h2 : (∫ t in (0 : ℝ)..x, (1 - t)⁻¹) = -Real.log (1 - x) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun y => -Real.log (1 - y)) (1 - t)⁻¹ t := by
      intro t ht
      rw [Set.uIcc_of_le hx0] at ht
      have hne : 1 - t ≠ 0 := by linarith [ht.2]
      have h1' : HasDerivAt (fun y : ℝ => 1 - y) (-1) t := (hasDerivAt_id t).const_sub 1
      have h2' : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((1 - t)⁻¹ * (-1)) t :=
        (Real.hasDerivAt_log hne).comp t h1'
      have h3' : HasDerivAt (fun y : ℝ => -Real.log (1 - y)) (-((1 - t)⁻¹ * (-1))) t :=
        h2'.neg
      have heq : -((1 - t)⁻¹ * (-1)) = (1 - t)⁻¹ := by ring
      rwa [heq] at h3'
    have hcont : ContinuousOn (fun t : ℝ => (1 - t)⁻¹) (Set.uIcc 0 x) := by
      refine ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn fun t ht => ?_
      rw [Set.uIcc_of_le hx0] at ht
      linarith [ht.2]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable), sub_zero, Real.log_one, neg_zero, sub_zero]
  rw [← h1, ← h2]
  refine intervalIntegral.integral_mono_on hx0
    ((continuous_finsetSum _ fun j _ => continuous_pow (j - 1)).intervalIntegrable _ _)
    ((ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn fun t ht => by
      rw [Set.uIcc_of_le hx0] at ht; change 1 - t ≠ 0; linarith [ht.2]).intervalIntegrable) fun t ht => ?_
  have ht1 : 0 < 1 - t := by linarith [ht.2]
  rw [← one_div, le_div_iff₀ ht1]
  have hgeom : (∑ j ∈ Finset.Icc 1 q, t ^ (j - 1)) * (1 - t) = 1 - t ^ q := by
    have hrange : (∑ j ∈ Finset.Icc 1 q, t ^ (j - 1)) = ∑ i ∈ Finset.range q, t ^ i := by
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
      · intro i hi; rw [Finset.mem_range] at hi; exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j _; rfl
    rw [hrange]
    have h := geom_sum_mul_neg t q
    linarith
  rw [hgeom]; have : 0 ≤ t ^ q := pow_nonneg ht.1 q; linarith

private lemma rho_upper_bound (q : ℕ) (hq : 2 ≤ q) :
    0 ≤ rho q ∧ rho q ≤ Real.log (q : ℝ) / ((q : ℝ) + 1) + 1 / (q : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hsplit_pt : (0 : ℝ) < 1 - 1 / (q : ℝ) ∧ 1 - 1 / (q : ℝ) < 1 := by
    have h1q : 1 / (q : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hqpos (by norm_num : (0 : ℝ) < 2)]
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    exact ⟨by linarith, sub_lt_self 1 (by positivity)⟩
  have hcont_exp : Continuous (fun x => Real.exp (truncLogPoly q x)) :=
    Real.continuous_exp.comp (continuous_finsetSum _ fun j _ => (continuous_pow j).div_const _)
  have hnonneg : 0 ≤ rho q := by
    unfold rho
    refine mul_nonneg (le_of_lt (Real.exp_pos _)) ?_
    exact intervalIntegral.integral_nonneg (by norm_num) fun x _ => le_of_lt (Real.exp_pos _)
  refine ⟨hnonneg, ?_⟩
  unfold rho
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_exp.intervalIntegrable 0 (1 - 1 / (q : ℝ)))
    (hcont_exp.intervalIntegrable (1 - 1 / (q : ℝ)) 1)]
  -- Part A: `∫_0^{1-1/q} exp(P_q(x)) dx ≤ ∫_0^{1-1/q} (1-x)⁻¹ dx = log q`:
  have hintA : (∫ x in (0 : ℝ)..(1 - 1 / (q : ℝ)), Real.exp (truncLogPoly q x)) ≤ Real.log (q : ℝ) := by
    have hinv_cont : ContinuousOn (fun x : ℝ => (1 - x)⁻¹) (Set.uIcc 0 (1 - 1 / (q : ℝ))) := by
      refine ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn fun x hx => ?_
      rw [Set.uIcc_of_le (le_of_lt hsplit_pt.1)] at hx
      linarith [hx.2, hsplit_pt.2]
    have hinv_eval : (∫ x in (0 : ℝ)..(1 - 1 / (q : ℝ)), (1 - x)⁻¹) = Real.log (q : ℝ) := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (1 - 1 / (q : ℝ)),
          HasDerivAt (fun y => -Real.log (1 - y)) (1 - t)⁻¹ t := by
        intro t ht
        rw [Set.uIcc_of_le (le_of_lt hsplit_pt.1)] at ht
        have hne : 1 - t ≠ 0 := by linarith [ht.2, hsplit_pt.2]
        have h1' : HasDerivAt (fun y : ℝ => 1 - y) (-1) t := (hasDerivAt_id t).const_sub 1
        have h2' : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((1 - t)⁻¹ * (-1)) t :=
          (Real.hasDerivAt_log hne).comp t h1'
        have h3' : HasDerivAt (fun y : ℝ => -Real.log (1 - y)) (-((1 - t)⁻¹ * (-1))) t :=
          h2'.neg
        have heq : -((1 - t)⁻¹ * (-1)) = (1 - t)⁻¹ := by ring
        rwa [heq] at h3'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hinv_cont.intervalIntegrable]
      simp only [sub_sub_cancel, sub_zero, Real.log_one, neg_zero, one_div, Real.log_inv, neg_neg]
    rw [← hinv_eval]
    refine intervalIntegral.integral_mono_on (le_of_lt hsplit_pt.1)
      (hcont_exp.intervalIntegrable _ _) hinv_cont.intervalIntegrable fun x hx => ?_
    have hxlt : x < 1 := lt_of_le_of_lt hx.2 hsplit_pt.2
    have hle := truncLogPoly_le_neg_log q x hx.1 hxlt
    calc Real.exp (truncLogPoly q x)
        ≤ Real.exp (-Real.log (1 - x)) := Real.exp_le_exp.mpr hle
      _ = (1 - x)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by linarith)]
  -- Part B: `∫_{1-1/q}^1 exp(P_q(x)) dx ≤ exp(H_q) / q`:
  have hintB : (∫ x in (1 - 1 / (q : ℝ))..1, Real.exp (truncLogPoly q x)) ≤
      Real.exp (harmonicR q) * (1 / (q : ℝ)) := by
    have hconst : (∫ _x in (1 - 1 / (q : ℝ))..1, Real.exp (harmonicR q)) =
        Real.exp (harmonicR q) * (1 / (q : ℝ)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (le_of_lt hsplit_pt.2)
      (hcont_exp.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) fun x hx => ?_
    refine Real.exp_le_exp.mpr ?_
    unfold truncLogPoly harmonicR
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hx0 : 0 ≤ x := le_trans (le_of_lt hsplit_pt.1) hx.1
    exact div_le_div_of_nonneg_right (pow_le_one₀ hx0 hx.2) (by positivity)
  have hcomb : Real.exp (-harmonicR q) *
      ((∫ x in (0 : ℝ)..(1 - 1 / (q : ℝ)), Real.exp (truncLogPoly q x)) +
       (∫ x in (1 - 1 / (q : ℝ))..1, Real.exp (truncLogPoly q x))) ≤
      Real.exp (-harmonicR q) * Real.log (q : ℝ) + 1 / (q : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hintA hintB) (le_of_lt (Real.exp_pos (-harmonicR q)))
    calc Real.exp (-harmonicR q) *
          ((∫ x in (0 : ℝ)..(1 - 1 / (q : ℝ)), Real.exp (truncLogPoly q x)) +
           (∫ x in (1 - 1 / (q : ℝ))..1, Real.exp (truncLogPoly q x)))
        ≤ Real.exp (-harmonicR q) * (Real.log (q : ℝ) + Real.exp (harmonicR q) * (1 / (q : ℝ))) := h1
      _ = Real.exp (-harmonicR q) * Real.log (q : ℝ) + 1 / (q : ℝ) := by
          rw [mul_add, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hexpH : Real.exp (-harmonicR q) ≤ 1 / ((q : ℝ) + 1) := by
    have hH := harmonicR_ge_log_succ q
    push_cast at hH
    calc Real.exp (-harmonicR q)
        ≤ Real.exp (-Real.log ((q : ℝ) + 1)) := Real.exp_le_exp.mpr (neg_le_neg hH)
      _ = 1 / ((q : ℝ) + 1) := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
  have hlog_nonneg : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  calc Real.exp (-harmonicR q) *
        ((∫ x in (0 : ℝ)..(1 - 1 / (q : ℝ)), Real.exp (truncLogPoly q x)) +
         (∫ x in (1 - 1 / (q : ℝ))..1, Real.exp (truncLogPoly q x)))
      ≤ Real.exp (-harmonicR q) * Real.log (q : ℝ) + 1 / (q : ℝ) := hcomb
    _ ≤ (1 / ((q : ℝ) + 1)) * Real.log (q : ℝ) + 1 / (q : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right hexpH hlog_nonneg) le_rfl
    _ = Real.log (q : ℝ) / ((q : ℝ) + 1) + 1 / (q : ℝ) := by ring

private lemma corollary2_q_tendsto :
    Filter.Tendsto (fun q => rho q) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun q => 1 - rho q) Filter.atTop (nhds 1) := by
  have hlim_ub : Filter.Tendsto (fun q : ℕ => Real.log (q : ℝ) / ((q : ℝ) + 1) + 1 / (q : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun q : ℕ => Real.log (q : ℝ) / (q : ℝ)) Filter.atTop (nhds 0) := by
      have h : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      exact h.comp tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun q : ℕ => (1 : ℝ) / (q : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hlog_le : ∀ᶠ q : ℕ in Filter.atTop,
        0 ≤ Real.log (q : ℝ) / ((q : ℝ) + 1) ∧
        Real.log (q : ℝ) / ((q : ℝ) + 1) ≤ Real.log (q : ℝ) / (q : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 2] with q hq
      have hlog0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
      exact ⟨div_nonneg hlog0 (by positivity),
        div_le_div_of_nonneg_left hlog0 (by positivity) (by linarith)⟩
    have h1' : Filter.Tendsto (fun q : ℕ => Real.log (q : ℝ) / ((q : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
        (hlog_le.mono fun _ h => h.1) (hlog_le.mono fun _ h => h.2)
    simpa using h1'.add h2
  have hrho0 : Filter.Tendsto (fun q => rho q) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_ub ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with q hq; exact (rho_upper_bound q hq).1
    · filter_upwards [Filter.eventually_ge_atTop 2] with q hq; exact (rho_upper_bound q hq).2
  exact ⟨hrho0, by simpa using tendsto_const_nhds.sub hrho0⟩

end OMA.S_arxiv_2606_18956_Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_18956.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q n hq hn
    exact OMA.S_arxiv_2606_18956_Proof.theorem1_coupling q n hq hn
  · intro n hn
    exact OMA.S_arxiv_2606_18956_Proof.corollary1_derangements n hn
  · intro q n hq hn
    exact OMA.S_arxiv_2606_18956_Proof.section7_exact_expectation q n hq hn
  · intro q hq
    exact OMA.S_arxiv_2606_18956_Proof.section8_limit q hq
  · exact OMA.S_arxiv_2606_18956_Proof.corollary2_q_tendsto
