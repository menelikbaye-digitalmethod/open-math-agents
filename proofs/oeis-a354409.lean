import OMAStatements.S_oeis_a354409

namespace OMA.S_oeis_a354409

open Finset Polynomial

/-! ## Step 1: Coset reduction `T n k = F (gcd n k) (n / gcd n k)` -/

private def F (d m : ℕ) : ℕ :=
  if hm : 0 < m then
    ((univ : Finset (Equiv.Perm (Fin d × Fin m))).filter fun π =>
      ∀ p : Fin d × Fin m, π p ≠ p ∧ π p ≠ (p.1, ⟨(p.2.val + 1) % m, Nat.mod_lt _ hm⟩)).card
  else 0

private def z9 (n k d m : ℕ) (hn : 0 < n) (p : Fin d × Fin m) : Fin n :=
  ⟨(p.1.val + p.2.val * k) % n, Nat.mod_lt _ hn⟩

private lemma x1 {n k d m : ℕ} (hn : 0 < n) (hd : d = Nat.gcd n k) (hm : m = n / d) :
    Function.Injective (z9 n k d m hn) := by
  have hd_pos : 0 < d := hd ▸ Nat.gcd_pos_of_pos_left k hn
  have hdn : d ∣ n := hd ▸ Nat.gcd_dvd_left n k
  have hdk : d ∣ k := hd ▸ Nat.gcd_dvd_right n k
  have hdm : d * m = n := by rw [hm]; exact Nat.mul_div_cancel' hdn
  have hcop : Nat.Coprime m (k / d) := by
    have h1 := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left k hn)
    rwa [← hd, ← hm] at h1
  intro ⟨q₁, r₁⟩ ⟨q₂, r₂⟩ heq
  have hmod : (q₁.val + r₁.val * k) % n = (q₂.val + r₂.val * k) % n := congrArg Fin.val heq
  have hq : q₁ = q₂ := by
    have hmod_d : (q₁.val + r₁.val * k) % d = (q₂.val + r₂.val * k) % d := by
      have h1 : (q₁.val + r₁.val * k) % n % d = (q₁.val + r₁.val * k) % d := Nat.mod_mod_of_dvd _ hdn
      have h2 : (q₂.val + r₂.val * k) % n % d = (q₂.val + r₂.val * k) % d := Nat.mod_mod_of_dvd _ hdn
      rw [← h1, ← h2, hmod]
    have hk1 : (r₁.val * k) % d = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right hdk _)
    have hk2 : (r₂.val * k) % d = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right hdk _)
    have hq1 : (q₁.val + r₁.val * k) % d = q₁.val := by
      rw [Nat.add_mod, hk1, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt q₁.isLt]
    have hq2 : (q₂.val + r₂.val * k) % d = q₂.val := by
      rw [Nat.add_mod, hk2, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt q₂.isLt]
    exact Fin.ext (by omega)
  subst hq
  have hr : r₁ = r₂ := by
    have hmeq : q₁.val + r₁.val * k ≡ q₁.val + r₂.val * k [MOD n] := hmod
    have hrk : r₁.val * k ≡ r₂.val * k [MOD n] := Nat.ModEq.add_left_cancel' q₁.val hmeq
    have hsub : ∀ {a b : ℕ}, a ≤ b → b < m → a * k ≡ b * k [MOD n] → a = b := by
      intro a b hab hbm hmk
      have hdvd : n ∣ b * k - a * k := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right k hab)).mp hmk
      rw [← Nat.sub_mul] at hdvd
      have hk_eq : k = d * (k / d) := (Nat.mul_div_cancel' hdk).symm
      rw [← hdm, hk_eq, show (b - a) * (d * (k / d)) = d * ((b - a) * (k / d)) by ring] at hdvd
      have hmdvd : m ∣ (b - a) * (k / d) := (Nat.mul_dvd_mul_iff_left hd_pos).mp hdvd
      have hba : m ∣ b - a := hcop.dvd_of_dvd_mul_right hmdvd
      have hlt : b - a < m := by omega
      have hz := Nat.eq_zero_of_dvd_of_lt hba hlt
      omega
    rcases le_total r₁.val r₂.val with hle | hle
    · exact Fin.ext (hsub hle r₂.isLt hrk)
    · exact Fin.ext (hsub hle r₁.isLt hrk.symm).symm
  exact Prod.ext rfl hr

private lemma q3 {n k d m : ℕ} (hn : 0 < n) (hm0 : 0 < m)
    (hd : d = Nat.gcd n k) (hm : m = n / d) (p : Fin d × Fin m) :
    ((z9 n k d m hn p).val + k) % n =
      (z9 n k d m hn (p.1, ⟨(p.2.val + 1) % m, Nat.mod_lt _ hm0⟩)).val := by
  have hdn : d ∣ n := hd ▸ Nat.gcd_dvd_left n k
  have hdk : d ∣ k := hd ▸ Nat.gcd_dvd_right n k
  have hdm : d * m = n := by rw [hm]; exact Nat.mul_div_cancel' hdn
  have hmk : n ∣ m * k := by
    rcases hdk with ⟨t, ht⟩
    exact ⟨t, by rw [ht, ← hdm]; ring⟩
  dsimp only [z9]
  rw [Nat.mod_add_mod]
  by_cases hlt : p.2.val + 1 < m
  · rw [Nat.mod_eq_of_lt hlt, add_mul, one_mul, ← add_assoc]
  · have heq : p.2.val + 1 = m := by omega
    rw [heq, Nat.mod_self, zero_mul, add_zero]
    have h1 : p.1.val + p.2.val * k + k = p.1.val + m * k := by
      have : p.2.val * k + k = (p.2.val + 1) * k := by ring
      rw [add_assoc, this, heq]
    rw [h1, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hmk, add_zero, Nat.mod_mod]

private lemma q1 {n k : ℕ} (hn : 2 ≤ n) :
    T n k = F (Nat.gcd n k) (n / Nat.gcd n k) := by
  set d := Nat.gcd n k
  set m := n / d
  have hn0 : 0 < n := by omega
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left k hn0
  have hdn : d ∣ n := Nat.gcd_dvd_left n k
  have hdm : d * m = n := Nat.mul_div_cancel' hdn
  have hm0 : 0 < m := by
    by_contra h0
    have : m = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
    rw [this, mul_zero] at hdm; omega
  have hinj := x1 hn0 (d := d) (m := m) rfl rfl
  have hcard : Fintype.card (Fin d × Fin m) = Fintype.card (Fin n) := by
    simp [Fintype.card_prod, hdm]
  let e : Fin d × Fin m ≃ Fin n := Equiv.ofBijective (z9 n k d m hn0)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩)
  unfold T F
  rw [dif_pos hm0]
  refine card_bij (fun π _ => Equiv.permCongr e.symm π) ?_ ?_ ?_
  · intro π hπ
    simp only [mem_filter, mem_univ, true_and] at hπ ⊢
    intro p
    have h := hπ (e p)
    have hshift : ((e p).val + k) % n = (e (p.1, ⟨(p.2.val + 1) % m, Nat.mod_lt _ hm0⟩)).val :=
      q3 hn0 hm0 rfl rfl p
    constructor
    · intro heq
      have h1 : π (e p) = e p := by
        have := congrArg e heq
        simpa [Equiv.permCongr_apply] using this
      exact h.1 (congrArg Fin.val h1)
    · intro heq
      have h1 : π (e p) = e (p.1, ⟨(p.2.val + 1) % m, Nat.mod_lt _ hm0⟩) := by
        have := congrArg e heq
        simpa [Equiv.permCongr_apply] using this
      exact h.2 (by rw [congrArg Fin.val h1, hshift])
  · intro π₁ _ π₂ _ heq
    exact (Equiv.permCongr e.symm).injective heq
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    refine ⟨Equiv.permCongr e σ, ?_, Equiv.symm_apply_apply (Equiv.permCongr e) σ⟩
    simp only [mem_filter, mem_univ, true_and]
    intro i
    let p := e.symm i
    have hp : e p = i := e.apply_symm_apply i
    have h := hσ p
    have hshift : (i.val + k) % n = (e (p.1, ⟨(p.2.val + 1) % m, Nat.mod_lt _ hm0⟩)).val := by
      rw [← hp]; exact q3 hn0 hm0 rfl rfl p
    constructor
    · intro heq
      apply h.1
      have h1 : e (σ p) = e p := Fin.ext (by simpa [Equiv.permCongr_apply, p, hp] using heq)
      exact e.injective h1
    · intro heq
      apply h.2
      have h1 : e (σ p) = e (p.1, ⟨(p.2.val + 1) % m, Nat.mod_lt _ hm0⟩) :=
        Fin.ext (by rw [← hshift]; simpa [Equiv.permCongr_apply, p] using heq)
      exact e.injective h1

private lemma z7 {n : ℕ} (hn : 2 ≤ n) : menage n = F 1 n := by
  unfold menage
  rw [q1 hn]
  simp

/-! ## Step 2: Inclusion-exclusion and matching polynomials -/

private def tgt {d m : ℕ} (hm : 0 < m) (e : (Fin d × Fin m) × Bool) : Fin d × Fin m :=
  if e.2 then (e.1.1, ⟨(e.1.2.val + 1) % m, Nat.mod_lt _ hm⟩) else e.1

private lemma d7 {d m : ℕ} (hm2 : 2 ≤ m) (p : Fin d × Fin m) :
    tgt (by omega : 0 < m) (p, false) ≠ tgt (by omega : 0 < m) (p, true) := by
  intro heq
  have hv : p.2.val = (p.2.val + 1) % m := congrArg (fun x => x.2.val) heq
  by_cases hlt : p.2.val + 1 < m
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have : p.2.val + 1 = m := by omega
    rw [this, Nat.mod_self] at hv; omega

private def d6 {d m : ℕ} (hm : 0 < m) (S : Finset ((Fin d × Fin m) × Bool)) : Prop :=
  Set.InjOn Prod.fst (S : Set ((Fin d × Fin m) × Bool)) ∧
  Set.InjOn (tgt hm) (S : Set ((Fin d × Fin m) × Bool))

private lemma q2 {d m : ℕ} (hm2 : 2 ≤ m)
    (S : Finset ((Fin d × Fin m) × Bool)) (hM : d6 (by omega : 0 < m) S) :
    ((univ : Finset (Equiv.Perm (Fin d × Fin m))).filter
      fun π => ∀ e ∈ S, π e.1 = tgt (by omega : 0 < m) e).card =
    (d * m - S.card).factorial := by
  classical
  have hm : 0 < m := by omega
  let V := Fin d × Fin m
  let A : Finset V := S.image Prod.fst
  let B : Finset V := S.image (tgt hm)
  have hAcard : A.card = S.card := card_image_of_injOn hM.1
  have hBcard : B.card = S.card := card_image_of_injOn hM.2
  -- Build a single permutation `σ₀` extending `S`
  let f1 : (S : Set (V × Bool)) ≃ (A : Set V) :=
    Equiv.ofBijective (fun e => ⟨e.1.1, mem_image_of_mem _ e.2⟩)
      ⟨fun e₁ e₂ h => Subtype.ext (hM.1 e₁.2 e₂.2 (congrArg Subtype.val h)),
       fun a => by
         rcases mem_image.mp a.2 with ⟨e, heS, hae⟩
         exact ⟨⟨e, heS⟩, Subtype.ext hae⟩⟩
  let f2 : (S : Set (V × Bool)) ≃ (B : Set V) :=
    Equiv.ofBijective (fun e => ⟨tgt hm e.1, mem_image_of_mem _ e.2⟩)
      ⟨fun e₁ e₂ h => Subtype.ext (hM.2 e₁.2 e₂.2 (congrArg Subtype.val h)),
       fun b => by
         rcases mem_image.mp b.2 with ⟨e, heS, hbe⟩
         exact ⟨⟨e, heS⟩, Subtype.ext hbe⟩⟩
  let hAB : (A : Set V) ≃ (B : Set V) := f1.symm.trans f2
  have hcompl_card : Fintype.card {v : V // v ∉ A} = Fintype.card {v : V // v ∉ B} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, hAcard, hBcard]
  obtain ⟨hcompl⟩ := Fintype.card_eq.mp hcompl_card
  let σ₀ : Equiv.Perm V :=
    (Equiv.sumCompl (· ∈ A)).symm.trans ((Equiv.sumCongr hAB hcompl).trans (Equiv.sumCompl (· ∈ B)))
  have hσ₀ : ∀ e ∈ S, σ₀ e.1 = tgt hm e := by
    intro e heS
    have heA : e.1 ∈ A := mem_image_of_mem _ heS
    have h1 : (Equiv.sumCompl (· ∈ A)).symm e.1 = Sum.inl ⟨e.1, heA⟩ :=
      Equiv.sumCompl_symm_apply_of_pos heA
    have hf1 : f1.symm ⟨e.1, heA⟩ = ⟨e, heS⟩ := f1.symm_apply_eq.mpr rfl
    show (Equiv.sumCompl (· ∈ B)) ((Equiv.sumCongr hAB hcompl) ((Equiv.sumCompl (· ∈ A)).symm e.1)) = tgt hm e
    rw [h1, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    change (f2 (f1.symm ⟨e.1, heA⟩)).val = tgt hm e
    rw [hf1]
    rfl
  -- Bijection between extensions of `S` and `Equiv.Perm {v : V // v ∉ A}`
  have hcard_eq :
      ((univ : Finset (Equiv.Perm V)).filter fun π => ∀ e ∈ S, π e.1 = tgt hm e).card =
      Fintype.card (Equiv.Perm {v : V // v ∉ A}) := by
    rw [← card_univ]
    refine card_bij (fun π hπ => ?_) ?_ ?_ ?_
    · refine Equiv.Perm.subtypePerm (σ₀⁻¹ * π) ?_
      intro v
      simp only [mem_filter, mem_univ, true_and] at hπ
      have hfix : ∀ a ∈ A, (σ₀⁻¹ * π) a = a := by
        intro a ha
        rcases mem_image.mp ha with ⟨e, heS, rfl⟩
        change σ₀.symm (π e.1) = e.1
        rw [hπ e heS, ← hσ₀ e heS, Equiv.symm_apply_apply]
      constructor
      · intro hv hmem
        exact hv (by rw [hfix v hmem]; exact hmem)
      · intro hv hmem
        have h1 : (σ₀⁻¹ * π) ((σ₀⁻¹ * π) v) = (σ₀⁻¹ * π) v := hfix _ hmem
        have hv' : (σ₀⁻¹ * π) v = v := (σ₀⁻¹ * π).injective h1
        rw [hv'] at hmem; exact hv hmem
    · intro _ _; exact mem_univ _
    · intro π₁ h₁ π₂ h₂ heq
      simp only [mem_filter, mem_univ, true_and] at h₁ h₂
      apply (mul_right_injective σ₀⁻¹)
      apply Equiv.ext; intro v
      by_cases hv : v ∈ A
      · rcases mem_image.mp hv with ⟨e, heS, rfl⟩
        change σ₀.symm (π₁ e.1) = σ₀.symm (π₂ e.1)
        rw [h₁ e heS, h₂ e heS]
      · exact congrArg (fun τ : Equiv.Perm {x : V // x ∉ A} => (τ ⟨v, hv⟩).val) heq
    · intro τ _
      let ρ : Equiv.Perm V := Equiv.Perm.ofSubtype τ
      refine ⟨σ₀ * ρ, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        intro e heS
        have heA : e.1 ∈ A := mem_image_of_mem _ heS
        have hρ : ρ e.1 = e.1 := Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simpa using heA)
        change σ₀ (ρ e.1) = tgt hm e
        rw [hρ, hσ₀ e heS]
      · apply Equiv.ext; rintro ⟨v, hv⟩; apply Subtype.ext
        change σ₀.symm (σ₀ (ρ v)) = (τ ⟨v, hv⟩).val
        rw [Equiv.symm_apply_apply]
        exact Equiv.Perm.ofSubtype_apply_of_mem τ hv
  rw [hcard_eq, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hAcard]

private lemma q0 {d m : ℕ} (hm2 : 2 ≤ m)
    (S : Finset ((Fin d × Fin m) × Bool)) (hM : ¬ d6 (by omega : 0 < m) S) :
    ((univ : Finset (Equiv.Perm (Fin d × Fin m))).filter
      fun π => ∀ e ∈ S, π e.1 = tgt (by omega : 0 < m) e).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro π _ hπ
  apply hM
  constructor
  · intro e₁ h₁ e₂ h₂ hfst
    by_contra hne
    have hbool : e₁.2 ≠ e₂.2 := fun hb => hne (Prod.ext hfst hb)
    have h1 := hπ e₁ h₁
    have h2 := hπ e₂ h₂
    rw [hfst] at h1
    have htgt : tgt (by omega : 0 < m) e₁ = tgt (by omega : 0 < m) e₂ := h1.symm.trans h2
    cases hb1 : e₁.2 <;> cases hb2 : e₂.2
    · exact hbool (hb1.trans hb2.symm)
    · have : e₁ = (e₂.1, false) := Prod.ext hfst hb1
      have : e₂ = (e₂.1, true) := Prod.ext rfl hb2
      rw [‹e₁ = _›, ‹e₂ = _›] at htgt
      exact d7 hm2 e₂.1 htgt
    · have : e₁ = (e₂.1, true) := Prod.ext hfst hb1
      have : e₂ = (e₂.1, false) := Prod.ext rfl hb2
      rw [‹e₁ = _›, ‹e₂ = _›] at htgt
      exact d7 hm2 e₂.1 htgt.symm
    · exact hbool (hb1.trans hb2.symm)
  · intro e₁ h₁ e₂ h₂ htgt
    have hfst : e₁.1 = e₂.1 := π.injective ((hπ e₁ h₁).trans (htgt.trans (hπ e₂ h₂).symm))
    by_contra hne
    have hbool : e₁.2 ≠ e₂.2 := fun hb => hne (Prod.ext hfst hb)
    cases hb1 : e₁.2 <;> cases hb2 : e₂.2
    · exact hbool (hb1.trans hb2.symm)
    · have : e₁ = (e₂.1, false) := Prod.ext hfst hb1
      have : e₂ = (e₂.1, true) := Prod.ext rfl hb2
      rw [‹e₁ = _›, ‹e₂ = _›] at htgt
      exact d7 hm2 e₂.1 htgt
    · have : e₁ = (e₂.1, true) := Prod.ext hfst hb1
      have : e₂ = (e₂.1, false) := Prod.ext rfl hb2
      rw [‹e₁ = _›, ‹e₂ = _›] at htgt
      exact d7 hm2 e₂.1 htgt.symm
    · exact hbool (hb1.trans hb2.symm)

private def L (n : ℕ) (P : Polynomial ℤ) : ℤ :=
  ∑ r ∈ range (n + 1), (-1 : ℤ) ^ r * ((n - r).factorial : ℤ) * P.coeff r

private lemma L_add (n : ℕ) (P Q : Polynomial ℤ) : L n (P + Q) = L n P + L n Q := by
  unfold L
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [coeff_add]; ring

private lemma L_smul (n : ℕ) (c : ℤ) (P : Polynomial ℤ) : L n (C c * P) = c * L n P := by
  unfold L
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [coeff_C_mul]; ring

private lemma L_sum {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → Polynomial ℤ) :
    L n (∑ i ∈ s, f i) = ∑ i ∈ s, L n (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [L]
  | insert a s ha ih => rw [sum_insert ha, L_add, ih, sum_insert ha]

private lemma w4 {n k : ℕ} (hk : 2 * k ≤ n) (P : Polynomial ℤ) :
    L n (X ^ (2 * k) * P) = L (n - 2 * k) P := by
  unfold L
  let emb : ℕ ↪ ℕ := ⟨(· + 2 * k), add_left_injective (2 * k)⟩
  have hemb : ∀ j, emb j = j + 2 * k := fun _ => rfl
  have hsplit : range (n + 1) =
      range (2 * k) ∪ (range (n - 2 * k + 1)).map emb := by
    ext r
    simp only [mem_range, mem_union, mem_map, hemb]
    constructor
    · intro hr
      by_cases h : r < 2 * k
      · exact Or.inl h
      · exact Or.inr ⟨r - 2 * k, by omega, by omega⟩
    · rintro (hr | ⟨j, hj, rfl⟩) <;> omega
  have hdisj : Disjoint (range (2 * k)) ((range (n - 2 * k + 1)).map emb) := by
    rw [disjoint_left]
    intro r hr1 hr2
    simp only [mem_range, mem_map, hemb] at hr1 hr2
    rcases hr2 with ⟨j, _, rfl⟩; omega
  rw [hsplit, sum_union hdisj]
  have hzero : ∑ r ∈ range (2 * k),
      (-1 : ℤ) ^ r * ((n - r).factorial : ℤ) * (X ^ (2 * k) * P).coeff r = 0 := by
    refine sum_eq_zero fun r hr => ?_
    rw [mem_range] at hr
    rw [coeff_X_pow_mul', if_neg (by omega), mul_zero]
  rw [hzero, zero_add, sum_map]
  refine sum_congr rfl fun j _ => ?_
  simp only [hemb, coeff_X_pow_mul', if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel]
  have hpow : (-1 : ℤ) ^ (j + 2 * k) = (-1 : ℤ) ^ j := by
    rw [pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, mul_one]
  have hsub : n - (j + 2 * k) = n - 2 * k - j := by omega
  rw [hpow, hsub]

private noncomputable def q5 (d m : ℕ) : Polynomial ℤ :=
  if hm : 0 < m then
    by classical
       exact ∑ S ∈ (univ : Finset (Finset ((Fin d × Fin m) × Bool))).filter (d6 hm),
         (X : Polynomial ℤ) ^ S.card
  else 0

private lemma x2 {d m : ℕ} (hm2 : 2 ≤ m) :
    (F d m : ℤ) = L (d * m) (q5 d m) := by
  classical
  have hm : 0 < m := by omega
  let V := Fin d × Fin m
  let bad (π : Equiv.Perm V) : Finset (V × Bool) :=
    univ.filter fun e => π e.1 = tgt hm e
  have hF_ie : (F d m : ℤ) =
      ∑ π : Equiv.Perm V, ∑ S ∈ (bad π).powerset, (-1 : ℤ) ^ S.card := by
    unfold F
    rw [dif_pos hm]
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun π _ => ?_
    have hiff : (∀ p : V, π p ≠ p ∧ π p ≠ (p.1, ⟨(p.2.val + 1) % m, Nat.mod_lt _ hm⟩)) ↔
        bad π = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      constructor
      · intro h ⟨p, b⟩ hmem
        have heq := (mem_filter.mp hmem).2
        cases b
        · exact (h p).1 heq
        · exact (h p).2 heq
      · intro h p
        exact ⟨fun heq => h (p, false) (mem_filter.mpr ⟨mem_univ _, heq⟩),
               fun heq => h (p, true) (mem_filter.mpr ⟨mem_univ _, heq⟩)⟩
    have hpow : ∑ S ∈ (bad π).powerset, (-1 : ℤ) ^ S.card = if bad π = ∅ then 1 else 0 := by
      by_cases hb : bad π = ∅
      · rw [hb, if_pos rfl]; simp
      · rw [if_neg hb]
        obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hb
        have h1 : (bad π) = insert a ((bad π).erase a) := (insert_erase ha).symm
        have hnot : a ∉ (bad π).erase a := notMem_erase a (bad π)
        rw [h1, powerset_insert]
        have hdisj : Disjoint ((bad π).erase a).powerset
            (((bad π).erase a).powerset.image (insert a)) := by
          rw [disjoint_left]
          intro S hS1 hS2
          rcases mem_image.mp hS2 with ⟨T, _, rfl⟩
          exact hnot (mem_powerset.mp hS1 (mem_insert_self a T))
        rw [sum_union hdisj, sum_image (fun T₁ h₁ T₂ h₂ heq => by
          have ha1 : a ∉ T₁ := fun h => hnot (mem_powerset.mp h₁ h)
          have ha2 : a ∉ T₂ := fun h => hnot (mem_powerset.mp h₂ h)
          ext x
          by_cases hx : x = a
          · subst hx; simp [ha1, ha2]
          · have := congrArg (x ∈ ·) heq; simpa [hx] using this)]
        rw [← sum_add_distrib]
        refine sum_eq_zero fun T hT => ?_
        have haT : a ∉ T := fun h => hnot (mem_powerset.mp hT h)
        rw [card_insert_of_notMem haT, pow_succ]; ring
    rw [hpow]
    by_cases hb : bad π = ∅
    · rw [if_pos (hiff.mpr hb), if_pos hb]; simp
    · rw [if_neg (mt hiff.mp hb), if_neg hb]; simp
  have hswap :
      (∑ π : Equiv.Perm V, ∑ S ∈ (bad π).powerset, (-1 : ℤ) ^ S.card) =
      ∑ S : Finset (V × Bool), (-1 : ℤ) ^ S.card *
        (((univ : Finset (Equiv.Perm V)).filter fun π => ∀ e ∈ S, π e.1 = tgt hm e).card : ℤ) := by
    have h1 : ∀ π : Equiv.Perm V,
        ∑ S ∈ (bad π).powerset, (-1 : ℤ) ^ S.card =
        ∑ S : Finset (V × Bool), if ∀ e ∈ S, π e.1 = tgt hm e then (-1 : ℤ) ^ S.card else 0 := by
      intro π
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext S
      simp only [mem_powerset, mem_filter, mem_univ, true_and, subset_iff,
        bad]
    simp_rw [h1]
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
  rw [hF_ie, hswap]
  have hfilter :
      (∑ S : Finset (V × Bool), (-1 : ℤ) ^ S.card *
        (((univ : Finset (Equiv.Perm V)).filter fun π => ∀ e ∈ S, π e.1 = tgt hm e).card : ℤ)) =
      ∑ S ∈ (univ : Finset (Finset (V × Bool))).filter (d6 hm),
        (-1 : ℤ) ^ S.card * ((d * m - S.card).factorial : ℤ) := by
    rw [← sum_filter_add_sum_filter_not _ (d6 hm)]
    have h0 : ∑ S ∈ (univ : Finset (Finset (V × Bool))).filter (fun S => ¬ d6 hm S),
        (-1 : ℤ) ^ S.card *
          (((univ : Finset (Equiv.Perm V)).filter fun π => ∀ e ∈ S, π e.1 = tgt hm e).card : ℤ) = 0 := by
      refine sum_eq_zero fun S hS => ?_
      rw [q0 hm2 S (mem_filter.mp hS).2]
      simp
    rw [h0, add_zero]
    refine sum_congr rfl fun S hS => ?_
    rw [q2 hm2 S (mem_filter.mp hS).2]
  rw [hfilter]
  unfold q5
  rw [dif_pos hm, L_sum]
  refine sum_congr rfl fun S hS => ?_
  have hM := (mem_filter.mp hS).2
  have hle : S.card ≤ d * m := by
    have h1 : S.card = (S.image Prod.fst).card := (card_image_of_injOn hM.1).symm
    have h2 : (S.image Prod.fst).card ≤ Fintype.card V := card_le_univ _
    have h3 : Fintype.card V = d * m := by simp [V, Fintype.card_prod]
    omega
  unfold L
  rw [sum_eq_single S.card]
  · simp [coeff_X_pow]
  · intro r _ hne
    rw [coeff_X_pow, if_neg hne, mul_zero]
  · intro hnot
    exfalso; apply hnot; exact mem_range.mpr (by omega)

private lemma x3 {d m : ℕ} (hm : 0 < m) :
    q5 d m = (q5 1 m) ^ d := by
  classical
  unfold q5
  rw [dif_pos hm, dif_pos hm]
  let Ms := (univ : Finset (Finset ((Fin 1 × Fin m) × Bool))).filter (d6 hm)
  let Md := (univ : Finset (Finset ((Fin d × Fin m) × Bool))).filter (d6 hm)
  show ∑ S ∈ Md, (X : Polynomial ℤ) ^ S.card = (∑ S ∈ Ms, (X : Polynomial ℤ) ^ S.card) ^ d
  have hpow : (∑ S ∈ Ms, (X : Polynomial ℤ) ^ S.card) ^ d =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin d => Ms), (X : Polynomial ℤ) ^ (∑ q : Fin d, (f q).card) := by
    rw [show (∑ S ∈ Ms, (X : Polynomial ℤ) ^ S.card) ^ d =
          ∏ _ : Fin d, ∑ S ∈ Ms, (X : Polynomial ℤ) ^ S.card by simp,
        prod_univ_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [prod_pow_eq_pow_sum]
  rw [hpow]
  let slice (S : Finset ((Fin d × Fin m) × Bool)) (q : Fin d) : Finset ((Fin 1 × Fin m) × Bool) :=
    ((univ : Finset ((Fin 1 × Fin m) × Bool)).filter fun e => ((q, e.1.2), e.2) ∈ S)
  let unslice (f : Fin d → Finset ((Fin 1 × Fin m) × Bool)) : Finset ((Fin d × Fin m) × Bool) :=
    (univ : Finset ((Fin d × Fin m) × Bool)).filter fun e => ((0, e.1.2), e.2) ∈ f e.1.1
  refine sum_bij (fun S _ => slice S) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Fintype.mem_piFinset]
    intro q
    simp only [Ms, mem_filter, mem_univ, true_and]
    have hM := (mem_filter.mp hS).2
    constructor
    · intro e₁ h₁ e₂ h₂ hfst
      simp only [slice, mem_coe, mem_filter, mem_univ, true_and] at h₁ h₂
      have hr : e₁.1.2 = e₂.1.2 := congrArg Prod.snd hfst
      have heq := hM.1 h₁ h₂ (Prod.ext rfl hr)
      exact Prod.ext (Prod.ext (Subsingleton.elim _ _) hr) (congrArg (fun x : (Fin d × Fin m) × Bool => x.2) heq)
    · intro e₁ h₁ e₂ h₂ htgt
      simp only [slice, mem_coe, mem_filter, mem_univ, true_and] at h₁ h₂
      have htgt' : tgt hm ((q, e₁.1.2), e₁.2) = tgt hm ((q, e₂.1.2), e₂.2) := by
        have h2 := congrArg Prod.snd htgt
        cases hb1 : e₁.2 <;> cases hb2 : e₂.2 <;> simp [tgt, hb1, hb2] at h2 ⊢ <;> exact h2
      have heq := hM.2 h₁ h₂ htgt'
      exact Prod.ext (Prod.ext (Subsingleton.elim _ _) (congrArg (fun x : (Fin d × Fin m) × Bool => x.1.2) heq))
        (congrArg (fun x : (Fin d × Fin m) × Bool => x.2) heq)
  · intro S₁ _ S₂ _ heq
    ext ⟨⟨q, r⟩, b⟩
    have := congrArg (fun f => ((0, r), b) ∈ f q) heq
    simpa [slice] using this
  · intro f hf
    rw [Fintype.mem_piFinset] at hf
    refine ⟨unslice f, ?_, ?_⟩
    · simp only [Md, mem_filter, mem_univ, true_and]
      constructor
      · intro e₁ h₁ e₂ h₂ hfst
        simp only [unslice, mem_coe, mem_filter, mem_univ, true_and] at h₁ h₂
        have hq : e₁.1.1 = e₂.1.1 := congrArg Prod.fst hfst
        have hr : e₁.1.2 = e₂.1.2 := congrArg Prod.snd hfst
        have hMq := (mem_filter.mp (hf e₂.1.1)).2
        rw [hq] at h₁
        have heq := hMq.1 h₁ h₂ (Prod.ext rfl hr)
        exact Prod.ext hfst (congrArg (fun x : (Fin 1 × Fin m) × Bool => x.2) heq)
      · intro e₁ h₁ e₂ h₂ htgt
        simp only [unslice, mem_coe, mem_filter, mem_univ, true_and] at h₁ h₂
        have hq : e₁.1.1 = e₂.1.1 := by
          have := congrArg Prod.fst htgt
          cases hb1 : e₁.2 <;> cases hb2 : e₂.2 <;> simpa [tgt, hb1, hb2] using this
        have hMq := (mem_filter.mp (hf e₂.1.1)).2
        rw [hq] at h₁
        have htgt' : tgt hm (((0 : Fin 1), e₁.1.2), e₁.2) = tgt hm (((0 : Fin 1), e₂.1.2), e₂.2) := by
          have := congrArg Prod.snd htgt
          cases hb1 : e₁.2 <;> cases hb2 : e₂.2 <;> simp [tgt, hb1, hb2] at this ⊢ <;> exact this
        have heq := hMq.2 h₁ h₂ htgt'
        exact Prod.ext (Prod.ext hq (congrArg (fun x : (Fin 1 × Fin m) × Bool => x.1.2) heq))
          (congrArg (fun x : (Fin 1 × Fin m) × Bool => x.2) heq)
    · ext q ⟨⟨z, r⟩, b⟩
      have hz : z = 0 := Subsingleton.elim z 0
      subst hz
      simp [slice, unslice]
  · intro S _
    congr 1
    have hpart : S.card = ∑ q : Fin d, (S.filter fun e => e.1.1 = q).card :=
      card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    rw [hpart]
    refine sum_congr rfl fun q _ => ?_
    refine card_bij (fun e _ => ((0, e.1.2), e.2)) ?_ ?_ ?_
    · intro e he
      simp only [mem_filter] at he
      simp only [slice, mem_filter, mem_univ, true_and]
      have hq' := he.2
      rw [← hq']; exact he.1
    · intro e₁ h₁ e₂ h₂ heq
      have hq1 := (mem_filter.mp h₁).2
      have hq2 := (mem_filter.mp h₂).2
      exact Prod.ext (Prod.ext (hq1.trans hq2.symm) (congrArg (fun x : (Fin 1 × Fin m) × Bool => x.1.2) heq))
        (congrArg (fun x : (Fin 1 × Fin m) × Bool => x.2) heq)
    · intro e he
      simp only [slice, mem_filter, mem_univ, true_and] at he
      refine ⟨((q, e.1.2), e.2), mem_filter.mpr ⟨he, rfl⟩,
        Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl⟩

/-! ## Step 3: Path and cycle independent-set polynomials and Chebyshev recurrence -/

private def z8 (k : ℕ) (S : Finset (Fin k)) : Prop :=
  ∀ i : Fin k, i ∈ S → ∀ h : i.val + 1 < k, (⟨i.val + 1, h⟩ : Fin k) ∉ S

private def q7 (k : ℕ) (S : Finset (Fin k)) : Prop :=
  ∀ i : Fin k, i ∈ S → ∀ h : 0 < k, (⟨(i.val + 1) % k, Nat.mod_lt _ h⟩ : Fin k) ∉ S

private noncomputable def d0 (k : ℕ) : Polynomial ℤ := by
  classical
  exact ∑ S ∈ (univ : Finset (Finset (Fin k))).filter (z8 k),
    (X : Polynomial ℤ) ^ S.card

private noncomputable def z5 (k : ℕ) : Polynomial ℤ := by
  classical
  exact ∑ S ∈ (univ : Finset (Finset (Fin k))).filter (q7 k),
    (X : Polynomial ℤ) ^ S.card

private lemma q4 : d0 0 = 1 := by
  classical
  unfold d0
  have : ((univ : Finset (Finset (Fin 0))).filter (z8 0)) = {∅} := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun _ => eq_empty_of_isEmpty S, fun _ i _ h => by omega⟩
  rw [this, sum_singleton, card_empty, pow_zero]

private lemma q6 : d0 1 = 1 + X := by
  classical
  unfold d0
  have : ((univ : Finset (Finset (Fin 1))).filter (z8 1)) = {∅, {0}} := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro _
      by_cases h0 : (0 : Fin 1) ∈ S
      · right; ext x; rw [Subsingleton.elim x 0]; simp [h0]
      · left; ext x; rw [Subsingleton.elim x 0]; simp [h0]
    · rintro (rfl | rfl) <;> (intro i _ h; omega)
  rw [this, sum_pair (by decide)]
  simp

private lemma d2 (k : ℕ) :
    d0 (k + 2) = d0 (k + 1) + X * d0 k := by
  classical
  unfold d0
  let last : Fin (k + 2) := ⟨k + 1, by omega⟩
  let A := (univ : Finset (Finset (Fin (k + 2)))).filter (z8 (k + 2))
  rw [← sum_filter_add_sum_filter_not A (fun S => last ∈ S), add_comm]
  congr 1
  · -- `last ∉ S` corresponds to `z8 (k + 1)`
    refine sum_bij (fun S _ => S.preimage Fin.castSucc (Fin.castSucc_injective _).injOn)
      ?_ ?_ ?_ ?_
    · intro S hS
      simp only [A, mem_filter, mem_univ, true_and] at hS ⊢
      intro i hi hlt hmem
      rw [mem_preimage] at hi hmem
      exact hS.1 i.castSucc hi (by simp; omega) (by convert hmem using 1; exact Fin.ext rfl)
    · intro S₁ h₁ S₂ h₂ heq
      have hnl1 : last ∉ S₁ := (mem_filter.mp h₁).2
      have hnl2 : last ∉ S₂ := (mem_filter.mp h₂).2
      ext x
      by_cases hx : x.val < k + 1
      · have h := congrArg (fun T => (⟨x.val, hx⟩ : Fin (k + 1)) ∈ T) heq
        simpa [mem_preimage, Fin.castSucc] using h
      · have hx' : x = last := Fin.ext (by dsimp only [last]; omega)
        rw [hx']; simp [hnl1, hnl2]
    · intro T hT
      simp only [mem_filter, mem_univ, true_and] at hT
      refine ⟨T.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩, ?_, ?_⟩
      · simp only [A, mem_filter, mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · intro i hi hlt hmem
          rw [mem_map] at hi hmem
          rcases hi with ⟨a, ha, rfl⟩
          rcases hmem with ⟨b, hb, hbeq⟩
          have hbv : b.val = a.val + 1 := by
            have := congrArg Fin.val hbeq; simpa using this
          have hlt' : a.val + 1 < k + 1 := by omega
          exact hT a ha hlt' (by convert hb using 1; exact Fin.ext hbv.symm)
        · rw [mem_map]
          rintro ⟨a, _, ha⟩
          have := congrArg Fin.val ha
          simp only [last, Function.Embedding.coeFn_mk, Fin.val_castSucc] at this; omega
      · ext x; rw [mem_preimage, mem_map]; simp
    · intro S hS
      have hnl : last ∉ S := (mem_filter.mp hS).2
      congr 1
      refine (card_bij (fun x _ => Fin.castSucc x) ?_ ?_ ?_).symm
      · intro x hx; exact (mem_preimage.mp hx)
      · intro _ _ _ _ h; exact Fin.castSucc_injective _ h
      · intro x hx
        have hlt : x.val < k + 1 := by
          by_contra h
          have hxlast : x = last := Fin.ext (by dsimp [last]; omega)
          exact hnl (hxlast ▸ hx)
        have hxeq : Fin.castSucc (⟨x.val, hlt⟩ : Fin (k + 1)) = x := Fin.ext rfl
        exact ⟨⟨x.val, hlt⟩, mem_preimage.mpr (hxeq.symm ▸ hx), hxeq⟩
  · -- `last ∈ S` implies `k ∉ S`, so remaining elements correspond to `z8 k`
    rw [mul_sum]
    let f2 : Fin k ↪ Fin (k + 2) :=
      ⟨fun x => ⟨x.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hf2 : ∀ x : Fin k, (f2 x).val = x.val := fun _ => rfl
    refine sum_bij (fun S _ => S.preimage f2 f2.injective.injOn) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [A, mem_filter, mem_univ, true_and] at hS ⊢
      intro i hi hlt hmem
      rw [mem_preimage] at hi hmem
      exact hS.1 (f2 i) hi (by rw [hf2]; omega) (by convert hmem using 1; exact Fin.ext (by simp [hf2]))
    · intro S₁ h₁ S₂ h₂ heq
      simp only [A, mem_filter, mem_univ, true_and] at h₁ h₂
      have hk1 : (⟨k, by omega⟩ : Fin (k + 2)) ∉ S₁ := fun hk => h₁.1 ⟨k, by omega⟩ hk (by dsimp; omega) h₁.2
      have hk2 : (⟨k, by omega⟩ : Fin (k + 2)) ∉ S₂ := fun hk => h₂.1 ⟨k, by omega⟩ hk (by dsimp; omega) h₂.2
      ext x
      by_cases hx : x.val < k
      · have h := congrArg (fun T => (⟨x.val, hx⟩ : Fin k) ∈ T) heq
        have hfx : f2 ⟨x.val, hx⟩ = x := Fin.ext (by simp [hf2])
        rw [mem_preimage, mem_preimage, hfx] at h
        exact h.to_iff
      · by_cases hxk : x.val = k
        · have hx' : x = ⟨k, by omega⟩ := Fin.ext hxk; rw [hx']; simp [hk1, hk2]
        · have hx' : x = last := Fin.ext (by dsimp [last]; omega); rw [hx']; simp [h₁.2, h₂.2]
    · intro T hT
      simp only [mem_filter, mem_univ, true_and] at hT
      refine ⟨insert last (T.map f2), ?_, ?_⟩
      · simp only [A, mem_filter, mem_univ, true_and]
        refine ⟨?_, mem_insert_self _ _⟩
        intro i hi hlt hmem
        rw [mem_insert, mem_map] at hi hmem
        rcases hi with rfl | ⟨a, ha, rfl⟩
        · dsimp only [last] at hlt; omega
        · rcases hmem with hlast | ⟨b, hb, hbeq⟩
          · have := congrArg Fin.val hlast; simp only [hf2, last] at this; omega
          · have hbv : b.val = a.val + 1 := by
              have := congrArg Fin.val hbeq; simp only [hf2] at this; exact this
            exact hT a ha (by omega) (by convert hb using 1; exact Fin.ext hbv.symm)
      · ext x
        rw [mem_preimage, mem_insert, mem_map]
        constructor
        · rintro (hl | ⟨b, hb, hbeq⟩)
          · exfalso; have := congrArg Fin.val hl; simp only [hf2, last] at this; omega
          · have heq' : b = x := f2.inj' hbeq; rwa [← heq']
        · intro hx; exact Or.inr ⟨x, hx, rfl⟩
    · intro S hS
      simp only [A, mem_filter, mem_univ, true_and] at hS
      have hk : (⟨k, by omega⟩ : Fin (k + 2)) ∉ S := fun h => hS.1 ⟨k, by omega⟩ h (by dsimp; omega) hS.2
      have hcard : S.card = (S.preimage f2 f2.injective.injOn).card + 1 := by
        have h1 : (S.erase last).card = (S.preimage f2 f2.injective.injOn).card := by
          refine card_bij (fun x hx => ⟨x.val, ?_⟩) ?_ ?_ ?_
          · have hne : x ≠ last := (mem_erase.mp hx).1
            have hmem : x ∈ S := (mem_erase.mp hx).2
            have hnek : x.val ≠ k := fun h => hk (by convert hmem using 1; exact Fin.ext h.symm)
            have hnel : x.val ≠ k + 1 := fun h => hne (Fin.ext (by dsimp [last]; omega))
            omega
          · intro x hx
            have hmem : x ∈ S := (mem_erase.mp hx).2
            exact mem_preimage.mpr (by convert hmem using 1; exact Fin.ext (by simp [hf2]))
          · intro x₁ _ x₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro y hy
            refine ⟨f2 y, mem_erase.mpr ⟨fun h => ?_, mem_preimage.mp hy⟩, Fin.ext (by simp [hf2])⟩
            have := congrArg Fin.val h; simp only [hf2, last] at this; omega
        rw [← h1, card_erase_add_one hS.2]
      rw [hcard, pow_succ']

private lemma d3 (k : ℕ) :
    z5 (k + 3) = d0 (k + 2) + X * d0 k := by
  classical
  unfold z5 d0
  let last : Fin (k + 3) := ⟨k + 2, by omega⟩
  let A := (univ : Finset (Finset (Fin (k + 3)))).filter (q7 (k + 3))
  rw [← sum_filter_add_sum_filter_not A (fun S => last ∈ S), add_comm]
  congr 1
  · -- `last ∉ S` corresponds to `z8 (k + 2)`
    refine sum_bij (fun S _ => S.preimage Fin.castSucc (Fin.castSucc_injective _).injOn)
      ?_ ?_ ?_ ?_
    · intro S hS
      simp only [A, mem_filter, mem_univ, true_and] at hS ⊢
      intro i hi hlt hmem
      rw [mem_preimage] at hi hmem
      have := hS.1 i.castSucc hi (by omega)
      have hmod : (i.val + 1) % (k + 3) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      exact this (by convert hmem using 1; exact Fin.ext hmod)
    · intro S₁ h₁ S₂ h₂ heq
      have hnl1 : last ∉ S₁ := (mem_filter.mp h₁).2
      have hnl2 : last ∉ S₂ := (mem_filter.mp h₂).2
      ext x
      by_cases hx : x.val < k + 2
      · have h := congrArg (fun T => (⟨x.val, hx⟩ : Fin (k + 2)) ∈ T) heq
        simpa [mem_preimage, Fin.castSucc] using h
      · have hx' : x = last := Fin.ext (by dsimp only [last]; omega)
        rw [hx']; simp [hnl1, hnl2]
    · intro T hT
      simp only [mem_filter, mem_univ, true_and] at hT
      refine ⟨T.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩, ?_, ?_⟩
      · simp only [A, mem_filter, mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · intro i hi _ hmem
          rw [mem_map] at hi hmem
          rcases hi with ⟨a, ha, rfl⟩
          rcases hmem with ⟨b, hb, hbeq⟩
          have hmod : (a.val + 1) % (k + 3) = a.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hbv : b.val = a.val + 1 := by
            have := congrArg Fin.val hbeq
            simp only [Function.Embedding.coeFn_mk, Fin.val_castSucc] at this
            rw [hmod] at this; exact this
          exact hT a ha (by omega) (by convert hb using 1; exact Fin.ext hbv.symm)
        · rw [mem_map]
          rintro ⟨a, _, ha⟩
          have := congrArg Fin.val ha
          simp only [last, Function.Embedding.coeFn_mk, Fin.val_castSucc] at this; omega
      · ext x; rw [mem_preimage, mem_map]; simp
    · intro S hS
      have hnl : last ∉ S := (mem_filter.mp hS).2
      congr 1
      refine (card_bij (fun x _ => Fin.castSucc x) ?_ ?_ ?_).symm
      · intro x hx; exact mem_preimage.mp hx
      · intro _ _ _ _ h; exact Fin.castSucc_injective _ h
      · intro x hx
        have hlt : x.val < k + 2 := by
          by_contra h
          have hxlast : x = last := Fin.ext (by dsimp [last]; omega)
          exact hnl (hxlast ▸ hx)
        have hxeq : Fin.castSucc (⟨x.val, hlt⟩ : Fin (k + 2)) = x := Fin.ext rfl
        exact ⟨⟨x.val, hlt⟩, mem_preimage.mpr (hxeq.symm ▸ hx), hxeq⟩
  · -- `last ∈ S` implies `0 ∉ S` and `k + 1 ∉ S`, leaving `1..k` (length `k`)
    rw [mul_sum]
    let f2 : Fin k ↪ Fin (k + 3) :=
      ⟨fun x => ⟨x.val + 1, by omega⟩, fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hf2 : ∀ x : Fin k, (f2 x).val = x.val + 1 := fun _ => rfl
    refine sum_bij (fun S _ => S.preimage f2 f2.injective.injOn) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [A, mem_filter, mem_univ, true_and] at hS ⊢
      intro i hi hlt hmem
      rw [mem_preimage] at hi hmem
      have := hS.1 (f2 i) hi (by omega)
      have hmod : (i.val + 1 + 1) % (k + 3) = i.val + 2 := Nat.mod_eq_of_lt (by omega)
      exact this (by convert hmem using 1; exact Fin.ext (by simp [hf2, hmod]))
    · intro S₁ h₁ S₂ h₂ heq
      simp only [A, mem_filter, mem_univ, true_and] at h₁ h₂
      have h01 : (0 : Fin (k + 3)) ∉ S₁ := by
        have h0eq : (0 : Fin (k + 3)) = ⟨(last.val + 1) % (k + 3), Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by dsimp [last]; exact (Nat.mod_self (k + 3)).symm)
        rw [h0eq]; exact h₁.1 last h₁.2 (by omega)
      have h02 : (0 : Fin (k + 3)) ∉ S₂ := by
        have h0eq : (0 : Fin (k + 3)) = ⟨(last.val + 1) % (k + 3), Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by dsimp [last]; exact (Nat.mod_self (k + 3)).symm)
        rw [h0eq]; exact h₂.1 last h₂.2 (by omega)
      have hk1 : (⟨k + 1, by omega⟩ : Fin (k + 3)) ∉ S₁ := by
        intro hk
        have := h₁.1 ⟨k + 1, by omega⟩ hk (by omega)
        have hmod : (k + 1 + 1) % (k + 3) = k + 2 := Nat.mod_eq_of_lt (by omega)
        exact this (by convert h₁.2 using 1; exact Fin.ext (by dsimp [last]; exact hmod))
      have hk2 : (⟨k + 1, by omega⟩ : Fin (k + 3)) ∉ S₂ := by
        intro hk
        have := h₂.1 ⟨k + 1, by omega⟩ hk (by omega)
        have hmod : (k + 1 + 1) % (k + 3) = k + 2 := Nat.mod_eq_of_lt (by omega)
        exact this (by convert h₂.2 using 1; exact Fin.ext (by dsimp [last]; exact hmod))
      ext x
      by_cases hx0 : x.val = 0
      · have hx' : x = 0 := Fin.ext hx0; rw [hx']; simp [h01, h02]
      · by_cases hxk : x.val = k + 1
        · have hx' : x = ⟨k + 1, by omega⟩ := Fin.ext hxk; rw [hx']; simp [hk1, hk2]
        · by_cases hxl : x.val = k + 2
          · have hx' : x = last := Fin.ext (by dsimp [last]; omega); rw [hx']; simp [h₁.2, h₂.2]
          · have hlt : x.val - 1 < k := by omega
            have h := congrArg (fun T => (⟨x.val - 1, hlt⟩ : Fin k) ∈ T) heq
            have hfx : f2 ⟨x.val - 1, hlt⟩ = x := Fin.ext (by simp only [hf2]; omega)
            rw [mem_preimage, mem_preimage, hfx] at h
            exact h.to_iff
    · intro T hT
      simp only [mem_filter, mem_univ, true_and] at hT
      refine ⟨insert last (T.map f2), ?_, ?_⟩
      · simp only [A, mem_filter, mem_univ, true_and]
        refine ⟨?_, mem_insert_self _ _⟩
        intro i hi _ hmem
        rw [mem_insert, mem_map] at hi hmem
        rcases hi with rfl | ⟨a, ha, rfl⟩
        · have hmod : (k + 2 + 1) % (k + 3) = 0 := Nat.mod_self (k + 3)
          rcases hmem with hlast | ⟨b, _, hbeq⟩
          · have := congrArg Fin.val hlast; dsimp [last] at this; rw [hmod] at this; omega
          · have := congrArg Fin.val hbeq; simp only [hf2, last] at this; rw [hmod] at this; omega
        · have hmod : (a.val + 1 + 1) % (k + 3) = a.val + 2 := Nat.mod_eq_of_lt (by omega)
          rcases hmem with hlast | ⟨b, hb, hbeq⟩
          · have := congrArg Fin.val hlast; simp only [hf2, last] at this; rw [hmod] at this; omega
          · have hbv : b.val = a.val + 1 := by
              have := congrArg Fin.val hbeq; simp only [hf2] at this; rw [hmod] at this; omega
            exact hT a ha (by omega) (by convert hb using 1; exact Fin.ext hbv.symm)
      · ext x
        rw [mem_preimage, mem_insert, mem_map]
        constructor
        · rintro (hl | ⟨b, hb, hbeq⟩)
          · exfalso; have := congrArg Fin.val hl; simp only [hf2, last] at this; omega
          · have heq' : b = x := f2.inj' hbeq; rwa [← heq']
        · intro hx; exact Or.inr ⟨x, hx, rfl⟩
    · intro S hS
      simp only [A, mem_filter, mem_univ, true_and] at hS
      have h0 : (0 : Fin (k + 3)) ∉ S := by
        have h0eq : (0 : Fin (k + 3)) = ⟨(last.val + 1) % (k + 3), Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by dsimp [last]; exact (Nat.mod_self (k + 3)).symm)
        rw [h0eq]; exact hS.1 last hS.2 (by omega)
      have hk : (⟨k + 1, by omega⟩ : Fin (k + 3)) ∉ S := by
        intro h
        have := hS.1 ⟨k + 1, by omega⟩ h (by omega)
        have hmod : (k + 1 + 1) % (k + 3) = k + 2 := Nat.mod_eq_of_lt (by omega)
        exact this (by convert hS.2 using 1; exact Fin.ext (by dsimp [last]; exact hmod))
      have hcard : S.card = (S.preimage f2 f2.injective.injOn).card + 1 := by
        have h1 : (S.erase last).card = (S.preimage f2 f2.injective.injOn).card := by
          refine card_bij (fun x hx => ⟨x.val - 1, ?_⟩) ?_ ?_ ?_
          · have hne : x ≠ last := (mem_erase.mp hx).1
            have hmem : x ∈ S := (mem_erase.mp hx).2
            have hne0 : x.val ≠ 0 := fun h => h0 (by convert hmem using 1; exact Fin.ext h.symm)
            have hnek : x.val ≠ k + 1 := fun h => hk (by convert hmem using 1; exact Fin.ext h.symm)
            have hnel : x.val ≠ k + 2 := fun h => hne (Fin.ext (by dsimp [last]; omega))
            omega
          · intro x hx
            have hmem : x ∈ S := (mem_erase.mp hx).2
            have hne0 : x.val ≠ 0 := fun h => h0 (by convert hmem using 1; exact Fin.ext h.symm)
            exact mem_preimage.mpr (by convert hmem using 1; exact Fin.ext (by simp only [hf2]; omega))
          · intro x₁ h₁ x₂ h₂ h
            have hne1 : x₁.val ≠ 0 := fun hz => h0 (by convert (mem_erase.mp h₁).2 using 1; exact Fin.ext hz.symm)
            have hne2 : x₂.val ≠ 0 := fun hz => h0 (by convert (mem_erase.mp h₂).2 using 1; exact Fin.ext hz.symm)
            have hv := congrArg Fin.val h; dsimp at hv
            exact Fin.ext (by omega)
          · intro y hy
            refine ⟨f2 y, mem_erase.mpr ⟨fun h => ?_, mem_preimage.mp hy⟩,
              Fin.ext (by simp only [hf2]; omega)⟩
            have := congrArg Fin.val h; simp only [hf2, last] at this; omega
        rw [← h1, card_erase_add_one hS.2]
      rw [hcard, pow_succ']

private lemma w0 {m : ℕ} (hm2 : 2 ≤ m) :
    q5 1 m = z5 (2 * m) := by
  classical
  have hm : 0 < m := by omega
  unfold q5 z5
  rw [dif_pos hm]
  let idx : (Fin 1 × Fin m) × Bool ≃ Fin (2 * m) :=
    { toFun := fun e => ⟨2 * e.1.2.val + if e.2 then 1 else 0, by have := e.1.2.isLt; split_ifs <;> omega⟩
      invFun := fun i => ((0, ⟨i.val / 2, by omega⟩), i.val % 2 = 1)
      left_inv := fun ⟨⟨z, r⟩, b⟩ => by
        have hz : z = 0 := Subsingleton.elim z 0
        subst hz
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          refine Prod.ext (Prod.ext rfl (Fin.ext (by dsimp; omega))) ?_
          have : (2 * r.val) % 2 ≠ 1 := by omega
          simp [this]
        · simp only [↓reduceIte]
          refine Prod.ext (Prod.ext rfl (Fin.ext (by dsimp; omega))) ?_
          have : (2 * r.val + 1) % 2 = 1 := by omega
          simp [this]
      right_inv := fun i => Fin.ext (by
        by_cases h : i.val % 2 = 1
        · simp [h]; omega
        · simp [h]; omega) }
  have hidx : ∀ e, (idx e).val = 2 * e.1.2.val + if e.2 then 1 else 0 := fun _ => rfl
  refine sum_bij (fun S _ => S.map idx.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS ⊢
    intro i hi _ hnext
    rw [mem_map] at hi hnext
    rcases hi with ⟨e₁, h₁, rfl⟩
    rcases hnext with ⟨e₂, h₂, heq⟩
    have hval := congrArg Fin.val heq
    simp only [Equiv.toEmbedding_apply, hidx] at hval
    cases hb1 : e₁.2 <;> cases hb2 : e₂.2 <;> simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hval
    · have hmod : (2 * e₁.1.2.val + 0 + 1) % (2 * m) = 2 * e₁.1.2.val + 1 := Nat.mod_eq_of_lt (by omega)
      omega
    · have hmod : (2 * e₁.1.2.val + 0 + 1) % (2 * m) = 2 * e₁.1.2.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hr : e₁.1.2 = e₂.1.2 := Fin.ext (by omega)
      have hfst : e₁.1 = e₂.1 := Prod.ext (Subsingleton.elim _ _) hr
      have := hS.1 h₁ h₂ hfst
      rw [this, hb2] at hb1; exact Bool.noConfusion hb1
    · have hr : e₂.1.2.val = (e₁.1.2.val + 1) % m := by
        by_cases hlt : e₁.1.2.val + 1 < m
        · rw [Nat.mod_eq_of_lt hlt]
          have hmod : (2 * e₁.1.2.val + 1 + 1) % (2 * m) = 2 * (e₁.1.2.val + 1) := Nat.mod_eq_of_lt (by omega)
          omega
        · have heqm : e₁.1.2.val + 1 = m := by omega
          rw [heqm, Nat.mod_self]
          have hmod : (2 * e₁.1.2.val + 1 + 1) % (2 * m) = 0 := by
            rw [show 2 * e₁.1.2.val + 1 + 1 = 2 * m by omega, Nat.mod_self]
          omega
      have htgt : tgt hm e₁ = tgt hm e₂ := by
        simp only [tgt, hb1, hb2, ↓reduceIte]
        exact Prod.ext (Subsingleton.elim _ _) (Fin.ext hr.symm)
      have := hS.2 h₁ h₂ htgt
      rw [this, hb2] at hb1; exact Bool.noConfusion hb1
    · by_cases hlt : e₁.1.2.val + 1 < m
      · have hmod : (2 * e₁.1.2.val + 1 + 1) % (2 * m) = 2 * (e₁.1.2.val + 1) := Nat.mod_eq_of_lt (by omega)
        omega
      · have hmod : (2 * e₁.1.2.val + 1 + 1) % (2 * m) = 0 := by
          rw [show 2 * e₁.1.2.val + 1 + 1 = 2 * m by omega, Nat.mod_self]
        omega
  · intro S₁ _ S₂ _ heq
    ext e
    have := congrArg (fun T => idx e ∈ T) heq
    simpa [mem_map] using this
  · intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT
    refine ⟨T.map idx.symm.toEmbedding, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro e₁ h₁ e₂ h₂ hfst
        rw [mem_coe, mem_map] at h₁ h₂
        rcases h₁ with ⟨i₁, hi₁, rfl⟩
        rcases h₂ with ⟨i₂, hi₂, rfl⟩
        simp only [Equiv.toEmbedding_apply] at hfst ⊢
        by_contra hne
        have hbool : (idx.symm i₁).2 ≠ (idx.symm i₂).2 := fun hb => hne (Prod.ext hfst hb)
        have hr : i₁.val / 2 = i₂.val / 2 := congrArg (fun p => p.2.val) hfst
        dsimp only [idx] at hbool
        by_cases h1 : i₁.val % 2 = 1
        · have h2 : i₂.val % 2 ≠ 1 := by simpa [h1] using hbool.symm
          have hstep : (i₂.val + 1) % (2 * m) = i₁.val := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          exact hT i₂ hi₂ (by omega) (by convert hi₁ using 1; exact Fin.ext hstep)
        · have h2 : i₂.val % 2 = 1 := by simpa [h1] using hbool.symm
          have hstep : (i₁.val + 1) % (2 * m) = i₂.val := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          exact hT i₁ hi₁ (by omega) (by convert hi₂ using 1; exact Fin.ext hstep)
      · intro e₁ h₁ e₂ h₂ htgt
        rw [mem_coe, mem_map] at h₁ h₂
        rcases h₁ with ⟨i₁, hi₁, rfl⟩
        rcases h₂ with ⟨i₂, hi₂, rfl⟩
        simp only [Equiv.toEmbedding_apply] at htgt ⊢
        by_contra hne
        have hstep : ∀ {a b : Fin (2 * m)}, a ∈ T → b ∈ T →
            (idx.symm a).2 = false → (idx.symm b).2 = true →
            tgt hm (idx.symm a) = tgt hm (idx.symm b) → False := by
          intro a b ha hb hba hbb hteq
          have ha2 : a.val % 2 = 0 := by
            have : ¬ a.val % 2 = 1 := by simpa [idx] using hba
            omega
          have hb2 : b.val % 2 = 1 := by simpa [idx] using hbb
          have hrv : a.val / 2 = (b.val / 2 + 1) % m := by
            have hv := congrArg (fun p => p.2.val) hteq
            simp only [tgt, hba, hbb, Bool.false_eq_true, ↓reduceIte] at hv
            exact hv
          have hmod : (b.val + 1) % (2 * m) = a.val := by
            by_cases hlt : b.val / 2 + 1 < m
            · rw [Nat.mod_eq_of_lt hlt] at hrv
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            · have heqm : b.val / 2 + 1 = m := by omega
              rw [heqm, Nat.mod_self] at hrv
              rw [show b.val + 1 = 2 * m by omega, Nat.mod_self]; omega
          exact hT b hb (by omega) (by convert ha using 1; exact Fin.ext hmod)
        cases hb1 : (idx.symm i₁).2 <;> cases hb2 : (idx.symm i₂).2
        · have hv := congrArg (fun p => p.2.val) htgt
          simp only [tgt, hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hv
          exact hne (Prod.ext (Prod.ext (Subsingleton.elim _ _) (Fin.ext hv)) (hb1.trans hb2.symm))
        · exact hstep hi₁ hi₂ hb1 hb2 htgt
        · exact hstep hi₂ hi₁ hb2 hb1 htgt.symm
        · have hv := congrArg (fun p => p.2.val) htgt
          simp only [tgt, hb1, hb2, ↓reduceIte] at hv
          have hr : (idx.symm i₁).1.2.val = (idx.symm i₂).1.2.val := by
            have h1 := (idx.symm i₁).1.2.isLt
            have h2 := (idx.symm i₂).1.2.isLt
            by_cases c1 : (idx.symm i₁).1.2.val + 1 < m <;> by_cases c2 : (idx.symm i₂).1.2.val + 1 < m
            · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; omega
            · rw [Nat.mod_eq_of_lt c1, show (idx.symm i₂).1.2.val + 1 = m by omega, Nat.mod_self] at hv; omega
            · rw [show (idx.symm i₁).1.2.val + 1 = m by omega, Nat.mod_self, Nat.mod_eq_of_lt c2] at hv; omega
            · omega
          exact hne (Prod.ext (Prod.ext (Subsingleton.elim _ _) (Fin.ext hr)) (hb1.trans hb2.symm))
    · ext x; simp
  · intro S _; simp

private noncomputable def R : ℕ → Polynomial ℤ
  | 0 => 2
  | 1 => 1 + 2 * X
  | m + 2 => (1 + 2 * X) * R (m + 1) - X ^ 2 * R m

private lemma q9 (k : ℕ) :
    d0 (k + 4) = (1 + 2 * X) * d0 (k + 2) - X ^ 2 * d0 k := by
  have h1 := d2 (k + 2)
  have h2 := d2 (k + 1)
  have h3 := d2 k
  -- From h3: `X * d0 (k + 1) = X * d0 (k + 2) - X^2 * d0 k`
  calc d0 (k + 4) = d0 (k + 3) + X * d0 (k + 2) := h1
    _ = (d0 (k + 2) + X * d0 (k + 1)) + X * d0 (k + 2) := by rw [h2]
    _ = (1 + 2 * X) * d0 (k + 2) - X ^ 2 * d0 k := by
        have hmul : X * d0 (k + 2) = X * d0 (k + 1) + X ^ 2 * d0 k := by
          rw [h3]; ring
        linear_combination -hmul

private lemma z6 (m : ℕ) (hm : 2 ≤ m) : z5 (2 * m) = R m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => omega
    | 1 => omega
    | 2 =>
      have hp0 : d0 0 = 1 := q4
      have hp1 : d0 1 = 1 + X := q6
      have hp2 : d0 2 = 1 + 2 * X := by rw [d2 0, hp1, hp0]; ring
      have hp3 : d0 3 = 1 + 3 * X + X ^ 2 := by rw [d2 1, hp2, hp1]; ring
      have hc4 : z5 4 = 1 + 4 * X + 2 * X ^ 2 := by
        rw [d3 1, hp3, hp1]; ring
      rw [show 2 * 2 = 4 by rfl, hc4]
      simp [R]; ring
    | 3 =>
      have hp0 : d0 0 = 1 := q4
      have hp1 : d0 1 = 1 + X := q6
      have hp2 : d0 2 = 1 + 2 * X := by rw [d2 0, hp1, hp0]; ring
      have hp3 : d0 3 = 1 + 3 * X + X ^ 2 := by rw [d2 1, hp2, hp1]; ring
      have hp4 : d0 4 = 1 + 4 * X + 3 * X ^ 2 := by rw [d2 2, hp3, hp2]; ring
      have hp5 : d0 5 = 1 + 5 * X + 6 * X ^ 2 + X ^ 3 := by rw [d2 3, hp4, hp3]; ring
      have hc6 : z5 6 = 1 + 6 * X + 9 * X ^ 2 + 2 * X ^ 3 := by
        rw [d3 3, hp5, hp3]; ring
      rw [show 2 * 3 = 6 by rfl, hc6]
      simp [R]; ring
    | m + 4 =>
      have h1 := ih (m + 3) (by omega) (by omega)
      have h2 := ih (m + 2) (by omega) (by omega)
      have hs1 : d0 (2 * m + 7) = (1 + 2 * X) * d0 (2 * m + 5) - X ^ 2 * d0 (2 * m + 3) := by
        simpa [show 2 * m + 3 + 4 = 2 * m + 7 by omega, show 2 * m + 3 + 2 = 2 * m + 5 by omega] using
          q9 (2 * m + 3)
      have hs2 : d0 (2 * m + 5) = (1 + 2 * X) * d0 (2 * m + 3) - X ^ 2 * d0 (2 * m + 1) := by
        simpa [show 2 * m + 1 + 4 = 2 * m + 5 by omega, show 2 * m + 1 + 2 = 2 * m + 3 by omega] using
          q9 (2 * m + 1)
      have hc4 : z5 (2 * (m + 4)) = d0 (2 * m + 7) + X * d0 (2 * m + 5) := by
        rw [show 2 * (m + 4) = (2 * m + 5) + 3 by omega, d3]
      have hc3 : z5 (2 * (m + 3)) = d0 (2 * m + 5) + X * d0 (2 * m + 3) := by
        rw [show 2 * (m + 3) = (2 * m + 3) + 3 by omega, d3]
      have hc2 : z5 (2 * (m + 2)) = d0 (2 * m + 3) + X * d0 (2 * m + 1) := by
        rw [show 2 * (m + 2) = (2 * m + 1) + 3 by omega, d3]
      change z5 (2 * (m + 4)) = (1 + 2 * X) * R (m + 3) - X ^ 2 * R (m + 2)
      rw [← h1, ← h2, hc4, hc3, hc2, hs1]
      linear_combination X * hs2

private lemma q8 {d m : ℕ} (hm : 2 ≤ m) :
    (F d m : ℤ) = L (d * m) (R m ^ d) := by
  rw [x2 hm, x3 (by omega), w0 hm, z6 m hm]

private lemma d4 {n : ℕ} (hn : 2 ≤ n) :
    (menage n : ℤ) = L n (R n) := by
  rw [z7 hn, q8 hn]; simp

/-! ## Step 4: Chebyshev power expansion of `(R m) ^ d` -/

private lemma x4 (a b : ℕ) (hba : b ≤ a) :
    R a * R b = R (a + b) + X ^ (2 * b) * R (a - b) := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    match b with
    | 0 => simp [R]; ring
    | 1 =>
      have ha : 1 ≤ a := by omega
      cases a with
      | zero => omega
      | succ a' =>
        have hrec : R (a' + 2) = (1 + 2 * X) * R (a' + 1) - X ^ 2 * R a' := rfl
        have hR1 : R 1 = 1 + 2 * X := rfl
        rw [hR1]
        have h1 : a' + 1 + 1 = a' + 2 := by omega
        have h2 : a' + 1 - 1 = a' := by omega
        rw [h1, h2, hrec]; ring
    | b + 2 =>
      have hrec : R (b + 2) = (1 + 2 * X) * R (b + 1) - X ^ 2 * R b := rfl
      rw [hrec, mul_sub, mul_left_comm (R a) (1 + 2 * X), mul_left_comm (R a) (X ^ 2)]
      rw [ih (b + 1) (by omega) a (by omega), ih b (by omega) a (by omega)]
      have hrec1 : R (a + (b + 2)) = (1 + 2 * X) * R (a + (b + 1)) - X ^ 2 * R (a + b) := by
        rw [show a + (b + 2) = (a + b) + 2 by omega, show a + (b + 1) = (a + b) + 1 by omega]; rfl
      have hrec2 : R (a - b) = (1 + 2 * X) * R (a - (b + 1)) - X ^ 2 * R (a - (b + 2)) := by
        rw [show a - b = (a - (b + 2)) + 2 by omega, show a - (b + 1) = (a - (b + 2)) + 1 by omega]; rfl
      rw [hrec1, hrec2]
      have hp1 : (X : Polynomial ℤ) ^ (2 * (b + 1)) = X ^ 2 * X ^ (2 * b) := by
        rw [← pow_add]; congr 1; omega
      have hp2 : (X : Polynomial ℤ) ^ (2 * (b + 2)) = X ^ 2 * X ^ (2 * (b + 1)) := by
        rw [← pow_add]; congr 1; omega
      rw [hp2, hp1]; ring

private noncomputable def d1 (m d j : ℕ) : Polynomial ℤ :=
  X ^ (2 * m * min j (d - j)) * R (m * (max j (d - j) - min j (d - j)))

private lemma w8 (m d j : ℕ) (hj : j ≤ d) :
    d1 m d j * R m = d1 m (d + 1) j + d1 m (d + 1) (j + 1) := by
  unfold d1
  rw [mul_assoc]
  by_cases h1 : j < d - j
  · have hmin : min j (d - j) = j := min_eq_left (by omega)
    have hmax : max j (d - j) = d - j := max_eq_right (by omega)
    have hle : m ≤ m * (d - j - j) := Nat.le_mul_of_pos_right m (by omega)
    rw [hmin, hmax, x4 _ _ hle, mul_add]
    have hmin1 : min j (d + 1 - j) = j := min_eq_left (by omega)
    have hmax1 : max j (d + 1 - j) = d + 1 - j := max_eq_right (by omega)
    have hmin2 : min (j + 1) (d + 1 - (j + 1)) = j + 1 := min_eq_left (by omega)
    have hmax2 : max (j + 1) (d + 1 - (j + 1)) = d - j := by
      rw [show d + 1 - (j + 1) = d - j by omega]
      exact max_eq_right (show j + 1 ≤ d - j by omega)
    rw [hmin1, hmax1, hmin2, hmax2]
    congr 1
    · congr 2
      have : d + 1 - j - j = (d - j - j) + 1 := by omega
      rw [this]; ring
    · rw [← mul_assoc, ← pow_add]
      rw [show 2 * m * j + 2 * m = 2 * m * (j + 1) by ring]
      rw [show m * (d - j - j) - m = m * (d - j - (j + 1)) by
            have : d - j - j = (d - j - (j + 1)) + 1 := by omega
            rw [this, mul_add, mul_one, Nat.add_sub_cancel]]
  · by_cases h2 : j = d - j
    · have hmin : min j (d - j) = j := by omega
      have hmax : max j (d - j) = j := by omega
      rw [hmin, hmax, Nat.sub_self, mul_zero, show R 0 = 2 from rfl]
      have hmin1 : min j (d + 1 - j) = j := min_eq_left (by omega)
      have hmax1 : max j (d + 1 - j) = j + 1 := by
        rw [show d + 1 - j = j + 1 by omega]
        exact max_eq_right (show j ≤ j + 1 by omega)
      have hmin2 : min (j + 1) (d + 1 - (j + 1)) = j := by
        rw [show d + 1 - (j + 1) = j by omega]
        exact min_eq_right (show j ≤ j + 1 by omega)
      have hmax2 : max (j + 1) (d + 1 - (j + 1)) = j + 1 := by
        rw [show d + 1 - (j + 1) = j by omega]
        exact max_eq_left (show j ≤ j + 1 by omega)
      rw [hmin1, hmax1, hmin2, hmax2, show j + 1 - j = 1 by omega, mul_one]
      ring
    · have hgt : d - j < j := by omega
      have hmin : min j (d - j) = d - j := min_eq_right (by omega)
      have hmax : max j (d - j) = j := max_eq_left (by omega)
      have hle : m ≤ m * (j - (d - j)) := Nat.le_mul_of_pos_right m (by omega)
      rw [hmin, hmax, x4 _ _ hle, mul_add, add_comm]
      have hmin1 : min j (d + 1 - j) = d + 1 - j := min_eq_right (by omega)
      have hmax1 : max j (d + 1 - j) = j := max_eq_left (by omega)
      have hmin2 : min (j + 1) (d + 1 - (j + 1)) = d - j := by
        rw [show d + 1 - (j + 1) = d - j by omega]
        exact min_eq_right (show d - j ≤ j + 1 by omega)
      have hmax2 : max (j + 1) (d + 1 - (j + 1)) = j + 1 := by
        rw [show d + 1 - (j + 1) = d - j by omega]
        exact max_eq_left (show d - j ≤ j + 1 by omega)
      rw [hmin1, hmax1, hmin2, hmax2]
      congr 1
      · rw [← mul_assoc, ← pow_add]
        congr 1
        · congr 1
          have : d + 1 - j = (d - j) + 1 := by omega
          rw [this]; ring
        · congr 1
          have : j - (d - j) = (j - (d + 1 - j)) + 1 := by omega
          rw [this, mul_add, mul_one, Nat.add_sub_cancel]
      · congr 2
        have : j + 1 - (d - j) = (j - (d - j)) + 1 := by omega
        rw [this]; ring

private lemma w9 (m d : ℕ) :
    2 * R m ^ d = ∑ j ∈ range (d + 1), (d.choose j : Polynomial ℤ) * d1 m d j := by
  induction d with
  | zero => simp [d1, R]
  | succ d ih =>
    calc 2 * R m ^ (d + 1) = (2 * R m ^ d) * R m := by rw [pow_succ]; ring
      _ = (∑ j ∈ range (d + 1), (d.choose j : Polynomial ℤ) * d1 m d j) * R m := by rw [ih]
      _ = ∑ j ∈ range (d + 1),
            ((d.choose j : Polynomial ℤ) * d1 m (d + 1) j +
             (d.choose j : Polynomial ℤ) * d1 m (d + 1) (j + 1)) := by
          rw [sum_mul]
          refine sum_congr rfl fun j hj => ?_
          rw [mul_assoc, w8 m d j (Nat.lt_succ_iff.mp (mem_range.mp hj)), mul_add]
      _ = (∑ j ∈ range (d + 1), (d.choose j : Polynomial ℤ) * d1 m (d + 1) j) +
          (∑ j ∈ range (d + 1), (d.choose j : Polynomial ℤ) * d1 m (d + 1) (j + 1)) :=
          sum_add_distrib
      _ = ∑ j ∈ range (d + 2), ((d + 1).choose j : Polynomial ℤ) * d1 m (d + 1) j := by
          rw [sum_range_succ' (f := fun j => ((d + 1).choose j : Polynomial ℤ) * d1 m (d + 1) j)]
          rw [sum_range_succ' (f := fun j => (d.choose j : Polynomial ℤ) * d1 m (d + 1) j)]
          rw [sum_range_succ (f := fun j => (d.choose j : Polynomial ℤ) * d1 m (d + 1) (j + 1))]
          simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]
          have hmid :
              (∑ k ∈ range d, ((d.choose (k + 1) : Polynomial ℤ) * d1 m (d + 1) (k + 1))) +
              (∑ k ∈ range d, ((d.choose k : Polynomial ℤ) * d1 m (d + 1) (k + 1))) =
              ∑ k ∈ range d, (((d + 1).choose (k + 1) : Polynomial ℤ) * d1 m (d + 1) (k + 1)) := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun k _ => ?_
            rw [Nat.choose_succ_succ, Nat.cast_add]; ring
          have hrhs :
              ∑ k ∈ range (d + 1), (((d + 1).choose (k + 1) : Polynomial ℤ) * d1 m (d + 1) (k + 1)) =
              (∑ k ∈ range d, (((d + 1).choose (k + 1) : Polynomial ℤ) * d1 m (d + 1) (k + 1))) +
              d1 m (d + 1) (d + 1) := by
            rw [sum_range_succ]; simp
          rw [hrhs, ← hmid]; ring

private lemma d8 {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    2 * (F d m : ℤ) = 2 * (menage (d * m) : ℤ) +
      ∑ j ∈ Finset.Ioo 0 d, (d.choose j : ℤ) *
        (if 2 * j = d then 2 else (menage (m * (max j (d - j) - min j (d - j))) : ℤ)) := by
  have h1 : 2 * (F d m : ℤ) = L (d * m) (2 * R m ^ d) := by
    rw [q8 hm, show (2 : Polynomial ℤ) * R m ^ d = C 2 * R m ^ d by simp, L_smul]
  rw [h1, w9, L_sum]
  have hsplit : range (d + 1) = insert 0 (insert d (Finset.Ioo 0 d)) := by
    ext j; simp only [mem_range, mem_insert, mem_Ioo]; omega
  have h0_not : (0 : ℕ) ∉ insert d (Finset.Ioo 0 d) := by
    simp only [mem_insert, mem_Ioo]; omega
  have hd_not : d ∉ Finset.Ioo 0 d := by simp only [mem_Ioo]; omega
  rw [hsplit, sum_insert h0_not, sum_insert hd_not]
  have hterm0 : L (d * m) ((d.choose 0 : Polynomial ℤ) * d1 m d 0) = (menage (d * m) : ℤ) := by
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, d1, Nat.min_eq_left (Nat.zero_le d),
      Nat.max_eq_right (Nat.zero_le d), mul_zero, pow_zero, Nat.sub_zero, one_mul]
    rw [mul_comm m d, d4 (by nlinarith)]
  have htermd : L (d * m) ((d.choose d : Polynomial ℤ) * d1 m d d) = (menage (d * m) : ℤ) := by
    simp only [Nat.choose_self, Nat.cast_one, one_mul, d1, Nat.sub_self,
      Nat.min_eq_right (Nat.zero_le d), Nat.max_eq_left (Nat.zero_le d), mul_zero, pow_zero,
      Nat.sub_zero, one_mul]
    rw [mul_comm m d, d4 (by nlinarith)]
  rw [hterm0, htermd]
  have hmid :
      ∑ j ∈ Finset.Ioo 0 d, L (d * m) ((d.choose j : Polynomial ℤ) * d1 m d j) =
      ∑ j ∈ Finset.Ioo 0 d, (d.choose j : ℤ) *
        (if 2 * j = d then 2 else (menage (m * (max j (d - j) - min j (d - j))) : ℤ)) := by
    refine sum_congr rfl fun j hj => ?_
    rw [mem_Ioo] at hj
    rw [show (d.choose j : Polynomial ℤ) = C (d.choose j : ℤ) by simp, L_smul]
    congr 1
    unfold d1
    have hk : 2 * (m * min j (d - j)) ≤ d * m := by
      have : 2 * min j (d - j) ≤ d := by omega
      nlinarith
    rw [show 2 * m * min j (d - j) = 2 * (m * min j (d - j)) by ring, w4 hk]
    have hrem : d * m - 2 * (m * min j (d - j)) = m * (max j (d - j) - min j (d - j)) := by
      have hadd : d * m = m * (max j (d - j) - min j (d - j)) + 2 * (m * min j (d - j)) := by
        have h1 : d = (max j (d - j) - min j (d - j)) + 2 * min j (d - j) := by omega
        calc d * m = ((max j (d - j) - min j (d - j)) + 2 * min j (d - j)) * m := by rw [← h1]
          _ = m * (max j (d - j) - min j (d - j)) + 2 * (m * min j (d - j)) := by ring
      omega
    rw [hrem]
    by_cases h2j : 2 * j = d
    · rw [if_pos h2j]
      have hzero : max j (d - j) - min j (d - j) = 0 := by omega
      rw [hzero, mul_zero]
      simp [L, R]
    · rw [if_neg h2j]
      have hge1 : 1 ≤ max j (d - j) - min j (d - j) := by omega
      have hge2 : 2 ≤ m * (max j (d - j) - min j (d - j)) := by nlinarith
      exact (d4 hge2).symm
  rw [hmid]; ring

/-! ## Step 5: Exact coefficients of `R m` and Bonferroni lower bound on `menage k` -/

private lemma z2 (k r : ℕ) :
    (d0 k).coeff r = ((k + 1 - r).choose r : ℤ) := by
  induction k using Nat.strong_induction_on generalizing r with
  | h k ih =>
    match k with
    | 0 =>
      rw [q4]
      cases r with
      | zero => simp
      | succ r => simp [coeff_one, Nat.choose_eq_zero_of_lt]
    | 1 =>
      rw [q6]
      match r with
      | 0 => simp
      | 1 => simp [coeff_one]
      | r + 2 => simp [coeff_one, coeff_X, Nat.choose_eq_zero_of_lt]
    | k + 2 =>
      rw [d2 k, coeff_add]
      cases r with
      | zero => simp [coeff_X_mul_zero, ih (k + 1) (by omega) 0]
      | succ r =>
        rw [coeff_X_mul, ih (k + 1) (by omega) (r + 1), ih k (by omega) r]
        by_cases h : r ≤ k + 1
        · have h1 : k + 2 + 1 - (r + 1) = (k + 1 - r) + 1 := by omega
          have h2 : k + 1 + 1 - (r + 1) = k + 1 - r := by omega
          have h3 : k + 1 - r = k + 1 - r := rfl
          rw [h1, h2, Nat.choose_succ_succ]; push_cast; ring
        · have h1 : k + 2 + 1 - (r + 1) < r + 1 := by omega
          have h2 : k + 1 + 1 - (r + 1) < r + 1 := by omega
          have h3 : k + 1 - r < r := by omega
          rw [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2, Nat.choose_eq_zero_of_lt h3]
          simp

private lemma d5 (m r : ℕ) (hm : 2 ≤ m) (hr : r ≤ m) :
    ((2 * m - r : ℕ) : ℤ) * (R m).coeff r = ((2 * m * (2 * m - r).choose r : ℕ) : ℤ) := by
  have hR : R m = d0 (2 * m - 1) + X * d0 (2 * m - 3) := by
    calc R m = z5 (2 * m) := (z6 m hm).symm
      _ = z5 ((2 * m - 3) + 3) := by congr 1; omega
      _ = d0 ((2 * m - 3) + 2) + X * d0 (2 * m - 3) := d3 _
      _ = d0 (2 * m - 1) + X * d0 (2 * m - 3) := by congr 2; omega
  rw [hR, coeff_add]
  cases r with
  | zero =>
    rw [coeff_X_mul_zero, add_zero, z2]
    simp [show 2 * m - 1 + 1 = 2 * m by omega]
  | succ r =>
    rw [coeff_X_mul, z2, z2]
    have h1 : 2 * m - 1 + 1 - (r + 1) = 2 * m - (r + 1) := by omega
    have h2 : 2 * m - 3 + 1 - r = 2 * m - (r + 1) - 1 := by omega
    rw [h1, h2]
    have hident : (2 * m - (r + 1)) * (2 * m - (r + 1) - 1).choose r =
        (r + 1) * (2 * m - (r + 1)).choose (r + 1) := by
      have hpos : 1 ≤ 2 * m - (r + 1) := by omega
      have := Nat.add_one_mul_choose_eq (2 * m - (r + 1) - 1) r
      rw [Nat.sub_add_cancel hpos] at this
      linarith
    have htot : (2 * m - (r + 1)) * ((2 * m - (r + 1)).choose (r + 1) + (2 * m - (r + 1) - 1).choose r) =
        2 * m * (2 * m - (r + 1)).choose (r + 1) := by
      rw [mul_add, hident, ← add_mul, show 2 * m - (r + 1) + (r + 1) = 2 * m by omega]
    exact_mod_cast htot

private lemma w6 (m r : ℕ) (hm : 2 ≤ m) : 0 ≤ (R m).coeff r := by
  rw [← z6 m hm, show 2 * m = (2 * m - 3) + 3 by omega, d3]
  rw [coeff_add]
  cases r with
  | zero => rw [coeff_X_mul_zero, add_zero, z2]; positivity
  | succ r => rw [coeff_X_mul, z2, z2]; positivity

private lemma w7 (f : ℕ → ℤ) (a b : ℕ) (ha : Even a)
    (hnonneg : ∀ r, a ≤ r → r ≤ b → 0 ≤ f r)
    (hdec : ∀ r, a ≤ r → r < b → f (r + 1) ≤ f r) :
    0 ≤ ∑ r ∈ Finset.Icc a b, (-1 : ℤ) ^ r * f r := by
  have haux : ∀ d : ℕ, ∀ s : ℕ, Even s →
      (∀ r, s ≤ r → r ≤ s + d → 0 ≤ f r) →
      (∀ r, s ≤ r → r < s + d → f (r + 1) ≤ f r) →
      0 ≤ ∑ r ∈ Finset.Icc s (s + d), (-1 : ℤ) ^ r * f r := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro s hs hn hd
      match d with
      | 0 =>
        rw [add_zero, Finset.Icc_self, sum_singleton, hs.neg_one_pow, one_mul]
        exact hn s le_rfl le_rfl
      | 1 =>
        have hI : Finset.Icc s (s + 1) = {s, s + 1} := by
          ext x; simp only [mem_Icc, mem_insert, mem_singleton]; omega
        rw [hI, sum_pair (by omega), hs.neg_one_pow, pow_succ, hs.neg_one_pow]
        have := hd s le_rfl (by omega)
        linarith
      | d + 2 =>
        have hI : Finset.Icc s (s + (d + 2)) =
            insert s (insert (s + 1) (Finset.Icc (s + 2) ((s + 2) + d))) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        have h1 : s ∉ insert (s + 1) (Finset.Icc (s + 2) ((s + 2) + d)) := by
          simp only [mem_insert, mem_Icc]; omega
        have h2 : s + 1 ∉ Finset.Icc (s + 2) ((s + 2) + d) := by
          simp only [mem_Icc]; omega
        rw [hI, sum_insert h1, sum_insert h2]
        have hpair : (-1 : ℤ) ^ s * f s + (-1 : ℤ) ^ (s + 1) * f (s + 1) ≥ 0 := by
          rw [hs.neg_one_pow, pow_succ, hs.neg_one_pow]
          have := hd s le_rfl (by omega); linarith
        have hrest := ih d (by omega) (s + 2) (hs.add (by decide))
          (fun r hr1 hr2 => hn r (by omega) (by omega))
          (fun r hr1 hr2 => hd r (by omega) (by omega))
        linarith
  by_cases hab : a ≤ b
  · rw [show b = a + (b - a) by omega]
    exact haux (b - a) a ha (fun r h1 h2 => hnonneg r h1 (by omega))
      (fun r h1 h2 => hdec r h1 (by omega))
  · have : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [this]; simp

private lemma w5 {k r : ℕ} (hk : 2 ≤ k) (hr1 : 1 ≤ r) (hrk : r < k) :
    ((k - (r + 1)).factorial : ℤ) * (R k).coeff (r + 1) ≤
    ((k - r).factorial : ℤ) * (R k).coeff r := by
  have hpos1 : (0 : ℤ) < (2 * k - r : ℕ) := by exact_mod_cast (show 0 < 2 * k - r by omega)
  have hpos2 : (0 : ℤ) < (2 * k - (r + 1) : ℕ) := by exact_mod_cast (show 0 < 2 * k - (r + 1) by omega)
  have hmul_pos : (0 : ℤ) < ((2 * k - r : ℕ) : ℤ) * ((2 * k - (r + 1) : ℕ) : ℤ) := mul_pos hpos1 hpos2
  suffices h : (((2 * k - r : ℕ) : ℤ) * ((2 * k - (r + 1) : ℕ) : ℤ)) *
      (((k - (r + 1)).factorial : ℤ) * (R k).coeff (r + 1)) ≤
      (((2 * k - r : ℕ) : ℤ) * ((2 * k - (r + 1) : ℕ) : ℤ)) *
      (((k - r).factorial : ℤ) * (R k).coeff r) from
    le_of_mul_le_mul_left h hmul_pos
  have hc1 := d5 k (r + 1) hk (by omega)
  have hc0 := d5 k r hk (by omega)
  have hlhs :
      (((2 * k - r : ℕ) : ℤ) * ((2 * k - (r + 1) : ℕ) : ℤ)) *
        (((k - (r + 1)).factorial : ℤ) * (R k).coeff (r + 1)) =
      ((2 * k - r : ℕ) : ℤ) * ((k - (r + 1)).factorial : ℤ) *
        ((2 * k * (2 * k - (r + 1)).choose (r + 1) : ℕ) : ℤ) := by
    rw [← hc1]; ring
  have hrhs :
      (((2 * k - r : ℕ) : ℤ) * ((2 * k - (r + 1) : ℕ) : ℤ)) *
        (((k - r).factorial : ℤ) * (R k).coeff r) =
      ((2 * k - (r + 1) : ℕ) : ℤ) * ((k - r).factorial : ℤ) *
        ((2 * k * (2 * k - r).choose r : ℕ) : ℤ) := by
    rw [← hc0]; ring
  rw [hlhs, hrhs]
  -- Reduce to `ℕ` inequality
  suffices hnat :
      (2 * k - r) * (k - (r + 1)).factorial * (2 * k * (2 * k - (r + 1)).choose (r + 1)) ≤
      (2 * k - (r + 1)) * (k - r).factorial * (2 * k * (2 * k - r).choose r) by
    exact_mod_cast hnat
  -- Multiply by `(r + 1)` and simplify via `Nat.add_one_mul_choose_eq`
  have hfac : (k - r).factorial = (k - r) * (k - (r + 1)).factorial := by
    rw [show k - r = (k - (r + 1)) + 1 by omega, Nat.factorial_succ]
  rw [hfac]
  -- Relate `(2k - r - 1).choose (r + 1)` and `(2k - r).choose r`
  have hch1 : (r + 1) * (2 * k - (r + 1)).choose (r + 1) =
      (2 * k - 2 * r - 1) * (2 * k - (r + 1)).choose r := by
    have h1 := Nat.choose_succ_right_eq (2 * k - (r + 1)) r
    rw [show 2 * k - (r + 1) - r = 2 * k - 2 * r - 1 by omega] at h1
    linarith
  have hch2 : (2 * k - 2 * r) * (2 * k - r).choose r =
      (2 * k - r) * (2 * k - (r + 1)).choose r := by
    have h2 : (2 * k - r).choose r * (2 * k - 2 * r) =
        (2 * k - r) * (2 * k - (r + 1)).choose r := by
      have hsub := Nat.add_one_mul_choose_eq (2 * k - (r + 1)) (2 * k - 2 * r - 1)
      rw [show 2 * k - (r + 1) + 1 = 2 * k - r by omega,
          show 2 * k - 2 * r - 1 + 1 = 2 * k - 2 * r by omega] at hsub
      have hsym1 : (2 * k - r).choose (2 * k - 2 * r) = (2 * k - r).choose r :=
        Nat.choose_symm_of_eq_add (by omega)
      have hsym2 : (2 * k - (r + 1)).choose (2 * k - 2 * r - 1) = (2 * k - (r + 1)).choose r :=
        Nat.choose_symm_of_eq_add (by omega)
      rw [hsym1, hsym2] at hsub
      linarith
    linarith
  have hcore : (2 * k - r) * (2 * k - (r + 1)).choose (r + 1) ≤
      (2 * k - (r + 1)) * (k - r) * (2 * k - r).choose r := by
    suffices hmul : (r + 1) * ((2 * k - r) * (2 * k - (r + 1)).choose (r + 1)) ≤
        (r + 1) * ((2 * k - (r + 1)) * (k - r) * (2 * k - r).choose r) from
      Nat.le_of_mul_le_mul_left hmul (by omega)
    have hL : (r + 1) * ((2 * k - r) * (2 * k - (r + 1)).choose (r + 1)) =
        (2 * k - 2 * r - 1) * ((2 * k - r) * (2 * k - (r + 1)).choose r) := by
      calc (r + 1) * ((2 * k - r) * (2 * k - (r + 1)).choose (r + 1))
          = (2 * k - r) * ((r + 1) * (2 * k - (r + 1)).choose (r + 1)) := by ring
        _ = (2 * k - r) * ((2 * k - 2 * r - 1) * (2 * k - (r + 1)).choose r) := by rw [hch1]
        _ = (2 * k - 2 * r - 1) * ((2 * k - r) * (2 * k - (r + 1)).choose r) := by ring
    have hch2' : 2 * (k - r) * (2 * k - r).choose r =
        (2 * k - r) * (2 * k - (r + 1)).choose r := by
      have hkr : 2 * k - 2 * r = 2 * (k - r) := by omega
      rwa [hkr] at hch2
    rw [hL, ← hch2']
    have hcoeff : (2 * k - 2 * r - 1) * 2 ≤ (r + 1) * (2 * k - (r + 1)) := by
      have h1 : 2 ≤ r + 1 := by omega
      have h2 : 2 * k - 2 * r - 1 ≤ 2 * k - (r + 1) := by omega
      nlinarith
    calc (2 * k - 2 * r - 1) * (2 * (k - r) * (2 * k - r).choose r)
        = ((2 * k - 2 * r - 1) * 2) * ((k - r) * (2 * k - r).choose r) := by ring
      _ ≤ ((r + 1) * (2 * k - (r + 1))) * ((k - r) * (2 * k - r).choose r) :=
          Nat.mul_le_mul_right _ hcoeff
      _ = (r + 1) * ((2 * k - (r + 1)) * (k - r) * (2 * k - r).choose r) := by ring
  calc (2 * k - r) * (k - (r + 1)).factorial * (2 * k * (2 * k - (r + 1)).choose (r + 1))
      = ((2 * k - r) * (2 * k - (r + 1)).choose (r + 1)) * ((k - (r + 1)).factorial * (2 * k)) := by ring
    _ ≤ ((2 * k - (r + 1)) * (k - r) * (2 * k - r).choose r) * ((k - (r + 1)).factorial * (2 * k)) :=
        Nat.mul_le_mul_right _ hcore
    _ = (2 * k - (r + 1)) * ((k - r) * (k - (r + 1)).factorial) * (2 * k * (2 * k - r).choose r) := by ring

private lemma x0 (k : ℕ) (hk : 5 ≤ k) :
    (R k).coeff 0 = 1 ∧
    (R k).coeff 1 = 2 * (k : ℤ) ∧
    (R k).coeff 2 = (k : ℤ) * (2 * k - 3) ∧
    3 * (R k).coeff 3 = (k : ℤ) * (2 * k - 4) * (2 * k - 5) ∧
    12 * (R k).coeff 4 = (k : ℤ) * (2 * k - 5) * (2 * k - 6) * (2 * k - 7) ∧
    60 * (R k).coeff 5 = (k : ℤ) * (2 * k - 6) * (2 * k - 7) * (2 * k - 8) * (2 * k - 9) := by
  have hk2 : 2 ≤ k := by omega
  have h0 := d5 k 0 hk2 (by omega)
  have h1 := d5 k 1 hk2 (by omega)
  have h2 := d5 k 2 hk2 (by omega)
  have h3 := d5 k 3 hk2 (by omega)
  have h4 := d5 k 4 hk2 (by omega)
  have h5 := d5 k 5 hk2 (by omega)
  have c0 : (2 * k - 0).choose 0 = 1 := by simp
  have c1 : (2 * k - 1).choose 1 = 2 * k - 1 := by simp
  have c2 : 2 * (2 * k - 2).choose 2 = (2 * k - 2) * (2 * k - 3) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
  have c3 : 6 * (2 * k - 3).choose 3 = (2 * k - 3) * (2 * k - 4) * (2 * k - 5) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (2 * k - 3) 3
    have hd : (2 * k - 3).descFactorial 3 = (2 * k - 3) * (2 * k - 4) * (2 * k - 5) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
        show 2 * k - 3 - 1 = 2 * k - 4 by omega, show 2 * k - 3 - 2 = 2 * k - 5 by omega]
      ring
    rw [hd, show (3 : ℕ).factorial = 6 by decide] at h; exact h.symm
  have c4 : 24 * (2 * k - 4).choose 4 = (2 * k - 4) * (2 * k - 5) * (2 * k - 6) * (2 * k - 7) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (2 * k - 4) 4
    have hd : (2 * k - 4).descFactorial 4 = (2 * k - 4) * (2 * k - 5) * (2 * k - 6) * (2 * k - 7) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
        show 2 * k - 4 - 1 = 2 * k - 5 by omega, show 2 * k - 4 - 2 = 2 * k - 6 by omega,
        show 2 * k - 4 - 3 = 2 * k - 7 by omega]
      ring
    rw [hd, show (4 : ℕ).factorial = 24 by decide] at h; exact h.symm
  have c5 : 120 * (2 * k - 5).choose 5 =
      (2 * k - 5) * (2 * k - 6) * (2 * k - 7) * (2 * k - 8) * (2 * k - 9) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (2 * k - 5) 5
    have hd : (2 * k - 5).descFactorial 5 =
        (2 * k - 5) * (2 * k - 6) * (2 * k - 7) * (2 * k - 8) * (2 * k - 9) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
        show 2 * k - 5 - 1 = 2 * k - 6 by omega, show 2 * k - 5 - 2 = 2 * k - 7 by omega,
        show 2 * k - 5 - 3 = 2 * k - 8 by omega, show 2 * k - 5 - 4 = 2 * k - 9 by omega]
      ring
    rw [hd, show (5 : ℕ).factorial = 120 by decide] at h; exact h.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c0, Nat.sub_zero, mul_one] at h0
    have hpos : (0 : ℤ) < 2 * (k : ℤ) := by omega
    push_cast at h0; nlinarith
  · rw [c1] at h1
    have hpos : (0 : ℤ) < (2 * k - 1 : ℕ) := by exact_mod_cast (show 0 < 2 * k - 1 by omega)
    have : ((2 * k - 1 : ℕ) : ℤ) * (R k).coeff 1 = ((2 * k - 1 : ℕ) : ℤ) * (2 * (k : ℤ)) := by
      rw [h1]; push_cast; ring
    exact mul_left_cancel₀ (ne_of_gt hpos) this
  · have hpos : (0 : ℤ) < 2 * ((2 * k - 2 : ℕ) : ℤ) := by
      have : 0 < 2 * k - 2 := by omega
      positivity
    have hmul : (2 * ((2 * k - 2 : ℕ) : ℤ)) * (R k).coeff 2 =
        (2 * ((2 * k - 2 : ℕ) : ℤ)) * ((k : ℤ) * (2 * k - 3)) := by
      have hc2z : (2 : ℤ) * ((2 * k - 2).choose 2 : ℤ) = ((2 * k - 2 : ℕ) : ℤ) * (2 * (k : ℤ) - 3) := by
        have : ((2 * (2 * k - 2).choose 2 : ℕ) : ℤ) = (((2 * k - 2) * (2 * k - 3) : ℕ) : ℤ) := by
          exact_mod_cast c2
        push_cast at this
        have h23 : ((2 * k - 3 : ℕ) : ℤ) = 2 * (k : ℤ) - 3 := by omega
        rw [h23] at this; linarith
      calc (2 * ((2 * k - 2 : ℕ) : ℤ)) * (R k).coeff 2
          = 2 * (((2 * k - 2 : ℕ) : ℤ) * (R k).coeff 2) := by ring
        _ = 2 * ((2 * k * (2 * k - 2).choose 2 : ℕ) : ℤ) := by rw [h2]
        _ = 2 * (k : ℤ) * (2 * ((2 * k - 2).choose 2 : ℤ)) := by push_cast; ring
        _ = 2 * (k : ℤ) * (((2 * k - 2 : ℕ) : ℤ) * (2 * (k : ℤ) - 3)) := by rw [hc2z]
        _ = (2 * ((2 * k - 2 : ℕ) : ℤ)) * ((k : ℤ) * (2 * k - 3)) := by ring
    exact mul_left_cancel₀ (ne_of_gt hpos) hmul
  · have hpos : (0 : ℤ) < ((2 * k - 3 : ℕ) : ℤ) := by exact_mod_cast (show 0 < 2 * k - 3 by omega)
    have hc3z : (6 : ℤ) * ((2 * k - 3).choose 3 : ℤ) =
        ((2 * k - 3 : ℕ) : ℤ) * (2 * (k : ℤ) - 4) * (2 * (k : ℤ) - 5) := by
      have : ((6 * (2 * k - 3).choose 3 : ℕ) : ℤ) = (((2 * k - 3) * (2 * k - 4) * (2 * k - 5) : ℕ) : ℤ) := by
        exact_mod_cast c3
      push_cast at this
      have h24 : ((2 * k - 4 : ℕ) : ℤ) = 2 * (k : ℤ) - 4 := by omega
      have h25 : ((2 * k - 5 : ℕ) : ℤ) = 2 * (k : ℤ) - 5 := by omega
      rw [h24, h25] at this; linarith
    have hmul : ((2 * k - 3 : ℕ) : ℤ) * (3 * (R k).coeff 3) =
        ((2 * k - 3 : ℕ) : ℤ) * ((k : ℤ) * (2 * k - 4) * (2 * k - 5)) := by
      calc ((2 * k - 3 : ℕ) : ℤ) * (3 * (R k).coeff 3)
          = 3 * (((2 * k - 3 : ℕ) : ℤ) * (R k).coeff 3) := by ring
        _ = 3 * ((2 * k * (2 * k - 3).choose 3 : ℕ) : ℤ) := by rw [h3]
        _ = (k : ℤ) * (6 * ((2 * k - 3).choose 3 : ℤ)) := by push_cast; ring
        _ = (k : ℤ) * (((2 * k - 3 : ℕ) : ℤ) * (2 * (k : ℤ) - 4) * (2 * (k : ℤ) - 5)) := by rw [hc3z]
        _ = ((2 * k - 3 : ℕ) : ℤ) * ((k : ℤ) * (2 * k - 4) * (2 * k - 5)) := by ring
    exact mul_left_cancel₀ (ne_of_gt hpos) hmul
  · have hpos : (0 : ℤ) < ((2 * k - 4 : ℕ) : ℤ) := by exact_mod_cast (show 0 < 2 * k - 4 by omega)
    have hc4z : (24 : ℤ) * ((2 * k - 4).choose 4 : ℤ) =
        ((2 * k - 4 : ℕ) : ℤ) * (2 * (k : ℤ) - 5) * (2 * (k : ℤ) - 6) * (2 * (k : ℤ) - 7) := by
      have : ((24 * (2 * k - 4).choose 4 : ℕ) : ℤ) =
          (((2 * k - 4) * (2 * k - 5) * (2 * k - 6) * (2 * k - 7) : ℕ) : ℤ) := by exact_mod_cast c4
      push_cast at this
      have h25 : ((2 * k - 5 : ℕ) : ℤ) = 2 * (k : ℤ) - 5 := by omega
      have h26 : ((2 * k - 6 : ℕ) : ℤ) = 2 * (k : ℤ) - 6 := by omega
      have h27 : ((2 * k - 7 : ℕ) : ℤ) = 2 * (k : ℤ) - 7 := by omega
      rw [h25, h26, h27] at this; linarith
    have hmul : ((2 * k - 4 : ℕ) : ℤ) * (12 * (R k).coeff 4) =
        ((2 * k - 4 : ℕ) : ℤ) * ((k : ℤ) * (2 * k - 5) * (2 * k - 6) * (2 * k - 7)) := by
      calc ((2 * k - 4 : ℕ) : ℤ) * (12 * (R k).coeff 4)
          = 12 * (((2 * k - 4 : ℕ) : ℤ) * (R k).coeff 4) := by ring
        _ = 12 * ((2 * k * (2 * k - 4).choose 4 : ℕ) : ℤ) := by rw [h4]
        _ = (k : ℤ) * (24 * ((2 * k - 4).choose 4 : ℤ)) := by push_cast; ring
        _ = (k : ℤ) * (((2 * k - 4 : ℕ) : ℤ) * (2 * (k : ℤ) - 5) * (2 * (k : ℤ) - 6) * (2 * (k : ℤ) - 7)) := by rw [hc4z]
        _ = ((2 * k - 4 : ℕ) : ℤ) * ((k : ℤ) * (2 * k - 5) * (2 * k - 6) * (2 * k - 7)) := by ring
    exact mul_left_cancel₀ (ne_of_gt hpos) hmul
  · have hpos : (0 : ℤ) < ((2 * k - 5 : ℕ) : ℤ) := by exact_mod_cast (show 0 < 2 * k - 5 by omega)
    have hc5z : (120 : ℤ) * ((2 * k - 5).choose 5 : ℤ) =
        ((2 * k - 5 : ℕ) : ℤ) * (2 * (k : ℤ) - 6) * (2 * (k : ℤ) - 7) * (2 * (k : ℤ) - 8) * (2 * (k : ℤ) - 9) := by
      have : ((120 * (2 * k - 5).choose 5 : ℕ) : ℤ) =
          (((2 * k - 5) * (2 * k - 6) * (2 * k - 7) * (2 * k - 8) * (2 * k - 9) : ℕ) : ℤ) := by
        exact_mod_cast c5
      push_cast at this
      have h26 : ((2 * k - 6 : ℕ) : ℤ) = 2 * (k : ℤ) - 6 := by omega
      have h27 : ((2 * k - 7 : ℕ) : ℤ) = 2 * (k : ℤ) - 7 := by omega
      have h28 : ((2 * k - 8 : ℕ) : ℤ) = 2 * (k : ℤ) - 8 := by omega
      have h29 : ((2 * k - 9 : ℕ) : ℤ) = 2 * (k : ℤ) - 9 := by omega
      rw [h26, h27, h28, h29] at this; linarith
    have hmul : ((2 * k - 5 : ℕ) : ℤ) * (60 * (R k).coeff 5) =
        ((2 * k - 5 : ℕ) : ℤ) * ((k : ℤ) * (2 * k - 6) * (2 * k - 7) * (2 * k - 8) * (2 * k - 9)) := by
      calc ((2 * k - 5 : ℕ) : ℤ) * (60 * (R k).coeff 5)
          = 60 * (((2 * k - 5 : ℕ) : ℤ) * (R k).coeff 5) := by ring
        _ = 60 * ((2 * k * (2 * k - 5).choose 5 : ℕ) : ℤ) := by rw [h5]
        _ = (k : ℤ) * (120 * ((2 * k - 5).choose 5 : ℤ)) := by push_cast; ring
        _ = (k : ℤ) * (((2 * k - 5 : ℕ) : ℤ) * (2 * (k : ℤ) - 6) * (2 * (k : ℤ) - 7) * (2 * (k : ℤ) - 8) * (2 * (k : ℤ) - 9)) := by rw [hc5z]
        _ = ((2 * k - 5 : ℕ) : ℤ) * ((k : ℤ) * (2 * k - 6) * (2 * k - 7) * (2 * k - 8) * (2 * k - 9)) := by ring
    exact mul_left_cancel₀ (ne_of_gt hpos) hmul

private lemma z1 {k : ℕ} (hk : 5 ≤ k) :
    k.factorial ≤ 20 * menage k := by
  suffices h : (k.factorial : ℤ) ≤ 20 * (menage k : ℤ) by exact_mod_cast h
  rw [d4 (by omega)]
  unfold L
  let f : ℕ → ℤ := fun r => ((k - r).factorial : ℤ) * (R k).coeff r
  have hsplit : range (k + 1) = range 6 ∪ Finset.Icc 6 k := by
    ext r; simp only [mem_range, mem_union, mem_Icc]; omega
  have hdisj : Disjoint (range 6) (Finset.Icc 6 k) := by
    rw [disjoint_left]; intro r h1 h2
    rw [mem_range] at h1; rw [mem_Icc] at h2; omega
  have hrew : ∑ r ∈ range (k + 1), (-1 : ℤ) ^ r * ((k - r).factorial : ℤ) * (R k).coeff r =
      (∑ r ∈ range 6, (-1 : ℤ) ^ r * f r) + (∑ r ∈ Finset.Icc 6 k, (-1 : ℤ) ^ r * f r) := by
    rw [hsplit, sum_union hdisj]
    congr 1 <;> (refine sum_congr rfl fun r _ => by simp only [f]; ring)
  rw [hrew]
  have htail : 0 ≤ ∑ r ∈ Finset.Icc 6 k, (-1 : ℤ) ^ r * f r := by
    refine w7 f 6 k (by decide) ?_ ?_
    · intro r _ _; exact mul_nonneg (Nat.cast_nonneg _) (w6 k r (by omega))
    · intro r hr1 hr2; exact w5 (by omega) (by omega) hr2
  -- Expand the 6-term prefix `∑ r ∈ range 6`
  have hpref : ∑ r ∈ range 6, (-1 : ℤ) ^ r * f r =
      f 0 - f 1 + f 2 - f 3 + f 4 - f 5 := by
    simp [sum_range_succ]; ring
  rw [hpref]
  -- Express all factorials in terms of `(k - 5)!`
  set u : ℕ := k - 5
  have hk_eq : k = u + 5 := by omega
  have hfac0 : (k.factorial : ℤ) = ((u : ℤ) + 5) * ((u : ℤ) + 4) * ((u : ℤ) + 3) * ((u : ℤ) + 2) * ((u : ℤ) + 1) * (u.factorial : ℤ) := by
    have : k.factorial = (u + 5) * (u + 4) * (u + 3) * (u + 2) * (u + 1) * u.factorial := by
      rw [hk_eq, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      ring
    exact_mod_cast this
  have hfac1 : ((k - 1).factorial : ℤ) = ((u : ℤ) + 4) * ((u : ℤ) + 3) * ((u : ℤ) + 2) * ((u : ℤ) + 1) * (u.factorial : ℤ) := by
    have : (k - 1).factorial = (u + 4) * (u + 3) * (u + 2) * (u + 1) * u.factorial := by
      rw [show k - 1 = u + 4 by omega, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      ring
    exact_mod_cast this
  have hfac2 : ((k - 2).factorial : ℤ) = ((u : ℤ) + 3) * ((u : ℤ) + 2) * ((u : ℤ) + 1) * (u.factorial : ℤ) := by
    have : (k - 2).factorial = (u + 3) * (u + 2) * (u + 1) * u.factorial := by
      rw [show k - 2 = u + 3 by omega, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      ring
    exact_mod_cast this
  have hfac3 : ((k - 3).factorial : ℤ) = ((u : ℤ) + 2) * ((u : ℤ) + 1) * (u.factorial : ℤ) := by
    have : (k - 3).factorial = (u + 2) * (u + 1) * u.factorial := by
      rw [show k - 3 = u + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
    exact_mod_cast this
  have hfac4 : ((k - 4).factorial : ℤ) = ((u : ℤ) + 1) * (u.factorial : ℤ) := by
    have : (k - 4).factorial = (u + 1) * u.factorial := by
      rw [show k - 4 = u + 1 by omega, Nat.factorial_succ]
    exact_mod_cast this
  have hfac5 : ((k - 5).factorial : ℤ) = (u.factorial : ℤ) := rfl
  rcases x0 k hk with ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩
  have hkz : (k : ℤ) = (u : ℤ) + 5 := by exact_mod_cast hk_eq
  have h60 : 60 * (f 0 - f 1 + f 2 - f 3 + f 4 - f 5) - 3 * (k.factorial : ℤ) =
      (u.factorial : ℤ) * (420 + 984 * (u : ℤ) + 805 * (u : ℤ) ^ 2 +
        275 * (u : ℤ) ^ 3 + 35 * (u : ℤ) ^ 4 + (u : ℤ) ^ 5) := by
    dsimp only [f]
    rw [show k - 0 = k by omega, hfac0, hfac1, hfac2, hfac3, hfac4, hfac5, hc0, hc1, hc2]
    have h60_3 : 60 * (((u : ℤ) + 2) * ((u : ℤ) + 1) * (u.factorial : ℤ) * (R k).coeff 3) =
        20 * (((u : ℤ) + 2) * ((u : ℤ) + 1) * (u.factorial : ℤ)) * (3 * (R k).coeff 3) := by ring
    have h60_4 : 60 * (((u : ℤ) + 1) * (u.factorial : ℤ) * (R k).coeff 4) =
        5 * (((u : ℤ) + 1) * (u.factorial : ℤ)) * (12 * (R k).coeff 4) := by ring
    have h60_5 : 60 * ((u.factorial : ℤ) * (R k).coeff 5) =
        (u.factorial : ℤ) * (60 * (R k).coeff 5) := by ring
    have hexp : 60 * (
        ((u : ℤ) + 5) * ((u : ℤ) + 4) * ((u : ℤ) + 3) * ((u : ℤ) + 2) * ((u : ℤ) + 1) * (u.factorial : ℤ) * 1 -
        ((u : ℤ) + 4) * ((u : ℤ) + 3) * ((u : ℤ) + 2) * ((u : ℤ) + 1) * (u.factorial : ℤ) * (2 * (k : ℤ)) +
        ((u : ℤ) + 3) * ((u : ℤ) + 2) * ((u : ℤ) + 1) * (u.factorial : ℤ) * ((k : ℤ) * (2 * (k : ℤ) - 3)) -
        ((u : ℤ) + 2) * ((u : ℤ) + 1) * (u.factorial : ℤ) * (R k).coeff 3 +
        ((u : ℤ) + 1) * (u.factorial : ℤ) * (R k).coeff 4 -
        (u.factorial : ℤ) * (R k).coeff 5) -
        3 * (((u : ℤ) + 5) * ((u : ℤ) + 4) * ((u : ℤ) + 3) * ((u : ℤ) + 2) * ((u : ℤ) + 1) * (u.factorial : ℤ)) =
        60 * (((u : ℤ) + 5) * ((u : ℤ) + 4) * ((u : ℤ) + 3) * ((u : ℤ) + 2) * ((u : ℤ) + 1) * (u.factorial : ℤ) * 1) -
        60 * (((u : ℤ) + 4) * ((u : ℤ) + 3) * ((u : ℤ) + 2) * ((u : ℤ) + 1) * (u.factorial : ℤ) * (2 * (k : ℤ))) +
        60 * (((u : ℤ) + 3) * ((u : ℤ) + 2) * ((u : ℤ) + 1) * (u.factorial : ℤ) * ((k : ℤ) * (2 * (k : ℤ) - 3))) -
        60 * (((u : ℤ) + 2) * ((u : ℤ) + 1) * (u.factorial : ℤ) * (R k).coeff 3) +
        60 * (((u : ℤ) + 1) * (u.factorial : ℤ) * (R k).coeff 4) -
        60 * ((u.factorial : ℤ) * (R k).coeff 5) -
        3 * (((u : ℤ) + 5) * ((u : ℤ) + 4) * ((u : ℤ) + 3) * ((u : ℤ) + 2) * ((u : ℤ) + 1) * (u.factorial : ℤ)) := by ring
    rw [hexp, h60_3, h60_4, h60_5, hc3, hc4, hc5, hkz]
    ring
  have hpoly_nn : (0 : ℤ) ≤ (u.factorial : ℤ) * (420 + 984 * (u : ℤ) + 805 * (u : ℤ) ^ 2 +
      275 * (u : ℤ) ^ 3 + 35 * (u : ℤ) ^ 4 + (u : ℤ) ^ 5) := by positivity
  linarith

private lemma z3 (k : ℕ) : menage k ≤ k.factorial := by
  unfold menage T
  calc ((univ : Finset (Equiv.Perm (Fin k))).filter _).card
      ≤ (univ : Finset (Equiv.Perm (Fin k))).card := card_filter_le _ _
    _ = k.factorial := by simp [Fintype.card_perm]

private lemma z4 :
    menage 2 = 0 ∧ menage 3 = 1 ∧ menage 4 = 2 ∧ menage 5 = 13 ∧ menage 6 = 80 := by
  have hR2 : R 2 = 1 + 4 * X + 2 * X ^ 2 := by simp [R]; ring
  have hR3 : R 3 = 1 + 6 * X + 9 * X ^ 2 + 2 * X ^ 3 := by
    change (1 + 2 * X) * R 2 - X ^ 2 * R 1 = _; rw [hR2]; simp [R]; ring
  have hR4 : R 4 = 1 + 8 * X + 20 * X ^ 2 + 16 * X ^ 3 + 2 * X ^ 4 := by
    change (1 + 2 * X) * R 3 - X ^ 2 * R 2 = _; rw [hR3, hR2]; ring
  have hR5 : R 5 = 1 + 10 * X + 35 * X ^ 2 + 50 * X ^ 3 + 25 * X ^ 4 + 2 * X ^ 5 := by
    change (1 + 2 * X) * R 4 - X ^ 2 * R 3 = _; rw [hR4, hR3]; ring
  have hR6 : R 6 = 1 + 12 * X + 54 * X ^ 2 + 112 * X ^ 3 + 105 * X ^ 4 + 36 * X ^ 5 + 2 * X ^ 6 := by
    change (1 + 2 * X) * R 5 - X ^ 2 * R 4 = _; rw [hR5, hR4]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := d4 (n := 2) (by decide)
    rw [hR2] at h; unfold L at h
    simp [sum_range_succ, Nat.factorial, coeff_one, coeff_X, coeff_X_pow] at h
    omega
  · have h := d4 (n := 3) (by decide)
    rw [hR3] at h; unfold L at h
    simp [sum_range_succ, Nat.factorial, coeff_one, coeff_X, coeff_X_pow] at h
    omega
  · have h := d4 (n := 4) (by decide)
    rw [hR4] at h; unfold L at h
    simp [sum_range_succ, Nat.factorial, coeff_one, coeff_X, coeff_X_pow] at h
    omega
  · have h := d4 (n := 5) (by decide)
    rw [hR5] at h; unfold L at h
    simp [sum_range_succ, Nat.factorial, coeff_one, coeff_X, coeff_X_pow] at h
    omega
  · have h := d4 (n := 6) (by decide)
    rw [hR6] at h; unfold L at h
    simp [sum_range_succ, Nat.factorial, coeff_one, coeff_X, coeff_X_pow] at h
    omega

private lemma w1 {k : ℕ} (hk : 3 ≤ k) : 0 < menage k := by
  by_cases h5 : 5 ≤ k
  · have := z1 h5
    have hfp : 0 < k.factorial := Nat.factorial_pos k
    omega
  · interval_cases k
    · rw [z4.2.1]; decide
    · rw [z4.2.2.1]; decide

/-! ## Step 6: Geometric-drop upper bound on `F d₁ m₁ - menage n` and comparison -/

private lemma geom_sum_le (g : ℕ → ℕ) (h : ℕ) (hstep : ∀ j, 1 ≤ j → j < h → 2 * g (j + 1) ≤ g j) :
    ∑ j ∈ Finset.Icc 1 h, g j ≤ 2 * g 1 := by
  have haux : ∀ k : ℕ, ∀ s : ℕ, (∀ j, s ≤ j → j < s + k → 2 * g (j + 1) ≤ g j) →
      ∑ j ∈ Finset.Icc s (s + k), g j ≤ 2 * g s := by
    intro k
    induction k with
    | zero => intro s _; simp; omega
    | succ k ih =>
      intro s hs
      have hI : Finset.Icc s (s + (k + 1)) = insert s (Finset.Icc (s + 1) ((s + 1) + k)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnot : s ∉ Finset.Icc (s + 1) ((s + 1) + k) := by simp only [mem_Icc]; omega
      rw [hI, sum_insert hnot]
      have hsub := ih (s + 1) (fun j hj1 hj2 => hs j (by omega) (by omega))
      have h1 := hs s le_rfl (by omega)
      omega
  cases h with
  | zero => simp
  | succ h' =>
    rw [show h' + 1 = 1 + h' by omega]
    exact haux h' 1 (fun j h1 h2 => hstep j h1 (by omega))

private lemma w3 {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) :
    2 * (F d m : ℤ) - 2 * (menage (d * m) : ℤ) ≤ 4 * (d : ℤ) * (((d - 2) * m).factorial : ℤ) := by
  have heq := d8 (by omega : 1 ≤ d) hm
  have hdiff : 2 * (F d m : ℤ) - 2 * (menage (d * m) : ℤ) =
      ∑ j ∈ Finset.Ioo 0 d, (d.choose j : ℤ) *
        (if 2 * j = d then 2 else (menage (m * (max j (d - j) - min j (d - j))) : ℤ)) := by
    linarith
  rw [hdiff]
  -- Bound each term by `2 * C(d, j) * ((d - 2 * min j (d - j)) * m)!`? Even simpler:
  -- Split `Ioo 0 d` into `1 ≤ j ≤ d / 2` and `d / 2 < j < d` (paired by `j ↦ d - j`)
  let term : ℕ → ℕ := fun j => d.choose j * ((d - 2 * j) * m).factorial
  have hle_sum :
      ∑ j ∈ Finset.Ioo 0 d, (d.choose j : ℤ) *
        (if 2 * j = d then 2 else (menage (m * (max j (d - j) - min j (d - j))) : ℤ)) ≤
      2 * ((∑ j ∈ Finset.Icc 1 (d / 2), term j : ℕ) : ℤ) := by
    have hsplit : Finset.Ioo 0 d = Finset.Icc 1 (d / 2) ∪ Finset.Ioo (d / 2) d := by
      ext j; simp only [mem_Ioo, mem_union, mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (d / 2)) (Finset.Ioo (d / 2) d) := by
      rw [disjoint_left]; intro j h1 h2
      rw [mem_Icc] at h1; rw [mem_Ioo] at h2; omega
    rw [hsplit, sum_union hdisj, Nat.cast_sum, two_mul]
    have hpart1 :
        ∑ j ∈ Finset.Icc 1 (d / 2), (d.choose j : ℤ) *
          (if 2 * j = d then 2 else (menage (m * (max j (d - j) - min j (d - j))) : ℤ)) ≤
        (∑ j ∈ Finset.Icc 1 (d / 2), (term j : ℤ)) +
          if Even d then (term (d / 2) : ℤ) else 0 := by
      -- If `2 * j = d`, term is `C(d, d/2) * 2 = 2 * term (d/2)` since `(d - 2*(d/2))*m = 0, 0! = 1`
      by_cases hev : Even d
      · rw [if_pos hev]
        have hmid_mem : d / 2 ∈ Finset.Icc 1 (d / 2) := mem_Icc.mpr ⟨by omega, le_rfl⟩
        have h1 := sum_le_sum (s := Finset.Icc 1 (d / 2))
          (f := fun j => (d.choose j : ℤ) *
            (if 2 * j = d then 2 else (menage (m * (max j (d - j) - min j (d - j))) : ℤ)))
          (g := fun j => (term j : ℤ) + if j = d / 2 then (term (d / 2) : ℤ) else 0)
        have hpt : ∀ j ∈ Finset.Icc 1 (d / 2),
            (d.choose j : ℤ) *
              (if 2 * j = d then 2 else (menage (m * (max j (d - j) - min j (d - j))) : ℤ)) ≤
            (term j : ℤ) + if j = d / 2 then (term (d / 2) : ℤ) else 0 := by
          intro j hj
          rw [mem_Icc] at hj
          by_cases h2j : 2 * j = d
          · have hjeq : j = d / 2 := by omega
            rw [if_pos h2j, if_pos hjeq]
            dsimp only [term]
            rw [hjeq, show d - 2 * (d / 2) = 0 by omega, zero_mul, Nat.factorial_zero, mul_one]
            push_cast; linarith
          · have hjne : j ≠ d / 2 := by
              rcases hev with ⟨t, rfl⟩; omega
            rw [if_neg h2j, if_neg hjne, add_zero]
            have hrem : m * (max j (d - j) - min j (d - j)) = (d - 2 * j) * m := by
              have : max j (d - j) - min j (d - j) = d - 2 * j := by omega
              rw [this, mul_comm]
            rw [hrem]
            dsimp only [term]
            push_cast
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast z3 _) (Nat.cast_nonneg _)
        calc _ ≤ ∑ j ∈ Finset.Icc 1 (d / 2), ((term j : ℤ) + if j = d / 2 then (term (d / 2) : ℤ) else 0) :=
              h1 hpt
          _ = (∑ j ∈ Finset.Icc 1 (d / 2), (term j : ℤ)) + (term (d / 2) : ℤ) := by
              rw [sum_add_distrib, sum_ite_eq', if_pos hmid_mem]
      · rw [if_neg hev, add_zero]
        refine sum_le_sum fun j hj => ?_
        rw [mem_Icc] at hj
        have h2j : 2 * j ≠ d := fun h => hev ⟨j, by omega⟩
        rw [if_neg h2j]
        have hrem : m * (max j (d - j) - min j (d - j)) = (d - 2 * j) * m := by
          have : max j (d - j) - min j (d - j) = d - 2 * j := by omega
          rw [this, mul_comm]
        rw [hrem]
        dsimp only [term]; push_cast
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast z3 _) (Nat.cast_nonneg _)
    have hpart2 :
        ∑ j ∈ Finset.Ioo (d / 2) d, (d.choose j : ℤ) *
          (if 2 * j = d then 2 else (menage (m * (max j (d - j) - min j (d - j))) : ℤ)) ≤
        (∑ j ∈ Finset.Icc 1 (d / 2), (term j : ℤ)) -
          if Even d then (term (d / 2) : ℤ) else 0 := by
      -- Map `j ↦ d - j` from `Ioo (d / 2) d` to `Icc 1 ((d - 1) / 2)`
      have hbij :
          ∑ j ∈ Finset.Ioo (d / 2) d, (d.choose j : ℤ) *
            (if 2 * j = d then 2 else (menage (m * (max j (d - j) - min j (d - j))) : ℤ)) ≤
          ∑ i ∈ Finset.Icc 1 ((d - 1) / 2), (term i : ℤ) := by
        have hsum_eq :
            ∑ j ∈ Finset.Ioo (d / 2) d, (d.choose j : ℤ) *
              (if 2 * j = d then 2 else (menage (m * (max j (d - j) - min j (d - j))) : ℤ)) =
            ∑ i ∈ Finset.Icc 1 ((d - 1) / 2), (d.choose i : ℤ) * (menage ((d - 2 * i) * m) : ℤ) := by
          refine sum_bij (fun j _ => d - j) ?_ ?_ ?_ ?_
          · intro j hj; rw [mem_Ioo] at hj; rw [mem_Icc]; omega
          · intro j₁ h₁ j₂ h₂ heq
            rw [mem_Ioo] at h₁ h₂; omega
          · intro i hi; rw [mem_Icc] at hi
            refine ⟨d - i, mem_Ioo.mpr (by omega), by omega⟩
          · intro j hj; rw [mem_Ioo] at hj
            have h2j : 2 * j ≠ d := by omega
            rw [if_neg h2j, Nat.choose_symm (by omega)]
            congr 2
            have : max j (d - j) - min j (d - j) = d - 2 * (d - j) := by omega
            rw [this, mul_comm]
        rw [hsum_eq]
        refine sum_le_sum fun i _ => ?_
        dsimp only [term]; push_cast
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast z3 _) (Nat.cast_nonneg _)
      by_cases hev : Even d
      · rw [if_pos hev]
        have hI : Finset.Icc 1 (d / 2) = insert (d / 2) (Finset.Icc 1 ((d - 1) / 2)) := by
          rcases hev with ⟨t, rfl⟩
          ext x; simp only [mem_Icc, mem_insert]; omega
        have hnot : d / 2 ∉ Finset.Icc 1 ((d - 1) / 2) := by
          rcases hev with ⟨t, rfl⟩; simp only [mem_Icc]; omega
        rw [hI, sum_insert hnot]; linarith
      · rw [if_neg hev, sub_zero]
        have heq_div : (d - 1) / 2 = d / 2 := by
          have hodd : d % 2 = 1 := by
            rcases Nat.even_or_odd d with h | ⟨t, rfl⟩
            · exact absurd h hev
            · omega
          omega
        rwa [heq_div] at hbij
    linarith
  -- Now prove `∑ j ∈ Icc 1 (d / 2), term j ≤ 2 * term 1` via `geom_sum_le`
  have hgeom : ∑ j ∈ Finset.Icc 1 (d / 2), term j ≤ 2 * term 1 := by
    refine geom_sum_le term (d / 2) fun j hj1 hjl => ?_
    dsimp only [term]
    set s := d - 2 * j
    have hs : 2 ≤ s := by omega
    -- Multiply by `(j + 1)`
    suffices hmul : (j + 1) * (2 * (d.choose (j + 1) * ((d - 2 * (j + 1)) * m).factorial)) ≤
        (j + 1) * (d.choose j * ((d - 2 * j) * m).factorial) from
      Nat.le_of_mul_le_mul_left hmul (by omega)
    have hch : (j + 1) * d.choose (j + 1) = (d - j) * d.choose j := by
      have := Nat.choose_succ_right_eq d j; linarith
    have hfac_drop : 12 * s * ((d - 2 * (j + 1)) * m).factorial ≤ ((d - 2 * j) * m).factorial := by
      have hbig : (d - 2 * (j + 1)) * m + 4 ≤ (d - 2 * j) * m := by
        have : (d - 2 * j) * m = (d - 2 * (j + 1)) * m + 2 * m := by
          rw [← add_mul]; congr 1; omega
        omega
      set a := (d - 2 * j) * m
      have ha4 : 4 ≤ a := by nlinarith
      have h4 : a * (a - 1) * (a - 2) * (a - 3) * (a - 4).factorial = a.factorial := by
        calc a * (a - 1) * (a - 2) * (a - 3) * (a - 4).factorial
            = ((a - 4) + 4) * ((a - 4) + 3) * ((a - 4) + 2) * ((a - 4) + 1) * (a - 4).factorial := by
                rw [show (a - 4) + 4 = a by omega, show (a - 4) + 3 = a - 1 by omega,
                    show (a - 4) + 2 = a - 2 by omega, show (a - 4) + 1 = a - 3 by omega]
          _ = ((a - 4) + 4).factorial := by
                rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; ring
          _ = a.factorial := by congr 1; omega
      have hfac_le : ((d - 2 * (j + 1)) * m).factorial ≤ (a - 4).factorial :=
        Nat.factorial_le (by omega)
      have h12 : 12 * s ≤ a * (a - 1) * (a - 2) * (a - 3) := by
        have has : 2 * s ≤ a := by dsimp [a, s]; nlinarith
        have h3 : 6 ≤ (a - 1) * (a - 2) * (a - 3) := by
          have ha1 : 3 ≤ a - 1 := by omega
          have ha2 : 2 ≤ a - 2 := by omega
          have ha3 : 1 ≤ a - 3 := by omega
          exact Nat.mul_le_mul (Nat.mul_le_mul ha1 ha2) ha3
        nlinarith
      calc 12 * s * ((d - 2 * (j + 1)) * m).factorial
          ≤ (a * (a - 1) * (a - 2) * (a - 3)) * (a - 4).factorial := Nat.mul_le_mul h12 hfac_le
        _ = a.factorial := h4
    have hdj : 2 * (d - j) ≤ (j + 1) * (12 * s) := by
      have : d - j = s + j := by omega
      nlinarith
    calc (j + 1) * (2 * (d.choose (j + 1) * ((d - 2 * (j + 1)) * m).factorial))
        = (2 * ((j + 1) * d.choose (j + 1))) * ((d - 2 * (j + 1)) * m).factorial := by ring
      _ = (2 * (d - j)) * d.choose j * ((d - 2 * (j + 1)) * m).factorial := by rw [hch]; ring
      _ ≤ ((j + 1) * (12 * s)) * d.choose j * ((d - 2 * (j + 1)) * m).factorial :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdj)
      _ = (j + 1) * d.choose j * (12 * s * ((d - 2 * (j + 1)) * m).factorial) := by ring
      _ ≤ (j + 1) * d.choose j * ((d - 2 * j) * m).factorial := Nat.mul_le_mul_left _ hfac_drop
      _ = (j + 1) * (d.choose j * ((d - 2 * j) * m).factorial) := by ring
  have hterm1 : term 1 = d * ((d - 2) * m).factorial := by simp [term]
  have hgeom_z : ((∑ j ∈ Finset.Icc 1 (d / 2), term j : ℕ) : ℤ) ≤
      2 * (d : ℤ) * (((d - 2) * m).factorial : ℤ) := by
    have : ∑ j ∈ Finset.Icc 1 (d / 2), term j ≤ 2 * (d * ((d - 2) * m).factorial) := by
      rwa [hterm1] at hgeom
    have hcast : ((∑ j ∈ Finset.Icc 1 (d / 2), term j : ℕ) : ℤ) ≤
        ((2 * (d * ((d - 2) * m).factorial) : ℕ) : ℤ) := by exact_mod_cast this
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hcast
    linarith
  linarith

private lemma d9 {d m : ℕ} (hd : 3 ≤ d) (hm : 2 ≤ m) :
    2 * (d : ℤ) * (menage ((d - 2) * m) : ℤ) ≤ 2 * (F d m : ℤ) - 2 * (menage (d * m) : ℤ) := by
  have heq := d8 (by omega : 1 ≤ d) hm
  have hdiff : 2 * (F d m : ℤ) - 2 * (menage (d * m) : ℤ) =
      ∑ j ∈ Finset.Ioo 0 d, (d.choose j : ℤ) *
        (if 2 * j = d then 2 else (menage (m * (max j (d - j) - min j (d - j))) : ℤ)) := by
    linarith
  rw [hdiff]
  have h1mem : 1 ∈ Finset.Ioo 0 d := mem_Ioo.mpr ⟨by omega, by omega⟩
  have h2mem : d - 1 ∈ Finset.Ioo 0 d := mem_Ioo.mpr ⟨by omega, by omega⟩
  have hne : (1 : ℕ) ≠ d - 1 := by omega
  have hsub : ({1, d - 1} : Finset ℕ) ⊆ Finset.Ioo 0 d := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hnonneg : ∀ j ∈ Finset.Ioo 0 d,
      0 ≤ (d.choose j : ℤ) *
        (if 2 * j = d then 2 else (menage (m * (max j (d - j) - min j (d - j))) : ℤ)) := by
    intro j _
    split_ifs <;> positivity
  have hle := sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hnonneg j hj)
  rw [sum_pair hne] at hle
  have ht1 : (d.choose 1 : ℤ) *
      (if 2 * 1 = d then 2 else (menage (m * (max 1 (d - 1) - min 1 (d - 1))) : ℤ)) =
      (d : ℤ) * (menage ((d - 2) * m) : ℤ) := by
    rw [if_neg (by omega), Nat.choose_one_right]
    have : max 1 (d - 1) - min 1 (d - 1) = d - 2 := by omega
    rw [this, mul_comm m (d - 2)]
  have ht2 : (d.choose (d - 1) : ℤ) *
      (if 2 * (d - 1) = d then 2 else (menage (m * (max (d - 1) (d - (d - 1)) - min (d - 1) (d - (d - 1)))) : ℤ)) =
      (d : ℤ) * (menage ((d - 2) * m) : ℤ) := by
    rw [if_neg (by omega), Nat.choose_symm (by omega), show d - (d - 1) = 1 by omega, Nat.choose_one_right]
    have : max (d - 1) 1 - min (d - 1) 1 = d - 2 := by omega
    rw [this, mul_comm m (d - 2)]
  rw [ht1, ht2] at hle
  linarith

private lemma z0 {d m : ℕ} (hd : 2 ≤ d) (hev : Even d) (hm : 2 ≤ m) :
    menage (d * m) < F d m := by
  suffices h : 2 * (menage (d * m) : ℤ) < 2 * (F d m : ℤ) by omega
  rw [d8 (by omega) hm]
  have hmem : d / 2 ∈ Finset.Ioo 0 d := mem_Ioo.mpr ⟨by omega, by omega⟩
  have hnonneg : ∀ j ∈ Finset.Ioo 0 d,
      0 ≤ (d.choose j : ℤ) *
        (if 2 * j = d then 2 else (menage (m * (max j (d - j) - min j (d - j))) : ℤ)) := by
    intro j _; split_ifs <;> positivity
  have hpos : 0 < (d.choose (d / 2) : ℤ) *
      (if 2 * (d / 2) = d then 2 else (menage (m * (max (d / 2) (d - d / 2) - min (d / 2) (d - d / 2))) : ℤ)) := by
    rcases hev with ⟨t, rfl⟩
    rw [if_pos (by omega)]
    have hc : 0 < (t + t).choose ((t + t) / 2) := Nat.choose_pos (by omega)
    positivity
  have hsum_pos : 0 < ∑ j ∈ Finset.Ioo 0 d, (d.choose j : ℤ) *
      (if 2 * j = d then 2 else (menage (m * (max j (d - j) - min j (d - j))) : ℤ)) :=
    sum_pos' (fun j hj => hnonneg j hj) ⟨d / 2, hmem, hpos⟩
  linarith

private lemma w2 {n d₁ d₂ : ℕ} (hn6 : n ≠ 6)
    (hp_eq : d₂ = n / n.minFac) (hcomp : 2 ≤ n ∧ ¬ n.Prime)
    (hd₁_dvd : d₁ ∣ n) (hd₁_ge : 2 ≤ d₁) (hd₁_lt : d₁ < d₂) :
    F d₁ (n / d₁) < F d₂ (n / d₂) := by
  set p := n.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  have hpd₂ : d₂ * p = n := by rw [hp_eq, mul_comm]; exact Nat.mul_div_cancel' hp_dvd
  have hnd₂ : n / d₂ = p :=
    Nat.div_eq_of_eq_mul_right (by omega) hpd₂.symm
  rw [hnd₂]
  set m₁ := n / d₁
  have hd₁m₁ : d₁ * m₁ = n := Nat.mul_div_cancel' hd₁_dvd
  have hm₁_gt_p : p < m₁ := by nlinarith
  have hm₁_ge2 : 2 ≤ m₁ := by omega
  have hd₂_ge3 : 3 ≤ d₂ := by omega
  have hp2_le : p ^ 2 ≤ n := by
    have h1 := Nat.minFac_sq_le_self (by omega) hcomp.2
    simpa only [sq] using h1
  by_cases hbig : 2 * p + 7 ≤ n
  · -- Universal factorial dominance: `n - 2 * p ≥ 7`
    have hrem_ge7 : 7 ≤ (d₂ - 2) * p := by
      have : (d₂ - 2) * p = n - 2 * p := by
        rw [Nat.sub_mul, hpd₂]
      omega
    have hrem_le : (d₁ - 2) * m₁ + 2 ≤ (d₂ - 2) * p := by
      have h1 : (d₁ - 2) * m₁ = n - 2 * m₁ := by rw [Nat.sub_mul, hd₁m₁]
      have h2 : (d₂ - 2) * p = n - 2 * p := by rw [Nat.sub_mul, hpd₂]
      omega
    have hup := w3 hd₁_ge hm₁_ge2
    have hlo := d9 hd₂_ge3 hp_ge2
    rw [hd₁m₁] at hup
    rw [hpd₂] at hlo
    have hmen := z1 (k := (d₂ - 2) * p) (by omega)
    have hfac_gap : 42 * ((d₁ - 2) * m₁).factorial ≤ ((d₂ - 2) * p).factorial := by
      set k := (d₂ - 2) * p
      have hk7 : 7 ≤ k := hrem_ge7
      have hstep : k.factorial = k * (k - 1) * (k - 2).factorial := by
        calc k.factorial = ((k - 2) + 2).factorial := by congr 1; omega
          _ = ((k - 2) + 2) * ((k - 2) + 1) * (k - 2).factorial := by
              rw [Nat.factorial_succ, Nat.factorial_succ]; ring
          _ = k * (k - 1) * (k - 2).factorial := by
              rw [show (k - 2) + 2 = k by omega, show (k - 2) + 1 = k - 1 by omega]
      have h42 : 42 ≤ k * (k - 1) := by
        have hk1 : 6 ≤ k - 1 := by omega
        exact Nat.mul_le_mul hk7 hk1
      have hle2 : ((d₁ - 2) * m₁).factorial ≤ (k - 2).factorial := Nat.factorial_le (by omega)
      calc 42 * ((d₁ - 2) * m₁).factorial
          ≤ (k * (k - 1)) * (k - 2).factorial := Nat.mul_le_mul h42 hle2
        _ = k.factorial := hstep.symm
    have hstrict : 80 * (d₁ : ℤ) * (((d₁ - 2) * m₁).factorial : ℤ) <
        2 * (d₂ : ℤ) * (((d₂ - 2) * p).factorial : ℤ) := by
      have hnat : 80 * d₁ * ((d₁ - 2) * m₁).factorial < 2 * d₂ * ((d₂ - 2) * p).factorial := by
        have hpos : 0 < ((d₁ - 2) * m₁).factorial := Nat.factorial_pos _
        calc 80 * d₁ * ((d₁ - 2) * m₁).factorial
            < 84 * d₂ * ((d₁ - 2) * m₁).factorial := by nlinarith
          _ = 2 * d₂ * (42 * ((d₁ - 2) * m₁).factorial) := by ring
          _ ≤ 2 * d₂ * ((d₂ - 2) * p).factorial := Nat.mul_le_mul_left _ hfac_gap
      exact_mod_cast hnat
    have hmen_z : (((d₂ - 2) * p).factorial : ℤ) ≤ 20 * (menage ((d₂ - 2) * p) : ℤ) := by
      exact_mod_cast hmen
    have h20 : 20 * (2 * (F d₁ m₁ : ℤ) - 2 * (menage n : ℤ)) <
        20 * (2 * (F d₂ p : ℤ) - 2 * (menage n : ℤ)) := by
      have h1 : 20 * (2 * (F d₁ m₁ : ℤ) - 2 * (menage n : ℤ)) ≤
          80 * (d₁ : ℤ) * (((d₁ - 2) * m₁).factorial : ℤ) := by linarith
      have h2 : 2 * (d₂ : ℤ) * (((d₂ - 2) * p).factorial : ℤ) ≤
          20 * (2 * (d₂ : ℤ) * (menage ((d₂ - 2) * p) : ℤ)) := by nlinarith
      linarith
    omega
  · -- Small cases: `p^2 ≤ n < 2 * p + 7` forces `p ≤ 3`, so `n ∈ {8, 10}`
    have hp_le3 : p ≤ 3 := by nlinarith
    have hcases : (n = 8 ∧ d₁ = 2 ∧ d₂ = 4 ∧ p = 2 ∧ m₁ = 4) ∨
        (n = 10 ∧ d₁ = 2 ∧ d₂ = 5 ∧ p = 2 ∧ m₁ = 5) := by
      interval_cases hp_val : p
      · have hn_lt : n < 11 := by omega
        have hn_even : 2 ∣ n := hp_dvd
        have hne : n ≠ 2 ∧ n ≠ 4 ∧ n ≠ 6 := by
          refine ⟨by omega, ?_, hn6⟩
          intro h4; rw [h4] at hpd₂; omega
        have hn810 : n = 8 ∨ n = 10 := by omega
        rcases hn810 with rfl | rfl
        · left
          have hd2 : d₂ = 4 := by omega
          have hd1 : d₁ = 2 := by
            have : d₁ < 4 := by omega
            interval_cases d₁
            · rfl
            · norm_num at hd₁_dvd
          have hm4 : m₁ = 4 := by rw [hd1] at hd₁m₁; omega
          exact ⟨rfl, hd1, hd2, rfl, hm4⟩
        · right
          have hd2 : d₂ = 5 := by omega
          have hd1 : d₁ = 2 := by
            have : d₁ < 5 := by omega
            interval_cases d₁
            · rfl
            · norm_num at hd₁_dvd
            · norm_num at hd₁_dvd
          have hm5 : m₁ = 5 := by rw [hd1] at hd₁m₁; omega
          exact ⟨rfl, hd1, hd2, rfl, hm5⟩
      · have hn_lt : n < 13 := by omega
        have hn9 : n = 9 := by
          have h3 : 3 ∣ n := hp_dvd
          have hnot2 : ¬ 2 ∣ n := by
            intro h2
            have hle := Nat.minFac_le_of_dvd (by decide) h2
            omega
          omega
        rw [hn9] at hpd₂ hd₁_dvd
        have hd2 : d₂ = 3 := by omega
        have hd1 : d₁ = 2 := by omega
        rw [hd1] at hd₁_dvd; norm_num at hd₁_dvd
    rcases hcases with ⟨rfl, rfl, rfl, hp2, hm4⟩ | ⟨rfl, rfl, rfl, hp2, hm5⟩
    · -- `n = 8`: `F 2 4 = menage 8 + 2`, `F 4 2 = menage 8 + 14`
      rw [hp2, hm4]
      have h1 := d8 (d := 2) (m := 4) (by decide) (by decide)
      have h2 := d8 (d := 4) (m := 2) (by decide) (by decide)
      have hI2 : Finset.Ioo 0 2 = {1} := by decide
      have hI4 : Finset.Ioo 0 4 = {1, 2, 3} := by decide
      rw [hI2, sum_singleton] at h1
      rw [hI4, sum_insert (by decide), sum_insert (by decide), sum_singleton] at h2
      have hm4eq : menage 4 = 2 := z4.2.2.1
      have h1' : 2 * (F 2 4 : ℤ) = 2 * (menage 8 : ℤ) + 4 := by
        rw [show (2 : ℕ).choose 1 = 2 by decide, show (2 * 4 : ℕ) = 8 by decide, if_pos (by decide)] at h1
        omega
      have h2' : 2 * (F 4 2 : ℤ) = 2 * (menage 8 : ℤ) + 28 := by
        have hc1 : (4 : ℕ).choose 1 = 4 := by decide
        have hc2 : (4 : ℕ).choose 2 = 6 := by decide
        have hc3 : (4 : ℕ).choose 3 = 4 := by decide
        have hi1 : (if (2 * 1 : ℕ) = 4 then (2 : ℤ) else (menage (2 * (max 1 (4 - 1) - min 1 (4 - 1))) : ℤ)) = 2 := by
          rw [if_neg (by decide), show 2 * (max 1 (4 - 1) - min 1 (4 - 1)) = 4 by decide, hm4eq]; rfl
        have hi2 : (if (2 * 2 : ℕ) = 4 then (2 : ℤ) else (menage (2 * (max 2 (4 - 2) - min 2 (4 - 2))) : ℤ)) = 2 := by
          rw [if_pos (by decide)]
        have hi3 : (if (2 * 3 : ℕ) = 4 then (2 : ℤ) else (menage (2 * (max 3 (4 - 3) - min 3 (4 - 3))) : ℤ)) = 2 := by
          rw [if_neg (by decide), show 2 * (max 3 (4 - 3) - min 3 (4 - 3)) = 4 by decide, hm4eq]; rfl
        rw [hc1, hc2, hc3, hi1, hi2, hi3, show (4 * 2 : ℕ) = 8 by decide] at h2
        omega
      omega
    · -- `n = 10`: `F 2 5 = menage 10 + 2`, `F 5 2 ≥ menage 10 + 5 * menage 6`
      rw [hp2, hm5]
      have h1 := d8 (d := 2) (m := 5) (by decide) (by decide)
      have h2 := d9 (d := 5) (m := 2) (by decide) (by decide)
      have hI2 : Finset.Ioo 0 2 = {1} := by decide
      rw [hI2, sum_singleton] at h1
      have hm6eq : menage 6 = 80 := z4.2.2.2.2
      have h1' : 2 * (F 2 5 : ℤ) = 2 * (menage 10 : ℤ) + 4 := by
        rw [show (2 : ℕ).choose 1 = 2 by decide, show (2 * 5 : ℕ) = 10 by decide, if_pos (by decide)] at h1
        omega
      have h2' : 800 ≤ 2 * (F 5 2 : ℤ) - 2 * (menage 10 : ℤ) := by
        rw [show (5 - 2) * 2 = 6 by decide, show (5 * 2 : ℕ) = 10 by decide, hm6eq] at h2
        omega
      omega

/-! ## Step 7: Proof of `main` -/

private theorem main_proof :
    (∀ n : ℕ, 2 ≤ n → (a n = menage n ↔ n.Prime)) ∧
      (∀ n : ℕ, 2 ≤ n → n ≠ 6 → a n = T n (n / n.minFac)) := by
  have ha_ge : ∀ n k : ℕ, 1 ≤ k → k < n → T n k ≤ a n := by
    intro n k hk1 hkn
    exact le_sup (f := fun k => T n k) (mem_Ico.mpr ⟨hk1, hkn⟩)
  constructor
  · intro n hn
    constructor
    · intro hEq
      by_contra hnp
      set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpd : p ∣ n := Nat.minFac_dvd n
      have hplt : p < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun h => hnp (h ▸ hp))
      set d := n / p
      have hdp : d * p = n := by rw [mul_comm]; exact Nat.mul_div_cancel' hpd
      have hd_ge2 : 2 ≤ d := by nlinarith [hp.two_le]
      have hstrict : menage n < a n := by
        by_cases hn6 : n = 6
        · subst hn6
          have h2le : T 6 2 ≤ a 6 := ha_ge 6 2 (by decide) (by decide)
          have hT2 : T 6 2 = F 2 3 := by rw [q1 (by decide)]; rfl
          have hgt : menage 6 < F 2 3 := by
            have := z0 (d := 2) (m := 3) (by decide) (by decide) (by decide)
            simpa using this
          omega
        · have hdlt : d < n := by nlinarith [hp.two_le]
          have hdle : T n d ≤ a n := ha_ge n d (by omega) hdlt
          have hTd : T n d = F d p := by
            rw [q1 hn, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hpd)]
            have : n / d = p := Nat.div_eq_of_eq_mul_right (by omega) hdp.symm
            rw [this]
          have hgt : menage n < F d p := by
            by_cases hev : Even d
            · simpa [hdp] using z0 hd_ge2 hev hp.two_le
            · have hd3 : 3 ≤ d := by
                rcases Nat.even_or_odd d with h | ⟨t, ht⟩
                · exact absurd h hev
                · omega
              have hrem3 : 3 ≤ (d - 2) * p := by
                have hp2 := hp.two_le
                by_cases hdp2 : p = 2
                · rw [hdp2] at hdp ⊢
                  have hd5 : 5 ≤ d := by
                    have hne3 : d ≠ 3 := by intro h3; rw [h3] at hdp; exact hn6 hdp.symm
                    rcases Nat.even_or_odd d with h | ⟨t, ht⟩
                    · exact absurd h hev
                    · omega
                  omega
                · have hp3 : 3 ≤ p := by omega
                  have hd1 : 1 ≤ d - 2 := by omega
                  nlinarith
              have hlo := d9 hd3 hp.two_le
              rw [hdp] at hlo
              have hmp := w1 hrem3
              have hpos : (0 : ℤ) < 2 * (d : ℤ) * (menage ((d - 2) * p) : ℤ) := by positivity
              omega
          omega
      omega
    · intro hp
      apply le_antisymm
      · unfold a
        rw [Finset.sup_le_iff]
        intro k hk
        rw [mem_Ico] at hk
        rw [q1 hn, z7 hn]
        have hcop : Nat.Coprime n k := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk.1 hk.2)
        rw [hcop.gcd_eq_one, Nat.div_one]
      · exact ha_ge n 1 le_rfl (by omega)
  · intro n hn hn6
    by_cases hp : n.Prime
    · have hmin : n.minFac = n := hp.minFac_eq
      rw [hmin, Nat.div_self (by omega)]
      have h1 : a n = menage n := by
        apply le_antisymm
        · unfold a; rw [Finset.sup_le_iff]; intro k hk
          rw [mem_Ico] at hk
          rw [q1 hn, z7 hn]
          have hcop : Nat.Coprime n k := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk.1 hk.2)
          rw [hcop.gcd_eq_one, Nat.div_one]
        · exact ha_ge n 1 le_rfl (by omega)
      exact h1
    · set p := n.minFac
      have hp_prime : p.Prime := Nat.minFac_prime (by omega)
      have hpd : p ∣ n := Nat.minFac_dvd n
      set d₂ := n / p
      have hdp : d₂ * p = n := by rw [mul_comm]; exact Nat.mul_div_cancel' hpd
      have hd₂_ge2 : 2 ≤ d₂ := by
        have hlt : p < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun h => hp (h ▸ hp_prime))
        nlinarith
      have hd₂_lt : d₂ < n := by nlinarith [hp_prime.two_le]
      have hnd₂ : n / d₂ = p := Nat.div_eq_of_eq_mul_right (by omega) hdp.symm
      have hTd₂ : T n d₂ = F d₂ p := by
        rw [q1 hn, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hpd), hnd₂]
      apply le_antisymm
      · unfold a
        rw [Finset.sup_le_iff]
        intro k hk
        rw [mem_Ico] at hk
        set d₁ := Nat.gcd n k
        have hd₁_dvd : d₁ ∣ n := Nat.gcd_dvd_left n k
        have hd₁_pos : 0 < d₁ := Nat.gcd_pos_of_pos_left k (by omega)
        have hd₁_le_k : d₁ ≤ k := Nat.le_of_dvd hk.1 (Nat.gcd_dvd_right n k)
        have hd₁_lt_n : d₁ < n := lt_of_le_of_lt hd₁_le_k hk.2
        have hd₁_le_d₂ : d₁ ≤ d₂ := by
          have hm₁ : 2 ≤ n / d₁ := by
            have := Nat.mul_div_cancel' hd₁_dvd
            nlinarith
          have hp_le_m₁ : p ≤ n / d₁ := Nat.minFac_le_of_dvd hm₁ (Nat.div_dvd_of_dvd hd₁_dvd)
          have h1 := Nat.mul_div_cancel' hd₁_dvd
          nlinarith
        rw [q1 hn, hTd₂]
        change F d₁ (n / d₁) ≤ F d₂ p
        by_cases h1 : d₁ = 1
        · rw [h1, Nat.div_one, ← z7 hn]
          by_cases hev : Even d₂
          · exact le_of_lt (by simpa [hdp] using z0 hd₂_ge2 hev hp_prime.two_le)
          · have hd3 : 3 ≤ d₂ := by
              rcases Nat.even_or_odd d₂ with h | ⟨t, ht⟩
              · exact absurd h hev
              · omega
            have hrem3 : 3 ≤ (d₂ - 2) * p := by
              have hp2 := hp_prime.two_le
              by_cases hdp2 : p = 2
              · rw [hdp2] at hdp ⊢
                have hd5 : 5 ≤ d₂ := by
                  have hne3 : d₂ ≠ 3 := by intro h3; rw [h3] at hdp; exact hn6 hdp.symm
                  rcases Nat.even_or_odd d₂ with h | ⟨t, ht⟩
                  · exact absurd h hev
                  · omega
                omega
              · have hd1 : 1 ≤ d₂ - 2 := by omega
                have hp3 : 3 ≤ p := by omega
                nlinarith
            have hlo := d9 hd3 hp_prime.two_le
            rw [hdp] at hlo
            have hmp := w1 hrem3
            have hpos : (0 : ℤ) < 2 * (d₂ : ℤ) * (menage ((d₂ - 2) * p) : ℤ) := by positivity
            omega
        · by_cases heq : d₁ = d₂
          · rw [heq, hnd₂]
          · have hd1_lt_d2 : d₁ < d₂ := by omega
            have hlt := w2 hn6 (d₂ := d₂) rfl ⟨hn, hp⟩ hd₁_dvd (by omega) hd1_lt_d2
            rw [hnd₂] at hlt
            exact le_of_lt hlt
      · exact ha_ge n d₂ (by omega) hd₂_lt

end OMA.S_oeis_a354409

theorem OMA.solution : type_of% @OMA.S_oeis_a354409.main :=
  OMA.S_oeis_a354409.main_proof
