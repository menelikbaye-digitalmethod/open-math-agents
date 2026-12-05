import OMAReductions.R_opg_even_vs_odd_latin_squares_R1

/-!
# Alon-Tarsi conjecture for order p - 1 (Glynn 2010)

Proves hypothesis `H2` of reduction `opg-even-vs-odd-latin-squares.R1`:
for every odd prime `p = m + 2`, the counts of even and odd reduced Latin squares of order `p - 1`
differ.

Proof outline:
1. Relate the product of symbol-permutation signs of a Latin square `L` of order `n` to `sign L`
   via fiberwise permutations on `Fin n × Fin n`.
2. Evaluate `S = ∑ A : Matrix (Fin n) (Fin n) (ZMod p), (∏ i, ∏ j, A i j ^ (p - 2)) * A.det ^ n`
   for `n = p - 1` in two ways:
   - Expanding `A.det ^ n` as a sum over `n`-tuples of permutations kills all terms except Latin
     squares, giving `S = (-1)^(n*n) * ∑ L, ∏ s, sign (symPerm L s)`.
   - Rewriting `(-1)^n * A.det ^ n = ∑ y, ∏ j, (∑ i, A i j * y i)^n` via Fermat's little theorem
     and factoring over columns evaluates `(-1)^n * S = (-1)^n ≠ 0` using Wilson's theorem.
3. Equality of even and odd reduced Latin square counts forces `∑ L, sign L = 0` in `ZMod p`,
   contradicting `(-1)^n ≠ 0`.
-/

-- Step opg-even-vs-odd-latin-squares.R1.H2: hypothesis H2 of reduction opg-even-vs-odd-latin-squares.R1
-- Credit: @PrimordialAA

namespace OMA.LatinH2

open OMA.S_opg_even_vs_odd_latin_squares OMA.R_opg_even_vs_odd_latin_squares_R1
open Equiv Finset Matrix
open scoped BigOperators

private noncomputable instance ftLS (n : ℕ) : Fintype (LatinSquare n) := by
  classical unfold LatinSquare; infer_instance

section Signs

variable {n : ℕ}

private def sRow (a : Fin n) (σ : Perm (Fin n)) : Perm (Fin n × Fin n) where
  toFun p := if p.1 = a then (p.1, σ p.2) else p
  invFun p := if p.1 = a then (p.1, σ.symm p.2) else p
  left_inv := fun ⟨i, _⟩ => by by_cases h : i = a <;> simp [h]
  right_inv := fun ⟨i, _⟩ => by by_cases h : i = a <;> simp [h]

private lemma sign_sRow (a : Fin n) (σ : Perm (Fin n)) : Perm.sign (sRow a σ) = Perm.sign σ := by
  let e : Fin n ≃ {p : Fin n × Fin n // p.1 = a} :=
    ⟨fun j => ⟨(a, j), rfl⟩, fun p => p.1.2, fun _ => rfl, fun ⟨⟨_, _⟩, h⟩ => by subst h; rfl⟩
  have hEq : sRow a σ = Perm.ofSubtype (e.permCongr σ) := by
    apply Equiv.ext; rintro ⟨i, j⟩
    by_cases h : i = a
    · subst h; change (if (i, j).1 = i then ((i, j).1, σ (i, j).2) else (i, j)) = _
      rw [if_pos rfl, Perm.ofSubtype_apply_of_mem (e.permCongr σ) (show (i, j).1 = i from rfl)]; rfl
    · change (if (i, j).1 = a then ((i, j).1, σ (i, j).2) else (i, j)) = _
      rw [if_neg h, Perm.ofSubtype_apply_of_not_mem (e.permCongr σ) h]
  rw [hEq, Perm.sign_ofSubtype, Perm.sign_permCongr]

private def rFib (s : Finset (Fin n)) (f : Fin n → Perm (Fin n)) : Perm (Fin n × Fin n) where
  toFun p := if p.1 ∈ s then (p.1, f p.1 p.2) else p
  invFun p := if p.1 ∈ s then (p.1, (f p.1).symm p.2) else p
  left_inv := fun ⟨i, _⟩ => by by_cases h : i ∈ s <;> simp [h]
  right_inv := fun ⟨i, _⟩ => by by_cases h : i ∈ s <;> simp [h]

private lemma sign_rFib (s : Finset (Fin n)) (f : Fin n → Perm (Fin n)) :
    Perm.sign (rFib s f) = ∏ i ∈ s, Perm.sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show rFib (∅ : Finset (Fin n)) f = 1 from Equiv.ext fun ⟨_, _⟩ => by simp [rFib], map_one, prod_empty]
  | @insert a s ha ih =>
    have hm : rFib (insert a s) f = sRow a (f a) * rFib s f := by
      apply Equiv.ext; rintro ⟨i, j⟩
      by_cases hia : i = a
      · subst hia; simp [rFib, sRow, ha]
      · by_cases his : i ∈ s <;> simp [rFib, sRow, hia, his]
    rw [hm, map_mul, sign_sRow, ih, prod_insert ha]

private def cFib (g : Fin n → Perm (Fin n)) : Perm (Fin n × Fin n) where
  toFun p := (g p.2 p.1, p.2)
  invFun p := ((g p.2).symm p.1, p.2)
  left_inv := fun ⟨_, _⟩ => by simp
  right_inv := fun ⟨_, _⟩ => by simp

private lemma sign_cFib (g : Fin n → Perm (Fin n)) : Perm.sign (cFib g) = ∏ j, Perm.sign (g j) := by
  rw [show cFib g = (prodComm (Fin n) (Fin n)).permCongr (rFib univ g) from
    Equiv.ext fun ⟨_, _⟩ => by simp [cFib, rFib], Perm.sign_permCongr, sign_rFib]

private noncomputable def rP (L : LatinSquare n) (i : Fin n) : Perm (Fin n) := ofBijective _ (L.2.1 i)
private noncomputable def cP (L : LatinSquare n) (j : Fin n) : Perm (Fin n) := ofBijective _ (L.2.2 j)

private noncomputable def sP (L : LatinSquare n) (s : Fin n) : Perm (Fin n) :=
  ofBijective (fun i => (rP L i).symm s) ((Finite.injective_iff_bijective).mp fun a b h => by
    have h1 := (rP L a).apply_symm_apply s; rw [h] at h1
    exact (L.2.2 ((rP L b).symm s)).1 (h1.trans ((rP L b).apply_symm_apply s).symm))

private lemma sP_spec (L : LatinSquare n) (s i : Fin n) : L.val i (sP L s i) = s :=
  (rP L i).apply_symm_apply s

private lemma prod_sign_sP (L : LatinSquare n) :
    (∏ s, Perm.sign (sP L s)) = Perm.sign (prodComm (Fin n) (Fin n)) * sign L := by
  have hp : cFib (sP L) = prodComm (Fin n) (Fin n) * cFib (cP L) * (rFib univ (rP L))⁻¹ := by
    apply Equiv.ext; rintro ⟨i, s⟩; apply Prod.ext
    · change sP L s i = (cFib (cP L) ((rFib univ (rP L)).symm (i, s))).2; simp [cFib, rFib, sP]
    · change s = (cFib (cP L) ((rFib univ (rP L)).symm (i, s))).1
      simp only [cFib, rFib, Equiv.coe_fn_symm_mk, mem_univ, ↓reduceIte, Equiv.coe_fn_mk]
      exact ((rP L i).apply_symm_apply s).symm
  have hs := congrArg Perm.sign hp
  rw [sign_cFib, map_mul, map_mul, map_inv, sign_cFib, sign_rFib, Int.units_inv_eq_self] at hs
  rw [hs, sign, mul_assoc, mul_comm (∏ j, Perm.sign (cP L j))]
  rfl

private noncomputable def invL (n : ℕ)
    (τ : {τ : Fin n → Perm (Fin n) // ∀ i, Function.Bijective (fun s => τ s i)}) : LatinSquare n :=
  ⟨fun i j => (ofBijective _ (τ.2 i)).symm j, fun i => (ofBijective _ (τ.2 i)).symm.bijective,
   fun j => (Finite.injective_iff_bijective).mp fun a b h => by
     dsimp only at h; set s := (ofBijective _ (τ.2 b)).symm j
     have h1 : τ.1 s a = j := by rw [← h]; exact (ofBijective _ (τ.2 a)).apply_symm_apply j
     exact (τ.1 s).injective (h1.trans ((ofBijective _ (τ.2 b)).apply_symm_apply j).symm)⟩

private noncomputable def lsEquiv (n : ℕ) :
    LatinSquare n ≃ {τ : Fin n → Perm (Fin n) // ∀ i, Function.Bijective (fun s => τ s i)} where
  toFun L := ⟨sP L, fun i => (Finite.injective_iff_bijective).mp fun a b h => by
    have h1 := sP_spec L a i; rw [h] at h1; exact h1.symm.trans (sP_spec L b i)⟩
  invFun := invL n
  left_inv L := by
    apply Subtype.ext; funext i j
    change (ofBijective (fun s => sP L s i) _).symm j = L.val i j
    apply (ofBijective (fun s => sP L s i) _).injective; rw [apply_symm_apply]
    change j = sP L (L.val i j) i; exact ((L.2.1 i).1 (sP_spec L (L.val i j) i)).symm
  right_inv τ := by
    apply Subtype.ext; funext s; apply Equiv.ext; intro i
    change sP (invL n τ) s i = τ.1 s i
    exact ((invL n τ).2.1 i).1 ((sP_spec (invL n τ) s i).trans
      ((ofBijective _ (τ.2 i)).symm_apply_apply s).symm)

end Signs

section ModP

variable {p : ℕ} [Fact p.Prime]

private lemma sum_pow_pred : ∑ t : ZMod p, t ^ (p - 1) = (-1 : ZMod p) := by
  classical
  have hp := (Fact.out : p.Prime).one_le; have hp2 := (Fact.out : p.Prime).two_le
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p)), zero_pow (by omega), zero_add,
    sum_congr rfl fun t ht => ZMod.pow_card_sub_one_eq_one (mem_erase.mp ht).1,
    sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card p, nsmul_eq_mul, mul_one,
    Nat.cast_sub hp, Nat.cast_one, ZMod.natCast_self, zero_sub]

private lemma sum_pow_shift_ne_zero {k : ℕ} (hp3 : 3 ≤ p)
    (h : ∑ t : ZMod p, t ^ (k + (p - 2)) ≠ 0) : 1 ≤ k := by
  classical
  have hdvd : (p - 1) ∣ (k + (p - 2)) := by
    by_contra hnd
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    have hne : (g : ZMod p) ^ (k + (p - 2)) ≠ 1 := fun he =>
      hnd (hord ▸ orderOf_dvd_iff_pow_eq_one.mpr (Units.ext (by simpa using he)))
    have hm : (g : ZMod p) ^ (k + (p - 2)) * ∑ t : ZMod p, t ^ (k + (p - 2)) =
        ∑ t : ZMod p, t ^ (k + (p - 2)) := by
      rw [mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) g.ne_zero) _ _ fun t => by simp [mul_pow]
    have h0 : ((g : ZMod p) ^ (k + (p - 2)) - 1) * ∑ t : ZMod p, t ^ (k + (p - 2)) = 0 := by
      rw [sub_mul, one_mul, hm, sub_self]
    exact h ((mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne))
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma prod_sum_pow_shift {ι : Type*} [Fintype ι] (hp3 : 3 ≤ p) (c : ι → ℕ)
    (hsum : ∑ x : ι, c x = Fintype.card ι) :
    (∏ x : ι, ∑ t : ZMod p, t ^ (c x + (p - 2))) =
      if (∀ x, c x = 1) then (-1 : ZMod p) ^ Fintype.card ι else 0 := by
  classical
  by_cases hall : ∀ x, c x = 1
  · rw [if_pos hall]
    have hf : ∀ x : ι, ∑ t : ZMod p, t ^ (c x + (p - 2)) = (-1 : ZMod p) := fun x => by
      rw [hall x, show 1 + (p - 2) = p - 1 by omega]; exact sum_pow_pred
    rw [prod_congr rfl fun x _ => hf x, prod_const, card_univ]
  · rw [if_neg hall]
    by_contra hne
    have hge : ∀ x, 1 ≤ c x := fun x => sum_pow_shift_ne_zero hp3 (prod_ne_zero_iff.mp hne x (mem_univ x))
    apply hall; intro x; by_contra hx
    have hgt : Fintype.card ι < ∑ y : ι, c y := by
      calc Fintype.card ι = ∑ _y : ι, 1 := by simp
        _ < ∑ y : ι, c y := sum_lt_sum (fun y _ => hge y) ⟨x, mem_univ x, by have := hge x; omega⟩
    omega

private lemma sum_det_way1 (hp3 : 3 ≤ p) :
    ∑ A : Matrix (Fin (p - 1)) (Fin (p - 1)) (ZMod p), (∏ i, ∏ j, A i j ^ (p - 2)) * A.det ^ (p - 1) =
      (-1 : ZMod p) ^ ((p - 1) * (p - 1)) *
        ∑ L : LatinSquare (p - 1), ∏ s : Fin (p - 1), ((Perm.sign (sP L s) : ℤ) : ZMod p) := by
  classical
  set n := p - 1
  have hdet : ∀ A : Matrix (Fin n) (Fin n) (ZMod p),
      A.det ^ n = ∑ τ : Fin n → Perm (Fin n),
        (∏ s, ((Perm.sign (τ s) : ℤ) : ZMod p)) * ∏ s, ∏ i, A i (τ s i) := fun A => by
    have hd : A.det = ∑ σ : Perm (Fin n), ((Perm.sign σ : ℤ) : ZMod p) * ∏ i, A i (σ i) := by
      rw [← det_transpose, det_apply]; refine sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]; rfl
    rw [show A.det ^ n = ∏ _s : Fin n, A.det by rw [prod_const, card_univ, Fintype.card_fin],
      hd, Fintype.prod_sum]
    exact sum_congr rfl fun τ _ => prod_mul_distrib
  simp_rw [hdet, mul_sum]; rw [sum_comm]
  have hterm : ∀ τ : Fin n → Perm (Fin n),
      (∑ A : Matrix (Fin n) (Fin n) (ZMod p),
        (∏ i, ∏ j, A i j ^ (p - 2)) * ((∏ s, ((Perm.sign (τ s) : ℤ) : ZMod p)) * ∏ s, ∏ i, A i (τ s i))) =
      if (∀ i, Function.Bijective fun s => τ s i) then
        (-1 : ZMod p) ^ (n * n) * ∏ s, ((Perm.sign (τ s) : ℤ) : ZMod p) else 0 := by
    intro τ
    let c (x : Fin n × Fin n) : ℕ := (univ.filter fun s : Fin n => τ s x.1 = x.2).card
    have hprodA : ∀ A : Matrix (Fin n) (Fin n) (ZMod p),
        (∏ i, ∏ j, A i j ^ (p - 2)) * ∏ s, ∏ i, A i (τ s i) =
          ∏ x : Fin n × Fin n, A x.1 x.2 ^ (c x + (p - 2)) := fun A => by
      have h1 : (∏ s : Fin n, ∏ i : Fin n, A i (τ s i)) = ∏ x : Fin n × Fin n, A x.1 x.2 ^ c x := by
        rw [prod_comm, Fintype.prod_prod_type]
        refine prod_congr rfl fun i _ => ?_
        rw [← prod_fiberwise_of_maps_to (g := fun s : Fin n => τ s i) (fun _ _ => mem_univ _)]
        refine prod_congr rfl fun j _ => ?_
        rw [prod_congr rfl fun s hs => by rw [(mem_filter.mp hs).2], prod_const]
      have h2 : (∏ i : Fin n, ∏ j : Fin n, A i j ^ (p - 2)) =
          ∏ x : Fin n × Fin n, A x.1 x.2 ^ (p - 2) :=
        (Fintype.prod_prod_type (fun x : Fin n × Fin n => A x.1 x.2 ^ (p - 2))).symm
      rw [h1, h2, ← prod_mul_distrib]
      exact prod_congr rfl fun x _ => by rw [mul_comm, ← pow_add]
    have hlhs : (∑ A : Matrix (Fin n) (Fin n) (ZMod p),
        (∏ i, ∏ j, A i j ^ (p - 2)) * ((∏ s, ((Perm.sign (τ s) : ℤ) : ZMod p)) * ∏ s, ∏ i, A i (τ s i))) =
        (∏ s, ((Perm.sign (τ s) : ℤ) : ZMod p)) *
          ∏ x : Fin n × Fin n, ∑ t : ZMod p, t ^ (c x + (p - 2)) := by
      calc _ = ∑ A : Matrix (Fin n) (Fin n) (ZMod p),
            (∏ s, ((Perm.sign (τ s) : ℤ) : ZMod p)) * ∏ x : Fin n × Fin n, A x.1 x.2 ^ (c x + (p - 2)) :=
          sum_congr rfl fun A _ => by rw [mul_left_comm, hprodA A]
        _ = (∏ s, ((Perm.sign (τ s) : ℤ) : ZMod p)) *
            ∑ f : Fin n × Fin n → ZMod p, ∏ x, f x ^ (c x + (p - 2)) := by
          rw [← mul_sum]; congr 1
          exact Fintype.sum_equiv (Equiv.curry (Fin n) (Fin n) (ZMod p)).symm _ _ fun _ => rfl
        _ = _ := by rw [Fintype.prod_sum (fun x t => t ^ (c x + (p - 2)))]
    rw [hlhs]
    have hsumc : ∑ x : Fin n × Fin n, c x = Fintype.card (Fin n × Fin n) := by
      rw [Fintype.sum_prod_type]
      have hrow : ∀ i : Fin n, ∑ j : Fin n, c (i, j) = n := fun i => by
        simpa [c] using (card_eq_sum_card_fiberwise (f := fun s : Fin n => τ s i) (s := univ) (t := univ)
          (fun _ _ => mem_univ _)).symm
      simp [hrow]
    rw [prod_sum_pow_shift hp3 c hsumc, Fintype.card_prod, Fintype.card_fin]
    have hiff : (∀ x : Fin n × Fin n, c x = 1) ↔ (∀ i, Function.Bijective fun s => τ s i) := by
      constructor
      · intro hc i; rw [← Finite.surjective_iff_bijective]; intro j
        have hpos : 0 < (univ.filter fun s => τ s i = j).card := by
          change 0 < c (i, j); rw [hc (i, j)]; omega
        obtain ⟨s, hs⟩ := card_pos.mp hpos; exact ⟨s, (mem_filter.mp hs).2⟩
      · rintro hb ⟨i, j⟩; obtain ⟨s₀, hs₀⟩ := (hb i).2 j
        have heq : univ.filter (fun s => τ s i = j) = {s₀} := by
          ext s; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          exact ⟨fun h => (hb i).1 (h.trans hs₀.symm), fun h => h ▸ hs₀⟩
        simp [c, heq]
    by_cases h : ∀ i, Function.Bijective fun s => τ s i
    · rw [if_pos (hiff.mpr h), if_pos h, mul_comm]
    · rw [if_neg (mt hiff.mp h), if_neg h, mul_zero]
  rw [sum_congr rfl fun τ _ => hterm τ, ← sum_filter]
  refine sum_bij'
    (fun τ hτ => (lsEquiv n).symm ⟨τ, (mem_filter.mp hτ).2⟩)
    (fun L _ => (lsEquiv n L).1) (fun _ _ => mem_univ _)
    (fun L _ => mem_filter.mpr ⟨mem_univ _, (lsEquiv n L).2⟩)
    (fun _ _ => by rw [apply_symm_apply]) (fun L _ => symm_apply_apply (lsEquiv n) L)
    fun τ hτ => by
      have hEq : (lsEquiv n ((lsEquiv n).symm ⟨τ, (mem_filter.mp hτ).2⟩)).1 = τ := by rw [apply_symm_apply]
      change _ = (-1 : ZMod p) ^ (n * n) * ∏ s, ((Perm.sign ((lsEquiv n ((lsEquiv n).symm _)).1 s) : ℤ) : ZMod p)
      rw [hEq]

private lemma det_pow_eq_sum_y {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod p)) :
    (-1 : ZMod p) ^ m * A.det ^ (p - 1) =
      ∑ y : Fin m → ZMod p, ∏ j : Fin m, (∑ i : Fin m, A i j * y i) ^ (p - 1) := by
  classical
  have hp := (Fact.out : p.Prime).one_le; have hp2 := (Fact.out : p.Prime).two_le
  have hne0 : p - 1 ≠ 0 := by omega
  have hev : ∀ y : Fin m → ZMod p,
      (∏ j : Fin m, (∑ i : Fin m, A i j * y i) ^ (p - 1)) =
        if (∀ j, (Aᵀ.mulVec y) j ≠ 0) then (1 : ZMod p) else 0 := fun y => by
    have hmul : ∀ j, (∑ i, A i j * y i) = (Aᵀ.mulVec y) j := fun j => by simp [mulVec, dotProduct]
    simp_rw [hmul]
    by_cases h : ∀ j, (Aᵀ.mulVec y) j ≠ 0
    · rw [if_pos h]; exact prod_eq_one fun j _ => ZMod.pow_card_sub_one_eq_one (h j)
    · rw [if_neg h]; push Not at h; obtain ⟨j, hj⟩ := h
      exact prod_eq_zero (mem_univ j) (by rw [hj, zero_pow hne0])
  simp_rw [hev]
  by_cases hdet : A.det = 0
  · rw [hdet, zero_pow hne0, mul_zero]
    have hdetT : Aᵀ.det = 0 := by rw [det_transpose, hdet]
    obtain ⟨v₀, hvne, hvker⟩ := exists_mulVec_eq_zero_iff.mpr hdetT
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, v₀ i₀ ≠ 0 := by by_contra h; push Not at h; exact hvne (funext h)
    let e : (ZMod p × {w : Fin m → ZMod p // w i₀ = 0}) ≃ (Fin m → ZMod p) :=
      ⟨fun ⟨c, w⟩ => w.1 + c • v₀,
       fun y => (y i₀ * (v₀ i₀)⁻¹, ⟨y - (y i₀ * (v₀ i₀)⁻¹) • v₀, by simp [mul_assoc, inv_mul_cancel₀ hi₀]⟩),
       fun ⟨c, ⟨w, hw⟩⟩ => Prod.ext (by simp [hw, mul_assoc, mul_inv_cancel₀ hi₀])
         (Subtype.ext (by simp [hw, mul_assoc, mul_inv_cancel₀ hi₀])),
       fun y => by simp⟩
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type_right]
    refine (sum_eq_zero fun w _ => ?_).symm
    have hinv : ∀ c : ZMod p, Aᵀ.mulVec (w.1 + c • v₀) = Aᵀ.mulVec w.1 := fun c => by
      rw [mulVec_add, mulVec_smul, hvker, smul_zero, add_zero]
    simp_rw [e, Equiv.coe_fn_mk, hinv]
    rw [sum_const, card_univ, ZMod.card p, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · rw [ZMod.pow_card_sub_one_eq_one hdet, mul_one]
    have hinj : Function.Injective (fun y : Fin m → ZMod p => Aᵀ.mulVec y) := fun x y hxy => by
      dsimp only at hxy; by_contra hne
      have hd0 : Aᵀ.det = 0 := exists_mulVec_eq_zero_iff.mp
        ⟨x - y, sub_ne_zero.mpr hne, by rw [mulVec_sub, hxy, sub_self]⟩
      rw [det_transpose] at hd0; exact hdet hd0
    let e := ofBijective _ ((Finite.injective_iff_bijective).mp hinj)
    rw [Fintype.sum_equiv e (fun y => if ∀ j, (Aᵀ.mulVec y) j ≠ 0 then (1 : ZMod p) else 0)
      (fun z => if ∀ j, z j ≠ 0 then (1 : ZMod p) else 0) (fun _ => rfl), sum_boole]
    have hset : (univ.filter fun z : Fin m → ZMod p => ∀ j, z j ≠ 0) =
        Fintype.piFinset (fun _ : Fin m => univ.erase (0 : ZMod p)) := by ext z; simp [Fintype.mem_piFinset]
    rw [hset, Fintype.card_piFinset]
    simp [card_erase_of_mem (mem_univ (0 : ZMod p)), ZMod.card p, Nat.cast_sub hp]

private lemma sum_col_inner (hp3 : 3 ≤ p) (y : Fin (p - 1) → ZMod p) :
    ∑ a : Fin (p - 1) → ZMod p, (∏ i, a i ^ (p - 2)) * (∑ i, a i * y i) ^ (p - 1) =
      (-1 : ZMod p) ^ p * ∏ i, y i := by
  classical
  revert y; set n := p - 1; intro y
  have hexp : ∀ a : Fin n → ZMod p,
      (∑ i, a i * y i) ^ n = ∑ φ : Fin n → Fin n, (∏ k, y (φ k)) * ∏ k, a (φ k) := fun a => by
    rw [show (∑ i, a i * y i) ^ n = ∏ _k : Fin n, ∑ i, a i * y i by
      rw [prod_const, card_univ, Fintype.card_fin], Fintype.prod_sum]
    exact sum_congr rfl fun φ _ => by rw [prod_mul_distrib, mul_comm]
  simp_rw [hexp, mul_sum]; rw [sum_comm]
  have hterm : ∀ φ : Fin n → Fin n,
      (∑ a : Fin n → ZMod p, (∏ i, a i ^ (p - 2)) * ((∏ k, y (φ k)) * ∏ k, a (φ k))) =
        if Function.Bijective φ then (-1 : ZMod p) ^ n * ∏ i, y i else 0 := fun φ => by
    let c (i : Fin n) : ℕ := (univ.filter fun k : Fin n => φ k = i).card
    have hpa : ∀ a : Fin n → ZMod p,
        (∏ i, a i ^ (p - 2)) * ∏ k, a (φ k) = ∏ i, a i ^ (c i + (p - 2)) := fun a => by
      have h1 : (∏ k : Fin n, a (φ k)) = ∏ i : Fin n, a i ^ c i := by
        rw [← prod_fiberwise_of_maps_to (g := φ) (fun _ _ => mem_univ _)]
        refine prod_congr rfl fun i _ => ?_
        rw [prod_congr rfl fun k hk => by rw [(mem_filter.mp hk).2], prod_const]
      rw [h1, ← prod_mul_distrib]; exact prod_congr rfl fun i _ => by rw [mul_comm, ← pow_add]
    have hlhs : (∑ a : Fin n → ZMod p, (∏ i, a i ^ (p - 2)) * ((∏ k, y (φ k)) * ∏ k, a (φ k))) =
        (∏ k, y (φ k)) * ∏ i, ∑ t : ZMod p, t ^ (c i + (p - 2)) := by
      calc _ = ∑ a : Fin n → ZMod p, (∏ k, y (φ k)) * ∏ i, a i ^ (c i + (p - 2)) :=
            sum_congr rfl fun a _ => by rw [mul_left_comm, hpa a]
        _ = _ := by rw [← mul_sum, Fintype.prod_sum (fun i t => t ^ (c i + (p - 2)))]
    rw [hlhs]
    have hsc : ∑ i : Fin n, c i = Fintype.card (Fin n) := by
      simpa [c] using (card_eq_sum_card_fiberwise (f := φ) (s := univ) (t := univ) (fun _ _ => mem_univ _)).symm
    rw [prod_sum_pow_shift hp3 c hsc, Fintype.card_fin]
    have hiff : (∀ i, c i = 1) ↔ Function.Bijective φ := by
      constructor
      · intro hc; rw [← Finite.surjective_iff_bijective]; intro i
        obtain ⟨k, hk⟩ := card_pos.mp (by change 0 < c i; rw [hc i]; omega)
        exact ⟨k, (mem_filter.mp hk).2⟩
      · intro hb i; obtain ⟨k₀, hk₀⟩ := hb.2 i
        have heq : univ.filter (fun k => φ k = i) = {k₀} := by
          ext k; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          exact ⟨fun h => hb.1 (h.trans hk₀.symm), fun h => h ▸ hk₀⟩
        simp [c, heq]
    by_cases h : Function.Bijective φ
    · rw [if_pos (hiff.mpr h), if_pos h, mul_comm]
      congr 1; exact Equiv.prod_comp (ofBijective φ h) y
    · rw [if_neg (mt hiff.mp h), if_neg h, mul_zero]
  rw [sum_congr rfl fun φ _ => hterm φ, ← sum_filter, sum_const, nsmul_eq_mul]
  have hcard : (univ.filter fun φ : Fin n → Fin n => Function.Bijective φ).card = n.factorial := by
    calc (univ.filter fun φ : Fin n → Fin n => Function.Bijective φ).card
        = Fintype.card {φ : Fin n → Fin n // Function.Bijective φ} := (Fintype.card_subtype _).symm
      _ = Fintype.card (Perm (Fin n)) := Fintype.card_congr ⟨fun φ => ofBijective φ.1 φ.2,
          fun σ => ⟨σ, σ.bijective⟩, fun _ => rfl, fun _ => Equiv.ext fun _ => rfl⟩
      _ = n.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
  have hw : (n.factorial : ZMod p) = -1 := ZMod.wilsons_lemma p
  rw [hcard, hw, ← mul_assoc]
  congr 1; rw [← pow_succ']; exact congrArg (fun k => (-1 : ZMod p) ^ k) (by omega)

private lemma sum_det_way2 (hp3 : 3 ≤ p) :
    (-1 : ZMod p) ^ (p - 1) *
      ∑ A : Matrix (Fin (p - 1)) (Fin (p - 1)) (ZMod p),
        (∏ i, ∏ j, A i j ^ (p - 2)) * A.det ^ (p - 1) =
      (-1 : ZMod p) ^ (p - 1) := by
  classical
  set n := p - 1
  have hstep : (-1 : ZMod p) ^ n *
      ∑ A : Matrix (Fin n) (Fin n) (ZMod p), (∏ i, ∏ j, A i j ^ (p - 2)) * A.det ^ n =
      ∑ y : Fin n → ZMod p, ∑ A : Matrix (Fin n) (Fin n) (ZMod p),
        ∏ j : Fin n, ((∏ i : Fin n, A i j ^ (p - 2)) * (∑ i : Fin n, A i j * y i) ^ n) := by
    rw [mul_sum]
    have hA : ∀ A : Matrix (Fin n) (Fin n) (ZMod p),
        (-1 : ZMod p) ^ n * ((∏ i, ∏ j, A i j ^ (p - 2)) * A.det ^ n) =
          ∑ y : Fin n → ZMod p, ∏ j : Fin n, ((∏ i, A i j ^ (p - 2)) * (∑ i, A i j * y i) ^ n) := fun A => by
      rw [mul_left_comm, det_pow_eq_sum_y A, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [prod_mul_distrib, prod_comm]
    rw [sum_congr rfl fun A _ => hA A, sum_comm]
  rw [hstep]
  have hcol : ∀ y : Fin n → ZMod p,
      (∑ A : Matrix (Fin n) (Fin n) (ZMod p),
        ∏ j : Fin n, ((∏ i : Fin n, A i j ^ (p - 2)) * (∑ i : Fin n, A i j * y i) ^ n)) =
        ((-1 : ZMod p) ^ p * ∏ i : Fin n, y i) ^ n := fun y => by
    let e : (Fin n → Fin n → ZMod p) ≃ Matrix (Fin n) (Fin n) (ZMod p) :=
      ⟨fun f => Matrix.of fun i j => f j i, fun A j i => A i j, fun _ => rfl, fun _ => rfl⟩
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
    change ∑ f : Fin n → Fin n → ZMod p, ∏ j, ((∏ i, f j i ^ (p - 2)) * (∑ i, f j i * y i) ^ n) = _
    rw [← Fintype.prod_sum (fun (_j : Fin n) (a : Fin n → ZMod p) =>
      (∏ i, a i ^ (p - 2)) * (∑ i, a i * y i) ^ n)]
    rw [prod_congr rfl fun _ _ => sum_col_inner hp3 y, prod_const, card_univ, Fintype.card_fin]
  simp_rw [hcol, mul_pow, ← mul_sum]
  have hpow : ((-1 : ZMod p) ^ p) ^ n = 1 := by
    rw [← pow_mul]
    have hev : Even (p * n) := by
      have : Even n := by
        obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega); exact ⟨k, by omega⟩
      exact this.mul_left p
    exact hev.neg_one_pow
  rw [hpow, one_mul]
  have hprod : (∑ y : Fin n → ZMod p, (∏ i, y i) ^ n) = ∏ _i : Fin n, ∑ t : ZMod p, t ^ n := by
    simp_rw [← prod_pow]; rw [Fintype.prod_sum (fun (_i : Fin n) (t : ZMod p) => t ^ n)]
  rw [hprod, prod_congr rfl fun _ _ => sum_pow_pred (p := p), prod_const, card_univ, Fintype.card_fin]

end ModP

theorem solution_H2 : OMA.R_opg_even_vs_odd_latin_squares_R1.H2 := by
  classical
  intro m heven hprime; dsimp only
  set p := m + 2
  have : Fact p.Prime := ⟨hprime⟩
  have hn : m + 1 = p - 1 := by omega
  have hp3 : 3 ≤ p := by have := hprime.two_le; obtain ⟨k, hk⟩ := heven; omega
  have : NeZero (m + 1) := ⟨by omega⟩
  intro hcard_eq
  let act (L : LatinSquare (m + 1)) (a b : Perm (Fin (m + 1))) : LatinSquare (m + 1) :=
    ⟨fun i j => L.val (a i) (b j), fun i => (L.2.1 (a i)).comp b.bijective,
      fun j => (L.2.2 (b j)).comp a.bijective⟩
  obtain ⟨E, hE⟩ := latin_normalize_equiv (m + 1) act (fun _ _ _ _ _ => rfl)
  have hs (L : LatinSquare (m + 1)) : sign (E L).2.2.val = sign L :=
    hE L ▸ latin_sign_of_reindex heven L _ _ _ (fun _ _ => rfl)
  have hlift (s : ℤˣ) : Nat.card {L : LatinSquare (m + 1) // sign L = s} =
      Nat.card (Perm (Fin (m + 1))) * (Nat.card {a : Perm (Fin (m + 1)) // a 0 = 0} *
        Nat.card {L : {R : LatinSquare (m + 1) // (∀ j, R.val 0 j = j) ∧ ∀ i, R.val i 0 = i} //
          sign L.val = s}) := by
    let F : {L : LatinSquare (m + 1) // sign L = s} ≃ Perm (Fin (m + 1)) ×
        {a : Perm (Fin (m + 1)) // a 0 = 0} ×
        {L : {R : LatinSquare (m + 1) // (∀ j, R.val 0 j = j) ∧ ∀ i, R.val i 0 = i} // sign L.val = s} :=
      ⟨fun x => ((E x.1).1, (E x.1).2.1, ⟨(E x.1).2.2, (hs x.1).trans x.2⟩),
       fun ⟨u, v, r⟩ => ⟨E.symm (u, v, r.1), by rw [← hs, E.apply_symm_apply]; exact r.2⟩,
       fun x => Subtype.ext (by simp), fun ⟨_, _, _⟩ => by simp⟩
    simpa [Nat.card_prod] using Nat.card_congr F
  have hall : Nat.card {L : LatinSquare (m + 1) // sign L = 1} =
      Nat.card {L : LatinSquare (m + 1) // sign L = -1} := by rw [hlift 1, hlift (-1), hcard_eq]
  have hsum : ∑ L : LatinSquare (m + 1), ((sign L : ℤ) : ZMod p) = 0 := by
    rw [← sum_filter_add_sum_filter_not univ (fun L : LatinSquare (m + 1) => sign L = 1)]
    have hs1 : ∑ L ∈ univ.filter (fun L : LatinSquare (m + 1) => sign L = 1), ((sign L : ℤ) : ZMod p) =
        ∑ _L ∈ univ.filter (fun L : LatinSquare (m + 1) => sign L = 1), (1 : ZMod p) :=
      sum_congr rfl fun L hL => by rw [(mem_filter.mp hL).2]; simp
    have hs2 : ∑ L ∈ univ.filter (fun L : LatinSquare (m + 1) => ¬ sign L = 1), ((sign L : ℤ) : ZMod p) =
        ∑ _L ∈ univ.filter (fun L : LatinSquare (m + 1) => ¬ sign L = 1), (-1 : ZMod p) :=
      sum_congr rfl fun L hL => by rw [(Int.units_eq_one_or (sign L)).resolve_left (mem_filter.mp hL).2]; simp
    rw [hs1, hs2]
    have hc1 : (univ.filter fun L : LatinSquare (m + 1) => sign L = 1).card =
        Nat.card {L : LatinSquare (m + 1) // sign L = 1} := by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hc2 : (univ.filter fun L : LatinSquare (m + 1) => ¬ sign L = 1).card =
        Nat.card {L : LatinSquare (m + 1) // sign L = -1} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext L
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨(Int.units_eq_one_or (sign L)).resolve_left, fun h => by rw [h]; decide⟩
    simp only [sum_const, nsmul_eq_mul, mul_one, mul_neg, hc1, hc2, hall, add_neg_cancel]
  have hsym : ∑ L : LatinSquare (m + 1), ∏ s : Fin (m + 1), ((Perm.sign (sP L s) : ℤ) : ZMod p) = 0 := by
    have ht : ∀ L : LatinSquare (m + 1), (∏ s, ((Perm.sign (sP L s) : ℤ) : ZMod p)) =
        ((Perm.sign (prodComm (Fin (m + 1)) (Fin (m + 1))) : ℤ) : ZMod p) * ((sign L : ℤ) : ZMod p) := fun L => by
      have hc := congrArg (fun u : ℤˣ => ((u : ℤ) : ZMod p)) (prod_sign_sP L)
      have hl : (((∏ s, Perm.sign (sP L s) : ℤˣ) : ℤ) : ZMod p) = ∏ s, ((Perm.sign (sP L s) : ℤ) : ZMod p) := by
        change (((Units.coeHom ℤ) (∏ s, Perm.sign (sP L s)) : ℤ) : ZMod p) = _; rw [map_prod, Int.cast_prod]; rfl
      rw [hl, Units.val_mul, Int.cast_mul] at hc; exact hc
    simp_rw [ht, ← mul_sum, hsum, mul_zero]
  rw [hn] at hsym
  have h1 := sum_det_way1 (p := p) hp3
  have h2 := sum_det_way2 (p := p) hp3
  rw [h1, hsym, mul_zero, mul_zero] at h2
  exact pow_ne_zero (p - 1) (neg_ne_zero.mpr one_ne_zero) h2.symm

end OMA.LatinH2

theorem OMA.solution : OMA.R_opg_even_vs_odd_latin_squares_R1.H2 := OMA.LatinH2.solution_H2
