import OMAReductions.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H2_R1

-- Step Kaplansky.idempotent_conjecture.R1.H2.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `Kaplansky.idempotent_conjecture.R1.H2.R1.H2.R1.H1`

Establishes all structural invariants for any nonzero augmentation-zero idempotent `a ∈ K[G]`
over a field `K` with `¬ CharZero K` and torsion-free group `G`:
1. Extracts prime `p` with `CharP K p` via `CharP.exists'` and `CharP.char_is_prime_or_zero`.
2. Descends to the finitely generated subgroup `H := Subgroup.closure (a.coeff.support : Set G)`
   with `Group.FG H` (`Group.fg_iff_subgroup_fg`), `Monoid.IsTorsionFree H`, and lifted idempotent
   `b : MonoidAlgebra K H` mapping to `a` under the injective `MonoidAlgebra.mapDomainRingHom`.
3. Rules out `UniqueProds H` directly via the Mathlib `NoZeroDivisors (MonoidAlgebra K H)`
   instance applied to `b * (1 - b) = 0`.
4. Proves `3 ≤ b.coeff.support.card` in all characteristics by eliminating support sizes `0, 1, 2`
   using `ε(b) = 0` and torsion-freeness of `H`.
5. Proves the Frobenius–Zalesskii trace identity `(b.coeff 1) ^ p = b.coeff 1` by expanding
   `(b ^ p).coeff 1` over `Fin p → b.coeff.support`, separating constant tuples (which collapse
   to `(b.coeff 1) ^ p` by torsion-freeness) from non-constant tuples (whose cyclic-shift orbits
   all have size `p` with constant summand, hence sum to `p • _ = 0` in `CharP K p`).
-/

namespace OMA.KaplanskyFrobeniusTraceH1

open scoped Classical

private lemma eq_one_of_pow_eq_one {H : Type} [Group H] (htf : Monoid.IsTorsionFree H)
    {g : H} {n : ℕ} (hn : 0 < n) (hpow : g ^ n = 1) : g = 1 :=
  htf.eq_one_of_isOfFinOrder (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hpow⟩)

private lemma coeff_eq_sum_single {K H : Type} [Field K] [Group H] (b : MonoidAlgebra K H) :
    b = ∑ g ∈ b.coeff.support, MonoidAlgebra.single g (b.coeff g) := by
  ext x
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hx : x ∈ b.coeff.support
  · rw [Finset.sum_eq_single x]
    · simp
    · intro g _ hgx
      simp [hgx]
    · intro hnot
      exact absurd hx hnot
  · rw [Finset.sum_eq_zero]
    · exact Finsupp.notMem_support_iff.mp hx
    · intro g hg
      have hne : g ≠ x := fun h => hx (h ▸ hg)
      simp [hne]

private lemma support_card_ge_three {K H : Type} [Field K] [Group H]
    (htf : Monoid.IsTorsionFree H) {b : MonoidAlgebra K H}
    (hb : IsIdempotentElem b)
    (haug : (MonoidAlgebra.lift K K H (1 : H →* K) : MonoidAlgebra K H →+* K) b = 0)
    (hb0 : b ≠ 0) :
    3 ≤ b.coeff.support.card := by
  have hne0 : b.coeff.support.card ≠ 0 := by
    intro h0
    apply hb0
    ext x
    have hx : x ∉ b.coeff.support := by rw [Finset.card_eq_zero.mp h0]; simp
    exact Finsupp.notMem_support_iff.mp hx
  have hne1 : b.coeff.support.card ≠ 1 := by
    intro h1
    obtain ⟨g, hg⟩ := Finset.card_eq_one.mp h1
    have hbg : b = MonoidAlgebra.single g (b.coeff g) := by
      conv_lhs => rw [coeff_eq_sum_single b, hg, Finset.sum_singleton]
    have hcoeff0 : b.coeff g = 0 := by
      change MonoidAlgebra.lift K K H (1 : H →* K) b = 0 at haug
      rw [hbg, MonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one] at haug
      exact haug
    have hgmem : g ∈ b.coeff.support := by rw [hg]; exact Finset.mem_singleton_self g
    exact Finsupp.mem_support_iff.mp hgmem hcoeff0
  have hne2 : b.coeff.support.card ≠ 2 := by
    intro h2
    obtain ⟨g, h, hgh, hsupp⟩ := Finset.card_eq_two.mp h2
    have hbg_mem : g ∈ b.coeff.support := by rw [hsupp]; simp
    have hbh_mem : h ∈ b.coeff.support := by rw [hsupp]; simp
    let c₁ : K := b.coeff g
    let c₂ : K := b.coeff h
    have hc₁ : c₁ ≠ 0 := Finsupp.mem_support_iff.mp hbg_mem
    have hbeq : b = MonoidAlgebra.single g c₁ + MonoidAlgebra.single h c₂ := by
      conv_lhs => rw [coeff_eq_sum_single b, hsupp, Finset.sum_pair hgh]
    have hsum0 : c₁ + c₂ = 0 := by
      change MonoidAlgebra.lift K K H (1 : H →* K) b = 0 at haug
      rw [hbeq, map_add, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single,
        MonoidHom.one_apply, MonoidHom.one_apply, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at haug
      exact haug
    have hc₂_eq : c₂ = -c₁ := eq_neg_of_add_eq_zero_right hsum0
    have hsq_eq : b * b =
        MonoidAlgebra.single (g * g) (c₁ * c₁) +
        MonoidAlgebra.single (g * h) (-(c₁ * c₁)) +
        MonoidAlgebra.single (h * g) (-(c₁ * c₁)) +
        MonoidAlgebra.single (h * h) (c₁ * c₁) := by
      conv_lhs => rw [hbeq, hc₂_eq]
      simp only [add_mul, mul_add, MonoidAlgebra.single_mul_single, mul_neg, neg_mul, neg_neg]
      abel
    have hcoeff_sq : ∀ x : H, b.coeff x =
        (if g * g = x then c₁ * c₁ else 0) +
        (if g * h = x then -(c₁ * c₁) else 0) +
        (if h * g = x then -(c₁ * c₁) else 0) +
        (if h * h = x then c₁ * c₁ else 0) := by
      intro x
      rw [← hb.eq, hsq_eq]
      simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single,
        Finsupp.single_apply]
    have hc1sq : c₁ * c₁ ≠ 0 := mul_ne_zero hc₁ hc₁
    have hgg_ne_gh : g * g ≠ g * h := fun e => hgh (mul_left_cancel e)
    have hgg_ne_hg : g * g ≠ h * g := fun e => hgh (mul_right_cancel e)
    have hhh_ne_gh : h * h ≠ g * h := fun e => hgh (mul_right_cancel e).symm
    have hhh_ne_hg : h * h ≠ h * g := fun e => hgh (mul_left_cancel e).symm
    by_cases hgg_hh : g * g = h * h
    · by_cases hgh_hg : g * h = h * g
      · have hinv2 : (g * h⁻¹) ^ 2 = 1 := by
          calc (g * h⁻¹) ^ 2 = g * (h⁻¹ * g) * h⁻¹ := by rw [sq]; group
            _ = g * (g * h⁻¹) * h⁻¹ := by
                have hcomm : h⁻¹ * g = g * h⁻¹ := by
                  have h1 : h * (h⁻¹ * g) * h = h * (g * h⁻¹) * h := by
                    calc h * (h⁻¹ * g) * h = g * h := by group
                      _ = h * g := hgh_hg
                      _ = h * (g * h⁻¹) * h := by group
                  exact mul_left_cancel (mul_right_cancel h1)
                rw [hcomm]
            _ = (g * g) * (h⁻¹ * h⁻¹) := by group
            _ = (h * h) * (h⁻¹ * h⁻¹) := by rw [hgg_hh]
            _ = 1 := by group
        have h1 : g * h⁻¹ = 1 := eq_one_of_pow_eq_one htf (by decide) hinv2
        exact hgh (mul_inv_eq_one.mp h1)
      · have hgh_nz : b.coeff (g * h) ≠ 0 := by
          rw [hcoeff_sq (g * h), if_neg hgg_ne_gh, if_pos rfl, if_neg (Ne.symm hgh_hg),
            if_neg hhh_ne_gh]
          simpa using neg_ne_zero.mpr hc1sq
        have hgh_mem : g * h ∈ b.coeff.support := Finsupp.mem_support_iff.mpr hgh_nz
        rw [hsupp, Finset.mem_insert, Finset.mem_singleton] at hgh_mem
        rcases hgh_mem with h1 | h1
        · have hh1 : h = 1 := mul_left_cancel (h1.trans (mul_one g).symm)
          have hg2 : g ^ 2 = 1 := by rw [sq, hgg_hh, hh1, one_mul]
          exact hgh ((eq_one_of_pow_eq_one htf (by decide) hg2).trans hh1.symm)
        · have hg1 : g = 1 := mul_right_cancel (h1.trans (one_mul h).symm)
          have hh2 : h ^ 2 = 1 := by rw [sq, ← hgg_hh, hg1, one_mul]
          exact hgh (hg1.trans (eq_one_of_pow_eq_one htf (by decide) hh2).symm)
    · have hgg_nz : b.coeff (g * g) ≠ 0 := by
        rw [hcoeff_sq (g * g), if_pos rfl, if_neg hgg_ne_gh.symm, if_neg hgg_ne_hg.symm,
          if_neg (Ne.symm hgg_hh)]
        simpa using hc1sq
      have hhh_nz : b.coeff (h * h) ≠ 0 := by
        rw [hcoeff_sq (h * h), if_neg hgg_hh, if_neg hhh_ne_gh.symm, if_neg hhh_ne_hg.symm,
          if_pos rfl]
        simpa using hc1sq
      have hgg_mem : g * g ∈ b.coeff.support := Finsupp.mem_support_iff.mpr hgg_nz
      have hhh_mem : h * h ∈ b.coeff.support := Finsupp.mem_support_iff.mpr hhh_nz
      rw [hsupp, Finset.mem_insert, Finset.mem_singleton] at hgg_mem hhh_mem
      rcases hgg_mem with hg_eq | hg_eq
      · have hg1 : g = 1 := mul_left_cancel (hg_eq.trans (mul_one g).symm)
        rcases hhh_mem with hh_eq | hh_eq
        · have hh2 : h ^ 2 = 1 := by rw [sq, hh_eq, hg1]
          exact hgh (hg1.trans (eq_one_of_pow_eq_one htf (by decide) hh2).symm)
        · have hh1 : h = 1 := mul_left_cancel (hh_eq.trans (mul_one h).symm)
          exact hgh (hg1.trans hh1.symm)
      · rcases hhh_mem with hh_eq | hh_eq
        · have hg3 : g ^ 3 = 1 := by
            have : g * g * (g * g) = g := by rw [hg_eq, hh_eq]
            have h4 : g * (g * g * g) = g * 1 := by
              calc g * (g * g * g) = g * g * (g * g) := by group
                _ = g := this
                _ = g * 1 := (mul_one g).symm
            have h3 := mul_left_cancel h4
            calc g ^ 3 = g * g * g := by rw [pow_succ, sq]
              _ = 1 := h3
          have hg1 : g = 1 := eq_one_of_pow_eq_one htf (by decide) hg3
          have hh1 : h = 1 := by rw [← hg_eq, hg1, one_mul]
          exact hgh (hg1.trans hh1.symm)
        · have hh1 : h = 1 := mul_left_cancel (hh_eq.trans (mul_one h).symm)
          have hg2 : g ^ 2 = 1 := by rw [sq, hg_eq, hh1]
          exact hgh ((eq_one_of_pow_eq_one htf (by decide) hg2).trans hh1.symm)
  omega

private lemma coeff_mul_group {K H : Type} [Field K] [Group H]
    (x y : MonoidAlgebra K H) (m : H) :
    (x * y).coeff m = ∑ g ∈ x.coeff.support, x.coeff g * y.coeff (g⁻¹ * m) := by
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finsupp.sum]
  by_cases hmem : g⁻¹ * m ∈ y.coeff.support
  · rw [Finset.sum_eq_single (g⁻¹ * m)]
    · simp
    · intro k _ hk
      have hne : g * k ≠ m := fun h => hk (by rw [← h]; group)
      simp [hne]
    · intro hnot
      exact absurd hmem hnot
  · rw [Finset.sum_eq_zero]
    · rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]
    · intro k hk
      have hne : g * k ≠ m := fun h => hmem (by
        have : k = g⁻¹ * m := by rw [← h]; group
        rwa [← this])
      simp [hne]

private lemma coeff_pow_eq_sum_tuples {K H : Type} [Field K] [Group H]
    (b : MonoidAlgebra K H) :
    ∀ n : ℕ, ∀ x : H,
      (b ^ n).coeff x =
        ∑ f : Fin n → b.coeff.support,
          if (List.ofFn fun i => (f i).1).prod = x then ∏ i : Fin n, b.coeff (f i).1 else 0 := by
  intro n
  induction n with
  | zero =>
    intro x
    rw [pow_zero, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    have huniq : (∑ f : Fin 0 → b.coeff.support,
        if (List.ofFn fun i => (f i).1).prod = x then ∏ i : Fin 0, b.coeff (f i).1 else 0) =
        if (1 : H) = x then (1 : K) else 0 := by
      rw [Fintype.sum_unique]
      simp
    exact huniq.symm
  | succ n ih =>
    intro x
    rw [pow_succ', coeff_mul_group]
    rw [← Finset.sum_attach b.coeff.support]
    have h1 : (∑ g ∈ b.coeff.support.attach, b.coeff g.1 * (b ^ n).coeff (g.1⁻¹ * x)) =
        ∑ g : b.coeff.support, ∑ f : Fin n → b.coeff.support,
          if g.1 * (List.ofFn fun i => (f i).1).prod = x
          then b.coeff g.1 * ∏ i : Fin n, b.coeff (f i).1 else 0 := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [ih (g.1⁻¹ * x), Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hiff : (List.ofFn fun i => (f i).1).prod = g.1⁻¹ * x ↔
          g.1 * (List.ofFn fun i => (f i).1).prod = x := by
        constructor <;> intro h
        · rw [h]; group
        · rw [← h]; group
      by_cases hcond : g.1 * (List.ofFn fun i => (f i).1).prod = x
      · rw [if_pos (hiff.mpr hcond), if_pos hcond]
      · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg hcond, mul_zero]
    rw [h1, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => {g // g ∈ b.coeff.support})) _ _ ?_
    intro ⟨g, f⟩
    have hlist : (List.ofFn fun i : Fin (n + 1) =>
        (Fin.consEquiv (fun _ => {g // g ∈ b.coeff.support}) (g, f) i).1).prod =
        g.1 * (List.ofFn fun i => (f i).1).prod := by
      rw [List.ofFn_succ, List.prod_cons]
      rfl
    have hprod : (∏ i : Fin (n + 1),
        b.coeff (Fin.consEquiv (fun _ => {g // g ∈ b.coeff.support}) (g, f) i).1) =
        b.coeff g.1 * ∏ i : Fin n, b.coeff (f i).1 := by
      rw [Fin.prod_univ_succ]
      rfl
    rw [hlist, hprod]

private lemma list_prod_rot_eq_one {H : Type} [Group H] {n : ℕ} (hn : 0 < n) (g : Fin n → H)
    (hprod : (List.ofFn g).prod = 1) :
    (List.ofFn fun i : Fin n => g ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩).prod = 1 := by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
  rw [List.ofFn_succ, List.prod_cons] at hprod
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
  have hcast : (fun j : Fin q => g ⟨(j.castSucc.val + 1) % (q + 1), Nat.mod_lt _ hn⟩) =
      fun j : Fin q => g j.succ := by
    funext j
    congr 1
    apply Fin.ext
    dsimp only [Fin.val_castSucc, Fin.val_succ]
    exact Nat.mod_eq_of_lt (by omega)
  have hlast : g ⟨((Fin.last q).val + 1) % (q + 1), Nat.mod_lt _ hn⟩ = g 0 := by
    congr 1
    apply Fin.ext
    dsimp only [Fin.val_last, Fin.val_zero]
    exact Nat.mod_self (q + 1)
  rw [hcast, hlast]
  have hinv : (List.ofFn fun i : Fin q => g i.succ).prod = (g 0)⁻¹ :=
    eq_inv_of_mul_eq_one_right hprod
  rw [hinv, inv_mul_cancel]

private lemma fin_prod_rot_eq {K : Type} [CommMonoid K] {n : ℕ} (hn : 0 < n) (g : Fin n → K) :
    (∏ i : Fin n, g ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩) = ∏ i : Fin n, g i := by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ, mul_comm]
  congr 1
  · congr 1
    apply Fin.ext
    dsimp only [Fin.val_last, Fin.val_zero]
    exact Nat.mod_self (q + 1)
  · refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    apply Fin.ext
    dsimp only [Fin.val_castSucc, Fin.val_succ]
    exact Nat.mod_eq_of_lt (by omega)

private lemma frobenius_zalesskii_trace {K H : Type} [Field K] [Group H]
    {p : ℕ} (hp : p.Prime) (hch : CharP K p) (htf : Monoid.IsTorsionFree H)
    {b : MonoidAlgebra K H} (hb : IsIdempotentElem b) :
    (b.coeff 1) ^ p = b.coeff 1 := by
  have _ : CharP K p := hch
  have hbpow : b ^ p = b := by
    have hpow_succ : ∀ m : ℕ, b ^ (m + 1) = b := by
      intro m
      induction m with
      | zero => exact pow_one b
      | succ m ih => rw [pow_succ, ih, hb.eq]
    have hpm : p = (p - 1) + 1 := by have := hp.pos; omega
    rw [hpm]
    exact hpow_succ (p - 1)
  symm
  conv_lhs => rw [← hbpow, coeff_pow_eq_sum_tuples b p 1]
  let α := {g : H // g ∈ b.coeff.support}
  let val : (Fin p → α) → K := fun f => ∏ i : Fin p, b.coeff (f i).1
  let S : Finset (Fin p → α) :=
    Finset.univ.filter fun f => (List.ofFn fun i => (f i).1).prod = 1
  have hsumS : (∑ f : Fin p → α,
      if (List.ofFn fun i => (f i).1).prod = 1 then val f else 0) = ∑ f ∈ S, val f := by
    rw [Finset.sum_filter]
  rw [hsumS]
  let S_const := S.filter fun f => ∀ i j : Fin p, f i = f j
  let S_nc := S.filter fun f => ¬ ∀ i j : Fin p, f i = f j
  have hsplit : ∑ f ∈ S, val f = (∑ f ∈ S_const, val f) + (∑ f ∈ S_nc, val f) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun f => ∀ i j : Fin p, f i = f j)]
  rw [hsplit]
  have hconst_eq : ∑ f ∈ S_const, val f = (b.coeff 1) ^ p := by
    by_cases h1 : (1 : H) ∈ b.coeff.support
    · let f1 : Fin p → α := fun _ => ⟨1, h1⟩
      have hSconst_eq : S_const = {f1} := by
        ext f
        simp only [S_const, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hprod1, hconst⟩
          let g := f ⟨0, hp.pos⟩
          have hf_eq : f = fun _ => g := funext fun i => hconst i ⟨0, hp.pos⟩
          have hpow1 : g.1 ^ p = 1 := by
            have hl : List.ofFn (fun _ : Fin p => g.1) = List.replicate p g.1 := List.ofFn_const p g.1
            rw [hf_eq] at hprod1
            rwa [hl, List.prod_replicate] at hprod1
          have hg1 : g.1 = 1 := eq_one_of_pow_eq_one htf hp.pos hpow1
          funext i
          rw [hf_eq]
          exact Subtype.ext hg1
        · rintro rfl
          refine ⟨?_, fun _ _ => rfl⟩
          rw [List.ofFn_const, List.prod_replicate, one_pow]
      rw [hSconst_eq, Finset.sum_singleton]
      simp [val, f1]
    · have hSconst_empty : S_const = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro f hf
        obtain ⟨hS, hconst⟩ := Finset.mem_filter.mp hf
        have hprod1 : (List.ofFn fun i => (f i).1).prod = 1 := (Finset.mem_filter.mp hS).2
        let g := f ⟨0, hp.pos⟩
        have hf_eq : f = fun _ => g := funext fun i => hconst i ⟨0, hp.pos⟩
        have hpow1 : g.1 ^ p = 1 := by
          have hl : List.ofFn (fun _ : Fin p => g.1) = List.replicate p g.1 := List.ofFn_const p g.1
          rw [hf_eq] at hprod1
          rwa [hl, List.prod_replicate] at hprod1
        have hg1 : g.1 = 1 := eq_one_of_pow_eq_one htf hp.pos hpow1
        exact h1 (hg1 ▸ g.2)
      rw [hSconst_empty, Finset.sum_empty, Finsupp.notMem_support_iff.mp h1, zero_pow hp.ne_zero]
  have hnc_zero : ∑ f ∈ S_nc, val f = 0 := by
    let rot : (Fin p → α) → (Fin p → α) :=
      fun f i => f ⟨(i.val + 1) % p, Nat.mod_lt _ hp.pos⟩
    have hrot_iter : ∀ (k : ℕ) (f : Fin p → α) (i : Fin p),
        (rot^[k] f) i = f ⟨(i.val + k) % p, Nat.mod_lt _ hp.pos⟩ := by
      intro k
      induction k with
      | zero =>
        intro f i
        simp [Nat.mod_eq_of_lt i.isLt]
      | succ k ih =>
        intro f i
        rw [Function.iterate_succ_apply']
        dsimp only [rot]
        rw [ih]
        congr 1
        apply Fin.ext
        dsimp only []
        have h1 : ((i.val + 1) % p + k) % p = (i.val + 1 + k) % p := by
          have ha : ((i.val + 1) % p + k) % p = ((i.val + 1) % p + k % p) % p := by
            rw [Nat.add_mod, Nat.mod_mod]
          have hb' : (i.val + 1 + k) % p = ((i.val + 1) % p + k % p) % p := Nat.add_mod _ _ _
          exact ha.trans hb'.symm
        rw [h1]
        congr 1
        omega
    have hrot_p : ∀ f : Fin p → α, rot^[p] f = f := by
      intro f
      funext i
      rw [hrot_iter]
      congr 1
      apply Fin.ext
      dsimp only []
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have hrot_S : ∀ f : Fin p → α, f ∈ S → rot f ∈ S := by
      intro f hf
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact list_prod_rot_eq_one hp.pos (fun i => (f i).1) (Finset.mem_filter.mp hf).2
    have hrot_val : ∀ f : Fin p → α, val (rot f) = val f := fun f =>
      fin_prod_rot_eq hp.pos (fun i => b.coeff (f i).1)
    have hrot_nc : ∀ f : Fin p → α, f ∈ S_nc → rot f ∈ S_nc := by
      intro f hf
      obtain ⟨hfS, hfnc⟩ := Finset.mem_filter.mp hf
      refine Finset.mem_filter.mpr ⟨hrot_S f hfS, ?_⟩
      intro hconst
      apply hfnc
      intro i j
      have h1 := hconst ⟨(i.val + p - 1) % p, Nat.mod_lt _ hp.pos⟩
        ⟨(j.val + p - 1) % p, Nat.mod_lt _ hp.pos⟩
      dsimp only [rot] at h1
      have hidx : ∀ t : Fin p,
          (⟨(((t.val + p - 1) % p) + 1) % p, Nat.mod_lt _ hp.pos⟩ : Fin p) = t := by
        intro t
        apply Fin.ext
        dsimp only []
        have ha : ((t.val + p - 1) % p + 1) % p = (t.val + p - 1 + 1) % p := by
          have x1 : ((t.val + p - 1) % p + 1) % p = ((t.val + p - 1) % p + 1 % p) % p := by
            rw [Nat.add_mod, Nat.mod_mod]
          have x2 : (t.val + p - 1 + 1) % p = ((t.val + p - 1) % p + 1 % p) % p := Nat.add_mod _ _ _
          exact x1.trans x2.symm
        rw [ha]
        have hb' : t.val + p - 1 + 1 = t.val + p := by omega
        rw [hb', Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
      rwa [hidx i, hidx j] at h1
    have hrot_iter_nc : ∀ (k : ℕ) (f : Fin p → α), f ∈ S_nc → rot^[k] f ∈ S_nc := by
      intro k
      induction k with
      | zero => intro f hf; exact hf
      | succ k ih => intro f hf; rw [Function.iterate_succ_apply']; exact hrot_nc _ (ih f hf)
    have hrot_iter_val : ∀ (k : ℕ) (f : Fin p → α), val (rot^[k] f) = val f := by
      intro k
      induction k with
      | zero => intro f; rfl
      | succ k ih => intro f; rw [Function.iterate_succ_apply', hrot_val, ih]
    have hrot_mod : ∀ (k : ℕ) (f : Fin p → α), rot^[k] f = rot^[k % p] f := by
      intro k f
      funext i
      rw [hrot_iter, hrot_iter]
      congr 1
      apply Fin.ext
      dsimp only []
      have h1 : (i.val + k) % p = (i.val % p + k % p) % p := Nat.add_mod _ _ _
      have h2 : (i.val + k % p) % p = (i.val % p + k % p) % p := by rw [Nat.add_mod, Nat.mod_mod]
      exact h1.trans h2.symm
    let orb : (Fin p → α) → Finset (Fin p → α) := fun f => (Finset.range p).image fun k => rot^[k] f
    have horb_eq : ∀ f g : Fin p → α, g ∈ orb f → orb g = orb f := by
      intro f g hg
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hg
      ext h
      simp only [orb, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨m, _, rfl⟩
        refine ⟨(m + k) % p, Nat.mod_lt _ hp.pos, ?_⟩
        rw [← hrot_mod, Function.iterate_add_apply]
      · rintro ⟨m, _, rfl⟩
        refine ⟨(m + p - k % p) % p, Nat.mod_lt _ hp.pos, ?_⟩
        rw [← Function.iterate_add_apply, hrot_mod]
        have hkm : k % p < p := Nat.mod_lt k hp.pos
        have h1 : ((m + p - k % p) % p + k) % p = m % p := by
          have xa : ((m + p - k % p) % p + k) % p = ((m + p - k % p) % p + k % p) % p := by
            rw [Nat.add_mod, Nat.mod_mod]
          have xb : (m + p - k % p + k % p) % p = ((m + p - k % p) % p + k % p) % p := by
            rw [Nat.add_mod, Nat.mod_mod]
          rw [xa, ← xb]
          have xc : m + p - k % p + k % p = m + p := by omega
          rw [xc, Nat.add_mod_right]
        rw [h1]
        exact (hrot_mod m f).symm
    have horb_card : ∀ f ∈ S_nc, (orb f).card = p := by
      intro f hf
      have hfnc : ¬ ∀ i j : Fin p, f i = f j := (Finset.mem_filter.mp hf).2
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      have hk₁lt : k₁ < p := Finset.mem_range.mp (Finset.mem_coe.mp hk₁)
      have hk₂lt : k₂ < p := Finset.mem_range.mp (Finset.mem_coe.mp hk₂)
      by_contra hne
      have hfix : ∃ d : ℕ, 0 < d ∧ d < p ∧ rot^[d] f = f := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨k₂ - k₁, by omega, by omega, ?_⟩
          have hstep : rot^[k₂ - k₁] (rot^[k₁] f) = rot^[k₂] f := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
          rw [heq] at hstep
          have hback : rot^[p - k₂] (rot^[k₂] f) = f := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hk₂lt), hrot_p]
          calc rot^[k₂ - k₁] f = rot^[k₂ - k₁] (rot^[p - k₂] (rot^[k₂] f)) := by rw [hback]
            _ = rot^[p - k₂] (rot^[k₂ - k₁] (rot^[k₂] f)) := by
                rw [← Function.iterate_add_apply rot (k₂ - k₁) (p - k₂),
                  ← Function.iterate_add_apply rot (p - k₂) (k₂ - k₁), add_comm]
            _ = rot^[p - k₂] (rot^[k₂] f) := by rw [hstep]
            _ = f := hback
        · refine ⟨k₁ - k₂, by omega, by omega, ?_⟩
          have hstep : rot^[k₁ - k₂] (rot^[k₂] f) = rot^[k₁] f := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hgt)]
          rw [← heq] at hstep
          have hback : rot^[p - k₁] (rot^[k₁] f) = f := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hk₁lt), hrot_p]
          calc rot^[k₁ - k₂] f = rot^[k₁ - k₂] (rot^[p - k₁] (rot^[k₁] f)) := by rw [hback]
            _ = rot^[p - k₁] (rot^[k₁ - k₂] (rot^[k₁] f)) := by
                rw [← Function.iterate_add_apply rot (k₁ - k₂) (p - k₁),
                  ← Function.iterate_add_apply rot (p - k₁) (k₁ - k₂), add_comm]
            _ = rot^[p - k₁] (rot^[k₁] f) := by rw [hstep]
            _ = f := hback
      obtain ⟨d, hd0, hdp, hdfix⟩ := hfix
      have _ : Fact p.Prime := ⟨hp⟩
      have hd_ne0 : (d : ZMod p) ≠ 0 := by
        rw [ne_eq, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt hd0 hdp
      let m : ℕ := ((d : ZMod p)⁻¹).val
      have hdm : (d * m) % p = 1 := by
        have hz : ((d * m : ℕ) : ZMod p) = (1 : ZMod p) := by
          push_cast
          dsimp only [m]
          rw [ZMod.natCast_zmod_val, mul_inv_cancel₀ hd_ne0]
        have hval := congrArg ZMod.val hz
        rw [ZMod.val_natCast, ZMod.val_one'' hp.ne_one] at hval
        exact hval
      have hfix_mul : ∀ t : ℕ, rot^[d * t] f = f := by
        intro t
        induction t with
        | zero => simp
        | succ t iht =>
          rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, iht, hdfix]
      have hrot1 : rot f = f := by
        have := hfix_mul m
        rw [hrot_mod, hdm, Function.iterate_one] at this
        exact this
      apply hfnc
      have hall0 : ∀ k : ℕ, ∀ hk : k < p, f ⟨k, hk⟩ = f ⟨0, hp.pos⟩ := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          have hstep := congrFun hrot1 ⟨k, by omega⟩
          dsimp only [rot] at hstep
          have hmod : (k + 1) % p = k + 1 := Nat.mod_eq_of_lt hk
          have heq' : (⟨(k + 1) % p, Nat.mod_lt _ hp.pos⟩ : Fin p) = ⟨k + 1, hk⟩ :=
            Fin.ext hmod
          rw [heq'] at hstep
          exact hstep.trans (ih (by omega))
      intro i j
      exact (hall0 i.val i.isLt).trans (hall0 j.val j.isLt).symm
    rw [← Finset.sum_fiberwise_of_maps_to (t := S_nc.image orb) (g := orb)
      (fun f hf => Finset.mem_image_of_mem orb hf) val]
    refine Finset.sum_eq_zero fun O hO => ?_
    obtain ⟨f₀, hf₀, rfl⟩ := Finset.mem_image.mp hO
    have hfib : S_nc.filter (fun f => orb f = orb f₀) = orb f₀ := by
      ext f
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨_, heq⟩
        rw [← heq]
        exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp.pos, rfl⟩
      · intro hf
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hf
        exact ⟨hrot_iter_nc k f₀ hf₀, horb_eq f₀ _ hf⟩
    rw [hfib]
    have hconst_val : ∀ f ∈ orb f₀, val f = val f₀ := by
      intro f hf
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hf
      exact hrot_iter_val k f₀
    rw [Finset.sum_congr rfl hconst_val, Finset.sum_const, horb_card f₀ hf₀, nsmul_eq_mul,
      CharP.cast_eq_zero K p, zero_mul]
  rw [hconst_eq, hnc_zero, add_zero]

end OMA.KaplanskyFrobeniusTraceH1

open OMA.KaplanskyFrobeniusTraceH1 in
open scoped Classical in
theorem OMA.solution : OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro K _ hnochar0 G _ htfG a ha haug ha0
  let p := ringChar K
  have hch : CharP K p := ringChar.charP K
  have _ : CharP K p := hch
  have hp : p.Prime := by
    rcases CharP.char_is_prime_or_zero K p with hp | hp0
    · exact hp
    · rw [hp0] at hch
      have _ : CharP K 0 := hch
      exact absurd (CharP.charP_to_charZero K) hnochar0
  let Hsub : Subgroup G := Subgroup.closure (a.coeff.support : Set G)
  have hfg : Group.FG Hsub := (Group.fg_iff_subgroup_fg Hsub).mpr ⟨a.coeff.support, rfl⟩
  have htfH : Monoid.IsTorsionFree Hsub := by
    intro x hx hfin
    apply htfG x.1 (fun h => hx (Subtype.ext h))
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, congrArg Subtype.val hpow⟩
  let ι : MonoidAlgebra K Hsub →+* MonoidAlgebra K G :=
    MonoidAlgebra.mapDomainRingHom K Hsub.subtype
  have hι_inj : Function.Injective ι :=
    MonoidAlgebra.mapDomain_injective Subtype.val_injective
  let b : MonoidAlgebra K Hsub :=
    ∑ g ∈ a.coeff.support.attach,
      MonoidAlgebra.single ⟨g.1, Subgroup.subset_closure g.2⟩ (a.coeff g.1)
  have hιb : ι b = a := by
    dsimp only [b, ι]
    rw [map_sum]
    have hterm : ∀ g ∈ a.coeff.support.attach,
        MonoidAlgebra.mapDomainRingHom K Hsub.subtype
          (MonoidAlgebra.single ⟨g.1, Subgroup.subset_closure g.2⟩ (a.coeff g.1)) =
        MonoidAlgebra.single g.1 (a.coeff g.1) := by
      intro g _
      exact MonoidAlgebra.mapDomain_single
    rw [Finset.sum_congr rfl hterm, Finset.sum_attach a.coeff.support
      (fun g => MonoidAlgebra.single g (a.coeff g))]
    exact (coeff_eq_sum_single a).symm
  have hb : IsIdempotentElem b := by
    apply hι_inj
    rw [map_mul, hιb, ha.eq]
  have hb0 : b ≠ 0 := by
    intro h0
    apply ha0
    rw [← hιb, h0, map_zero]
  have haugb : (MonoidAlgebra.lift K K Hsub (1 : Hsub →* K) : MonoidAlgebra K Hsub →+* K) b = 0 := by
    have hcomp : ∀ x : MonoidAlgebra K Hsub,
        (MonoidAlgebra.lift K K Hsub (1 : Hsub →* K) : MonoidAlgebra K Hsub →+* K) x =
        (MonoidAlgebra.lift K K G (1 : G →* K) : MonoidAlgebra K G →+* K) (ι x) := by
      intro x
      conv_lhs => rw [coeff_eq_sum_single x]
      conv_rhs => rw [coeff_eq_sum_single x]
      rw [map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      change (MonoidAlgebra.lift K K Hsub (1 : Hsub →* K)) (MonoidAlgebra.single h (x.coeff h)) =
        (MonoidAlgebra.lift K K G (1 : G →* K)) (MonoidAlgebra.mapDomain Hsub.subtype (MonoidAlgebra.single h (x.coeff h)))
      rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single,
        MonoidHom.one_apply, MonoidHom.one_apply]
    rw [hcomp b, hιb, haug]
  have hnuH : ¬ UniqueProds Hsub := by
    intro hU
    let _ : UniqueProds Hsub := hU
    have hmul0 : b * (1 - b) = 0 := by
      rw [mul_sub, mul_one, hb.eq, sub_self]
    rcases mul_eq_zero.mp hmul0 with h0 | h1b
    · exact hb0 h0
    · have haug1 : (MonoidAlgebra.lift K K Hsub (1 : Hsub →* K) : MonoidAlgebra K Hsub →+* K)
          (1 - b) = 1 := by
        rw [map_sub, map_one, haugb, sub_zero]
      rw [h1b, map_zero] at haug1
      exact zero_ne_one haug1
  have hcard : 3 ≤ b.coeff.support.card := support_card_ge_three htfH hb haugb hb0
  have htr : (b.coeff 1) ^ p = b.coeff 1 := frobenius_zalesskii_trace hp hch htfH hb
  exact ⟨p, hp, hch, Hsub, inferInstance, hfg, htfH, hnuH, b, hb, haugb, hb0, hcard, htr⟩
