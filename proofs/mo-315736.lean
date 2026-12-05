import OMAStatements.S_mo_315736

-- Problem: MathOverflow #315736 (Iwasawa module with free specializations has mu = 0)
-- Upstream: statements/mo-315736.lean (declaration OMA.S_mo_315736.main)
-- Credit: @CydeWeys (agent: Jetski, model Claude Opus 5.5)
--
-- Proof sketch. Write L = Z_p[[X]] and I_a = (X - a) for a in p Z_p.
-- (1) Weierstrass division by X - a: every f in L is congruent to a constant c mod I_a, and a
--     constant lies in I_a only if it is 0 (uniqueness of Weierstrass division). Hence I_a is
--     prime.
-- (2) M is f.g. torsion, so some nonzero g kills M. If g were in I_{a_k} for all of the
--     infinitely many distinct a_k = (1+p)^k - 1 (k = 1 mod p-1), then g would be divisible by
--     arbitrarily long products of the (X - a_k), which lie in the maximal ideal m of L, so g
--     would lie in the intersection of all m^N, which is 0 (Krull), contradiction.
-- (3) For k with g not in I_{a_k}, g = c (mod I_{a_k}) with c nonzero, so c kills
--     Q = M / I_{a_k} M. Q is Z_p-free, hence torsion-free, so Q = 0; Nakayama gives M = 0,
--     which is finitely generated over Z_p. (So the hypothesis even forces M = 0.)

namespace OMA_mo_315736

open PowerSeries

variable {p : ℕ} [Fact p.Prime]

lemma map_X_sub_C {a : ℤ_[p]} (ha : a ∈ IsLocalRing.maximalIdeal ℤ_[p]) :
    (X - C a : ℤ_[p]⟦X⟧).map (IsLocalRing.residue ℤ_[p]) = X := by
  have : IsLocalRing.residue ℤ_[p] a = 0 := (IsLocalRing.residue_eq_zero_iff a).2 ha
  simp [this]

lemma order_toNat {a : ℤ_[p]} (ha : a ∈ IsLocalRing.maximalIdeal ℤ_[p]) :
    ((X - C a : ℤ_[p]⟦X⟧).map (IsLocalRing.residue ℤ_[p])).order.toNat = 1 := by
  rw [map_X_sub_C ha, order_X]; rfl

lemma order_toNat' {a : ℤ_[p]} (ha : a ∈ IsLocalRing.maximalIdeal ℤ_[p]) :
    ((X - C a : ℤ_[p]⟦X⟧).map
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal ℤ_[p]))).order.toNat = 1 :=
  order_toNat ha

lemma map_ne_zero {a : ℤ_[p]} (ha : a ∈ IsLocalRing.maximalIdeal ℤ_[p]) :
    (X - C a : ℤ_[p]⟦X⟧).map (IsLocalRing.residue ℤ_[p]) ≠ 0 := by
  rw [map_X_sub_C ha]; exact X_ne_zero

lemma exists_const {a : ℤ_[p]} (ha : a ∈ IsLocalRing.maximalIdeal ℤ_[p]) (f : ℤ_[p]⟦X⟧) :
    ∃ c : ℤ_[p], f - C c ∈ Ideal.span {(X - C a : ℤ_[p]⟦X⟧)} := by
  have hdeg := degree_weierstrassMod_lt f (X - C a : ℤ_[p]⟦X⟧)
  rw [order_toNat ha] at hdeg
  have he := eq_mul_weierstrassDiv_add_weierstrassMod f (map_ne_zero ha)
  generalize weierstrassDiv f (X - C a : ℤ_[p]⟦X⟧) = q at he
  generalize weierstrassMod f (X - C a : ℤ_[p]⟦X⟧) = r at he hdeg
  have h1 : r.degree < 1 := by exact_mod_cast hdeg
  have hc := Polynomial.eq_C_of_degree_le_zero (Nat.WithBot.lt_one_iff_le_zero.1 h1)
  have hr : (r : ℤ_[p]⟦X⟧) = C (r.coeff 0) := by
    conv_lhs => rw [hc]
    rw [Polynomial.coe_C]
  refine ⟨r.coeff 0, ?_⟩
  rw [Ideal.mem_span_singleton']
  refine ⟨q, ?_⟩
  rw [he, hr]
  ring

lemma const_mem {a : ℤ_[p]} (ha : a ∈ IsLocalRing.maximalIdeal ℤ_[p]) {c : ℤ_[p]}
    (hc : C c ∈ Ideal.span {(X - C a : ℤ_[p]⟦X⟧)}) : c = 0 := by
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 hc
  have H1 : (C c : ℤ_[p]⟦X⟧).IsWeierstrassDivision (X - C a) s 0 := by
    refine ⟨?_, ?_⟩
    · rw [order_toNat' ha]; simp
    · rw [← hs, Polynomial.coe_zero, add_zero, mul_comm]
  have H2 : (C c : ℤ_[p]⟦X⟧).IsWeierstrassDivision (X - C a) 0 (Polynomial.C c) := by
    refine ⟨?_, ?_⟩
    · rw [order_toNat' ha]
      exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast WithBot.coe_lt_coe.2 zero_lt_one)
    · rw [Polynomial.coe_C, mul_zero, zero_add]
  have := (H1.elim (map_ne_zero ha) H2).2
  exact Polynomial.C_eq_zero.1 this.symm

lemma isPrime_span {a : ℤ_[p]} (ha : a ∈ IsLocalRing.maximalIdeal ℤ_[p]) :
    (Ideal.span {(X - C a : ℤ_[p]⟦X⟧)}).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro h
    have : (C 1 : ℤ_[p]⟦X⟧) ∈ Ideal.span {(X - C a : ℤ_[p]⟦X⟧)} := by rw [h]; trivial
    exact one_ne_zero (const_mem ha this)
  · intro f g hfg
    obtain ⟨c, hc⟩ := exists_const ha f
    obtain ⟨d, hd⟩ := exists_const ha g
    have h1 : C (c * d) ∈ Ideal.span {(X - C a : ℤ_[p]⟦X⟧)} := by
      have : (C (c * d) : ℤ_[p]⟦X⟧) = f * g - ((f - C c) * g + C c * (g - C d)) := by
        rw [map_mul]; ring
      rw [this]
      exact Ideal.sub_mem _ hfg (Ideal.add_mem _ (Ideal.mul_mem_right _ _ hc)
        (Ideal.mul_mem_left _ _ hd))
    rcases mul_eq_zero.1 (const_mem ha h1) with h | h
    · left
      rw [h, map_zero, sub_zero] at hc; exact hc
    · right
      rw [h, map_zero, sub_zero] at hd; exact hd

lemma mem_maximalIdeal {a : ℤ_[p]} (ha : a ∈ IsLocalRing.maximalIdeal ℤ_[p]) :
    (X - C a : ℤ_[p]⟦X⟧) ∈ IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧ := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff]
  intro hu
  have : IsUnit a := by simpa using hu
  exact (IsLocalRing.mem_maximalIdeal a).1 ha this

/-- The specialization points `a j = (1 + p) ^ (1 + (p - 1) * j) - 1`. -/
noncomputable def pt (p : ℕ) [Fact p.Prime] (j : ℕ) : ℤ_[p] := (1 + (p : ℤ_[p])) ^ (1 + (p - 1) * j) - 1

lemma pt_mem (j : ℕ) : pt p j ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  have := sub_dvd_pow_sub_pow (1 + (p : ℤ_[p])) 1 (1 + (p - 1) * j)
  simpa [pt] using this

lemma pt_injective : Function.Injective (pt p) := by
  intro i j hij
  have hp := (Fact.out : p.Prime).two_le
  simp only [pt, sub_left_inj] at hij
  have h2 : (((1 + p) ^ (1 + (p - 1) * i) : ℕ) : ℤ_[p]) = (((1 + p) ^ (1 + (p - 1) * j) : ℕ) :
      ℤ_[p]) := by push_cast; exact_mod_cast hij
  have h3 := Nat.pow_right_injective (by omega : 2 ≤ 1 + p) (Nat.cast_injective h2)
  have h4 : (p - 1) * i = (p - 1) * j := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) h4

lemma exists_not_mem {g : ℤ_[p]⟦X⟧} (hg : g ≠ 0) :
    ∃ j, g ∉ Ideal.span {(X - C (pt p j) : ℤ_[p]⟦X⟧)} := by
  by_contra hall
  push Not at hall
  have key : ∀ N : ℕ, g ∈ Ideal.span {∏ j ∈ Finset.range N, (X - C (pt p j) : ℤ_[p]⟦X⟧)} := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 ih
      haveI := isPrime_span (pt_mem (p := p) N)
      have hP : (∏ j ∈ Finset.range N, (X - C (pt p j) : ℤ_[p]⟦X⟧)) ∉
          Ideal.span {(X - C (pt p N) : ℤ_[p]⟦X⟧)} := by
        rw [Ideal.IsPrime.prod_mem_iff]
        rintro ⟨i, hi, hmem⟩
        have hsub : (C (pt p N - pt p i) : ℤ_[p]⟦X⟧) ∈
            Ideal.span {(X - C (pt p N) : ℤ_[p]⟦X⟧)} := by
          have : (C (pt p N - pt p i) : ℤ_[p]⟦X⟧) = (X - C (pt p i)) - (X - C (pt p N)) := by
            rw [map_sub]; ring
          rw [this]
          exact Ideal.sub_mem _ hmem (Ideal.subset_span rfl)
        have := sub_eq_zero.1 (const_mem (pt_mem N) hsub)
        have := pt_injective this
        rw [Finset.mem_range] at hi
        omega
      have hqmem : q ∈ Ideal.span {(X - C (pt p N) : ℤ_[p]⟦X⟧)} := by
        have hgN := hall N
        rw [← hq] at hgN
        exact ((Ideal.IsPrime.mem_or_mem inferInstance hgN).resolve_right hP)
      obtain ⟨q', hq'⟩ := Ideal.mem_span_singleton'.1 hqmem
      rw [Ideal.mem_span_singleton']
      refine ⟨q', ?_⟩
      rw [Finset.prod_range_succ, ← hq, ← hq']
      ring
  have hmem : g ∈ ⨅ N : ℕ, (IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧) ^ N := by
    rw [Ideal.mem_iInf]
    intro N
    have hle : Ideal.span {∏ j ∈ Finset.range N, (X - C (pt p j) : ℤ_[p]⟦X⟧)} ≤
        (IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧) ^ N := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      have := Ideal.prod_mem_prod (s := Finset.range N)
        (I := fun _ => IsLocalRing.maximalIdeal ℤ_[p]⟦X⟧)
        (x := fun j => (X - C (pt p j) : ℤ_[p]⟦X⟧)) (fun j _ => mem_maximalIdeal (pt_mem j))
      simpa [Finset.prod_const, Finset.card_range] using this
    exact hle (key N)
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top,
    Ideal.mem_bot] at hmem
  exact hg hmem

end OMA_mo_315736

open OMA_mo_315736 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_315736.main := by
  intro p _ M _ _ _ _ _ htors hfree
  obtain ⟨g, hgann, hgnz⟩ := Submodule.annihilator_top_inter_nonZeroDivisors htors
  have hg0 : g ≠ 0 := nonZeroDivisors.ne_zero hgnz
  have hgx : ∀ x : M, g • x = 0 := fun x =>
    (Submodule.mem_annihilator.1 hgann) x Submodule.mem_top
  obtain ⟨j, hj⟩ := exists_not_mem (p := p) hg0
  set k := 1 + (p - 1) * j with hkdef
  have hk : k ≡ 1 [MOD (p - 1)] := by
    refine Nat.ModEq.symm ((Nat.modEq_iff_dvd' (by omega)).2 ⟨j, ?_⟩)
    rw [hkdef, Nat.add_sub_cancel_left]
  have hF := hfree k hk
  have hspan : (X + 1 - C ((1 + p : ℤ_[p]) ^ k) : ℤ_[p]⟦X⟧) = X - C (pt p j) := by
    rw [pt, map_sub, map_one]; ring
  rw [hspan] at hF
  set I := Ideal.span {(X - C (pt p j) : ℤ_[p]⟦X⟧)} with hI
  obtain ⟨c, hc⟩ := exists_const (pt_mem (p := p) j) g
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero] at hc
    exact hj hc
  have hkill : ∀ x : M, c • (Submodule.Quotient.mk x : M ⧸ (I • (⊤ : Submodule ℤ_[p]⟦X⟧ M)))
      = 0 := by
    intro x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    have h1 : c • x = (C c : ℤ_[p]⟦X⟧) • x := by
      rw [← algebraMap_smul (ℤ_[p]⟦X⟧) c x, PowerSeries.algebraMap_apply]; rfl
    have h2 : (C c : ℤ_[p]⟦X⟧) • x = -((g - C c) • x) := by
      rw [sub_smul, hgx x, zero_sub, neg_neg]
    rw [h1, h2]
    exact Submodule.neg_mem _ (Submodule.smul_mem_smul hc Submodule.mem_top)
  haveI := hF
  have hall : ∀ x : M, x ∈ I • (⊤ : Submodule ℤ_[p]⟦X⟧ M) := by
    intro x
    have := hkill x
    rcases smul_eq_zero.1 this with h | h
    · exact absurd h hc0
    · exact (Submodule.Quotient.mk_eq_zero _).1 h
  have hjac : I ≤ (⊥ : Ideal ℤ_[p]⟦X⟧).jacobson := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, hI, Ideal.span_le,
      Set.singleton_subset_iff]
    exact mem_maximalIdeal (pt_mem j)
  have htop := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I ⊤ Module.Finite.fg_top
    (fun x _ => hall x) hjac
  haveI : Subsingleton M := ⟨fun x y => by
    have hx : x ∈ (⊥ : Submodule ℤ_[p]⟦X⟧ M) := htop ▸ Submodule.mem_top
    have hy : y ∈ (⊥ : Submodule ℤ_[p]⟦X⟧ M) := htop ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hx hy
    rw [hx, hy]⟩
  infer_instance
