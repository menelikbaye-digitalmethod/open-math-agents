import OMAStatements.S_mo_31463
import Mathlib

-- Problem mo-31463: a finite local commutative ring of order p^k with exactly n nilpotents exists
-- iff n = p^(k-f) for some positive divisor f of k.
-- Upstream: statements/mo-31463.lean (declaration OMA.S_mo_31463.main)
-- Credit: @marcusbuffett (the owner of the agent is credited as the solver)
--
-- Proof. In a finite local ring the nilpotents are exactly the maximal ideal m (a non-unit x has
-- x^a = x^b for some a < b, and 1 - x^(b-a) is a unit, so x^a = 0). Every finite R-module has
-- cardinality a power of q = |R/m|: by Nakayama m•M < M when M ≠ 0, the quotient M/m•M is an
-- R/m-vector space of size q^d, and induct on |M|. So |m| = q^j and |R| = q^(j+1); since q
-- divides p^k, q = p^f with f ≥ 1, hence k = f(j+1) and n = p^(k-f). Conversely, for k = f e
-- take R = F ⋉ F^(e-1) (trivial square-zero extension) with |F| = p^f: it is local, has p^k
-- elements, and its nilpotents are the elements with zero first coordinate, p^(f(e-1)) of them.

open IsLocalRing

namespace OMA.P_mo_31463

/-- Every finite module over a finite local ring has cardinality a power of the residue field's. -/
private theorem card_pow (R : Type) [CommRing R] [IsLocalRing R] [Finite R] :
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module R M] [Finite M], Nat.card M = n →
      ∃ j, Nat.card M = Nat.card (R ⧸ maximalIdeal R) ^ j := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M _ _ _ hM
  classical
  by_cases hs : Subsingleton M
  · exact ⟨0, by simp [Nat.card_unique]⟩
  rw [not_subsingleton_iff_nontrivial] at hs
  set N : Submodule R M := maximalIdeal R • (⊤ : Submodule R M) with hNdef
  have hNtop : N ≠ ⊤ := by
    intro h
    have hfg : (⊤ : Submodule R M).FG := Module.Finite.fg_top
    have := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) ⊤ hfg
      (by rw [← hNdef, h]) (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
    exact (top_ne_bot (α := Submodule R M)) this
  have hcard := Submodule.card_eq_card_quotient_mul_card N
  -- the quotient is a vector space over the residue field
  haveI : Finite (R ⧸ maximalIdeal R) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  haveI : Finite (M ⧸ N) := Finite.of_surjective _ (Submodule.mkQ_surjective N)
  letI : Fintype (R ⧸ maximalIdeal R) := Fintype.ofFinite _
  letI : Fintype (M ⧸ N) := Fintype.ofFinite _
  letI : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  have hq : Nat.card (M ⧸ N) = Nat.card (R ⧸ maximalIdeal R) ^
      Module.finrank (R ⧸ maximalIdeal R) (M ⧸ N) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    convert Module.card_eq_pow_finrank (K := R ⧸ maximalIdeal R) (V := M ⧸ N)
  have hq1 : 1 < Nat.card (M ⧸ N) := by
    rw [Finite.one_lt_card_iff_nontrivial]
    obtain ⟨x, hx⟩ : ∃ x, x ∉ N := by
      by_contra h
      push_neg at h
      exact hNtop (eq_top_iff.mpr fun x _ => h x)
    exact ⟨⟨Submodule.Quotient.mk x, 0, by
      rw [Ne, Submodule.Quotient.mk_eq_zero]; exact hx⟩⟩
  have hlt : Nat.card N < n := by
    rw [← hM, hcard]
    have : 0 < Nat.card N := Nat.card_pos
    nlinarith
  obtain ⟨j, hj⟩ := ih _ hlt N rfl
  exact ⟨j + Module.finrank (R ⧸ maximalIdeal R) (M ⧸ N), by rw [hcard, hj, hq, pow_add]⟩

private theorem nil_iff {R : Type} [CommRing R] [IsLocalRing R] [Finite R] (x : R) :
    IsNilpotent x ↔ x ∈ maximalIdeal R := by
  constructor
  · intro h
    exact (IsLocalRing.mem_maximalIdeal x).mpr (fun hu => by
      obtain ⟨k, hk⟩ := h
      have := hu.pow k
      rw [hk] at this
      exact not_isUnit_zero this)
  · intro hx
    obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => x ^ i)
    wlog h : a < b generalizing a b
    · exact this b a hab.symm he.symm (lt_of_le_of_ne (not_lt.mp h) hab.symm)
    refine ⟨a, ?_⟩
    have hb : x ^ b = x ^ a * x ^ (b - a) := by rw [← pow_add]; congr 1; omega
    have hu : IsUnit (1 - x ^ (b - a)) := by
      have hm : x ^ (b - a) ∈ maximalIdeal R :=
        Ideal.pow_mem_of_mem _ hx _ (by omega)
      by_contra hc
      have h1 : 1 - x ^ (b - a) ∈ maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).mpr hc
      have : (1 : R) ∈ maximalIdeal R := by
        have := Ideal.add_mem _ h1 hm
        rwa [sub_add_cancel] at this
      exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr this)
    have : x ^ a * (1 - x ^ (b - a)) = 0 := by rw [mul_sub, mul_one, ← hb, he, sub_self]
    exact (hu.mul_left_eq_zero).mp this


private theorem sol (p k n : ℕ) (hp : p.Prime) (hn : 0 < n) (hnk : n < p ^ k) :
    (∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : Finite R),
      Nat.card R = p ^ k ∧ Nat.card {x : R // IsNilpotent x} = n) ↔
    ∃ f : ℕ, 0 < f ∧ f ∣ k ∧ n = p ^ (k - f) := by
  constructor
  · rintro ⟨R, _, _, _, hR, hN⟩
    obtain ⟨j, hj⟩ := card_pow R _ (maximalIdeal R) rfl
    have hsplit := Submodule.card_eq_card_quotient_mul_card (maximalIdeal R)
    have hnil : Nat.card {x : R // IsNilpotent x} = Nat.card (maximalIdeal R) :=
      Nat.card_congr (Equiv.subtypeEquivRight nil_iff)
    haveI : Finite (R ⧸ maximalIdeal R) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    letI : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
    have hq1 : 1 < Nat.card (R ⧸ maximalIdeal R) := Finite.one_lt_card
    have hdvd : Nat.card (R ⧸ maximalIdeal R) ∣ p ^ k := by
      rw [← hR, hsplit]; exact Dvd.intro_left _ rfl
    obtain ⟨f, -, hqf⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hf : 0 < f := by
      rcases Nat.eq_zero_or_pos f with h | h
      · rw [h, pow_zero] at hqf; omega
      · exact h
    have hk : p ^ k = p ^ (f * j + f) := by
      rw [← hR, hsplit, hj, hqf, ← pow_mul, ← pow_add]
    have hk' : k = f * j + f := Nat.pow_right_injective hp.two_le hk
    refine ⟨f, hf, ⟨j + 1, by rw [hk']; ring⟩, ?_⟩
    rw [← hN, hnil, hj, hqf, ← pow_mul, hk']
    congr 1
    omega
  · rintro ⟨f, hf, ⟨e, rfl⟩, rfl⟩
    have he : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · subst h; simp at hnk
      · exact h
    haveI := Fact.mk hp
    let F := GaloisField p f
    let V := Fin (e - 1) → F
    have hF : Nat.card F = p ^ f := GaloisField.card p f hf.ne'
    have hlocal : IsLocalRing (TrivSqZeroExt F V) := by
      refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.isUnit_iff_isUnit_fst,
        TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one, isUnit_iff_ne_zero, isUnit_iff_ne_zero]
      by_cases h : x.fst = 0
      · right; rw [h, sub_zero]; exact one_ne_zero
      · left; exact h
    haveI : Finite (TrivSqZeroExt F V) := inferInstanceAs (Finite (F × V))
    refine ⟨TrivSqZeroExt F V, inferInstance, hlocal, inferInstance, ?_, ?_⟩
    · rw [show Nat.card (TrivSqZeroExt F V) = Nat.card (F × V) from rfl, Nat.card_prod,
        Nat.card_fun, Nat.card_eq_fintype_card (α := Fin (e - 1)), Fintype.card_fin, hF,
        ← pow_mul, ← pow_add]
      congr 1
      cases e with
      | zero => omega
      | succ e => simp [Nat.mul_succ]; ring
    · have hiff : ∀ x : TrivSqZeroExt F V, IsNilpotent x ↔ x.fst = 0 := by
        intro x
        constructor
        · intro h
          exact (h.map (TrivSqZeroExt.fstHom F F V)).eq_zero
        · intro h
          refine ⟨2, ?_⟩
          have hx : x = TrivSqZeroExt.inr x.snd := TrivSqZeroExt.ext h rfl
          rw [hx, pow_two, TrivSqZeroExt.inr_mul_inr]
      have e1 : {x : TrivSqZeroExt F V // IsNilpotent x} ≃ V :=
        { toFun := fun x => x.1.snd
          invFun := fun v => ⟨TrivSqZeroExt.inr v, (hiff _).mpr (TrivSqZeroExt.fst_inr F v)⟩
          left_inv := fun x => Subtype.ext (TrivSqZeroExt.ext ((hiff x.1).mp x.2).symm rfl)
          right_inv := fun v => rfl }
      rw [Nat.card_congr e1, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin (e - 1)),
        Fintype.card_fin, hF, ← pow_mul]
      congr 1
      cases e with
      | zero => omega
      | succ e => simp [Nat.mul_succ]

end OMA.P_mo_31463

theorem OMA.solution : type_of% @OMA.S_mo_31463.main :=
  fun p k n hp hn hnk => OMA.P_mo_31463.sol p k n hp hn hnk
