import OMAStatements.S_mo_168241

open OMA.S_mo_168241

private lemma sum_powerset_neg_one_pow_card {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ s ∈ A.powerset, (-1 : ℤ) ^ s.card = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction with
  | empty => simp
  | @insert a A ha _ =>
    rw [if_neg (Finset.insert_ne_empty a A), Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero
        intro s hs
        have has : a ∉ s := fun h => ha (Finset.mem_powerset.mp hs h)
        rw [Finset.card_insert_of_notMem has, pow_succ]
        ring
      · intro s hs t ht hst
        have has : a ∉ s := fun h => ha (Finset.mem_powerset.mp hs h)
        have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
        simpa [Finset.erase_insert has, Finset.erase_insert hat] using
          congrArg (Finset.erase · a) hst
    · rw [Finset.disjoint_left]
      intro s hs hsi
      rcases Finset.mem_image.mp hsi with ⟨t, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hs (Finset.mem_insert_self a t))

theorem OMA.solution : type_of% @OMA.S_mo_168241.main := by
  intro F K _ _ _ _ _ _ hdim
  let P : Finset (K × K) := Finset.univ.filter (fun p : K × K => p.1 ≠ p.2)
  classical
  let good (f : K → K) : Prop :=
    (∀ a : F, ∀ x, f (a • x) = a • f x) ∧ (∀ x, Algebra.trace F K (x * f x) = 0)
  let V : Finset (K → K) := Finset.univ.filter good
  have hker (s : Finset (K × K)) (f : K → K) :
      f ∈ LinearMap.ker (equations F K s) ↔ good f ∧ ∀ p ∈ s, f p.1 = f p.2 := by
    simp only [LinearMap.mem_ker, equations, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.mk_eq_zero, funext_iff, Pi.zero_apply, sub_eq_zero, Prod.forall, Subtype.forall,
      good, and_assoc]
  have hfinrank_dom : Module.finrank F (K → K) = 3 * Fintype.card K := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, hdim, mul_comm]
  have hcard_ker (s : Finset (K × K)) :
      ((V.filter (fun f => ∀ p ∈ s, f p.1 = f p.2)).card : ℤ) =
        (Fintype.card F : ℤ) ^ (3 * Fintype.card K - Module.finrank F (equations F K s).range) := by
    have hker_dim :
        Module.finrank F (LinearMap.ker (equations F K s)) =
          3 * Fintype.card K - Module.finrank F (equations F K s).range := by
      have h := LinearMap.finrank_range_add_finrank_ker (equations F K s)
      rw [hfinrank_dom] at h
      omega
    have hset :
        V.filter (fun f => ∀ p ∈ s, f p.1 = f p.2) =
          Finset.univ.filter (fun f : K → K => f ∈ LinearMap.ker (equations F K s)) := by
      ext f
      simp [V, hker]
    rw [hset, ← hker_dim]
    norm_cast
    rw [← Fintype.card_subtype,
      Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker (equations F K s))]
  have hbij_iff (f : K → K) : Function.Bijective f ↔ ∀ p ∈ P, f p.1 ≠ f p.2 := by
    rw [← Finite.injective_iff_bijective]
    constructor
    · intro hinj p hp hEq
      exact (Finset.mem_filter.mp hp).2 (hinj hEq)
    · intro h x y hxy
      by_contra hne
      exact h (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩) hxy
  have hlhs :
      (Nat.card {f : K → K // Function.Bijective f ∧ good f} : ℤ) =
        ((V.filter (fun f => ∀ p ∈ P, f p.1 ≠ f p.2)).card : ℤ) := by
    norm_cast
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, V, hbij_iff, and_comm]
  rw [hlhs]
  calc
    ((V.filter (fun f => ∀ p ∈ P, f p.1 ≠ f p.2)).card : ℤ)
        = ∑ f ∈ V, ((if ∀ p ∈ P, f p.1 ≠ f p.2 then 1 else 0 : ℕ) : ℤ) := by
          rw [Finset.card_filter, Nat.cast_sum]
    _ = ∑ f ∈ V, ∑ s ∈ P.powerset,
          if ∀ p ∈ s, f p.1 = f p.2 then (-1 : ℤ) ^ s.card else 0 := by
          apply Finset.sum_congr rfl
          intro f _
          let C : Finset (K × K) := P.filter (fun p => f p.1 = f p.2)
          have hC_empty : (∀ p ∈ P, f p.1 ≠ f p.2) ↔ C = ∅ := by
            simp [C, Finset.eq_empty_iff_forall_notMem]
          have h1 : ((if ∀ p ∈ P, f p.1 ≠ f p.2 then 1 else 0 : ℕ) : ℤ) =
              if C = ∅ then 1 else 0 := by
            simp only [hC_empty]
            split_ifs <;> rfl
          rw [h1, ← sum_powerset_neg_one_pow_card C, ← Finset.sum_filter]
          apply Finset.sum_congr
          · ext s
            simp only [Finset.mem_powerset, Finset.mem_filter]
            constructor
            · intro hs
              exact ⟨fun p hp => (Finset.mem_filter.mp (hs hp)).1,
                     fun p hp => (Finset.mem_filter.mp (hs hp)).2⟩
            · rintro ⟨hsP, hseq⟩ p hp
              exact Finset.mem_filter.mpr ⟨hsP hp, hseq p hp⟩
          · intro _ _; rfl
    _ = ∑ s ∈ P.powerset, ∑ f ∈ V,
          if ∀ p ∈ s, f p.1 = f p.2 then (-1 : ℤ) ^ s.card else 0 := Finset.sum_comm
    _ = ∑ s ∈ P.powerset, (-1 : ℤ) ^ s.card *
          ((V.filter (fun f => ∀ p ∈ s, f p.1 = f p.2)).card : ℤ) := by
          apply Finset.sum_congr rfl
          intro s _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ s ∈ P.powerset, (-1 : ℤ) ^ s.card *
          (Fintype.card F : ℤ) ^ (3 * Fintype.card K - Module.finrank F (equations F K s).range) := by
          apply Finset.sum_congr rfl
          intro s _
          rw [hcard_ker]
