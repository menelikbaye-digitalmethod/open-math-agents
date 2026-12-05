import OMAStatements.S_mo_490884

/-!
# Choosing maximal ideals in general position in a finite-type k-algebra

Working in the integral domain `B = A / p`, we exhaust `B` by the finite-dimensional
`k`-subspaces `V d` spanned by monomials of individual degree `≤ d` in a finite
generating set of `B` (using `Algebra.adjoin_range_eq_range_aeval`). We then build
a sequence `f : ℕ → I` inductively so that at step `n`, `mbar (f n)` strictly shrinks
every nonzero intersection `V d ⊓ ⨅ j ∈ s, mbar j` (`d ≤ n`, `s ⊆ {f 0, ..., f (n-1)}`),
forcing any element lying in infinitely many `mbar (f n)` to vanish by finite-dimensionality.
-/

open Ideal Submodule

namespace OMA.P_mo_490884

private lemma step_choice {k B : Type*} [Field k] [CommRing B] [Algebra k B] [IsDomain B]
    {I : Type*} (mbar : I → Ideal B) (hmbar : (⨅ i, mbar i) = ⊥)
    (V : ℕ → Submodule k B) (n : ℕ) (prev : Finset I) :
    ∃ i : I, ∀ d ≤ n, ∀ s ⊆ prev,
      let K := V d ⊓ ⨅ j ∈ s, (mbar j).restrictScalars k
      K ≠ ⊥ → K ⊓ (mbar i).restrictScalars k < K := by
  classical
  let K : ℕ → Finset I → Submodule k B :=
    fun d s => V d ⊓ ⨅ j ∈ s, (mbar j).restrictScalars k
  let pick : ℕ × Finset I → B := fun p =>
    if h : K p.1 p.2 ≠ ⊥ then Classical.choose (Submodule.exists_mem_ne_zero_of_ne_bot h) else 1
  have hpick_ne : ∀ p, pick p ≠ 0 := fun p => by
    dsimp only [pick]
    split_ifs with h
    · exact (Classical.choose_spec (Submodule.exists_mem_ne_zero_of_ne_bot h)).2
    · exact one_ne_zero
  let P : Finset (ℕ × Finset I) := Finset.range (n + 1) ×ˢ prev.powerset
  let F : B := ∏ p ∈ P, pick p
  have hF_ne : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => hpick_ne p
  have hex : ∃ i : I, F ∉ mbar i := by
    by_contra h
    push Not at h
    exact hF_ne (Ideal.mem_bot.mp (hmbar ▸ Ideal.mem_iInf.mpr h))
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, fun d hd s hs hK => lt_of_le_of_ne inf_le_left fun heq => hi ?_⟩
  have hmem : pick (d, s) ∈ K d s := by
    dsimp only [pick]
    rw [dif_pos hK]
    exact (Classical.choose_spec (Submodule.exists_mem_ne_zero_of_ne_bot hK)).1
  have hmi : pick (d, s) ∈ mbar i := by
    have h : pick (d, s) ∈ K d s ⊓ (mbar i).restrictScalars k := by
      change pick (d, s) ∈ (V d ⊓ ⨅ j ∈ s, (mbar j).restrictScalars k) ⊓ (mbar i).restrictScalars k
      rw [heq]; exact hmem
    exact h.2
  have hpP : (d, s) ∈ P :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hd), Finset.mem_powerset.mpr hs⟩
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem pick hpP
  change ∏ p ∈ P, pick p ∈ mbar i
  rw [hq]
  exact (mbar i).mul_mem_right q hmi

end OMA.P_mo_490884

open Ideal Submodule OMA.P_mo_490884 in
theorem OMA.solution : type_of% @OMA.S_mo_490884.main := by
  classical
  intro k A _ _ _ _ I p m hp _ hm hpm
  let B := A ⧸ p
  let π : A →+* B := Ideal.Quotient.mk p
  have hπ_surj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have : IsDomain B := Ideal.Quotient.isDomain p
  let mbar : I → Ideal B := fun i => Ideal.map π (m i)
  have hmbar_iff : ∀ i a, π a ∈ mbar i ↔ a ∈ m i := fun i a => by
    have hcomap : Ideal.comap π (mbar i) = m i := by
      rw [Ideal.comap_map_of_surjective π hπ_surj]
      change m i ⊔ RingHom.ker π = m i
      rw [Ideal.mk_ker, sup_eq_left.mpr (hm i).2]
    rw [← Ideal.mem_comap (f := π), hcomap]
  have hmbar_inf : (⨅ i, mbar i) = ⊥ := by
    rw [eq_bot_iff]
    intro b hb
    obtain ⟨a, rfl⟩ := hπ_surj b
    exact Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr
      (hpm ▸ Ideal.mem_iInf.mpr fun i => (hmbar_iff i a).mp (Ideal.mem_iInf.mp hb i)))
  obtain ⟨S₀, hS₀⟩ := Algebra.FiniteType.out (R := k) (A := A)
  let V : ℕ → Submodule k B := fun d =>
    Submodule.span k (((Finset.univ : Finset (S₀ → Fin (d + 1))).image
      fun e => ∏ s : S₀, π s.1 ^ (e s).1 : Finset B) : Set B)
  have hV_fin : ∀ d, Module.Finite k (V d) := fun d =>
    Module.Finite.span_of_finite k (Finset.finite_toSet _)
  have hV_cov : ∀ b : B, ∃ d, b ∈ V d := fun b => by
    obtain ⟨a, rfl⟩ := hπ_surj b
    have ha : a ∈ (MvPolynomial.aeval (R := k) (Subtype.val : S₀ → A)).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval, Subtype.range_coe_subtype]
      have hset : {x | x ∈ S₀} = (S₀ : Set A) := rfl
      rw [hset, hS₀]
      trivial
    obtain ⟨P, rfl⟩ := ha
    refine ⟨P.totalDegree, ?_⟩
    change π (MvPolynomial.aeval (R := k) (Subtype.val : S₀ → A) P) ∈ V P.totalDegree
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum]
    refine Submodule.sum_mem _ fun e he => ?_
    rw [map_mul, map_prod]
    have hcalg : π (algebraMap k A (P.coeff e)) = algebraMap k B (P.coeff e) := rfl
    rw [hcalg, ← Algebra.smul_def]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hle : ∀ s : S₀, e s ≤ P.totalDegree := fun s =>
      (if hs : s ∈ e.support then Finset.single_le_sum (f := fun t => e t) (fun _ _ => Nat.zero_le _) hs
        else by rw [Finsupp.notMem_support_iff.mp hs]; exact Nat.zero_le _).trans
        (MvPolynomial.le_totalDegree he)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨fun s => ⟨e s, Nat.lt_succ_of_le (hle s)⟩, Finset.mem_univ _, by simp [map_pow]⟩)
  let step : ℕ → Finset I → I := fun n prev =>
    Classical.choose (step_choice mbar hmbar_inf V n prev)
  let G : ℕ → Finset I := Nat.rec ∅ fun n prev => insert (step n prev) prev
  let f : ℕ → I := fun n => step n (G n)
  have hG_mem : ∀ {j n}, j < n → f j ∈ G n := by
    intro j n
    induction n with
    | zero => omega
    | succ n ih =>
      intro hjn
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjn with hlt | rfl
      · exact Finset.mem_insert_of_mem (ih hlt)
      · exact Finset.mem_insert_self _ _
  have h_descent : ∀ T : Set ℕ, T.Infinite → ∀ b : B, (∀ n ∈ T, b ∈ mbar (f n)) → b = 0 := by
    intro T hT b hb
    obtain ⟨d, hbd⟩ := hV_cov b
    let T' : Set ℕ := T \ (Finset.range d : Set ℕ)
    have hT'_inf : T'.Infinite := hT.sdiff (Finset.finite_toSet _)
    let u : ℕ → ℕ := Nat.rec (Classical.choose hT'_inf.nonempty)
      fun _ prev => Classical.choose (hT'_inf.exists_gt prev)
    have hu_mem : ∀ t, u t ∈ T' := fun t => by
      induction t with
      | zero => exact Classical.choose_spec hT'_inf.nonempty
      | succ t _ => exact (Classical.choose_spec (hT'_inf.exists_gt (u t))).1
    have hu_mono : StrictMono u :=
      strictMono_nat_of_lt_succ fun t => (Classical.choose_spec (hT'_inf.exists_gt (u t))).2
    let S_seq : ℕ → Finset I := fun t => (Finset.range t).image (f ∘ u)
    let K_seq : ℕ → Submodule k B := fun t => V d ⊓ ⨅ i ∈ S_seq t, (mbar i).restrictScalars k
    have hK_succ : ∀ t, K_seq (t + 1) = K_seq t ⊓ (mbar (f (u t))).restrictScalars k := fun t => by
      simp only [K_seq, S_seq, Finset.range_add_one, Finset.image_insert, Function.comp_apply,
        Finset.mem_insert, iInf_or, iInf_inf_eq, iInf_iInf_eq_left]
      rw [inf_comm ((mbar (f (u t))).restrictScalars k), inf_assoc]
    have hK_lt : ∀ t, K_seq t ≠ ⊥ → K_seq (t + 1) < K_seq t := fun t hKt => by
      rw [hK_succ t]
      have hd_ut : d ≤ u t := by
        have hmem := (hu_mem t).2
        simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hmem
        exact hmem
      have hsub : S_seq t ⊆ G (u t) := fun i hi => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        exact hG_mem (hu_mono (Finset.mem_range.mp hj))
      exact Classical.choose_spec (step_choice mbar hmbar_inf V (u t) (G (u t))) d hd_ut (S_seq t)
        hsub hKt
    have : Module.Finite k (V d) := hV_fin d
    let N := Module.finrank k (V d)
    have h_rank : ∀ t, K_seq t ≠ ⊥ → Module.finrank k (K_seq t) + t ≤ N := by
      intro t
      induction t with
      | zero =>
        intro _
        simpa [N] using Submodule.finrank_mono (inf_le_left : K_seq 0 ≤ V d)
      | succ t ih =>
        intro hK_s
        have hKt : K_seq t ≠ ⊥ := fun h => hK_s (le_bot_iff.mp (h ▸ (hK_succ t ▸ inf_le_left)))
        have : Module.Finite k (K_seq t) :=
          Module.Finite.of_injective (Submodule.inclusion (inf_le_left : K_seq t ≤ V d))
            (Submodule.inclusion_injective _)
        have hlt := Submodule.finrank_lt_finrank_of_lt (hK_lt t hKt)
        have := ih hKt
        omega
    have hK_bot : K_seq (N + 1) = ⊥ := by_contra fun hne => by have := h_rank (N + 1) hne; omega
    have hb_in : b ∈ K_seq (N + 1) := by
      refine Submodule.mem_inf.mpr ⟨hbd, ?_⟩
      rw [Submodule.mem_iInf]
      intro i
      rw [Submodule.mem_iInf]
      intro hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact hb (u j) (hu_mem j).1
    rwa [hK_bot, Submodule.mem_bot] at hb_in
  refine ⟨Set.range f, le_antisymm (le_iInf fun i => (hm i.1).2) fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.mp (h_descent Set.univ Set.infinite_univ (π a) fun n _ =>
      (hmbar_iff (f n) a).mpr (Ideal.mem_iInf.mp ha ⟨f n, n, rfl⟩)), ?_⟩
  intro q hq_prime hq_nmax hq_eq
  refine le_antisymm ?_ (hq_eq ▸ le_iInf fun i => (hm i.1).2)
  have hT_inf : {n : ℕ | q ≤ m (f n)}.Infinite := by
    by_contra hT_fin
    rw [Set.not_infinite] at hT_fin
    let Sq : Set I := {i | i ∈ Set.range f ∧ q ≤ m i}
    have hSq_fin : Sq.Finite := (hT_fin.image f).subset fun i ⟨⟨n, hn⟩, hqi⟩ =>
      ⟨n, by simpa [hn] using hqi, hn⟩
    let F : Finset I := hSq_fin.toFinset
    have hq_fin : q = ⨅ i ∈ F, m i := by
      rw [hq_eq]
      exact le_antisymm
        (le_iInf₂ fun i hi => iInf_le (fun j : {i // i ∈ Set.range f ∧ q ≤ m i} => m j.1)
          ⟨i, hSq_fin.mem_toFinset.mp hi⟩)
        (le_iInf fun ⟨i, hi⟩ => iInf₂_le i (hSq_fin.mem_toFinset.mpr hi))
    rcases F.eq_empty_or_nonempty with hFe | _
    · exact hq_prime.ne_top (by simpa [hFe] using hq_fin)
    · have hprod : F.prod m ≤ q := hq_fin ▸ le_iInf₂ fun i hi => by
        rw [← Finset.mul_prod_erase F m hi]; exact Ideal.mul_le_left
      obtain ⟨i, _, hmi⟩ := hq_prime.prod_le.mp hprod
      exact hq_nmax ((hm i).1.eq_of_le hq_prime.ne_top hmi ▸ (hm i).1)
  exact fun a ha => Ideal.Quotient.eq_zero_iff_mem.mp
    (h_descent {n | q ≤ m (f n)} hT_inf (π a) fun n hn => (hmbar_iff (f n) a).mpr (hn ha))
