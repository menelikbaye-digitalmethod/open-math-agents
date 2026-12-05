import OMAStatements.S_mo_277765
import Mathlib

private lemma not_isArtinianRing_int : ¬ IsArtinianRing ℤ := by
  intro h
  have hwf : WellFounded ((· < ·) : Ideal ℤ → Ideal ℤ → Prop) := wellFounded_lt
  let f : ℕ → Ideal ℤ := fun n => Ideal.span ({(2 : ℤ) ^ n} : Set ℤ)
  have hne : (Set.range f).Nonempty := ⟨f 0, 0, rfl⟩
  obtain ⟨n, hn⟩ := hwf.min_mem (Set.range f) hne
  have hlt : f (n + 1) < f n := by
    rw [lt_iff_le_and_ne]
    constructor
    · rw [Ideal.span_singleton_le_span_singleton]
      exact ⟨2, by ring⟩
    · intro heq
      have hmem : (2 : ℤ) ^ n ∈ f (n + 1) := by
        rw [heq]; exact Ideal.subset_span rfl
      rw [Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨k, hk⟩
      have hpos : (2 : ℤ) ^ n ≠ 0 := by positivity
      have h1 : (2 : ℤ) ^ n * 1 = (2 : ℤ) ^ n * (2 * k) := by
        calc
          (2 : ℤ) ^ n * 1 = (2 : ℤ) ^ n := mul_one _
          _ = (2 : ℤ) ^ (n + 1) * k := hk
          _ = (2 : ℤ) ^ n * (2 * k) := by ring
      have hk2 : (1 : ℤ) = 2 * k := mul_left_cancel₀ hpos h1
      omega
  exact hwf.not_lt_min (Set.range f) ⟨n + 1, rfl⟩ (hn ▸ hlt)

private lemma exists_pos_annihilator_torsion (A : Type) [AddCommGroup A] [Module.Finite ℤ A] :
    ∃ D : ℕ, 0 < D ∧ ∀ x ∈ Submodule.torsion ℤ A, (D : ℤ) • x = 0 := by
  have hfg : (Submodule.torsion ℤ A).FG := IsNoetherian.noetherian _
  rcases hfg with ⟨S, hS⟩
  have hex : ∀ y : S, ∃ d : ℕ, 0 < d ∧ (d : ℤ) • (y : A) = 0 := by
    intro y
    have hy : (y : A) ∈ Submodule.torsion ℤ A := by
      rw [← hS]; exact Submodule.subset_span y.2
    rw [Submodule.mem_torsion_iff] at hy
    rcases hy with ⟨c, hc⟩
    have hc' : (c : ℤ) • (y : A) = 0 := hc
    have hc0 : (c : ℤ) ≠ 0 := nonZeroDivisors.ne_zero c.2
    refine ⟨c.1.natAbs, Int.natAbs_pos.mpr hc0, ?_⟩
    rcases Int.natAbs_eq c.1 with hpos | hneg
    · rw [← hpos]; exact hc'
    · have hcast : (c.1.natAbs : ℤ) = -c.1 := by linarith
      rw [hcast, neg_smul, hc', neg_zero]
  choose d hd_pos hd_ann using hex
  refine ⟨∏ y : S, d y, Finset.prod_pos fun y _ => hd_pos y, ?_⟩
  intro x hx
  rw [← hS] at hx
  refine Submodule.span_induction ?_ (smul_zero _)
    (fun u v _ _ hu hv => by rw [smul_add, hu, hv, add_zero])
    (fun r u _ hu => by rw [smul_comm, hu, smul_zero]) hx
  intro y hy
  have hdvd : d ⟨y, hy⟩ ∣ ∏ z : S, d z :=
    Finset.dvd_prod_of_mem d (Finset.mem_univ (⟨y, hy⟩ : S))
  rcases hdvd with ⟨q, hq⟩
  rw [hq, Nat.cast_mul, mul_comm, mul_smul, hd_ann ⟨y, hy⟩, smul_zero]

private lemma finite_torsion_of_finite (M : Type) [AddCommGroup M] [Module.Finite ℤ M] :
    Finite (Submodule.torsion ℤ M) := by
  have hfg : (Submodule.torsion ℤ M).FG := IsNoetherian.noetherian _
  rcases hfg with ⟨S, hS⟩
  obtain ⟨D, hD_pos, hD_ann⟩ := exists_pos_annihilator_torsion M
  let ψ : (S → Fin D) → Submodule.torsion ℤ M := fun c =>
    ⟨∑ y : S, ((c y : ℕ) : ℤ) • (y : M), by
      rw [← hS]
      exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span y.2)⟩
  apply Finite.of_surjective ψ
  rintro ⟨x, hx⟩
  have hx' : x ∈ Submodule.span ℤ (S : Set M) := by rwa [hS]
  rw [Finsupp.mem_span_iff_linearCombination] at hx'
  rcases hx' with ⟨l, hl⟩
  have hD_ne : (D : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let c : S → Fin D := fun y =>
    ⟨(l y % (D : ℤ)).toNat, by
      have h1 : 0 ≤ l y % (D : ℤ) := Int.emod_nonneg _ hD_ne
      have h2 : l y % (D : ℤ) < (D : ℤ) := Int.emod_lt_of_pos _ (Nat.cast_pos.mpr hD_pos)
      omega⟩
  refine ⟨c, Subtype.ext ?_⟩
  change ∑ y : S, ((c y : ℕ) : ℤ) • (y : M) = x
  rw [← hl, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  · refine Finset.sum_congr rfl fun y _ => ?_
    have hyT : (y : M) ∈ Submodule.torsion ℤ M := by
      rw [← hS]; exact Submodule.subset_span y.2
    have hmod : ((c y : ℕ) : ℤ) = l y % (D : ℤ) := by
      simp only [c]
      exact Int.toNat_of_nonneg (Int.emod_nonneg _ hD_ne)
    rw [hmod]
    have hdiv : (D : ℤ) * (l y / (D : ℤ)) + l y % (D : ℤ) = l y := Int.mul_ediv_add_emod (l y) (D : ℤ)
    have hsmul : l y • (y : M) =
        ((D : ℤ) * (l y / (D : ℤ))) • (y : M) + (l y % (D : ℤ)) • (y : M) := by
      rw [← add_smul, hdiv]
    rw [hsmul, mul_comm, mul_smul, hD_ann y hyT, smul_zero, zero_add]
  · intro y; simp

private lemma exists_list_ker_le_torsion
    (M N : Type) [AddCommGroup M] [Module.Finite ℤ M]
    [AddCommGroup N] [Module.Finite ℤ N]
    (hcog : ∀ m : M, m ≠ 0 → ∃ f : M →ₗ[ℤ] N, f m ≠ 0) :
    ∃ fs : List (M →ₗ[ℤ] N),
      (fs.foldr (fun f acc => LinearMap.ker f ⊓ acc) ⊤ : Submodule ℤ M) ≤
        Submodule.torsion ℤ M := by
  let T : Submodule ℤ M := Submodule.torsion ℤ M
  let q : M →ₗ[ℤ] (M ⧸ T) := T.mkQ
  have hQ_tf : NoZeroSMulDivisors ℤ (M ⧸ T) := by
    refine ⟨fun {c y} h => ?_⟩
    by_contra hne
    push Not at hne
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective T y
    have hxT : c • x ∈ T := (Submodule.Quotient.mk_eq_zero T).mp (by simpa using h)
    rw [Submodule.mem_torsion_iff] at hxT
    rcases hxT with ⟨d, hd⟩
    have hd' : (d : ℤ) • (c • x) = 0 := hd
    have hdx : ((d : ℤ) * c) • x = 0 := by rwa [mul_smul]
    have hx_in_T : x ∈ T := by
      rw [Submodule.mem_torsion_iff]
      exact ⟨⟨(d : ℤ) * c, mem_nonZeroDivisors_of_ne_zero
        (mul_ne_zero (nonZeroDivisors.ne_zero d.2) hne.1)⟩, hdx⟩
    exact hne.2 ((Submodule.Quotient.mk_eq_zero T).mpr hx_in_T)
  have hQ_free : Module.Free ℤ (M ⧸ T) := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ (M ⧸ T)
  have hfin_idx : Finite (Module.Free.ChooseBasisIndex ℤ (M ⧸ T)) := inferInstance
  let : Fintype (Module.Free.ChooseBasisIndex ℤ (M ⧸ T)) := Fintype.ofFinite _
  let ι : (M ⧸ T) →ₗ[ℤ] (Module.Free.ChooseBasisIndex ℤ (M ⧸ T) → ℚ) :=
    { toFun := fun y i => (b.repr y i : ℚ)
      map_add' := fun y z => by ext i; simp
      map_smul' := fun r y => by ext i; simp }
  have hι_inj : Function.Injective ι := by
    intro y z h
    apply b.repr.injective
    ext i
    have hi := congr_fun h i
    exact Int.cast_injective hi
  obtain ⟨D, hD_pos, hD_ann⟩ := exists_pos_annihilator_torsion N
  let V : Submodule ℤ M → Submodule ℚ (Module.Free.ChooseBasisIndex ℤ (M ⧸ T) → ℚ) :=
    fun K => Submodule.span ℚ ((fun m => ι (q m)) '' (K : Set M))
  have hstep : ∀ d : ℕ, ∀ K : Submodule ℤ M, Module.finrank ℚ (V K) ≤ d →
      ∃ fs : List (M →ₗ[ℤ] N),
        K ⊓ (fs.foldr (fun f acc => LinearMap.ker f ⊓ acc) ⊤) ≤ T := by
    intro d
    induction d with
    | zero =>
      intro K hd
      refine ⟨[], ?_⟩
      simp only [List.foldr_nil, inf_top_eq]
      intro x hx
      have hV0 : V K = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
      have hxV : ι (q x) ∈ V K := Submodule.subset_span ⟨x, hx, rfl⟩
      rw [hV0, Submodule.mem_bot] at hxV
      have hqx : q x = 0 := hι_inj (by rw [hxV, map_zero])
      exact (Submodule.Quotient.mk_eq_zero T).mp hqx
    | succ d ih =>
      intro K hd
      by_cases hKT : K ≤ T
      · refine ⟨[], ?_⟩
        simp only [List.foldr_nil, inf_top_eq]
        exact hKT
      · obtain ⟨x, hxK, hxT⟩ := SetLike.not_le_iff_exists.mp hKT
        have hDx_ne : (D : ℤ) • x ≠ 0 := by
          intro h0
          apply hxT
          rw [Submodule.mem_torsion_iff]
          exact ⟨⟨(D : ℤ), mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr hD_pos.ne')⟩, h0⟩
        obtain ⟨f, hf⟩ := hcog ((D : ℤ) • x) hDx_ne
        have hfx_not_T : f x ∉ Submodule.torsion ℤ N := by
          intro hmem
          apply hf
          rw [map_smul]
          exact hD_ann (f x) hmem
        have hlt : V (K ⊓ LinearMap.ker f) < V K := by
          rw [lt_iff_le_and_ne]
          refine ⟨Submodule.span_mono (Set.image_mono inf_le_left), ?_⟩
          intro heq
          have hxV : ι (q x) ∈ V (K ⊓ LinearMap.ker f) := by
            rw [heq]; exact Submodule.subset_span ⟨x, hxK, rfl⟩
          rw [Finsupp.mem_span_image_iff_linearCombination] at hxV
          rcases hxV with ⟨l, hl_supp, hl_eq⟩
          let L : ℕ := ∏ y ∈ l.support, (l y).den
          have hL_pos : 0 < L := Finset.prod_pos fun y _ => (l y).pos
          have hL_ne : (L : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
          let z : M → ℤ := fun y => (l y).num * (L / (l y).den : ℕ)
          have hz_eq : ∀ y ∈ l.support, ((z y : ℤ) : ℚ) = (L : ℚ) * l y := by
            intro y hy
            have hdvd : (l y).den ∣ L := Finset.dvd_prod_of_mem _ hy
            have hmul : ((L / (l y).den : ℕ) : ℚ) * ((l y).den : ℚ) = (L : ℚ) := by
              exact_mod_cast Nat.div_mul_cancel hdvd
            have hden_ne : ((l y).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (l y).den_nz
            have hqdiv : ((L / (l y).den : ℕ) : ℚ) = (L : ℚ) / ((l y).den : ℚ) :=
              (eq_div_iff hden_ne).mpr hmul
            simp only [z, Int.cast_mul, Int.cast_natCast]
            calc
              ((l y).num : ℚ) * ((L / (l y).den : ℕ) : ℚ)
                  = ((l y).num : ℚ) * ((L : ℚ) / ((l y).den : ℚ)) := by rw [hqdiv]
              _ = (L : ℚ) * (((l y).num : ℚ) / ((l y).den : ℚ)) := by ring
              _ = (L : ℚ) * l y := by rw [Rat.num_div_den]
          let ysum : M := ∑ y ∈ l.support, z y • y
          have hysum_ker : ysum ∈ LinearMap.ker f := by
            refine Submodule.sum_mem _ fun y hy => ?_
            exact Submodule.smul_mem _ _ (hl_supp hy).2
          have hι_eq : ι (q ((L : ℤ) • x)) = ι (q ysum) := by
            have h1 : ι (q ((L : ℤ) • x)) = (L : ℚ) • ι (q x) := by
              rw [map_smul, map_smul]; ext i; simp
            rw [h1, ← hl_eq, Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
            rw [map_sum, map_sum]
            refine Finset.sum_congr rfl fun y hy => ?_
            rw [map_smul, map_smul, smul_smul, ← hz_eq y hy]
            ext i; simp
          have hq_eq : q ((L : ℤ) • x - ysum) = 0 := by
            rw [map_sub, hι_inj hι_eq, sub_self]
          have hdiffT : (L : ℤ) • x - ysum ∈ T := (Submodule.Quotient.mk_eq_zero T).mp hq_eq
          rw [Submodule.mem_torsion_iff] at hdiffT
          rcases hdiffT with ⟨c, hc⟩
          have hc' : (c : ℤ) • ((L : ℤ) • x - ysum) = 0 := hc
          have hc0 : (c : ℤ) ≠ 0 := nonZeroDivisors.ne_zero c.2
          have hfx0 : (c.1 * (L : ℤ)) • f x = 0 := by
            have h1 : (c.1 * (L : ℤ)) • x = c.1 • ysum := by
              rw [mul_smul]
              exact sub_eq_zero.mp (by simpa [smul_sub] using hc')
            calc
              (c.1 * (L : ℤ)) • f x = f ((c.1 * (L : ℤ)) • x) := (map_smul f _ _).symm
              _ = f (c.1 • ysum) := by rw [h1]
              _ = c.1 • f ysum := map_smul f _ _
              _ = 0 := by rw [LinearMap.mem_ker.mp hysum_ker, smul_zero]
          apply hfx_not_T
          rw [Submodule.mem_torsion_iff]
          exact ⟨⟨c.1 * (L : ℤ), mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hc0 hL_ne)⟩, hfx0⟩
        have hfin_lt : Module.finrank ℚ (V (K ⊓ LinearMap.ker f)) < Module.finrank ℚ (V K) :=
          Submodule.finrank_lt_finrank_of_lt hlt
        obtain ⟨fs, hfs⟩ := ih (K ⊓ LinearMap.ker f) (by omega)
        refine ⟨f :: fs, ?_⟩
        simpa only [List.foldr_cons, inf_assoc] using hfs
  obtain ⟨fs, hfs⟩ := hstep (Module.finrank ℚ (V ⊤)) ⊤ le_rfl
  exact ⟨fs, by simpa only [top_inf_eq] using hfs⟩

theorem OMA.solution : type_of% @OMA.S_mo_277765.main := by
  classical
  refine ⟨ℤ, inferInstance, not_isArtinianRing_int, ?_⟩
  intro M N _ hMmod _ _ hNmod _ hcog
  obtain rfl : hMmod = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  obtain rfl : hNmod = AddCommGroup.toIntModule N := Subsingleton.elim _ _
  obtain ⟨fs, hfs⟩ := exists_list_ker_le_torsion M N hcog
  have hfinT : Finite (Submodule.torsion ℤ M) := finite_torsion_of_finite M
  let : Fintype (Submodule.torsion ℤ M) := Fintype.ofFinite _
  let pick : Submodule.torsion ℤ M → (M →ₗ[ℤ] N) := fun t =>
    if ht : (t : M) = 0 then 0 else Classical.choose (hcog (t : M) ht)
  let gs : List (M →ₗ[ℤ] N) := (Finset.univ : Finset (Submodule.torsion ℤ M)).toList.map pick
  let all : List (M →ₗ[ℤ] N) := fs ++ gs
  refine ⟨all.length, LinearMap.pi (fun i : Fin all.length => all.get i), ?_⟩
  rw [injective_iff_map_eq_zero]
  intro m hm
  have hall : ∀ f ∈ all, f m = 0 := by
    intro f hf
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hf
    exact congr_fun hm i
  have hm_ker : m ∈ fs.foldr (fun f acc => LinearMap.ker f ⊓ acc) ⊤ := by
    have haux : ∀ l : List (M →ₗ[ℤ] N), (∀ f ∈ l, f m = 0) →
        m ∈ l.foldr (fun f acc => LinearMap.ker f ⊓ acc) ⊤ := by
      intro l hl
      induction l with
      | nil => trivial
      | cons f tl ih =>
        exact ⟨hl f List.mem_cons_self, ih fun g hg => hl g (List.mem_cons_of_mem f hg)⟩
    exact haux fs fun f hf => hall f (List.mem_append_left gs hf)
  have hmT : m ∈ Submodule.torsion ℤ M := hfs hm_ker
  by_contra hm0
  let t : Submodule.torsion ℤ M := ⟨m, hmT⟩
  have hg_mem : pick t ∈ gs := List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ t))
  have hg0 := hall _ (List.mem_append_right fs hg_mem)
  simp only [pick, t, hm0, dite_false] at hg0
  exact Classical.choose_spec (hcog m hm0) hg0
