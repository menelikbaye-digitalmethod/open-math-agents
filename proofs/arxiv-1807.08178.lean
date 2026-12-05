import OMAStatements.S_arxiv_1807_08178

-- Theorem 1.18 of arXiv:1807.08178. Suppose a cover has no colouring. Counting pairs (f, phi) with
-- phi contained in f shows every total colouring f contains exactly one member of the cover
-- (Lemma 4.1). Summing the character of an edge e over all f (Lemma 4.4, Corollary 4.7) gives zero,
-- while members with another domain contribute zero and members with domain e all contribute the
-- same sign as r is even: a contradiction.

namespace OMA.P_arxiv_1807_08178

open Finset

def sg (c : Fin 2) : ℤ := if c = 0 then 1 else -1

def chi {V : Type*} (e : Finset V) (f : V → Fin 2) : ℤ := ∏ x ∈ e, sg (f x)

theorem sg_flip : ∀ c : Fin 2, sg (c + 1) = - sg c := by decide

theorem sg_ne : ∀ a b : Fin 2, a ≠ b → sg a = - sg b := by decide

theorem sg_ne_zero : ∀ c : Fin 2, sg c ≠ 0 := by decide

theorem chi_update {V : Type*} [DecidableEq V] (e : Finset V) (x0 : V) (hx0 : x0 ∈ e)
    (f : V → Fin 2) : chi e (Function.update f x0 (f x0 + 1)) = - chi e f := by
  have h1 : ∏ x ∈ e.erase x0, sg (Function.update f x0 (f x0 + 1) x) =
      ∏ x ∈ e.erase x0, sg (f x) :=
    prod_congr rfl (fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)])
  have h2 := mul_prod_erase e (fun x => sg (Function.update f x0 (f x0 + 1) x)) hx0
  have h3 := mul_prod_erase e (fun x => sg (f x)) hx0
  simp only [Function.update_self] at h2
  unfold chi
  rw [← h2, ← h3, h1, sg_flip]
  ring

theorem signsum {V : Type*} [Fintype V] [DecidableEq V] (e : Finset V) (x0 : V) (hx0 : x0 ∈ e)
    (P : (V → Fin 2) → Prop) [DecidablePred P]
    (hP : ∀ f, P f → P (Function.update f x0 (f x0 + 1))) :
    ∑ f ∈ univ.filter P, chi e f = 0 := by
  refine Finset.sum_involution (fun f _ => Function.update f x0 (f x0 + 1)) ?_ ?_ ?_ ?_
  · intro f _
    rw [chi_update e x0 hx0]
    ring
  · intro f _ _ h
    have := congrFun h x0
    simp at this
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf ⊢
    exact hP f hf
  · intro f _
    funext y
    by_cases hy : y = x0
    · subst hy
      simp only [Function.update_self, add_assoc]
      have : (1 : Fin 2) + 1 = 0 := by decide
      rw [this, add_zero]
    · simp [Function.update_of_ne hy]

theorem core {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*} (r : ℕ) (hr : Even r)
    (hr0 : 0 < r) (H : Finset (Finset V)) (hH : ∀ e ∈ H, e.card = r)
    (hHc : H.card ≤ 2 ^ (r - 1)) (d : ι → Finset V) (p : ι → V → Fin 2) (hd : ∀ i, d i ∈ H)
    (hdis : ∀ i j, i ≠ j → d i = d j → ∀ x ∈ d i, p i x ≠ p j x) :
    ∃ f : V → Fin 2, ∀ i, ∃ x ∈ d i, f x ≠ p i x := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨i0, -⟩ := hno (fun _ => 0)
  have hne : ∀ i, (d i).Nonempty := fun i =>
    Finset.card_pos.mp (by rw [hH _ (hd i)]; exact hr0)
  obtain ⟨x0, hx0⟩ := hne i0
  have : Nonempty V := ⟨x0⟩
  let c : Finset V → V := fun e => Classical.epsilon (fun x => x ∈ e)
  have hc : ∀ i, c (d i) ∈ d i := fun i => Classical.epsilon_spec (hne i)
  let g : ι → Finset V × Fin 2 := fun i => (d i, p i (c (d i)))
  have hg : Function.Injective g := by
    intro i j hij
    by_contra hne'
    have h1 : d i = d j := congrArg Prod.fst hij
    have h2 : p i (c (d i)) = p j (c (d j)) := congrArg Prod.snd hij
    rw [← h1] at h2
    exact hdis i j hne' h1 _ (hc i) h2
  have : Finite ι := Finite.of_injective g hg
  have : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι ≤ 2 ^ r := by
    have h1 : (univ.image g).card ≤ (H ×ˢ (univ : Finset (Fin 2))).card :=
      card_le_card (by
        intro y hy
        obtain ⟨i, -, rfl⟩ := mem_image.mp hy
        exact mem_product.mpr ⟨hd i, mem_univ _⟩)
    rw [card_image_of_injective _ hg, card_product] at h1
    simp only [card_univ, Fintype.card_fin] at h1
    calc Fintype.card ι ≤ H.card * 2 := h1
      _ ≤ 2 ^ (r - 1) * 2 := by omega
      _ = 2 ^ r := by rw [← pow_succ]; congr 1; omega
  set n := Fintype.card V with hn
  have hrn : r ≤ n := by rw [← hH _ (hd i0)]; exact Finset.card_le_univ _
  have hcount : ∀ i, (univ.filter (fun f : V → Fin 2 => ∀ x ∈ d i, f x = p i x)).card =
      2 ^ (n - r) := by
    intro i
    have hEq : univ.filter (fun f : V → Fin 2 => ∀ x ∈ d i, f x = p i x) =
        Fintype.piFinset (fun x => if x ∈ d i then {p i x} else univ) := by
      ext f
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      apply forall_congr'
      intro x
      split_ifs <;> simp_all
    rw [hEq, Fintype.card_piFinset]
    simp only [apply_ite, card_singleton, card_univ, Fintype.card_fin]
    rw [Finset.prod_ite, prod_const_one, one_mul, prod_const]
    congr 1
    have h2 : univ.filter (fun x => x ∉ d i) = (d i)ᶜ := by
      ext x
      simp
    rw [h2, card_compl, hH _ (hd i)]
  have hN1 : ∀ f : V → Fin 2,
      (1 : ℤ) ≤ ∑ i, (if ∀ x ∈ d i, f x = p i x then (1 : ℤ) else 0) := by
    intro f
    obtain ⟨i, hi⟩ := hno f
    have := Finset.single_le_sum
      (f := fun i => if ∀ x ∈ d i, f x = p i x then (1 : ℤ) else 0)
      (fun j _ => by positivity) (mem_univ i)
    simp only [if_pos hi] at this
    exact this
  have hsum : ∑ f : V → Fin 2, ∑ i, (if ∀ x ∈ d i, f x = p i x then (1 : ℤ) else 0) =
      (Fintype.card ι : ℤ) * 2 ^ (n - r) := by
    rw [sum_comm]
    have : ∀ i, ∑ f : V → Fin 2, (if ∀ x ∈ d i, f x = p i x then (1 : ℤ) else 0) =
        2 ^ (n - r) := by
      intro i
      rw [Finset.sum_boole, hcount i]
      push_cast
      rfl
    simp only [this, sum_const, card_univ, nsmul_eq_mul]
  have htot : ∑ _f : V → Fin 2, (1 : ℤ) = 2 ^ n := by
    simp [hn]
  have hN : ∀ f : V → Fin 2,
      ∑ i, (if ∀ x ∈ d i, f x = p i x then (1 : ℤ) else 0) = 1 := by
    have h0 : ∑ f : V → Fin 2,
        (∑ i, (if ∀ x ∈ d i, f x = p i x then (1 : ℤ) else 0) - 1) = 0 := by
      refine le_antisymm ?_ (sum_nonneg (fun f _ => by linarith [hN1 f]))
      rw [sum_sub_distrib, hsum, htot]
      have h1 : (Fintype.card ι : ℤ) * 2 ^ (n - r) ≤ 2 ^ r * 2 ^ (n - r) := by
        gcongr
        exact_mod_cast hcard
      rw [← pow_add, show r + (n - r) = n by omega] at h1
      linarith
    have h1 := (sum_eq_zero_iff_of_nonneg (fun f _ => by linarith [hN1 f])).mp h0
    intro f
    linarith [h1 f (mem_univ f)]
  have hA : ∑ f : V → Fin 2, chi (d i0) f = 0 := by
    have := signsum (d i0) x0 hx0 (fun _ => True) (fun _ _ => trivial)
    simpa using this
  have hB : ∑ f : V → Fin 2, chi (d i0) f =
      ∑ i, ∑ f ∈ univ.filter (fun f : V → Fin 2 => ∀ x ∈ d i, f x = p i x), chi (d i0) f := by
    calc ∑ f : V → Fin 2, chi (d i0) f
        = ∑ f : V → Fin 2, chi (d i0) f *
            ∑ i, (if ∀ x ∈ d i, f x = p i x then (1 : ℤ) else 0) :=
          sum_congr rfl (fun f _ => by rw [hN f, mul_one])
      _ = _ := by
          simp_rw [mul_sum, mul_ite, mul_one, mul_zero, sum_filter]
          exact sum_comm
  have hterm : ∀ i,
      ∑ f ∈ univ.filter (fun f : V → Fin 2 => ∀ x ∈ d i, f x = p i x), chi (d i0) f =
        if d i = d i0 then 2 ^ (n - r) * chi (d i0) (p i0) else 0 := by
    intro i
    split_ifs with h
    · have hchi : ∀ f ∈ univ.filter (fun f : V → Fin 2 => ∀ x ∈ d i, f x = p i x),
          chi (d i0) f = chi (d i0) (p i0) := by
        intro f hf
        simp only [mem_filter, mem_univ, true_and] at hf
        by_cases hi : i = i0
        · subst hi
          exact prod_congr rfl (fun x hx => by rw [hf x hx])
        · have h1 : ∀ x ∈ d i0, sg (f x) = - sg (p i0 x) := fun x hx => by
            rw [hf x (h ▸ hx)]
            exact sg_ne _ _ (hdis i i0 hi h x (h ▸ hx))
          unfold chi
          rw [prod_congr rfl h1, Finset.prod_neg, hH _ (hd i0), hr.neg_one_pow, one_mul]
      rw [sum_congr rfl hchi, sum_const, hcount i]
      simp
    · obtain ⟨x1, hx1, hx1'⟩ : ∃ x ∈ d i0, x ∉ d i := by
        by_contra hcon
        push Not at hcon
        exact h (Finset.eq_of_subset_of_card_le hcon
          (by rw [hH _ (hd i), hH _ (hd i0)])).symm
      exact signsum (d i0) x1 hx1 _ (fun f hf x hx => by
        rw [Function.update_of_ne (by rintro rfl; exact hx1' hx)]
        exact hf x hx)
  rw [hB, sum_congr rfl (fun i _ => hterm i), sum_ite, sum_const_zero, add_zero, sum_const,
    nsmul_eq_mul] at hA
  have hpos : 0 < (univ.filter (fun i => d i = d i0)).card := card_pos.mpr ⟨i0, by simp⟩
  have hchi0 : chi (d i0) (p i0) ≠ 0 := prod_ne_zero_iff.mpr (fun x _ => sg_ne_zero _)
  rcases mul_eq_zero.mp hA with h | h
  · have : (univ.filter (fun i => d i = d i0)).card = 0 := by exact_mod_cast h
    omega
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h (by positivity)
    · exact hchi0 h

end OMA.P_arxiv_1807_08178

open OMA.P_arxiv_1807_08178 OMA.S_arxiv_1807_08178 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_08178.main := by
  intro X r hr hr0 H hH hHc F hF
  obtain ⟨hF1, hF2⟩ := hF
  classical
  let U : Finset X := H.biUnion id
  have hsub : ∀ e ∈ H, e ⊆ U := fun e he => Finset.subset_biUnion_of_mem id he
  let H' : Finset (Finset U) := H.image (fun e => e.subtype (fun x => x ∈ U))
  have hH' : ∀ e' ∈ H', e'.card = r := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
    rw [Finset.card_subtype, Finset.filter_true_of_mem (fun x hx => hsub e he hx), hH e he]
  have hH'c : H'.card ≤ 2 ^ (r - 1) := Finset.card_image_le.trans hHc
  obtain ⟨f, hf⟩ := core (ι := F) r hr hr0 H' hH' hH'c
    (fun φ => (φ.1.1).subtype (fun x => x ∈ U))
    (fun φ v => if h : v.1 ∈ φ.1.1 then φ.1.2 ⟨v.1, h⟩ else 0)
    (fun φ => Finset.mem_image_of_mem _ (hF1 φ.1 φ.2))
    (by
      intro φ ψ hne hdom v hv
      have hv1 : v.1 ∈ φ.1.1 := Finset.mem_subtype.mp hv
      have hv2 : v.1 ∈ ψ.1.1 := Finset.mem_subtype.mp (hdom ▸ hv)
      have hdom' : φ.1.1 = ψ.1.1 := by
        have he := congrArg (Finset.map (Function.Embedding.subtype (fun x => x ∈ U))) hdom
        simpa only [Finset.subtype_map_of_mem (hsub _ (hF1 φ.1 φ.2)),
          Finset.subtype_map_of_mem (hsub _ (hF1 ψ.1 ψ.2))] using he
      simp only [dif_pos hv1, dif_pos hv2]
      exact hF2 φ.1 φ.2 ψ.1 ψ.2 (fun h => hne (Subtype.ext h)) hdom' v.1 hv1 hv2)
  refine ⟨fun x => if h : x ∈ U then f ⟨x, h⟩ else 0, fun φ hφ => ?_⟩
  obtain ⟨v, hv, hfv⟩ := hf ⟨φ, hφ⟩
  have hv' : v.1 ∈ φ.1 := Finset.mem_subtype.mp hv
  refine ⟨v.1, hv', ?_⟩
  simp only [dif_pos hv'] at hfv
  simp only [dif_pos v.2]
  exact hfv
