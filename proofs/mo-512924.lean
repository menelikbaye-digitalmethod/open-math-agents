import OMAStatements.S_mo_512924

namespace OMA.S_mo_512924

open SimpleGraph Module Finset Filter
open scoped Matrix

private lemma crossing {V : Type*} [Fintype V] {G : SimpleGraph V} (hc : G.Connected)
    {s : Finset V} (hs : s.Nonempty) (hproper : s ≠ univ) :
    ∃ v ∈ s, ∃ w ∉ s, G.Adj v w := by
  classical
  by_contra! h
  apply hproper
  apply eq_univ_of_forall
  obtain ⟨a, ha⟩ := hs
  intro b
  have path := (reachable_iff_reflTransGen a b).mp (hc a b)
  induction path with
  | refl => exact ha
  | tail _ he ih => exact Classical.byContradiction (fun hn => h _ ih _ hn he)

private def supportedOn (K : Type*) [Field K] {V : Type*} (s : Finset V) :
    Submodule K (V → K) where
  carrier := {f | ∀ i ∉ s, f i = 0}
  zero_mem' := by simp
  add_mem' := fun hf hg i hi => by simp [hf i hi, hg i hi]
  smul_mem' := fun c _ hf i hi => by simp [hf i hi]

/-- Start with two adjacent vertices. At every step a column gains at least one
new nonzero coordinate, while covering at most p previously uncovered vertices. -/
private lemma rank_bound (K : Type*) [Field K] {V : Type*} [Fintype V]
    (G : SimpleGraph V) (p : ℕ) (hc : G.Connected)
    (hd : ∀ v, (by classical exact G.degree v) = p + 1) :
    Fintype.card V ≤ p * finrank K (LinearMap.range (adjacency K G)) + 2 := by
  classical
  let A := adjacency K G
  let W (s : Finset V) := LinearMap.range A ⊓ supportedOn K s
  have grow (s : Finset V) : s.Nonempty → (∀ x ∈ s, ∃ y ∈ s, G.Adj x y) →
      s.card ≤ p * finrank K (W s) + 2 →
      Fintype.card V ≤ p * finrank K (LinearMap.range A) + 2 := by
    induction s using Finset.strongDownwardInductionOn (n := Fintype.card V) with
    | H s ih hbound =>
      intro hs hn hsize
      by_cases hu : s = univ
      · subst s
        simpa using hsize.trans (Nat.add_le_add_right
          (Nat.mul_le_mul_left p (Submodule.finrank_mono (show W univ ≤ LinearMap.range A from inf_le_left))) 2)
      obtain ⟨v, hv, w, hw, hvw⟩ := crossing hc hs hu
      let t := s ∪ G.neighborFinset v
      have hst : s ⊆ t := subset_union_left
      have hwt : w ∈ t := mem_union_right _ ((G.mem_neighborFinset _ _).mpr hvw)
      have hss : s ⊂ t := lt_of_le_of_ne hst (fun e => hw (e ▸ hwt))
      have hlt : W s < W t := by
        refine lt_of_le_not_ge (fun f hf => ⟨hf.1, fun i hi => hf.2 i (fun h => hi (hst h))⟩) ?_
        let col := A (Pi.single v 1)
        have hcol (i : V) : col i = if G.Adj i v then 1 else 0 := by
          simp only [col, A, adjacency, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
            Matrix.col_apply, adjMatrix_apply]
        have hct : col ∈ W t := by
          refine ⟨⟨_, rfl⟩, fun i hi => ?_⟩
          exact (hcol i).trans (if_neg (fun h => hi (mem_union_right _ ((G.mem_neighborFinset _ _).mpr h.symm))))
        intro h
        simpa [hcol, hvw.symm] using (h hct).2 w hw
      have hcard : t.card ≤ s.card + p := by
        have hcount := card_union_add_card_inter s (G.neighborFinset v)
        obtain ⟨u, hu, hvu⟩ := hn v hv
        have hpos := card_pos.mpr (show (s ∩ G.neighborFinset v).Nonempty from
          ⟨u, mem_inter.mpr ⟨hu, (G.mem_neighborFinset _ _).mpr hvu⟩⟩)
        have hdv := hd v
        rw [G.card_neighborFinset_eq_degree] at hcount
        dsimp [t]
        omega
      apply ih (Finset.card_le_univ _) hss (hs.mono hst)
      · intro u hu
        rcases mem_union.mp hu with h | h
        · obtain ⟨z, hz, he⟩ := hn u h
          exact ⟨z, hst hz, he⟩
        · exact ⟨v, hst hv, ((G.mem_neighborFinset _ _).mp h).symm⟩
      · have hdim := Nat.mul_le_mul_left p (Submodule.finrank_lt_finrank_of_lt hlt)
        rw [Nat.mul_succ] at hdim
        omega
    | _ => exact Finset.card_le_univ _
  obtain ⟨a⟩ := hc.nonempty
  have hpos : 0 < (G.neighborFinset a).card := by rw [G.card_neighborFinset_eq_degree, hd]; omega
  obtain ⟨b, hb⟩ := card_pos.mp hpos
  have hab := (G.mem_neighborFinset _ _).mp hb
  apply grow {a, b} (by simp)
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨b, by simp, hab⟩
    · exact ⟨a, by simp, hab.symm⟩
  · rw [card_pair hab.ne]
    omega

private lemma finite_bound (p : ℕ) [Fact p.Prime] {V : Type} [Fintype V]
    (G : SimpleGraph V) (hG : Ramanujan p G) :
    p * nullity p G ≤ (p - 1) * Fintype.card V + 2 := by
  have hr := rank_bound (ZMod p) G p hG.1 hG.2.1
  have h := (adjacency (ZMod p) G).finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h
  change _ + nullity p G = _ at h
  have hp := (Fact.out : p.Prime).pos
  have he : p - 1 + 1 = p := by omega
  nlinarith [congrArg (fun a => a * Fintype.card V) he,
    congrArg (fun a => p * a) h]

private lemma asymptotic_bound (p : ℕ) [Fact p.Prime] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), Ramanujan p G →
      (nullity p G : ℝ) / n ≤ 1 - 1 / (p : ℝ) + ε := by
  have hpn := (Fact.out : p.Prime).pos
  have hp : (0 : ℝ) < p := by exact_mod_cast hpn
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ((p : ℝ) * ε))
  filter_upwards [eventually_ge_atTop N] with n hn
  intro G hG
  have hN' : 2 < (n : ℝ) * (p * ε) :=
    (div_lt_iff₀ (mul_pos hp hε)).mp (hN.trans_le (by exact_mod_cast hn))
  have hn' : (0 : ℝ) < n := by
    by_contra! hz
    linarith [mul_nonpos_of_nonpos_of_nonneg hz (mul_pos hp hε).le]
  have hf := finite_bound p G hG
  rw [Fintype.card_fin] at hf
  have hcast : (p : ℝ) * nullity p G ≤ ((p - 1 : ℕ) : ℝ) * n + 2 := by exact_mod_cast hf
  rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at hcast
  rw [div_le_iff₀ hn']
  apply (mul_le_mul_iff_right₀ hp).mp
  field_simp
  nlinarith

private lemma complete_neighbors {V : Type*} [Fintype V] [DecidableEq V] (i : V)
    [Fintype ((completeGraph V).neighborSet i)] :
    (completeGraph V).neighborFinset i = univ.erase i := by
  ext j
  simp [ne_comm]

private lemma complete_eigenvalues {K V : Type*} [Field K] [Fintype V] {μ : K}
    (hμ : (adjacency K (completeGraph V)).HasEigenvalue μ) :
    μ = -1 ∨ μ = (Fintype.card V : K) - 1 := by
  classical
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have he (i : V) : (μ + 1) * x i = ∑ j, x j := by
    have hi := congrFun hx.apply_eq_smul i
    simp only [adjacency, Matrix.mulVecLin_apply, adjMatrix_mulVec_apply, complete_neighbors,
      Pi.smul_apply, smul_eq_mul] at hi
    rw [add_mul, one_mul, ← hi, sum_erase_add _ _ (mem_univ i)]
  by_cases hz : (∑ i, x i) = 0
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx.2
    have hm := mul_eq_zero.mp ((he i).trans hz)
    exact Or.inl (eq_neg_of_add_eq_zero_left (hm.resolve_right hi))
  · have hs : (μ + 1) * (∑ i, x i) = (Fintype.card V : K) * (∑ i, x i) := by
      rw [Finset.mul_sum]
      simp only [he, sum_const, card_univ, nsmul_eq_mul]
    exact Or.inr (eq_sub_iff_add_eq.mpr (mul_right_cancel₀ hz hs))

private lemma complete_example (p : ℕ) [Fact p.Prime] :
    Ramanujan p (completeGraph (Fin (p + 2))) ∧
    nullity p (completeGraph (Fin (p + 2))) = 0 := by
  classical
  constructor
  · refine ⟨connected_top, fun v => ?_, fun μ hμ => ?_⟩
    · rw [← card_neighborFinset_eq_degree, complete_neighbors,
        card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
      omega
    · rcases complete_eigenvalues hμ with h | h
      · right
        have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
        have hroot := Real.sqrt_le_sqrt hp
        simp [h]
        linarith [Real.sqrt_one]
      · left
        simp [h, show (p : ℝ) + 2 - 1 = p + 1 by ring, abs_of_nonneg (by positivity : (0 : ℝ) ≤ p + 1)]
  · let A := adjacency (ZMod p) (completeGraph (Fin (p + 2)))
    have hk : LinearMap.ker A = ⊥ := by
      by_contra h
      have hμ : A.HasEigenvalue 0 := by rwa [End.hasEigenvalue_iff, End.eigenspace_zero]
      rcases complete_eigenvalues hμ with he | he <;> norm_num at he
    change finrank (ZMod p) (LinearMap.ker A) = 0
    simp [hk]

noncomputable section
open scoped Classical

private abbrev bip (p : ℕ) := completeBipartiteGraph (Fin (p + 1)) (Fin (p + 1))

private lemma left_neighbors (p : ℕ) (v : Fin (p+1)) :
    (bip p).neighborFinset (.inl v) = univ.map Function.Embedding.inr := by
  ext i
  cases i <;> simp [bip, completeBipartiteGraph_adj]

private lemma right_neighbors (p : ℕ) (v : Fin (p+1)) :
    (bip p).neighborFinset (.inr v) = univ.map Function.Embedding.inl := by
  ext i
  cases i <;> simp [bip, completeBipartiteGraph_adj]

private lemma bip_left {K : Type*} [Field K] {p : ℕ} (x : Fin (p+1) ⊕ Fin (p+1) → K)
    (i : Fin (p+1)) : adjacency K (bip p) x (.inl i) = ∑ j, x (.inr j) := by
  simp [adjacency, left_neighbors]

private lemma bip_right {K : Type*} [Field K] {p : ℕ} (x : Fin (p+1) ⊕ Fin (p+1) → K)
    (i : Fin (p+1)) : adjacency K (bip p) x (.inr i) = ∑ j, x (.inl j) := by
  simp [adjacency, right_neighbors]

private lemma bip_ramanujan (p : ℕ) : Ramanujan p (bip p) := by
  have edge (i j : Fin (p+1)) : (bip p).Adj (.inl i) (.inr j) := by simp [bip]
  refine ⟨?_, ?_, ?_⟩
  · apply (connected_iff_exists_forall_reachable _).mpr
    refine ⟨.inl 0, fun w => ?_⟩
    cases w with
    | inl i => exact (edge 0 0).reachable.trans (edge i 0).symm.reachable
    | inr j => exact (edge 0 j).reachable
  · intro v
    cases v <;> simp [← card_neighborFinset_eq_degree, left_neighbors, right_neighbors]
  · intro μ hμ
    by_cases hz : μ = 0
    · right
      simp [hz, Real.sqrt_nonneg]
    left
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have hl (i : Fin (p+1)) : μ * x (.inl i) = ∑ j, x (.inr j) :=
      (congrFun hx.apply_eq_smul (.inl i)).symm.trans (bip_left x i)
    have hr (i : Fin (p+1)) : μ * x (.inr i) = ∑ j, x (.inl j) :=
      (congrFun hx.apply_eq_smul (.inr i)).symm.trans (bip_right x i)
    have hcl (i : Fin (p+1)) := mul_left_cancel₀ hz ((hl i).trans (hl 0).symm)
    have hcr (i : Fin (p+1)) := mul_left_cancel₀ hz ((hr i).trans (hr 0).symm)
    have hL : μ * x (.inl 0) = (p + 1 : ℝ) * x (.inr 0) := by
      calc
        _ = _ := hl 0
        _ = ∑ _j : Fin (p+1), x (.inr 0) := sum_congr rfl fun j _ => hcr j
        _ = _ := by simp
    have hR : μ * x (.inr 0) = (p + 1 : ℝ) * x (.inl 0) := by
      calc
        _ = _ := hr 0
        _ = ∑ _j : Fin (p+1), x (.inl 0) := sum_congr rfl fun j _ => hcl j
        _ = _ := by simp
    have hne : x (.inl 0) ≠ 0 := by
      intro hn
      have hn' : x (.inr 0) = 0 := (mul_eq_zero.mp (by simpa [hn] using hR)).resolve_left hz
      apply hx.2
      funext i
      cases i with
      | inl j => exact (hcl j).trans hn
      | inr j => exact (hcr j).trans hn'
    have he : μ^2 * x (.inl 0) = (p + 1 : ℝ)^2 * x (.inl 0) := by
      linear_combination μ * hL + ((p : ℝ) + 1) * hR
    have hs := mul_right_cancel₀ hne he
    nlinarith [sq_abs μ, abs_nonneg μ, (show (0 : ℝ) ≤ p by positivity)]

/-- An image vector on the complete bipartite graph is determined by one
coordinate on each side. -/
private lemma bip_rank (K : Type*) [Field K] (p : ℕ) :
    finrank K (LinearMap.range (adjacency K (bip p))) ≤ 2 := by
  let A := adjacency K (bip p)
  let E : (LinearMap.range A) →ₗ[K] K × K :=
    ((LinearMap.proj (.inl 0)).prod (LinearMap.proj (.inr 0))).comp (LinearMap.range A).subtype
  have hi : Function.Injective E := by
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ h
    have hl : A x (.inl 0) = A y (.inl 0) := congrArg Prod.fst h
    have hr : A x (.inr 0) = A y (.inr 0) := congrArg Prod.snd h
    apply Subtype.ext
    funext i
    cases i with
    | inl j => simpa only [A, bip_left] using hl
    | inr j => simpa only [A, bip_right] using hr
  simpa [Module.finrank_prod] using E.finrank_le_finrank_of_injective hi

private lemma bip_nullity (p : ℕ) [Fact p.Prime] : nullity p (bip p) = 2 * p := by
  have hr := bip_rank (ZMod p) p
  have hn := (adjacency (ZMod p) (bip p)).finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hn
  change _ + nullity p (bip p) = _ at hn
  simp only [Fintype.card_sum, Fintype.card_fin] at hn
  have hl := rank_bound (ZMod p) (bip p) p (bip_ramanujan p).1 (bip_ramanujan p).2.1
  simp only [Fintype.card_sum, Fintype.card_fin] at hl
  have hp := (Fact.out : p.Prime).pos
  by_contra h
  have hr' : finrank (ZMod p) (LinearMap.range (adjacency (ZMod p) (bip p))) ≤ 1 := by omega
  have hm := Nat.mul_le_mul_left p hr'
  rw [Nat.mul_one] at hm
  omega

end

end OMA.S_mo_512924

open OMA.S_mo_512924 in
theorem OMA.solution : type_of% @OMA.S_mo_512924.main := by
  intro p hp
  exact ⟨finite_bound p, asymptotic_bound p, complete_example p, bip_ramanujan p, bip_nullity p⟩
