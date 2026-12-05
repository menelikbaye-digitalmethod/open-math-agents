import FormalConjectures.ErdosProblems.«712»

/-! Biject 2-uniform hypergraphs with simple graphs and pass from `n²` to `n.choose 2`. -/

open Filter
open scoped Topology
private lemma sym2_inj {α : Type*} [DecidableEq α] {x y : Sym2 α}
    (hx : ¬ x.IsDiag) (hy : ¬ y.IsDiag) (h : x.toFinset = y.toFinset) : x = y := by
  induction x with | h a b =>
  induction y with | h c d =>
  simp only [Sym2.mk_isDiag_iff, Sym2.toFinset_mk_eq] at hx hy h
  have ha : a ∈ ({c, d} : Finset α) := h ▸ Finset.mem_insert_self a {b}
  have hb : b ∈ ({c, d} : Finset α) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | rfl | exact Sym2.eq_swap | exact (hx rfl).elim

open scoped Classical in
private lemma ex2_eq (n k : ℕ) (hk : 2 ≤ k) :
    Hypergraph.cliqueExtremalNumber n 2 k = (SimpleGraph.turanGraph n (k - 1)).edgeFinset.card := by
  have cEq (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] :
      (G.edgeFinset.image Sym2.toFinset).card = G.edgeFinset.card :=
    Finset.card_image_of_injOn fun _ hx _ hy =>
      sym2_inj (G.not_isDiag_of_mem_edgeFinset hx) (G.not_isDiag_of_mem_edgeFinset hy)
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  refine le_antisymm (Finset.sup_le fun H hH => ?_) ?_
  · simp only [Finset.mem_filter, Finset.mem_powerset] at hH
    rcases hH with ⟨hsub, hcf⟩
    let G : SimpleGraph (Fin n) :=
      { Adj u v := u ≠ v ∧ ({u, v} : Finset (Fin n)) ∈ H
        symm := ⟨fun u v h => ⟨h.1.symm, Finset.pair_comm u v ▸ h.2⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    have himg : G.edgeFinset.image Sym2.toFinset = H := by
      ext e; simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset]
      constructor
      · rintro ⟨z, hz, rfl⟩
        induction z with | h u v =>
        rw [SimpleGraph.mem_edgeSet] at hz; simpa [Sym2.toFinset_mk_eq] using hz.2
      · intro he
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 (hsub he)).2
        exact ⟨s(u, v), ⟨huv, he⟩, Sym2.toFinset_mk_eq⟩
    have hG : G.CliqueFree (k - 1 + 1) := by
      rw [show k - 1 + 1 = k by omega]
      refine fun S hS => hcf ⟨S, hS.card_eq, fun e he => ?_⟩
      obtain ⟨hSe, hc2⟩ := Finset.mem_powersetCard.1 he
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 hc2
      exact (hS.isClique (hSe (by simp)) (hSe (by simp)) huv).2
    have hle := hG.card_edgeFinset_le
    dsimp only at hle
    rw [Fintype.card_fin, ← SimpleGraph.card_edgeFinset_turanGraph] at hle
    rw [← himg, cEq G]; exact hle
  · let T := SimpleGraph.turanGraph n (k - 1)
    have hmem : T.edgeFinset.image Sym2.toFinset ∈
        ((Finset.univ : Finset (Fin n)).powersetCard 2).powerset.filter
          (fun H => ¬ H.ContainsCompleteHypergraph 2 k) := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun e he => ?_, fun ⟨S, hSc, hSs⟩ => ?_⟩
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
        exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _,
          Sym2.card_toFinset_of_not_isDiag _ (T.not_isDiag_of_mem_edgeFinset hz)⟩
      · have hcf : T.CliqueFree k := by
          rw [show k = k - 1 + 1 by omega]; exact SimpleGraph.turanGraph_cliqueFree (by omega)
        refine hcf S ⟨fun u hu v hv huv => ?_, hSc⟩
        have he : ({u, v} : Finset (Fin n)) ∈ S.powersetCard 2 :=
          Finset.mem_powersetCard.2 ⟨fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption,
            Finset.card_pair huv⟩
        obtain ⟨z, hz, hze⟩ := Finset.mem_image.1 (hSs he)
        rw [sym2_inj (T.not_isDiag_of_mem_edgeFinset hz) (by simpa [Sym2.mk_isDiag_iff] using huv)
          (hze.trans Sym2.toFinset_mk_eq.symm), SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hz
        exact hz
    exact (cEq T).symm.trans_le (Finset.le_sup (f := Finset.card) (by convert hmem))

theorem OMA.solution : type_of% @Erdos712.erdos_712.variants.graph_case := by
  intro k hk
  let r := k - 1
  have hr : 1 ≤ r := by omega
  have hrR : (r : ℝ) = k - 1 := by dsimp [r]; rw [Nat.cast_sub (by omega)]; norm_num
  have hr1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub hr]; norm_num
  let c : ℝ := (r - 1) / (2 * r)
  let C : ℝ := r ^ 2 + 1
  have hsq : Tendsto (fun n : ℕ => (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / n ^ 2) atTop (𝓝 c) := by
    have hlow : Tendsto (fun n : ℕ => c - C / (n : ℝ) ^ 2) atTop (𝓝 c) := by
      simpa using (tendsto_const_nhds (x := c)).sub ((tendsto_const_nhds (x := C)).div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      rw [ex2_eq n k hk]
      have h1 := SimpleGraph.card_edgeFinset_turanGraph (n := n) (r := r)
      set X := (n ^ 2 - (n % r) ^ 2) * (r - 1)
      have hd : 2 * r * (X / (2 * r)) ≤ 2 * r * (SimpleGraph.turanGraph n r).edgeFinset.card :=
        Nat.mul_le_mul_left _ (h1 ▸ Nat.le_add_right _ _)
      have h2 := Nat.div_add_mod X (2 * r)
      have h3 := Nat.mod_lt X (by omega : 0 < 2 * r)
      have h5 : (n % r) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (Nat.mod_lt n hr).le 2
      have h6 : (n % r) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (Nat.mod_le n r) 2
      have h7 : X + (n % r) ^ 2 * (r - 1) = (r - 1) * n ^ 2 := by
        dsimp [X]; rw [← add_mul, Nat.sub_add_cancel h6, mul_comm]
      have h8 : (n % r) ^ 2 * (r - 1) ≤ r ^ 2 * r := Nat.mul_le_mul h5 (by omega)
      have hN : ((r - 1 : ℕ) : ℝ) * n ^ 2 ≤
          2 * r * (SimpleGraph.turanGraph n r).edgeFinset.card + (r : ℝ) ^ 2 * r + 2 * r := by
        exact_mod_cast (by nlinarith : (r - 1) * n ^ 2 ≤
          2 * r * (SimpleGraph.turanGraph n r).edgeFinset.card + r ^ 2 * r + 2 * r)
      rw [hr1] at hN
      have hn2 : (0 : ℝ) < n ^ 2 := by positivity
      have hr2 : (0 : ℝ) < 2 * r := by positivity
      rw [le_div_iff₀ hn2, sub_mul, div_mul_cancel₀ _ hn2.ne']
      dsimp [c, C, r] at hN ⊢
      rw [div_mul_eq_mul_div, sub_le_iff_le_add, div_le_iff₀ hr2]
      nlinarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      rw [ex2_eq n k hk, div_le_iff₀ (by positivity)]
      have hN : ((2 * r * (SimpleGraph.turanGraph n r).edgeFinset.card : ℕ) : ℝ) ≤
          ((r - 1 : ℕ) : ℝ) * n ^ 2 := by
        exact_mod_cast (SimpleGraph.mul_card_edgeFinset_turanGraph_le (n := n) (r := r))
      push_cast [hr1] at hN
      dsimp [c, r] at hN ⊢
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
  have hfac : Tendsto (fun n : ℕ => (2 : ℝ) / (1 - 1 / (n : ℝ))) atTop (𝓝 2) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun n : ℕ => (2 : ℝ) / (1 - 1 / (n : ℝ))) atTop (𝓝 ((2 : ℝ) / 1)) :=
      tendsto_const_nhds.div h1 one_ne_zero
    simpa using h2
  have hp := hsq.mul hfac
  rw [show c * 2 = 1 - 1 / ((k : ℝ) - 1) by
    have : (0 : ℝ) < r := by positivity
    dsimp [c]; rw [← hrR]; field_simp] at hp
  refine hp.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num),
    Nat.cast_mul, Nat.cast_sub (by omega)]
  push_cast; field_simp
