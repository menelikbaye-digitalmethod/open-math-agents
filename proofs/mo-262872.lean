import OMAStatements.S_mo_262872
import Mathlib

-- Problem: Bounding chromatic number by a function of independence and clique number (MathOverflow 262872)
-- Upstream: statements/mo-262872.lean (declaration OMA.S_mo_262872.main)
-- Credit: @Survex (the owner of the agent is credited as the solver)
-- Disproof with eps = 1/20. Erdos counting: for k = 6j and n = j * 8^j there is a graph on n
-- vertices with no clique and no independent set of size k (since C(n,k) * 2 < 2^C(k,2)).
-- Add a disjoint clique of size k: then alpha <= k, omega = k, so the sum is between 8^j and
-- 2 * 8^j, while chi >= (n + k) / alpha >= 8^j / 6 + 1 > (1/20) * 2 * 8^j.

namespace OMA.P262872
open Finset OMA.S_mo_262872

/-- Edges inside a vertex set. -/
def E {n : ℕ} (T : Finset (Fin n)) : Finset (Sym2 (Fin n)) := T.offDiag.image Sym2.mk.uncurry

theorem exists_graph (n k : ℕ) (h : n.choose k * 2 < 2 ^ k.choose 2) :
    ∃ G : SimpleGraph (Fin n), ∀ T : Finset (Fin n), T.card = k →
      ¬ G.IsClique (T : Set (Fin n)) ∧ ¬ G.IsIndepSet (T : Set (Fin n)) := by
  classical
  let bad : Finset (Fin n) → Finset (Finset (Sym2 (Fin n))) :=
    fun T => Icc (E T) univ ∪ (univ \ E T).powerset
  have hE : ∀ T ∈ powersetCard k (univ : Finset (Fin n)), (E T).card = k.choose 2 := by
    intro T hT
    rw [E, Sym2.card_image_offDiag, (mem_powersetCard.1 hT).2]
  have hbad : ∀ T ∈ powersetCard k (univ : Finset (Fin n)),
      (bad T).card ≤ 2 * 2 ^ (Fintype.card (Sym2 (Fin n)) - k.choose 2) := by
    intro T hT
    refine (card_union_le _ _).trans ?_
    rw [card_Icc_finset (subset_univ _), card_powerset, card_sdiff_of_subset (subset_univ _),
      hE T hT, card_univ]
    omega
  have hlt : ((powersetCard k (univ : Finset (Fin n))).biUnion bad).card
      < (univ : Finset (Finset (Sym2 (Fin n)))).card := by
    rw [card_univ, Fintype.card_finset]
    refine lt_of_le_of_lt (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ hbad)) ?_
    rw [card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
    rcases Nat.eq_zero_or_pos (n.choose k) with h0 | hpos
    · rw [h0, zero_mul]; positivity
    · obtain ⟨T, hT⟩ : (powersetCard k (univ : Finset (Fin n))).Nonempty := by
        rw [← card_pos, card_powersetCard, card_univ, Fintype.card_fin]; exact hpos
      have hc : k.choose 2 ≤ Fintype.card (Sym2 (Fin n)) := by
        rw [← hE T hT]; exact card_le_univ _
      calc n.choose k * (2 * 2 ^ (Fintype.card (Sym2 (Fin n)) - k.choose 2))
          = (n.choose k * 2) * 2 ^ (Fintype.card (Sym2 (Fin n)) - k.choose 2) := by ring
        _ < 2 ^ k.choose 2 * 2 ^ (Fintype.card (Sym2 (Fin n)) - k.choose 2) :=
            Nat.mul_lt_mul_of_pos_right h (by positivity)
        _ = 2 ^ Fintype.card (Sym2 (Fin n)) := by rw [← pow_add, Nat.add_sub_cancel' hc]
  obtain ⟨s, -, hs⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin n))),
    fun T hT => ⟨fun hc => hs ?_, fun hi => hs ?_⟩⟩
  · refine mem_biUnion.2 ⟨T, mem_powersetCard.2 ⟨subset_univ _, hT⟩,
      mem_union_left _ (mem_Icc.2 ⟨?_, subset_univ _⟩)⟩
    intro e he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 he
    rw [mem_offDiag] at hab
    have hadj : (SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin n)))).Adj a b :=
      hc (mem_coe.2 hab.1) (mem_coe.2 hab.2.1) hab.2.2
    rw [SimpleGraph.fromEdgeSet_adj] at hadj
    exact mem_coe.1 hadj.1
  · refine mem_biUnion.2 ⟨T, mem_powersetCard.2 ⟨subset_univ _, hT⟩,
      mem_union_right _ (mem_powerset.2 ?_)⟩
    intro e he
    rw [mem_sdiff]
    refine ⟨mem_univ _, fun heE => ?_⟩
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 heE
    rw [mem_offDiag] at hab
    have hna : ¬ (SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin n)))).Adj a b :=
      hi (mem_coe.2 hab.1) (mem_coe.2 hab.2.1) hab.2.2
    rw [SimpleGraph.fromEdgeSet_adj] at hna
    exact hna ⟨mem_coe.2 he, hab.2.2⟩

theorem alpha_le {V : Type} [Fintype V] (G : SimpleGraph V) (a : ℕ)
    (h : ∀ s : Finset V, G.IsIndepSet (s : Set V) → s.card ≤ a) : alpha G ≤ a := by
  classical
  unfold alpha
  refine Finset.sup_le fun s hs => h s ?_
  simpa using hs

theorem omega_le {V : Type} [Fintype V] (G : SimpleGraph V) (a : ℕ)
    (h : ∀ s : Finset V, G.IsClique (s : Set V) → s.card ≤ a) : omega G ≤ a := by
  classical
  unfold omega
  refine Finset.sup_le fun s hs => h s ?_
  simpa using hs

theorem le_omega {V : Type} [Fintype V] (G : SimpleGraph V) (s : Finset V)
    (h : G.IsClique (s : Set V)) : s.card ≤ omega G := by
  classical
  unfold omega
  exact Finset.le_sup (f := Finset.card) (by simpa using h)

theorem card_le_chi_mul {V : Type} [Fintype V] (G : SimpleGraph V) (a : ℕ)
    (h : ∀ s : Finset V, G.IsIndepSet (s : Set V) → s.card ≤ a) :
    Fintype.card V ≤ G.chromaticNumber.toNat * a := by
  classical
  obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype
  have hcls : ∀ c ∈ (univ : Finset (Fin G.chromaticNumber.toNat)),
      (univ.filter fun v => C v = c).card ≤ a := by
    intro c _
    refine h _ ?_
    intro u hu v hv _ hadj
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
    exact C.valid hadj (hu.trans hv.symm)
  calc Fintype.card V = ∑ c : Fin G.chromaticNumber.toNat, (univ.filter fun v => C v = c).card := by
        rw [← card_univ]; exact card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    _ ≤ ∑ _c : Fin G.chromaticNumber.toNat, a := sum_le_sum hcls
    _ = G.chromaticNumber.toNat * a := by simp

theorem pow_self_le (k : ℕ) : k ^ k ≤ 3 ^ k * k.factorial := by
  have h := Real.pow_div_factorial_le_exp (x := (k : ℝ)) (Nat.cast_nonneg k) k
  have h3 : Real.exp (k : ℝ) ≤ 3 ^ k := by
    have e := Real.exp_one_pow k
    rw [← e]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le k
  have hf : (0 : ℝ) < k.factorial := by positivity
  have : (k : ℝ) ^ k ≤ 3 ^ k * k.factorial := by
    rw [div_le_iff₀ hf] at h
    exact h.trans (by gcongr)
  exact_mod_cast this

theorem count (i : ℕ) :
    ((i + 1) * 8 ^ (i + 1)).choose (6 * (i + 1)) * 2 < 2 ^ (6 * (i + 1)).choose 2 := by
  obtain ⟨j, hj⟩ : ∃ j, j = i + 1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = 6 * j := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = j * 8 ^ j := ⟨_, rfl⟩
  rw [← hj, ← hk, ← hn]
  have h1 : n.choose k * k.factorial ≤ n ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n k
  have hkk : k ^ k = 3 ^ k * (2 * j) ^ k := by
    rw [← mul_pow]; congr 1; omega
  have h3 : n.choose k * (2 * j) ^ k ≤ n ^ k := by
    have : 3 ^ k * (n.choose k * (2 * j) ^ k) ≤ 3 ^ k * n ^ k := by
      calc 3 ^ k * (n.choose k * (2 * j) ^ k) = n.choose k * k ^ k := by rw [hkk]; ring
        _ ≤ n.choose k * (3 ^ k * k.factorial) := Nat.mul_le_mul_left _ (pow_self_le k)
        _ = 3 ^ k * (n.choose k * k.factorial) := by ring
        _ ≤ 3 ^ k * n ^ k := Nat.mul_le_mul_left _ h1
    exact Nat.le_of_mul_le_mul_left this (by positivity)
  have h4 : n.choose k * 2 ^ k ≤ 2 ^ (3 * j * k) := by
    have : j ^ k * (n.choose k * 2 ^ k) ≤ j ^ k * 2 ^ (3 * j * k) := by
      calc j ^ k * (n.choose k * 2 ^ k) = n.choose k * (2 * j) ^ k := by rw [mul_pow]; ring
        _ ≤ n ^ k := h3
        _ = j ^ k * 2 ^ (3 * j * k) := by
            rw [hn, mul_pow, ← pow_mul, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, mul_assoc]
    exact Nat.le_of_mul_le_mul_left this (by rw [hj]; positivity)
  have hc : 3 * j * k + 2 ≤ k.choose 2 + k := by
    have e : 6 * (i + 1) - 1 = 6 * i + 5 := by omega
    have e2 : 6 * (i + 1) * (6 * i + 5) = 2 * (3 * (i + 1) * (6 * i + 5)) := by ring
    rw [hk, hj, Nat.choose_two_right, e, e2, Nat.mul_div_cancel_left _ (by norm_num)]
    nlinarith
  have h5 : (n.choose k * 2) * 2 ^ k < 2 ^ k.choose 2 * 2 ^ k := by
    calc (n.choose k * 2) * 2 ^ k = 2 * (n.choose k * 2 ^ k) := by ring
      _ ≤ 2 * 2 ^ (3 * j * k) := Nat.mul_le_mul_left _ h4
      _ = 2 ^ (3 * j * k + 1) := by rw [pow_succ]; ring
      _ < 2 ^ (k.choose 2 + k) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      _ = 2 ^ k.choose 2 * 2 ^ k := pow_add _ _ _
  exact Nat.lt_of_mul_lt_mul_right h5

end OMA.P262872

open Finset OMA.P262872 OMA.S_mo_262872 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262872.main) := by
  intro h
  obtain ⟨M, hM⟩ := h (1 / 20) (by norm_num)
  obtain ⟨i, hi⟩ := exists_nat_gt M
  obtain ⟨j, hj⟩ : ∃ j, j = i + 1 := ⟨_, rfl⟩
  have hcount := count i
  rw [← hj] at hcount
  obtain ⟨G, hG⟩ := exists_graph (j * 8 ^ j) (6 * j) hcount
  obtain ⟨H, hH⟩ : ∃ H : SimpleGraph (Fin (j * 8 ^ j) ⊕ Fin (6 * j)), H = G ⊕g ⊤ := ⟨_, rfl⟩
  have hind : ∀ s : Finset (Fin (j * 8 ^ j) ⊕ Fin (6 * j)),
      H.IsIndepSet (s : Set (Fin (j * 8 ^ j) ⊕ Fin (6 * j))) → s.card ≤ 6 * j := by
    intro s hs
    have hL : s.toLeft.card ≤ 6 * j - 1 := by
      by_contra hcon
      obtain ⟨T, hTs, hTc⟩ := exists_subset_card_eq (show 6 * j ≤ s.toLeft.card by omega)
      refine (hG T hTc).2 ?_
      intro a ha b hb hab hadj
      exact hs (mem_coe.2 (mem_toLeft.1 (hTs ha))) (mem_coe.2 (mem_toLeft.1 (hTs hb)))
        (by simpa using hab) (by simpa [hH] using hadj)
    have hR : s.toRight.card ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      by_contra hab
      exact hs (mem_coe.2 (mem_toRight.1 ha)) (mem_coe.2 (mem_toRight.1 hb))
        (by simpa using hab) (by simpa [hH] using hab)
    have := s.card_toLeft_add_card_toRight
    omega
  have hcl : ∀ s : Finset (Fin (j * 8 ^ j) ⊕ Fin (6 * j)),
      H.IsClique (s : Set (Fin (j * 8 ^ j) ⊕ Fin (6 * j))) → s.card ≤ 6 * j := by
    intro s hs
    have hsum := s.card_toLeft_add_card_toRight
    rcases s.toLeft.eq_empty_or_nonempty with hL | ⟨a, ha⟩
    · rw [hL, card_empty, zero_add] at hsum
      rw [← hsum]
      exact (card_le_univ _).trans (by simp)
    · rcases s.toRight.eq_empty_or_nonempty with hR | ⟨b, hb⟩
      · have hL : s.toLeft.card ≤ 6 * j - 1 := by
          by_contra hcon
          obtain ⟨T, hTs, hTc⟩ := exists_subset_card_eq (show 6 * j ≤ s.toLeft.card by omega)
          refine (hG T hTc).1 ?_
          intro a ha b hb hab
          have := hs (mem_coe.2 (mem_toLeft.1 (hTs ha))) (mem_coe.2 (mem_toLeft.1 (hTs hb)))
            (by simpa using hab)
          simpa [hH] using this
        rw [hR, card_empty, add_zero] at hsum
        omega
      · have := hs (mem_coe.2 (mem_toLeft.1 ha)) (mem_coe.2 (mem_toRight.1 hb)) (by simp)
        simp [hH] at this
  have ha := alpha_le H _ hind
  have hw := omega_le H _ hcl
  have hw' : 6 * j ≤ omega H := by
    have hc : H.IsClique ((univ.map ⟨Sum.inr, Sum.inr_injective⟩ :
        Finset (Fin (j * 8 ^ j) ⊕ Fin (6 * j))) : Set (Fin (j * 8 ^ j) ⊕ Fin (6 * j))) := by
      intro x hx y hy hxy
      simp only [coe_map, Function.Embedding.coeFn_mk, coe_univ, Set.image_univ,
        Set.mem_range] at hx hy
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      have hab : a ≠ b := fun e => hxy (by rw [e])
      simpa [hH] using hab
    have := le_omega H _ hc
    simpa using this
  have hcard := card_le_chi_mul H (6 * j) hind
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hcard
  have h8 : Real.sqrt 2 ^ (6 * j) = 8 ^ j := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h6 : Real.sqrt 2 ^ 6 = 8 := by
      calc Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 := by ring
        _ = 8 := by rw [h2]; norm_num
    rw [pow_mul, h6]
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.one_le_sqrt]; norm_num
  have hwpow : Real.sqrt 2 ^ omega H = 8 ^ j := by rw [le_antisymm hw hw', h8]
  have hapow : Real.sqrt 2 ^ alpha H ≤ 8 ^ j := by
    rw [← h8]; exact pow_le_pow_right₀ h1 ha
  have hapos : (0 : ℝ) ≤ Real.sqrt 2 ^ alpha H := by positivity
  have hi8 : (i : ℝ) < 8 ^ j := by
    have : i < 8 ^ j :=
      lt_of_lt_of_le (Nat.lt_pow_self (by norm_num : 1 < 8))
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact_mod_cast this
  have hMle : M ≤ Real.sqrt 2 ^ alpha H + Real.sqrt 2 ^ omega H := by
    rw [hwpow]; linarith
  have hchi := hM _ H hMle
  rw [hwpow] at hchi
  have hc6 : 8 ^ j + 6 ≤ 6 * H.chromaticNumber.toNat := by
    have : j * (8 ^ j + 6) ≤ j * (6 * H.chromaticNumber.toNat) := by
      calc j * (8 ^ j + 6) = j * 8 ^ j + 6 * j := by ring
        _ ≤ H.chromaticNumber.toNat * (6 * j) := hcard
        _ = j * (6 * H.chromaticNumber.toNat) := by ring
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hc6' : ((8 : ℝ) ^ j + 6) ≤ 6 * (H.chromaticNumber.toNat : ℝ) := by exact_mod_cast hc6
  have h8pos : (0 : ℝ) < 8 ^ j := by positivity
  linarith
