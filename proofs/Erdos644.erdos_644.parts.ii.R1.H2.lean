import OMAReductions.R_Erdos644_erdos_644_parts_ii_R1

namespace OMA.Batch3E644

open Filter

/-- Any at most `r` sets of size `k` in a ground set of size `k + t` share a point when
`r * t < k + t`: the union of their complements is too small. -/
theorem common_point (k t r : ℕ) (hrt : r * t < k + t) (E : Finset (Finset (Fin (k + t))))
    (hE : ∀ e ∈ E, e.card = k) (hEr : E.card ≤ r) : ∃ v : Fin (k + t), ∀ e ∈ E, v ∈ e := by
  classical
  have hcard : (E.biUnion fun e => eᶜ).card < (Finset.univ : Finset (Fin (k + t))).card := by
    calc (E.biUnion fun e => eᶜ).card ≤ ∑ e ∈ E, (eᶜ).card := Finset.card_biUnion_le
      _ = ∑ _e ∈ E, t := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [Finset.card_compl, Fintype.card_fin, hE e he]
          omega
      _ = E.card * t := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ r * t := Nat.mul_le_mul_right t hEr
      _ < k + t := hrt
      _ = _ := by simp
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨v, fun e he => ?_⟩
  by_contra hve
  exact hv (Finset.mem_biUnion.mpr ⟨e, he, by simp [hve]⟩)

/-- All `k`-subsets of a `(k + t)`-set: small subfamilies have a common point, while the
whole family needs `t + 1` points. -/
theorem lower (k r t : ℕ) (hrt : r * t < k + t) :
    ((t + 1 : ℕ) : ℕ∞) ≤ Hypergraph.subfamilyTransversalBound k r 2 := by
  classical
  unfold Hypergraph.subfamilyTransversalBound
  refine le_iInf₂ fun b hb => ?_
  have hF := hb (Fin (k + t)) {e | e.card = k} (fun e he => he) (by
    intro E hEF hEr
    obtain ⟨v, hv⟩ := common_point k t r hrt E (fun e he => hEF he) hEr
    exact ⟨{v}, by simp, fun e he => ⟨v, Finset.mem_singleton_self v, hv e he⟩⟩)
  obtain ⟨S, hSb, hS⟩ := hF
  by_contra hlt
  have hbt : b ≤ t := by
    have h' : (b : ℕ∞) < ((t + 1 : ℕ) : ℕ∞) := lt_of_not_ge hlt
    have h'' : b < t + 1 := by exact_mod_cast h'
    omega
  have hc : k ≤ Sᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨e, heS, hek⟩ := Finset.exists_subset_card_eq hc
  obtain ⟨v, hvS, hve⟩ := hS e hek
  exact (Finset.mem_compl.mp (heS hve)) hvS

end OMA.Batch3E644

open Filter in
theorem OMA.solution : OMA.R_Erdos644_erdos_644_parts_ii_R1.H2 := by
  intro r hr
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨1 / ((r : ℝ) - 1), div_pos one_pos (by linarith), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with k hk
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hs : 0 < s := by omega
  set t := (k - 1) / s with ht
  have h1 : t * s ≤ k - 1 := Nat.div_mul_le_self (k - 1) s
  have h2 : k - 1 < t * s + s := Nat.lt_div_mul_add hs
  have hrt : (s + 1) * t < k + t := by
    have : (s + 1) * t = t * s + t := by ring
    omega
  have hlow := OMA.Batch3E644.lower k (s + 1) t hrt
  have hfin := Erdos644.transversalBound_lt_top k (s + 1) hr
  have hN : t + 1 ≤ (Hypergraph.subfamilyTransversalBound k (s + 1) 2).toNat := by
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin.ne
    rw [← hm] at hlow ⊢
    rw [ENat.toNat_natCast]
    exact_mod_cast hlow
  have hk' : k ≤ (t + 1) * s := by
    have : (t + 1) * s = t * s + s := by ring
    omega
  have hkR : (k : ℝ) ≤ ((t : ℝ) + 1) * (s : ℝ) := by exact_mod_cast hk'
  have hNR : (t : ℝ) + 1 ≤ ((Hypergraph.subfamilyTransversalBound k (s + 1) 2).toNat : ℝ) := by
    exact_mod_cast hN
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  push_cast
  rw [show (s : ℝ) + 1 - 1 = s by ring, div_le_div_iff₀ hsR hkpos]
  nlinarith
