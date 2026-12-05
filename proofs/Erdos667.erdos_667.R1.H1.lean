import OMAReductions.R_Erdos667_erdos_667_R1
import Mathlib

open scoped Classical

namespace OMA.Aux_Erdos667_erdos_667_R1_H1

open Filter

/-- Ordered pairs `e.1 < e.2` of adjacent vertices inside `s` count the edges of the induced graph. -/
lemma pairs_eq {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n))
    [DecidablePred fun e : Fin n × Fin n => e.1 < e.2 ∧ G.Adj e.1 e.2] :
    ((s ×ˢ s).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2).card
      = (G.induce (s : Set (Fin n))).edgeSet.ncard := by
  rw [← Set.ncard_coe_finset]
  have mem1 : ∀ e : Fin n × Fin n,
      e ∈ (((s ×ˢ s).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2 : Finset (Fin n × Fin n)) :
        Set (Fin n × Fin n)) → e.1 ∈ (s : Set (Fin n)) := by
    intro e he
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at he
    exact Finset.mem_coe.mpr he.1.1
  have mem2 : ∀ e : Fin n × Fin n,
      e ∈ (((s ×ˢ s).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2 : Finset (Fin n × Fin n)) :
        Set (Fin n × Fin n)) → e.2 ∈ (s : Set (Fin n)) := by
    intro e he
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at he
    exact Finset.mem_coe.mpr he.1.2
  refine Set.ncard_congr (fun e he => s(⟨e.1, mem1 e he⟩, ⟨e.2, mem2 e he⟩)) ?_ ?_ ?_
  · intro e he
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at he
    rw [SimpleGraph.mem_edgeSet]
    exact he.2.2
  · intro x y hx hy h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at hx hy
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2)
    · have e1 : x.1 = y.2 := congrArg Subtype.val h1
      have e2 : x.2 = y.1 := congrArg Subtype.val h2
      have l1 := hx.2.1
      have l2 := hy.2.1
      rw [e1, e2] at l1
      exact absurd l1 (lt_asymm l2)
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : G.Adj x.1 y.1 := by
        rw [SimpleGraph.mem_edgeSet] at he
        exact he
      rcases lt_trichotomy x.1 y.1 with h | h | h
      · refine ⟨(x.1, y.1), ?_, rfl⟩
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product]
        exact ⟨⟨Finset.mem_coe.mp x.2, Finset.mem_coe.mp y.2⟩, h, hadj⟩
      · exact absurd h hadj.ne
      · refine ⟨(y.1, x.1), ?_, Sym2.eq_swap⟩
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product]
        exact ⟨⟨Finset.mem_coe.mp y.2, Finset.mem_coe.mp x.2⟩, h, hadj.symm⟩

lemma ld_iff {n : ℕ} (G : SimpleGraph (Fin n)) (p q : ℕ) :
    Erdos667.LocallyDense p q G ↔ ∀ s : Finset (Fin n), s.card = p →
      q ≤ ((s ×ˢ s).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2).card := by
  unfold Erdos667.LocallyDense
  constructor
  · intro h s hs
    rw [pairs_eq]
    exact h s hs
  · intro h s hs
    rw [← pairs_eq]
    exact h s hs

lemma not_free_iff {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) :
    ¬ G.CliqueFree m ↔
      ∃ t : Finset (Fin n), t.card = m ∧ ∀ u ∈ t, ∀ v ∈ t, u ≠ v → G.Adj u v := by
  unfold SimpleGraph.CliqueFree
  push Not
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, ht.2, fun u hu v hv huv => ht.1 hu hv huv⟩
  · rintro ⟨t, hc, h⟩
    exact ⟨t, ⟨fun u hu v hv huv => h u hu v hv huv, hc⟩⟩

lemma H_le {p q n m : ℕ} (G : SimpleGraph (Fin n)) (hG : Erdos667.LocallyDense p q G)
    (hfree : G.CliqueFree (m + 1)) : Erdos667.H p q n ≤ m := by
  by_contra hlt
  push Not at hlt
  have h0 : Erdos667.H p q n ≠ 0 := by omega
  unfold Erdos667.H at h0 hlt
  have hP := Nat.findGreatest_of_ne_zero rfl h0
  exact hP G hG (hfree.mono hlt)

lemma le_H {p q n m : ℕ} (hmn : m ≤ n)
    (h : ∀ G : SimpleGraph (Fin n), Erdos667.LocallyDense p q G → ¬ G.CliqueFree m) :
    m ≤ Erdos667.H p q n := by
  unfold Erdos667.H
  exact Nat.le_findGreatest hmn h

lemma H_le_self (p q n : ℕ) : Erdos667.H p q n ≤ n := by
  unfold Erdos667.H
  exact Nat.findGreatest_le n

lemma top_ld {n p q : ℕ} (hq : q ≤ p.choose 2) :
    Erdos667.LocallyDense p q (⊤ : SimpleGraph (Fin n)) := by
  intro s hs
  have e : (⊤ : SimpleGraph (Fin n)).induce (s : Set (Fin n)) = ⊤ := SimpleGraph.induce_top _
  rw [e, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  simpa [hs] using hq

lemma step (p q : ℕ) (hp : 3 ≤ p) (hq : q ≤ Nat.choose (p - 1) 2)
    (hyp : ∃ a b : ℕ, 1 ≤ b ∧
        (∀ N : ℕ, ∃ n ≥ N, ∃ m : ℕ, 2 ≤ n ∧ m ^ b ≤ n ^ a ∧
          ∃ G : SimpleGraph (Fin n),
            (∀ s : Finset (Fin n), s.card = p →
              q ≤ ((s ×ˢ s).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2).card) ∧
            (∀ t : Finset (Fin n), t.card = m + 1 → ∃ u ∈ t, ∃ v ∈ t, u ≠ v ∧ ¬ G.Adj u v)) ∧
        (∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ m : ℕ, n ^ (a + 1) ≤ m ^ b ∧
          ∀ G : SimpleGraph (Fin n),
            (∀ s : Finset (Fin n), s.card = p →
              q + 1 ≤ ((s ×ˢ s).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2).card) →
            ∃ t : Finset (Fin n), t.card = m ∧ ∀ u ∈ t, ∀ v ∈ t, u ≠ v → G.Adj u v)) :
    Erdos667.c p q < Erdos667.c p (q + 1) := by
  obtain ⟨a, b, hb, hfreq, N₀, hev⟩ := hyp
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have upper : Erdos667.c p q ≤ (a : ℝ) / b := by
    unfold Erdos667.c
    refine liminf_le_of_frequently_le ?_ ?_
    · rw [Filter.frequently_atTop]
      intro N
      obtain ⟨n, hnN, m, hn2, hmb, G, hG, hfree⟩ := hfreq N
      refine ⟨n, hnN, ?_⟩
      have hcf : G.CliqueFree (m + 1) := by
        intro t ht
        obtain ⟨u, hu, v, hv, huv, hnadj⟩ := hfree t ht.2
        exact hnadj (ht.1 hu hv huv)
      have hH : Erdos667.H p q n ≤ m := H_le G ((ld_iff G p q).mpr hG) hcf
      have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
      rw [div_le_div_iff₀ hlogn hbR]
      have h1 : Real.log (Erdos667.H p q n) ≤ Real.log m := by
        rcases Nat.eq_zero_or_pos (Erdos667.H p q n) with h0 | h0
        · rw [h0]
          simpa using Real.log_natCast_nonneg m
        · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hH)
      have h2 : (b : ℝ) * Real.log m ≤ a * Real.log n := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · subst h0
          simp only [Nat.cast_zero, Real.log_zero, mul_zero]
          positivity
        · have hc : ((m : ℝ)) ^ b ≤ (n : ℝ) ^ a := by exact_mod_cast hmb
          have hl := Real.log_le_log (by positivity) hc
          rwa [Real.log_pow, Real.log_pow] at hl
      nlinarith
    · exact isBoundedUnder_of ⟨0, fun n =>
        div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)⟩
  have hchoose : q + 1 ≤ p.choose 2 := by
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    have h1 : (p' + 1).choose 2 = p' + p'.choose 2 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ', Nat.choose_one_right]
    simp only [Nat.add_sub_cancel] at hq
    omega
  have lower : ((a : ℝ) + 1) / b ≤ Erdos667.c p (q + 1) := by
    unfold Erdos667.c
    refine le_liminf_of_le ?_ ?_
    · refine IsBoundedUnder.isCoboundedUnder_ge (isBoundedUnder_of ⟨1, fun n => ?_⟩)
      apply div_le_one_of_le₀ _ (Real.log_natCast_nonneg n)
      rcases Nat.eq_zero_or_pos (Erdos667.H p (q + 1) n) with h0 | h0
      · rw [h0]
        simpa using Real.log_natCast_nonneg n
      · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast H_le_self p (q + 1) n)
    · filter_upwards [eventually_ge_atTop (max N₀ 2)] with n hn
      obtain ⟨m, hmb, hall⟩ := hev n (le_trans (le_max_left _ _) hn)
      have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
      have htop : Erdos667.LocallyDense p (q + 1) (⊤ : SimpleGraph (Fin n)) := top_ld hchoose
      obtain ⟨t, htc, -⟩ := hall ⊤ ((ld_iff _ p (q + 1)).mp htop)
      have hmn : m ≤ n := by
        rw [← htc]
        simpa using Finset.card_le_univ t
      have hmH : m ≤ Erdos667.H p (q + 1) n :=
        le_H hmn (fun G hG => by
          rw [not_free_iff]
          exact hall G ((ld_iff G p (q + 1)).mp hG))
      have hmpos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · subst h0
          rw [zero_pow (by omega)] at hmb
          have : 0 < n ^ (a + 1) := Nat.pow_pos (by omega)
          omega
        · exact h0
      have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
      rw [div_le_div_iff₀ hbR hlogn]
      have h1 : Real.log m ≤ Real.log (Erdos667.H p (q + 1) n) :=
        Real.log_le_log (by exact_mod_cast hmpos) (by exact_mod_cast hmH)
      have h2 : ((a : ℝ) + 1) * Real.log n ≤ b * Real.log m := by
        have hc : ((n : ℝ)) ^ (a + 1) ≤ (m : ℝ) ^ b := by exact_mod_cast hmb
        have hl := Real.log_le_log (by positivity) hc
        rw [Real.log_pow, Real.log_pow] at hl
        push_cast at hl
        exact hl
      nlinarith
  calc Erdos667.c p q ≤ (a : ℝ) / b := upper
    _ < ((a : ℝ) + 1) / b := by
        apply div_lt_div_of_pos_right _ hbR
        linarith
    _ ≤ Erdos667.c p (q + 1) := lower

end OMA.Aux_Erdos667_erdos_667_R1_H1

open OMA.Aux_Erdos667_erdos_667_R1_H1 in
theorem OMA.solution : OMA.R_Erdos667_erdos_667_R1.H1 := by
  intro h p
  by_cases hp : 3 ≤ p
  · apply strictMonoOn_of_lt_add_one Set.ordConnected_Icc
    intro q _ hq1 hq2
    rw [Set.mem_Icc] at hq1 hq2
    exact step p q hp (by omega) (h p q hp hq1.1 (by omega))
  · have h0 : Nat.choose (p - 1) 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h0]
    intro x hx y hy hxy
    rw [Set.mem_Icc] at hx hy
    omega
