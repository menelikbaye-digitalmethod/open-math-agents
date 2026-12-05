import OMAStatements.S_opg_bouchets_6_flow_conjecture
import Mathlib

namespace OMA.R_opg_bouchets_6_flow_conjecture_R1

open OMA.S_opg_bouchets_6_flow_conjecture

private lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> decide

private lemma sgn_ne_sgn {a b : Bool} (h : a ≠ b) : sgn a + sgn b = 0 := by
  cases a <;> cases b <;> simp [sgn] at h ⊢

private lemma sgn_eq_sgn {a b : Bool} (h : a = b) : sgn a + sgn b = 2 * sgn a := by
  subst h
  cases a <;> decide

private lemma sum_fin_even_alt (n : ℕ) :
    (∑ i : Fin (2 * n), if Even i.val then (1 : ℤ) else -1) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Fin.sum_univ_castSucc]
    rw [Fin.sum_univ_castSucc]
    have h0 : ¬ Even (2 * n + 1) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨n, rfl⟩
    have h1 : Even (2 * n + 2) := ⟨n + 1, by omega⟩
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    simp [h0]

private lemma sum_fin_three_alt (n : ℕ) :
    (∑ i : Fin (2 * n + 3),
      if i.val = 0 then (1 : ℤ)
      else if i.val = 1 then 1
      else if i.val = 2 then -2
      else if Odd i.val then 1 else -1) = 0 := by
  let f : ℕ → ℤ := fun m =>
    if m = 0 then 1 else if m = 1 then 1 else if m = 2 then -2 else if Odd m then 1 else -1
  change (∑ i : Fin (2 * n + 3), f i.val) = 0
  induction n with
  | zero =>
    rw [Fin.sum_univ_three]
    decide
  | succ n ih =>
    rw [show 2 * (n + 1) + 3 = (2 * n + 4) + 1 by omega, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [show (2 * n + 4 : ℕ) = 2 * n + 3 + 1 by omega] at *
    have h_ih : (∑ x : Fin (2 * n + 3), f x.val) = 0 := ih
    rw [h_ih]
    have hf1 : f (2 * n + 3) = 1 := by
      have h1 : 2 * n + 3 ≠ 0 := by omega
      have h2 : 2 * n + 3 ≠ 1 := by omega
      have h3 : 2 * n + 3 ≠ 2 := by omega
      have hodd : Odd (2 * n + 3) := ⟨n + 1, by omega⟩
      simp [f, h2, h3, hodd]
    have hf2 : f (2 * n + 4) = -1 := by
      have h1 : 2 * n + 4 ≠ 0 := by omega
      have h2 : 2 * n + 4 ≠ 1 := by omega
      have h3 : 2 * n + 4 ≠ 2 := by omega
      have hne_odd : ¬ Odd (2 * n + 4) := by
        rw [Nat.not_odd_iff_even]
        exact ⟨n + 2, by omega⟩
      simp [f, h2, h3, hne_odd]
    rw [hf1, hf2]
    ring

/-- Every flowable bidirected multigraph on at most 1 vertex has a nowhere-zero `3`-flow (hence `6`-flow). -/
lemma card_le_one_six_flow {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (inSrc inTgt : E → Bool) {k : ℕ} {φ : E → ℤ}
    (hflow : IsNowhereZeroFlow src tgt inSrc inTgt k φ) (hV : Fintype.card V ≤ 1) :
    ∃ ψ : E → ℤ, IsNowhereZeroFlow src tgt inSrc inTgt 6 ψ := by
  classical
  by_cases hne : Nonempty V
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hV
    let v₀ : V := Classical.arbitrary V
    have hcons := hflow.2 v₀
    have hsrc : Finset.univ.filter (fun e => src e = v₀) = Finset.univ := by
      ext e; simp [Subsingleton.elim (src e) v₀]
    have htgt : Finset.univ.filter (fun e => tgt e = v₀) = Finset.univ := by
      ext e; simp [Subsingleton.elim (tgt e) v₀]
    rw [hsrc, htgt, ← Finset.sum_add_distrib] at hcons
    let S : Finset E := Finset.univ.filter (fun e => inSrc e = inTgt e)
    have hsum_S : (∑ e ∈ S, sgn (inSrc e) * φ e) = 0 := by
      have h2sum : (∑ e ∈ S, 2 * (sgn (inSrc e) * φ e)) = 0 := by
        rw [← hcons, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e => inSrc e = inTgt e)]
        have hnot : (∑ e ∈ Finset.univ.filter (fun e => ¬ inSrc e = inTgt e),
            (sgn (inSrc e) * φ e + sgn (inTgt e) * φ e)) = 0 := by
          apply Finset.sum_eq_zero
          intro e he
          have hne_b : inSrc e ≠ inTgt e := (Finset.mem_filter.mp he).2
          calc sgn (inSrc e) * φ e + sgn (inTgt e) * φ e
              = (sgn (inSrc e) + sgn (inTgt e)) * φ e := by ring
            _ = 0 * φ e := by rw [sgn_ne_sgn hne_b]
            _ = 0 := zero_mul _
        rw [hnot, add_zero]
        apply Finset.sum_congr rfl
        intro e he
        have heq_b : inSrc e = inTgt e := (Finset.mem_filter.mp he).2
        calc 2 * (sgn (inSrc e) * φ e)
            = (2 * sgn (inSrc e)) * φ e := by ring
          _ = (sgn (inSrc e) + sgn (inTgt e)) * φ e := by rw [sgn_eq_sgn heq_b]
          _ = sgn (inSrc e) * φ e + sgn (inTgt e) * φ e := by ring
      rw [← Finset.mul_sum] at h2sum
      exact (mul_eq_zero.mp h2sum).resolve_left (by decide)
    by_cases hS0 : S.card = 0
    · have hS_emp : S = ∅ := Finset.card_eq_zero.mp hS0
      refine ⟨fun _ => 1, fun _ => ⟨one_ne_zero, by norm_num⟩, fun v => ?_⟩
      have hsrc_v : Finset.univ.filter (fun e => src e = v) = Finset.univ := by
        ext e; simp [Subsingleton.elim (src e) v]
      have htgt_v : Finset.univ.filter (fun e => tgt e = v) = Finset.univ := by
        ext e; simp [Subsingleton.elim (tgt e) v]
      rw [hsrc_v, htgt_v, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro e _
      have hne_b : inSrc e ≠ inTgt e := by
        intro heq
        have heS : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ e, heq⟩
        rw [hS_emp] at heS
        exact Finset.notMem_empty e heS
      simp [sgn_ne_sgn hne_b]
    · have hS_ne1 : S.card ≠ 1 := by
        intro h1
        obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp h1
        rw [he₀, Finset.sum_singleton] at hsum_S
        rcases mul_eq_zero.mp hsum_S with hsgn | hphi
        · cases h : inSrc e₀ <;> simp [sgn, h] at hsgn
        · exact (hflow.1 e₀).1 hphi
      have hS_ge2 : 2 ≤ S.card := by omega
      let idx := Fintype.equivFin S
      have hcardS : Fintype.card S = S.card := Fintype.card_coe S
      let w : Fin S.card → ℤ := fun i =>
        if Even S.card then (if Even i.val then 1 else -1)
        else (if i.val = 0 then 1 else if i.val = 1 then 1 else if i.val = 2 then -2
          else if Odd i.val then 1 else -1)
      have hw_nz : ∀ i, w i ≠ 0 := by
        intro i
        dsimp only [w]
        split_ifs <;> decide
      have hw_lt : ∀ i, |w i| < (6 : ℕ) := by
        intro i
        dsimp only [w]
        split_ifs <;> decide
      have hw_sum : (∑ i : Fin S.card, w i) = 0 := by
        dsimp only [w]
        split_ifs with heven
        · obtain ⟨n, hn⟩ := heven
          have hn' : S.card = 2 * n := by omega
          have hfin : (∑ i : Fin S.card, if Even i.val then (1 : ℤ) else -1) =
              ∑ i : Fin (2 * n), if Even i.val then (1 : ℤ) else -1 := by
            exact Fintype.sum_equiv (finCongr hn') _ _ (fun _ => rfl)
          rw [hfin, sum_fin_even_alt n]
        · have hodd : Odd S.card := Nat.not_even_iff_odd.mp heven
          obtain ⟨k, hk⟩ := hodd
          obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
          have hn' : S.card = 2 * n + 3 := by omega
          have hfin : (∑ i : Fin S.card,
              if i.val = 0 then (1 : ℤ) else if i.val = 1 then 1 else if i.val = 2 then -2
                else if Odd i.val then 1 else -1) =
              ∑ i : Fin (2 * n + 3),
                if i.val = 0 then (1 : ℤ) else if i.val = 1 then 1 else if i.val = 2 then -2
                  else if Odd i.val then 1 else -1 := by
            exact Fintype.sum_equiv (finCongr hn') _ _ (fun _ => rfl)
          rw [hfin, sum_fin_three_alt n]
      let ψ : E → ℤ := fun e =>
        if h : e ∈ S then sgn (inSrc e) * w ⟨(idx ⟨e, h⟩).val, by rw [← hcardS]; exact (idx ⟨e, h⟩).isLt⟩
        else 1
      refine ⟨ψ, fun e => ?_, fun v => ?_⟩
      · dsimp only [ψ]
        split_ifs with h
        · constructor
          · apply mul_ne_zero
            · cases hb : inSrc e <;> decide
            · exact hw_nz _
          · have hs : |sgn (inSrc e)| = 1 := by cases hb : inSrc e <;> decide
            rw [abs_mul, hs, one_mul]
            exact hw_lt _
        · exact ⟨by decide, by decide⟩
      · have hsrc_v : Finset.univ.filter (fun e => src e = v) = Finset.univ := by
          ext e; simp [Subsingleton.elim (src e) v]
        have htgt_v : Finset.univ.filter (fun e => tgt e = v) = Finset.univ := by
          ext e; simp [Subsingleton.elim (tgt e) v]
        rw [hsrc_v, htgt_v, ← Finset.sum_add_distrib,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e => e ∈ S)]
        have h_notS : (∑ e ∈ Finset.univ.filter (fun e => e ∉ S),
            (sgn (inSrc e) * ψ e + sgn (inTgt e) * ψ e)) = 0 := by
          apply Finset.sum_eq_zero
          intro e he
          have hne_b : inSrc e ≠ inTgt e := by
            have := (Finset.mem_filter.mp he).2
            simpa [S] using this
          calc sgn (inSrc e) * ψ e + sgn (inTgt e) * ψ e
              = (sgn (inSrc e) + sgn (inTgt e)) * ψ e := by ring
            _ = 0 * ψ e := by rw [sgn_ne_sgn hne_b]
            _ = 0 := zero_mul _
        rw [h_notS, add_zero]
        have h_filtS : Finset.univ.filter (fun e => e ∈ S) = S := by ext e; simp
        rw [h_filtS]
        have h_S_sum : (∑ e ∈ S, (sgn (inSrc e) * ψ e + sgn (inTgt e) * ψ e)) =
            2 * ∑ e ∈ S, sgn (inSrc e) * ψ e := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro e he
          have heq_b : inSrc e = inTgt e := (Finset.mem_filter.mp he).2
          calc sgn (inSrc e) * ψ e + sgn (inTgt e) * ψ e
              = (sgn (inSrc e) + sgn (inTgt e)) * ψ e := by ring
            _ = (2 * sgn (inSrc e)) * ψ e := by rw [sgn_eq_sgn heq_b]
            _ = 2 * (sgn (inSrc e) * ψ e) := by ring
        rw [h_S_sum]
        have h_bij : (∑ e ∈ S, sgn (inSrc e) * ψ e) = ∑ i : Fin S.card, w i := by
          rw [← Finset.sum_attach S]
          have h_eq_fn : ∀ e : S, sgn (inSrc e.1) * ψ e.1 =
              w ⟨(idx e).val, by rw [← hcardS]; exact (idx e).isLt⟩ := by
            intro e
            dsimp only [ψ]
            rw [dif_pos e.2, ← mul_assoc, sgn_sq (inSrc e.1), one_mul]
          simp_rw [h_eq_fn]
          let eFin : S ≃ Fin S.card := idx.trans (finCongr hcardS)
          exact Fintype.sum_equiv eFin _ w (fun _ => rfl)
        rw [h_bij, hw_sum, mul_zero]
  · refine ⟨fun _ => 1, fun _ => ⟨one_ne_zero, by norm_num⟩, fun v => (hne ⟨v⟩).elim⟩

def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V)
    (inSrc inTgt : E → Bool),
    2 ≤ Fintype.card V → (∀ e, inSrc e ≠ inTgt e) →
    (∃ (k : ℕ) (φ : E → ℤ), 7 ≤ k ∧ IsNowhereZeroFlow src tgt inSrc inTgt k φ) →
      ∃ φ : E → ℤ, IsNowhereZeroFlow src tgt inSrc inTgt 6 φ

def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V)
    (inSrc inTgt : E → Bool),
    2 ≤ Fintype.card V → (∃ e, inSrc e = inTgt e) →
    (∃ (k : ℕ) (φ : E → ℤ), 7 ≤ k ∧ IsNowhereZeroFlow src tgt inSrc inTgt k φ) →
      ∃ φ : E → ℤ, IsNowhereZeroFlow src tgt inSrc inTgt 6 φ

theorem main : H1 → H2 → type_of% @OMA.S_opg_bouchets_6_flow_conjecture.main := by
  intro h1 h2 V E _ _ _ src tgt inSrc inTgt ⟨k, φ, hflow⟩
  by_cases hk : k ≤ 6
  · exact ⟨φ, fun e => ⟨(hflow.1 e).1, lt_of_lt_of_le (hflow.1 e).2 (by exact_mod_cast hk)⟩, hflow.2⟩
  · push Not at hk
    by_cases hV : Fintype.card V ≤ 1
    · exact card_le_one_six_flow src tgt inSrc inTgt hflow hV
    · push Not at hV
      by_cases horient : ∀ e, inSrc e ≠ inTgt e
      · exact h1 V E src tgt inSrc inTgt hV horient ⟨k, φ, hk, hflow⟩
      · push Not at horient
        exact h2 V E src tgt inSrc inTgt hV horient ⟨k, φ, hk, hflow⟩

end OMA.R_opg_bouchets_6_flow_conjecture_R1
