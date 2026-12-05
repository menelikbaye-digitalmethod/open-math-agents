import OMAStatements.S_oeis_a335571
import Mathlib

open OMA.S_oeis_a335571 Filter Asymptotics

private def Hs : Finset ℕ := {0, 30, 32, 36}

private def Ms : Finset ℕ := Finset.range 36 \ {0, 30, 32}

private noncomputable def gg (k x : ℕ) : ℝ := (x : ℝ) / Real.log (x : ℝ) ^ k

private lemma Hs_card : Hs.card = 4 := by unfold Hs; decide

private lemma wit : ∀ d ∈ Hs, (11 + d).Prime := by
  simp only [Hs, Finset.mem_insert, Finset.mem_singleton]
  rintro d (rfl | rfl | rfl | rfl) <;> norm_num

private lemma adm : Admissible Hs := by
  intro p hp
  by_cases h : p = 11 ∨ p = 41 ∨ p = 43 ∨ p = 47
  · refine ⟨2, fun d hd => ?_⟩
    simp only [Hs, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases h with rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl <;> decide
  · refine ⟨11, fun d hd hdvd => h ?_⟩
    have := (Nat.prime_dvd_prime_iff_eq hp (wit d hd)).1 hdvd
    simp only [Hs, Finset.mem_insert, Finset.mem_singleton] at hd
    omega

private lemma step (a b : ℕ) (ha : a.Prime) (hab : a < b)
    (h : ∀ c, a < c → c < b → ¬ c.Prime) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a + 1 := by
  have aux : ∀ c, a + 1 ≤ c → c ≤ b → Nat.count Nat.Prime c = Nat.count Nat.Prime a + 1 := by
    intro c hc
    induction c, hc using Nat.le_induction with
    | base =>
      intro _
      rw [Nat.count_succ, if_pos ha]
    | succ c hc ih =>
      intro hcb
      rw [Nat.count_succ, if_neg (h c (by omega) (by omega)), ih (by omega), add_zero]
  exact aux b hab le_rfl

private lemma fermat (n : ℕ) (hp : (n + 32).Prime) :
    (n + 30) ^ (n + 36) % (n + 32) = n % (n + 32) := by
  have : Fact (n + 32).Prime := ⟨hp⟩
  have key : (((n + 30) ^ (n + 36) : ℕ) : ZMod (n + 32)) = (n : ZMod (n + 32)) := by
    push_cast
    have hn : (n : ZMod (n + 32)) = -32 :=
      eq_neg_of_add_eq_zero_left (by exact_mod_cast ZMod.natCast_self (n + 32))
    have h2 : (-2 : ZMod (n + 32)) ≠ 0 := by
      intro h
      have h3 : ((2 : ℕ) : ZMod (n + 32)) = 0 := by
        rw [Nat.cast_ofNat]
        exact neg_eq_zero.1 h
      have h4 := congrArg ZMod.val h3
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 < n + 32), ZMod.val_zero] at h4
      omega
    rw [hn, show (-32 + 30 : ZMod (n + 32)) = -2 by ring,
      show n + 36 = (n + 32 - 1) + 5 by omega, pow_add, ZMod.pow_card_sub_one_eq_one h2, one_mul]
    norm_num
  have hv := congrArg ZMod.val key
  rwa [ZMod.val_natCast, ZMod.val_natCast] at hv

theorem OMA.solution : type_of% @OMA.S_oeis_a335571.main := by
  intro ptc
  have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hne0 : ∀ᶠ x : ℕ in atTop, Real.log (x : ℝ) ^ 4 ≠ 0 :=
    (hlog.eventually_gt_atTop 0).mono fun x hx => (pow_pos hx 4).ne'
  have hg1 : (fun _ : ℕ => (1 : ℝ)) =o[atTop] gg 4 := by
    have h := (Real.isLittleO_pow_log_id_atTop (n := 4)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
    exact (h.mul_isBigO (isBigO_refl (fun x : ℕ => (Real.log (x : ℝ) ^ 4)⁻¹) atTop)).congr'
      (hne0.mono fun x hx => mul_inv_cancel₀ hx)
      (Eventually.of_forall fun x => (div_eq_mul_inv _ _).symm)
  have g54 : gg 5 =o[atTop] gg 4 := by
    have h0 : (fun x : ℕ => (Real.log (x : ℝ))⁻¹) =o[atTop] (fun _ => (1 : ℝ)) :=
      (isLittleO_one_iff ℝ).2 hlog.inv_tendsto_atTop
    exact ((isBigO_refl (gg 4) atTop).mul_isLittleO h0).congr
      (fun x => by unfold gg; rw [← div_eq_mul_inv, div_div, ← pow_succ])
      (fun x => mul_one _)
  have hbad : ∀ m ∈ Ms, (fun x => (count (insert m Hs) x : ℝ)) =o[atTop] gg 4 := by
    intro m hm
    have hmH : m ∉ Hs := by
      simp only [Ms, Hs, Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton] at hm ⊢
      omega
    by_cases hA : Admissible (insert m Hs)
    · have h5 := (ptc _ (Finset.insert_nonempty _ _) hA).isBigO
      have hc : (insert m Hs).card = 5 := by rw [Finset.card_insert_of_notMem hmH, Hs_card]
      have h6 : (fun x => (count (insert m Hs) x : ℝ)) =O[atTop]
          (fun x => singSeries (insert m Hs) * gg 5 x) :=
        h5.congr_right fun x => by simp only [gg, hc, mul_div_assoc]
      exact (h6.trans (isBigO_const_mul_self _ _ _)).trans_isLittleO g54
    · simp only [Admissible, not_forall, not_exists, not_not] at hA
      obtain ⟨q, hq, hr⟩ := hA
      have hle : ∀ x, count (insert m Hs) x ≤ q + 1 := by
        intro x
        unfold count
        refine le_trans (Finset.card_le_card (t := Finset.range (q + 1)) fun n hn => ?_)
          (Finset.card_range _).le
        rw [Finset.mem_filter] at hn
        obtain ⟨d, hd, hdvd⟩ := hr n
        have := (Nat.prime_dvd_prime_iff_eq hq (hn.2 d hd)).1 hdvd
        rw [Finset.mem_range]
        omega
      have h6 : (fun x => (count (insert m Hs) x : ℝ)) =O[atTop] (fun _ => (1 : ℝ)) :=
        IsBigO.of_bound ((q : ℝ) + 1) (Eventually.of_forall fun x => by
          rw [Real.norm_natCast, norm_one, mul_one]
          exact_mod_cast hle x)
      exact h6.trans_isLittleO hg1
  have hG : Set.Infinite {n : ℕ | (∀ d ∈ Hs, (n + d).Prime) ∧ ∀ m ∈ Ms, ¬ (n + m).Prime} := by
    intro hfin
    have hle : ∀ x, count Hs x ≤ hfin.toFinset.card + ∑ m ∈ Ms, count (insert m Hs) x := by
      intro x
      unfold count
      refine le_trans (Finset.card_le_card (t := hfin.toFinset ∪ Ms.biUnion fun m =>
        (Finset.range (x + 1)).filter (fun n => ∀ d ∈ insert m Hs, (n + d).Prime)) ?_)
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
      intro n hn
      rw [Finset.mem_filter] at hn
      rw [Finset.mem_union, Finset.mem_biUnion]
      by_cases hg : ∀ m ∈ Ms, ¬ (n + m).Prime
      · exact Or.inl (hfin.mem_toFinset.2 ⟨hn.2, hg⟩)
      · simp only [not_forall, not_not] at hg
        obtain ⟨m, hm, hp⟩ := hg
        refine Or.inr ⟨m, hm, Finset.mem_filter.2 ⟨hn.1, fun d hd => ?_⟩⟩
        rcases Finset.mem_insert.1 hd with rfl | hd
        · exact hp
        · exact hn.2 d hd
    have hsum : (fun x => (hfin.toFinset.card : ℝ) + ∑ m ∈ Ms, (count (insert m Hs) x : ℝ))
        =o[atTop] gg 4 :=
      ((isBigO_const_const (hfin.toFinset.card : ℝ) (one_ne_zero' ℝ) atTop).trans_isLittleO
        hg1).add (IsLittleO.sum hbad)
    have hc : (fun x => (count Hs x : ℝ)) =o[atTop] gg 4 := by
      refine (IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)).trans_isLittleO hsum
      rw [Real.norm_natCast, one_mul]
      refine le_trans ?_ (le_abs_self _)
      exact_mod_cast hle x
    have h4 := ptc Hs ⟨0, by unfold Hs; decide⟩ adm
    have hs : singSeries Hs ≠ 0 := by
      intro h0
      have hz : (fun x => (count Hs x : ℝ)) =ᶠ[atTop] 0 :=
        isEquivalent_zero_iff_eventually_zero.1
          (h4.congr_right (Eventually.of_forall fun x => by simp [h0]))
      obtain ⟨x, hx, hx'⟩ := ((eventually_ge_atTop 11).and hz).exists
      have : 0 < count Hs x := by
        unfold count
        exact Finset.card_pos.2 ⟨11, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), wit⟩⟩
      exact this.ne' (Nat.cast_eq_zero.1 hx')
    have hgc : gg 4 =O[atTop] (fun x => (count Hs x : ℝ)) :=
      (isBigO_self_const_mul hs (gg 4) atTop).trans
        (h4.isBigO_symm.congr_left fun x => by simp only [gg, Hs_card, mul_div_assoc])
    refine isLittleO_irrefl ?_ (hgc.trans_isLittleO hc)
    refine ((eventually_gt_atTop 1).mono fun x hx => ?_).frequently
    have hx1 : (1 : ℝ) < (x : ℝ) := by exact_mod_cast hx
    exact (div_pos (by linarith) (pow_pos (Real.log_pos hx1) 4)).ne'
  refine (hG.image (f := fun n => Nat.count Nat.Prime n + 1) ?_).mono ?_
  · intro a ha b hb hab
    exact Nat.count_injective (p := Nat.Prime) (ha.1 0 (by unfold Hs; decide))
      (hb.1 0 (by unfold Hs; decide)) (Nat.succ_injective hab)
  · rintro _ ⟨n, hn, rfl⟩
    have p0 : n.Prime := hn.1 0 (by unfold Hs; decide)
    have p30 : (n + 30).Prime := hn.1 30 (by unfold Hs; decide)
    have p32 : (n + 32).Prime := hn.1 32 (by unfold Hs; decide)
    have p36 : (n + 36).Prime := hn.1 36 (by unfold Hs; decide)
    have gap : ∀ c, n < c → c < n + 36 → c ≠ n + 30 → c ≠ n + 32 → ¬ c.Prime := by
      intro c h1 h2 h3 h4
      have := hn.2 (c - n) (by
        simp only [Ms, Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton]
        omega)
      rwa [show n + (c - n) = c by omega] at this
    have e1 := step n (n + 30) p0 (by omega)
      (fun c _ _ => gap c (by omega) (by omega) (by omega) (by omega))
    have e2 := step (n + 30) (n + 32) p30 (by omega)
      (fun c _ _ => gap c (by omega) (by omega) (by omega) (by omega))
    have e3 := step (n + 32) (n + 36) p32 (by omega)
      (fun c _ _ => gap c (by omega) (by omega) (by omega) (by omega))
    have q : ∀ i m, m.Prime → Nat.count Nat.Prime m = Nat.count Nat.Prime n + i →
        prime (Nat.count Nat.Prime n + 1 + i) = m := by
      intro i m hm h
      unfold OMA.S_oeis_a335571.prime
      rw [show Nat.count Nat.Prime n + 1 + i - 1 = Nat.count Nat.Prime m by omega]
      exact Nat.nth_count hm
    have q0 : prime (Nat.count Nat.Prime n + 1) = n := q 0 n p0 rfl
    have q1 : prime (Nat.count Nat.Prime n + 1 + 1) = n + 30 := q 1 _ p30 e1
    have q2 : prime (Nat.count Nat.Prime n + 1 + 2) = n + 32 := q 2 _ p32 (by omega)
    have q3 : prime (Nat.count Nat.Prime n + 1 + 3) = n + 36 := q 3 _ p36 (by omega)
    refine ⟨Nat.le_add_left 1 _, ⟨n + 32, congrArg (· + 32) q0, congrArg (· + 2) q1, q2, q3⟩, ?_⟩
    show prime (Nat.count Nat.Prime n + 1 + 1) ^ prime (Nat.count Nat.Prime n + 1 + 3)
        % prime (Nat.count Nat.Prime n + 1 + 2)
      = prime (Nat.count Nat.Prime n + 1) % prime (Nat.count Nat.Prime n + 1 + 2)
    rw [q0, q1, q2, q3]
    exact fermat n p32
