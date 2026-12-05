import OMAReductions.R_Erdos101_erdos_101_R8_H2_R3_H3_R1

-- Step Erdos101.erdos_101.R8.H2.R3.H3.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R8.H2.R3.H3.R1
-- Credit: @josusanmartin
-- Counting two-step paths p1-u1-p-u2-p2 through each point gives at least 9 d (d-1) ordered pairs per point, and averaging over the |P|^2 ordered pairs gives a pair of distinct foci with eta^2 |P| common neighbours once |P| is large.

open EuclideanGeometry

-- adapted from polar_unique_of_two_pts in reductions/Erdos101.erdos_101.R8.H2.R3.H3.R1.lean
theorem oma_polar_unique {p q u v : ℝ²} (hpq : p ≠ q)
    (hpu : p 0 * u 0 + p 1 * u 1 = 1) (hqu : q 0 * u 0 + q 1 * u 1 = 1)
    (hpv : p 0 * v 0 + p 1 * v 1 = 1) (hqv : q 0 * v 0 + q 1 * v 1 = 1) : u = v := by
  have hdet : p 0 * q 1 - p 1 * q 0 ≠ 0 := by
    intro h0
    have hdiff0 : (p 0 - q 0) * u 0 + (p 1 - q 1) * u 1 = 0 := by linarith
    have h0eq : p 0 - q 0 = 0 := by
      have : (p 0 - q 0) * (p 0 * u 0 + p 1 * u 1) =
          p 0 * ((p 0 - q 0) * u 0 + (p 1 - q 1) * u 1) + (p 0 * q 1 - p 1 * q 0) * u 1 := by ring
      rw [hpu, hdiff0, h0] at this; linarith
    have h1eq : p 1 - q 1 = 0 := by
      have : (p 1 - q 1) * (p 0 * u 0 + p 1 * u 1) =
          p 1 * ((p 0 - q 0) * u 0 + (p 1 - q 1) * u 1) - (p 0 * q 1 - p 1 * q 0) * u 0 := by ring
      rw [hpu, hdiff0, h0] at this; linarith
    apply hpq
    ext i
    fin_cases i
    · change p 0 = q 0; linarith
    · change p 1 = q 1; linarith
  have hu0 : (p 0 * q 1 - p 1 * q 0) * (u 0 - v 0) = 0 := by
    have : (p 0 * q 1 - p 1 * q 0) * (u 0 - v 0) =
        q 1 * ((p 0 * u 0 + p 1 * u 1) - (p 0 * v 0 + p 1 * v 1)) -
        p 1 * ((q 0 * u 0 + q 1 * u 1) - (q 0 * v 0 + q 1 * v 1)) := by ring
    rw [hpu, hpv, hqu, hqv] at this; linarith
  have hu1 : (p 0 * q 1 - p 1 * q 0) * (u 1 - v 1) = 0 := by
    have : (p 0 * q 1 - p 1 * q 0) * (u 1 - v 1) =
        p 0 * ((q 0 * u 0 + q 1 * u 1) - (q 0 * v 0 + q 1 * v 1)) -
        q 0 * ((p 0 * u 0 + p 1 * u 1) - (p 0 * v 0 + p 1 * v 1)) := by ring
    rw [hpu, hpv, hqu, hqv] at this; linarith
  have e0 : u 0 - v 0 = 0 := (mul_eq_zero.mp hu0).resolve_left hdet
  have e1 : u 1 - v 1 = 0 := (mul_eq_zero.mp hu1).resolve_left hdet
  ext i
  fin_cases i
  · change u 0 = v 0; linarith
  · change u 1 = v 1; linarith

lemma oma_star_lb {α β : Type*} [DecidableEq α] [DecidableEq β] (P : Finset α) (U : Finset β)
    (inc : α → β → Prop)
    (huniq : ∀ p a u v, p ≠ a → inc p u → inc a u → inc p v → inc a v → u = v)
    (Q : β → Finset α) (hQ : ∀ u x, x ∈ Q u ↔ x ∈ P ∧ inc x u) (hQc : ∀ u ∈ U, (Q u).card = 4)
    (D : α → Finset β) (hD : ∀ p u, u ∈ D p ↔ u ∈ U ∧ inc p u)
    (C : α → α → Finset α)
    (hC : ∀ p1 p2 p, p ∈ C p1 p2 ↔ p ∈ P ∧ (p ≠ p1 ∧ p ≠ p2 ∧ ∃ u1 ∈ U, ∃ u2 ∈ U, u1 ≠ u2 ∧
      inc p1 u1 ∧ inc p u1 ∧ inc p2 u2 ∧ inc p u2))
    (p : α) (hp : p ∈ P) :
    9 * ((D p).card * (D p).card - (D p).card) ≤
      ((P ×ˢ P).filter (fun ab => p ∈ C ab.1 ab.2)).card := by
  have h3 : ∀ u ∈ D p, ((Q u).erase p).card = 3 := by
    intro u hu
    have hu' := (hD p u).mp hu
    rw [Finset.card_erase_of_mem ((hQ u p).mpr ⟨hp, hu'.2⟩), hQc u hu'.1]
  have hsig : ((D p).offDiag.sigma (fun w => ((Q w.1).erase p) ×ˢ ((Q w.2).erase p))).card =
      9 * ((D p).card * (D p).card - (D p).card) := by
    have hc : ∀ w ∈ (D p).offDiag, (((Q w.1).erase p) ×ˢ ((Q w.2).erase p)).card = 9 := by
      intro w hw
      have hw' := Finset.mem_offDiag.mp hw
      rw [Finset.card_product, h3 _ hw'.1, h3 _ hw'.2.1]
    rw [Finset.card_sigma, Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul,
      Finset.offDiag_card, mul_comm]
  rw [← hsig]
  apply Finset.card_le_card_of_injOn (fun x => x.2)
  · intro x hx
    try simp only [Finset.mem_coe] at hx ⊢
    obtain ⟨⟨u1, u2⟩, ⟨a, b⟩⟩ := x
    rw [Finset.mem_sigma] at hx
    obtain ⟨hw, hab⟩ := hx
    obtain ⟨h1, h2, h12⟩ := Finset.mem_offDiag.mp hw
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hap, ha⟩ := Finset.mem_erase.mp ha
    obtain ⟨hbp, hb⟩ := Finset.mem_erase.mp hb
    have hu1 := (hD p u1).mp h1
    have hu2 := (hD p u2).mp h2
    have ha' := (hQ u1 a).mp ha
    have hb' := (hQ u2 b).mp hb
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ha'.1, hb'.1⟩, (hC a b p).mpr ⟨hp, Ne.symm hap, Ne.symm hbp, u1, hu1.1, u2, hu2.1, h12,
      ha'.2, hu1.2, hb'.2, hu2.2⟩⟩
  · intro x hx y hy hxy
    try simp only [Finset.mem_coe] at hx hy
    obtain ⟨⟨u1, u2⟩, ⟨a, b⟩⟩ := x
    obtain ⟨⟨v1, v2⟩, ⟨a', b'⟩⟩ := y
    have hh : (a, b) = (a', b') := hxy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
    rw [Finset.mem_sigma] at hx hy
    obtain ⟨hw, hab⟩ := hx
    obtain ⟨hw', hab'⟩ := hy
    obtain ⟨h1, h2, _⟩ := Finset.mem_offDiag.mp hw
    obtain ⟨h1', h2', _⟩ := Finset.mem_offDiag.mp hw'
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨ha2, hb2⟩ := Finset.mem_product.mp hab'
    obtain ⟨hap, ha⟩ := Finset.mem_erase.mp ha
    obtain ⟨hbp, hb⟩ := Finset.mem_erase.mp hb
    have e1 : u1 = v1 := huniq p a u1 v1 (Ne.symm hap) ((hD p u1).mp h1).2 ((hQ u1 a).mp ha).2
      ((hD p v1).mp h1').2 ((hQ v1 a).mp (Finset.mem_erase.mp ha2).2).2
    have e2 : u2 = v2 := huniq p b u2 v2 (Ne.symm hbp) ((hD p u2).mp h2).2 ((hQ u2 b).mp hb).2
      ((hD p v2).mp h2').2 ((hQ v2 b).mp (Finset.mem_erase.mp hb2).2).2
    subst e1; subst e2; rfl

lemma oma_pair_count {α β : Type*} [DecidableEq α] [DecidableEq β] (P : Finset α) (U : Finset β)
    (inc : α → β → Prop) (η : ℝ) (hη : 0 < η)
    (huniq : ∀ p a u v, p ≠ a → inc p u → inc a u → inc p v → inc a v → u = v)
    (Q : β → Finset α) (hQ : ∀ u x, x ∈ Q u ↔ x ∈ P ∧ inc x u) (hQc : ∀ u ∈ U, (Q u).card = 4)
    (D : α → Finset β) (hD : ∀ p u, u ∈ D p ↔ u ∈ U ∧ inc p u)
    (hDc : ∀ p ∈ P, η * (P.card : ℝ) ≤ (D p).card)
    (C : α → α → Finset α)
    (hC : ∀ p1 p2 p, p ∈ C p1 p2 ↔ p ∈ P ∧ (p ≠ p1 ∧ p ≠ p2 ∧ ∃ u1 ∈ U, ∃ u2 ∈ U, u1 ≠ u2 ∧
      inc p1 u1 ∧ inc p u1 ∧ inc p2 u2 ∧ inc p u2))
    (hn : 9 / (8 * η) + 1 ≤ (P.card : ℝ)) :
    ∃ p1 ∈ P, ∃ p2 ∈ P, p1 ≠ p2 ∧ η ^ 2 * (P.card : ℝ) ≤ ((C p1 p2).card : ℝ) := by
  set n : ℝ := (P.card : ℝ) with hn_def
  have hpos : 0 < n := by have : 0 < 9 / (8 * η) := by positivity
                          linarith
  have hPne : P.Nonempty := by
    have h0 : (0 : ℝ) < (P.card : ℝ) := hpos
    exact Finset.card_pos.mp (by exact_mod_cast h0)
  have hηn : 1 ≤ η * n := by
    have h1 : 9 / (8 * η) * η = 9 / 8 := by field_simp
    nlinarith
  -- double counting
  have hswap : ∑ ab ∈ P ×ˢ P, ((C ab.1 ab.2).card : ℝ) =
      ∑ p ∈ P, (((P ×ˢ P).filter (fun ab => p ∈ C ab.1 ab.2)).card : ℝ) := by
    have e1 : ∀ ab : α × α, ((C ab.1 ab.2).card : ℝ) = ∑ p ∈ P, if p ∈ C ab.1 ab.2 then (1 : ℝ) else 0 := by
      intro ab
      rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext x
      simp only [Finset.mem_inter]
      exact ⟨fun h => ⟨((hC _ _ x).mp h).1, h⟩, fun h => h.2⟩
    have e2 : ∀ p : α, (((P ×ˢ P).filter (fun ab => p ∈ C ab.1 ab.2)).card : ℝ) =
        ∑ ab ∈ P ×ˢ P, if p ∈ C ab.1 ab.2 then (1 : ℝ) else 0 := by
      intro p
      rw [Finset.card_filter]; push_cast; rfl
    simp_rw [e1, e2]
    exact Finset.sum_comm
  have hlow : ∀ p ∈ P, 9 * (η * n) * (η * n - 1) ≤
      (((P ×ˢ P).filter (fun ab => p ∈ C ab.1 ab.2)).card : ℝ) := by
    intro p hp
    have h := oma_star_lb P U inc huniq Q hQ hQc D hD C hC p hp
    have hd := hDc p hp
    set d := (D p).card
    have hcast : ((9 * (d * d - d) : ℕ) : ℝ) = 9 * ((d : ℝ) * d - d) := by
      rw [Nat.cast_mul, Nat.cast_sub (Nat.le_mul_self d)]; push_cast; ring
    have h' : 9 * ((d : ℝ) * d - d) ≤
        (((P ×ˢ P).filter (fun ab => p ∈ C ab.1 ab.2)).card : ℝ) := by
      rw [← hcast]; exact_mod_cast h
    nlinarith
  by_contra hcon
  push_neg at hcon
  have hall : ∀ ab ∈ P ×ˢ P, ((C ab.1 ab.2).card : ℝ) < η ^ 2 * n := by
    intro ab hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    by_cases he : ab.1 = ab.2
    · have : C ab.1 ab.2 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨_, hx1, _, u1, _, u2, _, hne, h1, h2, h3, h4⟩ := (hC _ _ x).mp hx
        rw [← he] at h3
        exact hne (huniq x ab.1 u1 u2 hx1 h2 h1 h4 h3)
      rw [this]; simp; positivity
    · exact hcon ab.1 ha ab.2 hb he
  have hsum_lt : ∑ ab ∈ P ×ˢ P, ((C ab.1 ab.2).card : ℝ) < ∑ ab ∈ P ×ˢ P, η ^ 2 * n :=
    Finset.sum_lt_sum_of_nonempty (hPne.product hPne) hall
  rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, hswap] at hsum_lt
  have hsum_ge : ∑ p ∈ P, 9 * (η * n) * (η * n - 1) ≤
      ∑ p ∈ P, (((P ×ˢ P).filter (fun ab => p ∈ C ab.1 ab.2)).card : ℝ) := Finset.sum_le_sum hlow
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_ge
  push_cast at hsum_lt
  rw [← hn_def] at hsum_lt hsum_ge
  have h1 : 9 / (8 * η) * η = 9 / 8 := by field_simp
  have key : η ^ 2 * n ≤ 9 * η * (η * n - 1) := by nlinarith
  have : n * (n * (η ^ 2 * n)) ≤ n * (9 * (η * n) * (η * n - 1)) := by
    have := mul_le_mul_of_nonneg_left key (le_of_lt (mul_pos hpos hpos))
    nlinarith
  linarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R8_H2_R3_H3_R1.H1 := by
  intro η hη _
  refine ⟨⌈9 / (8 * η)⌉₊ + 1, ?_⟩
  intro P U hN hU hP
  classical
  have hn : 9 / (8 * η) + 1 ≤ (P.card : ℝ) := by
    have h1 := Nat.le_ceil (9 / (8 * η))
    have h2 : ((⌈9 / (8 * η)⌉₊ + 1 : ℕ) : ℝ) ≤ P.card := by exact_mod_cast hN
    push_cast at h2; linarith
  refine oma_pair_count P U (fun p u => p 0 * u 0 + p 1 * u 1 = 1) η hη
    (fun p a u v h1 h2 h3 h4 h5 => oma_polar_unique h1 h2 h3 h4 h5) _ ?_ hU _ ?_ hP _ ?_ hn
  · intro u x; exact Finset.mem_filter
  · intro p u; exact Finset.mem_filter
  · intro p1 p2 p; exact Finset.mem_filter
