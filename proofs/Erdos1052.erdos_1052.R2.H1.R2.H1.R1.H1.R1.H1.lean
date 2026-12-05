import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H1.R1.H1: a unitary perfect number with at least four
-- simple odd prime factors and at most five distinct prime factors is 87360.

namespace OMA.Helpers

theorem upn87360_step {c A : ℕ} (h : c ≤ A) : c * (1 + A) ≤ (1 + c) * A := by
  nlinarith

theorem upn87360_ratio {x k A B : ℕ} (hx : 8 ≤ x) (E : (1 + x) * A = k * (x * B)) :
    8 * k * B ≤ 9 * A := by
  have h : (1 + x) * (8 * k * B) ≤ (1 + x) * (9 * A) := by
    have e : (1 + x) * (9 * A) = 9 * (k * (x * B)) := by rw [← E]; ring
    rw [e]
    nlinarith [Nat.mul_le_mul_left (k * B) hx]
  exact Nat.le_of_mul_le_mul_left h (by omega)

/-- The case `q₁ = 3, q₂ = 5`: the remaining pair. -/
theorem upn87360_case35 (a q2 q3 : ℕ) (hp2 : q2.Prime) (hp3 : q3.Prime)
    (o2 : q2 % 2 = 1) (o3 : q3 % 2 = 1) (h12 : 5 < q2) (h23 : q2 < q3) (ha : 3 ≤ a)
    (E : (1 + 2 ^ a) * ((1 + 3) * (1 + 5) * (1 + q2) * (1 + q3)) =
      2 * (2 ^ a * (3 * 5 * q2 * q3))) :
    a = 6 ∧ q2 = 7 ∧ q3 = 13 := by
  have hx8 : 8 ≤ 2 ^ a := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have r : 8 * (2 * 15) * (q2 * q3) ≤ 9 * (24 * ((1 + q2) * (1 + q3))) :=
    upn87360_ratio hx8 (by linarith [E])
  have hq2 : q2 ≤ 17 := by
    by_contra h
    have b : 19 * 21 * ((1 + q2) * (1 + q3)) ≤ 20 * 22 * (q2 * q3) := by
      calc 19 * 21 * ((1 + q2) * (1 + q3)) = (19 * (1 + q2)) * (21 * (1 + q3)) := by ring
        _ ≤ ((1 + 19) * q2) * ((1 + 21) * q3) :=
          Nat.mul_le_mul (upn87360_step (by omega)) (upn87360_step (by omega))
        _ = 20 * 22 * (q2 * q3) := by ring
    have : 0 < q2 * q3 := Nat.mul_pos (by omega) (by omega)
    nlinarith
  interval_cases q2 <;> try omega
  all_goals try (norm_num at hp2)
  · -- q2 = 7
    have hq3 : 11 ≤ q3 := by
      rcases (show q3 = 9 ∨ 11 ≤ q3 by omega) with h | h
      · subst h; norm_num at hp3
      · exact h
    have hb : a ≤ 8 := by
      by_contra h
      have hx : 512 ≤ 2 ^ a := by
        calc 512 = 2 ^ 9 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
      generalize 2 ^ a = x at E hx
      nlinarith [hx, hq3]
    interval_cases a <;> norm_num at E <;> omega
  · -- q2 = 11
    have hb : a ≤ 3 := by
      by_contra h
      have hx : 16 ≤ 2 ^ a := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hq3 : 13 ≤ q3 := by omega
      generalize 2 ^ a = x at E hx
      nlinarith [hx, hq3]
    interval_cases a; norm_num at E; omega
  · -- q2 = 13
    have hb : a ≤ 3 := by
      by_contra h
      have hx : 16 ≤ 2 ^ a := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hq3 : 15 ≤ q3 := by omega
      generalize 2 ^ a = x at E hx
      nlinarith [hx, hq3]
    interval_cases a; norm_num at E; omega
  · -- q2 = 17
    have hb : a ≤ 3 := by
      by_contra h
      have hx : 16 ≤ 2 ^ a := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hq3 : 19 ≤ q3 := by omega
      generalize 2 ^ a = x at E hx
      nlinarith [hx, hq3]
    interval_cases a; norm_num at E; omega

/-- The case `q₁ = 3, q₂ = 7`: no solution. -/
theorem upn87360_case37 (a q2 q3 : ℕ) (hp2 : q2.Prime)
    (o2 : q2 % 2 = 1) (o3 : q3 % 2 = 1) (h12 : 7 < q2) (h23 : q2 < q3) (ha : 3 ≤ a)
    (E : (1 + 2 ^ a) * ((1 + 3) * (1 + 7) * (1 + q2) * (1 + q3)) =
      2 * (2 ^ a * (3 * 7 * q2 * q3))) : False := by
  have hx8 : 8 ≤ 2 ^ a := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have r : 8 * (2 * 21) * (q2 * q3) ≤ 9 * (32 * ((1 + q2) * (1 + q3))) :=
    upn87360_ratio hx8 (by linarith [E])
  have hq2 : q2 ≤ 11 := by
    by_contra h
    have b : 13 * 15 * ((1 + q2) * (1 + q3)) ≤ 14 * 16 * (q2 * q3) := by
      calc 13 * 15 * ((1 + q2) * (1 + q3)) = (13 * (1 + q2)) * (15 * (1 + q3)) := by ring
        _ ≤ ((1 + 13) * q2) * ((1 + 15) * q3) :=
          Nat.mul_le_mul (upn87360_step (by omega)) (upn87360_step (by omega))
        _ = 14 * 16 * (q2 * q3) := by ring
    have : 0 < q2 * q3 := Nat.mul_pos (by omega) (by omega)
    nlinarith
  interval_cases q2 <;> try omega
  all_goals try (norm_num at hp2)
  have hb : a ≤ 3 := by
    by_contra h
    have hx : 16 ≤ 2 ^ a := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hq3 : 13 ≤ q3 := by omega
    generalize 2 ^ a = x at E hx
    nlinarith [hx, hq3]
  interval_cases a; norm_num at E; omega

/-- The arithmetic core: `(1 + 2 ^ a) ∏ (1 + q_i) = 2 ^ (a + 1) ∏ q_i` for odd primes
`q₀ < q₁ < q₂ < q₃` has the single solution `a = 6`, `(3, 5, 7, 13)`. -/
theorem upn87360_arith (a q0 q1 q2 q3 : ℕ) (hp0 : q0.Prime) (hp1 : q1.Prime)
    (hp2 : q2.Prime) (hp3 : q3.Prime) (n0 : q0 ≠ 2) (n1 : q1 ≠ 2) (n2 : q2 ≠ 2) (n3 : q3 ≠ 2)
    (h01 : q0 < q1) (h12 : q1 < q2) (h23 : q2 < q3)
    (E : (1 + 2 ^ a) * ((1 + q0) * (1 + q1) * (1 + q2) * (1 + q3)) =
      2 * (2 ^ a * (q0 * q1 * q2 * q3))) :
    a = 6 ∧ q0 = 3 ∧ q1 = 5 ∧ q2 = 7 ∧ q3 = 13 := by
  have o0 := Nat.odd_iff.mp (hp0.odd_of_ne_two n0)
  have o1 := Nat.odd_iff.mp (hp1.odd_of_ne_two n1)
  have o2 := Nat.odd_iff.mp (hp2.odd_of_ne_two n2)
  have o3 := Nat.odd_iff.mp (hp3.odd_of_ne_two n3)
  have g0 : 3 ≤ q0 := by have := hp0.two_le; omega
  -- the four even factors force `a ≥ 3`
  have ha : 3 ≤ a := by
    by_contra h
    have h16 : 2 * 2 * 2 * 2 ∣ (1 + q0) * (1 + q1) * (1 + q2) * (1 + q3) :=
      Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (by omega) (by omega)) (by omega))
        (by omega)
    have hodd : (q0 * q1 * q2 * q3) % 2 = 1 := by
      simp [Nat.mul_mod, o0, o1, o2, o3]
    have h16' : 16 ∣ 2 * (2 ^ a * (q0 * q1 * q2 * q3)) := by
      rw [← E]; exact Dvd.dvd.mul_left h16 _
    interval_cases a <;> omega
  have hx8 : 8 ≤ 2 ^ a := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have r : 8 * 2 * (q0 * q1 * q2 * q3) ≤ 9 * ((1 + q0) * (1 + q1) * (1 + q2) * (1 + q3)) :=
    upn87360_ratio hx8 (by linarith [E])
  have hpos : 0 < q0 * q1 * q2 * q3 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  -- `q₀ = 3`
  have e0 : q0 = 3 := by
    by_contra h
    have b : 5 * 7 * 9 * 11 * ((1 + q0) * (1 + q1) * (1 + q2) * (1 + q3)) ≤
        6 * 8 * 10 * 12 * (q0 * q1 * q2 * q3) := by
      calc 5 * 7 * 9 * 11 * ((1 + q0) * (1 + q1) * (1 + q2) * (1 + q3))
          = (5 * (1 + q0)) * (7 * (1 + q1)) * (9 * (1 + q2)) * (11 * (1 + q3)) := by ring
        _ ≤ ((1 + 5) * q0) * ((1 + 7) * q1) * ((1 + 9) * q2) * ((1 + 11) * q3) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (upn87360_step (by omega))
            (upn87360_step (by omega))) (upn87360_step (by omega))) (upn87360_step (by omega))
        _ = 6 * 8 * 10 * 12 * (q0 * q1 * q2 * q3) := by ring
    nlinarith
  subst e0
  -- `q₁ ≤ 9`
  have hq1 : q1 ≤ 9 := by
    by_contra h
    have b : 11 * 13 * 15 * ((1 + q1) * (1 + q2) * (1 + q3)) ≤
        12 * 14 * 16 * (q1 * q2 * q3) := by
      calc 11 * 13 * 15 * ((1 + q1) * (1 + q2) * (1 + q3))
          = (11 * (1 + q1)) * (13 * (1 + q2)) * (15 * (1 + q3)) := by ring
        _ ≤ ((1 + 11) * q1) * ((1 + 13) * q2) * ((1 + 15) * q3) :=
          Nat.mul_le_mul (Nat.mul_le_mul (upn87360_step (by omega))
            (upn87360_step (by omega))) (upn87360_step (by omega))
        _ = 12 * 14 * 16 * (q1 * q2 * q3) := by ring
    have : 0 < q1 * q2 * q3 := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    nlinarith
  interval_cases q1 <;> try omega
  all_goals try (norm_num at hp1)
  · obtain ⟨h1, h2, h3⟩ := upn87360_case35 a q2 q3 hp2 hp3 o2 o3 h12 h23 ha E
    exact ⟨h1, rfl, rfl, h2, h3⟩
  · exact (upn87360_case37 a q2 q3 hp2 o2 o3 h12 h23 ha E).elim

/-- Sorting a four-element set of naturals into `q₀ < q₁ < q₂ < q₃`. -/
theorem upn87360_sort (S : Finset ℕ) (hS : S.card = 4) (F : ℕ → ℕ) :
    ∃ q0 q1 q2 q3 : ℕ, q0 ∈ S ∧ q1 ∈ S ∧ q2 ∈ S ∧ q3 ∈ S ∧ q0 < q1 ∧ q1 < q2 ∧ q2 < q3 ∧
      ∏ q ∈ S, F q = F q0 * F q1 * F q2 * F q3 ∧ ∏ q ∈ S, q = q0 * q1 * q2 * q3 := by
  set f := S.orderEmbOfFin hS
  have key : ∀ G : ℕ → ℕ, ∏ q ∈ S, G q = G (f 0) * G (f 1) * G (f 2) * G (f 3) := by
    intro G
    calc ∏ q ∈ S, G q = ∏ q ∈ Finset.univ.map f.toEmbedding, G q := by
          rw [Finset.map_orderEmbOfFin_univ]
      _ = ∏ i, G (f i) := Finset.prod_map _ _ _
      _ = G (f 0) * G (f 1) * G (f 2) * G (f 3) := Fin.prod_univ_four _
  refine ⟨f 0, f 1, f 2, f 3, Finset.orderEmbOfFin_mem S hS 0, Finset.orderEmbOfFin_mem S hS 1,
    Finset.orderEmbOfFin_mem S hS 2, Finset.orderEmbOfFin_mem S hS 3,
    f.strictMono (by decide), f.strictMono (by decide), f.strictMono (by decide), key F,
    key (fun q => q)⟩

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1.H1 := by
  intro n hn hcard hle5
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) with hSdef
  have hSsub : S ⊆ n.primeFactors := Finset.filter_subset _ _
  have hSmem : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ n.factorization q = 1 := by
    intro q hq
    rw [hSdef, Finset.mem_filter] at hq
    exact ⟨Nat.prime_of_mem_primeFactors hq.1, hq.2.1, hq.2.2⟩
  have h2notS : 2 ∉ S := fun h => (hSmem 2 h).2.1 rfl
  -- `n` is even
  have h2 : 2 ∈ n.primeFactors := by
    by_contra h2
    have hdvd : ∏ _p ∈ n.primeFactors, 2 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hne : p ≠ 2 := fun h => h2 (h ▸ hp)
      have ho := Nat.odd_iff.mp ((hpp.odd_of_ne_two hne).pow (n := n.factorization p))
      omega
    rw [Finset.prod_const, hsum] at hdvd
    have hn2 : ¬ 2 ∣ n := fun h => h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hpos.ne'⟩)
    have hc4 : 4 ≤ n.primeFactors.card := le_trans hcard (Finset.card_le_card hSsub)
    have h4 : 2 ^ 2 ∣ 2 * n := (Nat.pow_dvd_pow 2 (by omega)).trans hdvd
    omega
  have hsub2 : insert 2 S ⊆ n.primeFactors := Finset.insert_subset h2 hSsub
  have hcardI : (insert 2 S).card = S.card + 1 := Finset.card_insert_of_notMem h2notS
  have hS4 : S.card = 4 := by
    have := Finset.card_le_card hsub2
    omega
  have hPF : n.primeFactors = insert 2 S :=
    (Finset.eq_of_subset_of_card_le hsub2 (by omega)).symm
  have hcongr : ∀ G : ℕ → ℕ, ∏ q ∈ S, G (q ^ n.factorization q) = ∏ q ∈ S, G q := fun G =>
    Finset.prod_congr rfl (fun q hq => by rw [(hSmem q hq).2.2, pow_one])
  rw [hPF, Finset.prod_insert h2notS, hcongr (fun m => 1 + m)] at hsum
  have hself := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hpos.ne'
  rw [hPF, Finset.prod_insert h2notS, hcongr (fun m => m)] at hself
  have E := hsum.trans (congrArg (fun m => 2 * m) hself.symm)
  obtain ⟨q0, q1, q2, q3, m0, m1, m2, m3, h01, h12, h23, hP1, hP0⟩ :=
    upn87360_sort S hS4 (fun q => 1 + q)
  rw [hP1, hP0] at E
  obtain ⟨ha, e0, e1, e2, e3⟩ := upn87360_arith _ q0 q1 q2 q3 (hSmem q0 m0).1 (hSmem q1 m1).1
    (hSmem q2 m2).1 (hSmem q3 m3).1 (hSmem q0 m0).2.1 (hSmem q1 m1).2.1 (hSmem q2 m2).2.1
    (hSmem q3 m3).2.1 h01 h12 h23 E
  rw [← hself, hP0, ha, e0, e1, e2, e3]
  norm_num
-- Re-run after the statement or reduction merged upstream.
