import OMAStatements.S_mo_102257
import Mathlib

open Polynomial

private lemma qper (f : ℚ[X]) (F : ℤ → ℤ) (hF : ∀ x : ℤ, f.eval (x : ℚ) = (F x : ℚ))
    (q : ℕ) (hq : q.Prime) : ∃ E : ℕ, ∀ x : ℤ, (q : ℤ) ∣ F (x + (q : ℤ) ^ E) - F x := by
  obtain ⟨b, hb, hg⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) f
  set g := IsLocalization.integerNormalization (nonZeroDivisors ℤ) f
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hgev : ∀ z : ℤ, g.eval z = b * F z := by
    intro z
    have h1 := congrArg (fun p => p.eval (z : ℚ)) hg
    rw [show algebraMap ℤ ℚ = Int.castRingHom ℚ from rfl, eval_intCast_map, eval_smul, hF] at h1
    simp only [Int.coe_castRingHom, zsmul_eq_mul, Int.cast_id] at h1
    exact_mod_cast h1
  obtain ⟨v, b', hb', hbv⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hb0) q hq.ne_one
  refine ⟨v + 1, fun x => ?_⟩
  have hd := sub_dvd_eval_sub (x + (q : ℤ) ^ (v + 1)) x g
  rw [hgev, hgev, add_sub_cancel_left, ← mul_sub] at hd
  set Δ := F (x + (q : ℤ) ^ (v + 1)) - F x
  have hd' : q ^ (v + 1) ∣ b.natAbs * Δ.natAbs := by
    rw [← Int.natAbs_mul, ← Int.natCast_dvd]
    exact_mod_cast hd
  rw [hbv, pow_succ, mul_assoc] at hd'
  have h2 : q ∣ b' * Δ.natAbs := Nat.dvd_of_mul_dvd_mul_left (pow_pos hq.pos v) hd'
  rcases (Nat.Prime.dvd_mul hq).mp h2 with h | h
  · exact absurd h hb'
  · exact Int.natCast_dvd.mpr h

theorem OMA.solution : type_of% @OMA.S_mo_102257.main := by
  intro n m hn hm H
  obtain ⟨f, hf⟩ := H (fun i => if i = 1 then 1 else 0)
  choose F hF using hf
  have hidx : ∀ x : ℤ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x ≡ (i : ℤ) [ZMOD (n : ℤ)] := by
    intro x
    have hn' : (0 : ℤ) < n := by exact_mod_cast (by omega : 0 < n)
    have h0 : 0 ≤ (x - 1) % (n : ℤ) := Int.emod_nonneg _ hn'.ne'
    have h1 : (x - 1) % (n : ℤ) < n := Int.emod_lt_of_pos _ hn'
    refine ⟨((x - 1) % (n : ℤ)).toNat + 1, by omega, by omega, ?_⟩
    rw [Int.modEq_iff_dvd]
    have h2 := Int.emod_add_mul_ediv (x - 1) (n : ℤ)
    refine ⟨-((x - 1) / (n : ℤ)), ?_⟩
    push_cast
    rw [Int.toNat_of_nonneg h0]
    linarith
  have key : ∀ q : ℕ, q.Prime → q ∣ m → ∃ k : ℕ, n = q ^ k := by
    intro q hq hqm
    obtain ⟨E, hE⟩ := qper f F (fun x => (hF x).1) q hq
    have hperN : ∀ x : ℤ, (q : ℤ) ∣ F (x + n) - F x := by
      intro x
      obtain ⟨i, hi1, hin, hx⟩ := hidx x
      have h1 := (hF x).2 i hi1 hin hx
      have h2 := (hF (x + n)).2 i hi1 hin
        ((Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩ : x + n ≡ x [ZMOD (n : ℤ)]).trans hx)
      exact dvd_trans (Int.natCast_dvd_natCast.mpr hqm) (h1.trans h2.symm).dvd
    let G : AddSubgroup ℤ :=
      { carrier := {t | ∀ x : ℤ, (q : ℤ) ∣ F (x + t) - F x}
        zero_mem' := fun x => by simp
        add_mem' := by
          intro s t hs ht x
          have := dvd_add (ht (x + s)) (hs x)
          rw [show x + s + t = x + (s + t) by ring] at this
          simpa using this
        neg_mem' := by
          intro t ht x
          have := ht (x + -t)
          rw [show x + -t + t = x by ring] at this
          have := dvd_neg.mpr this
          simpa using this }
    have hnG : (n : ℤ) ∈ G := hperN
    have hqG : ((q ^ E : ℕ) : ℤ) ∈ G := by
      intro x; have := hE x; push_cast; exact this
    set d := Nat.gcd n (q ^ E) with hd
    have hdG : (d : ℤ) ∈ G := by
      rw [hd, Nat.gcd_eq_gcd_ab]
      exact G.add_mem (by rw [mul_comm, ← smul_eq_mul]; exact G.zsmul_mem hnG _)
        (by rw [mul_comm, ← smul_eq_mul]; exact G.zsmul_mem hqG _)
    by_cases hdiv : n ∣ q ^ E
    · obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hq).mp hdiv
      exact ⟨k, hk⟩
    · exfalso
      have hdn : d ∣ n := Nat.gcd_dvd_left _ _
      have hdne : d ≠ n := by
        intro h; apply hdiv; rw [← h]; exact Nat.gcd_dvd_right _ _
      have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdn
      have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
      have h1 := (hF 1).2 1 le_rfl (by omega) (by push_cast; rfl)
      have h2 := (hF (1 + (d : ℤ))).2 (1 + d) (by omega) (by omega) (by push_cast; rfl)
      simp only [if_true] at h1
      rw [if_neg (by omega)] at h2
      have h3 := hdG 1
      have h4 := dvd_trans (Int.natCast_dvd_natCast.mpr hqm) h1.symm.dvd
      have h5 := dvd_trans (Int.natCast_dvd_natCast.mpr hqm) h2.symm.dvd
      have h6 : (q : ℤ) ∣ -1 := by
        have := dvd_add (dvd_sub h3 h5) h4
        rw [show F (1 + (d : ℤ)) - F 1 - (F (1 + (d : ℤ)) - 0) + (F 1 - 1) = -1 by ring] at this
        exact this
      have h7 : q ∣ 1 := by simpa using Int.natCast_dvd.mp h6
      exact hq.one_lt.ne' (Nat.dvd_one.mp h7)
  have q0 := Nat.minFac_prime (by omega : m ≠ 1)
  obtain ⟨k, hk⟩ := key _ q0 (Nat.minFac_dvd m)
  refine ⟨m.minFac, k, m.primeFactorsList.length, q0, hk,
    Nat.eq_prime_pow_of_unique_prime_dvd (n := m) (p := m.minFac) (by omega) ?_⟩
  intro r hr hrm
  obtain ⟨k', hk'⟩ := key r hr hrm
  have hk0 : k ≠ 0 := by intro h0; rw [h0, pow_zero] at hk; omega
  have h : m.minFac ∣ n := hk ▸ dvd_pow_self _ hk0
  rw [hk'] at h
  exact ((Nat.prime_dvd_prime_iff_eq q0 hr).mp (q0.dvd_of_dvd_pow h)).symm
