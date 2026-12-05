import OMAStatements.S_oeis_a303539

/- Zhi-Wei Sun's conjecture, with the counterexample recorded by Gregoire Golfier
in A303539. The Lean disproof in #43555 uses the witness and central-binomial
recurrence from #35593 (A303540). Here all residuals are excluded by the
same obstruction: a coprime factor congruent to three modulo four. -/
namespace SunCertificate

def witness : ℕ := 210107364447

/-- An efficient evaluator for the central binomial coefficients. -/
private def central : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * (2 * k + 1) * central k / (k + 1)

private theorem central_correct (k : ℕ) : central k = Nat.centralBinom k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [central, ih, ← Nat.succ_mul_centralBinom_succ]
    exact Nat.mul_div_cancel_left _ (Nat.succ_pos k)

private theorem factor_mod {a b : ℕ} (hab : a*b ≠ 0) (hc : a.Coprime b)
    (h : ∃ x y, a*b = x^2 + y^2) : a % 4 ≠ 3 := by
  have ha : ∃ x y, a = x^2 + y^2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro p hp h4
    obtain ⟨hpp, hpa, ha⟩ := Nat.mem_primeFactors.mp hp
    have : Fact p.Prime := ⟨hpp⟩
    have hpb : ¬ p ∣ b := fun hb => hpp.not_dvd_one (hc ▸ Nat.dvd_gcd hpa hb)
    have he := Nat.eq_sq_add_sq_iff.mp h p
      (Nat.mem_primeFactors.mpr ⟨hpp, dvd_mul_of_dvd_left hpa b, hab⟩) h4
    simpa [padicValNat.mul ha (right_ne_zero_of_mul hab), padicValNat.eq_zero_of_not_dvd hpb] using he
  obtain ⟨x,y,rfl⟩ := ha
  have tab : ∀ u v : Fin 4, (u.val^2 + v.val^2) % 4 ≠ 3 := by decide
  have e := ((Nat.mod_modEq x 4).pow 2).add ((Nat.mod_modEq y 4).pow 2)
  rw [← e]
  exact tab ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨_, Nat.mod_lt _ (by decide)⟩

private def blocked (r : ℕ) : Bool :=
  [1,3,23,11,7,19,27,8,43,59,71,179,4,31,67,107,191,1019,1511,1831,
   2011,2447,3907,7699,23027,24223,24379].any fun d =>
    decide (d ∣ r ∧ d.Coprime (r/d) ∧ (d % 4 = 3 ∨ r/d % 4 = 3))

private theorem exclude {r : ℕ} (hr : blocked r = true) (hne : r ≠ 0)
    (h : ∃ x y, r = x^2 + y^2) : False := by
  simp only [blocked, List.any_eq_true, decide_eq_true_eq] at hr
  obtain ⟨d, _, hd, hc, hm⟩ := hr
  have e := Nat.mul_div_cancel' hd
  rcases hm with hm | hm
  · exact factor_mod (by rwa [e]) hc (by rwa [e]) hm
  · rw [mul_comm] at e
    exact factor_mod (by rwa [e]) hc.symm (by rwa [e]) hm

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ i j : Fin 21,
    let s := central i + central j
    witness < s ∨ (s < witness ∧ blocked (witness-s) = true) := by decide

private theorem bound (k : ℕ) (h : Nat.centralBinom k ≤ witness) : k < 21 := by
  have ht : witness < central 21 := by decide
  rw [central_correct] at ht
  exact lt_of_not_ge fun hk => ht.not_ge ((Nat.centralBinom_strictMono.monotone hk).trans h)

end SunCertificate

open SunCertificate OMA.S_oeis_a303539

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a303539.main) := by
  intro hyp
  obtain ⟨⟨i,j⟩, _, x, y, h⟩ := Set.nonempty_of_ncard_ne_zero (hyp witness (by decide)).ne'
  change Nat.centralBinom i + Nat.centralBinom j + x^2 + y^2 = witness at h
  have ht := table ⟨i, bound i (by omega)⟩ ⟨j, bound j (by omega)⟩
  simp only [central_correct] at ht
  rcases ht with hover | ⟨hpos,hblock⟩
  · omega
  · exact exclude hblock (by omega) ⟨x,y,by omega⟩
