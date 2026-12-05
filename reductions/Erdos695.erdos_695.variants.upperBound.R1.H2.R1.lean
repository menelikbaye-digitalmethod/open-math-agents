import OMAReductions.R_Erdos695_erdos_695_variants_upperBound_R1

namespace OMA.R_Erdos695_erdos_695_variants_upperBound_R1_H2_R1

open Filter Real

def H1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ p : ℕ, p.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r % p = 1 ∧
      log (r : ℝ) ≤ log (p : ℝ) + C * log (1 + log (p : ℝ))

def H2 : Prop :=
  ∀ (C : ℝ), 0 ≤ C → ∀ y : ℕ → ℝ,
    y 0 ≤ 1 + log 2 → (∀ n, 0 < y n) →
    (∀ n, y (n + 1) ≤ y n + C * log (y n)) →
    ∃ D : ℝ, 0 < D ∧ ∀ n, y n ≤ D * ((n : ℝ) + 1) * log ((n : ℝ) + 2)

def H3 : Prop :=
  ∀ (D : ℝ), 0 < D → ∃ o : ℕ → ℝ,
    (o =o[atTop] (1 : ℕ → ℝ)) ∧
    ∀ q : ℕ → ℝ, q 0 = 2 → (∀ n, 0 < q n) →
      (∀ n, log (q n) ≤ D * ((n : ℝ) + 1) * log ((n : ℝ) + 2)) →
      ∀ n, q n ≤ exp (((n : ℝ) + 1) * log ((n : ℝ) + 1) ^ (1 + o n))

theorem main : H1 → H2 → H3 → OMA.R_Erdos695_erdos_695_variants_upperBound_R1.H2 := by
  intro hprime hgrowth hcap
  obtain ⟨C, hC, extend⟩ := hprime
  let next (p : {p : ℕ // p.Prime}) : {p : ℕ // p.Prime} :=
    ⟨(extend p.val p.prop).choose, (extend p.val p.prop).choose_spec.1⟩
  let s : ℕ → {p : ℕ // p.Prime} :=
    Nat.rec ⟨2, Nat.prime_two⟩ (fun _ p => next p)
  let q (n : ℕ) := (s n).val
  have qprime (n : ℕ) : (q n).Prime := (s n).prop
  have hstep (n : ℕ) : q n < q (n + 1) ∧ q (n + 1) % q n = 1 ∧
      log (q (n + 1) : ℝ) ≤ log (q n : ℝ) + C * log (1 + log (q n : ℝ)) :=
    (extend (q n) (qprime n)).choose_spec.2
  obtain ⟨D, hD, hboundY⟩ := hgrowth C hC (fun n => 1 + log (q n : ℝ))
    (by simp [q, s])
    (fun n => by linarith [(qprime n).log_pos])
    (fun n => by linarith [(hstep n).2.2])
  obtain ⟨o, ho, hcapq⟩ := hcap D hD
  have hcapq := hcapq (fun n => (q n : ℝ))
    (by simp [q, s])
    (fun n => by exact_mod_cast (qprime n).pos)
    (fun n => by linarith [hboundY n])
  refine ⟨o, ho, fun N => ⟨q, ?_, ?_⟩⟩
  · intro k hk
    exact ⟨qprime k, hcapq k⟩
  · intro k hk
    exact ⟨(hstep k).1, (hstep k).2.1⟩

end OMA.R_Erdos695_erdos_695_variants_upperBound_R1_H2_R1
