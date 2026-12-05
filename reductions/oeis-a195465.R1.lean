import OMAStatements.S_oeis_a195465

-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a195465_R1

open OMA.S_oeis_a195465

/-- Prime clusters in the preimage of scaled prime-free intervals, arbitrarily far out. -/
def H1 : Prop :=
  ∀ n B : ℕ, 2 ≤ n →
    ∃ x y a b : ℕ, B ≤ x ∧ x ≤ a ∧ a < b ∧ b ≤ y ∧ a.Prime ∧ b.Prime ∧
      ∀ r : ℕ, n * x < r → r < n * y → ¬r.Prime

/-- Every non-twin scaled gap is preceded by one starting at a twin prime. -/
def H2 : Prop :=
  ∀ n p : ℕ, 2 ≤ n → NGap n p → ¬(p + 2).Prime →
    ∃ a : ℕ, a < p ∧ NGap n a ∧ (a + 2).Prime

section

private lemma gap_of_cluster {n x y a b : ℕ}
    (hxa : x ≤ a) (hab : a < b) (hby : b ≤ y)
    (ha : a.Prime) (hb : b.Prime)
    (hscaled : ∀ r : ℕ, n * x < r → r < n * y → ¬r.Prime) :
    NGap n a := by
  refine ⟨ha, ?_⟩
  intro q _ haq hbetween r har hrq
  have hqb : q ≤ b := by
    by_contra! h
    exact hbetween b hab h hb
  exact hscaled r ((Nat.mul_le_mul_left n hxa).trans_lt har)
    (hrq.trans_le (Nat.mul_le_mul_left n (hqb.trans hby)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a195465.main := by
  classical
  intro hclusters hcompare n hn
  obtain ⟨x, y, a, b, _, hxa, hab, hby, ha, hb, hscaled⟩ := hclusters n 0 hn
  have hex : ∃ p : ℕ, NGap n p := ⟨a, gap_of_cluster hxa hab hby ha hb hscaled⟩
  let p := Nat.find hex
  have hp : NGap n p := Nat.find_spec hex
  have hpmin {q : ℕ} (hq : NGap n q) : p ≤ q := Nat.find_min' hex hq
  refine ⟨p, ⟨hp, fun _ hq => hpmin hq⟩, ?_⟩
  by_contra hnontwin
  obtain ⟨q, hqlt, hq, _⟩ := hcompare n p hn hp hnontwin
  exact (not_lt_of_ge (hpmin hq)) hqlt

end

end OMA.R_oeis_a195465_R1
