import OMAStatements.S_oeis_a156695

/-!
Bill McEachen's conjecture in OEIS A156695 was disproved in PR #8526.
PR #50668 shortened the original certificate. We keep its counterexample and
combine its covering divisors into a single product. The gcd with that product
is a proper divisor of every possible positive prime remainder.
-/

private def witness : ℕ := 275984581255575

private def cover : ℕ :=
  4170564267004233551757834247775237928119417056945666742288937361930405963581087455209280056817142118965658816633046539539420519869397264762510094235217803588323215457192209218421120290858368393701967403203593020722570375505774469135

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem covered : ∀ a b : Fin 48, 0 < a.val → 0 < b.val →
    let v := witness - 2 ^ b.val - 2 ^ a.val
    v < 2 ∨ (1 < v.gcd cover ∧ v.gcd cover < v) := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a156695.main) := by
  intro claim
  apply (by decide : ¬ 255 ∣ witness)
  apply claim witness (by decide) (by decide)
  rintro ⟨p, a, b, hp, ha, hb, eq⟩
  have bound (k : ℕ) (hk : 2 ^ k ≤ witness) : k < 48 := by
    by_contra! h
    exact (by decide : ¬ 2 ^ 48 ≤ witness) ((Nat.pow_le_pow_right (by decide) h).trans hk)
  have cert := covered
    ⟨a, bound a (eq ▸ (Nat.le_add_left _ _).trans (Nat.le_add_right _ _))⟩
    ⟨b, bound b (eq ▸ Nat.le_add_left _ _)⟩ ha hb
  change witness - 2 ^ b - 2 ^ a < 2 ∨ _ at cert
  simp only [eq, Nat.add_sub_cancel] at cert
  rcases cert with small | ⟨lo, hi⟩
  · exact hp.two_le.not_gt small
  · have := hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left p cover)
    omega
