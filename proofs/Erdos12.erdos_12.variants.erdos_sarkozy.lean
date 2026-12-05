import FormalConjectures.ErdosProblems.«12»

/-!
Erdos problem 12, the Erdos-Sarkozy variant.  The incumbent (credited to @michielkosters) builds `A` from
rapidly growing blocks `1 + q t`, `m ≤ t < 2 m`, with `q` divisible by all earlier elements and
`f > 4 q` beyond `m`.  Reused from it: this block construction and the choice of `m` from `f → ∞`; the
fact that a later element is `1` modulo an earlier one; the comparison of sizes inside a block and
between blocks; the count of one block to get the density at infinitely many `N`; infinitude by growth.

What is new: the blocks are `2 m ≤ t < 3 m`, so that for every `a < b` in `A` one has
`0 < b % a < a / 2` (it is `1` for different blocks and `b - a` inside a block); this single fact
gives goodness at once, with no parity and no case analysis on `c`.  The moduli come from
`exists_seq_of_forall_finset_exists` applied to the relation `(3 q m)! ∣ q'`, with no recursion.
-/

open Filter Set

theorem OMA.solution : type_of% @Erdos12.erdos_12.variants.erdos_sarkozy := by
  intro f hf
  choose g hg using fun q => eventually_atTop.1
    ((hf.eventually_gt_atTop (3 * q)).and (eventually_gt_atTop 0))
  obtain ⟨Q, p, d⟩ := exists_seq_of_forall_finset_exists (0 < ·)
    (fun x y => (3 * x * g x).factorial ∣ y) fun s _ => ⟨∏ x ∈ s, _,
      Finset.prod_pos fun _ _ => Nat.factorial_pos _, fun _ => Finset.dvd_prod_of_mem _⟩
  have w k := (hg (Q k) _ le_rfl).2
  have L i j h : 3 * Q i * g (Q i) ≤ Q j :=
    (Nat.self_le_factorial _).trans (Nat.le_of_dvd (p j) (d i j h))
  have K : StrictMono Q := fun i j h => by nlinarith [L i j h, p i, w i]
  let A := {x | ∃ k, ∃ i < g (Q k), 1 + Q k * (2 * g (Q k) + i) = x}
  have H : ∀ a ∈ A, ∀ b ∈ A, a < b → 0 < b % a ∧ 2 * (b % a) < a := by
    rintro _ ⟨i, s, hs, rfl⟩ _ ⟨j, t, ht, rfl⟩ h
    have := p i
    have := p j
    rcases lt_trichotomy i j with l | rfl | l
    · obtain ⟨u, e⟩ := (Nat.dvd_factorial (by omega) (by nlinarith :
        1 + Q i * (2 * g (Q i) + s) ≤ _)).trans (d i j l)
      rw [e, mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt] <;> (try constructor) <;> nlinarith
    · rw [Nat.mod_eq_sub_mod h.le, Nat.mod_eq_of_lt] <;> (try constructor) <;>
        first | omega | (zify [h.le]; nlinarith) 
    · nlinarith [L j i l]
  refine ⟨A, ⟨infinite_of_forall_exists_gt fun B => ⟨_, ⟨B, 0, w B, rfl⟩, by
    nlinarith [K.le_apply (x := B), w B]⟩, fun a ha b hb c hc h x y => ?_⟩,
    infinite_of_forall_exists_gt fun B => ⟨3 * Q B * g (Q B), ?_, by
      nlinarith [K.le_apply (x := B), w B, p B]⟩⟩
  · have := H a ha b hb x
    have := H a ha c hc y
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_of_lt (by omega : b % a + c % a < a)] at h
    omega
  · have := p B
    have e := hg (Q B) (3 * Q B * g (Q B)) (by nlinarith)
    have n : g (Q B) ≤ (A ∩ Icc 1 (3 * Q B * g (Q B))).ncard :=
      le_ncard_of_inj_on_range (fun i => 1 + Q B * (2 * g (Q B) + i))
        (fun i h => ⟨⟨B, i, h, rfl⟩, by simp, by nlinarith⟩)
        (fun i _ j _ h => by nlinarith) ((finite_Icc _ _).inter_of_right _)
    rw [mem_ofPred_eq, div_lt_iff₀ (by exact_mod_cast (by omega))]
    exact_mod_cast (by nlinarith [w B, Nat.mul_le_mul n e.1])
