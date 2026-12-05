import OMAReductions.R_wpc_barendregt_geuvers_klop_R1_H2_R1_H3_R1_H2_R1_H2_R1

-- Step wpc-barendregt-geuvers-klop.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction wpc-barendregt-geuvers-klop.R1.H2.R1.H3.R1.H2.R1.H2.R1
-- Path transitivity; every node on a walk between two nodes of the component stays in it; the odd closed walk at i0 gives both parities from i to j, and each edge is one of the three trace rules.

open OMA.S_wpc_barendregt_geuvers_klop

theorem OMA.solution : OMA.R_wpc_barendregt_geuvers_klop_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro V F sub T E Path Cmp C hC hodd i hi j hj b
  have prefl : ∀ x, Path E x x false := fun x R h0 _ => h0 x
  have pcons : ∀ x y z p q, E x y p → Path E y z q → Path E x z (p.xor q) :=
    fun x y z p q he hp R h0 hs => hs x y z p q he (hp R h0 hs)
  have pedge : ∀ x y p, E x y p → Path E x y p := fun x y p he => by
    have := pcons x y y p false he (prefl y); simpa using this
  have ptrans : ∀ a c p, Path E a c p → ∀ d q, Path E c d q → Path E a d (p.xor q) := by
    intro a c p hac
    exact hac (fun a c p => ∀ d q, Path E c d q → Path E a d (p.xor q))
      (fun x d q h => by simpa using h)
      (fun x y z p q he ih d r h => by
        have := pcons x y d p (q.xor r) he (ih d r h)
        simpa [Bool.xor_assoc] using this)
  obtain ⟨r, hrC, hCdef⟩ := hC
  let G : V → Bool → List (Bool × V) → Prop := fun y p w =>
    ∀ R : V → Bool → List (Bool × V) → Prop, R i false [] →
    (∀ x y p u, x ∈ C → y ∈ C → F x → F y → sub y x → R x p u → R y p u) →
    (∀ a x y p u, x ∈ C → y ∈ C → T a x y → R x p u → R y p ((false,a)::u)) →
    (∀ x a y p u, x ∈ C → y ∈ C → T x a y → R x p u → R y (!p) ((true,a)::u)) → R y p w
  have gedge : ∀ x y p0, x ∈ C → y ∈ C → E x y p0 → ∀ p u, G x p u → ∃ u', G y (p.xor p0) u' := by
    intro x y p0 hx hy he p u hg
    cases p0
    · dsimp only [E] at he
      rw [if_neg Bool.false_ne_true] at he
      rcases he with ⟨hFx, hFy, hs⟩ | ⟨a, ha⟩
      · exact ⟨u, fun R h0 h1 h2 h3 => by simpa using h1 x y p u hx hy hFx hFy hs (hg R h0 h1 h2 h3)⟩
      · exact ⟨(false,a)::u, fun R h0 h1 h2 h3 => by
          simpa using h2 a x y p u hx hy ha (hg R h0 h1 h2 h3)⟩
    · dsimp only [E] at he
      rw [if_pos rfl] at he
      obtain ⟨a, ha⟩ := he
      exact ⟨(true,a)::u, fun R h0 h1 h2 h3 => by
        simpa using h3 x a y p u hx hy ha (hg R h0 h1 h2 h3)⟩
  have key : ∀ x z q, Path E x z q → Path E x z q ∧
      (x ∈ C → z ∈ C → ∀ p u, G x p u → ∃ u', G z (p.xor q) u') := by
    intro x z q h
    exact h (fun x z q => Path E x z q ∧ (x ∈ C → z ∈ C → ∀ p u, G x p u → ∃ u', G z (p.xor q) u'))
      (fun x => ⟨prefl x, fun _ _ p u hg => ⟨u, by simpa using hg⟩⟩)
      (fun x y z p q he ⟨hyz, ih⟩ => ⟨pcons x y z p q he hyz, fun hx hz p' u hg => by
        have hy : y ∈ C := by
          obtain ⟨⟨b1, hrx⟩, _⟩ := (hCdef x).mp hx
          obtain ⟨_, ⟨b2, hzr⟩⟩ := (hCdef z).mp hz
          exact (hCdef y).mpr ⟨⟨_, ptrans _ _ _ hrx _ _ (pedge _ _ _ he)⟩,
            ⟨_, ptrans _ _ _ hyz _ _ hzr⟩⟩
        obtain ⟨u1, hu1⟩ := gedge x y p hx hy he p' u hg
        obtain ⟨u2, hu2⟩ := ih hy hz _ _ hu1
        exact ⟨u2, by simpa [Bool.xor_assoc] using hu2⟩⟩)
  have g0 : G i false [] := fun R h0 _ _ _ => h0
  obtain ⟨i0, hi0, hcyc⟩ := hodd
  obtain ⟨_, ⟨c0, hir⟩⟩ := (hCdef i).mp hi
  obtain ⟨⟨c1, hr0⟩, ⟨c2, h0r⟩⟩ := (hCdef i0).mp hi0
  obtain ⟨⟨c3, hrj⟩, _⟩ := (hCdef j).mp hj
  have P1 := ptrans _ _ _ hir _ _ hr0
  have P2 := ptrans _ _ _ h0r _ _ hrj
  have W1 := ptrans _ _ _ P1 _ _ P2
  have W2 := ptrans _ _ _ P1 _ _ (ptrans _ _ _ hcyc _ _ P2)
  by_cases hb : (c0.xor c1).xor (c2.xor c3) = b
  · obtain ⟨u, hu⟩ := (key _ _ _ W1).2 hi hj false [] g0
    refine ⟨u, ?_⟩
    rw [Bool.false_xor, hb] at hu
    exact hu
  · obtain ⟨u, hu⟩ := (key _ _ _ W2).2 hi hj false [] g0
    refine ⟨u, ?_⟩
    have hb' : (c0.xor c1).xor (true.xor (c2.xor c3)) = b := by
      have e1 : (c0.xor c1).xor (true.xor (c2.xor c3)) = !((c0.xor c1).xor (c2.xor c3)) := by
        cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> rfl
      rw [e1]
      revert hb
      generalize (c0.xor c1).xor (c2.xor c3) = X
      cases X <;> cases b <;> decide
    rw [Bool.false_xor, hb'] at hu
    exact hu
