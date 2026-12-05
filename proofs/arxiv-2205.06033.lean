import OMAStatements.S_arxiv_2205_06033

open OMA.S_arxiv_2205_06033

private theorem sum_four (m : Multiset ℕ) (h : ∀ k ∈ m, 16 ≤ k ∧ k ≤ 19) :
    m.sum = 16 * m.count 16 + 17 * m.count 17 + 18 * m.count 18 + 19 * m.count 19 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have ha := h a (Multiset.mem_cons_self a m)
    have hm := ih (fun k hk => h k (Multiset.mem_cons_of_mem hk))
    obtain ⟨hl,hu⟩ := ha
    interval_cases a <;> simp [hm] <;> omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2205_06033.main) := by
  classical
  intro hc
  let V : Finset ℕ := {17,18,19}
  have hv : V.card = 3 := by decide
  obtain ⟨M, hm⟩ := hc 4 15 V (by decide) (by decide) (by decide) (by decide)
  let c := 16 * M + 6
  let N := c * 15
  have hcpos : c ≠ 0 := by dsimp [c]; omega
  have hN : M ≤ N := by dsimp [N,c]; omega
  let p : Nat.Partition N :=
    ⟨Multiset.replicate c 15, fun h => by
        rw [(Multiset.mem_replicate.mp h).2]; decide,
      by simp [N]⟩
  have hi : Ipart 4 15 V p := by
    refine ⟨Multiset.mem_replicate.mpr ⟨hcpos,rfl⟩,?_⟩
    intro k hk
    have := (Multiset.mem_replicate.mp hk).2
    subst k
    decide
  have : Nonempty {q : Nat.Partition N // Ipart 4 15 V q} := ⟨⟨p,hi⟩⟩
  have : IsEmpty {q : Nat.Partition N // Epart 4 15 V q} := by
    constructor
    rintro ⟨q,hq⟩
    obtain ⟨_,hq,he⟩ := hq
    have H := sum_four q.parts fun k hk => by obtain ⟨a,b⟩ := hq k hk; omega
    rw [q.parts_sum] at H
    obtain ⟨x,hx⟩ := he 17 (by decide)
    obtain ⟨y,hy⟩ := he 18 (by decide)
    obtain ⟨z,hz⟩ := he 19 (by decide)
    simp only [hv] at hx hy hz
    rw [hx,hy,hz] at H
    have hmod := congrArg (fun n : ℕ => (n : ZMod 16)) H
    have bad : ∀ i j k : ZMod 16, 17*i^2 + 18*j^2 + 19*k^2 ≠ 10 := by decide
    apply bad x y z
    push_cast [N,c] at hmod
    simp only [show (16 : ZMod 16) = 0 by decide, zero_mul, zero_add,
      show (6 : ZMod 16) * 15 = 10 by decide] at hmod
    exact hmod.symm
  have := hm N hN
  have hpos : 0 < Nat.card {q : Nat.Partition N // Ipart 4 15 V q} := Nat.card_pos
  simpa using (not_le_of_gt hpos) (by simpa using this)
