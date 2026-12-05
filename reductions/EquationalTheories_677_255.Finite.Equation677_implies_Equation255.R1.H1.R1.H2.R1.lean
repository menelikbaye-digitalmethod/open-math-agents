import OMAReductions.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H1_R1
/-!
# The imprimitive case of 677 → 255, reduced to its block lemma

Reduction of the step `…R1.H1.R1.H2` (the imprimitive permutation case of the finite
`Equation677 → Equation255` problem).  **H1 is the open mathematical content and is NOT proved
here.  H2 IS proved in full in this file** (`h2_proved`).  Nothing below claims that the step is
solved: the one genuine gap is isolated in `H1`.

The step's hypotheses describe a finite `Equation677` magma whose left translations generate a
finite group `K` (so that `L y • x = y ◇ x`), a point `o`, and a subgroup `M ≤ K` that is a
coatom, is not normal, strictly contains the stabiliser of `o`, and satisfies
`(stabilizer K o).relIndex M * M.index = Nat.card G`.  The intended congruence is the
`M`-block relation `a ~ b ⟺ ∃ m ∈ M, m • a = b`.  Everything about that relation except
multiplicativity is proved here:

* `H1` (OPEN, not proved): in that configuration the `M`-block relation is preserved by `◇`,
  i.e. `(m • a) ◇ (n • b)` lies in the block of `a ◇ b` for all `m, n ∈ M`.  This is the
  imprimitive block lemma of the structural theorem.
* `H2` (PROVED here): granted that identity, the step's conclusion holds.

**Honest scope.**  This isolates the open block-multiplicativity lemma; it is NOT progress toward
`Equation677 ⟹ Equation255` unless that configuration is satisfiable, which is not addressed
here — neither this file nor its parent exhibits an inhabitant of the step's hypotheses (the known
order-5 model of `Equation677` has `K = D5` acting primitively, so it does not satisfy them).
Note also that the properness half genuinely consumes the step's own arithmetic hypotheses
`3 ≤ M.index` (`h3`) and `2 ≤ (stabilizer K o).relIndex M` (`h2`); it does not survive weakening
them.

The proof of `H2` is not bookkeeping glue: the `M`-block relation is an equivalence; it is
non-trivial because `stabilizer K o < M` produces `m ∈ M` with `m • o ≠ o`; and it is **proper**
by an orbit count — the block of `o` is `M`'s orbit of `o`, whose cardinality is
`(stabilizer K o).relIndex M` by orbit–stabiliser applied to the action of `M` (the point
stabiliser of that action *is* `stabilizer K o`, because `stabilizer K o ≤ M`), while
`Nat.card G = (stabilizer K o).relIndex M * M.index` with `M.index ≥ 3` makes the block strictly
smaller than the carrier, so a point outside the block exists.
-/
namespace OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H1_R1_H2_R1

open EquationalTheories_677_255

variable {G K : Type} [Magma G] [Group K] [MulAction K G]

/-- The `M`-orbit of `o` is not the whole carrier: the orbit count that makes the block relation
proper.  (The block of `o` has `(stabilizer K o).relIndex M` points, while the carrier has
`relIndex * M.index` points with `M.index ≥ 3`.) -/
lemma orbit_ne_univ [Finite G] [Finite K] {o : G} {M : Subgroup K}
    (hle : MulAction.stabilizer K o ≤ M)
    (hprod : (MulAction.stabilizer K o).relIndex M * M.index = Nat.card G)
    (h3 : 3 ≤ M.index) (h2 : 2 ≤ (MulAction.stabilizer K o).relIndex M) :
    MulAction.orbit M o ≠ (Set.univ : Set G) := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype K := Fintype.ofFinite K
  intro huniv
  have hcard : Fintype.card (MulAction.orbit M o) = Fintype.card G := by
    rw [huniv]; simp
  have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G := M) (X := G) o
  -- the point stabiliser of `M`'s action is the point stabiliser of `K`'s action
  have hstab : Fintype.card (MulAction.stabilizer M o) =
      Fintype.card (MulAction.stabilizer K o) := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun m => ⟨((m.1 : M) : K),
          MulAction.mem_stabilizer_iff.mpr (MulAction.mem_stabilizer_iff.mp m.2)⟩
        invFun := fun x => ⟨⟨(x.1 : K), hle x.2⟩,
          MulAction.mem_stabilizer_iff.mpr (MulAction.mem_stabilizer_iff.mp x.2)⟩
        left_inv := fun m => by simp
        right_inv := fun x => by simp }
  have h1 : Fintype.card G * Fintype.card (MulAction.stabilizer K o) = Fintype.card M := by
    have h := hos
    rw [hcard, hstab] at h
    exact h
  have hKM : M.index * Fintype.card M = Fintype.card K := by
    simpa using Subgroup.index_mul_card M
  have hKs : (MulAction.stabilizer K o).index *
      Fintype.card (MulAction.stabilizer K o) = Fintype.card K := by
    simpa using Subgroup.index_mul_card (MulAction.stabilizer K o)
  have hrel : (MulAction.stabilizer K o).relIndex M * M.index =
      (MulAction.stabilizer K o).index := Subgroup.relIndex_mul_index hle
  have hn : Fintype.card G = (MulAction.stabilizer K o).relIndex M * M.index := by
    simpa using hprod.symm
  have h2' : Fintype.card M * M.index =
      Fintype.card (MulAction.stabilizer K o) *
        ((MulAction.stabilizer K o).relIndex M * M.index) := by
    rw [mul_comm (Fintype.card M) M.index, hKM, ← hKs, hrel]
    ring
  have key : ∀ n r c i m : ℕ, 3 ≤ i → 2 ≤ r → 0 < c → n = r * i → n * c = m →
      m * i = c * (r * i) → False := by
    intro n r c i m hi hr hc hn h1 h2
    rw [hn] at h1
    rw [← h1] at h2
    have k : r * i * c * i = r * i * c * 1 := by
      calc r * i * c * i = c * (r * i) := h2
        _ = r * i * c * 1 := by ring
    have k2 : i * (r * i * c) = 1 * (r * i * c) := by
      rw [one_mul]
      calc i * (r * i * c) = r * i * c * i := by ring
        _ = r * i * c * 1 := k
        _ = r * i * c := by ring
    have hi1 : i = 1 := Nat.mul_right_cancel (by positivity : 0 < r * i * c) k2
    omega
  exact key _ _ _ _ _ h3 h2 (Fintype.card_pos) hn h1 h2'

/-- The strict inclusion `stabilizer K o < M` puts a second point in the block of `o`. -/
lemma exists_distinct_in_block [Finite G] {o : G} {M : Subgroup K}
    (hlt : MulAction.stabilizer K o < M) : ∃ m ∈ M, m • o ≠ o := by
  obtain ⟨m, hmM, hmnot⟩ := SetLike.exists_of_lt hlt
  exact ⟨m, hmM, fun h => hmnot (MulAction.mem_stabilizer_iff.mpr h)⟩

/-- **The content of `H2`.**  Given the block-multiplicativity identity, the step's conclusion
holds: the `M`-block relation is a proper, non-trivial, multiplication-compatible `Setoid`. -/
theorem h2_core [Finite G] [Finite K] {o : G} {M : Subgroup K}
    (hlt : MulAction.stabilizer K o < M)
    (h3 : 3 ≤ M.index) (h2 : 2 ≤ (MulAction.stabilizer K o).relIndex M)
    (hprod : (MulAction.stabilizer K o).relIndex M * M.index = Nat.card G)
    (hc : ∀ (a b : G) (m : K), m ∈ M → ∀ (n : K), n ∈ M →
      ∃ p ∈ M, p • (a ◇ b) = (m • a) ◇ (n • b)) :
    ∃ r : Setoid G, r ≠ ⊥ ∧ r ≠ ⊤ ∧
      ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d) := by
  classical
  let rel : G → G → Prop := fun a b => ∃ m ∈ M, m • a = b
  have hiff : ∀ x y : G, rel x y ↔ ∃ m ∈ M, m • x = y := fun _ _ => Iff.rfl
  have hrefl : ∀ a : G, rel a a := fun a => ⟨1, M.one_mem, by simp⟩
  have hsymm : ∀ {a b : G}, rel a b → rel b a := by
    rintro a b ⟨m, hm, rfl⟩
    exact ⟨m⁻¹, M.inv_mem hm, by simp⟩
  have htrans : ∀ {a b c : G}, rel a b → rel b c → rel a c := by
    rintro a b c ⟨m, hm, rfl⟩ ⟨n, hn, rfl⟩
    exact ⟨n * m, M.mul_mem hn hm, mul_smul n m a⟩
  let r : Setoid G := ⟨rel, hrefl, hsymm, htrans⟩
  have hrel : ∀ x y : G, r.r x y ↔ rel x y := fun _ _ => Iff.rfl
  -- non-triviality
  obtain ⟨m, hmM, hmne⟩ := exists_distinct_in_block hlt
  have hdistinct : o ≠ m • o := fun h => hmne h.symm
  have hinblock : rel o (m • o) := ⟨m, hmM, rfl⟩
  -- properness from the orbit count
  have hne : MulAction.orbit M o ≠ (Set.univ : Set G) :=
    orbit_ne_univ hlt.le hprod h3 h2
  have houtside : ∃ x : G, ¬ rel o x := by
    have hex : ∃ x, x ∉ MulAction.orbit M o := by
      by_contra h
      push_neg at h
      exact hne (Set.eq_univ_of_forall h)
    obtain ⟨x, hx⟩ := hex
    refine ⟨x, fun hr => hx ?_⟩
    obtain ⟨p, hp, hpx⟩ := hr
    exact ⟨⟨p, hp⟩, hpx⟩
  obtain ⟨x, hxnotrel⟩ := houtside
  refine ⟨r, ?_, ?_, ?_⟩
  · intro heq
    have hr : r.r o (m • o) := (hrel o (m • o)).mpr hinblock
    rw [heq] at hr
    exact hdistinct hr
  · intro heq
    have hr : r.r o x := by rw [heq]; exact trivial
    exact hxnotrel ((hrel o x).mp hr)
  · rintro a b c d hac hbd
    obtain ⟨m, hm, rfl⟩ := (hrel a c).mp hac
    obtain ⟨n, hn, rfl⟩ := (hrel b d).mp hbd
    exact (hrel _ _).mpr (hc a b m hm n hn)

/-- **OPEN INPUT (not proved here).**  In the step's configuration the `M`-block relation is
preserved by the multiplication: `(m • a) ◇ (n • b)` lies in the block of `a ◇ b` for all
`m, n ∈ M`.  This is the imprimitive block lemma and the only part of the step not settled here. -/
def H1 : Prop :=
  ∀ (G K : Type) [Magma G] [Finite G] [Group K] [Finite K] [MulAction K G]
    [FaithfulSMul K G] (L : G → K), Subgroup.closure (Set.range L) = ⊤ →
    (∀ y x, L y • x = y ◇ x) → Equation677 G →
    ∀ (o : G) (M : Subgroup K), IsCoatom M → ¬ M.Normal →
    MulAction.stabilizer K o < M →
    Subgroup.normalClosure (MulAction.stabilizer K o : Set K) = ⊤ →
    3 ≤ M.index → 2 ≤ (MulAction.stabilizer K o).relIndex M →
    (MulAction.stabilizer K o).relIndex M * M.index = Nat.card G →
    ¬ Equation255 G →
    ∀ (a b : G) (m : K), m ∈ M → ∀ (n : K), n ∈ M →
      ∃ p ∈ M, p • (a ◇ b) = (m • a) ◇ (n • b)

/-- **PROVED IN THIS FILE** (see `h2_proved`).  In the step's configuration the block
multiplicativity identity yields a proper, non-trivial, multiplication-compatible `Setoid`. -/
def H2 : Prop :=
  ∀ (G K : Type) [Magma G] [Finite G] [Group K] [Finite K] [MulAction K G]
    [FaithfulSMul K G] (L : G → K), Subgroup.closure (Set.range L) = ⊤ →
    (∀ y x, L y • x = y ◇ x) → Equation677 G →
    ∀ (o : G) (M : Subgroup K), IsCoatom M → ¬ M.Normal →
    MulAction.stabilizer K o < M →
    Subgroup.normalClosure (MulAction.stabilizer K o : Set K) = ⊤ →
    3 ≤ M.index → 2 ≤ (MulAction.stabilizer K o).relIndex M →
    (MulAction.stabilizer K o).relIndex M * M.index = Nat.card G →
    ¬ Equation255 G →
    (∀ (a b : G) (m : K), m ∈ M → ∀ (n : K), n ∈ M →
      ∃ p ∈ M, p • (a ◇ b) = (m • a) ◇ (n • b)) →
    ∃ r : Setoid G, r ≠ ⊥ ∧ r ≠ ⊤ ∧
      ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d)

/-- `H2` is proved: the bookkeeping half of the imprimitive case, including the orbit count. -/
theorem h2_proved : H2 := by
  intro G K _ _ _ _ _ _ L _ _ _ o M _ _ hlt _ h3 h2 hprod _ hc
  exact h2_core hlt h3 h2 hprod hc

/-- The reduction: the open block lemma `H1` together with the proved step `H2` give the
imprimitive case of the `677 → 255` reduction. -/
theorem main : H1 → H2 →
    OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H1_R1.H2 := by
  intro h1 h2 G K _ _ _ _ _ _ L hclos hact h677 o M hcoat hnonnorm hlt hnormc h3 h2rel hprod hnot255
  exact h2 G K L hclos hact h677 o M hcoat hnonnorm hlt hnormc h3 h2rel hprod hnot255
    (h1 G K L hclos hact h677 o M hcoat hnonnorm hlt hnormc h3 h2rel hprod hnot255)

end OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H1_R1_H2_R1
