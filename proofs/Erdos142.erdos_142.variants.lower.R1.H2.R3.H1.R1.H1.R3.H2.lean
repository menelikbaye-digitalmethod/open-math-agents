import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3

/-! Count ordered nonedges of the endpoint graph using Turán's bound, as in
PRs #40778 and #43296. The reversal index is taken modulo the characteristic. -/

-- Shortening of @Louis454545's merged PR #46256:
-- reuse Mathlib's SimpleGraph.two_mul_card_edgeFinset for the ordered-edge count.

open Finset SimpleGraph

theorem c {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ C : Finset V, G.IsClique C ∧ Fintype.card V ^ 2 ≤ C.card *
      (univ.filter fun u : V × V => ¬ G.Adj u.1 u.2).card := by
  obtain ⟨C, h, hc⟩ := G.exists_isNClique_cliqueNum
  refine ⟨C, h, ?_⟩
  have fr : G.CliqueFree (G.cliqueNum + 1) := fun s hs => by
    have := hs.isClique.card_le_cliqueNum
    have := hs.card_eq
    omega
  have tt := card_filter_add_card_filter_not (s := univ) (fun u : V × V => G.Adj u.1 u.2)
  rw [← G.two_mul_card_edgeFinset, card_univ, Fintype.card_prod, ← sq] at tt
  cases hr : G.cliqueNum with
  | zero =>
    rw [hr, zero_add, cliqueFree_one] at fr
    letI := fr
    simp
  | succ r =>
    have eg := fr.card_edgeFinset_le
    dsimp at eg
    rw [← card_edgeFinset_turanGraph] at eg
    have ee := (Nat.mul_le_mul_left (2 * G.cliqueNum) eg).trans mul_card_edgeFinset_turanGraph_le
    rw [hc, hr]
    rw [hr, Nat.succ_sub_one] at ee
    nlinarith

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3.H2 := by
  classical
  intro p hp k hk A
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Fact p.Prime := ⟨hp⟩
  let m := min k p - 1
  have hm : 0 < m ∧ m < min k p := by have := hp.two_le; dsimp [m]; omega
  have nz : (m : ZMod p) ≠ 0 := fun h => by
    have := Nat.le_of_dvd hm.1 ((ZMod.natCast_eq_zero_iff m p).1 h)
    omega
  let P := univ.filter fun u : ZMod p × ZMod p => ∀ i : Fin k, u.1 + (i.val : ZMod p)*u.2 ∈ A
  let q (u : ZMod p × ZMod p) := (u.1,u.1 + m*u.2)
  let E := P.image q
  have rv x y (h : (x,y) ∈ E) : (y,x) ∈ E := by
    obtain ⟨⟨a,d⟩, had, eq⟩ := mem_image.1 h
    cases eq
    refine mem_image.2 ⟨(a + m*d,-d), mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
    · intro i
      have hi := i.isLt
      have hi' := Nat.mod_lt i.val hp.pos
      have hi'' := Nat.mod_le i.val p
      have hj : i.val % p ≤ m := by dsimp [m]; omega
      have hj' := (mem_filter.1 had).2 ⟨m-i.val%p, by omega⟩
      rw [Nat.cast_sub hj, ZMod.natCast_mod] at hj'
      convert hj' using 1 <;> dsimp <;> ring
    · apply Prod.ext <;> dsimp [q] <;> ring
  let G : SimpleGraph A := {
    Adj := fun x y => (x.val,y.val) ∉ E
    symm := ⟨fun _ _ h h' => h (rv _ _ h')⟩
    loopless := ⟨fun x h => h <| mem_image.2
      ⟨(x.val,0), by simp [P,x.property], by simp [q]⟩⟩ }
  obtain ⟨C,hC,hs⟩ := c G
  let B := C.image Subtype.val
  have sub : B ⊆ A := image_subset_iff.2 fun x _ => x.property
  refine ⟨B, sub, ?_, ?_⟩
  · intro a d hap
    obtain ⟨x,hx,ex⟩ := mem_image.1 (by simpa using hap ⟨0,by omega⟩ : a ∈ B)
    obtain ⟨y,hy,ey⟩ := mem_image.1 (hap ⟨m, by omega⟩)
    change y.val = a+m*d at ey
    by_contra hd
    have hxy : x ≠ y := by rintro rfl; apply mul_ne_zero nz hd; linear_combination ex - ey
    apply hC hx hy hxy
    change (x.val,y.val) ∈ E
    rw [ex,ey]
    exact mem_image.2 ⟨(a,d), mem_filter.2 ⟨mem_univ _, fun i => sub (hap i)⟩, rfl⟩
  · have b : (univ.filter fun u : A × A => ¬G.Adj u.1 u.2).card ≤ E.card := by
      apply card_le_card_of_injOn (fun u : A × A => (u.1.val,u.2.val))
      · intro u hu; simpa [G] using (mem_filter.1 hu).2
      · intro x _ y _ h; exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    rw [show B.card = C.card from card_image_of_injective _ Subtype.val_injective]
    exact (by simpa using hs : A.card ^ 2 ≤ _).trans (Nat.mul_le_mul_left _ (b.trans card_image_le))
