import OMAStatements.S_arxiv_2608_08692

open OMA.S_arxiv_2608_08692

variable {n : ℕ} {G : SimpleGraph (Fin n)}

private def complementWeights (p : Weighted G) : Weighted G where
  partition := p.partition
  weight b := if b ∈ p.partition.val.parts then remaining p b else 0
  bounded b hb := by simp [hb, remaining]
  outside b hb := by simp [hb]

private theorem flip_weight (p : Weighted G) (b : Finset (Fin n))
    (hb : b ∈ p.partition.val.parts) : (complementWeights p).weight b = remaining p b := by
  simp [complementWeights, hb]

private theorem flip_remaining (p : Weighted G) (b : Finset (Fin n))
    (hb : b ∈ p.partition.val.parts) : remaining (complementWeights p) b = p.weight b := by
  unfold remaining
  rw [flip_weight p b hb]
  exact Nat.sub_sub_self (p.bounded b hb)

private theorem weight_ext {p q : Weighted G} (hP : p.partition = q.partition)
    (hw : p.weight = q.weight) : p = q := by
  cases p
  cases q
  cases hP
  cases hw
  rfl

private theorem complementWeights_involutive (p : Weighted G) : complementWeights (complementWeights p) = p := by
  refine weight_ext (p := complementWeights (complementWeights p)) (q := p) rfl ?_
  funext b
  by_cases hb : b ∈ p.partition.val.parts
  · rw [flip_weight (complementWeights p) b hb, flip_remaining p b hb]
  · exact ((complementWeights (complementWeights p)).outside b hb).trans (p.outside b hb).symm

private theorem flip_refines (p q : Weighted G) :
    Refines (complementWeights p) (complementWeights q) ↔ Refines p q := by
  have hw (b : Finset (Fin n)) :
      (∑ a ∈ p.partition.val.parts.filter (fun a => a ⊆ b), (complementWeights p).weight a) =
      ∑ a ∈ p.partition.val.parts.filter (fun a => a ⊆ b), remaining p a := by
    exact Finset.sum_congr rfl (fun a ha => flip_weight p a (Finset.mem_filter.mp ha).1)
  have hr (b : Finset (Fin n)) :
      (∑ a ∈ p.partition.val.parts.filter (fun a => a ⊆ b), remaining (complementWeights p) a) =
      ∑ a ∈ p.partition.val.parts.filter (fun a => a ⊆ b), p.weight a := by
    exact Finset.sum_congr rfl (fun a ha => flip_remaining p a (Finset.mem_filter.mp ha).1)
  change (_ ∧ (∀ b ∈ q.partition.val.parts,
      (∑ a ∈ p.partition.val.parts.filter (fun a => a ⊆ b), (complementWeights p).weight a) ≤
        (complementWeights q).weight b ∧
      (∑ a ∈ p.partition.val.parts.filter (fun a => a ⊆ b), remaining (complementWeights p) a) ≤
        remaining (complementWeights q) b)) ↔ _
  simp only [Refines, hw, hr]
  exact and_congr_right fun _ => forall₂_congr fun b hb => by
    rw [flip_weight q b hb, flip_remaining q b hb, and_comm]

private def flipEquiv (j k : ℕ) (hj : k = n - 1 - j) (hk : j = n - 1 - k) :
    MaxInterval G j ≃ MaxInterval G k := by
  have maps (i t : ℕ) (eqt : t = n - 1 - i) (eqi : i = n - 1 - t)
      (p : MaxInterval G i) : complementWeights p.val ∈ {p : Weighted G |
        (∑ b ∈ p.partition.val.parts, p.weight b) ≤ t ∧
        (∑ b ∈ p.partition.val.parts, remaining p b) ≤ n - 1 - t} := by
    change (∑ b ∈ p.val.partition.val.parts, (complementWeights p.val).weight b) ≤ t ∧
      (∑ b ∈ p.val.partition.val.parts, remaining (complementWeights p.val) b) ≤ n - 1 - t
    rw [Finset.sum_congr rfl (flip_weight p.val), Finset.sum_congr rfl (flip_remaining p.val)]
    exact ⟨eqt.symm ▸ p.property.2, eqi ▸ p.property.1⟩
  exact {
    toFun := fun p => ⟨complementWeights p.val, maps j k hj hk p⟩
    invFun := fun p => ⟨complementWeights p.val, maps k j hk hj p⟩
    left_inv := fun p => Subtype.ext (complementWeights_involutive p.val)
    right_inv := fun p => Subtype.ext (complementWeights_involutive p.val) }

private def zeroWeights (p : Bond G) : Weighted G :=
  ⟨p, fun _ => 0, fun _ _ => Nat.zero_le _, fun _ _ => rfl⟩

private theorem sum_capacity {s : Finset (Fin n)} (P : Finpartition s) :
    (∑ b ∈ P.parts, (b.card - 1)) + P.parts.card = s.card := by
  calc
    _ = ∑ b ∈ P.parts, ((b.card - 1) + 1) := by simp [Finset.sum_add_distrib]
    _ = ∑ b ∈ P.parts, b.card := by
      apply Finset.sum_congr rfl
      intro b hb
      exact Nat.sub_add_cancel (Finset.card_pos.mpr
        (Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hb)))
    _ = _ := P.sum_card_parts

private theorem zero_weight (p : MaxInterval G 0) (b : Finset (Fin n)) : p.val.weight b = 0 := by
  by_cases hb : b ∈ p.val.partition.val.parts
  · have hsum := Finset.single_le_sum (fun a _ => Nat.zero_le (p.val.weight a)) hb
    exact Nat.eq_zero_of_le_zero (hsum.trans p.property.1)
  · exact p.val.outside b hb

private def zeroEquiv (hn : 0 < n) : MaxInterval G 0 ≃ Bond G where
  toFun p := p.val.partition
  invFun p := ⟨zeroWeights p, by
    constructor
    · simp [zeroWeights]
    · have h := sum_capacity p.val
      have hp : p.val.parts.card ≠ 0 := by
        intro hzero
        have hempty := Finset.card_eq_zero.mp hzero
        simp [hempty] at h
        omega
      simp only [zeroWeights, remaining, Nat.sub_zero, Finset.card_univ, Fintype.card_fin] at *
      omega⟩
  left_inv p := Subtype.ext (weight_ext rfl (funext fun b => (zero_weight p b).symm))
  right_inv _ := rfl

private theorem zero_refines (p q : MaxInterval G 0) :
    p.val.partition.val ≤ q.val.partition.val ↔ Refines p.val q.val := by
  constructor
  · intro h
    refine ⟨h, fun b hb => ?_⟩
    simp only [zero_weight p, zero_weight q, Finset.sum_const_zero, le_refl, true_and,
      remaining, Nat.sub_zero]
    let parts := p.val.partition.val.parts.filter (fun a => a ⊆ b)
    have hs : parts.sup id ≤ b := Finset.sup_le (fun a ha => (Finset.mem_filter.mp ha).2)
    have hsub : parts ⊆ p.val.partition.val.parts := Finset.filter_subset _ _
    let part : Finpartition (parts.sup id) := p.val.partition.val.ofSubset hsub rfl
    change (∑ a ∈ parts, (a.card - 1)) ≤ b.card - 1
    have hcard := sum_capacity part
    change (∑ a ∈ parts, (a.card - 1)) + parts.card = (parts.sup id).card at hcard
    have hle : (parts.sup id).card ≤ b.card := Finset.card_le_card hs
    by_cases he : parts.Nonempty
    · have := Finset.card_pos.mpr he
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]
  · exact fun h => h.1

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_08692.main := by
  intro n G hG
  have hn : 0 < n := by
    obtain ⟨v⟩ := hG.nonempty
    exact Fin.pos v
  refine ⟨?_, ?_⟩
  · intro j hj
    refine ⟨flipEquiv j (n - 1 - j) rfl (Nat.sub_sub_self hj).symm, ?_⟩
    exact fun p q => flip_refines p.val q.val
  · intro j hj
    rcases hj with rfl | rfl
    · exact ⟨zeroEquiv hn, zero_refines⟩
    · let e : MaxInterval G (n - 1) ≃ MaxInterval G 0 :=
        flipEquiv (n - 1) 0 (Nat.sub_self _).symm (Nat.sub_zero _).symm
      refine ⟨e.trans (zeroEquiv hn), fun p q => ?_⟩
      exact (zero_refines (e p) (e q)).trans (flip_refines p.val q.val)
