import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H3_R1

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R1_H1_R1

variable {m : ℕ} {g : Fin (m+1) → Fin (m+1) → Fin (m+1) → Bool}

private theorem insert_apex_iff (apex : ∀ b c, 0 < b → b < c → g 0 b c = true)
    (S : Finset (Fin (m+1))) (away : 0 ∉ S) :
  let C := Fin (m+1) → Fin (m+1) → Fin (m+1) → Bool
  let polygon (g : C) (S : Finset _) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
      g a b c = g a b d ∧ g a c d = g b c d
  let positive (g : C) (S : Finset _) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = true
  polygon g (insert 0 S) ↔ positive g S := by
  intro C polygon positive
  constructor
  · intro poly a ha b hb c hc ab bc
    have oa : 0 < a := Fin.pos_iff_ne_zero.mpr fun h => away (h ▸ ha)
    have eq := (poly 0 (Finset.mem_insert_self _ _) a (Finset.mem_insert_of_mem ha)
      b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc) oa ab bc).2
    exact eq.symm.trans (apex b c (oa.trans ab) bc)
  · intro chain a ha b hb c hc d hd ab bc cd
    have ob : 0 < b := lt_of_le_of_lt (Fin.zero_le _) ab
    have oc : 0 < c := ob.trans bc
    have od : 0 < d := oc.trans cd
    have inside (i : Fin (m+1)) (hi : i ∈ insert 0 S) (oi : 0 < i) : i ∈ S :=
      (Finset.mem_insert.mp hi).resolve_left oi.ne'
    have hb' := inside b hb ob
    have hc' := inside c hc oc
    have hd' := inside d hd od
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact ⟨(apex b c ob bc).trans (apex b d ob (bc.trans cd)).symm,
        (apex c d oc cd).trans (chain b hb' c hc' d hd' bc cd).symm⟩
    · exact ⟨(chain a ha' b hb' c hc' ab bc).trans
        (chain a ha' b hb' d hd' ab (bc.trans cd)).symm,
        (chain a ha' c hc' d hd' (ab.trans bc) cd).trans
          (chain b hb' c hc' d hd' bc cd).symm⟩

private theorem chart_dichotomy (apex : ∀ b c, 0 < b → b < c → g 0 b c = true)
    (S : Finset (Fin (m+1))) (away : 0 ∉ S) (k : ℕ) :
  let C := Fin (m+1) → Fin (m+1) → Fin (m+1) → Bool
  let polygon (g : C) (S : Finset _) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
      g a b c = g a b d ∧ g a c d = g b c d
  let positive (g : C) (S : Finset _) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = true
  (∃ T ⊆ insert 0 S, T.card = k+1 ∧ polygon g T) ↔
    (∃ T ⊆ S, T.card = k+1 ∧ polygon g T) ∨
    (∃ T ⊆ S, T.card = k ∧ positive g T) := by
  intro C polygon positive
  constructor
  · rintro ⟨T, sub, card, poly⟩
    by_cases zero : 0 ∈ T
    · let U := T.erase 0
      have awayU : 0 ∉ U := Finset.notMem_erase _ _
      have recover : insert 0 U = T := Finset.insert_erase zero
      have subU : U ⊆ S := by
        intro i hi
        obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hi
        exact (Finset.mem_insert.mp (sub mem)).resolve_left ne
      have cardU : U.card = k := by
        have step := Finset.card_insert_of_notMem awayU
        rw [recover, card] at step
        omega
      exact Or.inr ⟨U, subU, cardU, (insert_apex_iff apex U awayU).mp (recover ▸ poly)⟩
    · apply Or.inl
      refine ⟨T, ?_, card, poly⟩
      intro i hi
      rcases Finset.mem_insert.mp (sub hi) with rfl | mem
      · exact False.elim (zero hi)
      · exact mem
  · rintro (⟨T, sub, card, poly⟩ | ⟨T, sub, card, chain⟩)
    · exact ⟨T, fun _ hi => Finset.mem_insert_of_mem (sub hi), card, poly⟩
    · have awayT : 0 ∉ T := fun h => away (sub h)
      refine ⟨insert 0 T, ?_, ?_, (insert_apex_iff apex T awayT).mpr chain⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | mem
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (sub mem)
      · rw [Finset.card_insert_of_notMem awayT, card]


/-- Both consecutive halves of the finite chart contain hexagons. -/
def H1 : Prop :=
  let C := Fin 33 → Fin 33 → Fin 33 → Bool
  let polygon (g : C) (S : Finset _) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
      g a b c = g a b d ∧ g a c d = g b c d
  let positive (g : C) (S : Finset _) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = true
  let left := (Finset.univ : Finset (Fin 33)).filter (fun i => 0 < i ∧ i.val ≤ 16)
  let right := (Finset.univ : Finset (Fin 33)).filter (fun i => 16 < i.val)
  ∀ g : C,
    (∃ X Y : Fin 33 → ℝ,
      (∀ i j, 0 < i → i < j → X i < X j) ∧
      ∀ a b c, 0 < a → a < b → b < c →
        let delta := (X b-X a)*(Y c-Y a)-(Y b-Y a)*(X c-X a)
        delta ≠ 0 ∧ g a b c = decide (0 < delta)) →
    (∀ S : Finset (Fin 33), 0 ∉ S → S.card = 17 →
      ∃ T ⊆ S, T.card = 6 ∧ polygon g T) →
    (∀ S : Finset (Fin 33), 0 ∉ S → S.card = 16 →
      (∃ T ⊆ S, T.card = 6 ∧ polygon g T) ∨
      (∃ T ⊆ S, T.card = 5 ∧ positive g T)) →
    (∃ T ⊆ left, T.card = 6 ∧ polygon g T) →
    (∃ T ⊆ right, T.card = 6 ∧ polygon g T) →
    (∃ T : Finset (Fin 33), 0 ∉ T ∧ T.card = 7 ∧ polygon g T) ∨
    (∃ T : Finset (Fin 33), 0 ∉ T ∧ T.card = 6 ∧ positive g T)

/-- One consecutive half has a five-point chain and contains no hexagon. -/
def H2 : Prop :=
  let C := Fin 33 → Fin 33 → Fin 33 → Bool
  let polygon (g : C) (S : Finset _) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
      g a b c = g a b d ∧ g a c d = g b c d
  let positive (g : C) (S : Finset _) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = true
  let left := (Finset.univ : Finset (Fin 33)).filter (fun i => 0 < i ∧ i.val ≤ 16)
  let right := (Finset.univ : Finset (Fin 33)).filter (fun i => 16 < i.val)
  ∀ g : C,
    (∃ X Y : Fin 33 → ℝ,
      (∀ i j, 0 < i → i < j → X i < X j) ∧
      ∀ a b c, 0 < a → a < b → b < c →
        let delta := (X b-X a)*(Y c-Y a)-(Y b-Y a)*(X c-X a)
        delta ≠ 0 ∧ g a b c = decide (0 < delta)) →
    (∀ S : Finset (Fin 33), 0 ∉ S → S.card = 17 →
      ∃ T ⊆ S, T.card = 6 ∧ polygon g T) →
    (∀ S : Finset (Fin 33), 0 ∉ S → S.card = 16 →
      (∃ T ⊆ S, T.card = 6 ∧ polygon g T) ∨
      (∃ T ⊆ S, T.card = 5 ∧ positive g T)) →
    (∃ S : Finset (Fin 33), (S = left ∨ S = right) ∧
      (¬ ∃ T ⊆ S, T.card = 6 ∧ polygon g T) ∧
      ∃ T ⊆ S, T.card = 5 ∧ positive g T) →
    (∃ T : Finset (Fin 33), 0 ∉ T ∧ T.card = 7 ∧ polygon g T) ∨
    (∃ T : Finset (Fin 33), 0 ∉ T ∧ T.card = 6 ∧ positive g T)

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R1.H1 := by
  intro both missing g _packet apex chart near
  let C := Fin 33 → Fin 33 → Fin 33 → Bool
  let polygon (g : C) (S : Finset (Fin 33)) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
      g a b c = g a b d ∧ g a c d = g b c d
  let positive (g : C) (S : Finset (Fin 33)) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = true
  let left := (Finset.univ : Finset (Fin 33)).filter (fun i => 0 < i ∧ i.val ≤ 16)
  let right := (Finset.univ : Finset (Fin 33)).filter (fun i => 16 < i.val)
  have near17 (S : Finset (Fin 33)) (_away : 0 ∉ S) (card : S.card = 17) :
      ∃ T ⊆ S, T.card = 6 ∧ polygon g T :=
    near S card
  have near16 (S : Finset (Fin 33)) (away : 0 ∉ S) (card : S.card = 16) :
      (∃ T ⊆ S, T.card = 6 ∧ polygon g T) ∨
      (∃ T ⊆ S, T.card = 5 ∧ positive g T) := by
    apply (chart_dichotomy apex S away 5).mp
    apply near (insert 0 S)
    rw [Finset.card_insert_of_notMem away, card]
  have missingHalf (S : Finset (Fin 33)) (half : S = left ∨ S = right)
      (noHex : ¬ ∃ T ⊆ S, T.card = 6 ∧ polygon g T) :
      (∃ T : Finset (Fin 33), 0 ∉ T ∧ T.card = 7 ∧ polygon g T) ∨
      (∃ T : Finset (Fin 33), 0 ∉ T ∧ T.card = 6 ∧ positive g T) := by
    have card : S.card = 16 := by
      rcases half with rfl | rfl <;> decide
    have away : 0 ∉ S := by
      rcases half with rfl | rfl <;> decide
    exact missing g chart near17 near16
      ⟨S, half, noHex, (near16 S away card).resolve_left noHex⟩
  have found :
      (∃ T : Finset (Fin 33), 0 ∉ T ∧ T.card = 7 ∧ polygon g T) ∨
      (∃ T : Finset (Fin 33), 0 ∉ T ∧ T.card = 6 ∧ positive g T) := by
    by_cases hexL : ∃ T ⊆ left, T.card = 6 ∧ polygon g T
    · by_cases hexR : ∃ T ⊆ right, T.card = 6 ∧ polygon g T
      · exact both g chart near17 near16 hexL hexR
      · exact missingHalf right (Or.inr rfl) hexR
    · exact missingHalf left (Or.inl rfl) hexL
  rcases found with ⟨T, _, card, poly⟩ | ⟨T, away, card, chain⟩
  · exact ⟨T, card, poly⟩
  · refine ⟨insert 0 T, ?_, (insert_apex_iff apex T away).mpr chain⟩
    rw [Finset.card_insert_of_notMem away, card]

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R1_H1_R1
