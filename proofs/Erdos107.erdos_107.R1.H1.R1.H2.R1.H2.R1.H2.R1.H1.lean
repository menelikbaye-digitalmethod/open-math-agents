import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
A reverse unit propagation certificate for the anchored 16-point cup-cap case.
The block of five fixed signs comes from the reduction hypotheses. The other input
clauses express the packet rule and exclusion of the four cup-cap witnesses.
CaDiCaL supplied the trace, which is trimmed to clauses used in the final contradiction.
Each hint names an earlier clause and gives the variable to propagate if it is a unit.
The kernel checks every hint against the actual remaining literals.
-/

namespace OMA.CupCapCertificate

private abbrev Clause := Nat × Nat

private def Holds (val : Nat → Bool) (p : Clause) : Prop :=
  ∃ i, (p.1.testBit i = true ∧ val i = true) ∨ (p.2.testBit i = true ∧ val i = false)

private def Extends (val : Nat → Bool) (known : Clause) : Prop :=
  (∀ i, known.1.testBit i = true → val i = true) ∧
  (∀ i, known.2.testBit i = true → val i = false)

private def clearBits (a b : Nat) : Nat := a ^^^ (a &&& b)

private def remaining (p known : Clause) : Clause := (clearBits p.1 known.2, clearBits p.2 known.1)

private theorem remaining_sound {val : Nat → Bool} {p known : Clause}
    (hv : Holds val p) (hk : Extends val known) : Holds val (remaining p known) := by
  rcases hv with ⟨i, ⟨hi, he⟩ | ⟨hi, he⟩⟩
  · have hnot : known.2.testBit i = false := by
      apply Bool.eq_false_iff.mpr
      intro hn
      simpa [he] using hk.2 i hn
    exact ⟨i, Or.inl ⟨by simp [remaining, clearBits, Nat.testBit_xor, hi, hnot], he⟩⟩
  · have hnot : known.1.testBit i = false := by
      apply Bool.eq_false_iff.mpr
      intro hn
      simpa [he] using hk.1 i hn
    exact ⟨i, Or.inr ⟨by simp [remaining, clearBits, Nat.testBit_xor, hi, hnot], he⟩⟩

private theorem not_holds_empty (val : Nat → Bool) : ¬ Holds val (0, 0) := by
  simp [Holds]

private def point (i : Nat) : Nat := Nat.shiftLeft 1 i

@[simp] private theorem testBit_point (i j : Nat) : (point i).testBit j = decide (i = j) := by
  simp [point, Nat.shiftLeft_eq, Nat.testBit_two_pow]

private theorem positive_unit {val : Nat → Bool} {i : Nat} (h : Holds val (point i, 0)) :
    val i = true := by
  simpa [Holds] using h

private theorem negative_unit {val : Nat → Bool} {i : Nat} (h : Holds val (0, point i)) :
    val i = false := by
  simpa [Holds] using h

private theorem extend_pos {val : Nat → Bool} {known : Clause} {i : Nat}
    (h : Extends val known) (hi : val i = true) : Extends val (known.1 ||| point i, known.2) := by
  refine ⟨?_, h.2⟩
  intro j hj
  simp only [Nat.testBit_or, testBit_point, Bool.or_eq_true, decide_eq_true_eq] at hj
  exact hj.elim (h.1 j) (fun e => e ▸ hi)

private theorem extend_neg {val : Nat → Bool} {known : Clause} {i : Nat}
    (h : Extends val known) (hi : val i = false) : Extends val (known.1, known.2 ||| point i) := by
  refine ⟨h.1, ?_⟩
  intro j hj
  simp only [Nat.testBit_or, testBit_point, Bool.or_eq_true, decide_eq_true_eq] at hj
  exact hj.elim (h.2 j) (fun e => e ▸ hi)

private def unitPropagate (database : Nat → Clause) (known : Clause) : List (Nat × Nat) → Bool
  | [] => false
  | (i, unit) :: rest =>
    let (p, n) := remaining (database i) known
    if p = 0 ∧ n = 0 then true
    else if n = 0 ∧ p = point unit then
      unitPropagate database (known.1 ||| p, known.2) rest
    else if p = 0 ∧ n = point unit then
      unitPropagate database (known.1, known.2 ||| n) rest
    else false

private theorem unitPropagate_sound {database : Nat → Clause} {val : Nat → Bool}
    {known : Clause} {hints : List (Nat × Nat)} (hk : Extends val known)
    (hh : ∀ i ∈ hints, Holds val (database i.1))
    (checked : unitPropagate database known hints = true) : False := by
  induction hints generalizing known with
  | nil => simp [unitPropagate] at checked
  | cons hint rest ih =>
    rcases hint with ⟨i, unit⟩
    have hr := remaining_sound (hh (i, unit) (by simp)) hk
    simp only [unitPropagate] at checked
    generalize hpn : remaining (database i) known = pair at hr checked
    rcases pair with ⟨p, n⟩
    split at checked
    · rename_i h0
      change p = 0 ∧ n = 0 at h0
      exact not_holds_empty val (by simpa [h0.1, h0.2] using hr)
    · split at checked
      · rename_i hp
        change n = 0 ∧ p = point unit at hp
        have hu : val unit = true := positive_unit (by simpa only [← hp.2, hp.1] using hr)
        have hk' := extend_pos hk hu
        rw [← hp.2] at hk'
        exact ih hk' (fun j hj => hh j (List.mem_cons_of_mem _ hj)) checked
      · split at checked
        · rename_i hn
          change p = 0 ∧ n = point unit at hn
          have hu : val unit = false := negative_unit (by simpa only [← hn.2, hn.1] using hr)
          have hk' := extend_neg hk hu
          rw [← hn.2] at hk'
          exact ih hk' (fun j hj => hh j (List.mem_cons_of_mem _ hj)) checked
        · contradiction

private theorem rup_sound {database : Nat → Clause} {clause : Clause} {hints : List (Nat × Nat)}
    {val : Nat → Bool} (hh : ∀ i ∈ hints, Holds val (database i.1))
    (checked : unitPropagate database (clause.2, clause.1) hints = true) : Holds val clause := by
  by_contra h
  apply unitPropagate_sound (val := val) (known := (clause.2, clause.1)) ?_ hh checked
  constructor
  · intro i hi
    cases he : val i
    · exact (h ⟨i, Or.inr ⟨hi, he⟩⟩).elim
    · rfl
  · intro i hi
    cases he : val i
    · rfl
    · exact (h ⟨i, Or.inl ⟨hi, he⟩⟩).elim

private def addLiteral (i : Nat) (b : Bool) (clause : Clause) : Clause :=
  if b then (point i ||| clause.1, clause.2) else (clause.1, point i ||| clause.2)

private theorem holds_add (val : Nat → Bool) (i : Nat) (b : Bool) (clause : Clause) :
    Holds val (addLiteral i b clause) ↔ val i = b ∨ Holds val clause := by
  cases b
  · simp only [addLiteral, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨j, hp | ⟨hn, hv⟩⟩
      · exact Or.inr ⟨j, Or.inl hp⟩
      · simp only [Nat.testBit_or, testBit_point, Bool.or_eq_true, decide_eq_true_eq] at hn
        exact hn.elim (fun e => Or.inl (e.symm ▸ hv)) (fun hm => Or.inr ⟨j, Or.inr ⟨hm, hv⟩⟩)
    · rintro (hf | ⟨j, hp | hn⟩)
      · exact ⟨i, Or.inr ⟨by simp [Nat.testBit_or], hf⟩⟩
      · exact ⟨j, Or.inl hp⟩
      · exact ⟨j, Or.inr ⟨by simp [Nat.testBit_or, hn.1], hn.2⟩⟩
  · simp only [addLiteral, ↓reduceIte]
    constructor
    · rintro ⟨j, ⟨hp, hv⟩ | hn⟩
      · simp only [Nat.testBit_or, testBit_point, Bool.or_eq_true, decide_eq_true_eq] at hp
        exact hp.elim (fun e => Or.inl (e.symm ▸ hv)) (fun hm => Or.inr ⟨j, Or.inl ⟨hm, hv⟩⟩)
      · exact Or.inr ⟨j, Or.inr hn⟩
    · rintro (ht | ⟨j, hp | hn⟩)
      · exact ⟨i, Or.inl ⟨by simp [Nat.testBit_or], ht⟩⟩
      · exact ⟨j, Or.inl ⟨by simp [Nat.testBit_or, hp.1], hp.2⟩⟩
      · exact ⟨j, Or.inr hn⟩

private def ofLiterals : List (Nat × Bool) → Clause
  | [] => (0, 0)
  | (i, b) :: rest => addLiteral i b (ofLiterals rest)

private theorem holds_ofLiterals (val : Nat → Bool) (xs : List (Nat × Bool)) :
    Holds val (ofLiterals xs) ↔ ∃ l ∈ xs, val l.1 = l.2 := by
  induction xs with
  | nil => simp [ofLiterals, not_holds_empty]
  | cons l ls ih => rcases l with ⟨i, b⟩; simp [ofLiterals, holds_add, ih]

private abbrev Coloring := Fin 16 → Fin 16 → Fin 16 → Bool

private def Packet (h : Coloring) : Prop := ∀ a b c d, a < b → b < c → c < d →
  (h a b c = h a b d ∧ h a b d = h a c d) ∨
  (h a b c = h a b d ∧ h a c d = h b c d) ∨
  (h a b d = h a c d ∧ h a c d = h b c d)

private def CupCap (h : Coloring) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)

private def Anchors (h : Coloring) : Prop :=
  h 6 7 8 = true ∧ h 7 8 9 = true ∧ h 0 1 2 = false ∧
    h 1 2 3 = false ∧ h 2 3 4 = false

private def atom (a b c : Fin 16) : Nat := 256*a.val + 16*b.val + c.val

private def value (h : Coloring) (i : Nat) : Bool :=
  h (Fin.ofNat 16 (i / 256)) (Fin.ofNat 16 (i / 16)) (Fin.ofNat 16 i)

@[simp] private theorem value_atom (h : Coloring) (a b c : Fin 16) :
    value h (atom a b c) = h a b c := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  unfold value atom
  congr 1 <;> apply Fin.ext <;> simp only [Fin.val_ofNat] <;> omega

private def lit (a b c : Fin 16) (bval : Bool) : Nat × Bool := (atom a b c, bval)

private theorem block_if (val : Nat → Bool) (test : Prop) [Decidable test]
    (xs : List (Nat × Bool)) (hs : test → ∃ l ∈ xs, val l.1 = l.2) :
    Holds val (ofLiterals (if test then xs else [(0, true), (0, false)])) := by
  rw [holds_ofLiterals]
  split
  · exact hs ‹test›
  · cases hv : val 0
    · exact ⟨(0,false), by simp, hv⟩
    · exact ⟨(0,true), by simp, hv⟩

private def packetVariables (a b c d : Fin 16) (skip : Fin 4) : Nat × Nat × Nat :=
  (![(atom a b d, atom a c d, atom b c d), (atom a b c, atom a c d, atom b c d),
    (atom a b c, atom a b d, atom b c d), (atom a b c, atom a b d, atom a c d)] : Fin 4 → Nat × Nat × Nat) skip

private def packetLits (a b c d : Fin 16) (skip : Fin 4) (flip : Bool) : List (Nat × Bool) :=
  let (i, j, k) := packetVariables a b c d skip
  [(i, !flip), (j, flip), (k, !flip)]

private lemma packet_clause_sound (h : Coloring) (a b c d : Fin 16) (skip : Fin 4) (flip : Bool)
    (p : (h a b c = h a b d ∧ h a b d = h a c d) ∨
      (h a b c = h a b d ∧ h a c d = h b c d) ∨
      (h a b d = h a c d ∧ h a c d = h b c d)) :
    ∃ l ∈ packetLits a b c d skip flip, value h l.1 = l.2 := by
  fin_cases skip <;> cases flip <;>
    simp [packetLits, packetVariables, value_atom] <;>
      cases e1 : h a b c <;> cases e2 : h a b d <;> cases e3 : h a c d <;>
      cases e4 : h b c d <;> simp_all

private def guard (p : Prop) [Decidable p] (xs : List (Nat × Bool)) : List (Nat × Bool) :=
  if p then xs else [(0, true), (0, false)]

private def slot (w j : Nat) : Fin 16 := Fin.ofNat 16 (w >>> (5 + 4*j))

private def premise (w : Nat) : List (Nat × Bool) :=
  let a := slot w 0
  let b := slot w 1
  let c := slot w 2
  let d := slot w 3
  let e := slot w 4
  let f := slot w 5
  match w % 32 with
  | 0 => [lit 6 7 8 true]
  | 1 => [lit 7 8 9 true]
  | 2 => [lit 0 1 2 false]
  | 3 => [lit 1 2 3 false]
  | 4 => [lit 2 3 4 false]
  | 13 => guard (a < b ∧ b < c ∧ c < d ∧ d < e)
      [lit a b c false, lit b c d false, lit c d e false]
  | 14 => guard (a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f)
      [lit a b c true, lit b c d true, lit c d e true, lit d e f true]
  | 15 => guard (a < c ∧ c < d ∧ d < b ∧ a < e ∧ e < f ∧ f < b)
      [lit a c d false, lit c d b false, lit a e f true, lit e f b true]
  | 16 => guard (a < c ∧ c < b ∧ a < d ∧ d < e ∧ e < f ∧ f < b)
      [lit a c b false, lit a d e true, lit d e f true, lit e f b true]
  | i => guard (a < b ∧ b < c ∧ c < d)
      (packetLits a b c d (Fin.ofNat 4 ((i-5)/2)) (i % 2 == 0))

private theorem premise_sound {h : Coloring} (hp : Packet h) (ha : Anchors h)
    (hc : ¬ CupCap h) (w : Nat) : Holds (value h) (ofLiterals (premise w)) := by
  unfold premise
  split
  · simpa [holds_ofLiterals, lit] using ha.1
  · simpa [holds_ofLiterals, lit] using ha.2.1
  · simpa [holds_ofLiterals, lit] using ha.2.2.1
  · simpa [holds_ofLiterals, lit] using ha.2.2.2.1
  · simpa [holds_ofLiterals, lit] using ha.2.2.2.2
  · apply block_if
    rintro ⟨hab, hbc, hcd, hde⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, lit,
      value_atom]
    by_contra! hn
    exact hc (Or.inl ⟨_, _, _, _, _, hab, hbc, hcd, hde, by simpa using hn.1,
      by simpa using hn.2.1, by simpa using hn.2.2⟩)
  · apply block_if
    rintro ⟨hab, hbc, hcd, hde, hef⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, lit,
      value_atom]
    by_contra! hn
    exact hc (Or.inr (Or.inl ⟨_, _, _, _, _, _, hab, hbc, hcd, hde, hef,
      by simpa using hn.1, by simpa using hn.2.1, by simpa using hn.2.2.1,
      by simpa using hn.2.2.2⟩))
  · apply block_if
    rintro ⟨hac, hcd, hdb, hae, hef, hfb⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, lit,
      value_atom]
    by_contra! hn
    exact hc (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, hac, hcd, hdb, hae, hef, hfb,
      by simpa using hn.1, by simpa using hn.2.1, by simpa using hn.2.2.1,
      by simpa using hn.2.2.2⟩)))
  · apply block_if
    rintro ⟨hac, hcb, had, hde, hef, hfb⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, lit,
      value_atom]
    by_contra! hn
    exact hc (Or.inr (Or.inr (Or.inr ⟨_, _, _, _, _, _, hac, hcb, had, hde, hef, hfb,
      by simpa using hn.1, by simpa using hn.2.1, by simpa using hn.2.2.1,
      by simpa using hn.2.2.2⟩)))
  · apply block_if
    rintro ⟨hab, hbc, hcd⟩
    exact packet_clause_sound h _ _ _ _ _ _ (hp _ _ _ _ hab hbc hcd)

private def premiseCount : Nat := 2505
private def finalIndex : Nat := 4043
private def premiseWords : Array Nat := #[
  0x197dbf0f195dbf0f175dbf0f193dbf0f173dbf0f153dbf0f01fdb06d01fdb0cd197dbf2f01fdb2cd197dbf4f01fdb4cd01fdb50d01fdb52d001fdb681b9dbf6f01fdb66d01fdb6cd01fdb6ed01fdb70d01fdb72d01fdb74d001fdb66001fdb88001fdb8a01fdb8cd01fdb8ed01fdb90d01fdb92d01fdb94d01fdb96d001fdb86,
  0x1fb94cd01fb950d01fb952d001fb96801fb96cd01fb970d01fb972d01fb974d001fb966001fdb85001fdb8701fd8ecd1b7d9f0f1b5d9f0f1b3d9f0f153d9f0f01fd90cd001fd90601fd92cd001fd94801fd94cd01fd952d001fd946001fd96801fd96cd01fd96ed01fd972d01fd974d001fd96601fda86d01fdae6d01fdaecd,
  0x1db90601db92cd01db946d01db94cd01db94ed01db950d01db952d001db968001db96a01db96cd01db96ed01db970d01db972d01db974d001db966001fdb8b01fb864d01fb886d12db9eaf01fb8a6d01fb8c4d01fb8ecd001fb9081d7b9f0f1d5b9f0f173b9f0f153b9f0f01fb906d01fb90cd01fb90ed01fb92ad01fb92cd,
  0x1fb74cd01fb750d01fb752d001fdb67001fd965001fd96712dd7eaf01fd6cad01fd6ecd001fd7081b9d7f0f195d7f0f193d7f0f153d7f0f01fd704d01fd706d01fd70cd01fd72cd01fd746d01fd74cd01fd752d01db886d12fb9caf01db8c4d01db8e6d01db8ecd001db908175b9d0f173b9d0f153b9d0f01db90ad01db90cd,
  0x1db6cad171b7cef01db6e6d01db6ecd001db708195b7d0f193b7d0f153b7d0f01db70ad01db70cd001db70601db72cd001db748001db74a01db74cd01db74ed01db750d01db752d001db96c001fdb69001fb96701fb686d01fb6c4d01fb6cad01fb6ecd1d9b7f0f193b7f0f153b7f0f01fb706d01fb70ad01fb70cd01fb72cd,
  0x1af97caf01d96c4d01d96cad01d96e6d01d96ecd1b597d0f1b397d0f15397d0f01d970cd01d972ad01d972cd01d974cd01d9750d01d9752d01f9664d01f96cad01f96e6d01f96ecd1db97f0f001f970801f970cd001f972a01f972cd01f974cd01f9752d001db965001db96710fb7c6f131b7caf12fb7caf01db6a6d01db6c4d,
  0x1b9664d01b9686d12f97aaf12d97aaf01b96a6d001b96ca15397acf01b96c4d01b96cad001b96ea15397aef01b96e4d01b96e6d01b96ecd001b970815397b0f01b9706d01b970ad01b970cd001b9706001b972a01b972cd001b974a01b974ad01b974cd01b9750d01b9752d001b9746001db969001db96b01d9642d01d9664d,
  0x1f952cd001db945001db947001db74501db486d12fb5caf01db4c4d01db4cad001db4e801db4ecd197b5d0f193b5d0f173b5d0f01db50cd001db50601db524d01db52cd001fb947001fb74701fb4ecd1d9b5f0f1d7b5f0f01fb524d01fb52cd001fd945001fd745001fd5081b9d5f0f1b7d5f0f197d5f0f01fd52cd10f97a6f,
  0x1b94c4d01b94cad01b94e6d01b94ecd001b950817395b0f01b9506d01b950cd001b9506001b952a01b952cd001b974c001d974701d94c4d01d94cad001d94e801d94e4d01d94ecd1b795d0f1b395d0f01d952cd001d974c001fb9491db79f50001f9747001f94c801f94c4d01f94cad1db95f0f01f950cd001f952801f9524d,
  0x19375b0f17375b0f01b750cd001b752a01b752ad01b752cd001b7526001db74b001d974901d7464d001d74c801d74c4d01d74cad01d74ecd1b975d0f1b375d0f01d752cd001d7526001f974901f74ecd1db75f0f1d975f0f01f752cd001b9745001b974710f95a6f01b9464d01b9486d10f95aaf12d95aaf01b94a6d001b94ca,
  0x1974a6d001974c801974c4d01974cad001974e801974e6d01974ead01974ecd001974e600197508019750cd001975060019752a0197526d019752cd001b9749001b974b01b7442d01b7464d01b7486d12f75aaf12d75aaf01b74a4d01b74a6d001b74c8001b74ca01b74cad001b74c601b74e4d01b74e6d01b74ecd001b7508,
  0x1b9725001b9727001b9525001b92ca01b92c4d01b92cad01b92ecd001d972501d92cad01d92ecd01f9264d001f92c801f92c4d01f92cad01f92ecd001db725001db52701db2c4d01db2c6d01db2cad01db2ecd01fb2c6d1b97df300197442d10f7586f0197464d0197486d131758af12f758af12d758af10d758af01974a4d,
  0x1972a4d01972a6d001972c8001972ca01972c4d01972cad001972c601972ecd001972e60019752c001b9729001b7525001b752701b7242d01b7264d18d73aaf01b72a4d01b72a6d001b72c801b72cad001b72c601b72ecd001b752c01d7264d001d72c819773ccf01d72c4d01d72cad01d72ecd01f7264d01f72c4d01f72ecd,
  0x1952a4d01952a6d001952c8001952ca01952c4d01952cad01952ecd001952e601b5242d01b5264d16d53aaf01b52a4d19753acf001b52c8001b52ca01b52cad01b52ecd01d5264d01d52c4d01d52cad01d52ecd001d52e601f5264d001f52c801f52c4d01f52ecd0019752512f7384f0197242d0197264d0197286d14d738af,
  0x1d93bf101973bf1001fb064d01fb086d01fb0c4d01fb0ecd001fb90c001fdb05001fdb07001fd905001fd907001fd7051b97df101db5df101b95df101975df101b93df101b73df1001fd0ecd0175242d0175264d01752a6d001752c8001752ca01752c4d01752cad001752c601752ecd12f5384f0195242d12f5386f0195264d,
  0x1d90ecd001fb9091db79f101db59f101db39f1001f90a6d01f90ecd001db905001db907001db705001db5051975bd10001db3071973bd101953bd101753bd1001db064d14db1caf195b1ccf01db0cad01db0ecd001fdb09001fb905001fb907001fb705001fb7071db7bf101d97bf10001fb5071d95bf101d75bf101975bf10,
  0x1db97f10001fb7091db57f101d957f101db37f101d937f1001f70ecd001b9705001b9707001b9505001b9507001b930717539b1001b9086d001b90a601b90cad001b90c601b90ecd001db909001d9705001d9707001d9505001d95071b959d101b759d10001d93071b739d101b539d1017539d1001d9086d1b791ccf1b591ccf,
  0x1b735f1019735f1001f50ecd0019750500197507001973050197064d14d718af01970a6d001970ca01970ecd001970e6001b9709001b970b001b7505001b7507001b730519537b1001b7064d12f71aaf01b70a6d19771acf01b70ecd001d9709001d970b1b957d101b937d101b537d1001d7064d19771ccf1b571ccf01d70ecd,
  0x195305001953071735186f16d5186f0195086d001950a6001950ca001950c601950ecd001950e6001b750b19735b10001b530712f51aaf10f51aaf01b50a6d001b50ca01b50ecd001b50e61b975d101b935d101b735d1019735d1019551c0f1af51caf01d50ecd1db95f101db75f101b975f101db35f101b935f101d735f10,
  0x1d8e64d16d8fcaf1b78fccf1b58fccf001db6e5001db6e7001db4e71975bcf0001db0e516dafc6f197afccf195afccf01530ecd01730ecd01930ecd01b30ecd01d30ecd01f30ecd001753070cb5166f0175064d001750660017508612d516af01750a6d001750a6001750ca001750c601750ecd001750e6001975090019750b,
  0x1b6e64d14d6faaf12d6faaf001b6ec81956facf1936facf1536facf001b70ec001b74ec1b537cf01b96fc6f01d6e64d12d6fcaf1b96fccf1b56fccf001d70ec001b96e7001b94e717539af014d8fa6f12d8fa6f10d8fa6f01b8e64d16d8faaf14d8faaf12d8faaf01b8ea6d1758facf1738facf1538facf001d96e71758fc6f,
  0x1974e7001972e5001972e7001970e5001970e714d6f84f0196e42d1536f86f00196e6a10f6f86f14d6f86f12d6f86f10d6f86f0196e64d0196e86d1316f8af14d6f8af12d6f8af0196ea4d0196ea6d00196ea600196ec81536f8cf001970ec001b96e9001b96eb001b74e710d6fa4f01b6e42d14d6fa6f12d6fa6f10d6fa6f,
  0x1b94eb001b74eb001b50e71734fa4f16d4fa4f10b4fa4f01b4e42d1974fa6f1734fa6f16d4fa6f12d4fa6f10d4fa6f10b4fa6f01b4e64d01b4e86d18d4faaf16d4faaf12d4faaf10d4faaf01b4ea6d1974facf001b4ec81934facf1734facf001b50ec001d94e9001d50e71b515cf001d4e64d1b74fccf1db75ef0001974e5,
  0x174e42d00174e6a12d4f66f10d4f66f10b4f66f0cb4f66f0174e64d0174e86d12d4f6af0174ea4d0174ea6d00174ea600174ec6001974eb001952e7001950e51734f84f12d4f84f0194e42d1734f86f00194e6a16d4f86f10d4f86f0194e62d0194e64d0194e86d16d4f8af12d4f8af0194ea4d0194ea6d1734f8cf001950ec,
  0x152e64d0152e86d0152ea6d00152ec800152eca001752e9001752eb001730e50172e42d0172e64d0172e84d0172e86d14d2f6af0172ea4d0172ea6d00172ec8001930e50192e42d0192e64d0192e86d1752f8af16d2f8af0192ea4d00192ec6001b30e501b2e64d18d2faaf16d2faaf01d2e64d1952fcaf001750e510d4f64f,
  0x1b0eca1b971cf01b951cf01b751cf019751cf01b931cf01b731cf019731cf01b531cf019531cf017531cf0001db0eb001d90e9001d90eb001d50eb1b90fc6f1b70fc6f1950fc6f1b90fccf1b70fccf1970fccf1b50fccf1950fccf1530fccf001d0eca1db91ef01db71ef01db51ef01b951ef019531ef0001530e50152e42d,
  0x19531af017531af0001b90e9001b90eb001b50e91730fa4f16d0fa4f14d0fa4f12d0fa4f14b0fa4f1970fa6f1750fa6f1730fa6f1530fa6f001b0e681510fa6f18d0fa6f16d0fa6f14d0fa6f1730faaf1530faaf18d0faaf16d0faaf14d0faaf12d0faaf1970facf1950facf1750facf1930facf1730facf1530facf001b0ec8,
  0x14b0f66f0cb0f66f0170e64d1530f6af14d0f6af12d0f6af00170ea61530f6cf00170ec800170eca175318f0001970eb001950e916d0f84f14d0f84f1750f86f1730f86f1530f86f16d0f86f14d0f86f12d0f86f1730f8af16d0f8af14d0f8af12d0f8af00190ea61750f8cf1730f8cf1530f8cf00190eca19751af019731af0,
  0x130e64d0130e86d00130ea800130eaa0130ea2d0130ea4d0130ea6d00130ea600130ec800130eca0130ec2d0130ec4d0130ec6d0130ecad12d0f44f00150e6800150e6a12d0f46f12b0f46f0eb0f46f0cb0f46f00150e6612d0f4af00150eca001750eb12d0f64f1530f66f00170e681510f66f00170e6a14d0f66f12d0f66f,
  0x1970c500196ec50196c42d0196c64d0196ca2d0196ca4d0196ca6d001970cc001972cc001b74c719757ad0001b72c5001b70c710d6da4f01b6c42d01b6c64d01b6ca4d001b6ecc001b70cc001b72cc001b74cc19537cd001d6c42d01b8ca4d01f8c64d01f8ca4d0cb0f24f0130e42d00130e6800130e6a0eb0f26f0cb0f26f,
  0x192ca4d01b2c42d01b2c64d01d2c64d01f2c64d001752c500174c4a0174c42d0174c64d00174caa0174ca4d0174ca6d001752cc001952c500194c4a12d4d84f0194c42d0194c64d0194ca4d001950cc001952cc001b74c9001b74cb01b4c42d01b4c64d01b4ca4d01d4c64d001f94c901f4c64d001974c5001974c7001972c7,
  0x150c4a00150ecc00170c4a00170caa00170ecc0190c42d0190ca4d00190ecc19731ad0001b90c9001b0ecc00152c4a0152c42d0152c64d00152caa0152ca4d0152ca6d00152ecc001530cc001730c500172c4a0172c42d0172c64d00172ca800172caa0172ca4d00172ca6001730cc001930c50192c42d0192c64d16d2d8af,
  0x10f8bc6f001db4a71975bcb0001db0a71971bcb01751bcb01731bcb0196fbcb0194fbcb0174fbcb0192fbcb0172fbcb0152fbcb0196dbcb0191abc6f16fabc6f10fabc6f010ec86d0012eca60014eca61752f8d01974fad01972fad01b94fcd01b74fcd01974fcd01b72fcd000130c4a0130c40d0130c42d0130c64d00130caa,
  0x194d7ab0192d7ab01936ba6f18f6ba6f14f6ba6f12f6ba6f10f6ba6f18d6ba6f01b6a64d001d74a71b917cb01b517cb01b8f7cb01b4f7cb018f6bc6f001b90a5001b90a717519ab015319ab0174f9ab0172f9ab0152f9ab01718ba6f12f8ba6f10f8ba6f14d8ba6f1b719cb01b319cb01b4f9cb01b2f9cb0172f9cb01b4d9cb0,
  0x172d5ab016f4ba6f12f4ba6f16d4ba6f001b50ac1b915cb01b715cb01b6f5cb0196f5cb0192f5cb01b6d5cb0153178b000196ea500196ea7152f78b0152d78b012f6b86f10f6b86f10d6b86f0ed6b86f0196a64d00196a660196a86d001b70a519717ab019517ab019317ab015317ab0001b6ea5194f7ab0192f7ab0152f7ab0,
  0x1d0ea71b90bc6f18f0bc6f16f0bc6f0152a42d0152a64d0152a86d00152cac0172a42d0172a64d0172a86d12f4b66f10f4b66f10d4b66f0174a64d0174a86d001950a7173158b000194ea5172f58b0172d58b01734b86f16f4b86f10f4b86f0194a64d001b74a919715ab0001b50a717315ab0196f5ab0192f5ab0172f5ab0,
  0x190a86d19751ab019731ab019531ab017531ab0001b90a9001b30a9196f1ab0194f1ab0174f1ab0192f1ab0172f1ab0152f1ab0001b0ea7196d1ab01970ba6f1730ba6f16f0ba6f14f0ba6f16d0ba6f01b0a64d01b0a86d1b951cb01b731cb01b531cb01b8f1cb01b6f1cb0196f1cb01b4f1cb0194f1cb0174f1cb01b2f1cb0,
  0x130a42d0130a64d0130a86d001530a900150ea712f0b46f12d0b46f0150a64d0150a86d001730a900170ea5152f16b000170ea70170a42d14f0b66f12f0b66f12d0b66f0170a64d0170a86d175318b0001970a9001930a9174f18b0172f18b0152f18b000190ea71750b86f1530b86f16f0b86f14f0b86f12f0b86f0190a64d,
  0x14ca42d0014ca68014ca64d00172ca9016ca42d016ca64d016ca86d0018ecab018ca42d018ca62d018ca64d010ea86d0012ea4a0012ea68012ea64d012ea86d00152ea90014eca7014ea64d014ea86d00172ea900170ea900170eab14eeb64f016ea64d016ea86d10eeb86f018ea86d192efab001aea64d01aea86d00130a4a,
  0x12d6986f10d6986f0ed6986f0cb6986f001b9689001b7085194f7a90194b7a9015369a6f14f69a6f12f69a6f10f69a6f14d69a6f12d69a6f001b908512eb9a9015389a6f14f89a6f12f89a6f10f89a6f14d89a6f12d89a6f10d89a6f1b919c9010fa9c6f0010ca680012ecab0012ca48012ca42d012ca64d012ca86d0014ecab,
  0x12eb569012f4966f10f4966f12d4966f10d4966f0cb4966f1734986f16f4986f12f4986f10f4986f16d4986f12d4986f10d4986f001b948b19715a9019315a90172f5a9012eb5a9019749a6f17349a6f16f49a6f12f49a6f10f49a6f16d49a6f12d49a6f10d49a6f153178901536986f14f6986f12f6986f10f6986f14d6986f,
  0x16f0986f14f0986f12f0986f16d0986f14d0986f12d0986f0eb0986f001b9089001b908b001b7089001b5089001b508b194f1a90174f1a90001b0e87190b1a9019709a6f17509a6f17309a6f15309a6f001b086818f09a6f16f09a6f14f09a6f16d09a6f14d09a6f1b909c6f19709c6f16d09c6f0cb2946f0017508700174e87,
  0xed0946f0eb0946f0cb0946f00150a8c001750890017508b001730890017308b152f1690152b169014eb169012eb16900c50962f1530966f14f0966f12f0966f14d0966f12d0966f0eb0966f0cb0966f00197089001950890019308900190e87174b1890172b1890152b189016eb18901750986f1730986f1530986f00190868,
  0x14ce966f12ce966f10ce966f14ae966f10ae966f0cae966f00190e8900190e8b064e982f152e986f14ce986f12ce986f001b6e89001b0e89001b0e8b196e9a6f0a70920f0430920f0c50922f0eb0926f0cb0926f0015308912eb14900a90940f0e70940f0a70940f0430940f0c50942f12f0944f12d0944f12f0946f12d0946f,
  0x12ca986f10ca986f1970ba901750ba90001b4a89001b0a89174a9a6f172a9a6f152a9a6f16ea9a6f10ea9a6f042e920f0c4e922f064e922f0012e8680cae926f00152e8900150e8900150e8b0014ea87064e942f0cae944f12ce946f10ce946f0cae946f0014ea8c00174e8900172e8900170e8900170e8b064e962f152e966f,
  0x10a8680012ea890012ea8b0012ca89064a922f0014ea8b0014ca89064a942f12ea946f10ea946f10ca946f0eca946f1530b69000174a8900174a8b00170a89152a966f12ea966f10ea966f14ca966f12ca966f10ca966f0eca966f1750b89000190a8900190a8b174a986f172a986f152a986f16ea986f10ea986f14ca986f,
  0x1b7065001b6e6715367a4f14f67a4f12f67a4f10f67a4f14d67a4f12d67a4f10d67a4f001b706c001d7467001d6a67001b9065001b8e6715387a4f12f87a4f10f87a4f14d87a4f12d87a4f10d87a4f001b906c042a8c0f000eca8b000ea80a0c4a8e0f042a8e0f0c4a8e2f064a8e2f000ea868000ea8660010ea8b042a900f,
  0x194e6716f4784f10f4784f16d4784f10d4784f0ed4784f10b4784f0eb4784f001b9469001b4e65192f5a70190f5a70001b4c65001b4a6717347a4f16f47a4f12f47a4f10f47a4f16d47a4f12d47a4f001b4e6c00196e651536784f14f6784f10f6784f14d6784f12d6784f10d6784f0ed6784f0019664a00196646001b9669,
  0x14f07a4f16d07a4f14d07a4f001d0e6700152e6500152c6500152c67001526480015264a0015306c0017306500172e6514d2764f0017264a00172e6c0019306500192e650019264a001b3065001b2e65001d306500174e6700174c6500174a6512f4764f12d4764f10d4764f0ed4764f10b4764f0cb4764f0017464a00197469,
  0x19306900190e6700190a651750784f1730784f1530784f16f0784f14f0784f12f0784f16d0784f14d0784f12d0784f001b9069001b906b001b706919711a70001b5069001b506b001b3069001b0e65172f1a70001b0e67192d1a70001b0c67001b0a65001b0a6710eb1a7019707a4f17507a4f17307a4f15307a4f16f07a4f,
  0x1b0e69001b0e6b174cfa70001aec67001cec670cb0724f0013064a0015306900150e6700150c670c50742f12f0744f12d0744f0cb0744f0015064a00150a6c001750690017306900170e6700170c6712cb16701530764f1510764f14f0764f12f0764f14d0764f12d0764f12b0764f0cb0764f00170a6c0019706900195069,
  0xc4e742f0a4e742f0014e64812ce744f0cae744f0014e64a0014ea6c00174e6900172e6900170e6900170e6b0016ec670016ea650016ea6710caf670042e760f12ee764f14ce764f12ce764f0cae764f0016e64a00196e6900190e690018ec670018ea6712ee784f16ce784f14ce784f12ce784f12ae784f0018e64a001b6e69,
  0xeca7a4f192ebc70170ebe700012ec6b0012c64800152c6b0014ec6b00172c6900172c6b00170c6900170c6b0016ec6b001b6c6b0010ea650010ea670010e6460010ea6c042e720f0012e6280c4e722f0a4e722f0012e6480cae724f0012e64a0012e6460012ea6c00152e6900150e6900150e6b0014ec670014ea650014ea67,
  0x42a720f00150a690014ea690014ea6b0014ca69042a740f10ea744f12ca744f10ca744f0eca744f0014a64a00170a6b0016ea6b152a764f10ea764f14ca764f12ca764f10ca764f0eca764f170eb87000194a69172a784f152a784f10ea784f16ca784f14ca784f0eca784f001b8a6b174a7a4f172a7a4f16ea7a4f10ea7a4f,
  0x1b0e9e70190e9e70170e9e70150e9e701d6c9e701b6c9e701b4c9e70194c9e70150c9e7014ec9e701daa9e701d8a9e701b8a9e701d6a9e701b6a9e70196a9e701d4a9e701b4a9e70194a9e70174a9e701d0a9e701b0a9e70190a9e70130a9e7010ea9e70000eca6b042a6e0f0c4a6e2f000ea64a0010ea6b0010a64a0012ca6b,
  0x1db89e701db69e701d969e701b969e701db49e701d949e701b949e701d749e701b749e7019749e701b729e7019729e701b529e701db09e701d909e701b909e701d709e701b709e7019709e7019509e701dae9e701d8e9e701b8e9e701d6e9e701b6e9e70196e9e701d4e9e701b4e9e70194e9e70174e9e701d2e9e701d0e9e70,
  0x1b8e9c701b6e9c70196e9c701b4e9c70194e9c70174e9c701b2e9c70192e9c70172e9c70152e9c701b0e9c70190e9c70170e9c70150e9c701b6c9c70196c9c701b4c9c701b0c9c70170c9c70150c9c7014ec9c701b8a9c701b6a9c70196a9c701b4a9c70194a9c70174a9c70172a9c701b0a9c70190a9c7010ea9c700eca9c70,
  0x190c9a70170c9a70150c9a7018ec9a7014ec9a70196a9a70194a9a70174a9a70172a9a70152a9a70190a9a7018ea9a7016ea9a7014ea9a7012ea9a7010ea9a7018ca9a7016ca9a700eca9a701b969c701b949c701b749c7019749c701b929c701b729c701b529c7019529c7017529c701b909c701b709c701b509c7019509c70,
  0x14ec9870174a9870172a9870152a9870170a987016ea987014ea987012ea987010ea987016ca98700eca987019749a7019729a7019529a7017529a7019709a7019509a7019309a7015309a70196e9a70194e9a70174e9a70192e9a70172e9a70152e9a70190e9a70170e9a70150e9a70194c9a70174c9a70192c9a70152c9a70,
  0x10ea947012ca947010ca94700eca947015309670152e9670150e9670152c9670150c9670152a967014ea967012ea967010ea967014ca967012ca967010ca96700eca967017529870175098701730987015309870174e9870172e9870152e9870170e9870150e9870174c9870172c9870152c9870170c9870150c987016ec9870,
  0x192c9a50000ea645000ea64c0012a64c0012ec4b0012c42a00152c4900152c4b00172c4b0016ec490010ea450010ea470012e6450cae522f0012e42a0012e64c0012ea4c0014ec470014e42a0014e64c00172e4900130a450013064c0015042a00152e4500152c450015242a0017304500172c4500196c4c130a947012ea9470,
  0x10e9561010eb581010e9581015317810130b781010e97810000000030008642b000a6429000ec42b000ea429000ea42b000e6429000864270a6490300014a8290a6494300a6496300e6498300a649830001b88290012e42c00000004000ea64b0010e64910ca74500ca68e500eca9650175298501730985019309a50194c9a50,
  0xa8312100e6312100a6312100e4312100c431210064312100015300912eb14100015080512e914100ea914100ca914100e4314100643141000175009001730090017300b14eb161012eb161014e9161012e916100ea916100643161000197009001950090019300916eb181014eb181014e9181012e918100ea9181000172e05,
  0x14a6961010a696100e429610084296100642961000196809001948090018e80910e898100018a80910e6981014a6981010a698100a629810064298100c42ae100642ae10000ea80c0010ea090010ea0b0c42b0100642b0100014ea0b0016ea0916a8b8100010ea070010e8070014e80712e8f4100016e8070ea912100ca91210,
  0xa428e1006428e100010e8090010e80b0010a8090ea890100ea690100e6290100e4290100c429010064290100012e80912ea941000152809001508090015080b0014e80912e8941010e894100014a80912e6941010e6941010a69410124294100e4294100c42941006429410001748090016e80910e896100016a80910e69610,
  0x1ea6420e1ca6420e1aa6420e18a6420e16a6420e14a6420e12a6420e10a6420e0ea6420e1e86420e1c86420e1a86420e1886420e1686420e1486420e1286420e1086420e0e86420e0c86420e0a86420e000000020006420b0008420b000642070642481006426810000e860b0c426e100a426e1006428a10000ea8090c428e10,
  0x14ea420e10ea420e0eca420e1da8420e1d88420e1b88420e1d08420e1b08420e1908420e10e8420e1d66420e1b66420e1946420e1746420e1d26420e1b26420e1926420e1726420e1526420e1d06420e1b06420e1906420e1706420e1506420e1ce6420e1ae6420e18e6420e16e6420e14e6420e12e6420e10e6420e0ec6420e,
  0x1b6a820e196a820e194a820e174a820e1d0a820e1b0a820e190a820e170a820e150a820e10ea820e1b90620e1b8e620e196e620e1b0e620e190e620e1b6a620e1d0a620e190a620e170a620e1b0e420e190e420e170e420e150e420e192c420e152c420e190c420e150c420e1aec420e18ec420e16ec420e14ec420e1b4a420e,
  0x1f50a80e1750a80e1530a80e1daea80e1d6ea80e1b6ea80e196ea80e174ea80e152ea80e1f0ea80e1d0ea80e1b0ea80e190ea80e170ea80e150ea80e14eca80e1fda820e1db8820e1db6820e1db4820e1b94820e1974820e1fd0820e1db0820e1f90820e1f0e820e1d0e820e1b0e820e190e820e170e820e150e820e1d6a820e,
  0x1750e80e1fdaa80e1fd8a80e1fb8a80e1db8a80e1fd6a80e1fb6a80e1db6a80e1f96a80e1d96a80e1b96a80e1fd4a80e1fb4a80e1db4a80e1f94a80e1d94a80e1b94a80e1f74a80e1d74a80e1b74a80e1974a80e1b72a80e1b52a80e1fd0a80e1fb0a80e1db0a80e1f90a80e1d90a80e1b90a80e1f70a80e1d70a80e1970a80e,
  0x1d96e80e1b96e80e1fd4e80e1fb4e80e1db4e80e1f94e80e1d94e80e1b94e80e1f74e80e1d74e80e1b74e80e1974e80e1b92e80e1b72e80e1972e80e1b52e80e1952e80e1752e80e1fd0e80e1fb0e80e1db0e80e1f90e80e1d90e80e1b90e80e1f70e80e1d70e80e1b70e80e1970e80e1f50e80e1d50e80e1b50e80e1950e80e,
  0x1fd7480e1fb7480e1db7480e1f97480e1d97480e1b97480e1fdb080e1fd9080e1db9080e1fd7080e1db7080e1d97080e1b97080e1db5080e1b95080e1b75080e1975080e1db3080e1b93080e1d73080e1b73080e1973080e1953080e1753080e1fdae80e1fd8e80e1fb8e80e1db8e80e1fd6e80e1fb6e80e1db6e80e1f96e80e,
  0x1b970a0e1b950a0e19750a0e1b930a0e19730a0e1f530a0e19530a0e17530a0e1fb8ea0e1db6ea0e1d96ea0e1b96ea0e1db4ea0e1d94ea0e1d74ea0e1b74ea0e1974ea0e1b92ea0e1972ea0e1952ea0e1752ea0e1db0ea0e1950ea0e1fdb880e1fdb680e1fd9680e1fb9680e1db9680e1fdb480e1fd9480e1fb9480e1db9480e,
  0x1fdb700e1fd9700e1fb9700e1db9700e1fdb500e1db9500e1db7500e1f97500e1d97500e1b97500e1db9300e1fd7300e1fb7300e1db7300e1f97300e1b97300e1db5300e1d95300e1b95300e1d75300e1b75300e1975300e1fdb6e0e1fdb4e0e1fdb8a0e1db96a0e1db74a0e1fdb0a0e1fd90a0e1fb90a0e1db90a0e1db70a0e,
  0x1b952a8e1fdb0a8e1fd90a8e1db90a8e1db70a8e1d970a8e1b970a8e1db50a8e19750a8e1b930a8e1b730a8e17530a8e1fdaea8e1db6ea8e1b96ea8e1db4ea8e1f94ea8e1d94ea8e1b74ea8e1974ea8e1b92ea8e1b72ea8e1972ea8e1b52ea8e1952ea8e1752ea8e1b92ca8e1fdb960e1fdb940e1fdb740e1db9740e1fdb900e,
  0x1db9308e1db7308e1d97308e1b97308e1db5308e1d95308e1b95308e1b75308e1975308e1fdb8e8e1fdb6e8e1db96e8e1fdb4e8e1db94e8e1d974e8e1b972e8e1fd90e8e1db90e8e1fd70e8e1db70e8e1d970e8e1b970e8e1fd50e8e1b950e8e1fdb8a8e1fdb6a8e1db96a8e1fdb4a8e1db94a8e1db74a8e1b974a8e1fb72a8e,
  0x1b7530ae197530ae1fdb6eae1fd96eae1db96eae1fdb4eae1db94eae1db74eae1d974eae1b974eae1db72eae1d972eae1b972eae1b952eae19752eae1b952cae1fdb968e1fdb948e1fdb748e1db9748e1fdb908e1fdb708e1fd9708e1db9708e1fdb508e1fd9508e1db9508e1db7508e1d97508e1b97508e1fdb308e1fb9308e,
  0x1db9730e1fdb530e1fd9530e1fb9530e1db9530e1db7530e1d97530e1b97530e1fdb96ee00000001000000001fdb90ae1fdb70ae1fb970ae1db970ae1fdb50ae1fb950ae1db950ae1fb750ae1db750ae1f9750ae1d9750ae1b9750ae1db930ae1fd730ae1db730ae1d9730ae1b9730ae1db530ae1d9530ae1b9530ae1d7530ae,
  0x1fdb970e1fdb950e1fdb750e1fd9750e1fb9750e1db9750e1fdb930e1fdb730e1fd9730e
]
private def learned0 : Array (Nat × Nat) := #[
  (0x49226a, 0x7b32347aa),
  (0x26a, 0x9ca1237ba),
  (0x24a, 0x7b91349cb1237ba),
  (0x11e404e118, 0x7ca1237ba),
  (0x11dc04e116, 0x7d31237ba),
  (0x11d404e114, 0x7db1237ba),
  (0x11cc04e0b2, 0x7eb1237ba),
  (0x11c404e0b0, 0x7f01237ba),
  (0x11ec04e09a, 0x7f21237ba),
  (0x11e404e098, 0x7fc1237ba),
  (0x126404e098, 0x7fd1249cc),
  (0x11dc04e096, 0x8061237ba),
  (0x11cc04e092, 0x8161237ba),
  (0x11c404e090, 0x81f1237ba),
  (0x11b404e08c, 0x8231237ba),
  (0x4e06a, 0x8272347aa1237ba),
  (0x4e04a, 0x8282347aa1237ba),
  (0x4e048, 0x8291237ba),
  (0x6a, 0x9d901282c),
  (0x4a, 0x9da01282c),
  (0x48, 0x9db01282c),
  (0x2a, 0x82a0249dd01282c),
  (0x28, 0x82b0239de01282c),
  (0x68d, 0x82d2347aa1237ba01282c),
  (0x68f, 0x82e2347aa1237ba01282c),
  (0x691, 0x82f2347aa1237ba01282c),
  (0x693, 0x8302347aa1237ba01282c),
  (0x695, 0x8312347aa1237ba01282c),
  (0x697, 0x8322347aa1237ba01282c),
  (0x699, 0x8332347aa1237ba01282c),
  (0x69b, 0x8342347aa1237ba01282c),
  (0x69d, 0x8352347aa1237ba01282c)
]
private def learned1 : Array (Nat × Nat) := #[
  (0x69f, 0x8362347aa1237ba01282c),
  (0x6a1, 0x8372347aa1237ba01282c),
  (0xd6246d, 0x8381237ba01282c),
  (0xd6646d, 0x8391237ba01282c),
  (0xd6a46d, 0x83a1237ba01282c),
  (0xd6e46d, 0x83b1237ba01282c),
  (0xd7246d, 0x83c1237ba01282c),
  (0xd7646d, 0x83d1237ba01282c),
  (0xd7a46d, 0x83e1237ba01282c),
  (0xd7e46d, 0x83f1237ba01282c),
  (0xd8246d, 0x8401237ba01282c),
  (0xda246f, 0x8411237ba01282c),
  (0xde6471, 0x8421237ba01282c),
  (0xdea471, 0x8431237ba01282c),
  (0xdee471, 0x8441237ba01282c),
  (0xdf2471, 0x8451237ba01282c),
  (0xdf6471, 0x8461237ba01282c),
  (0xdfa471, 0x8471237ba01282c),
  (0xdfe471, 0x8481237ba01282c),
  (0xe2e473, 0x8491237ba01282c),
  (0xe32473, 0x84a1237ba01282c),
  (0xe36473, 0x84b1237ba01282c),
  (0xe3a473, 0x84c1237ba01282c),
  (0xe3e473, 0x84d1237ba01282c),
  (0xe6e475, 0x84e1237ba01282c),
  (0xe72475, 0x84f1237ba01282c),
  (0xe76475, 0x8501237ba01282c),
  (0xe7a475, 0x8511237ba01282c),
  (0xe7e475, 0x8521237ba01282c),
  (0xeb2477, 0x8531237ba01282c),
  (0xeb6477, 0x8541237ba01282c),
  (0xefa479, 0x8551237ba01282c)
]
private def learned2 : Array (Nat × Nat) := #[
  (0xefe479, 0x8561237ba01282c),
  (0x11e6491, 0x8571249cc01282c),
  (0x1236493, 0x8581249cc01282c),
  (0x123a493, 0x8591249cc01282c),
  (0x123e493, 0x85a1249cc01282c),
  (0x133a49b, 0x85b1249cc01282c),
  (0x133e49b, 0x85c1249cc01282c),
  (0x137e49d, 0x85d1249cc01282c),
  (0x2b4495e24d, 0x85e01282c),
  (0x2bcc96224d, 0x85f01282c),
  (0x2bdc96224d, 0x86001282c),
  (0x2d7496e24d, 0x86101282c),
  (0x33dc9a224f, 0x86201282c),
  (0x33e49a224f, 0x86301282c),
  (0x33ec9a224f, 0x86401282c),
  (0x33f49a224f, 0x86501282c),
  (0x345c9a624f, 0x86601282c),
  (0x346c9a624f, 0x86701282c),
  (0x34dc9aa24f, 0x86801282c),
  (0x34ec9aa24f, 0x86901282c),
  (0x3c5c9e6251, 0x86a01282c),
  (0x3c649e6251, 0x86b01282c),
  (0x3c6c9e6251, 0x86c01282c),
  (0x3c749e6251, 0x86d01282c),
  (0x2c64d6626d, 0x86e0139e0),
  (0x2c6cd6626d, 0x86f0139e0),
  (0x2c7cd6626d, 0x8700139e0),
  (0x2df4d7226d, 0x8710139e0),
  (0x3c6cde6271, 0x8720139e0),
  (0x3c74de6271, 0x8730139e0),
  (0x3decdf2271, 0x8740139e0),
  (0x3e74df6271, 0x8750139e0)
]
private def learned3 : Array (Nat × Nat) := #[
  (0x4674e36273, 0x8760139e0),
  (0x2bcd16228d, 0x8770149df),
  (0x2c5d16628d, 0x8780149df),
  (0x2c6516628d, 0x8790149df),
  (0x2c6d16628d, 0x87a0149df),
  (0x2c7516628d, 0x87b0149df),
  (0x2c7d16628d, 0x87c0149df),
  (0x2d6516e28d, 0x87d0149df),
  (0x2d6d16e28d, 0x87e0149df),
  (0x2ded17228d, 0x87f0149df),
  (0x2df517228d, 0x8800149df),
  (0x2dfd17228d, 0x8810149df),
  (0x3c5d1e6291, 0x8820149df),
  (0x3c651e6291, 0x8830149df),
  (0x3c6d1e6291, 0x8840149df),
  (0x3c751e6291, 0x8850149df),
  (0x3c7d1e6291, 0x8860149df),
  (0x3c851e6291, 0x8870149df),
  (0x4685236293, 0x8880149df),
  (0x46fd23a293, 0x8890149df),
  (0x478523e293, 0x88a0149df),
  (0x55ed2b2297, 0x88b0149df),
  (0x56752b6297, 0x88c0149df),
  (0x56fd2ba297, 0x88d0149df),
  (0x5efd2fa299, 0x88e0149df),
  (0x66fd33a29b, 0x88f0149df),
  (0x6f8537e29d, 0x8900149df),
  (0x8d0, 0x40f3469e26789b6),
  (0x1140, 0x26f6789b67899b7),
  (0x113e, 0x2706789b67899b7),
  (0x113c, 0x2716789b67899b7),
  (0x113a, 0x2726789b67899b7)
]
private def learned4 : Array (Nat × Nat) := #[
  (0x1138, 0x2736789b67899b7),
  (0x1136, 0x2746789b67899b7),
  (0xad0, 0x3936789b67899b7),
  (0x6d0, 0x3946789b67899b7),
  (0x4d0, 0x3956789b67899b7),
  (0x2d0, 0x3966789b67899b7),
  (0xcf5, 0x3976789b67899b7),
  (0xd15, 0x3986789b67899b7),
  (0x8f2, 0x39f3479e37899b7),
  (0x46f, 0x9f5367a4d),
  (0x6d2, 0x402236a53689a51),
  (0x491, 0xa0b478a52),
  (0x5e76af7359, 0x9b989aa4b),
  (0x5e7eaf7359, 0x9ba89aa4b),
  (0x5efeafb359, 0x9bb89aa4b),
  (0x66feb3b35b, 0x9bc89aa4b),
  (0x6706b3b35b, 0x9bd89aa4b),
  (0x6786b3f35b, 0x9be89aa4b),
  (0x6f86b7f35d, 0x9bf89aa4b),
  (0x66fef3b37b, 0x9c089ba4a),
  (0x6786f3f37b, 0x9c189ba4a),
  (0x6f86f7f37d, 0x9c289ba4a),
  (0x6f8737f39d, 0x9c389ca49),
  (0x1be0cf05e75e3179e, 0x9d723737e0478cc3787168de01c9bf1832399cf78d34708993139b7546bc0289bc02601282c478a5234e9ea89ba4a6789b634d9e9),
  (0x3c6237ef1d, 0x9d723737e0478cc37871601282c478a5234e9ea),
  (0x6f82f3b57dbd01dede31381, 0x56279a1c53793179aba5648a9832379f6abc0a98ab2643783566ab34579b36178a35c78da628ad2559bc0ab8de01c3489e4679a506789b689ba4a),
  (0x179d9bede81e72f1c, 0xaa69b3439bc3616789b6),
  (0x19eead4, 0x9d80458912354e34564e235677d01282c567a4c3459e134a9e6),
  (0xbcecdf62f779f69cd5ede2e6f3, 0x4722359d835a7080458b35ad460569a6567a2c97ad71d5ab962ade0f645a5b737a6858ad74501282c34e9ea3459e134d9e9),
  (0x1be0cf05e76f7d7a0, 0x8dcade0f67ad2d58ad8c237a9f80479d723737e378a6647a2f978a2647ab2638ab1f5abc0a89ab75239a1aa239a0569b0aa39d60e9bc1f39af01b38d01a68d0198dea6278da6479b1819bfa63bcea6178b96b3bc0b28bc0acabd00b9bd00c68b73f8bd00d23ba093bd010368a54478a5201282c3479e36789b634d9e989da4889ba4a89aa4b679a50),
  (0xdf05e85e3af18, 0x208dea628bc2366789b6),
  (0x22faf19, 0x3a02379d73787460478c6478a5234d9e901282c7899b7)
]
private def learned5 : Array (Nat × Nat) := #[
  (0x6f82f3b7a178e11c1ebb57b, 0x2fa37a71d7ab362ade01634e9ea),
  (0x2afb1c17acac50d6046c, 0x49758d6cb57a4ce3584bf34f9eb),
  (0x37c179dabeb5f6f42f1c8dfcdfc9aaf5d, 0x48d3587b258d8a70459d8235a6b35756d57930579d71a9de0189bc19979b7183793204584be79a35f5899a048997956b3bb9ab15225667c56a15d69a67d37a74b7ab159abca6a67a73c8df1db6ab345148a3d48d5282379f637834f36b3bd6bc3471237ba01282c3489e434e9ea679a503459e189aa4b34d9e9367a4d236a536789b6),
  (0xacec5edeb157a, 0x38978a96967a1598ac1556789b6478a52),
  (0xd7d36cd6fd16e46d, 0x8b35ad45d0459d835a7b014aa414ad50901282c1237ba34a9e6),
  (0x2f3ad7dbd0c5ede3939f26993ceb7ecf7, 0x4575ae6d05794d235a6b8235a6e79c30f35778027964879b19957834a2389fdaef0e39bc25556b3ba127a1e38a6588ae2c68ad2c545a5b535677d68a3ff78a3897ae70c38b6ee37834f36b3bd6bc34734f9eb34a9e6679a5089ba4a3459e1367a4d567a4c6789b634e9ea236a53),
  (0xbce9c51afb37d78e11b16b8f17, 0x78057834a3574d256b3bb57946125665b56919b79b1992389fd9bc25538a6588ad35c69b34337834f36b3bd6bc34734a9e6679a5089ba4a236a536789b6),
  (0xbce9c51afb37dbd0bc709aaf5c27bd5ec8d8b5c, 0x55f57a2d03574d256b3bc57946115679379b3185691c727956469a5631277d448a98308a9398ab26478aa70248a0d48d52836b3bd6bc34779a1c59aba563489e401282c6789b6679a50236a53),
  (0x179d38a35f66fb7a178e13549e6f5c27bd5eeb8246c, 0x4b93586cb58a9ac58d49f8ab2645ab47278a6ba35a6cf5ada718df1db34f9eb6789b6),
  (0xdf066faafaf7d6becdf6f4317b78e4e7e6fe24e, 0x9aa8ab26458a4b878a5b74588a758d48d45aa6e0459d83587b2235a72adf0ed67aa6fabca6d27a2dc7ab2dfade0f87ada6c27835a26b3be2693eb268403acd00338974f9cd00469b3437de02167d34037834f148a3d48d52836b3bd6bc347bcd0028de0206789b63459e101282c1237ba689a513489e4236a5389ca4934d9e9),
  (0x1be0cf066fafc17be, 0xa569ab1c8abc15e69a56126a56548a8f28ac25878a6dd8af23f9bc19c26956e4898ee04881d0787e6047821126a73148a3d37834f48d5289be06f9ce02e3693e236b3bd69b3436ab34569c3446bc3478de02078da688bc23678ba69bcfa679bd00c6bd00f7bd00e8bd00dabd00bbcd002acd0039cd0043489e46789b634f9eb89ba4a89ca49478a5201282c267a4e236a53),
  (0xbcedefef3e6d8, 0xa6278b96d8de1f778d3478bd22b8be22368b6976bc3bd478a526789b6368a54236a53),
  (0xbcedefef804d978e356a2b2d38, 0x3172379d73795620477d779a1c548a98508a93a9aba58abd0804793156ab61479b36126a3d09bc1a31267dc2399cf08993339b7282693ec9bd08101282c3489e4679a503479e389ba4a34e9ea),
  (0x17bf78c3df5a74d39, 0x3e326966e1268212379f60478e237838147b57f37b71f3693e201282c267a4e3479e3236a5334e9ea),
  (0x5e76b3b39dbdfdf009b2f18, 0x2559bc1a38ad35c2399cf78a26408993339b7288aba769bd08169ba7769c3446ac34678da627bd0888de1f767b3778be22189ba4a01282c6789b634e9ea),
  (0x17bf6be1365a3357d, 0x40326860612680723a9d526a3da04a8fe3ab72b6ab3b74ab51c689a5101282c34e9ea368a5434a9e6),
  (0x22b2f17, 0x3a02379d737877a0478c0478a5234b9e701282c7899b7),
  (0x4e76f7ed5969d935cd5c46c, 0x43f5bd70a5694e335b6b134e9ea),
  (0x1272b3b39d6cedefc5308b96acd681a764d7, 0x8b95bd4390459d835b7af235a7b36c3a83567736cf10756a1056ac7a101282c1237ba236a5334b9e7),
  (0x273b7bf14c22e4e7646d, 0x8b95bd43e0459d835b7af01282c1237ba),
  (0x346af7f7c056ca3e5a326af, 0x9d723766d0478e237b71f2563fa7bd08856877167b77001282c34e9ea34b9e7567a4c),
  (0x93979dacece75b3ad1abf05efdaf97c0, 0x4405bd70a56a4de35b6b36ac106356a7e235a7d26aa7c69c3e236977929a10169a100acf0758ac25878aa7a6ab0808ab07f9ab07eabda7939c176239a0339b61645b5ab8be70e9ac22f9cf08638b08468b08247b5848bd96d78ba7826b08a56b08914ba424bd08b34e9ea236a5334b9e76789b689ba4a3459e1368a5489aa4b89ca49478a52),
  (0x139dbf05efdaf846c68ccd695aab7c, 0x100acf07569a38a8ac25878aa7a8ab140abda7926b7985787022691743574d269c43f57944229b78528b07279c1729cf07478e1ce8ef0778be70e6789b689ca4934e9ea368a54679a5089ba4a),
  (0x273ad1abf05efdaf97c123634666b4ad5, 0x9464565cb69c1741263fb2696b02686af0458b935b6d25bda8069b3ed45b5ab9cf0748be70e01282c34f9eb89ca49368a5434e9ea3459e189ba4a),
  (0x159d9ceb46afc17bf6be5f048d8d19, 0x3a02379d73786760478e237b6e87bd29b67b77069c1733564e3569a819cf0749ac22f47b57e38b64d8be70e8bd3b47899b701282c34f9eb34b9e7567a4c89ca4989aa4b3479e3368a5434e9ea),
  (0x22fef19, 0x3a02379d73787140478c7478a5234e9ea01282c7899b7),
  (0x139d69d2b688e13a0, 0x3a725668a37974a6cf17556917379c17234d9e9679a50),
  (0x2f3a714bf05efce306af56d1ad4de6ad5, 0x4d812568c37971825665b25919079b1991378192389d659b7059bd97f9bc97d0488ed9be06f48956c69b64c34e9ea679a500139e001282c89ba4a3489e4),
  (0x2f3b17b38c1b549aad39, 0x9d60488f423864648b54f01282c3489e4),
  (0x5e749aaad4257b560e2c472, 0xa56abc15d9ab1c756a65369a654),
  (0x5e76b3a714bf05efcdb37a18bd9c61ab4d3aacf9abd5b4090, 0xa56abc15d9ab1c756a55e69a56348a8f20489d6238a8738a7216ab6148ac258248a0e2399cf78a6dd48e5240899318af23f39b7546be0799bc19b56b3e869ba862563e0569a852693e326a3d03783a01268212379d73596c13693e23489e401282c34e9ea6789b634f9eb89ba4a34d9e97899b7267a4e236a53),
  (0x5e76b3b39d6cedf82f7e6d9bd0c5f62f67186ad34eab3e6af, 0xa56abc15d9ab1c756a55e69a56148a8f3ade0fd8ad255abe06d9bc19b6ab55069b54f56956c48b8f64898ee04881d0787e6047a8856c73038974f36a3cf3693e23489e489ba4a89ca49478a5234d9e9236a53)
]
private def learned6 : Array (Nat × Nat) := #[
  (0xbced675b3a46c8dfbc715b6914abfcefd9ed359, 0x56d5793063574ce79d71a57a4983793207ac2e82379f679a36037a71b37869358d7049ac1c17ab1593584bf2399cfabca565899a108992d39a72557834b3489e434e9ea01282c89aa4b),
  (0x2f3a0939bfd6fde6e6f5, 0x2558ad8f39bc19948a56279b71889ba4a679a503489e434e9ea),
  (0x2f3b7c123645f673eaf3abd9bcde76f17, 0x6d035a4725ae4575ab9625794d2aef0e445a5b73577808ae71334f9eb3459e134a9e634e9ea),
  (0xdf066faf837a123645f5e3939f56d824e77f5bfabdd5f4de86f3, 0x4815794d258e6cc3584b935755f8ef1d158a9ae48a8f38ab2648ad24f78aa8c79c30e79d30757a2d17ada6a2379f6bcd00257834b6cd00734f9eb3489e46789b6),
  (0x2363c615e66f2, 0x6c435769223737e),
  (0x6f8337d7c1bd091b22faf1c9cfab6cde60939dfd6fcde957b, 0xa8dabd151bcd002),
  (0xdf066faf837a123645f62f6f1c9cfab6cde609348c4efeb7e6f4, 0x56148a8f269a1528ac155abca8f9ab55339a1c19ac36023968979a320acd0033693e269c3449cd0042379f63489e4236a536789b6),
  (0x1be0cdf5f82f7f7a12364e7d5b6093, 0xa8a67a31c9ab1c579aa8b379a90ade0fd9de171abe06d9be06f6ab55069b54f48b8f64898ee8de01968d3ae8bd22a8bc23636a3cf6ac3463693e269c344378a8e57834b78da6878ba838be07068ba82bdfa7f6cd00724da114de0236bd71236ba75bce052bcd00268c7408cd0059cd004acd003679a503489e489ca49368a5434d9e934e9ea236a536789b6),
  (0x5e76b3ad9dbdfdf048d91bf78e2b6cde647226ad5fe6fe6f5, 0x56248a98379a1c5abc1529aba8a69a6548ab26467a3ff38a72278a6dd68a6d88ad25548997f8af2409bc1999bd18b79b718ade0fd9de1713489e4679a506789b634e9ea34f9eb368a5489ba4a),
  (0x1be0cdf5f06f4246c8dfc5f5e3939f56d9bcde7757b, 0x4965794d258d70435755f3584b948a98358a9aa8ab26457a2d178aa8c7ada6abcd0029cd00457834b6cd0072379f634e9ea3489e46789b6),
  (0x37c19e0cdf5f82f4246c, 0x65438a72169a1528ac155abca939ab72539a1c19ac36079c30e79a320379a929be06fabe06d69ba866ab6472693e326a3d012682123978a04781e2389d6048a912379f6378a8e57834b56c4d6356a899ce02e3693e2ace02c69c3446ac34638b6ef78da688bc2368bd22a78ba838de0198be07068d3ae68ba822897a2bdfa7f6bd71236ba75bce052bdea7468c7408cd0056cd0079cd004acd003bcd00224da114de02334e9ea01282c267a4e478a52236a536789b634f9eb34d9e9368a5489ca49),
  (0xbdf8235a74737abd45f4e2c092, 0x5b09ab15245b8b969a6545bd4492693e358d48b12682145881c04781e2389d63459e101282c267a4e478a52),
  (0xacedefc11ad3aacf9cdeaf4f18, 0x15269a5619ab55348a8f248b8f6048a9538a7218ac1558bc2368bd22a3693e23489e434e9ea6789b6236a53),
  (0x4e76f7e08d5799bcde76f19, 0x4425bd8b95794d145b5ae4578933459e1),
  (0x179d236d5ed5ee8b1, 0x9378ab26408a7d678a8920459d857839a3579ec6789b67899b701282c),
  (0x1be0cdf5efef4246d37a3c72b3e6f3, 0x2648ab9ac78a5b758a4b845a8b34588a75ad46258d4965794d1457a9857a2f67ab362ade016abca9678ba9739a1c19ac36079c30e23968979a3202379f6bcd002acd0030459d857839a3579ec8de1ec69c3449cd0046789b63459e17899b701282c),
  (0x2f3a46d78e11c516757b, 0x2688ab93758aa2c08a7d91455c55794d1457a9857a2f679a1c57ab3629aba563579ec3589ed0579d11237ba3459e1679a5001282c),
  (0x6f833c19bebf05e84de8f1c, 0x32379a31e9ac1c178f8975797e22399cf4574cd08992d57a9129ab1537ab15b39aa96abca9aabe06d6ab38278ba834584be8be07458991dacf1079cf1750587ee6cf3a837a9f80579d136c3502373a0378a99ace02c36a3cf69c3446ac346bcd002acd0039cd0046cd007bdea740459d857839a3579ec235a9401282c3459e189aa4b89ca49236a537899b76789b6),
  (0xdf04e76fc17bfbd082355e6f1d, 0x4425bd8b979c17245b5ab9cf07468b0705794d18bea8345789578ba68679a503459e1368a5489ca49),
  (0x2f3b39dbe08234d646f58bdbdfd5fab7c, 0x8a98ef1cf58e47d9bd18b37b2a079b4b14584be7bd44458b4485894462379f789ba4a679a503459e189ca49),
  (0x5e7673b7bfbe08234d651bf37ac5edefe8b0, 0x2b337b47d7bc49958e8a958d8a74584be5899a78ef1cf9bd18b79b5af45b8b95bda9d57b4c757d4c22379f73459e189ba4a679a50),
  (0x1be0cf0670337d7e0, 0x1ba9ac92e79a8980897e2457a9e7be0788bc23667b3fc78ba8368b70e8be0749cf1725794d379c7199ce02e379a9b69c3448de1ec78da9c57839a3589ed3579ec0459d8235a94bcf038bdfa7f6bd71236ba75bce052bdea7424da114de023bcd002acd0039cd0046cd00768c7408cd005679a5089aa4b6789b634e9ea368a5489ca497899b701282c34d9e9),
  (0xbf091b51626f5, 0x9359be1840897e279b5515794d348b8f704881b8be22178b89357839a3579ec0459d889ba4a679a503489e46789b601282c7899b7),
  (0x567673a08d458abf1eb6af5, 0x92e9ac1b90897e279c4c489aa4b),
  (0x37c19e0cdf5f848da8b1, 0x5bc4595572391c159a1bf9ac36079a31e579aa17ac2e357a5569ab1527ab15b39aa96abca9a37a3902373a0378a99379aa069a4ba57d89d58a8a03693e2ace02c7de02148b8f78af23e69c3446ac34667d3408be22104881b78a892145a2b78d89578b8934585c2bcd002acd0039cd004bde012bcf0240459d83589ed3599ee57839a3579ec1237ba7899b7236a536789b6478a5201282c),
  (0x273b7bf2369bd1e32470, 0xa9779c30e3783a00459d857839a3579ec7899b701282c),
  (0xdf04e76f7f7a1236abe4de8f1d, 0x1968d2a17bd9178de90b37b9f90579d1237aa378ba6857839a3579ec368a5401282c7899b7),
  (0x1be0cdf5efef4246d4583cdeb3e6f4, 0x15339aa9678b4b6abca9a58ba2d4584be58991d9ab90c0587ee1455c50579d12373a0378a9969c34478daa4bcd002acd0039cd0040459d857839a3579ec57b4c75794d13459e189ca491237ba01282c7899b76789b6),
  (0xdf0678337d7bfbd091b516135a, 0x4755ab46779b199abd1409bc2558aba7a8ad46578a2585ad8b38ac470ade0135ac8b09ad74845a5b858a4bb379aa5ace02b79a1babcd002acd0039cd0040459d83589ed35a9ef679a5089ca4989ba4a6789b634d9e93459e101282c),
  (0x1be0cf066fafc246d, 0x5c52372e81457e037a4b245947a7ab15959a49d7ac498abca5658d8a858b8a39ab1c567a3ef4584be8df1e78bf21f79a99369a9915899a208992e8bd22f9acaa65694e65794d157a4cd457aa23589ed0459d8bcd002acd003bdf00abde012bcf0241237ba0149df3459e1679a5089aa4b567a4c01282c),
  (0x179dacedf06f7eaf757a91c011b35b, 0x55237a2e97ab1597ac49848b8f41377dfabca5658d8a804881c8bc2363793209ab1c567a3ef4584be8df1e778b96d79a99369a9915899a208992e8bd22f5694e63489e40139e06789b6679a503459e1478a5289aa4b567a4c),
  (0x37c139dbdfde855eaaf33798234d66f3b, 0x1db78da688df6cb78ba9758d4966789b634f9eb)
]
private def learned7 : Array (Nat × Nat) := #[
  (0x37c159d9cedefef4246c4580235e6e8b3, 0x51f79b1994ab8fe9bc23fabd1408af6dd8aba7a78a25804a8128ac8f248a56237930e79caa93584bf04881c58989e5794d15784d53783a02376c43575c334a9e6679a5089ba4a89ca4934f9eb6789b63489e489aa4b7899b73479e33459e1),
  (0x37c19e0cdf5f8516008d, 0xa93abca969ce02e69c3448de01979c30e78da688bd22a68d3ae3795af78b5ae68b5ab39a1c145b8b979b18423979d5bd4469be9a825978b5894be458aaaace02b79a1ba9acaa8acd0032897a29cd00424da114de023bcf0246bd6db36ba75bce029bde012bcd002bdf00a57a4cd5794d156c4d957c4c53783a02376c43575c3235aa76789b63459e1368a54679a5089ca4989ba4a7899b73479e3567a4c34f9eb34d9e9),
  (0x1be0cf066faf837bfbd091b15eaadb238094049c6f4, 0x15269a6b9abca9335a7082693e39ce02eade01369c3448de1f79ad18a78da688bd22a8be2219ab6b378b6b229a1c335b6d21297929bd9965bd4425ad4629ac99327968b79b31779c30e79a320acd0039cd0043783a02783a534e9ea6789b634f9eb7899b7),
  (0x17e127abce523317f, 0x9d62386480488f738b6f001282c34f9eb),
  (0x139dbf0df06f7e6f337a93d66b4f39, 0x9d523a60804a8fe3ab6f8abd1408aba7a78a2588ac6ed38a6552389fe38b64e78b2218beaad48b5514ab51f79a1baacf1029cf17279c74a01282c34f9eb89ca496789b63489e434a9e6679a5034d9e9),
  (0x1be0bced67673ad9dbf091b15b66f337a93d49ab35a, 0xa922389d6abe12f048a8b9be18479baaeade0139ad7489ae71779a1babdf00abde01278d7168de01d9cf17279c74a01282c679a5034d9e934e9ea89ca49),
  (0x1be0cf066fafc28b0, 0x8f60489d648b55223864927a2ee37a2e87aba6d7ac498abca5658d6cb8bc2369ab1c53584bf38b6ef78b96d79a9935899a28bd22f9acaaf8df1db78d7162693e38de01d27930f69c3099cf17279c74a379aac1265cb1275c7045aab3783a02376c456c4d94565ca3575c35794d157a4cd57c4c5bcd002acd0039cd0046cd00767c73d7cd006bdf00abde012bcf024235aa701282c3489e434f9eb6789b6679a50478a5289aa4b34e9ea89ca4934d9e97899b7567a4c467a453479e33459e1367a4d),
  (0xdf05e76b3b39d6cedf85af846c4589bd49aa473, 0x56d5793063574ce56c4d757a55635655e1357de7aba6d56a15d35947b79d71aabca5659a96008992e9de0179ab1c59ac1ba69d3ad6ab55079a56269ba8648b8f748a8f28bc2368be2218ac25878b64e78a6584898ee38b9fe38a9fd0489d636969d4595be47959236a3cf6ac34678d7168de01d9cf17279c74a3783a33489e40139e034e9ea89aa4b679a506789b689ca4901282c236a537899b734d9e93479e3367a4d),
  (0xbced676f837bf23622c6b3e47223a09415eb35b, 0x2ee27a6497ac94f7aba6d57a4ce8bc236abca5635756d38b6ef78b96d9ab1cc48997a8bd22f39a7536789b63489e434f9eb478a5289aa4b34d9e9),
  (0x37c179dacece75b3b7e123622c4deb59f27a91c84a0af5, 0x6c73564d635778156caaf79a1ba9acab2bdf00abde0123783a326979c23978a2897a224da114de023367a4d34a9e6679a5034d9e989ca49267a4e7899b7),
  (0xdf05e7673b7e137a93d48e535a, 0x2558ad722ade0139bc19938a6559ad74879baae79a1babdf00abde0123783a389ba4a34e9ea679a5034d9e97899b7),
  (0x37c179dacece75b3b7e123622c4deb59f27a91c9e78250, 0x30656c4d825665356a15d6ab6471257b625730a579ab326a3d01267b76ac34678d7168de01d9cf17279c74a3783a338a61738974f38b6ef8bd22fbdf00aabca569ab1cc39a7539acab423978a2897a224da114de023167a4f34d9e989ca4934f9eb89aa4b6789b67899b734e9ea679a50),
  (0xdf05e76b3b39d6cedf85af846c4589bd6b3e4f5, 0x7dd127ab579d71a9de01769d3ad69b64638b6ef08992e8bd22f9acab4238ab126979cbdf00a01282c34e9ea34f9eb89aa4b267a4e),
  (0x179daceb676f7ed7e23622c516ad5aacf91d04a247226a9c61e7935b, 0x8f604857048b5560356c657a4ce35756d57930656c4d635656c5693f256a15d6ab6477aba6d26a3d0abca5635947b1267dc9ab1cc59a96069a3ab48997a08992e39a7538bd22e8bc23a01282c3489e489aa4b34d9e9),
  (0x2b3e47226ac5ee6b157a, 0x72138a6548ac15569a15234e9ea),
  (0x179daceb676f837bf23622c4d666f58df89448e44d579bd5eeafeaf5, 0x8fb04a80a4ab52058a4bc79b1849bea9256c4d60356c63566c735778157839d78d7163783a378a2648ab98348a562679a5001282c367a4d34a9e67899b76789b63489e434e9ea),
  (0x6f82f3b59d6ce9c52fc37a1bcf91b11626b337abceab3e47412891c89aa718, 0x82004780e1254d804a8fb25665b4ab51f56919b79b19956c30625730a9bc24a579ab98ae96a78a264aef0e78ab983abe138abf12eabcab89ab77b48a56279a1ba9acab779d71a9de01769d3ad69b6468bc23a6bd6dbbdf00a6be6dc36ba75bde0124595be4795926ac34678d7168de01d9cf1723783a301282c478a5234a9e6679a5089ba4a6789b634b9e73489e434e9ea7899b789ca493479e334f9eb),
  (0x2f3b59d6ce9c52f837bfbd0de7c8d88b13599bd5e751bf12891c89ab37a4acbcdde7957b, 0x65b2564d856919b12582469b60756c30625730a03780c23a9d5579ab904a8fb3ab6f7abe13801282c34f9eb),
  (0x37c179dacece75b3b7e1bd0de7c8d88b137ad67c8e44d5, 0x9d523a16704a8fe3ab6f8abd1408aba7a78a39269a152abcabb79d71a9de0179ab77b69d35879a1ba278a1f4ab51e9ac22f78b2369bc6f58bd6ef8bc6ee39b61638baba38974f3584bf5899574585c278d7168de01d9cf1723783a323979412730f279ab66bd6db36ba75bde012bdf00a79c74a01282c34f9eb89ca4934e9ea34b9e7679a5034a9e689aa4b6789b689ba4a34d9e97899b7478a52),
  (0x2b3b39dbf0df06f7e6d536b9350126759, 0x55048b8f66ab1358bd22f26a3f59ac1bc69a56148a8f28ac25878aa7a8ab140abe6f9abd6f83489e489aa4b6789b689ca4934f9eb),
  (0x23833d8eb157a, 0x67b37a60b23a1677ab159),
  (0x1be0bced67673b7e136c9bd5a744d4, 0x51d69b1864ab8fb9bea8b04a80f79a1c59aba56abcabeade0156ad3ac6ab60a3ababd04881d0787e667aa160478211263e3bde0126bd6dbbdf00a4795922379f736969d36a3cf6ac34678d7168de01d9cf17279c74a3783a334a9e6679a50478a52267a4e01282c236a536789b67899b734e9ea89ca4934d9e9367a4d3479e334f9eb),
  (0x6f833c179dacece75b3acfabf091b11626f5, 0xabc238ab1269abface02c6ac34678d7168de01d69c3099cf1723783a379c74abcf0246bd6db36ba75bce029bde012bdf00a6789b634e9ea89ca49679a507899b734d9e934f9eb),
  (0x2f3ad7c26a91c8de46f678e2b5095f57b, 0x2559bc19b8ad35169b2fe38aa877ab3626ab3b636969c89ba4a236a53),
  (0x2f3b39d26a91c81226f656a12beaf4d58, 0x140abd8d68aba7a47a58b78a38b56a15d38aa877ab15967a68389ca49247a55367a4d),
  (0x1be0bced67673ad9dbdfb5f08d86b337a13548e4f3a, 0x1bb69a38f9ac22f78aa7a8bd8f68ab14048b550abd3cb6abac2abcac12563e06ad34e56956c36a3cf3564d66ac3464898ee56c34b78d8cc04881d0787e657869337a9f80479d73787a88de01d23730e9cf17236969c69c7a024da114de02389aa4b89ca493489e4236a536789b6478a5201282c679a5034d9e9),
  (0x5e76b3b39d6ce91b0daa6f25793ce5e6ef1c, 0x140abd8d68aba7a47a58a78a38f7ab2fe69a1bb69b19b56956c3564d69ac3609bc36156c34b37a9f84898ee04881d0787e60479d72373a089ca493479e33489e4478a5201282c7899b7),
  (0xdf05e76b3b39d6cedefef4246c3599b55e766f2, 0x2a17bd8e268d01947b5848de8cc78ba6878dac479a31f79b3154798d437b9f90479d75786932373a0368a54478a523479e301282c7899b7),
  (0x1be09cedefdaf84d53589bceb3ef1d, 0x100acf01f69a38a8ac25878aa7a8ab140abda7956917326b3b368b3ae9ac1f29cf01d68d0198de71657873126840569c7a024da114de0236789b689ca4989aa4b34e9ea34d9e9689a51),
  (0x4e748e4f3b258ab68d5ead5, 0x8201254d80478d425665b47959138974f01282c3479e389ca4934d9e9),
  (0x273ad9dbe0defc8d84d569d11c9e7647078e4dea6b4af2, 0x9d523a60704a8fe3ab6f8abd1408aba7a78a2588ac6ed38a6544ab51d69a1bb69b19b569ac7acf1029cfa843564d656c34b25739b36969c01282c34f9eb89ca496789b634a9e67899b7236a53),
  (0x179d9ceb674daa47227a3cee6b515969b2b555ae6af, 0x77759a1c09ab152259790abc983257ac748a55e3596c156c73034b9e73489e434d9e9)
]
private def learned8 : Array (Nat × Nat) := #[
  (0xdf066fafc37a16be11b09ab39f23913d1e766b1379bcdde7359f, 0x81a0356c00488f71291c335977748b55329a64b59a1c09ab152259645abca9359b19156c4d6356ac956a3ce25665b56919b69a65469ba8638b6f038a7218bc2368bd22a8be2218ab2648ac25878b77478a780578ac89bd6f639a1c139b1a39ac3609bc3616ac3468de1ec78dac6bcd002acd0036cd00738974fbdf00abde01236969c69c7a023978a2897a29cd00424da114de0232379f601282c34b9e73489e434f9eb34e9ea6789b634a9e634d9e989ca49236a53),
  (0x37c19e0cdf5f849aa472, 0xa6878b96d78d3608bd22f9ac02baceaca79b31779a3202379f6378ac53574d257994c79cac327968823978a2897a2bcf0246bd6db36ba75bce029bde012bdf00a3584bf5899574585c2379ac0457ab0235aa767c73d7cd0066cd007acd003bcd00236969c9ce02e69c7a024da114de0239cd004478a5289aa4b34d9e9236a53367a4d89ca4934f9eb),
  (0x237ef1d, 0x9d72373a00478cc37871634e9ea478a527899b701282c),
  (0x179dacedefdafc6d7acf9bc95a935b, 0x15dabca566ab38256a3f29ab1c778b96d69a3ab8bd22f478a5289aa4b),
  (0x179dacece75b3b7e1bdfb5f88d86b336abc72b3e6f2, 0x2418af8c49be18478a38f79bac469a1bb79a1ba9acacd5693a13564d656c34b0479d75786932373a036a3cf6ac34689ba4a478a52679a507899b701282c236a536789b6),
  (0x1be0cf066fafc24d5, 0x4d656ca8fade01535656c9de017abc1526ad3ac56919b69d3ad9ab5536ab55069a56169ba8648b8f748a8f239a1c19ac3379bc3398bc2368bd22a8be2218ac25823968979b31779a32078e61d78b64e78a6582379f6378aceace02c36a3cf6ac34678dacc8de01a4898ee38ea0138da0038b9fe38a9fd0489d6238acb9ce02e69c7a036969c24da114de023bcf0246bd6dbbdf00a6be6dc36ba75bce029bde0123584bf5899574585c2379ac0457ab0235aa767c73d7cd0066cd0079cd004acd003bcd0023489e46789b6236a5389ca4901282c367a4d34d9e9478a5234f9eb),
  (0x179d9ceb676fc24d479c9ac55b6f1c, 0x8f704881d0787e78be22148b54f0478210577f178b77469b19c1263e33693e257834b9bc36169c3446789b63489e401282c267a4e34b9e7236a53),
  (0xdf05e7673ad9dbf091b09a8f1a79c9ac5a6ead5, 0x17469c3689cf01d5787318deacc78dad056c4d635677f89ca4934d9e934a9e6),
  (0xdf04e76f837a1379ab519f0f1d, 0x29b69c1737bd6e89cf01d37b6778deacc78ba6834f9eb89ca49),
  (0x37c179dacece75b3b7e1bd091b09a86f378d3ce4d62d37, 0xabe3ababdabc8fb04881d0787e604a8104ab51d04782147a58a69b19c1263e33693e236a3cf9bc36169c3446ac34678dad267b77067aa653564e3569ad1bdf00abde0122379f6478a5234a9e601282c267a4e3479e3236a536789b634b9e7567a4c),
  (0x1be0bced67673ad9d8cfdf86f4246c4589bd09a86f3, 0xa6878b96d78d3608bd22f9ac1bc69aad33574d257994c79b31779c30e79a32078c7152379f6bde012478a5289aa4b34e9ea),
  (0x37c17bfbd08244df0f1d, 0x2a17bd8e268d01947b5848deacc78ba68368a54478a52),
  (0xdf067833819be, 0xace3693e2ace02c69c3446ac34678dad537b9f90479d72373a0378ad4269acf379ac03584bf5899574585c2457ab0235aa76be6dc36ba75bce029bcf024bde012befa9f8ce03067c73d68c7406cd0077cd0068cd0059cd004acd003bcd002236a536789b601282c7899b789ca49478a5234f9eb34d9e9367a4d368a54),
  (0x33819bfbf0de748e2f18, 0x5023c5e33cd33123b9cd78e8ce08b93d8ef1d58bc2368bf21a3bc72d0479d73789f601282c478a526789b634e9ea),
  (0x33819bfbf0de75f3a471, 0x503cd29623c5787be8e4147a3747b58478bad747c8e537b9f90479d71237ba478a5201282c),
  (0xce066fefc319d7ce9bcde32091, 0x900abe13204a80b8aba7a78a2588ac227acd03e9ac36469a3f336957547c8e503782678c96f4ab51e69c0419cd2268be96e6789b6236a533479e30349dc89ca49478a5234a9e6),
  (0x33819bfbf0de75e38f19, 0x9d523a16704a9003ab6f9abe1328aba7a78a2588ac227acd03e9ac36469a3f4126821047ad926963569c041abc98d2389fe9cd2264ab51e38b64e8be96e38c72478c96f3783a0237ad87cd04b67c3f968c3f768d3418cd04a8df1db01282c34f9eb6789b6267a4e89ca4934a9e6478a527899b734e9ea),
  (0x19c0cdfdf86f3af1c, 0x3eacd33e9ac3647ac2e869a3f426966437a55212655469c0417ab15926b7839cd33babc9c426c04c79c30e8ab26467a3ff6cd32e37955178a71368a70d148a3e78e6e148b9898ae24d8ef1d58bc2368bf21a78bada48e5262bc5e23cd05023c6623783a0237ad837c7207cd04b67c3f978c96f68c3f78cd04a68d3418df1db3bc72d79b1999bca5d6789b63489e434e9ea368a5434f9eb7899b7478a52679a50),
  (0xdf067833817e1, 0x4b7cd72067c5e437c66a23b9d33783a004b9052379f94bc4ff37b2b468c04478c0437bc9758cd1f847b5848deacc78ba6878dadb3bc72dbcd03dbcf024bdf00acdead634e9ea267a4e01282c7899b734b9e7368a54478a52),
  (0x66fef3acfb, 0x9d304b90523b5e44bc4fe3bc72d01282c267a4e34b9e7367a4d34e9ea),
  (0x17e069dadeaaf477e6a0d5fd16ead5, 0x9d823544c0458ae35b5d55ab1635be07a01282c),
  (0x19c0cdfdf822fc479, 0x9d70478d7237abe7ab15967aa65569ade45a5b63ab5d668a156abe1328aba7a47a58f78a2588ac227acd03e69f3dc8cd0449ac50536950068c4ff4bc9053bea0a04b9d369c0419cd2265bc96645b5ababc98d4ab51cbcd03b8bc76368b07039a1aa239a0339b61638b0719af07301282c3459e1368a54478a526789b6236a5334b9e789aa4b89ba4a34c9e834a9e689ca49),
  (0x7ad23deafef59, 0x9d72372e80478d737a71b01282c34e9ea),
  (0x33819bf8bf55e9a6f19d, 0x6b72359d835a7060458ae5ab163569a6567a1597abae045a5b668a156abe1328aba7a47a58f7ac25778a2588ac227acd03e9ac36478c96f69c0419cd226267a4e01282c34e9ea3459e1368a54478a526789b689ca49),
  (0xce066fefc0f19, 0x9f92373a037b2b437866a68c04478c0438cdae169a1a82695e623badf37c7207cd04b67cadd7bc9753bc72dabc98dbcd03b69c0414ab51c8bc7639cd2269af07368b0708bea8347b5847899b7368a5434e9ea34a9e634c9e889ca4989aa4b478a52),
  (0x19bf14d23eda3a471, 0x8e57cd28b0479d737c7ae368a5401282c1237ba),
  (0x19bf4adcdf4122f17, 0x901acd11b04a80e8ac8c189ba4a478a52),
  (0xcdfa2ed9f6b9d, 0x9d82356a60458bc35c70b01282c267a4e34e9ea),
  (0xcdfa56d9f759d, 0x9d523a5fb04a9013ac72c01282c267a4e34e9ea),
  (0x1be0ce066fe2f719c, 0x1e8ab264abf12a78a76769a7648ac03f9ac03eacdae63693dc69f04e5694e32359f135c04d5cdae535675667c04b7cd72037c66a3783a0237ae39ab76f68d01939a1aa8deacc239a04abc03978d1db39c6114ac51445c59f47c57abcd2188df04a9af04638c04568c04478c04314ca434cd04f6789b634c9e8236a53567a4c34e9ea7899b789ca4934a9e6368a543459e1478a5289aa4b),
  (0x1e30f1a6adab548d86f2, 0x37c56a4de6ab3d8578a8e3563a136a36d236a537899b7),
  (0x19c0cdfc5ee33b35b23611c15e779d, 0x7023574d278e33b5794a89cd04179c30e79a32058c95d69c19d3795514584ae69b54f79b19958b9b248b9899bca5d3693f369a36478c96f34e9ea3489e43459e1679a50236a53478a526789b6)
]
private def learned9 : Array (Nat × Nat) := #[
  (0x19bf7ceb56c9acd58, 0x8e504782147c5761263d936a3d801282c267a4e3479e3236a53),
  (0x670337ef188ced6715aa46c, 0x4de35656c56a37c48955949b1a2578ae948b9899bca5dbcd039abc3666abaea26a6652379f6378ae88bc23637c7207cd04b67c36378c96f9ac03e6ac0403489e43499e56789b634e9ea478a52),
  (0x670337f17f8bdbc6ab3846d, 0x32079a4b52375c55794d145789678e1ce8ef8a9145a3037955158e47f79b1993cd05048b9899bca5d58b8a223c60fbcd0394584be2399cf9ab1caabc3665899a908993639c7296ab3d89cd04136a5a169c5a045c8bc57839a5cd04d3589ed3579ec0459d835c7ad14ca434cd04f6ac0403693f369a3649ac03e1237ba3459e16789b63489e4679a5001282c89ca4934e9ea236a537899b734c9e8),
  (0x19bf8bd9b555a979d, 0x54f69b19b48b9899bca5d3489e4),
  (0x19c0cdfbc6233b59c, 0x9f623766537836d26aaea36a3d86ab366abc039bcdaed569aeb235aec3693f369a3646ac0409ac03e8be2218bc23637c7207cd04b67c36378c96f236a536789b634e9ea478a52),
  (0x33819bf78d1b55e2e471, 0x419cd24c69c36c8ae8c33789f60479d789ca49478a5201282c),
  (0x33819bf78d5675a70ad4, 0x24c9cd0428ae71359c6633783a0237aef78a2588ac986259478125a1248a56159b3e92563e769a1bb37c7207cd04b67c3639aca593693ea89ca4934e9ea7899b76789b6567a4c3489e4236a53),
  (0x19bf8ced6748d937b56a91c1afb39d, 0x7023574d278e33b5794a979c30e79b31737956257834a48a98658c95d56b4db8ac2584584be35656c78a7135899a94899808ae24c78dacc8de1f879a1ba9aca593783a034e9ea3489e46789b63459e189ca497899b7679a50),
  (0x670337f19dace91b2f38470, 0x8211263eb0478e526966447c57569c0419cdaf16bd08a26b66637c7207cd04b67c3636bc03cbdf03d3693ea569af069b3659bc03a78c96f01282c267a4e3479e3478a526789b6236a5334e9ea),
  (0x33819bf78c46748d979c, 0x36a56b4db578a8e3563a13789f6237af2569af069b3659bc03a6bc03c78c96facdaee7899b76789b6478a52),
  (0x22bef17, 0x9d72373a00478c337871334e9ea478a527899b701282c),
  (0xcdfc5eeaf779d, 0xaf478a2648ab9c48ae24d6789b6),
  (0x19c0cdfbc6233b79c, 0x30e79c4962375c55794d145789678e1ce8ef8a9145a3058e47f3794bb3cd05058a89f58d8a823c60f8ab2644584be2399cf78aaf45899a90899368ae24c39c7299cd04169c5a045c8bc57839a5cd04d3693ea3589ed3579ec0459d835c7ad69b365235af39bc03a14ca434cd04f78c96f8df1db78dacc8de1f879a1ba9aca59acdaee1237ba3459e16789b601282c89ca4934e9ea7899b7236a53679a50478a5234c9e8),
  (0x66fe38359d4599bd8f3a46d, 0x2e87ac4982375c557a4cd45789678e1ce8ef8a9145a3058e47f57839a58d8a83589ed3579ec0459d81237ba3459e16789b67899b701282c),
  (0x6f833c19c0, 0x4ce35770257a99a78e33e7ac2e82379f637869357838a5694e33584af235af769a1529ab55335655e39a1c13cd05037a55248a55b2399cf23c5e356a15d7aba6d4ab1660897d123b9cd4584ae78aaf46ab550abcaf508b93d58b9b28ae24d48b9893bc72dbcdaf636a3cf6ac3469aca59acdaee8df1db78dacc8de1f88cdae78bc23678bae2befadccdead66789b6236a533459e189ba4a34a9e601282c3489e434e9ea),
  (0x33c071a78d2be55ea47279dbdec49cb5e, 0x3eb69b3652696359bc02669c02ebce4589ce4576789b6),
  (0x33c071a2385e715ea47279dac6849cd38, 0x7193793179ce02e79b4a969c6359bc0cb2693eb34e9ea),
  (0xce0c6763c0ad55afb4f6b3e6b7, 0x25878aaf48ac1d28ae0e5acd123aef6d05ac7076789b634f9eb34e9ea),
  (0x19e0ce0c674e34f1a78c11b08e11e03582c7c8e4b1a, 0x1d28ac25bacd11d5ac46867a6b735aafb7ac71c37a2fa7ab4aaace02babc0c69ac3649ab37969a3f469d3df26964669bafa5aeaf91266c5135a243584a138b64257b4c857a4ce5794d279c17a9cd1d07bc0d3bcd1d48bc23667b3775694e33566c7267a4e34e9ea6789b6367a4d679a5089ca49),
  (0xdf0678233af182361bce3c0ad55afac5c49c4d4, 0x5b745a96378a264abd1415ab4728ab9ab35aafbbce026bde00cace02babc0c69bc3659bd3439ac3649ab37969b3eb69a3f469d3df78c96f78dacc8de1f8cde0088bd22abcd1d48bc236cdfaf83459e16789b6478a52),
  (0xdf0678233af1823611c15e6f1f, 0x5b778a25845a9648ac1d2acd1169ac726ace02c6ac6a739a1cc26a3d969a6b99ab3766ab36679a32035a6acabc0253797195ac46fbce9a69ce02e9bc0cb69c63569b6b0269afd1267f135b6435894bf58a4b90577ee35c63e5ae45b3586ca05892258cafc239a065694e379c17a238a0139e60c3566c7bcd1d49cd1d038e61d58e4803577028ef6e18cf1ff78c96f38b6428bc23638c724cde008cdfaf83783a03459e16789b634e9ea89ba4a01282c267a4e34f9eb679a5089ea47367a4d89ca497899b7478a52),
  (0x670737e46c379c7856b759d, 0x9b058a4b98ac2583586cc78a5b758e48a45a9646789b634f9eb3459e1),
  (0x33c19c138d3c6a2f646c12713566b66b2, 0x366abc0256ab3d9bce9a626a6369bc0cb6ac02c69b646ace9a3bcd9b32386c25894bf58b4af38b6426789b689ba4a89aa4b),
  (0x19bf8ce8939ab6d58, 0x9d60488f823863648c53c26a3d936a3d838c72401282c3489e4236a5334e9ea),
  (0x11b1e3cad56acde7cd6337b, 0x31457956d56a4de35656c79b33948997e3489e489ba4a),
  (0x19f046c2383c789aab1e56ab566f3f79c, 0xcb69b66e9bcb023574c857b48537b71e7bc0d334e9ea),
  (0x1be0cf04675e3046c2383c789ab35b58d2c795aad59, 0x54e3574d257b29f5794a856a4de7bd71f79a3206ad3c835656c37b2b337955136a55048955949b1a279b1997bc33f48b9899bca5dbcdb03bde00bbce025abd345abc36678c96f78dacc8de1f8cde008cdfaf88bc23667b3773489e434e9ea236a533499e5679a506789b6478a52),
  (0x67833839bf8cec5ec8d847078f09396b2b5b9adbd6d63cd58, 0x55179b19948b9899bc16abcd0c89ef6e2abc30c79e30357956d79c7193574ce37932057a48348997b79a3379ce02eace02c69c3d36acb013489e4679a5034f9eb34e9ea89aa4b),
  (0x37c19e08cebc608d847078f09389aa6b6, 0x66d37b71e56b0d87bc0d36bc32c2564e5bcdaedbce025569b04abc3666abb0558e6cc58c703358b007ac11d9ac116acdaff69a6b95ac4685ab47267a6b78ce20e38c72478c96fcde008cdfaf88bc23667b3773783a08ef1ce36969c34e9ea6789b634f9eb267a4e236a537899b7478a52),
  (0x37c19e08ceb5648d8f1826acd6cdf0b1a78f2c795b2470, 0x3e725666d569b0469b66e),
  (0x19e08ceb5648d8f1826acd6cdf0b1a78f6f8163cad9, 0x4de56a37c35637f578a8e3789f6237b07),
  (0x6f833c119dbcfb5648d979c26acd6cd66f1e, 0xb0856b0d858e6cc6bc32c8ef1ce37b71e7bc0d367b37778b96d8bd0cdbde0a758c7038ce20ecde008cdfaf834f9eb6789b634e9ea478a52)
]
private def learned10 : Array (Nat × Nat) := #[
  (0x5e7de30f7b258ab58d5ead9, 0x4e012582025666d0478e02379f647b57b37837f37b71e01282c3479e334e9ea),
  (0x1e3f1e1, 0x9d72373a00478ce3786e134f9eb478a527899b701282c),
  (0x1ab246cbcfde73382471, 0xb0b8ef1d078e32c9cd17b6bc0d869c36c5693a156bb0a78c8ca3693f33564de8ce20c69a37956a37c8bc0cf9ab0c678b58458b57c3584bfabc40747b8e058939967e65c7bc0d45786925793a225779e3576c437e9fc37b9f93789f60479d789ca496789b67899b7478a52236a533479e3367a4d01282c),
  (0xcf035648d979fbce0245e3ef18, 0x17b69c53b56956c3693f33564de69a37956a3499ab0c6578afe48c8f86ad3c8abc3668cd20f36a55048955a78dacc78c8ca48b8f68de1f78ce20d8bd22a8be221bde08e237b0c04881d0787e69cd1d08efb0bcdfaf8def036cde0583489e4236a536789b689ba4a478a5289ca49),
  (0x6781ab246cbcfde70122f19, 0x4519ac02b5bc70969a0e9ace20a5694e335b6afadf0338ad24f8ac25a78aa7a68a7788ab0c768c030268403abc3c28ce8ca126a173567706bc71178c20f67b0d336b6969ad0d168b0ce8cd0cd7bc8e038b64e8bc96c8bda6947b5843783a0237b0ccdfaf8def036cde05834e9ea6789b634b9e7368a54689a51478a52267a4e567a4c89aa4b7899b7),
  (0x33c0d592365e7ef38091, 0xb061265542693ec148a3e69b57f48e5253693f33bc0e035a57d69a37923b66c5ab0c99ab0c68cd20f26b0d947b8e037b71eabc33c78c8ca6bc32c8ef1ce7bc0d37ab2f448b8f68ce20d78eb0d67b3778bd22a8be22178bb0e04881d0787e6bde08e237b0ccdfaf8def036cde0583479e33489e4236a536789b634e9ea478a52),
  (0x33c0d592365e7ef38f1e, 0xb00358b092693f49ac11669a37978b96d8bc0d28bd0cd38c7248cd20f9ab0c6acd0c578c6dfabc407abd4088cf02f67e3288ef1cebde08e3783a0237b0ccdfaf8def036cde058126821047b0f6789b6478a5234e9ea34f9eb267a4e01282c7899b7),
  (0x33c0d592365e7ef38f18, 0x17b56965b69c6352564e02693f412582069a37956a37c25739b9ab0c6578afe38c724abc3668cd20f38964f78c71538b7238ce20d8bd22a8be221bde08e126821047b0f9cd1d08efb0b238a0138e61d78eb103783a0237b0ccdfaf8def036cde05801282c6789b67899b734e9ea89ba4a89ca49267a4e),
  (0x19e06ac91b2f3f79c, 0xe969a779adf03336916b8ad24f69d0dd78aa7a5694e38ab0c79ab0c69df032356770abc3c25bc7098ce71567b0d36bc71135b6af78c20f7bc71e36b6969ad0d168b0ce8cd0cd37b67738b64e8bc96c8bda6978bb11268403126821047b0f3783a0237b0ccdfaf8def036cde05834b9e76789b689da48567a4c34e9ea368a5489aa4b478a52689a5101282c267a4e7899b7),
  (0x33c179d78de6fc9a66f3, 0x5e523b9d368c03004b9058ce7154bc5023bc72d01282c34e9ea34b9e7),
  (0xcf03c6def4471, 0x3068c2b48ce8ca37b9f90479d7368a54478a5201282c),
  (0x33c179d47cb4d9e379bf, 0x1a82694059af031268b138ce7153783a0237b147bc975689a5189aa4b34e9ea7899b7),
  (0x19e08cf1be5ef4d5969b8246f7ccf8, 0x7fabd8d68aba7a47a58f78a2588ac20abdf6e8ace02b7bd09d9ac2aa7ab2f4478a526789b634f9eb),
  (0x379b566f7cf17, 0x74336a69aabd09037a6858aba7a34d9e9367a4d),
  (0x5e7da32d37269cd6cd5c46c, 0x4515bc7095694e335b6af34e9ea),
  (0x179f45c8a68ef646d, 0x8b75bc44b0459d835c7ad01282c1237ba),
  (0x33c06f34bdc679e3ef7a68ca2e5ab357a69b934c133be1, 0x770356b1867b2aa235b199ac02bace20b8ae24778ab173bc5e523ba093bd0a5bde9084bd4fc14c7ac4cd06bbcd05314da44cde03668c0304de4e8bce02734b9e7567a4c6789b634c9e834d9e9),
  (0x68dde7d17246d, 0x44e5bc8b735b9f00459d8368a5401282c),
  (0x6781e366f37bd3565a6e4d3, 0x770356b1867b2aa9ac02bace20b8ae24778ab17bde6ff3bd5e13bc5e523b9d304bb1adef005cdeb134bc5028cd74778e1ce8ef02f8cf6df68b2378bc2bdabc3c26bc71136b69537b2b7bcdb12235b1b45b5ae78b2a968c0308ce715bce02734b9e7567a4c6789b634f9eb01282c34e9ea3459e1367a4d34d9e9),
  (0x33c0f1b379bde9ab2d37, 0xaf8def908cdf906bdeb1604b80367ba17047821126403268b1c37b2b74bd4fcbcdb12235b1b45b5ae78b2a968c0308ce715bce0274bc502478a52267a4e01282c689a5134b9e734e9ea3459e1),
  (0x19e078d9bcdef4d59, 0x2aaef0e2acf3c59ae0636ac3cc6af1a9cdeb1569ab1dbcdb128cd7479af03169c3e447b2b2235b1b45b5ae78b2a9bce02768c0308ce71589aa4b34e9ea3459e13479e389ca4934d9e9),
  (0x69dbd616b157a, 0xa6556916367a159),
  (0x179d4acb4649a757b, 0x9d523a60604a8fb3ab75501282c34d9e9),
  (0x1ef46f85bd1ab9a7646c, 0x2af57b6745694e335b44c),
  (0xde57a1bcfabc95aad3a6ad45ede30f1d, 0x152abc1f569a38a8ab26478a8c28ad0f5ade27a9ab3867ad2d839a1c139b1a32395939ac1f24798d3ace02c9ce02e9bd09579b199cef1e5bde1f79bc1f37de8e8defa688df8cd8deacc147a3947d5730479d737a9f82373a08be22969b3813693e26789b6478a5289ca491237ba89aa4b679a5089ba4a236a537899b701282c),
  (0xf9bcec5edab0f1ccf04d64e6d35a, 0xaf8cdf93edef94008b7d0bde09209b7c10899cfabd35f79b31b2391c179a1ba8bd23401282c679a50),
  (0x1bcaf3b17bacfcd6c8ed9c1, 0x32f3ac12678eb0bacda5a8ef1d4),
  (0xde40f9bceb56a2f691878e34db3c157a, 0x7cc47931f79b18b79a3609bda5f08b940acd040defaf8cdfb24bde092abd3553ab16723a6182399cf08992f9acb2339a5539ab1520479d72373a08bd2346ab38278b96b36a3cface02c3479e3679a5001282c89aa4b3489e4236a53478a527899b7),
  (0xf7a379356a2f6d3878e4565a6d9e0, 0x1a39bc2bf39b35479c30d2399cf9bd0954797d70897dabde9c779a1c5defaf808a938abd1519aba56cdf9c5abcb2507b7e347b2b2bcd0d448b8f504881d0787e60479d7bce0bd37b9f92373a03479e301282c89aa4b679a507899b7478a52),
  (0x1ef46f25792b55ab517b69c3c71ab8f16, 0x9c9cde05ddef015acd360ade2979ac1c19ad1b779a31f39a5532399cf4797cc9ab1520897d17be8e479b199abc9c608b93fbef07c9bca5ecefb2669a38a8ab26447b2b2bcd0d4bcf0b048b8f504881d0787e60479d7bce0bd37b9f92373a03479e33489e401282c89ba4a679a506789b67899b7478a52),
  (0xf7a3792bc95aeadb56ab4e9ab517b, 0x5932391a347951039b50d9bd0954ad904bde245def00779b199cde24d9bc255ade0f604a80e8af8c48aeaf48ad35c147a3678ab276cd34b6ad34978db2269b38178b96b8bd2340479d7bcd0d4bcf0b0bce0bd37b9f92373a03693e21237ba34a9e6679a5089ba4a478a52236a537899b701282c),
  (0x246f3af19df0d5e9ab4475, 0x945cde05d0bc7bdacd22f9ac1ba79a8cf9ab15347959339aa020899cf147a378bda6989aa4b679a501237ba01282c478a52)
]
private def learned11 : Array (Nat × Nat) := #[
  (0x238c5e916646d, 0x5c5145a2d45789358b23857839a3589ed3579ec0459d878b2361237ba7899b701282c6789b6),
  (0xde5180357ef85ab8f16, 0xf9ade21e56a38c8ad24f6789b6),
  (0x23e48e26af7acd5eb7c2f17, 0x2a168d1ed7bd8e256877ebde08f8de12c68a1569ab26eabd8d6abf8d88aba7a47a58f0479d737b9f9368a5434a9e689aa4b478a5201282c),
  (0x3795e766b46afdf0bc59ef9180, 0x20f78c7bb8cd2200bc945cde05aacd29c6ac3cf36a2a36adb2b0479d767b67537b9f92373a06789b6478a52236a53367a4d7899b701282c),
  (0x1bcaf3b35a357ef85e2cf7c, 0x5aacd3466ac3cfcde9c978d29936a3828bc23678b8c88bfb2d6ab146abd9c7bde09d0479d767b67537b9f92373a08ab26456a38c6789b6236a53478a52367a4d7899b701282c),
  (0x8f93795e7cdb2d379ad1abe2b2ad6bdf5f01afcf18, 0x3cf6ac32a36a743ace02b6ab15dcef1e5abc1f58df8cd8deacc78e29178d34f7be8e46bd089bef079abd08f56b37f9ab3798bc2360479d72373a0236a536789b634d9e9478a5201282c7899b7),
  (0x23e4de579d68d5e7cdb2d379ad1abf7c2f16, 0x2bcef087ace09b8bda6978bb2f8ce20078c8c96be2778cd0617de8e8cde0a647d574bdf8e3bde92a7bdb2e56a38c8ab2648ac25837d9fb07b7e30479d72373a06789b6478a5201282c7899b7),
  (0x47c8244dec6fc36c9abcd67be147bc5622b8f7d, 0xebadf8dd8be2217ad2d778ba696bd089bef0798bd09856b2fb58b2fc6be2777ab8d67de8e8abd09047d574bdf8e3bde92a07b7e36789b6),
  (0x23e4de579d68d5e7cdb2d379ad1abcd67be1, 0xb2c7ab142abc151abd9430ab7c078b22a8bd245bde09d7bdb318af8c48ad8c28aba7a47a58f78ab300479d737d9fb67a68337a9f867b67537b9f92373a0478a526789b6367a4d7899b701282c),
  (0x48b3daf3ad1a69d9abf7c0f17, 0x2118cd13256877eabe8d768a1567ab159abc9420ab7c078b2368bc24dcde0049cd2ca7ad8dcade0148aeaf48ad8c28aba7a47a58f34a9e6478a526789b6),
  (0x8f937c5e75a3409169db4de6b46afdf0456d5acf19, 0x768cd211bef8e45686727be29268b2226ad3c836a5016ac11fcdf03eacd2274bc905ade013cde0049ad29a9cd29b7bd8e2bde00d8bea838bda6967b67504b804236a5334b9e7367a4d),
  (0x7bd1be1a7646c, 0x1d4cdf03e8efb0bacd29c78e32b6ac3cf6ad3c836a3826ab15dabcaf57bd8e2ade013cde004bde00f9ad3429cd3446bd34f78da688bc23678bb3456a38c8ac25878ab33defb323584bf356b215892b15bc2ac57b67357c6683576c447b2b237c2b8bcd0d4bcf0b068c2b4bce0bd0479d73789f636b3bd6bc2ab67a68337a9f82372b39ac2aa69a3f33692b567b6756789b6236a5389ca49367a4d01282c368a543479e3),
  (0xb179c82355f2118, 0x4d14577cb5797ce3459e1),
  (0x46d57c91c6f3b9bf, 0xa7a78a24f8ab13e8ad43568a5b6ade013def9455bea3545aa31abd9117ab1595ab1659ad4450bc7bc1455c557a4cdabc9425894be58a4b84578930ab7c0458b2a78b2368bc93d5bd8b908bb3645b44a79b1995bc9279bca5dbde0a60459d80479d70587ee57839a3579ec05b7e90579d167a68337a9f86789b63459e1368a5489ca4989aa4b1237ba478a52679a50367a4d01282c7899b7),
  (0x35b0a362b157c, 0x5b645aa3168a13e5ab1493459e1368a54),
  (0x23691c633b17a, 0x9768b2fdbde9437ab911abdb388aba7a78a2588ac91fdefaf8acd03e9ac91acef924cdf9231455c557a4cd5894be58a4b858c4a04578930ab7c08bda69458b2a78b2360459d835a9ef37a9f80587ee0579d157839a3579ec8ce20078c8c90479d7368a546789b689aa4b1237ba3459e1478a5201282c7899b7),
  (0x47c91b48e379dbcfbe762f68b0, 0x4764597e059b49e0899319bc19979b4959bd08169b5ac3693f345ba3469a379bdf8e35bd0a29ab08f7bd09ebde940defaf8cef93fabd49708b7cf7ab159abca9a78d49358da2fcdf9181455c55794d157a4cd57c4c535b9f00479d737b9f967a68337a9f88bd23478b96b4584ae58b9200587ee0579d157839a3579ec3459e10149df89ba4a679a50236a536789b61237ba7899b701282c478a52367a4d),
  (0x3de88da471, 0x940defaf8bde09dcdf93ecef93f7bd89b08b7cb457b3a8bd2348bcb398cd0617cd068cdeb37bce0bd68c2b4bcd0d467b67537c9fa37b9f947b2b20459d857b2ad3579ec368a54367a4d01282c3479e3),
  (0x3de88da8b1, 0xaa7cef93fcde93ddef940bce0bcbcd0d3bef078bde09d67b3778bc2368bd22a7be89c7bd89b08b7cb78b8930459d857839a57b2ad3579ec6789b67899b701282c),
  (0x37c19be, 0xaf8cdf008cef009),
  (0x1ef446dcdfe78338317b, 0x28a37c47e7cd48758e8a94584ae8ef1d458b9b37ce035bcd0d367c36367b37778c2bd78b96c0459d83589ed237b3b57c4c5457b3cbce0273459e16789b6478a5201282c),
  (0x7bd11b77c19e0, 0x28a7cd43437c4325be8bbbef0767ce0358cd20f67c44d78c44f5bc8b745b5ae8bea8378b2368bcb3ecdfaf8bce0270459d835b9f03783a0237b3b57c4c5457b3ccdeb3d6789b6367a4d3459e17899b701282c),
  (0x2348e0af757aef833c317e45cad656f979f, 0x53f7ac11d37a2d348c8f8acd2277ad43304881c8ac25867a3ffade0134584a078aa7a68a7789ad44158c4368ab13279a3208cd20fabe43737950378c5025be8bb4bc907bef07b3783a004b80279c17a9cd226cdeb3d3489e46789b63459e134b9e7368a54679a5089ca497899b7),
  (0xf7a236ef82f7f17a, 0x8acabc0b445a5b78aba7a78a24f8ad0bbade0139ad0d679a1acbcd0c39ae0b9bceb405bd8b95ab47445b5ae8bea8378b2360459d835a9ef3783a0237b3b57a4cd5794d1457b3ccefb3f3459e16789b6679a5089aa4b7899b701282c),
  (0x7bd11b77c17bf, 0x2d37ad48437a552ade0137ab1599ad49479a32067a3ff58e8a958d8a737955168a70d4584ae79b199abcaf548b9898ae24d58b9b39bca5d8ef1d78de019bcd0d38cf1fa68d3ae67b3fc78c2bd68b7638bcb416bd7120459d836b69537b2b3237b3b57a4cd5794d1457b3ccdf051cefb3fcdeb3d3489e46789b634e9ea368a543459e1679a5034c9e8367a4d01282c),
  (0x3de88dbbe0, 0xd7bcd0117bd00ebdeb42cdf051cefb3fcdeb3d),
  (0x7bd11b6f7d79c, 0x42878d1ec5cd9288de09605c7e88be09f45b5aa78b3775bc0dccde0567bd0d767b0d30459d835b9f035c9f13783a0237b3bdefb436789b63459e1367a4d7899b701282c),
  (0x234d706f3cf0adf6f3acf9, 0x20078c44f8ce0875bc8b6bdf8ba8bda6945b5aa78b3776789b63459e1367a4d),
  (0x7bd11b73c37be, 0x44f78c2005bc8b68ce08745b5ae8bda6978b2368bc1e58df6e078d1ec8de41d5de8bf45d59758d48fbdf6e87bd09dbce0bc67bb45bcdb445bd0a20459d83589ed35b9f03783a037b2b3237b3bdefb436789b63459e134f9eb7899b701282c),
  (0x8d35b1ae0d8047057babd77c39e1bdfde759f4f19, 0x8afabf12b45a5b78aba7a78a2588ac21dace1117ce2807ac44337c43dacd05a7cd0679ac452cde22079a3208cd20f8ce20037945078c44f79c1775bc8b65bd8b99ce21b5ab47445b5ae8bf69e3783a03459e16789b6679a5089ca497899b7),
  (0x11a6b22382bdd5ebbe1cf0defef3af18, 0x2e837a5527ac4987ab159acd05aabc9c69ac4a88ab26467a3ff79a32058d8a758c8a478a6dd68a6d83794b14584aecde9c98af24548b98b8cd21958b9b48de1f78bc2368bd22a8be2213783a079b18b9bda5fbce0c33489e46789b634f9eb368a543459e1679a507899b7),
  (0x23691c15eeaf5df0e786f7f79d, 0x3f968cb1b67cb4745b5ae78bb48bce0c30459d83589ed35a9ef35b9f035f9f43783a06789b63459e17899b701282c)
]
private def learned12 : Array (Nat × Nat) := #[
  (0x3de88db9e1, 0x1ec8de0ae78d43abcf8b85bd8b98bc6ad45b5aa78b3775bc0dc67b0d3bcdb49bdeb460459d835b9f035c9f13783a0237b3b57a4cd5794d1457b3cdefb436789b63459e1367a4d7899b701282c),
  (0xdf0c601eb8f16, 0xf7ade21e67a3898ad24f6789b6),
  (0x469ad8d706c02382bdd5ebbe1cdf5e76f7ef19, 0x8afabf12c45a5b78aba7a78ab4b7ad43c37a2e87ac443acd05a9ac45279a3208de1ec37943b78d43a79d16c5bc8b65bd8b99de21c5ab47445b5ae8bf69e3783a03459e16789b6679a5089da487899b7),
  (0x8d3591ad8d706c02382bdd5ebbe1cdf6702f3b7bf, 0x2e837a5527ac4987ab142acd05aabd9c79ac4a88ab26467a3ff79a32058d8a758c8a478a6dd68a6d83794b14584ae8af24548b98b58b9b48cd0498de1f78bd22a8be22178bb4c79b18b9bda5fbef07d3783a03489e46789b634f9eb368a543459e1679a507899b7),
  (0x11a6b235b1af08e06f957babd77c39e0bcfde76f7cf18, 0x4187ac2e8ace02b37a5529ac4a87ab13379a320abe1e248b8f53794b18ab26467a3ff58c8a404881c79b1998df6e078a74568a73e4584ae9bc1f378d1ec8ad0f6bef07858b41c8de41dade41f7be4115de8bf45d5975ad45f58d48f7bd09d8cd21967b3778bc2368bd22a3783a03489e46789b6679a5034f9eb34d9e9368a543459e189ba4a7899b7),
  (0x1ef446d, 0x8adabd09045a5b78aba7a78a2588ac09bace02b9ac45279a1ac5bc8b69ae0995ab47445b5ae8bda6978bb4ebdeb4dbcd056cdf037cde036bce027cefb4adefb435794d157a4cd457b3c37b2b33783a0237b3b35f9f435d9f235b9f035a9ef3589ed0459d83459e16789b6679a5089aa4b7899b701282c),
  (0x7bd3c64de66b8, 0x8fbabc15904a81467aa160577f11264037ab94e2686afabd08f79a1c568b0979ab955bde9674585c2defb3d4575c7cde9660458b61273a55894bf5794d257a4cebcd0d32786b25bd4383586b53576b467b6ae5bc44c235b4f8bda6937b67738b64e45b5ae4ab51e267a4e01282c689a51679a5089aa4b478a527899b734a9e63459e1),
  (0x8d895935cdef9a3379d35855f5a2eb15, 0x7395ab16535a6b8abcb202684031266c5135a255bd0a434d9e989ca49689a51267a4e89ea47),
  (0x23645f12b26b9bdf5e755ea8b1, 0xb20abc1632684035ab7391266c535a6bf135a223584bf589b5168a26658a2528ab2318ad23269c05fabd08f9cd94c9ab94768b09758b09879a1ac9ae09978d1ec8de09ccde0a657839d5694e635775979c1779ce09a689a5134d9e9267a4e679a5089ca4934c9e8567a4c7899b76789b689aa4b),
  (0x117c3799ae6f7caf59ad5676b7d57c, 0x878ce200bdf6d2cef02b78c7475bd0a3ace09b8cd21779e3048ac2588ad0f337977b78aa7a68a7789ab08f8ab0902379f679a1ac9ae0996789b634f9eb34d9e934b9e7368a54679a5089aa4b),
  (0x8d917c379a564d73be1bdf5e74118af5, 0x6ba78a24f35a7398ad232abdb53ade6fc3ad5ef23aa073ab6095ab164abcb202684042783a50265c81275c7457b52acd05a9ac45268b09779a1ac9ae09979c1779ce09a78d1ec8de09c5bc73bcde0a66789b634d9e934f9eb689a517899b7267a4e01282c679a5089ca4989aa4b),
  (0x8be1bcd2b37bebced5f56b0cf7, 0x9d523a16704a8ff3ab6f8bdf0878ce20078c7478cd061cef02e68c16269c163abcb202684035684e7569a65126a1635677d68b0979ce09acde0a601282c34f9eb6789b634d9e9689a51368a54267a4e34a9e6567a4c89ca49),
  (0x117c379a566f7d79d58a1ac4962af7, 0x9d523a60404a8fb3ab755abc15967ab552584c05ab739125a14abd09135a6be7ab77658b09801282c34d9e934b9e7),
  (0x45f0de695968cde755ed57d, 0x82104780e12640304a8fb268b20abc15a7ab74b37a68578a24f8ad23201282c267a4e478a52689a5134d9e96789b6),
  (0x7bd45f0de66f9bdf66faaf84d2, 0x20078c7478ce0878cd217cef02bacd05abdf6e89ac2aa7bd09d69a1ae67ba172694051264039ae0998ad0f368a778ade094ace09b8ac25878aa7a8ab0906789b634d9e934f9eb267a4e689a51368a5434b9e789aa4b),
  (0x46c8be1be6f7d9be5793c5b3c2f1a, 0x22f9ac10cacd05d69a38a6ac3695694e356a4de35677067b09d7bd6e8bdf0878ce200ace09b8ac25889aa4b34b9e7567a4c34f9eb6789b6),
  (0x179d269a5eda379c1, 0x9d323b5e504b9063bc6fd01282c34f9eb),
  (0x1ef46f39af5e756f59be8afc56c9a6f1b, 0x4e335677056945167b2aa69a0e2aef048cdfb5a9ac05aacd21668c0618cd7474bc502235b4f34b9e7567a4c34d9e9),
  (0x1ef4f19379defaf3aaf4, 0xe269a364aef02d9ac02bcefb5978cb5b268b58ace09b8ac2588ae24778aa7a8ab090abdb5757ab5625739b5787743574d2589399235b4f37b6774ab51e68b0979ae0998bda695bc73b35bb50cde0a66789b67899b734b9e734d9e989aa4b34a9e6),
  (0x8be1bccd737be57acd6ab3b57c, 0xb53ade094),
  (0x1ef4f19379ef86f7d79d, 0x164abc8fb5ab8ad04a80d45a5b778a24f8ad232abdb5dacd05a045b549ac452579b5ccde0a65bc73b235b4f4ab51e35bb5079a1ac9ae09979c1779ce09a8bda693459e16789b634d9e9679a5089ca4989aa4b34a9e6),
  (0xf7a78c9bcf7c37be, 0x3a51277fe2785d004b7fb23c9d204c9093cd700cde05627b0d54bc0dfbcdb5e4cd4ed78d1ec8de09c8bda697899b701282c34f9eb34b9e734c9e86789b6),
  (0x8bd2564d73be19df1df2f38cf927ce7855aa098, 0xbbade0f08ad24f69a77978aa7a36916e9ab0c68ab0c769d0ddabc6f75bc6d1bcf0ae8de1ec3ab60578d5dbbce6fe23a9d52783a53bc0e004a8051277fe23b9d39ad0d16789b634b9e734f9eb267a4e01282c7899b789aa4b),
  (0x22f535c56ade795e4f16, 0xf0ade0bb69a38a8ad24f6789b6),
  (0xf7a78c9bcf7c379c, 0x9d523a60604a8fd3ab6f7abc0c78aba7a78ab615787743574d25790de5bc6d1bcf0ae8de1ec78d4f5bce9074bd90804bb602684035694e3126a17356770cef0369ad0d168b0ce27b0d567b0d34bc0dfcde059235b4f8bc2bc4ab51e35bb5079d16c9de21c8bf6de3bd6ffbdeb5f01282c34f9eb34b9e76789b6689a51267a4e567a4c89aa4b679a5089da4834a9e6),
  (0x46c379ef86af957a4be467737cf17, 0x6cd35a4685abb1f5ac4f969c05f7ab6e3acd1189cd140abf12c37a68545a5b78ad7458aba7a8de1ec78d4f534f9eb89ca493459e134d9e96789b634b9e7),
  (0x8d8f1923a2df12f8f1c78b56f9eb759d, 0x4e335658856938a56a0f969a0f05787746ad4f49ad4f83574ce36a3cf39a1c147a4fa57a4436ac3469ac22f8bda693479e334b9e7236a536789b689aa4b),
  (0x46c78c9bcf7c2b7cabe5e756f497c, 0x4de35656c56a34956916d57877469d4f36ad3c83574d23693f336a50157945248950669a3646ac05d9ac05aacdb647ac2e837a4f7ade21e7adb4b8ad24f78ab63cde2208cd20f78c50279a3204bc4fc3794f678d4f52379f6239a0339b61537b67779b31979d16c9de21c8bf6deabc1513489e434b9e7236a5389aa4b6789b6679a5034f9eb89da4889ba4a),
  (0x8d8f198bd2de81304f478d4d6dab6ad7, 0x45279a3215794d21276c63577740357ff57836958b2393584bf58945501282c34b9e789aa4b),
  (0x46c78cc5e88e53be3be2de813024e67b66f9e3559c, 0x39b5787742578203574ce1254e057a40d56ab6625665b56916d69d5d92693f469a36438976c6ac05d9ac05a0478032795dc23b9d379d16c7899b734b9e701282c6789b634c9e889aa4b679a50478a52),
  (0x2363df0ef847812756fab3aad6, 0x3d06ac29c26a5da67b7706ad0f93564de34b9e7567a4c),
  (0x1df2af847803856fa6b4d36, 0x1c312968f29a5de37977b9ad0f09ab13b79a1ba01282c34b9e7679a50)
]
private def learned13 : Array (Nat × Nat) := #[
  (0x7078b12b9a6eaf2, 0x4e412582456938a25739b01282c7899b7),
  (0x46c78c91c9ef8b7c3be55f013007078b56f89ed59d, 0x2ee1276c67ac4430357ff57a4ce58b4b4357774578b6a69ab6925665356ab683584b938a75058a4479ac22f8bda6923b9d31268258ac25801282c34b9e734d9e989aa4b6789b6267a4e),
  (0x6f38c06f86f3b9bf, 0x20f78c5028cd2204bc9906789b634b9e7),
  (0x2363c662f44729df1df16f409812766f9e3535b, 0x3ef67ab6769a364acd22f8bda69679a506789b689aa4b),
  (0x11b1e3277cabd0261a38f1a68b9adda771be, 0x6c60358003577745ab1635783685694e31273a535677e2785db5681ed78d1ec23b9d301282c34b9e77899b734a9e66789b6),
  (0x11b1e326f3df09df2af957a04c66f9e34f17, 0xb1f5ab6cd7ab6e3abf12c8deb6e69c05f35a6b89cd14068a13e37a6858aba7a68d5d826840312682503780123b9d334f9eb89ca4901282c689a51267a4e),
  (0x7bd3c64de7be1, 0xb6b27a5ddade21e7adb4b8ad24f78ab6facd05a9acb6d78c7478cd061cdeb6c68c5e526840312682503780123b9d304b9084bdb65abc1513bc5e15bc73bbcdb62abd98e3bd6ff5bd70a7bd976bdeb5f9de21c47b2b2235b4f8bc2bc8bf6de4ab51e2389fe38b64e35bb506789b634d9e9689a5101282c267a4e34f9eb34e9ea89da4834a9e63479e3),
  (0x6f826c31be, 0x1b89aa4b),
  (0x6702339381, 0x4789ba4a),
  (0x66fa6bf19c, 0x6389aa4b),
  (0x66fa33937f, 0x6489ba4a),
  (0x13399be, 0x6b34c9e8),
  (0x45f2f81361, 0x8589aa4b),
  (0x45eaf3d3bf, 0xba89da48),
  (0x45eaf3935d, 0xd189aa4b),
  (0x56fa2b937f, 0xf489ba4a),
  (0x12b95be, 0xfc34a9e6),
  (0x456a77f59e, 0x10d89da48),
  (0x456ab3937d, 0x11b89ba4a),
  (0x12b559c, 0x12534a9e6),
  (0x55fa2b13bf, 0x13189da48),
  (0x4562af937d, 0x13f89ba4a),
  (0x55f22b139d, 0x14089ca49),
  (0x12b157c, 0x14d34a9e6),
  (0x12b157a, 0x16634a9e6),
  (0x1e793be, 0x16c679a50),
  (0x1e7539e, 0x177679a50),
  (0x1e7539c, 0x17a679a50),
  (0x1e7137e, 0x184679a50),
  (0x1e7137c, 0x18b679a50),
  (0x1e7137a, 0x199679a50),
  (0x1e6d360, 0x1a7679a50)
]
private def learned14 : Array (Nat × Nat) := #[
  (0x1e6d35e, 0x1ac679a50),
  (0x1e6d35c, 0x1b0679a50),
  (0x1e6d35a, 0x1ba679a50),
  (0x1e6d358, 0x1c5679a50),
  (0x1e3d1e0, 0x1ce6789b6),
  (0x4e773831e0, 0x1d089ca49),
  (0x1e391c0, 0x1db6789b6),
  (0x12391c0, 0x1dd3489e4),
  (0x5e8638137b, 0x1df89ba4a),
  (0x678638139f, 0x1e089ca49),
  (0x1e391be, 0x1ec6789b6),
  (0x46fa6b357f, 0x1f189aa4b),
  (0x46fab3f35b, 0x1f289aa4b),
  (0x5e7e37d37b, 0x1f389ba4a),
  (0x277f1be, 0x1f489da48),
  (0x1e351a0, 0x1fa6789b6),
  (0x6f863413bf, 0x1fc89da48),
  (0x1e3519e, 0x2006789b6),
  (0x123519e, 0x2033489e4),
  (0x467a6b357f, 0x20489aa4b),
  (0x467ab7f35d, 0x20589aa4b),
  (0x5efe33d37d, 0x20689ba4a),
  (0x273f19e, 0x20789ca49),
  (0x1e3519c, 0x20f6789b6),
  (0x123519c, 0x2133489e4),
  (0x4672afb359, 0x21489aa4b),
  (0x273b19c, 0x21589ca49),
  (0x1e31180, 0x21a6789b6),
  (0x46037c33bf, 0x21c89da48),
  (0x1e3117e, 0x2216789b6),
  (0x45fa6bb5bf, 0x22589aa4b),
  (0x45fb37f39d, 0x22689ca49)
]
private def learned15 : Array (Nat × Nat) := #[
  (0x1e3117c, 0x22a6789b6),
  (0x45f2b3b35b, 0x22f89aa4b),
  (0x26fb17c, 0x23089da48),
  (0x1e3117a, 0x2366789b6),
  (0x26f717a, 0x23b89ca49),
  (0x5e862c137b, 0x23f89ba4a),
  (0x458338339d, 0x24289ca49),
  (0x6f862c13bf, 0x24389da48),
  (0x1e2d15e, 0x2476789b6),
  (0x5e7e6f715e, 0x24a89ba4a),
  (0x5efe2bd37d, 0x24b89ba4a),
  (0x66fe2bd39d, 0x24c89ca49),
  (0x1e2d15c, 0x24f6789b6),
  (0x26bb15c, 0x25489aa4b),
  (0x5e766f715c, 0x25589ba4a),
  (0x1e2d15a, 0x2586789b6),
  (0x122d15a, 0x25c3489e4),
  (0x26b715a, 0x25f89aa4b),
  (0x26b715a, 0x26089ca49),
  (0x1e2d158, 0x2646789b6),
  (0x26b3158, 0x26e89aa4b),
  (0x3474df4f9c, 0x28b368a54),
  (0x11f0f7a, 0x2b23479e3),
  (0x3de9a366f8, 0x2b4368a54),
  (0x11ecf5c, 0x2d23479e3),
  (0x11ecf5a, 0x2e73479e3),
  (0x3d68decd1b, 0x2ea368a54),
  (0x11ecf58, 0x2f93479e3),
  (0x3464decf58, 0x2fd368a54),
  (0x1e3af3c, 0x30889da48),
  (0x1e36f3a, 0x31089ca49),
  (0x1a72f38, 0x311679a50)
]
private def learned16 : Array (Nat × Nat) := #[
  (0x11e8f38, 0x3153479e3),
  (0x11e8f38, 0x316247a55),
  (0x1e32f38, 0x31989ba4a),
  (0x19eef36, 0x31c679a50),
  (0x1a6ef36, 0x31d679a50),
  (0x11e8f36, 0x31f3479e3),
  (0x1e2ef36, 0x32289aa4b),
  (0x34dde3d35f, 0x3296789b6),
  (0x56fde3cd5d, 0x32b6789b6),
  (0x3c7af3ed7b, 0x32c6789b6),
  (0x3c7af7ed7d, 0x32d6789b6),
  (0x1a3af1c, 0x3416789b6),
  (0x34dde3935d, 0x3426789b6),
  (0x3c71a7337d, 0x3436789b6),
  (0x3c72afad59, 0x3456789b6),
  (0x5675e38d5b, 0x3466789b6),
  (0x3c72f3ad7b, 0x3476789b6),
  (0x19f6f1a, 0x3636789b6),
  (0x3c69a6f35b, 0x3646789b6),
  (0x3c69a7337b, 0x3656789b6),
  (0x3c69ab357b, 0x3666789b6),
  (0x19f2f18, 0x3776789b6),
  (0x1a32f18, 0x3786789b6),
  (0x3c61a6f359, 0x3796789b6),
  (0x19eef16, 0x3896789b6),
  (0x162aaf4, 0x3997899b7),
  (0xd60af2, 0x39a7899b7),
  (0x960af2, 0x39b7899b7),
  (0x560af2, 0x39c7899b7),
  (0x162aaf2, 0x39e7899b7),
  (0x8e06f2, 0x3a07899b7),
  (0x1bc8d5ead5, 0x3a17899b7)
]
private def learned17 : Array (Nat × Nat) := #[
  (0x1bc8d62af5, 0x3a27899b7),
  (0xdea6f2, 0x3a37899b7),
  (0xe2a6f2, 0x3a47899b7),
  (0x4a04f2, 0x3a57899b7),
  (0x13c95aa4af, 0x3a67899b7),
  (0xdb0d7c, 0x3b1236a53),
  (0xdb0d7a, 0x3bd236a53),
  (0xdacd60, 0x3c4236a53),
  (0xdacd5e, 0x3c6236a53),
  (0xdacd5c, 0x3c8236a53),
  (0xdacd5a, 0x3cf236a53),
  (0xdacd58, 0x3d8236a53),
  (0xda8d3e, 0x3dd236a53),
  (0xda8d3c, 0x3de236a53),
  (0xda8d3a, 0x3e2236a53),
  (0x1a32d38, 0x3e5689a51),
  (0xda8d38, 0x3ea236a53),
  (0x1a2ed36, 0x3ee689a51),
  (0x19eed36, 0x3ef679a50),
  (0xda8d36, 0x3f3236a53),
  (0x19fad1c, 0x3f66789b6),
  (0x19eed16, 0x3ff6789b6),
  (0x15aaad2, 0x401689a51),
  (0x49c4d2, 0x403689a51),
  (0x15eaad4, 0x40e679a50),
  (0x2efa6feb15, 0x41a89ba4a),
  (0x4efd62ab9e, 0x42589da48),
  (0x4d7562ab9c, 0x42e89aa4b),
  (0x2dea6b6b15, 0x45589aa4b),
  (0x2c566fab5c, 0x46489ba4a),
  (0x2c566f6b5a, 0x46f89ba4a),
  (0x116cb58, 0x4713459e1)
]
private def learned18 : Array (Nat × Nat) := #[
  (0x3464d6cb58, 0x473368a54),
  (0x1168b38, 0x4763459e1),
  (0x1168b36, 0x47a3459e1),
  (0x162ab1c, 0x49a89da48),
  (0x1164b1a, 0x4a03459e1),
  (0x162ab1a, 0x4ab89ca49),
  (0x1164b18, 0x4ae3459e1),
  (0x162ab18, 0x4b789ba4a),
  (0x1164b16, 0x4b83459e1),
  (0x162ab16, 0x4bd89aa4b),
  (0x1164b14, 0x4be3459e1),
  (0x1160afc, 0x4c23459e1),
  (0x1160afa, 0x4c53459e1),
  (0x1160af8, 0x4c73459e1),
  (0x1160af6, 0x4cd3459e1),
  (0x19eeaf6, 0x4cf567a4c),
  (0x1160af4, 0x4d13459e1),
  (0x1160af2, 0x4d53459e1),
  (0x115cad8, 0x4da3459e1),
  (0x15eead6, 0x4e1567a4c),
  (0x115cad4, 0x4e23459e1),
  (0x1a3a99c, 0x4ea368a5434c9e8),
  (0x2671a7a6d5, 0x4eb34c9e8),
  (0x2670daed5d, 0x4ec34c9e8),
  (0x1bcde3a99c, 0x4ed34c9e8),
  (0x3cf53386f5, 0x4ee34c9e8),
  (0x2670deef5d, 0x4ef34c9e8),
  (0x1cde6ba99c, 0x4f034c9e8),
  (0x25f0e6f35d, 0x4f834b9e7),
  (0x2b6cd5e97a, 0x4fd34b9e7),
  (0x34ed2f46d5, 0x50034b9e7),
  (0x25e9ab66d7, 0x50134b9e7)
]
private def learned19 : Array (Nat × Nat) := #[
  (0x1bcde3697a, 0x50234b9e7),
  (0x3ced2f46f5, 0x50334b9e7),
  (0x3d6d2f46f7, 0x50434b9e7),
  (0x4d6d2f4737, 0x50534b9e7),
  (0x4d6d2f4915, 0x50689aa4b),
  (0x1a3a95c, 0x507368a5434a9e6),
  (0x34f4daa95c, 0x50834a9e6),
  (0x1b65afa95c, 0x50934a9e6),
  (0x1bcde3a95c, 0x50a34a9e6),
  (0x3cf4dea95c, 0x50b34a9e6),
  (0x1be5efa95c, 0x50c34a9e6),
  (0x1ce66fa95c, 0x50d34a9e6),
  (0x5e74ef695c, 0x50e34a9e6),
  (0x4e7522a95c, 0x51189ca49),
  (0x1a3695a, 0x514368a5434a9e6),
  (0x34ecdaa95a, 0x51534a9e6),
  (0x1b65af695a, 0x51634a9e6),
  (0x1bcde3695a, 0x51734a9e6),
  (0x3cecdea95a, 0x51834a9e6),
  (0x3decdf295a, 0x51934a9e6),
  (0x4dece7295a, 0x51a34a9e6),
  (0x1abd2b0ad9, 0x51b34a9e6),
  (0x3c64de6958, 0x51e34a9e6),
  (0x1abd26cad7, 0x5233499e5),
  (0x2470daed5d, 0x5273489e4),
  (0x1b65afa91c, 0x5283489e4),
  (0x2470deef5d, 0x5293489e4),
  (0x1be5efa91c, 0x52a3489e4),
  (0x3e74df691c, 0x52b3489e4),
  (0xe3a91c, 0x52c3489e4),
  (0x1cdd23935d, 0x52d3489e4),
  (0x2470e7337d, 0x52e3489e4)
]
private def learned20 : Array (Nat × Nat) := #[
  (0x55f5238759, 0x52f3489e4),
  (0x5e7523877b, 0x5303489e4),
  (0x1e3a91c, 0x532478a52),
  (0x1ac5234afb, 0x53a3489e4),
  (0x34ecdaa91a, 0x53b3489e4),
  (0x356cdae91a, 0x53c3489e4),
  (0x1b65234d7b, 0x53d3489e4),
  (0x3ced2346f5, 0x53e3489e4),
  (0x3d6d2346f7, 0x53f3489e4),
  (0x2469ef66f9, 0x5403489e4),
  (0xe3691a, 0x5413489e4),
  (0x4d6ce6e91a, 0x5423489e4),
  (0x246a6f6739, 0x5433489e4),
  (0x246aaf6759, 0x5443489e4),
  (0x1e3691a, 0x549478a52),
  (0x122a91a, 0x54a89ca49),
  (0x1abd230ad9, 0x54d3489e4),
  (0x2460d62af9, 0x54e3489e4),
  (0x2460daad39, 0x54f3489e4),
  (0x2460daed59, 0x5503489e4),
  (0x3ce52306f5, 0x5513489e4),
  (0x2461eb26f7, 0x5523489e4),
  (0x2460e6f359, 0x5533489e4),
  (0x122a918, 0x55a89ba4a),
  (0x2b5d22c6af, 0x55e3489e4),
  (0x1ac55ee916, 0x55f3489e4),
  (0x19ee916, 0x560367a4d3489e4),
  (0x34dd22c6d5, 0x5613489e4),
  (0x3cdd22c6f5, 0x5623489e4),
  (0x24922c257, 0x56601282c),
  (0x122a916, 0x56b89aa4b),
  (0x2b54d5e914, 0x56c3489e4)
]
private def learned21 : Array (Nat × Nat) := #[
  (0x2450d62af5, 0x56d3489e4),
  (0x249228255, 0x56f01282c),
  (0x5e74ef68fc, 0x5713479e3),
  (0x123a8fc, 0x572478a52),
  (0x1e3a8fc, 0x573478a52),
  (0x4d6ce6e8fa, 0x5773479e3),
  (0x12368fa, 0x579478a52),
  (0x1e368fa, 0x57a478a52),
  (0x34e4daa8f8, 0x57f3479e3),
  (0x23e1ab26d7, 0x5803479e3),
  (0x23e0e6f359, 0x5813479e3),
  (0xa411f0479, 0x5821237ba),
  (0x12328f8, 0x583478a52),
  (0x1e328f8, 0x584478a52),
  (0x2b5d1ec6af, 0x5883479e3),
  (0x1a2e8f6, 0x589368a543479e3),
  (0x34dd1ec6d5, 0x58a3479e3),
  (0xa411ec477, 0x58c1237ba),
  (0x122e8f6, 0x58e478a52),
  (0x1e2e8f6, 0x58f478a52),
  (0x2b54d5e8f4, 0x5913479e3),
  (0xa408ea8f4, 0x5931237ba),
  (0x2411e8255, 0x59501282c),
  (0x1bcde3a8bc, 0x5963459e1),
  (0x1be5efa8bc, 0x5973459e1),
  (0x1cde6ba8bc, 0x5983459e1),
  (0x1ce66fa8bc, 0x5993459e1),
  (0x55f4eb28bc, 0x59a3459e1),
  (0x1bcde368ba, 0x5a23459e1),
  (0x3ded1746f9, 0x5a33459e1),
  (0x4d6ce6e8ba, 0x5a43459e1),
  (0x22ea6f6739, 0x5a53459e1)
]
private def learned22 : Array (Nat × Nat) := #[
  (0x22eaaf6759, 0x5a63459e1),
  (0x22e1a726d5, 0x5ac3459e1),
  (0x1b5dab28b8, 0x5ad3459e1),
  (0x3c64de68b8, 0x5ae3459e1),
  (0x1cde6b28b8, 0x5b03459e1),
  (0x4d65170915, 0x5b489aa4b),
  (0x1a2e8b6, 0x5b6368a543459e1),
  (0x1bcde2e8b6, 0x5b73459e1),
  (0x3cdd16c6f5, 0x5b83459e1),
  (0xa308ee8b6, 0x5b91237ba),
  (0xa308ea8b4, 0x5bc1237ba),
  (0xd668b2, 0x5c03459e1),
  (0x2304a68b2, 0x5c101282c),
  (0x11628b2, 0x5c2478a52),
  (0xd628b0, 0x5c33479e3),
  (0xd628b0, 0x5c43459e1),
  (0x11c45188b0, 0x5c51237ba),
  (0xa3116024f, 0x5c6267a4e),
  (0x2304a28b0, 0x5c701282c),
  (0x115e8b0, 0x5ca467a45),
  (0x11d99f675a, 0x5fb267a4e),
  (0xe3a73c, 0x60e89da48),
  (0x1a3a71c, 0x629368a54),
  (0xe2a71c, 0x62e89da48),
  (0xe2a71a, 0x64089ca49),
  (0x1a32718, 0x64d368a54),
  (0x1a2e716, 0x657368a54),
  (0xe2a716, 0x65989aa4b),
  (0x19fe6fe, 0x65c367a4d),
  (0x19fa6fc, 0x65d367a4d),
  (0x19f66fa, 0x669367a4d),
  (0x1be04b2070, 0x67101282c)
]
private def learned23 : Array (Nat × Nat) := #[
  (0x19ee6f6, 0x683367a4d),
  (0x1c0de8255, 0x68f01282c),
  (0xdf26d8, 0x695367a4d),
  (0xdee6d6, 0x69a367a4d),
  (0x9aa6d4, 0x69c236a53),
  (0xdea6d4, 0x69d367a4d),
  (0x11b19fa6bc, 0x6a0267a4e),
  (0x11b19f66ba, 0x6a6267a4e),
  (0x11b19ee6b6, 0x6b7267a4e),
  (0x1b0d6c257, 0x6bb01282c),
  (0x1b0d68255, 0x6c001282c),
  (0x1ac049e26c, 0x6c5267a4e),
  (0x944d6006c, 0x6c601282c),
  (0xd5e6b0, 0x6c7367a4d),
  (0x1ac55e6f21, 0x6c834f9eb),
  (0x162a6b3, 0x6c989fa4634f9eb),
  (0x4684d66b1b, 0x6ca34f9eb),
  (0x4704d66b1d, 0x6cb34f9eb),
  (0x4784d66b1f, 0x6cc34f9eb),
  (0x56856b66b7, 0x6ce34f9eb),
  (0x57056ba6b7, 0x6cf34f9eb),
  (0x5784d6eb5f, 0x6d034f9eb),
  (0x1ae6f42b7b, 0x6d134f9eb),
  (0x1ae6fc2b7f, 0x6d334f9eb),
  (0x6704d76b9d, 0x6d434f9eb),
  (0x678573e6bb, 0x6d534f9eb),
  (0x6f8577e6bd, 0x6d634f9eb),
  (0x1ec2cf7, 0x6d7367a4d34f9eb),
  (0x22c2d17, 0x6d8368a5434f9eb),
  (0x5684daed5b, 0x6d934f9eb),
  (0x5704daed5d, 0x6da34f9eb),
  (0x1b65afb7c1, 0x6db34f9eb)
]
private def learned24 : Array (Nat × Nat) := #[
  (0x1bcde2f161, 0x6dd34f9eb),
  (0x1bcde371a1, 0x6df34f9eb),
  (0x1bce382f1d, 0x6e034f9eb),
  (0x5685eb66f7, 0x6e434f9eb),
  (0x3d76b826f7, 0x6e534f9eb),
  (0x5785ebe6f7, 0x6e634f9eb),
  (0x5e85ef66f9, 0x6e734f9eb),
  (0x1be6f82f7d, 0x6e834f9eb),
  (0x1be5eff7e1, 0x6e934f9eb),
  (0x3e74df79c1, 0x6ea34f9eb),
  (0x6785f3e6fb, 0x6eb34f9eb),
  (0x6f85f7e6fd, 0x6ec34f9eb),
  (0x467738271b, 0x6f134f9eb),
  (0x467f3c271b, 0x6f234f9eb),
  (0x6f8637e71d, 0x6f334f9eb),
  (0x1cde6bb5c1, 0x6f434f9eb),
  (0x5f04e7337d, 0x6f634f9eb),
  (0x55f4eb37c1, 0x6f834f9eb),
  (0x5f84eb357f, 0x6f934f9eb),
  (0x567738275b, 0x6fa34f9eb),
  (0x567f3c275b, 0x6fb34f9eb),
  (0x6f86b7e75d, 0x6fc34f9eb),
  (0x6786f3e77b, 0x6fe34f9eb),
  (0x6f86f7e77d, 0x6ff34f9eb),
  (0x6f8737e79d, 0x70034f9eb),
  (0x19fe6af, 0x701567a4c34e9ea),
  (0x1ac5e3eaf3, 0x70234e9ea),
  (0x46fcd66b1d, 0x70434e9ea),
  (0x567cd6eb5b, 0x70734e9ea),
  (0x56fcd6eb5d, 0x70834e9ea),
  (0x66fd73a6bb, 0x70b34e9ea),
  (0x22bed17, 0x70d368a5434e9ea)
]
private def learned25 : Array (Nat × Nat) := #[
  (0x237ed1d, 0x70f368a5434e9ea),
  (0x56fcdaed5d, 0x71034e9ea),
  (0x1b66f3ed7b, 0x71134e9ea),
  (0x1b66f7ed7d, 0x71234e9ea),
  (0x1bcde3719f, 0x71534e9ea),
  (0x3cf677e6f5, 0x71a34e9ea),
  (0x1bddeb357f, 0x71b34e9ea),
  (0x567cdeef5b, 0x71c34e9ea),
  (0x56fcdeef5d, 0x71d34e9ea),
  (0x5e7def66f9, 0x71e34e9ea),
  (0x1be6f7ef7d, 0x71f34e9ea),
  (0x66fcdf6f9d, 0x72034e9ea),
  (0x4576b7e717, 0x72234e9ea),
  (0x5efe2fa719, 0x72334e9ea),
  (0x66fe33a71b, 0x72434e9ea),
  (0x1cde6bb5bf, 0x72734e9ea),
  (0x5e7eaf6759, 0x72a34e9ea),
  (0x5efeafa759, 0x72b34e9ea),
  (0x66fceb759d, 0x72c34e9ea),
  (0x66fef3a77b, 0x72d34e9ea),
  (0x19fa6af, 0x72e567a4c34d9e9),
  (0x1abdafaad9, 0x72f34d9e9),
  (0x3c755e66b1, 0x73134d9e9),
  (0x3cf4d62af5, 0x73234d9e9),
  (0x3d74d62af7, 0x73334d9e9),
  (0x1ac5efaaf9, 0x73434d9e9),
  (0x3e74d62afb, 0x73534d9e9),
  (0x4674d66b1b, 0x73634d9e9),
  (0x2cde6ba6b5, 0x73734d9e9),
  (0x4df4d6ab39, 0x73834d9e9),
  (0x55f4d6eb59, 0x73934d9e9),
  (0x5674d6eb5b, 0x73a34d9e9)
]
private def learned26 : Array (Nat × Nat) := #[
  (0x1ae6f3ab7b, 0x73b34d9e9),
  (0x1ebacf7, 0x73c367a4d34d9e9),
  (0x22bad17, 0x73e368a5434d9e9),
  (0x22fad19, 0x73f368a5434d9e9),
  (0x34dcdab35d, 0x74134d9e9),
  (0x34ecdab39d, 0x74234d9e9),
  (0x55f4daed59, 0x74334d9e9),
  (0x5675ab66d7, 0x74434d9e9),
  (0x1bce2baf17, 0x74534d9e9),
  (0x1bce33af1b, 0x74734d9e9),
  (0x3cde6ba6f5, 0x74834d9e9),
  (0x3ce66fa6f5, 0x74934d9e9),
  (0x3cee73a6f5, 0x74a34d9e9),
  (0x55f4deef59, 0x74b34d9e9),
  (0x5675eb66f7, 0x74c34d9e9),
  (0x5e75ef66f9, 0x74d34d9e9),
  (0x26ba715, 0x74e89aa4b34d9e9),
  (0x273a715, 0x74f89ca4934d9e9),
  (0x56762b6717, 0x75034d9e9),
  (0x5e762f6719, 0x75134d9e9),
  (0x1cdeafb359, 0x75234d9e9),
  (0x1cdeb3b35b, 0x75334d9e9),
  (0x5e74e7337b, 0x75434d9e9),
  (0x5e76af6759, 0x75534d9e9),
  (0x19f66af, 0x756567a4c34c9e8),
  (0x1abdaf6ad9, 0x75734c9e8),
  (0x2bcde366b1, 0x75834c9e8),
  (0x3d6cd62af7, 0x75a34c9e8),
  (0x3decd62af9, 0x75b34c9e8),
  (0x1ace2f6b19, 0x75c34c9e8),
  (0x4d6d66e6b5, 0x75d34c9e8),
  (0x1ad66f6b39, 0x75e34c9e8)
]
private def learned27 : Array (Nat × Nat) := #[
  (0x1adeaf6b59, 0x75f34c9e8),
  (0x1eb6cf7, 0x760367a4d34c9e8),
  (0x1ef6cf9, 0x761367a4d34c9e8),
  (0x22b6d17, 0x762368a5434c9e8),
  (0x22f6d19, 0x763368a5434c9e8),
  (0x1b55a7337b, 0x76534c9e8),
  (0x1b5dab357b, 0x76634c9e8),
  (0x1bce2b6f17, 0x76734c9e8),
  (0x3c64de717b, 0x76834c9e8),
  (0x4d6de6e6f5, 0x76934c9e8),
  (0x3ce66f66f5, 0x76a34c9e8),
  (0x1bddeb357b, 0x76b34c9e8),
  (0x26f6715, 0x76d89ba4a34c9e8),
  (0x55ece2f159, 0x76e34c9e8),
  (0x1cdeaf7359, 0x76f34c9e8),
  (0x19f26af, 0x770567a4c34b9e7),
  (0x2b4cd5ed19, 0x77134b9e7),
  (0x34e55aa6af, 0x77234b9e7),
  (0x3c64d62af3, 0x77434b9e7),
  (0x3ce4d62af5, 0x77534b9e7),
  (0x3d64d62af7, 0x77634b9e7),
  (0x22b2d17, 0x778368a5434b9e7),
  (0x26b2715, 0x77c89aa4b34b9e7),
  (0x19ee6af, 0x77d567a4c34a9e6),
  (0x345cd5ead3, 0x77e34a9e6),
  (0x34dd5aa6af, 0x77f34a9e6),
  (0x3c5cd62af3, 0x78034a9e6),
  (0x3cdcd62af5, 0x78134a9e6),
  (0x162a6b3, 0x78289aa4b34a9e6),
  (0x19ee4f6, 0x78f267a4e),
  (0x19f24d8, 0x797267a4e),
  (0x126a6f6515, 0x7a389ba4a)
]
private def learned28 : Array (Nat × Nat) := #[
  (0x12619f24af, 0x7a5567a4c),
  (0xd5e46d, 0x7a6567a4c247a55),
  (0x8e2250, 0x7b41237ba),
  (0x49e250, 0x7b7167a4f),
  (0x8da24c, 0x7b81237ba),
  (0x3c6c12217a, 0x7bb478a52),
  (0x3c6c12215a, 0x7be478a52),
  (0x3c64122158, 0x7c0478a52),
  (0x22a11a, 0x7c789ca49),
  (0x8f2118, 0x9cd01282c),
  (0x22a118, 0x7d189ba4a),
  (0x8ee116, 0x9ce01282c),
  (0x22a116, 0x7da89aa4b),
  (0x8ea114, 0x9cf01282c),
  (0x45051a8b5, 0x7e00149df),
  (0x1220f2, 0x7e6478a52),
  (0x8e60b2, 0x9d001282c),
  (0x134c49e0b2, 0x7ec01282c),
  (0x8e20b0, 0x9d101282c),
  (0x49e0b0, 0x7f1267a4e01282c),
  (0x8f609a, 0x9d201282c),
  (0x1aec4da09a, 0x7f30139e0),
  (0x3c6c12209a, 0x7f8478a52),
  (0x8f2098, 0x9d301282c),
  (0x932098, 0x9d401282c),
  (0x2609f2251, 0x7fe01282c),
  (0x3c64122098, 0x803478a52),
  (0x8ee096, 0x9d501282c),
  (0x2589ee251, 0x80801282c),
  (0x258a6e255, 0x80901282c),
  (0x3c5c122096, 0x80e478a52),
  (0x8e6092, 0x9d601282c)
]
private def learned29 : Array (Nat × Nat) := #[
  (0x134c49e092, 0x81701282c),
  (0x2484a24f3, 0x81801282c),
  (0x1bcc124271, 0x8190139e0),
  (0x122092, 0x81e478a52),
  (0x8e2090, 0x9d701282c),
  (0x24096224d, 0x82001282c),
  (0x49e090, 0x821267a4e01282c),
  (0x8da08c, 0x9d801282c),
  (0x1c096224d, 0x82401282c),
  (0x49e070, 0x825267a4e01282c),
  (0x95e24d, 0xa12567a4c),
  (0x19ee24f, 0xa16267a4e),
  (0x19f224f, 0xa17267a4e),
  (0x19f624f, 0xa18267a4e),
  (0x19fa24f, 0xa19267a4e),
  (0x1e2e291, 0xa36478a52),
  (0x1e32291, 0xa37478a52),
  (0x1e36291, 0xa38478a52),
  (0x1e3a291, 0xa39478a52),
  (0x1e3e291, 0xa3a478a52),
  (0x1e42291, 0xa3b478a52),
  (0x3c5c12315b, 0x8c1478a52),
  (0x2462baf17, 0x8c2478a52),
  (0x245e2f161, 0x8c4478a52),
  (0x3c6412317b, 0x8c5478a52),
  (0x3c64123181, 0x8c8478a52),
  (0x24633af1b, 0x8c9478a52),
  (0x245e3719f, 0x8ca478a52),
  (0x246342f1b, 0x8cb478a52),
  (0x246382f1d, 0x8cd478a52),
  (0x4d64126915, 0x8e989aa4b),
  (0x4d6c126915, 0x8ea89aa4b)
]
private def learned30 : Array (Nat × Nat) := #[
  (0x24e6f6915, 0x8eb89ba4a),
  (0x24e6fa915, 0x8ec89ba4a),
  (0x4e74126915, 0x8ee89ca49),
  (0x24e77e915, 0x8ef89da48),
  (0x4d6562a0b3, 0x91989aa4b),
  (0x2c54167361, 0x91b89aa4b),
  (0x2ce6f6b15, 0x91c89ba4a),
  (0x4e7562a0b3, 0x91d89ca49),
  (0x55ee6b2115, 0x92b89aa4b),
  (0x55f66b2115, 0x92c89aa4b),
  (0x4d66afe115, 0x92d89aa4b),
  (0x456b3b35b, 0x92e89aa4b),
  (0x4566bb5bf, 0x93089aa4b),
  (0x5e7422b37b, 0x93189ba4a),
  (0x5e866f6115, 0x93289ba4a),
  (0x5efe6fa115, 0x93389ba4a),
  (0x5f0422b37d, 0x93489ba4a),
  (0x22ce6fab15, 0x95689ba4a),
  (0x3c66f3b17b, 0x96b478a52),
  (0x66fde3719d, 0x96f478a52),
  (0x6785e3719f, 0x970478a52),
  (0x55ee6b2915, 0x97889aa4b),
  (0x55f66b2915, 0x97989aa4b),
  (0x56766b6915, 0x97a89aa4b),
  (0x4d76b7e915, 0x97c89aa4b),
  (0x5e766f6915, 0x97d89ba4a),
  (0x5efe6fa915, 0x97f89ba4a),
  (0x670673a915, 0x98189ca49),
  (0x6f8677e915, 0x98289da48),
  (0x2c56af7359, 0x99f89aa4b),
  (0x2c56b3b35b, 0x9a289aa4b),
  (0x2c56b7f35d, 0x9a489aa4b)
]
private def learned31 : Array (Nat × Nat) := #[
  (0x5e7562b37b, 0x9a589ba4a),
  (0x5e7d62b37b, 0x9a689ba4a),
  (0x5efd62b37d, 0x9a789ba4a),
  (0x8d8f192381de88f04980383c5ab38d37adfbdf96fcf5d, 0x5e726a3c96ac11f6ad29256a67c67bd4a256b6a578d3c3574ce57a43337acf2126d73),
  (0x2363c648e06f92391ae77c119d04c01c1e2d35a, 0x7ff035cb658b4b4357d3c578b6a25665356a11f6ac63626a3c91272da6ad2cb7addad3584b958a4355becc17becd2ade013bef0769ad11769a116cdf03e24bd62126d738adbb638a64138ccf827a5e97ac11d67abe2acd2278acbb98bea833bccfdbcd0cd8bda69cdeb3d23bd61),
  (0x384d6ca6d35c, 0xcab379d331291b879ab8b),
  (0x2363c662f447037c91c8d73be078d02600e0f16, 0xbe5578d3c257d6f3574ce1254e057ac1d56ab666ac1216ad015adeba89addaf25665b56917b69c5e62693f429a5ea69abdc9acdaeacd2278acbb95bccc0bcf0ad8cfb993bccfdbcd0cd8bda69389ca227963838ccf88cdba179cb859cdba9cdeb3d8bea8323bd61047d64126d73),
  (0x2363c662f46f335cef81e34098, 0x76cdfae1befcdc69a13babe1329abbbe8aba7a78adb0abdcfb3ab16723ad6504a8050378018bea832379f637b6772389fe38b64ebde00dabc98dbcd0cd8cdba18bda69cdeb3d4abc40),
  (0x22fc959cdfc676af5158, 0xd6523a16704a9003abcdcbef076cdfae169a152abe1329abbbe),
  (0x46c78c91c0df26b9df04675e3957a4bd3c58decd37, 0x11f6acc2956a67c36abf32563a96ad2926cd29356cc2767bd393564e356938a578d3c3574ce57a4335becc17becd2bef076ade013cdfae19adbd6acd2278acbb9cdeb3d8bea837ad2d3),
  (0x11b1e3317a3799ae77c0f1a, 0x3496ad01556a4deadeba8578d3c356c699ad1b73574d256917b489c2e39ac2d57945269cc289ac116369bfd69adb337ac2c7ac11dacd2278acbb967abff78aa7a68ad3f8abdb279a320379c2b4bc90504bdb1abc98d78dacc5bccc0bcd0cd8de1f9bcf0ad8cdba18ceb9b8cfb998bda692379f64abc40239a0339b61537b67779bbcc79cb859cdba9cdeb3d8bea83),
  (0x706ae92b9e38af2, 0x4e0125d7256a349257be5),
  (0x8d8f193799ae77c0f1b69b4d6ce2979d, 0x7ff035cb658b4b4357d3c578db578dacc25665b8de01956917b68d2a56ad01569c5e627bd63adeb9e2693f4268c01127bed9addaf126d732785e829a5ea3584bf03780123bd61589c0604b9053bccfd5bcd0a2389fe38b64e9cdba9cdeb3d8bea837bdcf4bde00d8bda6937b6774bcc2a8cecee),
  (0x3dea2f46f3df03c6de2d79c, 0xe023bd613bcce004b907bce0bbcefb1eade0136ab0c89adb784bcc2a8adbb6abc23d8acbb9),
  (0x8d8f193799ae77c0f1bace5e74e28d36, 0xdb69ac116),
  (0xf7a78c9bcde2d5bf, 0x7ff035cb658b4b4357d3c578b6a69adb825665356a11f6ac2bb3584b9389ca526a3c958a95938acf66ad2012389fe38b64e8ceceeacd2178adbb68cdd1327bd6368cb5a268c01126d73037801cdf04b67cadd7cdcf537c66a458c97457c9c127bed2785e823bd613bccfd04580204b905bcddb74bcc2a78cdb435bb508bc2bc235b4fcdeb3ddefb7045bc8d),
  (0x7bd3c64de6f16, 0xdb869abd6389d1a9ad013adedb978dacc8de01968d2a527bd63268c01127bed126d732785e803780123bd6104b9053bccfdbcddb7acd2178adbb6cdeb3d7bdcf4bde00d8bda6937b6774bcc2a8cdd1378cdb4defb7035bb508bc2bc235b4f),
  (0x137a4ace6fe6b0d36, 0xcbbcd98d69b1c9abc152),
  (0x7bd45e92b3be0bdfb5f22b179c, 0xd6523a60604a8fc3abcfabceb779de01769d14b5abd2a35a6b8268c015694e3abda7968a266126d7626bd48356d39abc0c668b0ce67b0d3235b4f9abbbe),
  (0x3de9e326f3, 0xcb6035800357d3e5ab14b57a2cf69d0175694e39deb7e356d42abecf05682117ab14468cb5a35a6b827ad66268c01127bed126d732785e8abdcfb04a80503780123bd6168a1563ab168cdf04b04b905abc98d67cadd3bccfdbcddbc7adcf2ade01437a6858add128aba7a78adba7cdcf537c66a8cdd134bcc2a78cdb46bdcedbde00dcdeb3ddefb7035bb5036bcac4abc4037b677235b4f8bda698bc2bc),
  (0x48bd6677f158, 0x8d747ac7dabeb7e78abbd),
  (0x3de9e33be0, 0x1b7239c7f39a2b94798cf9ac1169ab13bacd22769a3928acbb978aa7a8abdbe79ab8b9adba8ade0156ad34956a4deabd2a6356be99de0177ab15b56917b69d17d26917c78dad57bd8e2abc9429cdba9bde00dcdeb3d47bbc0147d7a8bda698bea8337a9f8278a1f127d4c0abd51047d6ebcd0d4bcf0b069cb3537b9f95786923576c4237be8235b4f378dbd),
  (0x918c05e777c39bf, 0xd4f78cba10bc9458cd220),
  (0x1e3209104cde777c357a8adb4da6bad5a, 0x908bde09b4bdc26ace10c39a1c19acbabacd05d239b298bda69cdedc08bfd83),
  (0x7bd3c66af4f16, 0x2a27bd8e369d16dbdfb76569be99af1a93564de6afbf156a36936a2b66acdc19ad0f0ade21e69a38f8acbb98adbb68bda6904b80447bbc05786923576c4369bf869cb35235b4f9deba678cd848cd061cdedc0defdbfbcd0d48bfd8368cbc137b9f9047d6e237be8378dbd),
  (0x3de9e3357a, 0xb80abd8d68aba7a47ac7d78adc27ab15b37a9f89cd05fcdedc0defdbfbcd0d48bfd83047d6e69cb3537b9f9237be8378dbd235b4f),
  (0x1ef4f19, 0x9768bbc6bde9437ab2c0abd151abcdc3defdbfbcd0d40abd5137b9f937a9f8047d6e237be8378dbd8bda69),
  (0xf7a6ad1bc9a746ae, 0xb285694e356c4d656a4de8bcbad578a8e235b4f78bdc4),
  (0x3deaaf66f6, 0x1bb69ab32569be9356dc53584a158c36757c66869cb353576c43789f637c2ec37b2ff2372fa47bbc0235b4f78c2a9bce0bc68c3b968bbe036bbf07ab2c06ac3c36bc2abdefb3dcdeaf58bcbad9ac2f279ab8d9aba56bcd0d367bbdf78bdc47ac2c1),
  (0x7bd024eaf7159, 0xc457bd09d48d8fabde9c78de1f5bce0bcabd151defb3dcdeaf5bcd0d367bbdf8bcbad78bdc437b2b32379f837adc6),
  (0x3de812357b, 0xc347bd09d4ad904bde245ade0f68afcca8add1278abbd8abdc737b2b3378be82379f837adc604a81047abc3defb3d7ac2c1cdeaf58bdbaa8bcbadbcd0d3bce0bc67bbdf78bdc4048d6d),
  (0x3de8123be123822f66f48f7, 0x8bf0455c95de4144575565794d257a4ce357c5b57b2b056a4de356c6956919b69bc5c9ae0e2369bfd69abdc6ac05d9ac05aaef8deacd8d9235b4f78c2a9489c61cde9c9bcd0d37ac2e87ae2c437ac5f7ab15967ac6448a55b4abb82abcdc879a320379c5e79bb8848b8f5048d6d8bcbadbce0bc67bbdf78bdc4)
]
private def learned32 : Array (Nat × Nat) := #[
  (0x3de8123be145ec6fb3c047479ba3d95ae736, 0x8bf0455c95de41445758d5794d257a4ce357c5b57b2b06ac02caceb969ae1af9ac1c1235b4f48b8f5048d6d8bcbadbce0bc67bbdf78bdc4),
  (0x3de8123be17ada2f637d9e023a3cdd1ecad5, 0x8bf0457ef5de41805791357a4ce357d0057838aace02b69a1529ac1549abc6039adca56a4de356c69235b4f489c6148b8f5048d6dbce0bc67bbdf78aa7a8ab157abcdc88bcbad78bdc478db94),
  (0xf7a048ef84df2f7d, 0x275ace02b6acbf49acbdc36ac5d69abfd6ab15d369c5c56ac7867dcfe69b19b3564e3569dcb47adc979a320239a05379c5ecef1e539d60d79bb888dfccc79dbc79bcb9778db948de8fa7de8e845dc8237d66148dc4547d57447bbc0235b4f78c2a93783837ac2e82379f937ac5f7ab15967ac6448a55b4abb82abcdc848b8f5048d6d8bcbadbce0bc67bbdf78bdc4),
  (0x11b123157acdf3d6de38f7e58e23d88e935a, 0x4e3569294356c6269ebf656a15d369c7a57bc5b6abc5d69a1523574ce36abf49abc6057a4986acbd939a1c1acd05a48a55b4abb82),
  (0x7bd02477c26f9, 0x4de356c6956a2b056919b57bc5b69bc5c3574d26ac05d369bfd5794a8acd36069abdc9acdcd79abcf239d5758c53147a7cd4797cc089d5458dcbb3584af458c1048d4fb9bc19679bb877becd208b9408df1e658b9b44bd9089bda5fbef07d78d299bde09d7bddcc7ac2e82379f9235b4f8bdbaa8cdba178c2a904b80447bbc0489c6137ac5f7ab15967ac6448a55b4abb82abcdc848b8f5048d6dbce0bccde9c9bcd0d367bbdf8bcbad78bdc4),
  (0x3de8df0ad5, 0xdc56acae8356be978c2a978bdc469cb35235b4f3789f62372b3),
  (0x3de8123be1, 0x34f78dd876bd0a0bdea5f8dfb9256b3e89bd18d9bc19b569dcf69b381369bf83789f669cb352372b337bdce235b4fbcf0af36bbf06bc2ab67bbdf78bdc4),
  (0x3de8122ad4, 0x1d4cdfaee8efb0bacd40978ebd26acbf46adbf3ade01336ac5d9ad29a6ab15d69abfd56ac7867ece3369aed3564e3235b4f8cdba178c2a97bd8e2bde0a647bbc047a7cd08b93dcdeb3ddefdd0bcd0d37ab15967ac6448a55b4abb8248b8f5048d6d8bcbadbce0bc67bbdf78bdc4abcdc8),
  (0x3de81226d4, 0x1d4cdfaee8efcbcacd49858e48457a4ceade013357c5b9ad29a57b29e69abfd69dbf78cdba178c2a97bd8e2bde0a647bbc058dcbb8dfb9078da68bcf0af3584af58b9b2235b4f7adbc27acbc347a7cd08b93dcdeb3ddefdd0bcd0d37ab15967ac6448a55b4abb8248b8f5048d6d8bcbadbce0bc67bbdf78bdc4abcdc8569dd1),
  (0x1ef4091, 0x33878eb0bade0158ef1d46ad29fcdfaee57bc5bacda593574d29ac1c19ad1b75794b539ac609ab15269ac65369dd256a4de356c69569dd179abcf239d574797cc089d5479bb887bd8e258b9b208b93d9bca5dbde0a6cdeb3ddefdd048a55b4abb82abcdc8489c6148b8f5048d6d47bbc0235b4f8bcbadbcd0d3bce0bc67bbdf8cdba178c2a978bdc4),
  (0x7bd6f815af359, 0x33878eb0bade0158ef1d46ad29fcdfaee57bc5bacda593574d29ac1c19ad1b75794b539ac60235b4f8cdba178c2a958b9b27bdcf4bde0a637b2b3239d57089d5408b93d79a320379c5e79bb889bca5d48b989cdeb3dbcd0d367bbdf8bcbad78bdc4237d6e047dd3),
  (0x3deb7c0ad5, 0x1d4cdfaee8efcbcacd49858e48457a4ce357c5b57b2af69c3e326967dade01369adbb9ad13d9abdd456a4de356c698cdba178c2a9126d709bca5d489c614abb8258dcbb8dfb9078da68bcf0af3584af58b9b2235b4fabd2a67bdcf4bde0a637b2b37ac2e87ad2d337ac5f7ab15967abff68ace98ae24dabcaf548b989cdeb3dbcd0d367bbdf8bcbad78bdc4237d6e047dd3),
  (0x1ef5be0, 0x1d4cdfaee8efb0bacd40978ebd26acbf46adbf3ade01336ac5d9ad29a6ab15d69abfd56ac6267ece3369aed3564e3569dd548a55b4abb827bdcf4abcaf548b989bde0a6cdeb3d235b4f8bcbadbcd0d367bbdf8cdba178c2a978bdc437b2b3237d6e047dd3),
  (0xf7a48c4d6ab7ef7c, 0x97447adcd7ad2d37ac2e837ac5f7ab142abc151abd9c7239d578abbbd67abff58d627089d5478acca68acc63584af38d5e07becd208b9408af24558b9b43bdce1bef07d78d299bde09d235b4f8bdbaa378be837b2b3237d6e047dd3cde9c9defdd6bcd0d367bbdf8bcbad78bdc4),
  (0xf7a48c5f004a8ad5458bc709e4f17, 0x37b578d4469b0813574d29bd35b57955529b1a479bb889bcbb38aeaf4235b4fbce0bc67bbdf78bdc4),
  (0x1ef491869bd6fd162f1c, 0xc5b3574d257b2ae57956a25779548a98857838a8adbb678add8278d6b0488fa8deb9479abce48dc451272ba27b5f1129d6729a78726a3c96ad5f436d6943bd5df36bbf05694e3356c5a56b0896bd5ee23ad6504a9044adc3426b3be126d706bc2ab67bbdf3adcdfdefdd6bdfcd17bddd79acbdc78c2a978bdc437b2b3237d6e047dd3235b4f),
  (0xf7a48c34deb7eb1c, 0x2dd9bd08129b1a469b37b9bcb975784938deacc78ddd9457c9c04580d45ac095ab49fbce0bc7ad5f7abca6d7abd17abd07e9abbe137a5ec37d661acd05acde9c9bcd0d38bcbad129d6729a78726a3c96ad5f436d6943bd5df36bbf027ad661272ba27b5f15694e3356c5a56b0896bd5ee23ad6504a9044adc3426b3be126d706bc2ab67bbdf3adcdfdefdd6bdfcd17bddd79acbdc78c2a978bdc437b2b3237d6e047dd3235b4f),
  (0xf7a48c34deb7e8b1, 0xd44357cb6578be503580a257d6f58a45c1254b33584af78a2c85ad96558b95b78ddd945a5bb458c97235b4f8bcbadbce0bc67bbdf47abc22582db58ddda7ad5f737d66127ad661272ba27b5f123ad653adcdf04a9044adc347bddd79acbdc78c2a978bdc437b2b3237d6e047dd3defdd6),
  (0x7bd2461a6f5bf, 0xc095ab41e45a80d5de8bf045c9c457ddb1272ba27b5f1abca6d23ad657abd1704a90437a5ecabd07e4adc3445dc8237d661bdfcd17bddd73adcdfbce0bc37b2b3237d6e047dd39abbe1acd05a9acbdc78c2a9cde9c9defdd6bcd0d367bbdf8bcbad78bdc4),
  (0x1ef491869b82356b37c0, 0x2bace418cef1e57ac2e88dfa6b37ac5f7aba6d589c11abc41e58b41c5de8bf45dc82abd07e7bd088235b4fbce0bc37b2b3237d6e9abbe1acd05a9acbdc78c2a9cde9c9defdd6bcd0d367bbdf8bcbad78bdc457ac18357c98457822047dd3),
  (0xf7a48c34dd5eef7c, 0x49858d6277ac2e83584af38d5e037ac5f58b9b43bdce17ab298bde09d235b4f8bdbaa237d6e047dd3acd05a9acbdc78c2a9cde9c9defdd6bcd0d37ad0f767abff68ad0c8ad0f68bcbadbce0bc67bbdf78bdc4adeddc),
  (0x7bd2461a6e08d, 0xdc7048569abc16445ac095abdddbdfcd17bddde579c1a57ac1845782237b2b379c30e379c6648a55c8abbbd78ad128ad0f6adeddc8bcbadbce0bc67bbdf78bdc4378be879abce237d6e047dd3),
  (0x7bd56f84a157b, 0x620238d6938dcd827a2ee048dc78de1f57ac2c1defdd68abbbd78ad12378be8237d6e047dd37ad0f767abff68ad0c8ad0f68bcbadbce0bc67bbdf78bdc4),
  (0xf7a48c34def80af7, 0x2bace418cef1e57ac2e88dfa6b37ac5f7aba6dabcde0589c1158b41c5decc435d6a227b2ba127c9c4575555794d2357c63235b4facd05a9acbdc78c2a9cde9c9defdd6bcd0d379b317379c6648a55c8abbbd78ad128ad0f6adeddc8bcbadbce0bc378be879abce237d6e047dd3045ddf7bd08867bbdfabd07e9abbe178bdc4),
  (0x3de923135aabebef99f8d59, 0x2bace275cef1e56acbf48dfccc36ac5d78dbd88bcbadbce0bc67bbdf78bdc4378be8237d6e047dd3),
  (0x7bd2461a6f7c0, 0x35a278d6b78dacc127de0048dc78de1f5abc15d6abde26bd0a056ac6256bc5a67dcfe3564e35692af57bc5b3574ce57ade17decd537d661abd07e7bd088bde08d235b4f37b2b326b3be126d706bc2abdefdd69acbdc78c2a99abbe169cbf8369c6548a55c8abbbd78ad128ad0f6adeddc8bcbadbce0bc67bbdf78bdc4378be8237d6e047dd3),
  (0x3de9230d37, 0x4e3356c625692af56ab6857bc5b23bd533574ce08b9403bdce157addebde09d7bdcd1bdfde369cbf8369c6548a55c8abbbd78ad128ad0f6adeddcacd05a9acbdc235b4f8bdbaa78c2a9bce0bc126d70378be837b2b3237d6e047dd3cde9c9defdd6bcd0d367bbdf8bcbad78bdc4),
  (0x3de9230f7c, 0x360acd05d9ac1c16ac2b039ac6057bc5b9ab13b3574d2abd9c757949656a4de79c30e79a320239d578abbbd58d627356c69379c5e089d5478acca3584af38d5e056918d79bb8708b9408af24558b9b43bdce19bda5f78d299bde09d235b4f8bdbaa378be8237d6e047dd3489c619cd05f69c3b869bc5c369bfd69ade46bc2abcde9c9defdd6bcd0d367bbdf8bcbad78bdc4),
  (0x37c291d48b55f6af51bf, 0x1692ab62412ac67238d690488fa38dcd8),
  (0x7bd24626b6d5a, 0x1e5cef02c8dfcccaceb9678db948dede6abca579ab1cc239d57abd08039ad1f089d956abc5dacd05d36abf4bce0bc378be8cde9c9defdd6bcd0d367bbdf8bcbadbdfcd148dc457bdde537b2b3237d6e047dd348a55c8abbbd78a3748acbbc78c2a978bdc4),
  (0x3de92306af, 0xd6923861f0488fa38dcd88deb976bd0a09bc19b56bc5a569c69bce0bc26b3be126d706bc2ab67bbdf78bdc4489c6169bc5c369bfd69ade4bde976defdd647bbc048dc457bdde537b2b3237d6e047dd3),
  (0x3de92311bf, 0xc5b57b2b0357cb66acde70355709acb8c35947779ac6659b49e48a55c58d95f8abbbd458c1478acca379612589daa8afbaf39bd209bc1a41272ba29b62327b621129c6b238d690488fa38dcd8bcd0d3bcf0af67bbdf78bdc4378be8defdd6489c6148dc459bd081bdfcd17bdde537b2b3237d6e047dd369bc5c369bfd69ade456a4de356de8235b4f)
]
private def learned33 : Array (Nat × Nat) := #[
  (0x3de9230539, 0xd6523a5f204a9043adcdfade0f68add1278abbd8ab1f5abc1529abd1e39a1c1abd0809acde76ab37c6ac2b0578d0057bc5b3574d25794165decc435d6a3defdd64adc349bd081bdfcd156a4de356de8235b4f239a0539d60d79dbc737d6617bdde537b2b39ce02ecef1e58dfccc78db94378be88bcbad69c3b869bc5c369bfd69ade46bc2ab79c30e379c5e79bb889bcb978dede9bce0bc67bbdf78bdc4237d6e047dd3),
  (0x1ef4918, 0x904ade0f604a80b8add1278abbd8ab1f5abc1529ab558479c80037cab1291a429bdea79a320379c5e79bb889bcb978dede94adc347bdde569ade48bcbadbce0bc67bbdf78bdc4378be837b2b3237d6e047dd3defdd6),
  (0x3de80e2f17, 0x904ade0f604a80b8add12bce0bc378be8237d6e047dd3defdd64ad51248bdeb8bcbadbcd0d367bbdf78bdc4),
  (0xbcebce44a337d79ba2e66b6af5, 0x8b6045c9c5bc45245794b),
  (0x3dea37c255, 0x4e0125d6f56a2b02572ae57bd033574d2579ded9ac1be6ac3d026a6476ab09245bc8fabdda09ab152abc98369a3928abbbd78adec037cab79a320379d15256bee56919b9bd09548ac68278a2169ba86369cae489c6b12779226979b235b4f237d6e126d70047dd37bd09dbde98b8bdbaadefdd678db9427964879bb889bcb97bce0bc238d690488f448bdeb38bd1dbcd0d367bbdf8bcbad78bdc4),
  (0x7bd46f8de9359, 0x4e0125d6f56a2b02572ae57bd033574d25794165decc425668a35d6a39ce02e6ac02c56919b9bd09569c3b8aceb9669ba869ac1c32693f4369bfd29a64b69abe1235b4f6bc2ab38bd1d126d70cef98a7bd09dbde98b8bdbaadefdd6238d690488f448bdeb8bcbadbcd0d329b1a4129dee9bcb97bce0bc67bbdf78bdc479c30e237d6e047dd3),
  (0x7bd46fa6b0d36, 0xd6523a5f204a9043adcdfade0f68add1278abbd9bd0958ab1f569b1c9abc152378be8237d6e047dd3bde98b8bdbaadefdd64ad51248bdeb8bcbadbcd0d329b1a4129dee9bcb97bce0bc67bbdf78bdc4),
  (0x7bd14e66fb5bf, 0xd6523a5f204a9043adcdfdefdd64ad51248bdeb8bcbadbcd0d367bbdf78bdc4),
  (0x7bd46fa6b137d, 0x64726a3d06ab15d6ac27556a67c67dcfe2564e43564e3125d6f5692af2572ae57bd033574ce57a4187ac2e837ad1769c3e37ab159269654abc1f538ad1c8abbbd8acbb967abff78ad1268ad0c8ad0f6adedf15decc435d6a3235b4f38bd1d126d70378be8238d690488f47decd537d66129b1a4129deeabd07ebdfcd17bd09dbde98b8bdbaa37b2b3237d6e047dd3acd05acde9c9defdd6bcd0d3ace02b9ac1979bcb97cef98a48bdeb8bcbadbce0bc67bbdf78bdc469adf0),
  (0x1ef559f69dd5e8decaf8, 0x64726a3d06ab15d6ac27556a67c67dcfe2564e43564e3125d6f5692af2572ae235b4f38bd1d126d70238d690488f48bcbadbcd0d37decd537d6617bd09dbde98b48bdeb8bdbaa67bbdf78bdc437b2b3237d6e047dd3defdd6),
  (0x7bd46fa6b115d, 0xbed127c9c2786a10458bf35dcc45de41845794e57a4ce357d0357bdf37ac2e837ad177ab159abc1f58abbbd67abff78ad1268ad0c235b4f378be845d59e78db94abd07eace02b9ac1979bcb97cef98abce0bc69c3e326964669b0819bddf2bdfcd17bd09dbde98b8bdbaadefdd637b2b3237d6e238d690488f448bdeb38bd1dbcd0d367bbdf8bcbad78bdc4126d70047dd3),
  (0xf1704b1acc4a26b0, 0x80a58a4bc035cb6578be4),
  (0x3dea37d358, 0x4e4125d6f5692af2572ae57bd03357df52566031272ba56b0893584af27b5f16bd5ee58b46623ad655ad96504a9043adcdf3ab26b45ac91ade0f68ab25678abb68addf469c3e326964669b0819bddf2235b4fbce0bc38bd1d378be826b3be126d706bc2ab4ad512238d690488f48bcbadbcd0d3bdfcd17bd09dbde98b48bdeb8bdbaadefdd667bbdf78bdc437b2b3237d6e047dd3),
  (0x1ef51be, 0x8169ba869bdd152693f4369bfd379def69abe19abdf679bb889bcb97bce0bc38bd1dbcd0d38bcbad126d70bdfcd17bd09dbde98b48bdeb8bdbaadefdd667bbdf78bdc437b2b3237d6e047dd3),
  (0x3de8deb359, 0xcb6357b020355706ab092359477abd62459b49e2ab16958d95f12a786458c14129c6b589daa489da39bcb8879bd159bd09569ba865693f12693f429a64b69abe1abca57235b4fbce0bc78e2787decd537d6611272ba27b62125664456b0896bd61f38dcd88dedf726b3be126d706bc2abbdfcd17bd09dbde98b8bdbaadefdd637b2b3237d6e047dd338bd1d238d690488f448bdeb8bcbadbcd0d367bbdf78bdc4369caf),
  (0x1ef46f5, 0x4e4125d6f5692af2572ae69c3e357bd03269646357df569b0813584af9bd62c58b46604a90479bb885ad5f3ade0f29bcbb33ad62f8aeaf435a47238a26c78abbd5ab9628ab984abca6d7abd17acd12945ac9237a68648ac66abd07e79ab8d9abdf8235b4fbce0bc4ad5121272ba27b62125664456b0896bd61f38dcd88dedf726b3be126d706bc2abbdfcd17bd09dbde98b8bdbaadefdd637b2b3237d6e047dd338bd1d238d690488f448bdeb8bcbadbcd0d367bbdf78bdc4),
  (0x3de9a76af8, 0x4e4125d6f5692af2572ae25664456b0896bd61f38dcd88dedf726b3be126d706bc2abbdfcd17bd09dbde98b8bdbaadefdd637b2b3237d6e047dd338bd1d238d690488f448bdeb8bcbadbcd0d367bbdf78bdc4),
  (0x7bd1ac2b7ef17, 0x46658b4af5ad965358df545ac91235b4f378be8237d6e047dd31272ba27b62138dcd88dedf77bd09dbde98b8bdbaa238d690488f404a9044ad51248bdeb8bcbadbcd0d367bbdf78bdc4defdd6),
  (0x3de8d615bf, 0x81c045c9c458c1245756a58a9b148a9888adbb678adfb1272ba27b62138dcd88dedf77bd09dbde98b8bdbaadefdd6238d690488f448bdeb8bcbadbcd0d367bbdf78bdc479a320379df9237d6e047dd35794d2235b4f),
  (0x3de8d6157b, 0xc9c04581c45756a458c1248a98358a9aa1272ba27b62138dcd88dedf77bd09dbde98b8bdbaadefdd6238d690488f448bdebbcd0d379a320379df95794d2235b4f8abbbd78ad128ad0f6adedfc8bcbadbce0bc67bbdf78bdc4378be8237d6e047dd3),
  (0x3deaafa6b0, 0xb4e35d628045c9c358d4658d49745794e589a6b35ad087ab1595ab161abcdfd67abff25a35768ad0c5ad0fb8ad0f6adedfc5794d257a4ce235b4f37b2b3cef98abce0bc78dacc8df1eb278d6b1272ba27b62138dcd88dedf77bd09dbde98b8bdbaadefdd6238d690488f448bdeb8bcbadbcd0d367bbdf78bdc479e304379df9237d6e047dd3),
  (0x1ef5358, 0xbbd8ab98478adec48ac68037cab489c6b1291a429b6239bd095abcab869ba862693e3369bf869cdfa57bd03357dfeace02b9ac197abd07e38bd1d126d70cef98abce0bc238d690488f48bcbadbcd0d3bdfcd17bd09dbde98b48bdeb8bdbaa67bbdf78bdc437b2b338dcd88dedf7defdd69bc2be79b317379df9237d6e047dd3),
  (0xf7a, 0x4e0125d6f56a2b02572ae57bd033574d2579ded45bc8f489c6b1291a49ac1be29b6236ac3d09bd09526a64769ba866ab0922693f4369bfdabd35f69abe19abdff9bc2be79a32079b317379df925664456b0891272ba6bd61f27b62138dcd878dacc8dedf7bdfcd1238d697bd09d0488f4bde98b48bdebdefdd626b3be37b2b3126d70237d6e047dd338bd1d6bc2abbcd0d367bbdf8bcbad8bdbaa78bdc4235b4f),
  (0xcf9, 0xd2c7bce00),
  (0x120f1c6ae92b89e44b1, 0x34956a4e0578795125d6f),
  (0xd6271cbcebd662f7159bcfb4daf80d59bdf6f86b7c917, 0xd07359cb459b1a003581a2594d4578be5257e02278d6b127792579d3d2791a51291a479c19879bb889bcb025693e825664456b0896bd61f29b62326b3be9bd09578eb0b6bcbda69ba866ad0fa8ef1d978dccc2693f4378be826a6478df1de126d70237d6e238d690478df0488f447b58648b55c47ac7c2359ec38b631369bfd7bce00),
  (0x3589c72f3b17bbcfb4daf80d59bdf6f85228092, 0xb025693e89bc1a456b08929b6236bd61f9bd09526b3be69ba866bcbda78eb0b2693f478dacc8ef1d9126d708de1f08df1de129c6b047d6d238d692359ec38b631369bfd),
  (0x358de75e3179fbe035677c209348c34e26faf1c, 0x689379c5e2391a379bb882379f69bcb02378ae85693e856b0896bdc4339bc4978eb0b36bbf048d8fa8ef1d96bcbda78c35d8deb948dfb902359ec7cd2906acbf436ac5d7bce00),
  (0x1ac4e3979d7acc5ee2b379f69b55f2f817be, 0xbe93564de56919b56a1ef9bcb9737862b8deacc78de056aebf29bd09536ac5d69bc5c48b8f5048e04489c6848ae03ade094def00b78bd9c58d6273584af58b95a458c97457c992359ec369bfd6ab080),
  (0x3381be0, 0x1cefaf8),
  (0xd6271cbcebd662f7159bcfb4daaf97c0, 0xe07def08dbdee06cdf08c),
  (0x5e762f7be0, 0xb0b8ef1d478e33fcdfe07cdeb3d7bce00)
]
private def learned34 : Array (Nat × Nat) := #[
  (0x358bdf62ffbe1cdf5f05e34d389bd1cd95ae474, 0x360acd05d79abcf6ac369479585578cb878dacc47b97678f3268de1f7bde0959bdcda39b1a39ac1c179bb88),
  (0x117ddf0df05a70115, 0x95bde9409bdd9a08bd54),
  (0x1ac5efb17d8bfef8737d359be0bc69a7137a, 0x4de56ae0a356c6939ac60489c6148b98bbde0959bdcda39b1a356919b2359ec239d57089e0b),
  (0x6b17bede762f779f9acd5f2f82d38, 0x3e8569b0256b0a06ab092bdea5f9bd1969bce0c2359ec8bd2348beba7cde9b878c3337ce2826bdcc936bbf06bcbd378eb0b8ef1d9defe098df1e88bfba578bd9c7bce00),
  (0x179d8bd9c61a6cd39, 0xd700478df1263f447bc72269a86369bfd7bce00),
  (0xd62f7d38e5e75eb317b8acde7e6b357c, 0xe0dbdfe0869be0e69abe178bd9c38b631),
  (0xe3957aabea450a6c092, 0x16912a7862ab624129c6b238d69),
  (0x358bdf4e3979dabd45eef3f359, 0x4de56a1a1356be96acb2256919bbcf0aa57862637862b9bcb9778db948de8fa048e1048dc4a3ab16759bd0723a61829a61969c62a35947b239d579cd18059a49c489da0089d9339ad1e9bd194abde0f69be0e369bfd69abe17ab15c78bd9c38b6318ab15758d6273584af58b95a458c97457c992359ecdefe097bce00),
  (0xd6271cabd45ede2d79f69bcd6aafb1be, 0xbf46ac1ee36a65eace02b6ab15dcef1e556a38c8dfd873564e3047d6e56938a237be857862637d62d37862b78db942359ec68dca0),
  (0x23655e8ded15978b55f55aead4, 0x67f1254e4137d6c25a16125667c0488f15abd082379f648ac6235a6bc37838c3564e3),
  (0x3589c72af46f68bdbc58d67be1bcfb4de6b557d, 0xd0835acb35ab16312a16969c3e32ab62403581a126d6a238d690488fa48dc4a26967d3ababe2379f637869357838a569e1326840056a15d26a15e6abbd878dacc8dee122359ec67ad2b7ac15868ad3f8ab1577bce00),
  (0x1ac5efa71cbced5ea2f779f, 0x14656ac626abc733564e336abf456938a6acbd9578cb848a55b78dacc47b97678f32648b98b8de1f7bde08fabde14acd05a9ac15469a1529abe114abb8237a67937bd198bd2348beba778a38878bd9c7ab15c3584af58b95a458c97457c992359eccde9b8defe097bce00),
  (0x1c72f3b79ecf0b4e1a74ad4, 0xbe8237d6e37862b047d8778dbda8dfb936bc0be9ce17856b3e8),
  (0xd62f7d38e5e76af517b, 0xd0078d36157837c79b31456a4de356c69569e1669c62a579c6a9cd17f489da39bc0b669be0e369bfd69abe1cef0256ab0b59ab0b3bcee1538b63178bd9c2359ec),
  (0x2f3af19, 0xd6e237be80478df37867747bc7737bd197bce00),
  (0x5e766b06f25792b55af579e, 0xd878df1e378d356ace10c3bc0c19ac36f69a38a8acbb923b61339a1cc78ad80239d578adbb8089d9739bd20cef0289bc0b678cd84047d6e237be88cd2198bdbaa69b37b78be18),
  (0x78c3568de4af256ab4eaf3ef1d, 0xaa9bcb97bcfb228deacc8bcbad69b37b),
  (0xdf0d5eeafad38bcfa4726f5159, 0x1a339bc49239d579bd095089d56bde9c708a938),
  (0x22fbbe1abdd5f4de48f869c5e7de3937a, 0x3549bd09539b1a3bde245239c7f8afd81147d7978abbd8abe1b47958579bb8848d8fa8deb94048d6d047d6e237be8),
  (0x11b2f3b57b58e3568de4ad5, 0x93808a7d78abbbd479bca78ad8079b3618adbb89bce1c78de1abcee196bc49256b4db69b37b69c368356c69defe09abd15179ab8d9aba56578a8e47b8df78cd848cd2198bdbaa489c6148b8f4048d6d047d6e237be88bcbad78be187bce00),
  (0x2f3a09137b2b62f3ef17, 0xbf036b2d76bc2cc6bd0a07ad8dcbde245ade0f68afd818add8047ac7d8bdbaadefe098bcbad78be1867acaa),
  (0x179dabd9bc95b179f, 0xbf036b34f6bcbda6bd0a078daccbde9c78de1f58abbbd78ae1edefe098bcbad78be18abd151047d6e37a9f8237be8),
  (0x8d8d1cbced5ed6386f2, 0x26cef1e39bc3f8ace11269bbfa56a38c36938f8acbb978ad808ad0f368ad42ade27a5681ed7de8e88dfd878deacc47dc6e7ad2cc78dbda6bc0bebcee1f56bc5a69a1c73564e3569e1d48b8f467acaa048d6d37a9f8047d6e237be8defe098bcbad78be189aba566acd1136abf56ab40b67dbfeacd128),
  (0x71cbced5ecde779e, 0x904ade0f204a80b8aeaf478abbd8ab98348a568037ca912b0c22bc625238d690488fa4adc3648dc4b3bc0c1defe098bcbad78be1823b66c37bd198deb9437a2fa7ab36278d62b2379f67bce00),
  (0x38e6f84de6f179bd1ce4de937d, 0xcab03780b1291a404a90429b6234adc35ade0f28aeaf48deb9478d62b2389fd38a658),
  (0x71c37c11c1af57be23912c55a8070, 0xa056b66d6bd61f2564e426b3be125d72126d73),
  (0x6b138e5e76af6f17, 0xa06bdc3156bc3f4ad9044ab8fb04a80b037e233564e356937b69b0959bde2237967839b1a379bb88257be52389fdbde245ade0f29bcbb3578d4438a6588afcca8aeaf437bd198bdbaadefe098bcbad8deb9436bbf06bcbda239a0239a61c37a2fa7ab36278d62b2379f679ab8d9aba56bcee21378e2058d6273584af58b37a78be1857bd2668dca02359ec7bce00),
  (0x11b2f3b57b8dfbd60db379f8acabda6f4093, 0xc5a3564e356b0a05692f86bdc4369be1b48d8fa48b8f4bde9c7abd151defe098bcbad78be18),
  (0x1c70df04706bd3d62f7caf625881c0a72472, 0x959bd62369b2f8569e23),
  (0x358bdf4e3979d, 0xd69238e2629b1a4129c6b037568048e259bc36179b3172572e4379c6657ac63489c68bde9c748a9838abbbd78ae24bcee217acd1837a2fa36bbf07ab3626bcbda8deb9478d62b2379f6378e2079ab8d58d627abd1519aba56acd1283584afabce17defe0958b37a8bcbad78be1837bd192359ec57bd2668dca07bce00),
  (0x6b1df0c5ec0e19bf69b9bdc95d159, 0x98c48cc528cdba17ac11d78cd24acd9c8578b6a67abff8ac26178aa7a68ad3f),
  (0x6b1df0bc600e19bf69cb4dcdee4ae, 0x4e4125d7256937b257be5578d4478abbd8abe288bcbad)
]
private def learned35 : Array (Nat × Nat) := #[
  (0x2383c79e7757b23b11d26b691a, 0x3369ab1ccabe13779a32039ac553abc57379c51),
  (0x6f8737e71d3583cdd1666f3, 0xbbd78ad318ab9588ac10358a4b968a6b8abc0b3acf9503587f435a7f59ab9477ac110035cb6457c9c27ad66268c01127bedacecde126cb52785d05794d257a4ce5ac1243ac12704a7fa0457f7135d5f23cd5e2359f1acd98fbcece004c90935c4284acc3b3bc0e14cdc22cef036bcd9b878db948decd858c4a7578be478cba18cd5d45cd96845c5a748cc5438c5cc3cdce27bce00),
  (0x37c39bf38e9ac1e6e8b3, 0x894045d71457c9a2356c4237be8378e2b145a2e58c4a7578be478cba18cd5d43cdce2),
  (0x37c39bf78d9ac1e6eb174582bd6f3c471, 0x1198ac90a68ac9078abbd45aa328ab91e5ac122abc0b3acd94435a67a9ab90c0587ee0ac7bf145c9a37a9f8057d5c578be4),
  (0x1be1cdf9c74d60f37, 0xbed127c9c2785d00457f723cd5e04c90945cc864cdc22378be8237e2dbce99d579be357b4ca457c97589c1458ac1258bc10458e2ccef03678db948decd878cba18cd5d43cdce2578be47bce00),
  (0x37c39bf78dabcde6cb15, 0xbe8378c86237d5c45c9680577ee5cdc05058d8f9afb899adb8b),
  (0x78d9ac0518471, 0x894045d71457c9a2356c4578be4),
  (0x1be1cdfbc6cd60f36, 0xcb61273210357f42795d13584bf23cd5e2359f104c90935c4294cdc2379db839deb9a8cfccb379320378be8237e305cd968145a2e45c5a7458c14589e2f3cdce248cc5858c4a7578be4),
  (0x2340af5df0bcdeaf8b18, 0x8fbde1fe9ab4b58bd22d79db839deb9a),
  (0x2ded167be18df9acc11ab19, 0x8b8bcf0ae45b5b18bcd27),
  (0x11a0df0c5f5eb9159, 0xf7ade1fd67abff8ad25668ad3f),
  (0xd60b1b5bda2cc8e11a02366f8737ef375adc70637e251, 0x8b2acf10445ac918acd3178abbd8abe347adc2437a2fa7aba6babde328bd22d58be33045c9c4574f14cd90904c7f4035cb6378be85794d279db839deb9a589c0d35848c58d95f),
  (0xdf0bc6d1766f38ad22dd33a46d, 0x5bacd8b0cde9095ac46904c7f735a9ef045d71),
  (0x15eb19cbce4568d6f9be, 0x46d5acd0979bb86acd05b9beb749bc054),
  (0x66f9eb26f7, 0xd19bcd05337b679abcd357bce00),
  (0x19be45d9bedebf57b8bfd5f95eb19c, 0xcb1235d7167c06735ccc20458bd7cdcd3cdf049bef06c5cd06a9ab99279e1ab79ab8a9aeb73),
  (0x37b246c4e17a06bdd5eeafcf1a, 0x637238d6926b3aa0488f938ccd7126680cef02426a1356be136bef06d6abbde8ceb9b),
  (0x1e2cf1b57b34dcd5c46c, 0x38a578d245694e33574ce),
  (0x19be37b3d64df357e, 0xbe45788953579ec045d71235e3b356d2267c0677cdcd3cdf04969a130bef06c57a94d9abd38457c1a78db9439a1af239a04579e398de0669aeb7339c6108cdd1379cbc878ce3a45cc8748cc53137a28bcfcd037c66b7ae2c46bc057abc05378a6858beba778bd328bc055bcdd19378be82379f97bce00),
  (0x8cea46c8da8b1, 0xb3ddef8facde8f88deb9404881b78d89548d539045d71578be43579ec),
  (0x2afef1a7aec56411aaf75dfde70e6f9be, 0xc6569a0f0369bfa48a59d9adc8369bbddabd093ade99b45d8bf9bc054bde059defb3d),
  (0x55eeafef1a7acbd6deba4768aca46c8da737, 0xc9bdbd7bde99969b3ebabd14e26956369a11678dacc3abc8a48a5a99acc88acd99a8de1f945c8bcdef98ccdee3e8ceb9b248a0c045d715de417bcd9975cd43058c4aa126d5d05791057ac18457e3d8cdba1),
  (0x55eeafef1a7acbd6deba47638a456523646d, 0x1cc23965a9abda739ae3f238d5a05891e589c1458ac124588a458c4aa57ac18457e3d045d718cdba1),
  (0x78c11b1eb315b358a3db382f1c6ad55f77c0d39, 0xc783564e356a11f56937bacd1d2578ce48efb0b78e33dbde00c9bdbd7),
  (0xf5b8ade6ff38359d, 0xb0b8ef1d278e33e),
  (0x37c2d5b48e935cf3b1bf, 0x63638c633238d6938dcd80488fa),
  (0x1e34f59cdf5e72b384d7, 0x3d625668a37968656a3695691c779ab8d578d009abb9578db948dee433574ce57a4175decc435d6a535c6a7235e40abee3a3cd5d3137a2937c6658ab263defb3d7ad2e07cd06767cbdb7ac2f3389ca538a38b37ae3878a38878b3756bc05769abdc9ac05a23aa083ac05e2379f637836dbcf108acfcc748d53948cc4f6ac05d36abf56abbdeabc0538cdba17bce00),
  (0xf1a7ace6faf3959c, 0x1c89abb9526956e8de8fa489d8a048d6d047d70abe1351263d926ae4448d539148a3c48cc4f69abdc6ac05d9ac05a8cfb998cdba1defb3d9bc05436abf56abbdeabc053),
  (0x24fabdcd68520f377df3c6b3c0f59, 0xc65369bfa69a1bc69bbdd2695949bc02647959048a8f0bce27947a8d58ab263048d6d047d7078b3757bce00),
  (0x1be1127d5ee37d9e07ad025da6f37b, 0xd808adb7978abbdade9048ab8f04adc3048ac659be06f369bfabef02969b2e2bceb9767ad75048d6d047d7069d16f269a1c9deb98),
  (0xdf0893eaf71be6bec5ec12f79f, 0x904ade0f64adc318add8036bbf078abbd6bc2768ab1f567dd787de8e847dc6e78db94047d70),
  (0x1be1127d5eeb3f1be79bb5f5236f1a, 0x1bc26956e69ae47489d8a9bc026bcee4804a8107ac8da47abc57abe46cef8f9148a3c8bc2358ceb9b8cfb99048d6d9acb96147d7c7de8e847dc6e78db94047d707bce00)
]
private def learned36 : Array (Nat × Nat) := #[
  (0x66fab3ad5a127935aaf757d8df3cddafa91b, 0x8358b37a8bd21978be18bdf0ee57b952bcd03aadf8dd457c9b9bc2e27ad0f77ac8da1457b169b182ade90447ac7945ac9014aa402693d104a8114adc2f68a3cd4acc3869c05f08a2498ae20b9bfb7268d21068c0619cdba40acd508ced858cdd8478ce49cdf8e647cc70defb3d67ad75048d6d047d707cd06767cd77ace1136cd06926c3d27bce00),
  (0x1279b5c9ac4d8abdd5f77c31be79bcde91ef9be, 0xec8add80adf8dd78abb97ad2cc8ac1e38ceb9c6bc0bfcef02648ce4abcee486bd0a1ace1138bcbadbde27b6acd1178be187bd2a7acd05abcd0547cd06767ad7567cd778dfd877de8e847dc6e78db949ac1a604a810047d707bce00),
  (0x49e6d726b6f8637d9bf, 0xd7f78abb68ac2598ad1fd68ca1bade0fa2681dc6adc2168dc1f6ac1204cd909acd94404cd600acd508cf1da78cb9b8cd1f88ce1f98dfd8778db94047d70),
  (0x49e6d726b1362af757ddf0c6f9e6f37a, 0x1e3cef0268acbbabce279ace11348ac7c7abbc56acd1147ae4bacd05a9ac1a68dfd877de8e847dc6e78db94047d70cdee4c),
  (0x93eaff35814866fa6f68f6, 0xbfa69bbdd369c7a78cd8469a1c88cd0652695948ab2634795907abbc579ab8d78bd828bcbae047d70),
  (0x48d5ef7c33be9ac025da704d4, 0xd808adb7978abbdade9048ab8f04adc3048ac659be18669d16f69a1c8048d6d369bfa),
  (0xd7b79c3ce8d5caf4, 0x4db2359ec56b30b357312),
  (0x49e4d6df0bc766b19be9bdb5ec12e4d5, 0xc9a145a2c45750f58a253579e50237be8378c324ad9048ad1e4356c6979c8d4ade0f1adf0ea79b8d29ad8d15691c79cd05f29a79947959469a79a69ca1d79dbc7147d7c8dfd8779ab8d489d8a048d6d458c14589d900587ed078d59047d70057d5d),
  (0x24f36b93589b157babed5ff7c31be, 0xd7f78abbd8ac05b8ab065acd8d98cdd847ac2e278cbdd69be4f269e5104a81047ae4e6bc0bfbceb979bce4dcdee4c79ab8d147d7c9abb959deb9878db94047d7067ad75),
  (0x3c8516246d, 0xbe45788973579ec045d71),
  (0x4dec123be18dfa3d9a6d5bf, 0xcb857836a56b4db3574ce235e536bc057cde9c8acd1169acc5548c53939a1b7bcd3618cdba1239c7f356c6979b31a78cd86457c18147d7e4797e45691b179ab8b8cf1fd57a99b78f32507a9299ada5c489d8a48d8fa048d6d7abbc58ad24e7adbc278dacc8acbba48ac7c),
  (0x15be2363c69e3c47048e2bd08ec736bce23d9af79be, 0xe2a9ac1c123979127966779c30b56b4db356c7856a0f96adc4236abf56abbde37cc46abc0537cd06767cbdb48c5398cdba1),
  (0x1be1adf11b1e34f1e79011c122891c57a11d9a74afa39b5e711ecd7b, 0x4db356c6956b28956917b7cd3279cda60cdee556bdbef36bc5048c5398cdba1),
  (0x37c246c78f3c8233a47048c2469eb647657d4d76f38d7a, 0xc86abc5dabce2a36abf3239d576ad288089d5279cb859ac11756a4de7cd32708c9419cda60acd324356c5acde057cdf03c56b0d8),
  (0xdf0d6f9eba46c358abce6f6091, 0x941cde05308c7c4abc8d547ae566bce57bcde2739ac487bd2a09ad0f057cc4d69cc4e37bc5323a67b7ac2e87ab2fa69ac6548c53937ac4448a53548b537579c6a48d8fa489d8a048d6d4adb7a78ece478fcb88cdba12379f63786928bdbaa78bd3c38dcd88deb9478dd00369bfa69bbdd78cd247bce00),
  (0x6f848d86b15799b55af79bf, 0x4db56b289356c696bdbef56917b36bc5057cc4d69cc4e489c597cd3279cda6048c98c78fcb88cdba178cd24),
  (0x6f855e71bf2383d755ecf58, 0x30027a620127d6b238d690488fa48dc4427879537a2fa2572f738dcd8),
  (0x358bc688e071c6bdd5ee6fa0929ce94d95aa914, 0xe5079b62c79cd16356c6937932079a3769ab1cd129c6b579c6a),
  (0xdf0d6f88d86b1579a3de6bad7b, 0x4d42591c025779559ad06278d6b359cb4127792579d012791c479c1b91291cd79db839acda19abd9f9deda6489e5b5693f256a0f96ad61e29a62203581a238d699cd17e0488faacde4548d53326a3d9abd092126d706abbde9bd095047e5869bbddabc053bde0529bc054cdee59bcdbdabcebd378cd2478ece438dcd87ac2f37abe5a57ad027ad0f767abe278ad442379f63786928deb94369bfd69abd678dd007bce00),
  (0x6b167d1c71af59be, 0xe277bd2a7bcd0577cd0677bce00),
  (0x37c2d5c69b245122c6af, 0xa5cade0f99ad1b156ac62569c69),
  (0x6f84d62af3cdf11c849c91a, 0xe5b0488fa29a62248dc489ad0f039a1c1ade3259ace2a7ad2d079c30b56b4db5694e3356e5e57ac63579c6a48a54b489c592359ec78ece42379f63786928acbb99bd09523965a389ca123a6526bd0a126b637bde3267bd2a77cd06778fcb86ad61e26a3d96abbdeabc05369a65438a6308adbb678ad449cd05f69c6352693eb69bbdd9bc054bcdbda6bce5d67cbdb38c63438dcd88deb9478dd008cdba178cd247bce00),
  (0xdf09ac55e79be23909395b2916, 0xf0ade3259ad6227ad2d029ae5b57ac63489c682379f6378692abc0539bd0956bd0a126b637bde3267bd2a77cd06778fcb869a65438a6308adbb678ad449cd05f0488fa48d53948ce5f5693e169c6352693eb69bbdd9bc054bcdbda6bce5d67cbdb38c63438dcd88deb9478dd008cdba178cd247bce00),
  (0x37c26b1579b5eda6c917, 0xf09ade5cade98847ac7c2359ec8adbb678ad44),
  (0x37c26b1579e6f88e424e, 0x4db56be60356e5e489c6848ae6169a6546ad61e2693eb26a3d92359ec38a6308adbb678ad446abbdeabc05369bbdd9bc054bcdbda6bce5d38dcd88deb9467cbdb78dd0078cd24),
  (0x1be1358abcf37c472, 0xe58ade3257ad2d056b4db356e5e69ac6557ac636adc4248a8f048d8fa489d8a048d6d047d70126e626bd0a126b6372359ec8abbbd78ad4438c6348cdba1bde3267bd2a77cd06778fcb836abf56abbdeabc053369bfa69bbdd9bc054bcdbda6bce5d38dcd88deb9467cbdb78dd0078cd247bce00),
  (0xdf09ac55e79be, 0xc489ad0f039ae5623a67bade32547a53437ac527ad2d07ac2e6acd05d6bdbef56b4db69cc4e6acc4f36bc50356e5e69ac6557ac636adc4248c539579c6a48a8f048d8fa489d8a048d69238e63369bfa36abf569bbdd6abbde9bc054abc053bcdbda57cd046bce5d7cd0672359ec78ece478fcb88cdba167cbdb78cd242379f63786928abbbd78ad4438dcd88deb9478dd00),
  (0x37c39bf0489cdaaf6f1a, 0x3769ab1cc79abcf239d574797c3089d5208c9418cdba179cb859cda60),
  (0x37c39bf6ad2470d5ef16, 0x11f56ac62acd9c848a5368acbb98adbb6),
  (0xdf0e6fd234f1635734dda7a6b1, 0x2877cd32778fcb857838a5694e357cc4d2359ec),
  (0x6f8737ef163572471234f1858a55f48d8d37, 0x2fa7aba6b2379f6357e67378a8e69dbf757838a369c658dfb9148a5368adbb637ac527ac11dacd9c88acbb967abe25694e3),
  (0x1be1cdfbc79e3491a23a11daaf735b, 0xd6e047e65237e2a39ac5579cb859cda60)
]
private def learned37 : Array (Nat × Nat) := #[
  (0x11a37b55fd63c8b0, 0x2fa237d5c7ab4820577c657ac1857bc177bce00),
  (0x6f8737ef163572470daf19d, 0x2867cd32757c7c278fe53457e6a58e8a93579ec045d71235e6869a1169ace69abe137abd14e3abc57abc0c823ad55239d576abc5d589c0f458c0e08a7c8089d5237ac5248b54c78b37558c9b58bc0d208c94148c98c78c35ebcd9b87ac11dacd9c88acbb967abe278dc4c78eb0b8ef1d98dfb917bce00),
  (0x1be1cdfb56096271656a11cab7c090, 0x90904cd5e4cdc2123c5cf6ad0f956a6532564e426a3d9125d6f126d703cdce236abf5),
  (0xdf0e6fde366f6abdb56096315d38b1abd5a8470, 0xf96adc2156ac784cd90947a8d504c7f9047e6cade1fd2389ff8cfccb38c63f7ab2fa378be847cc7136abf5),
  (0xdf0e6fde366f6abdb5615e44b12362bd9a6ef16, 0xf9ade1fd6ad28d56a38c8cfd8637c9fa3789f6047d6e237e6d56938a356e3b38a38b8adbb67cd97747cc7136abf5),
  (0x1be1cf0d5fda6d15d9ad8245338f1b, 0x1cc239c7f39ac254798d09ad0f079ab8dade1fd9abb9d8cfd868ced9e147d7b),
  (0x1be1cdfd5fda6c6d778b024522c99c, 0x4f248de6b8cdba178ce6f356e5e6adc21cef0368adbb6489d89048d6d9ac116acd9c88acbb9),
  (0x6f8737f57f69b3561e2c091, 0xc6f39ae6547c7f978cd6004c9094cde7048a8f0048d6d36abf5abc0c8bcd9b88abbbd9ac116acd9c88acbb97bce00),
  (0x6f8737ef5b9add5ec8e0f1a, 0xe6923a67b23968937ac52379c5178eb0b48c98c8ef1d78cdba18cfb99cef03679cb859cda60),
  (0x37c39bfabfb4d9e2c470, 0x1cd129cab29a5d20377f623cd5e04c9094cdc2539a1cc379d339ad0f0239a0479ab8dade1fd39c6109abb9d8cfccb37c66a8ced9e78ce72378be83cdce279cb859cda608adbb67ac11d67abfcabc10bacea5b9ac116acd9c88acbb9cef036),
  (0x1be1cdfd5fda6cf16, 0xb9d8ced9e9ab1c678cbde6abe71047d6e237e7369bd2f9bc1a6abc10bacea5b9ac116acd9c88acbb9cef036369bfd),
  (0x1be1cdfb459e2e091, 0xd500ac94478cba1acd1198cd2468acd7f8afd81),
  (0xcdfef85a2cf17, 0xc3b78cba14ac98f8cd246acd1198afcca8acd31378be8237d6e047e75),
  (0xdf0e6feafed36, 0xe7678ae7468abfb),
  (0x37c379c379c6826f8d38, 0xbaa78bd328bd1fe8bc0cebde09568bbf9),
  (0x6f8737ef1b8ad345da6e472379b4e5e30f5b, 0x1ed68d5cd5687a7268c01256e29126d700377f6047d6023cd5e04c909357e2e4cdc2238d1f078db9423aa088de1043ac600acfccd3cdce279abd037a68578abb9),
  (0x6f8737ef1bace4568de6f18, 0xd71235cb20458b235acbd5ac12369d16f269646acf10438b6328de1f038de2e357d2457837b569a6567a11d7ace798bdbaa79abd078abb969a1169acbbb45ac902389fd38a11a9debb18afcc668a11969be788cfccb9bdb7cbcd9b87bce00),
  (0x37c39bf78dd6722b46f3, 0x30127ad66268c01127bed126d702785d004a7fa047d6023cd5e04c9094cdc2278db948de0ae68b0cebcfcd08bcd3237b67778be7a7abd3537a6853cdce24acb7dabc0c78aba7a78abb9bcd9b87bce00),
  (0x1be1cdfbc6eb3915a, 0x2875694e357c6682359ec69d16f356d42357e2e26938769b0955681ed38d1f078bd82bde1098de1048bc0ceacf8db68bbc6abd14368dbbf7ac11e7ab8d537c9fa37a9f8047d6e278691237be8378e7b9debb1abc0c72389fd8afcc68aba7a47ac7d79abd038a11a9bdb7c68a11978abb9bcd9b87cd97747cc717bce00),
  (0x1be1cdfbc6de2c6f2abdb561a6e6b1, 0xe6e25779f57ac635786922359ec37a39048a8f0048d6d047d6e237be88abbbd),
  (0x1be1cdfbc6de2c6f278c55ecd62d37, 0x285abd08f6abe7d9abbe17cd97747cc7167cca837c9fabde1fe8bdbaa8cfd86047d6e237be8),
  (0xbce1bca77c99cadf3564d62d36, 0x4de56a37c356be978bd8256916d8bcb7869dc209ad0f0369bfd047d6e237be82359ec578692),
  (0x1be1bce3c6cde4d1c4ce3c5aaf46b1, 0x1ed5686728de0ae68b0cebcf8e18bcd8247bc77356e3b78bbe169ae7f57a38d2359ec37b9f99deb9aade1fd8adbb68cfd86047d6e237be89ab0c66ab0c87bce00),
  (0xdf0de71e366f268e2671e2d57a, 0xa2e58c4a7145e30578be4357e80458c14589d8e9ab0c60587ed078d59047d6e057d5c237be8),
  (0x1be1cdf91c4d60f1b, 0xe2d58ac12bce282579c1a458a2e7ce8e745789458c4a779ae31145e3047cc71cef036047d6e578be4045d712356c47bce00),
  (0x1be1cdf91c6af66b0, 0x8fa48de6b78ad8136abf58af2468de1f96abbde8cdba18ceb9b78ce82356cb7048d6d047d6e),
  (0x1be1cdf9bc9e346d7, 0xe66356e6b6ac36d48d8fa8de1f98ceb9b048d6d78ad818af2468cdba1047d6e237be8),
  (0x1be1cdf9bc88d8f1a, 0xbfd69abe1369c4e9ab0c669c17babcbde569ae86abbf56acbf436ae8448c8f978b3758ceb9bcef0369cda60bcd9b8048d6d047d6e237be87bce00),
  (0xdf0e6fcde46b1, 0xba39ab130abd0926abe7fabee77bde1fe69ae7e8bdbaa78bd828bc23cade1fdabce818abbbd8adbb678ad7f8ace7c68dbbf4cd909acd9449deb9a7cd97704cd600acd508cfd868cdd9d47cc7178ce852359ecbcd9b8047d6e37c9fa237be87bce00),
  (0x6f8737e6f2, 0x3277cd28678fe5357c7c2457c1857a7c508c9417ac1588cdba1045d71abce8378ce822356c4357e86057d5c237be87bce00),
  (0x1be1cdf8468d60af4, 0x28657c7c27cd327045d7178fe532354d2457c1a),
  (0x1634b1879bde79eb2af5, 0xb3abc4aa9ab4b557a4d0)
]
private def learned38 : Array (Nat × Nat) := #[
  (0xdf0e6fde3557b, 0xe67356c6269dbf756a11f369c656acc4f69a11636abf59ace696abbde78eb0b8ef1d78cfb9948a55c48b54c23968923ad5508a7d208b7c98abbbd357e88579e897ab2fa37ac527ac11dacd9c88acbb978acca67abff68acc68af246bcece03bc0e023b66c37bc53bcd9b8cef03679a320379c5148c98c79cb859cda602379f6378e8758b4ac8bc23558c9b508c9418cdba17bce00),
  (0x6f8737ef1a, 0x32778fcb87cd28857836956a4de356c6956917b69cc4e6adbf36ac113369bfd36ac5d26a66f69abe16ab0c89ab0c6abce8a57cc4d2359ec357e88579e897ab2faacecde37ac523ac126bcece07ac11d23ad553bc0e0acd9c808a7d279a32023b66c8abbbd8acbb967abff58b4ac08b7c9379c5148b54c37bc53489c5978acca68acc658c9b508c94148c98c8af2468bc23578b3758cdba1cef036bcd9b879cb859cda602379f6378e877bce00),
  (0xdf0e6fda6cd3d, 0x3f4126d702695ce047d6023cd5e04c9094cdc203cdce278ce8b369bfd),
  (0x37c39bf358cd65ab2d36, 0xd6f047d6d1254e0048d8825665b489c6956916d69de8c3564de56a37c78bd328bcb789ad0f0bcd9b89deb9a2389ff38c63fade1fd8adbb678ad318ace7cacd98f4acc3b8cfccb378e872359ec257be5578d2478ce8b389d407bce00),
  (0x1be1cdf9ac66b2d37, 0xc01126d702685cd047d6023cd5e04c9094cdc2268d1ed78db94568d3a8de0ae68b0cebcfcd08bcd3237b677356e3b78bbe13cdce2bcd9b878ad312359ec57ad257ac2f18ace7cacd98f4acc3b378e8778ce8b7bce00),
  (0xdf0e6fcd63359, 0xa5f9bde78bde09269b3db6abe8d69ae8eabdba3bcd9b88cdd9d8cfccb78ce8b378e877bce00),
  (0x6f8737ed36, 0xd710458942354d2457c1a57942b79ae31578be4357e8f9ab1309ad0f0abee775cd96845cc86ade1fd8adbb678ad318ace7cacd98f4acc3b8cfccb78ce8b378e87),
  (0x6f8737f359, 0xaebcfcd08de1f08bcd3237b67738de2e78bbe1357e8f2389ff38c63f78ce8b378e8779abce69ae907bce00),
  (0xdf0e6fcd6046c, 0x300127e357aba6b2379f6458c12589c1358a42fabd08fbde1fe8bdbaa78bd328bc23dabc0b3bcece03bc5eb37c66acef0369abe918abbbd5cd96845cc8658c4a7578be45bc4545ac46e57c4c67ac2f18de1f08df1de27a62038de2e79abce69ae907ad0f7ade1fd8adbb678ad318cfccb67abff68ad2d8ace7cacd98f4acc3b2389ff38c63f78ce8b378e877bce00),
  (0x6f8737e6b0, 0x4977ab2fa57ac1837a48e4578943589ed045d71235e9258d95f8de1f038de2e578be42379f62389ff38c63f7ad0f7ade1fd8adbb667abff68ad2d79abce69ae90458c1258a42fabd08fbde1fe8bdbaa78bd328bc23dabc0b3bcece03bc5eb37c66acef0368cfccb9abe918abbbd78ad318ace7cacd98f4acc3b5cd96845cc8678ce8b378e877bce00),
  (0x37c39bf, 0x90904cd604cdc24047e6c37ae6e6ab28567cd22356e3b56938a257be557ad25578d242359ec357e93abd08fbde1fe8bdbaa78bd3238ad378bc23dabc0b39abe9169ae907ad0f7ade1fd8abbbd8adbb667abff78ad317ac2f168ad2d8ace7cbcece02389ffacd98f3bc5eb7cd97738c63f4acc3b8cfccb37c66a47cc7178ce8b378e87cef0367bce00),
  (0xcdf3c6d5ec6f7, 0xbad8bc21878be18bcd0549bc2e269b1855692e57acd18acd05b8acd3178abbd69c05f8ab0659beb749cdba48cdd13abe133378be87abe382379f867ac19),
  (0x337c46cabebc6d5ec6f3, 0x677cdcd367cd22cdf049356e3b8beba7bef06c69a13078ba69abe0658bd2328abbbd8adbb69abba378a6858cdd1337c66a37ae95),
  (0xcdf0245eb6f17, 0x5bacd8d98acd7f47ac7d),
  (0x19be23655f5e36af6, 0x498beba7bef06c78ba69abe0658bd2328abbbd8adbb678ae977acbc4cdf8e69abba368c0617cd0688cdd8437c9fa047d6e237be8378e9637ae9547cc71),
  (0x15e519c9bf67015aaf18, 0x6fbef04969b37b8beba7),
  (0xdf0abc9eb959d379a56e338097, 0x3bbcde188bcd3278be99569a6567a0f7ade904cdf9024ad5134cdb759beb74cdee94),
  (0xdf09ac6afaf1b, 0x3bbcde188bcd3278be99569a6567a0f7adecdf3ad5f8cdfcdd3ac5fa23ad6504ae9a58c0629beb748cdd134acc3b378be82584c02379f8acd05c125a147add0237a6817acd2557ae982359ec257be5589be7578e64cdee94),
  (0x37c26b178d1bcda70cf7, 0x1a429b5f2129d6723ad6504a9043adcdfade0f64adc32bce0b678db949bcbb88decd8bcd05738de5d6bc36a9bd09529a78856b4dbbde2c28ad2de79abcd27ad47356d4178abe27afcc57add0b2359ec578e648bc2357bd2a77cd06767cbdbcdee947bce00),
  (0x1be1379ce759ec096bcebc766faf5c, 0x1a4129cab29b5f23795f679c1983adcdf9bcbb803780bade0f78ad2de78a2c823ad657bce00),
  (0x117b69c5e76b7d15c, 0xb6bce0f69bcbb8),
  (0x11b15e557d78d2b548e91be8e04565a6d79f, 0x3696ac02c56a4deaceb96356c699ac1c1489da039ad1e9ab152abc1f5cef1e58bc2357bce00),
  (0x1be1358d5f4de759d56a91d012d79d, 0xd1f9ac10c39a1ccace1e39aba56cef028abc0a96bc36a6ab37c56b4db56a4de356c69bcfb92489da39bc0b6bcee9f69a38a8abbbd8acbb978ad128ade9eade27a7ade9d8dfccc9bd0957decd578db94bdece137d65f8decd83bd5d738de2738bd1d2359ec8bc2357bd2a77cd06767cbdb9cd05f69c36867ae9c69b37b578e64cdee9478b37578ce9b7bce00),
  (0x37c26b1abe9bcf38159d56a91d095c096, 0x815049813047d6f479c7e49ac4156a3d61254dc3564db6abbde56b36aabc0536bc03cbcdea02359ec257be5578e64cdee9478ce9b),
  (0x1be1258d5f4de6ad59ce92b812e6af, 0x57bcd9376bcd238abbbd56b4dc78ad12125d6f8ad0f3abc152047d6dade90408a7d89abda0048d8c4adc3748ac6868ad42489c6969ad43cdee94568c00),
  (0xdf09ac6afa472379e702b3aad5, 0xd1f9ac10c39a1ccace1e39aba56cef028abc0b5bcee9f69a38a8abbbd8acbb978ad128ade9eade9044adc328dfccc78db948decd8bcd05738de5d6bc36a6ab37c56b4db56a4de356ea204aea125665b23965a389d1b9cd05f69b37b69c3682359ec257be5578e64cdee9467cbdb78b3758bc23578ce9b7bce00),
  (0x45ecde757b8e056f95b0d7a, 0xd1278abbd8ad0f68ab1e1bce0bebcf0b1),
  (0x233e6f3bcebd76f3cf17, 0x26cef0ec9bcbb8adfcce8add1237a685),
  (0xdf0bc68de6cf6357d5eef3ad377df47012ba097, 0x26cef1e39bcbddace11269bbfa56ac62369c6548a9838abbbd8acbb978aea5bce2766bcea47ad0f756bc3fade9044ab8fb8ceb9b8bc23567dcfe6acd11acd12836abf56abbde7bce00),
  (0x1bce2b2f1abcf5e75e3b9e0, 0x895045d71578be42354d2457c1a357ea35799945691bb79b31769ac659acd1f379c66369bfa39a1cc79ab8d69bbdd9aba56abd151acd12848a9839bc026abc0252379f6defe098bc235238a00cdf1e98dfccc8cdba1239a0539dc9f38d62b7bce00),
  (0x3c755e86b0, 0xd710458952354d2578be4457c1a),
  (0x11c1af6f1abcee6fa73d37b, 0x36a56b4db578e642359ec357ea8356c7e56917847997157999469cd0f79b317369bfa379d1669bbdd9cd17fdefe098bc23578dbda79cb847bce00)
]
private def learned39 : Array (Nat × Nat) := #[
  (0xde6d7b78b3c6af3d79d, 0x4e3569ea32359ec356c62357ea856a1125794d06acd1157a99736abf57ab2fa48a9836abbde37ad18abd08fabc0b3acd05a9abbe19acbdc79a32069ae0e37967869b0b679bb889bcea97ac10face1e39ceb93cefea7cdf1e9238a008dfccc38d62bbde0c378dbda38bd1ddefe09cde0c437bd192379f68acbb98abbbd67abe28cdba178b3758bc2357bce00),
  (0x1af75be78d5e7af3937a, 0x3f4126d70269635047d6d238d690488f648bc5c369bfd69abd678dacc9ad013bde00c38ccf88de1f9defe9469c19a9bd0cccde05469b0b68ceb9b8bd2338cdba18bc2357bce00),
  (0xd7b8cee6fc9b0d7c, 0xd6d0488f8047d7048cc501263b236bbef),
  (0x8cee6fdab6d58, 0xd6d0488f8047d7048cc4f126b0136abf5),
  (0x1af75be78d5e79e39be0, 0xd690488f823863748cc5026beac36bbef6bdbd478eb0b8ef1d7bde00bcef025abdbd8abcbde6abead6ac12138ccf8acd0fe6ad015cdeb3d8cfb998cdba1),
  (0x11bfdf09c69ab0d5b, 0x3d9126d7026a636047d6d238d690488fa48d53848cc4f4cdb75cdee9436abf5),
  (0xde6d7b78d6f84e3957b9bed5f6b3a0929ce94d95aa6b1, 0xda5489e5bcdfea32379f6238d69),
  (0xace91d26bb9c1, 0x1c139acd99aca5aadf0ef),
  (0x22b609269b14db3c335a, 0xc68489c6b48a9871291c3ace10c),
  (0x78e6f86afb59d04913d8d6135b, 0xcb61273000355707aba6b35947b235d7159a49c04581c58d95f458c149abb8d589da879a360489da18dfb908deb94),
  (0x22b2f5d78d5e7337d57f9ae9ac1e6e737128bcee73e46c, 0xe3e045c9c5de41645794957a4ce5794d2),
  (0x1be10494dfd17a08d, 0xc03589c145de8bf45881c),
  (0x379b5ede2d5be78d5e79e38092, 0xeb49ce02e235d71cefeb2045eb579c30e12779245dc83379d142796551291c339a1c179ab8c9aceb3357eb05693f229a62256a0f99cd05f9ad0f0abe1369be1886ad61e69c63569a6546be3aa26a3d92693eb126d7027a62026b63723978a047d6d238d692379f68acbb98abbbd7ad0f767abe238a6308adbb69bd09569bbdd289d4924ca0f4cdb759bceababd092bde052acd05d6aceaf6abbdeabc053bcdeaa38c63438dcd88cdba18deb94cdee94defeae),
  (0x23835eeb7cf1abce470737cf1e28a55f52389147ac91d8e6c46c, 0x1cc23979d9abda725978b589a6b357c6a579e55abc05347a533),
  (0x78e6f86afb59d7ac8234d6135b, 0x49757ac1858d95f4577e2458c1457931e589da879a360089d958deb94),
  (0x1bcdaf6f16adf3c6af3cf1c, 0x6893791c279c1b92391c19aceb83579ec045d71235eb739ac489ad0f07ac2e823a67b7ab2fa69ac6537ac4448a8f2489d8b48d8fa048eb6acd05d6aceafabd092289d496abbde9bd09524ca0f38c63478eb0babc053bde0524cdb7538dcd88ef1d9cdee94defeae8deb948dfb902379f68acbb97ad0f767abe28cdba1369bfa69bbdd9bceabbcdeaa),
  (0x19ec270cdf35609b157e, 0x3aa12668037ae386be13626a1357ab133),
  (0x23835ede2d19f69c3c763808bd13811c9ab046d, 0x31779b4153794bb9be06f79ab8d58a41bbef1e29abb95abeeba26b63738c412579ea85de8bf35d9f23589ed3579ec045d718abbbd67abe2defb3dcde1f98deacc),
  (0x4708aca2f77c357d79bcdfd5ea08d, 0xc6637931748a8f179b415048eb55de8bf),
  (0x4566b7cd3823955ede6e6f5, 0xd701263eb047d6d2696540488f069a0f048ac669add1438ad37),
  (0x23845666f6f1d45eef86afa46c79bcdfde72af5, 0x6a1278bed35dcc4127c9c5de41545794a045ebc),
  (0x38a34e08e47169ac0ac55b0250, 0x1c756965b69a6542564dc2693eb1257b5126d4d),
  (0x379b4e337c472ce03560e2d57d38d4d60d6224e, 0xea3acd05d5691c76ac63669a65426a3d92693ebdefb3d),
  (0xde6d7b78b56fa6f6d3878ee6fb38157b6ac55f48d871a, 0xe4f04a81026968d47ae4e047d70126ec0357ea8579ebe79b317379ebd9be06f79ab8dbef1e29abb95abeeba26b6372379f667abe2147d7c8dfccc45dc81137a279deb988deacc238a0038d62bdefb3d38ad378abbbd),
  (0x237dbe1abd9c58daf57d13955fc9b024f, 0x65626ae52),
  (0xde6d7b78b56f9e3579e, 0xea3acd05d5691c76ac37269a65426a3d92693eb126ec226b373278a21127ebf56b36a157be6578e64357ea8579ebe79b317379ebd79ab8d9abb95abe06d9be06fbef029138a2acefcd738cec1235ebbabd09236abf538ad376abbdeabc053defb3dcdf1e9238a00bde1f7cde1f9137a2745dc818dfccc38d62b8deacc78deb969bbdd389d369bceabbcdeaa2379f68abbbd8cdba18be2288ceb9b8bc2357bce00),
  (0x1159adf5e7e3c157b, 0xb3dcde0ffdef1d8ace1148de1f5),
  (0x11c1af75bebcfe781ab31bf, 0x31737969f79b9959ce179579c1a9bc19e9be18745789669b699578be4369bfd79cb8535e9f33579ec045d7169abd69cdb8f235b129ad013cdfe07bcdbdadef1d878dacc36bcec8efb0b78ebd3),
  (0x45eef859fabbf, 0xcb0235d7135dcc40458bf),
  (0x6f36bdbc5ab7cf1a, 0x4db2359f256b41335d4105deec6356cfe67d2767decd5defb3d45dc8137d660cde1f978db948deec56ab15fabcec4cef1d68efb0b78ebd3bceec38ceb9b2379f68abbbd),
  (0x379bc59e37be1, 0xe9b357ea8abd08f579e399abd38abc053bcd2198bd22e8be224bde27c38b6767be29537be3c7ae2c47decd537ae3837d6607ab13339a1af78db94abe0659aeb738de060cdee942379f68abbbd67abe28cecee45cc868cdd132389ff38c63f239a0439c61037c66a79cbc8),
  (0x6f378b3c6e6baf1d, 0xe3b2359f157a42d35c4285cdae5356d2267c28369a12a9ab28eabd00b79ab897ab12dbde1f79afb71abf01e8deacc8abbbd67abe245cc867cdcf58beba778bd328bcb78bcdcfdcdeb3ddefec83bc5eb37c66a7bce00)
]
private def learned40 : Array (Nat × Nat) := #[
  (0x8bbcdfb574dae46d, 0x4275cd8bc35c9f1045d71),
  (0x2383c6d1762708ce11cb37ed5d9aecd6de3957d, 0x42c5cdce85794d235c6aa235eca29a1cd1297ab357d24127a2057834927835956a3d626a3d917968e79b31725665b12668d379d335691c72691c879ab8d36abf59bd1959abba36abbd8389d1a69abd6),
  (0x11c1e3735dbcf3c61a6cf3927a11b17386b0, 0x38769b0b62693f4278a209bcd34126cb5127321379320135a2379a42b58c4a75794d2578be43584bf589c05),
  (0x6bd91ca6bb79e78c3c71ab27189be35f08d8af2, 0xb79bcd2f59b64569b18d25947c56965b125d742563b056bd233564de59a34c56a37c389d1a369bfd69abd6),
  (0x11c1af6f1b8ce11cb37f35dbcf3c61e397bf6accdf1af846c, 0x7ee057d5d0589211263b258b4af26b6a8358ce535cce858d2125cdecc357d24578ecd8deb9469abd627964879bb8738bcf78bdbaa),
  (0x379b5ede2d5be, 0x3203794b179a42b58b95c579c1a458c14457894589c05578be45cd8bc3589ed3579ec045d71235ece6bdced36b69839b19279bb879bdb9f6ab147bde00babdecb369bfd69abd678dec98bdbaa78bd32bce20c9ac1178bcb78bcdcfd9ad0136ad015cdeb3ddefec8239a042389ffacd21739c6103bc5eb38c63f8cdd13137a2645cc8637c66a8cecee79cbc878cec72379f68adbb67bce00),
  (0xadfc67917608d56bd5f1e30d5d, 0x7ebdf0349abbe1cef8be69a1b35ce4219adb9e8bdbaa),
  (0x8e4b7b4581c61ab8d59, 0xa33145c9b45bc8c1263c926a64736abf3),
  (0x8e0d7badfc6791764720469ae9738b7b45855f1eb2f18, 0x4245ce8be7ad2d3cef03437ad35bdf080abc15f6abed16aded038b42a8bdbaa56ac1d57ac18),
  (0x379c576b7ef19, 0xbbbcecf38bcd3237b6777bce00),
  (0x8e0d7badfbc61f7f19e45d91caaf8f5938c02357388b0, 0x4245cecc37ad2d3cef03437ad35bdf080abc15f6abed16aded035ced256ac1d5bc0c057ac1857dc158bdbaabce20d8beba7),
  (0x4706bdbc5ab7ef18df03c6e33c6fb45d91caaf808d, 0xbf336ac5d6ad27d6ab14667cd227cecd456ac78356e3bcef03447a8dc69a13bbdf07e7ad2d39abc6037ac5f2359ec48b8f6357be404881c04782257a899578894458c97457ed45cd8bccdeb3d7de02167dbfe68dcea8de1f68aebb239a1b7239a0439c61079cbc89adb9e7ab14267abe238bcf7bde00b8bdbaa),
  (0x117d2395efdab8d59, 0xd6d047d700488f61263c948bc5d26a64738bcf736abf3),
  (0x23835ede2d17d78d91c8e6f57cbdf91b1162d5c, 0xd23356e3b56b3b069a13b25667c57a94d37ad359abd3856a146abc15f6abed66bd1457ab14267abe2),
  (0x4706bdbc5ab7ef1878dc678df6472abe5efc8d88b1, 0xcd47ce27dcef03467cd22bdf07e356e3b9abbe157a95169a1b37ad2cb6aded767abe28bdbaa39a1b7239a0439c61079cbc89adb9e),
  (0x23835ede2d5bf78c6f81e3719e37da2ec8e557c, 0x34cefcc335c6a9bdf07e9ab64b29a1b85ce4241297927ad2da278bed127c9c57ac18457ed8235d71045ed527a64938bcf7bde00b7ab14267abe28bdbaa27965579ab8b9adb9e38acf68adbb6),
  (0x337ef1b27a4df41188b0, 0xce85cd42c35c6a979b318278bed127c9c579c1a235d71),
  (0x7141384d72b3847237a2b60d6ad36, 0x68c1254dc2591b525665b59ad285691b19ac116),
  (0x22b271623955eda70d37, 0xd6d047d700488f01263eb48ac65269654369bfa),
  (0xf1c38a66fde362709ae56708e44f46becdf5a6c08c, 0xedb35947756b34a59b34d578d243574d2579948457eda235d71379d339ac11679ab8b),
  (0x6f36bdbc5b7c0f1b, 0x4db2359ec356c6956b34a357be4489d8b57889404881c457c1a458c14579422589c045ce8be045edd79b3179de017379d33cef0335691b169d1b29ac116adf0e969aedc9be06f69bbd79bd00cbef0126bd00fabc115bde208abded927965579ab8b2389ffacd2099adb9e38c63f137a2645cc8637c66a8cecee2379f68acbb98abbbd78dacc8de1f68aebb2389ca538acf678bed3adeecf8adbb6cdeb3d),
  (0x1bcce299bf8ce91ca6b8d3656c2ce0de959c, 0xedb359477137d6c235e3d0488f848cc559ac11639a1b723965a457c9d456c1c),
  (0x115bcdfab5d5b159d, 0xd712354db0457d5356c6208a93b48a986456c1c),
  (0x1bce2b6714cdfc6748e4d389ae34d95aead8, 0xd33379edf9ac116acdee059b3e679ab8b),
  (0x115bcdfbcdda6c6f5, 0x986acd11648ac669acd33),
  (0xd7b8ade6ff38319d9bdab65e7359d, 0x7d6045d71457c1a2354d25794a9357c6358c95d57a2e6458c127ace4208a93b48a98658a9af),
  (0x19bf8ce9cde6b646d, 0x43058c4a55cd8bc3589ed045d7145cc88),
  (0x1bcdaf6f16df011ca6fb35c, 0x8bc045c9c5cd42c45794b5794d2235ee435781a035cb41277920488f81291b8359d2845cc8848cc5529a63b9ac116acdee379b317379ee259a1b657836a56bee156a3c725665b5691b169aedc6adcebabc0ca36a69b279655abd13a39a1b779ab8b2379f68acbb98abbbdcdfe0723965a389ca538acf68adbb66bdeac26b63738ccf8cdeb3d8cdba178cede9bc0ccbcdbda369bfa69bbd778dacc8de1f6adeecf8aebb2),
  (0x15bf78e5e71e34d7d9aecd648d8f37, 0x25bceb12cef1d66ab1488efb0babc376abd35f78e3388ceb9b),
  (0x8e11c1cdfbc69afab1448a56726b2f5b27b11b1e7957b, 0x5700488f8035cb648cc5212730037a2fa7aba6b357c6a57930556b4db356c6956947956a11f35947b6aceadabd14859a4ad6abbde58c95d458c148cdba1),
  (0x4706bdd6fde399bf78d35f66bb59c9acbd6c9ec46c, 0xb12bce025cef1d68efb0b78ebd26ad3ca6ab15fabcee779dcef37932079aee68dfb90bcdbda8ceb9b9de170589da9489da2),
  (0x2b7f9c108a22cd63408d3581ac9eba6f5, 0x48458e8a957ac188efb8f4577e29cdb855794d379c4a2)
]
private def learned41 : Array (Nat × Nat) := #[
  (0xde6d7b78b6f808e537d, 0x896457c1a78e3385794a979a32079b317379ee97ad2d337a4a3578be43589ed3579ec045d71235ee827a63958c95d7ac11d458c149ab1ccacdeb1589da939acf9089d969adee59bc0cc2379f667abe2bcdbda78dacc8de1f68aebb2cdfe0723965a389ca538acf6adeecf8adbb66bdeac26b63738ccf8cdeb3d8cdba178cede),
  (0x3c7d16246d, 0xbe45788963579ec045d71),
  (0x6f36bdbc5b7c0472, 0xe41357a6b235eeb457c1847a97257a998589c136aceadabd1487ab2fa58a9ab6abbde37acf1abc0c6ace02b9abbe19acbdc7ac11dbce02669abfdacd1d2cef1d63696988efb0b9bcbdd36bced78ebd469b18e39b192bde00c9bdeea6bdeac26b63723965a2379f68acbb98abbbd67abe2389ca538acf68dfb90bcdbda78dacc8de1f68aebb278bed3adeecf8adbb6cdfe078ceb9b38ccf88cdba178cedecdeb3d),
  (0x23835ef37e91a48b3c79ab557b69b11b0d626f6, 0x791239e2a27966737ccf579c30b7cd28956b4db356c6256a11f9ac116acd33e7ac2e823a67b6bdbef36bc5057cc4d579c6a489c59),
  (0x23835ed9ed5bfcdfa46922cf1eabdb4d88d86b1, 0x1bb569c699aca593564dbacd11d56b2d07acc527adcf237aeed57ac63489c596bdbef36bc506acc4f36abf36adbd2),
  (0x8e0d7b67b56fe3839bf58d246922cf1eabdcdeda6c46c, 0xa599acb8cacd11d79ac667acc5237931737a2fa79b4a97aba6b5794d2357eee589c0fabd1456adbd26bdbef36bc50),
  (0x8e0d7b8ade6ff38319d9bdb4d95af59d, 0x317379ee279bee379ab8c56bee09aca59),
  (0x11c1234f1eabdcd6c8ec6f4, 0xe2a23968979c30e),
  (0x379b5ede2dbe0, 0xd949abb8d089ee979a686379ef123a67b7ad2d337ac529ac1167ac11dacdef056a3d53589ed3579ec045d71356d4b235eef69ac65369bfa9bc0cc69bbd79bd00cabe139abc0cabdebd46ab3caabd1456bdbef6adbd236bc50458c0e78e61d48a8f348c8f858c92238ea01048d69058d5a238eec8cdba178cedecdfe07cdeb3d2379f68adbb68acbb967abe28dfb90bcdbda78dacc8de1f6adeecf8aebb2),
  (0x35eeb7fbe178d1ab9162f5d, 0x36a578e6456b4db3574c3235e5357d95478f3257de27acdee94),
  (0x1af7be178d2bd0d5c46c, 0x36a578e6456b4db3574d2cdee94),
  (0x1bcdaf6f16, 0x2cd57a7d63579ec045d71235ef47adef3457c1a356e5e5794a969ac6558c49b79b317369bfa58d95f6adbd2379c6669bbdd489c68458c1278eb0b79ab8b9bc0548cd06648a98858a9b108a93c8ef1d39ada5c78cec8cdee94defef2bcdbda78dacc8de1f6adeecf8adbb68aebb22379f6),
  (0x47078bbcf56b937b459c67d5e646d, 0x4a979b317579c1a37945e58c8a545789235a9ef045d71),
  (0x379b5ef37cd36, 0x30f2795f0127df523ad6504a9044adc3337931779c46279b4a958ccba5794d23584bf235ef6578be48ceb9b8cfb99357ea3458c1478c5f5cdfbb0589c078cd0619cd05f9bd095bde0599bc0545ad9653adcdf68c25a5691b169c3cc69b3d4bcd1b4ade0f068abfb2379f645ac912389fd38a6589adbb78add126acd1136acad6ab2f479db839debb1defb3d8afccaabd150abc15c7abe3837a685acd05b8acd3178aef57bce0067be01),
  (0x47078bc5737c2f3d2361ac26f6b1a, 0x3182795f0127df523ad6504a9043adcdf4adc33adeb793793179beb8679b4a93584a15794d2),
  (0x47078ba2de2b9be1acebcf5a6ef1abdf11b0d6137b, 0x3eb2696b9126c9b145a3235ad09457c975acc08458d9b5894bf358d0558cef89bd09569bbdd8cdba1),
  (0x47078ba2de2b99beaced5ede7ad3778d5ef88d86b0, 0x26cef0ecbce0f6adfcbeadece735a4725ad4635ab962bcd0549bcef957b4c8defb3d8ceb9b8bc2357bce00),
  (0xde6d7bdf0bc699ed79d, 0xf6bceea5ade9747ad2cc47ac7d8add1278aef58ceb9b8bc2357bce00),
  (0x6f36bde6f9e346af, 0x3eb126d702695ed04781023ad653adcdf04a904adeb794adc309be185369bfa69bbdd9bc054bcdefb69d16d569d4367ad4147ac7d8add129debb1defb3d8afcca78aef569aef7),
  (0x8e0d7b78ba2de2b99beaced5ede7ad3778d5ef8d5c46c, 0xd45579ef4357efa79abd0defb3d),
  (0x11c1e2e8b78ae11d37c2f3d8cf91b56b537b, 0x9655adef6adeb79458c149be189589c0839b46b35a9ef578be43579ec),
  (0x379b5ef37cf1a, 0x26cef0ecbce0f6adf8b4ade9655ad463bcd0549bcefe57bc175ac8b0457892578be43579ec045d71235efd356efcbde2458bd2338bc2358cdba18ceb9b2379f645ac918add12239a0239a61c79abd0acd05b8acd31abc15c7abe3837a68579db839debb1defb3d8afcca78aef569aef77bce00),
  (0x233979d, 0xbad8bc21878be18),
  (0x1bcdaf79be, 0x3eb69b2e2126c9b2696b967acb245794a35ae379bc054bcdf0079bb861457b15794d29beb7414aa40357e9b235e368cdd134acc3b45cc8678ceff69aef7abd150abc15c7acd187abe38acd05bdefb3d4cdb758acd3137a68545ac9178aef57bce00),
  (0x6bdbc5d16f9bf78dc678df695b9bd91b1a6f59d, 0xd435691783564db69c2ef56b27f2693eb57c5f97cecd469b2e2257be5cef03067ad47578d2468c5fc27ad66357df5268c016be3aa127bed126d7026b5fd2785fe3584bf04781023ad65589c0804a9015ac9647ac9733accfc47ac7d9ceba0),
  (0x4568dee8b7df046792b737b8bed5f48d959c, 0x12623ad653accde04a903cef034bdf08169b46c569a655acce667a11d35a4727accf15ab963ace10ebde00c9bdb7c),
  (0x35ede2f15a37ba2de2b8472cdfbc6e33c6fb4adcdee2fa46c, 0x4dc125d6f56b34a257be5578d2478dacc357df58de0196bd3b2127bed25665b68d250126d7026b5fd2785fe3584bf5691b168abfb04781023ad65589c0869af0204a9015ac9643accfcacdf0347ac7d9adbb7defe94389d36abd1418aba7a),
  (0x379b5ede3737b, 0xcbde10e9bdb7cace8b1acd9015ac46904a80d35a9ef045d71235f048bdbaa78bd328bcbae8acd3137a68545ac918add122389fd38a65878aef5defe94cdef018cecee37c66a4acc3b),
  (0x6f378bbc6ef7e46d, 0x10e8bdbaaace8b178b4745ac4695ab8ac35a9ef045d718acd3145ac91abc0c7bcdf008cdd138aba7a),
  (0x8b77ac5efc8d86b6, 0x963abd1425ab47267acb2),
  (0x11ef7bf4acb465af957d, 0xd701263b204781026ba7904a8fe),
  (0x379b5ede36f19, 0xa6556914b67a142abdf0869d0176bdced9deb7768b0cebcecf336bcac4abc408bcd3237b67747ac7d5abd2a35af07235f06bde00c9bd0cc9bcf05defe94cdef017abd3537a68545ac91abc0c7bcdf008cdd138aba7a78aef57bce00)
]
private def learned42 : Array (Nat × Nat) := #[
  (0x1bcdaf6f1b, 0x3b2126d7026b5fd6bd27e67cc9e04781023ad657cecd43accde04a903cef026ace10ebce20d8bdbaa8beba778bf09bde00c9bd0cc9bcf05bcdf008cdd134acc3b37c66a8cecee47ac7d8acd3178aef5defe94cdef01),
  (0x11c22bc8b7df0467e33af1878e3d79afb7bf, 0xd710458b5235afe5ae456cef1d657834856b4dd8efb0b569a6569d18c69b18e78ebd467a2c39bdbb4aef0e5cdfe07),
  (0x3c5d16246d, 0xbe45788923579ec045d71),
  (0x3c5f37f37d9bd9b54d5e091, 0x17b569c6969cc39489d8a4acae4048d6d9cdbb58aeaf4),
  (0x8e0f1745bd6fde7719f9bda2cd63446d, 0x30779def63794a2578be45ad8b33589ed3579ec045d71),
  (0x47078be6feb3a4f45ad4dec8d86b0, 0x90104adf54acc3c12731837931779b46d5794d279cb859cdbb58aeaf43584bf589c08),
  (0xde6d7b, 0x17b56965b69c6352564dc2693eb125d6f126d70047f0d3564db56b36a257be5578d44357f0f235f0e58c95d458c14589c08369bfa9bc0cc69bbd79bd00cbdef0b6bdeac7aeccf5ac96427963826b637389ca278dcccbcde09aef0e5acd11c38ccf88df1ea8bc23578b3758cdba18ceb9b8cfb9978cf0a79cb85ade013cdfe079cdbb5defe94cdef019adbb72389fd8add1245ac9138a65837a6858acd318aeaf478aef52379f67bce00),
  (0x35eaf7d9bf, 0xdb6bd00fbcd0a6defe94),
  (0xde6f172364df5afaad4, 0xbebcea6656bcff69b19b3564e38bcbad78ba698bdbacabc1587acd18acdb7c8acd3137a6859bcbb8bcd057cdef11bdebb48aeaf46bcf108add127bce00),
  (0x8e0f1745bc5708d937daced5ef37cf1a79e9adde726b0, 0xce7ade0f05ad46169aefa5794d29adbb7bdebb48aeaf4),
  (0x379bc5c8d937d, 0x3b56bdf1269d16d569ea3357f1379bb8835a47279db8378cd13cdf2449bcbb85ab9629debb18cd061bcd057defb3dcdef11abc1588bcbad68c3b97acd1878ba6968bd0dabdb7facdb7cbdebb48bdbac2379f66bcf108aba7a8aeaf48acd3137a68545ac918add128afcca2389fd38a6587bce00),
  (0x379bc5c8d9be1, 0xcdf3ad5eeadeea46bd0a056b66d2564e426b3be125d6f126d7004781023ad6504aea64adc328dfccc7decd578db9437d65f8decd83564e367aa65257be538de5d569ea3578e64357efa69ae0e69b095cdf244bde24578cd138bcbad8bdbaa38b6768cdf00abd15178be1837bd19abc15c79db83bcd0577abe38acd05b9debb1cdee942379f667c3bf6bcf1047ac7d8acd3137a68545ac918add128afcca2389fd38a6589bdf147bce00),
  (0x1af516023966ff3837bf258ab50d5f19d, 0xd6d047d6f0488f61254e448bc5a25664456b0d8bcd2448bdbaa38b6428bc23578b37538ccf878cd9d7bce00),
  (0xde6f1723612c6b3aad4, 0x4e4125d6f25660304781023ad6504a90156b0d84acc3bbcdf0078cba18cdf163564e36bcf1047ac7d8afcca2389fd38a658cdfe07bde00c9bdf143ab6013accfccdeb3ddeff15abc1587acd1837a6857bce00),
  (0xde6f172362bcab3b19c, 0xcab129193379d3429b2f09bc0b627ad6669b37b127bedbce20c78bd322785fe8bc0ce03780b23ad6568ba7904a90126b0d94acc3b8ceceebcdf0078cba179bb876bdcedbde00c9bdf1436bbf06bcf103accfccdeb3ddeff15abd150abc1587acd1837a685569f17257be57bce00),
  (0x6f378b91b15e559d, 0x80b037cab04a9011291934acc3e379d3429b63c9bc0cbbcd24469b37b8bc23578b37538ccf878cd9d8cdf18569f178afcca2389fd38a65879bb8739b1929bdf14239a0239a61c37a68579abd0cdeb3dcdfe07deff15257be57bce00),
  (0xde6f172362bc95ab17b, 0xf03abd1419bc0b669b37b8bdbaabce20c78bd328aba7a37a68545ac91deff154acb7d8cecee78cba18cd11cacdf198acd31),
  (0x6f378b91b0d62ad5, 0x179deb7769d14bbcecf3abda7937b67768b0ce78bbad8bcf1a6bdcedbde00cdeff159bdf1436bbf026b0d96bcf105abd2aabc0c7bcdf008cd11cacdf19578d448acd318aba7a35a6bd37a6857bce00),
  (0x379bc5c8d86b1, 0x3fd68ba79568d42abd1423564e367aa65569f1b7abd3556b0d826b0d9abc0c7bcdf0068a1198cd11cacdf19578d448aba7a8acd3137a6856bdcedbde00cdeff159bdf1436bbf06bcf10),
  (0x22b4ad5269ad689a959c, 0x3df126a1a69d12368a119),
  (0x6f378b91b1a30f1b, 0xdf53584af1272a47bd45958b45a27b5ff5aecbf23ad65aef0e804a901cef0304acc3b8cecee68c3b93accfcacf10aacdf1d26964669b0cb9bc46d79bb875794d238bcf72389fd38a6585acce6ace10e8bdbaa78bd328bc0ce35af077abd35abc0c78aba7a37a685bde00c9bdf1445ac912683fe26b0d9bcd99c57b4c8cdeb3d6bcf105694e3356cb7357f1c8acd31cdfe07deff157bce00),
  (0x379bc5c8d8d18, 0x90104adf54acc3d1272a437b2a03584a17bd45958c45b5aecbf27b63aaef0e538ccf88cdba178cf1eacdf1d26964669b0cb9bc46d5acce638bcf7ace10e8bdbaa78bd322683fe8bc0ce2379f68aeaf48acd312389fd38a65879bb87cdfe075794d25694e3356cb726b0d96bcf1035af077abd35abc0c7bcd99c57b4c8357f1ccdeb3d8aba7a37a685bde00cdeff159bdf1445ac917bce00),
  (0x1bcde2e46c, 0xb779deb83bcecf379d14c37b677abda7978bbe08bcd2e68bf1f5abd2a35af077abd3526b0d9abc0c7bcd99c57b4c85794d2357f1c6bdcedbde00ccdeb3ddeff159bdf1436bbf06bcf108aba7a37a68545ac917bce00),
  (0x115845b8234d6cd19, 0xc7abc8acbcde185abc0a78bbe0),
  (0x1bcde2f79c, 0x2a07bd45937b46a5ae8b55ac8b1aef0e5ace10e8cdba18bdbaa78cf0678bd32bdef118bc0cecde057cdf03c2379f66bcf108aeaf48acd3157bc17457f0c68bf2135a9ef045d71235f2045ac918aba7a7bce00),
  (0xde6f17, 0x28cef0ecbce0f68ceb9badf8b4ade965defb3d78cd138bcbad5ad463cde99c8cdf0078be18bcdf2257bc17457f0c045d71235f208add1245ac916bcf107bce00),
  (0x6f3236de7516eaf9, 0x1e3ace10f8df8a87acd18cef02837a2fa45855dacd129bce4197ab52148a522abd14a5de8bf5ab5b34ab5b225aa1545d59c47a58745b8b65ad46358d4994579525bc4532379f66bcf108acbb98abbbd67abe278af23125d4e045d71defe098bcbad78be187bce00),
  (0x46abe2f42af5, 0xd989bcb880897e279b4cc457c17),
  (0x37991b6f3a8b7, 0x2f657aa987ab362abc1605ab8adabd08f9abbe169ae0e69b0959bd49039b1a39bc36123968979b3123794d3579f25bcf0b23bc49158d8a8bde3268dfb9078fe5378d895458c97457c1757bf24045d713589ed35a9ef578be43579ec7bd2a823b66c2379f638b67637bd19defe098bcbad78be187bce00),
  (0x37991b6f3aaf8, 0x1a339bc499bc3612396899bd09579b3123794d369be0e579f2569abe1bcf0b29ab08f3bc491abdc4a48d8fa58d8a83ababebde3268deb948dfb90abc36204881b78fe5378d895458c977ab2f5457c1767abe278af23045d713589ed578be43579ec7bd2a823b66c2379f638b67637bd19defe098bcbad78be185abc0945af267bce00),
  (0xde779d58edef8e728bc, 0x8fabdc859abbe13ababe69ae0eabc9aa69b09558ac129bdc8445859b2379f68abbbd67abe278af2338b67637bd198bcbad78be187bce00),
  (0x6f3046de755f337a, 0x2fa37ad187ab9977ac10facd05aabc0b3ace1e39acbdc9abc8e8dfccc69ae0e39a1af78db9469b0b6cef0289ae4148de41dbce4195de8bf45df2839b1a379a32023979137967827967079bb882379f66bcf108acbb967abe278af2338b67637bd1978cd138cdf00cdee9458d499bde99edefe098bcbad78be187bd2a845b8b65bc45357ac18579c1a4579527bce00)
]
private def learned43 : Array (Nat × Nat) := #[
  (0x1bcc8db79d, 0xb93cef0289ceb84bceb9779c4a28df8a88de8a758c8a6379317458c1479b994589daa9bcf29579c1a58d49945795257bf278cfb9978cd138cdf002379f66bcf10045d713589ed7bce00),
  (0x1af408dbdfcdee2fa8b2, 0xc8939b19245c8be23965acef028238d5a9bddacbcedab5ce426058921589c1458bc10389d36),
  (0x470236abd66f73bf58e24633c2739, 0x30779d423379c5e5ce8be79bb8745cc899bd490045d713589ed),
  (0x2382460e7137c, 0x689379c5e23919279bb87),
  (0x8e046dbdfabe66f73bf459ac712319e1, 0x2a07bd48637b4a458e8a958c8a58ef1d68ceb9f9bdf2d39bf2c3589ed579c1a45789a045d717bce00),
  (0x37991b55f337b, 0xb8579c4a29cdb8f3793178ef8a979b99558e48558c8a5bce0288ce030ceff2e48b8f658d8a704881c458f2b8de0199de0178bdbaa68d3ae69d3ad68c3c078bd3268bd2e69b3c18bcbae2379f63589edcdf03c6bd0dbdefe94bdef11cde057bcdf2a6bcf10579c1a45789a045d717bce00),
  (0x6f3236abe516779f, 0x2fa7ab99837a4a3abc0c658c8a57ac11d9ab4b58ce20cacd1d279a3208bc0d058b5b18ef8a937967838b67645b8b758e48537bcf32379f68acbb967abe278af233589edcdf03c6bcf105bc0dcbcdf2a35b9f057ac18579c1a45789a045d7179bb889bcf2f7bce00),
  (0x2380234d657bf57ca2cf3c2b1a, 0x48658e8a97bd2a08ef1d737b4a48cf1fb7bce00),
  (0x37991b55ee8b3bcf3d6563d5bf, 0x4b258b8a137a2d38bc0bb7ad4842379f68adbb678af23045d713589ed),
  (0x37991b55f28b3, 0x4b0369bfd58b8a169a0da8bcb789ad013adef3258e8a98efb8e7ab14278e420abd2085ce8be8ce95e45c5a858cf31cef028bcef302379f68abbbd67abe278af233589ed35c9f1defe94bdef11cde0576bcf1057ac1845789a045d7169b0cb9bcf2fbcdf2a7bce00),
  (0x6f3236abe73c317b, 0xc69abbe1abcc8a69a3f43ab14e26964623a65245c8be126d5b238d5a38a6505ce42605892138bcf78bdbaa2683fe78bd3268bd2e045d7126b0d969b0cb9bcf2f58bc10abd9ad58ac12458f33bdef11cde057bcdf2a6bcf108abbbd78af23),
  (0x37991b55f379e, 0x13ade0bb9adb788bcf34cef0288adbb678af23defe94cde057bcdf2a6bcf10),
  (0x1bcc8daaf9, 0xbe169a3f49ab0c6126d5d26966e78b677abc9ab05791637bcf3bcef3558ac12458f3369b0cb9bcf2f2379f68abbbd78af23bcdf2a7bce00),
  (0xd6c28c48d55eceb157c, 0xc9345a54823a14e5ab149),
  (0x456411a6b0bdfa2c5e3d57d, 0x7d657a2f608a93a7ab33d),
  (0xde646d, 0x7e2579312089d9979b33a9bdf2d39bc569bc0cb69bc5c369bfd69abe19ab0c6abc4a63ab14e23a78d27a4c97ab142abdf3858c8a648c8f848b8f68cdba18cfb998bd22c04881b78c89478eeeb458c9778b4cb58b4ca457c1757bf36bdef11cde057bcdf2a578be42577a93589ed3579ec045d712379f66bcf108abbbd67abe278af23),
  (0x6f3abd22c737e91a, 0xc5639bf2d9bc0cb9bd33a78ece469bc5c79b31457837c369bfd56a4de69abe1356c5a6ab0c89ab0c656b0d8579c6a48b54cbcde093574c88bc23578b37557b545489c5978cc582379f6235f39defe94bdef116bcf107bce00),
  (0x2f7eb1478f2bcc12406c27c4deca70f39, 0x4c125919025879659bd29278d6b359cb41277921291939bd33a27978c),
  (0xd5957992b9e70af4, 0x4e0125a1356a314257313),
  (0x66fef7e91b358ac51e3c4d956ccd65ab2af3, 0xc6a579f3c489da49bdb8779bf3b29b63c9bc0cb69b6462693f427b63a25664403581a126d6a238d692683fe38b6420488f838ccd669abe168bbe08bc2358cdba178bd3c78cd24cdfe07defe94bcd33f7bce00),
  (0x1bcf37ead96ac9c515e537b, 0x4e0125d6f25665b047d6d238d69048d8d489c693564de9de01756a37c69d3ad5693e878bd3269b3c18bcbae235f39defe946bdcedbdef1136bbf06bcf10257be5),
  (0xde7be078e35655e4ad7, 0x15adeed36ad34978b37c8adbb678af23),
  (0x379ef82f38f19, 0x139adb78adeed38bcd328adbb678af23),
  (0xde757acdfa46cd62f1e, 0x644238d692563f10488f638bcf769abe18bdbaa78bf4048bc5a569d3b3564de56af3f69b0cb9bcf3e578f3d389d406ab0c89ab0c656b0d826b0d9bcd33f78d335235f397de02167d3af6bdcedbdef1136bbf06bcf10defe94589cb93586c37bce0067be01),
  (0xde757acdfabc88e579c, 0x3f1569d3b25664469b0cb3564de38bcf79bcf3e56a37c69abe18bdbaa389d4078bf406ab0c89ab0c656b0d8235f39defe94bdef116bcf10),
  (0x37c179d, 0xbad8bce0978be18),
  (0x6f3abd66fd236af2, 0x61d38ea0178ef41238f42357be4bcdf43defe94),
  (0x379e6fd236473, 0xba178c63f8cd8f838c9ff048d69),
  (0x46c7aca2c737f7bf48dc5f55e6093, 0xd243574ce78cba157a5568cd8f848b8f6),
  (0xde68b1bdfabce6f6f1b, 0x94a79bb875794d29bdb9f357d248cecee235f39),
  (0x11b11637bf0494dec9f06b0, 0x570359477035cb659b961489da41272a4bdf0889bdb877bd95379b94a4595bf57b4c85794d267be01),
  (0x379d5e91639bf, 0xce478ef41357f4827b63a38ccd68cdba178cf479bc0cb69b6462693f4126d6a048f46238f45578f442683fe38bcf769abe168bbe08bdbaa78bf409ab0c626b0d9bcdf4348cf3acdfe07bdef11defe946bcf10235f397ab15c7bce00)
]
private def learned44 : Array (Nat × Nat) := #[
  (0x1af579d8df1abda7137b, 0x3e856b0be569c69bceb97489da3),
  (0x379d5eaaf88b1, 0x4e025665b12568c37967856919b2591a079bb889bcf4a59bd079bd09535947b69be0e3564de59a37d69abe156a37c9ab08f6ab092137a27bde1f778db948decd8238a0038de5d578e64389ca53574c88beba738b6768bc23538a68457b95278be1837bd1978cec837ae38bcd057defb3dcdef4967c3bf6bcf1078af23235f397ab15c7bce00),
  (0xde68b0df0de75a7137a, 0x6a329b1a435dcc41297925de419127c9c279670bce0b6045f2979bb882379f6235f3937bd199bd095bde99e7bd2a857bc177bce00),
  (0x379d5f11619be, 0xb93cef0289ceb84bceb9779cd168dfcbb8de95f3793173584bf458c1479b994589daa9bcf4c9cd05f69c3b869be0e69abe19ab08f38b676bde99e8bc23558d49978be1837bd197bd2a878cec8bcd057defb3d2379f66bcf1078af23235f3957bc17579c1a7bce00),
  (0xde6af3df03c61e351e0, 0xafecef1d778eb8e2379f6235f398cfb998cdba1),
  (0x379a2c337f37d, 0xc9c1272a404581c27b63a0488f8238f4548cc5337b2a07bd48658ecbc8eff4e38ccf88cdba13584bf458c1478ccee589dac8ceb9f2379f6235f39578c1bbdef116bcf1078bf40bcd99c57bc17defe947bce00),
  (0xde68b0df035f26f937b, 0x792129193127c9c29b6ab0458be35ccc345cc895ce42339b192cef02879d30723968927968bbce995379d349de01769d3ad69b3c12379f66bcf10235f39579c1a79bb87),
  (0x1bceaf557c, 0x6462693f4238f45126c9b48c54c145a3348bc5c45bc8b69b0cb9bcf509bdf4f38bcf7369bfd8bcbad8bdbaa69abe178bf409ab0c66bdcedbcd99cbdef11defe94cdef4d5bc45457bc1757cc16457f4b36bbf06bcf107bce00),
  (0x379d5e916137c, 0x6a42ab16935dcc412a78e5de419127c9cbce0b3045f299ab1949bc196235f39deff43bcd0ca27a67e37ad17abdf517ab15c2379f657bc177bce00),
  (0x46cabd5e75e3071857c93666fad39, 0x419bce0b35decc49abbe135d6a369ae0e29b784deff438bcbad7bce00),
  (0x1bceaf48b0, 0xb93cef0289ceb84bceb9779cd168de95f3793178dfa6b458c1479b994589daa9bcf4c69bf539cd1809bdf5226b3be126d5d58d499057915357c98579c1a57bc172379f66bcf10235f397ab15c78ba698bd2328adbb678af23deff4338b67637bd19bcd0caabdf517bce00),
  (0xde757a, 0xbdc69ae0e9ac02b69b19bcef1e59bcb92ace275bce0bebcf0b16acbf456bcff36ad106bd3b76ab15d67dcfe8dfccc56ae133564e37decd578db94569ea337d65f8decd8238a0038de5d3574ce57a94e457f5438b67678cd138bcbadcdf08cdeff4337bd19cdef118cd21978ba6937ad17bdfcdbbcd0cabdecfbacd1158bd232abdf513ababe7ab15c2379f667c3bf6bcf108adbb68abbbd67abe278af23235f397bce00),
  (0x1bcf7c26b1, 0x3d756ac6256bea48dfccc3564e3ade1f678db94569ea38decd8238a0038de5d67c3bf8aebb2235f398bc23d8acbb96ab3c2acd05d6ac3c348a983abd151cdf9c5bcd057cdee946bcf108abbbd78af23abcf557bce00),
  (0xde7be1, 0x1e3cef028ace10fbce1f57acd188dfcbb8de95f37a2fa58d4997ab4aa57b4c857a4ce357f5658cd053584b9458c1258a9aa8cd061acd05dbcd057cdee942379f68abbbd67abe2235f396ac3c368c3c08bc23dabcf558acbb978af236bcf107bce00),
  (0x1bccd6159d, 0x5670488f8035cb648cc531272a437b2a035a4687bd4865acaff58ecbc27b5ff23ad553584b98ef1d23accfc08a93b48a98658a9af8cd2172379f68adbb68acbb978af23cdfe07bdef11cdeb3ddeff576bcf1057b4c8235f397bce00),
  (0x3799ac233a6b3, 0xc9c12730045756a04581c27a63979ab8d0488f8238f4548a9859aba5848cc52abd14237a2fa7ab4aa58cd05458c952379f68abbbdabcf55bdef116bcf105794d257a4ce235f397ac11dacdf5867abe278af2338ccf8cdeb3ddeff57),
  (0x1bccd6119d, 0xc960458bc12878945cc8a12a14f3ab14e28a64a2ab63d23a6b6abd9ad45895d5cd4312386c235a65158a4b958c4a158d48c358f5938ccf8235f3938ad378abbbd38bcf7bdef11cdeb3ddeff576bcf108bdbaa78bd328bc23dabcf558acbb978af23),
  (0xde66b0, 0xbed127c9c2786a90458be35ccc35ce4247ad2d345794d37ad357ab142cef030abd20845cc868cecee78cba18cdf5a57a4ce2379f68abbbd67abe2235f3968c3c08bc23d8acbb978af23bdef11cdeb3dade0156ad3ac6bd0dbbcdf436ab3c2abcf556bcf10deff57),
  (0xde719c, 0xd6f0478d51254e447ac7856938a356e3b69a13b9abd3839a1b77ab14225664423965a257be557ad259adb9eabd208238f45578d247ac2e18cecee48cba278cba167abe2235f39389ca538ad378abbbd38bcf7bdef11cdeb3d8bdbaa78bd328bc23d8acbb978af2356a3d756b0d8ade0156ad3ac6bd0dbbcdf436ab3c2abcf556bcf10deff57357f5b),
  (0x379d5f1a726af, 0x67f25a14a1254e45abd2a569d3b35a6bc25667c56a3d756b0d8bcdf436ab3c26bcf10137d6c0488f848cc573ab14e23a67b37ad357ab14267abe278af232379f6abcf558cdf5ccdeb3ddeff57),
  (0x1bceaf8d37, 0xcb335ad2a03581a5ab14b57838a5694e3356f5d69d3df69bedc269654235f3938ad378abbbd357f5b126d6a0488f82683fe26b0d9bcdf436bcf1068bd2e8bc23d8acbb912a14f2ab63d238f4548cc573ab14e23a67b37ad357ab14267abe278af232379f6abcf5538ccf88cdf5ccdeb3ddeff57),
  (0xde757c, 0xc6b129786489d9f29a7a49ab13b69af5e12a14f24ca102ab63d0488f84ce4e9238f4548cc573ab14e23a67b37ad357ab1422379f667abe278af23abcf5538ccf88cdf5ccdeb3ddeff57),
  (0x1bcda6c093, 0xb0b78e33a8ef1d29bdf2dacd11639bc569acc5548c8f848b8f68bdbaa78bd328bc23d8acbb9cdfe078cdf5c79b317379c6648a98579ab8d2379f639a1cc239d57089d5608a93a8abbbd78af239aba58abdf5fbdef11cdeb3d9bc0cb69b3d46ab3c2abcf556bcf10bcdf43deff57),
  (0x1bcc8e4d36, 0x1d28efb0bacd11678e33a9ac63b9bd19329a1cd129c6b048f6029b63c9bc0cb69b3d48acbb96ab3c2abcf55cdfe07bcdf4338ccf88cdf5c489c6879b317379c6648a9858abbbd78af2379ab8d9aba58abdf5fbdef11cdeb3ddeff576bcf102379f6),
  (0xde6472, 0x33d78ece47ab2f857838a69bedc69af6138ad3757ac63357f5b5694e3356c6248a985abdf5fbdef11cdeb3d8abbbd78af2356a3d756b0d8bcdf43deff576ab3c2abcf556bcf10235f39),
  (0x6f3, 0x2f869bbfa7ab33d369c6578e61d69af6038ea01048d69238f625694e357ac63356c6248a985abdf5f357f5b56a3d756b0d8bdef11bcdf43cdeb3ddeff576ab3c2abcf55235f398abbbd78af236bcf10),
  (0x470, 0xbe8378f63),
  (0x6f5, 0xbeb378f63),
  (0x715, 0xbec378f63),
  (0xb0, 0xd5c237f64),
  (0x90, 0xd6e237f64),
  (0x6f7, 0x9f8237f64)
]
private def learned45 : Array (Nat × Nat) := #[
  (0x6fb, 0x9fa237f64),
  (0x6fd, 0x9fb237f64),
  (0x6ff, 0x9fc237f64),
  (0xf2, 0xd59047f68),
  (0x92, 0xd6d047f68),
  (0xcf7, 0xcaa37af69),
  (0xcfb, 0xca837cf6a),
  (0xcfd, 0xca737df6b),
  (0xcff, 0xca637ef6c),
  (0xb2, 0x7ed057f67078f6d),
  (0x34dda72f5878b0459e30ad5, 0xd710457d6235a8e57a2f857838a457c1a5797d979abce378f63057f67),
  (0x1a6f7bf78f34e6afb159, 0xd710457d52354e3456c1e569f7456a3d735637f56b0d86bc36ebcdf4378c33478b302def9c708a93a8ce20878aa7a36bbef6bdbd46ab4087ab33d378f6367ef72),
  (0x473abdc561af4ad4, 0xd856b26dbcde243564e33576c4235f0c457c1a579c0238a9fd38da0078abbd237f64),
  (0x34def7ef1e239b4e6af757d, 0xbaa8bd45a78bd8258bc108bc0b8458a2cbce458145c9a57bc175ae8b5457f0c045d712356c435768158a26957a2f8569f766bc25daef0e68acd7f8aeaf478abbd8abf7545ac095ab92605a7ea07a7e547abc57ab33d8efb8e36bbef6bdbd438a9fd68bca338b9fe047f687bce00237f6437af69057f67),
  (0x34deaf757ccdfbc59e30ad5, 0xf3748c8f83ab3718cdba178ce3035a380145a2b3576925ab14b57838a457c1857a91069dbf7369c7a47a8d57ab142048f6e378f63237f64047f6867af6f057f67),
  (0x1a6f7bf78f11cda7357b, 0x1495ab8ac35a9ef045d7145a5ba2354e3456c1e569f7835638c56a1466ab38236abf36adbd2ade01378bd82defe9478aa7a8bc0d0cde0598ab13ebcd151abdf779ad18a9ab40c38b9fe68aca438a9fd9bd406378f63047f6867cf7067ef72),
  (0xbdf9c7116379d, 0xe532356c478f326357e27deff437bd2a8237f647bce00),
  (0x38c1cdeaf579c, 0xd8278b3868bc0d09ab0c6047f68378f63),
  (0x5efce3979d, 0xc17457f7a57b9157bce00057f67),
  (0x69bdefde3c473, 0x19239b25e9bdbb4239a028acd7f8aeaf439a61a78a38f9bc0cb369bfa69bf79abc0c69abbe178bd828bc0d0bcdf7c38da0038b9fe38a9fd047f68378f63),
  (0xd37bdfbc7af38d38, 0x2ed39b1927ac2c79bdbb4aceb7b7ae3328acd7f8aeaf49de01778a38f69d3ad9bc0cb369bfa6bdbd423965a238f7ddefe94cde05937af69047f68378f63389f66),
  (0x7dfa2ce2bc8b0, 0xa2c58a248145c9a57dc15237f64),
  (0x5efde3d79c69cc5f5e30f17, 0x2f857a6815694e33576c4235f0c457f7f35637f56b0d86bc2eb7ac2c7ace10e7ab3887ae3328acd7f8aeaf436bbef6bdbd47de022defe94cde059458c1058b92137af69237f64378f63047f68058f7337df6b),
  (0x1a6f7bf78f55eef38718, 0x9ec357e302354e31457b178c37145a5ba35638c456c1e14aa3f3ab14e56a146569f784abb8123a652abdf7538a3918abbbd78af8078ba838bd22e8be224238f7d6abd3036abf36adbd2ade0139adbd678d3357de022defe94cde05969bf7e237f64378f6337df6b),
  (0x17bf78f34deaf779c, 0x8d547ac797abbc668a2668ab23c68b0ce8bcd8278b38538bf81378f6337af69047f68),
  (0x5efcef979d, 0x5e08bdbaa38df7c78be18),
  (0x34def7ef1e, 0x13ade0bb9adbd6bce8e08adbb68bcd8278d33547bc7478aa7a78b3857de0229ab0c68ab0c738bf7bdefe94abcf82cde059bcdf8339a1af23965a238f7d3bd3309aebd17bce00047f68378f6337df6b389f66),
  (0x5e737c0f19, 0xc7abc8d58aba7a47ac7d78abb68ad0bbade0137abbc69adb7868b0cebce8e08bcd8247bc77047f6837af697bce00),
  (0x69bdefef39158, 0xe58cdba1aef8de78cd857ae2c38ce2026bdbef36bc3a6bc0d856bc3f3564e356937b69b0cb9bc2ed4ac90139b19268cbc4acd11e578a8e239a027ac8da235f0c39a61bace10e457f7f9bdbb436abf504ad688acd7f8aeaf447ac7d4ab26a6ab26578abbdcdfe077de02268bbe048b8f6458c1058b9218bdbaa78bf85defe94cde059047f6867af6f37af69378f63058f73048f6e37df6b),
  (0x5efe3c157b8acb4e5eb68f7, 0x269bcbddcef1d678cd858ce208bce114abd142ace8da7ab8d5047f6867af6f),
  (0xcdfd5edab6f1a, 0xead6abbde8cdba1),
  (0x34def7f79c, 0x8e77ce281cef0343ab14ebdf07eabd2088ced8547cc7178cf886ac11f56ac623564e356938a578a8e235eeb457c1857a91423ac7b7adbc247af877ac11d69bbfaacd1d236938f48a8f08ac26278aa7a8abf86ade0fdabe06cabc0c6bef1d59abbe18bdbaa8bfba578bf85cdfe07defe94cde059147d7d8efb0b78ef84047f6837cf6a378f63057f6767af6f048f6e)
]
private def learned46 : Array (Nat × Nat) := #[
  (0x1a6f7bf, 0xce13bdf83deff43bcdf89),
  (0xd37bced5ed5ad159, 0x40a9bc02669bedccef1e338a3848ac26278be18ace1126ac36d78cd848cdf00238a0038de27357cb73564df36abf57bd09dbdef8a8dfd8778dbda6bc0bebcee1f56b3d76ab40b67df71378f63047f6867be01),
  (0xd37bce91e2af6ad6, 0x26cef0ec9bcbb88add8078abbd8abf8badfcc86ad0f9ade27a7de8e847dc6c7ad2cc3bc0c16bc0bebcee1f56b3d7deff438ceb9b78cd848cdf0036abf56ab40b047f6867af6f378f6367df71),
  (0xbced5ee2b179f, 0xe2058d2d468d2ce5683fd7ad97456be1fade0f6deff438bcbad68bbe047ac7d8add803584af57a68235a4725ab26758b37a78be18235f0c78abbd457c1757b915378f6337af69057f677bce00047f68),
  (0xbce91e2af7158, 0x8ddadf0ec7ad2d9cef0263bc0c1bcef8d9bcbb88add8047ac7d78abbd8ceb9b78cd848cdf00047f6837af69),
  (0xd3778b1ab95e8f1d, 0x4e356938a2359ec578d00357ea8),
  (0x69bde748f157b, 0xe2058d925235a9a68dbd58deb9478df8f57956a35638c48a8f078aa7a8abf8e56af8c79abcedeff43458c97457c1757b915378f63058f73237f64048f6e057f677bce00),
  (0x69bde76af446c, 0x2756acbf4ace02b36a382cef1e57de8e86ab15d8dfd8747dc6d56ae1378d35248dc4756938a38de27578a8e3576c47bd09ddeff43abd08f9acbdc78cd848cdf008ab1578bcbadbce0b39abbe178be1878ae977ac158cde0a6bdef8a67df71378f63047f6837af69237f647bce0067be01),
  (0x34def3b57a, 0xc9323a16745a8ad145a2b3ab3555ab160578be478df8f35a9ef3579ec045d71356d4b235f9157956a78ae9748a55b7ac1584abb8279abcecde0a6457c1757b91548bc7647b8dfabd08f9abbe178be18bdef8a378f63047f687bce00057f67),
  (0x1a6f79d, 0x9378abbbd08ad5578ad7923a602147c7523bf903abd21abcf9247b8df7bce00047f68),
  (0x34dda73be0, 0xc7178cbdd47c8e69bc0cc7cd2849bd00ccdfe07bdef8abcdf93047f6867cf70),
  (0x1a6ed39, 0x7e9ab40cabde9bbdf03dabc053357ea8cdf8e678d35d47cc7157990e78cbdd9bc0547cd067cdee94deff9479bbc9bcdf9367cf70047f68057f67),
  (0x1be16bdbc68d5c6b1, 0xef4579bea2359ec378f63),
  (0x1a6e6b0, 0xf0c457c9a145a2c58a4bc2356c4578be478a38f369bfa458c14589d909bc0cb69bf95bcdf93237f64058f73378f63),
  (0x1a6fbe1, 0xbe9356f9656916d6bc05778ce9b9debb1cdee94abd13a9add0e8afd8169d2d67ad8dcadeb799be18939b2ed7ac8d9acdb7c8acd7f9bd095bdef8a9bc0cbbcdf93239a0239a61a8add8078a38f47ac7a369bfa69bf95357f97378f6337af69047f68),
  (0xd37, 0x4db56b2d0356f0d6bd00fcdeb3ddeff9857a6812359ec357f977ad8dcadeb799be18939b2ed7ac8d9acdb7c239a028add808acd7f39a61a47ac7a78a38f9bd0959bc0cb369bfa69bf95bcdf93bdef8a047f6837af69378f63),
  (0xd17, 0xbfb69af99),
  (0x6d4, 0xbfd69af99),
  (0x9bd9ce2f7ef17, 0xc7f4798d223919279bb879bdbb48aeaf4147d79047f68),
  (0x6705e34738bdfc56e2b357d, 0x1d2acd1168efb0b9ac36f78e33a39a1cc9bd19279bbca239d574797d7089d5608a93a79ab8d9aba5869af99378f63047f68),
  (0xdf03c68d626ae, 0xd57239618089d9239a38623a14e9ab13cabdf9d59a38e8abbbd8acbb978af9c3ab371bdef11abc0c86bc36a6ab37c56b4db56a4decdeb3dcdfe0739b37035947759b36b5786929bc0cb69b38178bf85bcdf432359ec378f63369f9b),
  (0x6f81e346af, 0xbbdebd4abd0ca6bdbef78eb0babcf8836b36e8efb8f6ac11facda596bc0d89cd17b56a3f29ac1bb56b37f569be9cdeb3dcdfe0778bf85bcdf4369c36c378f6369af99369f9b),
  (0xcdfa4695aa46d35a55fd5aead8, 0x1169ac546acdee059a1cb8acbb99abd9478af0c0897e14595bd457c9d456c1c045d7169af99),
  (0x37c119d6bdab666b515b, 0xbcb4797d779bee308a93bcdeb3dcdfe079bc0cb69b38178bf85bcdf4379ab8cacd116047f6869af99369f9b378f63),
  (0x6f808daf17, 0xf7f457f0c8aeaf47de022458c14589d909bc0cb69b38178bf85bcdf43058f73369f9b378f6337df6b),
  (0x459d6fe6b68b0, 0xd58459c0c089d9659a4889adb8b58ea3079a90d145c9a579c1a057f67237f64),
  (0x35856fd162f36, 0x7e2089d9657931e9adb8b045d712356c4237f64),
  (0xdf03c69af77be, 0xc944595462391cc59a1cb9ab37679afa4145a2b457fa339a36f9acfa156bfa056a3d5adeeaeabe06e6abbd83ab355abc0cabce0a7bef012abd00b458c14589d909bc0cb69b38178bf85bcdf4348c8f88cdba1cdeb3d78dd878df1ea8cfb99cdfe075693f0578be43596878acbb978afa22356c4357f9e356f9f378f63237f64379f6569af99047f68048f6e058f73369f9b),
  (0x6f81e34d7b, 0xc17457eeb57b91778ebd4bdefa57bd29d6bdbef36b36e2356c4357f9e356f9f057f6767be01378f63237f64),
  (0x4deef7e8b0, 0xd58459c0b089d9a59b4899bdb87bdf08858ea3079b90e7bd917145c9a579c1a57bc17458c14589d9067be01057f67237f64058f73),
  (0x3585efd16337d, 0x3125797e279b33a089d99045d7178eeeb2356c4237f64),
  (0x37c0f1a, 0x547459c9459b18f2391929bdfa8145a2b457fa7bdef116bcfa6359687578be4357f9e356f9f48c8f839b3708cdba1cdeb3d9bc0cb69b38178bf85bcdf43379f65048f6e378f63369f9b)
]
private def learned47 : Array (Nat × Nat) := #[
  (0x6f80d62d7a, 0xbbd78ad7f8ab2088ac119abd13bacd28f9ab3867ac2ed39a1b739b1929adb9e239c7fade0154798d26ad34979bb8756a4de9bdb9f35637fbdef1156b0d8cdeb3d9bc0cb69b38178bf85bcdf43147d7b8ced8578dacc8de01968dbbf7cd8e647cc7178cfa9cdfe072359ec578692047f6868af9a69af99378f6337af6937cf6a369f9b),
  (0x6f80d637bf, 0x13babd2089ab3868abbbd39a1b778ad7f9adb9e8ac119ade015acd28f6ad3497ac2eb56a4de239c7f36bbef356be94798d26bd18c56918d79bb879bdb9f9bc0cb69b38178bf85bcdf43147d7b8ced8569d28c78dacc8de01968dbbf7cd8e647cc7178cfa9cdfe072359ec5786926bcfaa69af99378f63047f6868af9a37af6937cf6a369f9b),
  (0x37c06b1, 0xbe93564db5691c756b34a9abba36bd00fabd00bbdefab5786922359ec8cdd9dcdeb3d78dacc8de01968dbbf7cd8e647cc7178cfa9cdfe07378f6369af9937cf6a047f68),
  (0x2f39be0, 0xa2e58c4a7145e30578be4357fac78cfa9458c14589d909bc0cb69b38178bf85369f9b378f63058f73237f64),
  (0x1be0, 0xfadbcdf43),
  (0x19bf, 0xe94deffae),
  (0xf9c, 0x6767cf70cdefaf),
  (0xf7c, 0x2a77bce007cdfb0),
  (0xf1b, 0xd00357ea8578e9957990d9ac1bd78bd825691ad79ab8a69c05f8bc03bbcdf009beb749aeb739cdba4cdf8e678d35d8cdd8447cc71057f6769af99047f68cdefaf7cdfb0),
  (0x119c, 0xba178cfb2),
  (0xf19, 0x3757bce0078cfb2),
  (0xd3b, 0x36c378f63369f9b78cfb2),
  (0xd39, 0x381369f9b378f6378bfb4),
  (0x139c, 0x5fcdefaf69cfb5),
  (0xb15, 0xd91058f739cdfb7),
  (0x8b2, 0xc14589fb8),
  (0xd626ae, 0xa56abc0b59abe19bcee1a78d3526ab37c38de5dbcd0576acae856a4de6bcf965693f02359ec578692378f6369cfb578bfb467cf70cdefaf78cfb2deffae69af99),
  (0x15a8f1d, 0xbdeabc0256ab134cefb93bceb97abeb958dfd878deacc9ab1c756a3f29bc19b9ce17878cfb2047f6869cfb569bfb669af99),
  (0x6b1, 0xbdeabc0536abbf5bcde2736a34e38d35278dfbb6ad0f9adea5c9ad1b156a3f2569be9356fba78cfb2cdefaf7bdfb1378f63deffae69af99),
  (0xaf2, 0xbe4357fbc),
  (0x46c, 0x6c4237f64357fbc),
  (0x6b3, 0x690378f63357fbc),
  (0x6b5, 0x687379f65357fbc),
  (0x8c, 0xd71235fbe),
  (0xb1b, 0x8a48cdfb3458fb9045fc1),
  (0x1e3937a, 0xc942391a34598ab39b354145a2b9bd095457c1abdef7c57990f59b19fbcd0cb79c19838d352045fc1378f63578fbd69bfb6057f679cdfb7359fc07bce00),
  (0x1e3979d, 0x3125797e2457c1779b361089d9757b9159bcfc3357fbc045fc17bce00057f67),
  (0x26b357b, 0xc9a145d584577e2459c0c57931e59a4ad089d9279a37678cfb258cfc2357fbc045fc1237f64),
  (0x1e388b0, 0x93c8ad251ade0f058aa2c08a7d99ad494145c9a579c1a58d8a88dfb9079ab8d9abfc5abc053bcdfc4deffae358fbf69af99458fb9057f67237f64cdefaf045fc1),
  (0x1e395bf, 0x7d657a2cd08a93c7ad97447ae548deb949bcfc38adbb678af0c457fc6045fc1357fbcdeffae69af99047f68235fbe),
  (0xf1c, 0xc942391cc4598aa39a3539ad0f0adefc7145a2b457fc659a1cb9abfc5abc053bcdfc4045fc1378f6369af99578fbd359fc0cdefaf),
  (0x8b1, 0x895045fc1578fbd78dfc8)
]
private def learned48 : Array (Nat × Nat) := #[
  (0xb1c, 0x493578fbd78dfc8),
  (0x28c, 0xc9a237f64457fc9),
  (0x0, 0xa2f458fb958dfca145fcb)
]
private def learned : Array (Array (Nat × Nat)) := #[
learned0, learned1, learned2, learned3, learned4, learned5, learned6, learned7, learned8, learned9, learned10, learned11, learned12, learned13, learned14, learned15, learned16, learned17, learned18, learned19, learned20, learned21, learned22, learned23, learned24, learned25, learned26, learned27, learned28, learned29, learned30, learned31, learned32, learned33, learned34, learned35, learned36, learned37, learned38, learned39, learned40, learned41, learned42, learned43, learned44, learned45, learned46, learned47, learned48
]

-- The low bits of each word store the next entry in the corresponding list.
private def unpackLiterals : Nat → Nat → Clause
  | 0, _ => (0, 0)
  | fuel+1, w =>
    if w = 0 then (0, 0) else
    let c := w % 8192
    addLiteral ((c - 2)/2) (c % 2 == 1) (unpackLiterals fuel (w >>> 13))

private def unpackHints : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel+1, w =>
    if w = 0 then [] else
    (w % 4096 - 1, w / 4096 % 4096) :: unpackHints fuel (w >>> 24)

private def premiseWord (i : Nat) : Nat :=
  (premiseWords[i/32]! >>> (32 * (i%32))) % 2^32

private def learnedWords (i : Nat) : Nat × Nat :=
  let k := i - premiseCount
  (learned[k/32]!)[k%32]!

private def database (i : Nat) : Clause :=
  if i < premiseCount then ofLiterals (premise (premiseWord i))
  else unpackLiterals 24 (learnedWords i).1

private def hints (i : Nat) : List (Nat × Nat) := unpackHints 80 (learnedWords i).2

private def checkStep (i : Nat) : Bool :=
  let p := database i
  let parents := hints i
  parents.all (fun j => decide (j.1 < i)) && unitPropagate database (p.2, p.1) parents

private def checkWindow (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => checkWindow start n && checkStep (start+n)

private theorem window_sound {start count : Nat} (checked : checkWindow start count = true)
    {i : Nat} (lo : start ≤ i) (hi : i < start+count) : checkStep i = true := by
  induction count with
  | zero => omega
  | succ n ih =>
    simp only [checkWindow, Bool.and_eq_true] at checked
    by_cases h : i = start+n
    · exact h.symm ▸ checked.2
    · exact ih checked.1 (by omega)

private theorem derived_sound {h : Coloring} (hp : Packet h) (ha : Anchors h) (hc : ¬ CupCap h)
    (checked : ∀ i, premiseCount ≤ i → i ≤ finalIndex → checkStep i = true) :
    ∀ i ≤ finalIndex, Holds (value h) (database i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hle
    by_cases hinput : i < premiseCount
    · simpa [database, hinput] using premise_sound hp ha hc (premiseWord i)
    · have chk := checked i (by omega) hle
      simp only [checkStep, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at chk
      apply rup_sound (hints := hints i) (database := database) ?_ chk.2
      intro j hj
      exact ih j.1 (chk.1 j hj) (by have := chk.1 j hj; omega)

-- Check the certificate in blocks so each kernel computation stays small.

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked0 : checkWindow 2505 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked1 : checkWindow 2537 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked2 : checkWindow 2569 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked3 : checkWindow 2601 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked4 : checkWindow 2633 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked5 : checkWindow 2665 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked6 : checkWindow 2697 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked7 : checkWindow 2729 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked8 : checkWindow 2761 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked9 : checkWindow 2793 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked10 : checkWindow 2825 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked11 : checkWindow 2857 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked12 : checkWindow 2889 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked13 : checkWindow 2921 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked14 : checkWindow 2953 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked15 : checkWindow 2985 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked16 : checkWindow 3017 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked17 : checkWindow 3049 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked18 : checkWindow 3081 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked19 : checkWindow 3113 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked20 : checkWindow 3145 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked21 : checkWindow 3177 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked22 : checkWindow 3209 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked23 : checkWindow 3241 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked24 : checkWindow 3273 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked25 : checkWindow 3305 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked26 : checkWindow 3337 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked27 : checkWindow 3369 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked28 : checkWindow 3401 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked29 : checkWindow 3433 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked30 : checkWindow 3465 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked31 : checkWindow 3497 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked32 : checkWindow 3529 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked33 : checkWindow 3561 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked34 : checkWindow 3593 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked35 : checkWindow 3625 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked36 : checkWindow 3657 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked37 : checkWindow 3689 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked38 : checkWindow 3721 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked39 : checkWindow 3753 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked40 : checkWindow 3785 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked41 : checkWindow 3817 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked42 : checkWindow 3849 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked43 : checkWindow 3881 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked44 : checkWindow 3913 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked45 : checkWindow 3945 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked46 : checkWindow 3977 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked47 : checkWindow 4009 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked48 : checkWindow 4041 3 = true := by
  decide +kernel

private theorem allChecked : ∀ i, premiseCount ≤ i → i ≤ finalIndex → checkStep i = true := by
  intro i lo hi
  change 2505 ≤ i at lo
  change i ≤ 4043 at hi
  by_cases h0 : i < 2537
  · exact window_sound checked0 (by omega) (by omega)
  by_cases h1 : i < 2569
  · exact window_sound checked1 (by omega) (by omega)
  by_cases h2 : i < 2601
  · exact window_sound checked2 (by omega) (by omega)
  by_cases h3 : i < 2633
  · exact window_sound checked3 (by omega) (by omega)
  by_cases h4 : i < 2665
  · exact window_sound checked4 (by omega) (by omega)
  by_cases h5 : i < 2697
  · exact window_sound checked5 (by omega) (by omega)
  by_cases h6 : i < 2729
  · exact window_sound checked6 (by omega) (by omega)
  by_cases h7 : i < 2761
  · exact window_sound checked7 (by omega) (by omega)
  by_cases h8 : i < 2793
  · exact window_sound checked8 (by omega) (by omega)
  by_cases h9 : i < 2825
  · exact window_sound checked9 (by omega) (by omega)
  by_cases h10 : i < 2857
  · exact window_sound checked10 (by omega) (by omega)
  by_cases h11 : i < 2889
  · exact window_sound checked11 (by omega) (by omega)
  by_cases h12 : i < 2921
  · exact window_sound checked12 (by omega) (by omega)
  by_cases h13 : i < 2953
  · exact window_sound checked13 (by omega) (by omega)
  by_cases h14 : i < 2985
  · exact window_sound checked14 (by omega) (by omega)
  by_cases h15 : i < 3017
  · exact window_sound checked15 (by omega) (by omega)
  by_cases h16 : i < 3049
  · exact window_sound checked16 (by omega) (by omega)
  by_cases h17 : i < 3081
  · exact window_sound checked17 (by omega) (by omega)
  by_cases h18 : i < 3113
  · exact window_sound checked18 (by omega) (by omega)
  by_cases h19 : i < 3145
  · exact window_sound checked19 (by omega) (by omega)
  by_cases h20 : i < 3177
  · exact window_sound checked20 (by omega) (by omega)
  by_cases h21 : i < 3209
  · exact window_sound checked21 (by omega) (by omega)
  by_cases h22 : i < 3241
  · exact window_sound checked22 (by omega) (by omega)
  by_cases h23 : i < 3273
  · exact window_sound checked23 (by omega) (by omega)
  by_cases h24 : i < 3305
  · exact window_sound checked24 (by omega) (by omega)
  by_cases h25 : i < 3337
  · exact window_sound checked25 (by omega) (by omega)
  by_cases h26 : i < 3369
  · exact window_sound checked26 (by omega) (by omega)
  by_cases h27 : i < 3401
  · exact window_sound checked27 (by omega) (by omega)
  by_cases h28 : i < 3433
  · exact window_sound checked28 (by omega) (by omega)
  by_cases h29 : i < 3465
  · exact window_sound checked29 (by omega) (by omega)
  by_cases h30 : i < 3497
  · exact window_sound checked30 (by omega) (by omega)
  by_cases h31 : i < 3529
  · exact window_sound checked31 (by omega) (by omega)
  by_cases h32 : i < 3561
  · exact window_sound checked32 (by omega) (by omega)
  by_cases h33 : i < 3593
  · exact window_sound checked33 (by omega) (by omega)
  by_cases h34 : i < 3625
  · exact window_sound checked34 (by omega) (by omega)
  by_cases h35 : i < 3657
  · exact window_sound checked35 (by omega) (by omega)
  by_cases h36 : i < 3689
  · exact window_sound checked36 (by omega) (by omega)
  by_cases h37 : i < 3721
  · exact window_sound checked37 (by omega) (by omega)
  by_cases h38 : i < 3753
  · exact window_sound checked38 (by omega) (by omega)
  by_cases h39 : i < 3785
  · exact window_sound checked39 (by omega) (by omega)
  by_cases h40 : i < 3817
  · exact window_sound checked40 (by omega) (by omega)
  by_cases h41 : i < 3849
  · exact window_sound checked41 (by omega) (by omega)
  by_cases h42 : i < 3881
  · exact window_sound checked42 (by omega) (by omega)
  by_cases h43 : i < 3913
  · exact window_sound checked43 (by omega) (by omega)
  by_cases h44 : i < 3945
  · exact window_sound checked44 (by omega) (by omega)
  by_cases h45 : i < 3977
  · exact window_sound checked45 (by omega) (by omega)
  by_cases h46 : i < 4009
  · exact window_sound checked46 (by omega) (by omega)
  by_cases h47 : i < 4041
  · exact window_sound checked47 (by omega) (by omega)
  exact window_sound checked48 (by omega) (by omega)

private theorem finalEmpty : database finalIndex = (0, 0) := by decide +kernel

private theorem anchored {h : Coloring} (hp : Packet h) (ha : Anchors h) : CupCap h := by
  by_contra hn
  have contradictionClause := derived_sound hp ha hn allChecked finalIndex le_rfl
  exact not_holds_empty (value h) (by simpa only [finalEmpty] using contradictionClause)

end OMA.CupCapCertificate

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h hp h1 h2 tail
  exact OMA.CupCapCertificate.anchored hp ⟨h1, h2, tail.1, tail.2.1, tail.2.2⟩
