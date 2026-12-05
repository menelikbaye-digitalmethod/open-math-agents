import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
A reverse unit propagation certificate for the anchored 16-point cup-cap case.
The block of six fixed signs comes from the reduction hypotheses. The other input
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
  h 6 7 8 = true ∧ h 7 8 9 = false ∧ h 0 1 2 = false ∧
    h 1 2 3 = false ∧ h 2 3 4 = false ∧ h 6 7 9 = false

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
  | 1 => [lit 7 8 9 false]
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
  | 17 => [lit 6 7 9 false]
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
  · simpa [holds_ofLiterals, lit] using ha.2.2.2.2.1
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
  · simpa [holds_ofLiterals, lit] using ha.2.2.2.2.2
  · apply block_if
    rintro ⟨hab, hbc, hcd⟩
    exact packet_clause_sound h _ _ _ _ _ _ (hp _ _ _ _ hab hbc hcd)

private def premiseCount : Nat := 1917
private def finalIndex : Nat := 3098
private def premiseWords : Array Nat := #[
  0x1fda86d197dbeef01fdaead01fdaecd197dbf0f195dbf0f175dbf0f01fdb04d01fdb0ad01fdb0cd01fdb2ed01fdb30d001fdb48197dbf4f01fdb4ad01fdb4cd01fdb4ed01fdb50d001fdb6801fdb6ad01fdb6cd01fdb6ed01fdb70d01fdb72d01fdb74d001fdb8801fdb8cd01fdb90d01fdb92d01fdb94d01fdb96d001fdb86,
  0x1db968001db96a01db966d01db96ad01db96cd01db96ed01db970d01db974d1d7b9eef01fb8ecd1d7b9f0f01fb904d01fb90cd01fb930d1d7b9f4f01fb94cd01fb950d01fb96cd01fb970d01fb974d001fdb871b7d9eef1b7d9f0f01fd90cd01fd930d1b7d9f4f01fd94cd01fd950d001fd96801fd96cd01fd970d01fd974d,
  0x1fb70cd01fb72ed001fb7481d9b7f4f01fb74cd01fb74ed01fb750d001fdb65001fdb67001fd9671b9d7eef1b9d7f0f01fd70ad01fd70cd1b9d7f4f01fd74cd01fd750d01db886d175b9cef01db8ead01db8ecd001db90801db90cd001db90601db92ed01db930d001db94801db946d01db94ad01db94cd01db94ed01db950d,
  0x1f9750d001db965001db96701db664d01db686d01db6c4d01db6c6d195b7cef191b7cef01db6e4d01db6ead01db6ecd001db708195b7d0f01db70ad01db70cd001db70601db72ed01db730d001db74801db746d01db74ad01db74cd01db74ed01db750d001db746001fdb69001fb9671d9b7eef01fb6ead01fb6ecd1d9b7f0f,
  0x1b974a01b9746d01b974cd01b974ed01b9750d001b9746001db969001db96b01d9642d01d9664d01d9686d01d96c4d01d96c6d01d96cad1b597cef01d96e4d01d96ecd1b597d0f01d970ad01d970cd01d972ed01d9730d01d974cd01d9750d01f9686d1db97eef01f96ecd1db97f0f001f970801f970cd1db97f4f01f974cd,
  0x1db74c001fb7471d97bf501d9b5eef001fb5081d9b5f0f01fb50ad001fb506001fdb47001fd9471b97df501b9d5eef01fd4ecd1b9d5f0f01fd504d01fd506d01fd52ed001b966a01b9686d001b96ca15197aef01b96e4d01b96ead01b96ecd001b970a17597b0f01b970ad01b970cd01b972ed01b9730d001b9726001b9748,
  0x1b195caf01d94c4d01d94cad1b795cef1b195cef01d94ecd1b795d0f01d950ad01d950cd01d9530d1db79f501db95eef01f94ecd1db95f0f001db947001db745001db74701db4c4d01db4cad001db4e8197b5cef171b5cef01db4e4d01db4ead01db4ecd001db4e6001db508197b5d0f01db504d01db50ad01db50cd01db530d,
  0x1d74ecd1b975d0f001d750801d7504d01d750ad01d750cd01d7530d1db97f501db75eef01f74ecd1db75f0f001b9745001b97470ed95a6f001b94aa10d95aaf001b94ca01b94c4d01b94cad17195aef01b94e4d01b94ead01b94ecd001b9508001b950a01b9504d01b950ad01b950cd01b952ed01b9530d001b974c001db94b,
  0x1974ead01974ecd001975080019750a0197506d019750ad019750cd00197506019752ed0197530d001b9749001b974b01b7442d0ed75a6f01b7462d01b7464d01b74c4d01b74c6d01b74cad01b74ecd001b7508001b750a01b750ad01b750cd001b752801b752ed01b7530d001b752601d7442d01d7464d001d74a8001d74c8,
  0x171b3cef151b3cef01db2e4d001db308197b3d0f195b3d0f175b3d0f01db30ad001db3061d97bf301d95bf301d9b3eef001fb3081d9b3f0f001fdb27001fd925001fd9271b97df301b95df30171d3eef151d3eef1dbd3f0f1b9d3f0f0197442d1517586f0197464d0197486d01974a6d001974ca01974c4d01974c6d01974cad,
  0x1b92e617593b0f001b9306001d95271b759d301af93caf10d93caf1b793cef1b593cef17593cef1b193cef1b793d0f1b593d0f17593d0f1db79f301db59f301db93f0f001f9308001db927001db727001db5271975bd30191b3c6f01db264d01db286d14fb3caf14db3caf10db3caf197b3cef195b3cef175b3cef191b3cef,
  0x1db72b1b957d30001d75271b973cef1b573cef1b173cef1b973d0f1b573d0f1db97f301db57f3001f72e6d1db73f0f001b9725001b9525001b952710f93a6f0ed93a6f01b9264d01b9286d14f93aaf10f93aaf16d93aaf14d93aaf10d93aaf01b92a6d01b92c6d17593aef17193aef15193aef01b92e4d01b92e6d01b92ead,
  0x1972cad001972c6151738ef01972e4d01972ead001972e600197306001b9729001b972b001b7525001b752710f73a6f0ed73a6f01b7264d01b7286d10f73aaf18d73aaf14d73aaf10d73aaf0ed73aaf01b72a4d01b72a6d01b72c4d01b72c6d19573aef19173aef15173aef01b72e4d01b72e6d001b72e619573b0f001b7306,
  0x1b52e6d001b52e619753b0f001b53061b975d30001db52b01d5264d10d53caf01d52c6d01d52cad1b753cef1b153cef1b953d0f1b753d0f1db95f301db75f301db53eef1db53f0f001975250019752710f7386f0ed7386f0197264d0197286d14f738af10f738af14d738af10d738af01972a6d151738cf01972c4d01972c6d,
  0xed5386f0195264d0195286d16f538af10f538af16d538af10d538af01952a4d01952a6d01952c4d01952c6d001952e8171538ef01952e6d001952e6001b9529001b952b001b7529001b752b01b5264d01b5286d10f53aaf18d53aaf16d53aaf10d53aaf01b52a6d01b52c4d01b52c6d19753aef19153aef17153aef01b52e4d,
  0x1db064d01db0c4d01db0c6d01db0e4d01db0ecd001db50c001fb9051d97bf1001fb0ecd001fdb0510d5364f0017526a10f5366f0ed5366f0eb5366f0175264d0175286d10f536af10d536af01752a4d01752a6d001752a601752c4d01752c6d001752c6001752e801752e4d00175306001975290019752b10f5386f16d5386f,
  0x1b70e4d01b70ecd001b750c01d7042d01d7064d001d70a801d70a4d001d70c801d70c4d01d70ecd01f7064d001b9705001b9707001b90aa001b90ca01b90c2d01b90cad01b90e4d01b90ecd001b950c001b970c001d9705001d950701d9064d01d90c4d01d90ecd01f90ecd001db905001db907001db705001db707001db507,
  0x1b5064d001b50aa16d51aaf01b50a6d001b50c8001b50ca01b50c4d01b50c6d01b50cad01b50ecd01d5042d01d5064d001d50a801d50c2d01f5064d001975050197042d0197064d001970c801970c6d01970cad01970e4d01970ecd001b970b001b7505001b750701b7042d001b706801b7064d01b70c4d01b70c6d01b70cad,
  0x1b953d101b753d1019753d101db93f101db73f101d973f101db53f101d953f101b953f100175042d0175064d0175086d001750a8001750aa01750a4d001750ca01750c4d01750cad01750ecd0019750b0019504a0195042d0195064d001950ca01950c4d001950c601950ecd0019530c001b7509001b750b001b504a01b5042d,
  0x1d6ec4d01d6ecad001b96e5001b96e7001b94e5001b94e701b8e64d01b8e86d14d8faaf10d8faaf01b8ea6d01b8ec4d01b8ec6d01b8ecad001d94e510d8fcaf01d8ea6d01d8ecad001db8e7001db4e5001db4e7001db0e501daec6d01daecad0153064d0015306610b3166f001730660019306619753b10001b304a1b973d10,
  0x1b4ec4d01b4ec6d01b4ecad001b50ec01d4e64d1b14fccf01d4ecad1db75ef0001974e5001974e70196e42d0196e64d14d6f8af10d6f8af0196ea4d0196ea6d1516f8cf0196ec4d0196ec6d0196ecad001b96e9001b74e5001b74e701b6e42d01b6e64d01b6e86d10d6faaf01b6ea6d01b6ec4d01b6ec6d01b6ecad001d74e7,
  0x174eca0174ec4d0174ec6d0174ecad001750ec001752ec001974e9001950e50194e42d0194e64d0194e86d16d4f8af10d4f8af0194ea4d0194ea6d1714f8cf0194ec4d0194ec6d0194ecad001950ec001b94e9001b74eb001b50e501b4e42d01b4e62d01b4e64d1914faaf1714faaf18d4faaf16d4faaf10d4faaf01b4ea6d,
  0x19713af019513af017513af0001b30e71972fa6f1b973cf01b953cf01b753cf019753cf01b913cf01b713cf019713cf01b513cf019513cf017513cf0001d30e701d2ea6d1db93ef01db73ef01d973ef01db53ef01d953ef01db13ef0001f30e7001750e5001750e70174e42d00174e680174e64d0174e86d10d4f6af0174ea6d,
  0x190ec4d0190ec6d0190ecad001b70eb14d0fa4f01b0e42d01b0e64d18d0faaf16d0faaf1970facf1750facf001b0ec801b0ec4d01b0ec6d01b0ecad01d0ea6d01d0ecad001530e70152e64d00152e6600152ea810d2f4af00152ea600152ec6001730e700172e6800172e6600172ea810d2f6af175138f0001930e719753af0,
  0x150e60d0150e64d0150e86d0150ea6d00150ec800150eca0150ec4d0150ec6d0150ecad001750e9001750eb00170e4a0170e42d0170e62d0170e64d0170e86d14d0f6af0170ea6d00170ec800170eca0170ec4d0170ec6d0170ecad001970e914d0f84f0190e42d0190e64d0190e86d16d0f8af14d0f8af0190ea6d00190ec8,
  0x1512da6f10b2da6f0eb2da6f01b2c64d1972daaf1952daaf1912daaf1712daaf1512daaf10f2daaf0174c42d0eb4d66f0174c64d0174ca6d00174ecc001750cc001950c50194c42d0194c64d1714d8af01b4c64d01d4c42d0196c42d001970cc01b6c42d01b6c64d01d6c42d01d6c64d0000000100150e4800150e4a0150e42d,
  0x152c4a0eb2d44f10b2d46f0eb2d46f0cb2d46f0152c64d1512d64f14b2d64f0eb2d64f0172c42d00172c6810b2d66f0eb2d66f0172c64d1512d6af1752d84f0192c42d1752d86f1712d86f1512d86f16b2d86f14b2d86f1752d8af1712d8af001b92c91752da4f1712da4f1512da4f10b2da4f01b2c42d1752da6f1712da6f,
  0x172ecb0016ec4a10aed64f0016ec6a150ed6af16aed84f174ed8af170ed8af16aeda6f14aeda6f01aec64d196edaaf174edaaf190edaaf170edaaf150edaaf00130ec50150c42d0150c64d00150c8600150ca80150ca4d00150ecc0170c42d0170c64d0190c42d0190c64d01b0c42d01b0c64d001b0ecc01d0c42d01d0c64d,
  0x1b6f5cb001d4a42d14f6b86f10f6b86f0196a64d001b74a714f6ba6f10f6ba6f01d6a42d01d6a64d10f8ba6f0caed00f0010ec480010ec4a010ec42d0010ec460010ec680010ec6a010ec62d010ec64d0010ec66010ec86d0010eca80010ecaa010eca4d010eca6d0010eca6000000110014ec4a10aed46f0014eca80014ecaa,
  0x150d3ab014ed3ab01752ba6f1712ba6f1512ba6f16f2ba6f10f2ba6f14d2ba6f0ed2ba6f01b2a64d01b2a86d1b973cb01b8f3cb01b6f3cb0196f3cb01b4f3cb0174f3cb01b0f3cb01b6d3cb01b0d3cb00174a42d0ed4b66f0174a64d0174a86d10f4b86f0194a64d00194eac001b94a9001b74a9172d5ab010f4ba6f001d52a7,
  0x170d38b0150d38b01752b86f1712b86f1512b86f16f2b86f14f2b86f10f2b86f16d2b86f14d2b86f0ed2b86f0192a64d0192a86d001b92a9001b72a9001b52a9001b52ab19713ab019513ab017513ab0196f3ab0194f3ab0174f3ab0190f3ab0170f3ab0150f3ab0196d3ab0194d3ab0174d3ab0001b2ca7190d3ab0170d3ab0,
  0x170a42d00170a680170a60d0170a62d0170a64d0170a86d174f18b00190a42d0190a64d196f1ab001b0a42d00152ca710f2b46f10d2b46f0ed2b46f0152a64d0152a86d150f36b0150d36b010d2b64f00172a6814f2b66f10f2b66f14d2b66f10d2b66f0ed2b66f0172a64d0172a86d174f38b0170f38b0150f38b0174d38b0,
  0x14ca64d014ca86d00170ca90016ca68016ca64d016ca86d0018ecab018ca64d010ea42d0010ea68010ea64d0010ea66010ea86d0012eca50012eca700150ea9014ea42d0014ea68014ea64d014ea86d150cf6b0016ea64d016ea86d018ea64d001b6eab170cfab001aea64d01aea86d00130ca70150a42d0150a64d0150a86d,
  0x1536986f14f6986f10f6986f10d6986f0ed6986f12b6986f001b968910eb7a9014f69a6f10f69a6f0ed69a6f174b9a90192b9a9010eb9a9010cb9a9017589a6f17389a6f17189a6f15189a6f14f89a6f10f89a6f0ed89a6f001fb287000eca66010ca64d010ca86d00130cab0012eca90012ecab0012ca86064cb42f014ca62d,
  0x15129a6f16f29a6f14f29a6f10f29a6f10eb569010f4966f10d4966f0ed4966f12b4966f0eb4966f001974890019748b172b58901734986f1714986f16f4986f10f4986f10d4986f0ed4986f12b4986f001b948b001b748b196d5a90192b5a90170b5a9016f49a6f10f49a6f0ed49a6f0019728712ed789010eb789010cb7890,
  0x12b2966f10b2966f0eb2966f0cb2966f00172866001972890019728b00195289170d389016cb38900e72980f1752986f1712986f1512986f16f2986f14f2986f10f2986f16d2986f10d2986f0ed2986f0eb2986f19753a90001b9289001b928b001b7289001b728b001b5289170d3a9016ed3a9017529a6f19129a6f17129a6f,
  0x130e850017308b00152a8710eb349010cb34900432940f0652942f10d2944f10f2946f10d2946f0ed2946f10b2946f0eb2946f0cb2946f00152866001752890017528b150f369000172c87150d369000172a87152b369014eb36900c52962f10d2964f001728681512966f14f2966f10f2966f14d2966f10d2966f0ed2966f,
  0x42a8c0f064a8c2f000eca8b0c6a8e0f042a8e0f0c2a900f0012ea8b0012ca8b10ea926f0eca926f0caa926f00152a890014ea8b10ea946f0eca946f00172a8900172a8b10ea966f00196a8b10ea986f0a6c900f064c902f0012ec8b0014ec8b064c942f00172c8b0016ec8b10ac966f042e900f0012ec8710ce946f10ae966f,
  0x16d4784f0ed4784f16b4784f001b9469001b7469001b746b001b5265001b5267001b5067001b4e67001b4c67172d5a7016f47a4f10f47a4f001d5267001f5267001f4e670019726714f6784f10f6784f10d6784f0ed6784f001b9669001b726714f67a4f10f67a4f0ed67a4f14f87a4f10f87a4f10d87a4f0ed87a4f000ca80a,
  0x14f2784f10f2784f16d2784f14d2784f10d2784f0ed2784f14b2784f10b2784f001b9269001b7269001b526919727a4f17527a4f17127a4f15127a4f16f27a4f14f27a4f10f27a4f001d2a6700174e670017464810f4764f10d4764f0ed4764f0eb4764f0017526c0019526500194e6500194c6700194a6716f4784f10f4784f,
  0x190648001b7069001b706b14f07a4f00152c6700152a6500152a6710d2742f10f2744f10d2744f0ed2744f10b2744f0eb2744f0015264a0017526900172a671512764f14f2764f10f2764f14d2764f10d2764f0ed2764f10b2764f001972690019726b00195269150d387000192a671752784f1712784f1512784f16f2784f,
  0x16ec6b0016c60a0010e6480010e64a0010e6460012ec650012ec670012ea6700150e690014e62a104e742f0c4e742f0014e64810ce744f10ae744f0014e64a00172e6b00170e69150e762f0016e64a174e784f001b0e6900130e6500130e6700130c6500130c670015064a0017306b14f0764f14d0764f0019706b1750784f,
  0xeca6b0010a64a0012ea690012ea6b10ea724f10ca724f0eca724f0012a64a0c4a742f0014a64a130cb670000ec646042c700f0a4c702f0010c6480010c64a0010c64600130c6b0012ec690012ec6b0012ca650012ca6710cad2700ecad2700ecc724f0012ca6c0014ec690014ec6b0014ca67042c740f0014c64a00172c6b,
  0x1d929e701b929e701d729e701b729e7019729e701d529e701b529e7019529e7017529e701db09e701d909e701d709e701b709e701dae9e701d8e9e701d6e9e701b6e9e70194e9e701d0e9e701b0e9e70150e9e70130e9e7012ec9e701d2a9e701b2a9e70192a9e70172a9e70152a9e7012ea9e70000ca60a042a6c0f000ca64a,
  0x174e9c701b0e9c70190e9c70170e9c70150e9c70194c9c701b2c9c70192c9c70172c9c70152c9c701b0c9c70190c9c70150c9c701aec9c7018ec9c7016ec9c7014ec9c7012ec9c70194a9c701b2a9c70192a9c70172a9c70152a9c701b0a9c70190a9c7014ea9c701db89e701db69e701d969e701db49e701d949e701db29e70,
  0x170e9a70150e9a70196c9a70174c9a70192c9a70172c9a70170c9a70150c9a7018ec9a7016ec9a7014ec9a7012ec9a70192a9a70172a9a70152a9a70150a9a7014ea9a701b969c701b949c701b749c701b929c701b729c7019729c701b529c7019529c7017529c701b909c701b709c701b8e9c701b6e9c701b4e9c70194e9c70,
  0x150c967014ec967012ec9670152a967014ea96701752987017509870174e9870170e9870150e9870130e9870174c9870172c9870152c9870170c9870150c987016ec987014ec987012ec9870172a9870152a987016ea987014ea987019749a7019729a7019529a7017529a7017509a70196e9a70194e9a70174e9a70190e9a70,
  0xec64b000ea64b0010a6490012a64b12ec9650174e9850150a9850170e9a500014a42a0012ca470012ec450012ec470014e42a0014e64c00130e4500130e4700130c4500130c470015042a0015064c00170c4500195049001b284500174e470017442a10ea927010ca92700eca927012ec9470150e9670130e9670152c9670,
  0x10eb381010e938100ec938100ea9381010eb56100ec9561012a956100ea9561010eb58100ec9581012a9581010eb7810152978100ec9781012a97810000000030008642b000a6429000c6429000c642b000e6429000e642b0012e4290012642900086427000ca6290012e6290ca472300a648c300c64ae300015042c00000004,
  0x18e80912a898101726981012a69810064298100642ac10000ca80c000eca09000eca0b0642ae1010cab2100ecab2100012a8050ec8b2100014ca09000ec8070ec8d2100642d41010eb341010e934100ec9341010a934100ea934100e633410064334100017520910eb361010cb36100ec936100ea936100a63361000195209,
  0x6429010001308090012e8090ec892100012c80b0012a8090ea892100ec692100ea692100e6292100a629210104292100e4292100c429210064292100015280910e894100014c80912a8941012a694100c4294100642941000174809001728090016c80912a696100c42961006429610172a9810001968090019280917289810,
  0xca6420e1e86420e1c86420e1a86420e1886420e1686420e1486420e1286420e1086420e0e86420e0c86420e0a86420e000000020006420b0008420b000a620b06422a10000c820b000642070642481006426810000c860b0012a6090e4272100c4272100016860b06428a100a428c1006428c10000ec80906428e100010a809,
  0x1b88420e1968420e1b28420e1728420e1528420e1966420e1f46420e1d46420e1b46420e1946420e1746420e1d26420e1b26420e1926420e1726420e1526420e1506420e1306420e16e6420e12e6420e10e6420e16c6420e14c6420e12c6420e10c6420e0ec6420e18a6420e16a6420e14a6420e12a6420e10a6420e0ea6420e,
  0x172ea80e130ea80e12eca80e1b4ea20e12eca20e1f72820e1b52820e12ec820e192a820e172a820e152a820e12ea820e1d72620e1972620e130e620e12ec620e172a620e1974420e1fb2420e1952420e130e420e192c420e152c420e130c420e12ec420e1b2a420e192a420e152a420e130a420e12ea420e1fa8420e1da8420e,
  0x1f2ec80e1d2ec80e1b2ec80e192ec80e172ec80e152ec80e1fb6a80e1d96a80e1fd4a80e1fd2a80e1fb2a80e1db2a80e1f92a80e1d92a80e1b92a80e1f72a80e1d72a80e1b72a80e1972a80e1f52a80e1d52a80e1b52a80e1952a80e1752a80e1daea80e1b8ea80e1b6ea80e196ea80e1d4ea80e1b4ea80e194ea80e174ea80e,
  0x1b96e80e1db4e80e1b94e80e1974e80e1b90e80e1970e80e1b50e80e1950e80e1b96c80e1b74c80e1974c80e1db2c80e1f92c80e1d92c80e1b92c80e1d72c80e1b72c80e1972c80e1f52c80e1d52c80e1b52c80e1952c80e1752c80e1b50c80e1950c80e1daec80e1b8ec80e1b6ec80e196ec80e1b4ec80e194ec80e174ec80e,
  0x1fb9680e1db9680e1fdb480e1fd9480e1db9480e1fd7480e1fb7480e1db7480e1d97480e1b97480e1fdb280e1fd9280e1fb9280e1db9280e1fd7280e1fb7280e1db7280e1f97280e1d97280e1b97280e1fd5280e1fb5280e1db5280e1f95280e1d95280e1b95280e1f75280e1d75280e1b75280e1975280e1d97080e1fd8e80e,
  0x1db9720e1fdb520e1db9520e1fb7520e1db7520e1d97520e1b97520e1fdb4c0e1b974a0e1db92a0e1db72a0e1b972a0e1db52a0e1b952a0e19752a0e1fdaea0e1b90ea0e1b70ea0e1970ea0e1b50ea0e1950ea0e1750ea0e1b96ca0e1b74ca0e1974ca0e1752ca0e1b50ca0e1930ca0e1730ca0e1fdb880e1fdb680e1fd9680e,
  0x1972ec8e1fdb8a8e1fdb4a8e1fdb2a8e1db92a8e1fb72a8e1db72a8e1b972a8e1db52a8e1b952a8e1b752a8e19752a8e1974ea8e1db0ea8e1b90ea8e1970ea8e1b50ea8e1950ea8e1750ea8e1fb6ca8e1b96ca8e1b74ca8e1950ca8e1db90e4e1fdb960e1fdb940e1fdb740e1fd9740e1db9740e1fdb920e1fdb720e1fb9720e,
  0x1fdb974e1fdb972e1fdb952e1fdb752e1db9752e000000001fdb92ae1b9752ae1fdb968e1fdb948e1fdb748e1db9748e1fdb928e1fdb728e1fd9728e1db9728e1fdb528e1db9528e1db7528e1b97528e1b974c8e1fdb2c8e1db92c8e1db72c8e1f972c8e1db52c8e1b752c8e1fdaec8e1b92ec8e
]
private def learned0 : Array (Nat × Nat) := #[
  (0x19ead14, 0x370789324),
  (0xd14, 0x77e679385),
  (0x15a6b14, 0x40468977f),
  (0x15a2af4, 0x412679385),
  (0x15aaaf4, 0x413679385),
  (0x15a2ad4, 0x425679385),
  (0x3ced1a297a, 0x443679385),
  (0x11ea914, 0x4a0789324),
  (0x11a28f4, 0x4a3679385),
  (0x1b44d188b4, 0x4b7679385),
  (0x1bccd188b4, 0x4b8789324),
  (0xda6714, 0x52768977f),
  (0xdaa714, 0x52868977f),
  (0xde6714, 0x529789324),
  (0xdea714, 0x52a789324),
  (0xda26f4, 0x53a679385),
  (0xdaa6f4, 0x53b679385),
  (0x13448dc6d4, 0x548679385),
  (0x2b44d5e6d4, 0x549679385),
  (0x2b4cd5e6d4, 0x54a68977f),
  (0xda26d4, 0x54e679385),
  (0x44e4da66b8, 0x55668977f),
  (0x13448d86b4, 0x55a679385),
  (0x134c8d86b4, 0x55b68977f),
  (0x13cc8d86b4, 0x55c789324),
  (0x3d04da26a0, 0x56a679385),
  (0x4504de66a0, 0x56b789324),
  (0x3cfcda269e, 0x58f679385),
  (0x3cf4da269c, 0x5b5679385),
  (0x3cecda269a, 0x5ce679385),
  (0x44ecde669a, 0x5d6789324),
  (0x3ce4da2698, 0x5de679385)
]
private def learned1 : Array (Nat × Nat) := #[
  (0x44e4de6698, 0x5e2789324),
  (0x3cdcda2696, 0x5e4679385),
  (0x2b44d5e694, 0x5e5679385),
  (0x2b4cd5e694, 0x5e668977f),
  (0x2bccd62694, 0x5e7789324),
  (0x9a6514, 0x5ef68977f),
  (0x9aa514, 0x5f068977f),
  (0x9e6514, 0x5f1789324),
  (0x9ea514, 0x5f2789324),
  (0x9a24f4, 0x5f5679385),
  (0x9aa4f4, 0x5f6679385),
  (0x3ce49a2498, 0x5fc679385),
  (0x49226a, 0x608234601),
  (0x26a, 0x7aa123611),
  (0x24a, 0x6101347ab123611),
  (0x11dc04e136, 0x628123611),
  (0x11dc04e0d6, 0x62f123611),
  (0x234411e0d4, 0x630679385),
  (0x234411e0b4, 0x633679385),
  (0x2b4415e0b4, 0x635679385),
  (0x2b4c15e0b4, 0x63668977f),
  (0x11c404e0b0, 0x637123611),
  (0x11bc04e0ae, 0x63b123611),
  (0x11ec04e09a, 0x63c123611),
  (0x11e404e098, 0x645123611),
  (0x11dc04e096, 0x64b123611),
  (0x11d404e094, 0x652123611),
  (0x1b440de094, 0x659679385),
  (0x234411e094, 0x65d679385),
  (0x11cc04e092, 0x660123611),
  (0x11c404e090, 0x662123611),
  (0x11bc04e08e, 0x664123611)
]
private def learned2 : Array (Nat × Nat) := #[
  (0x11b404e08c, 0x666123611),
  (0x4e06a, 0x66c234601123611),
  (0x4e04a, 0x66d234601123611),
  (0x4e048, 0x66e123611),
  (0x11b404e02c, 0x670123611),
  (0x6a, 0x7bf012674),
  (0x4a, 0x7c0012674),
  (0x48, 0x7c1012674),
  (0x2a, 0x6720247c4012674),
  (0x28, 0x6730237c5012674),
  (0x68d, 0x675234601123611012674),
  (0x68f, 0x676234601123611012674),
  (0x691, 0x677234601123611012674),
  (0x693, 0x678234601123611012674),
  (0x695, 0x679234601123611012674),
  (0x697, 0x67a234601123611012674),
  (0x699, 0x67b234601123611012674),
  (0x69b, 0x67c234601123611012674),
  (0x69d, 0x67d234601123611012674),
  (0x69f, 0x67e234601123611012674),
  (0x6a1, 0x67f234601123611012674),
  (0xd5e46d, 0x680123611012674),
  (0xd6246d, 0x681123611012674),
  (0xd6646d, 0x682123611012674),
  (0xd6a46d, 0x683123611012674),
  (0xd6e46d, 0x684123611012674),
  (0xd7246d, 0x685123611012674),
  (0xd7646d, 0x686123611012674),
  (0xda246f, 0x687123611012674),
  (0xda646f, 0x688123611012674),
  (0xdaa46f, 0x689123611012674),
  (0xdae46f, 0x68a123611012674)
]
private def learned3 : Array (Nat × Nat) := #[
  (0xdb246f, 0x68b123611012674),
  (0xde6471, 0x68c123611012674),
  (0xdea471, 0x68d123611012674),
  (0xdf2471, 0x68e123611012674),
  (0xe2a473, 0x68f123611012674),
  (0xe2e473, 0x690123611012674),
  (0xe6e475, 0x691123611012674),
  (0xe72475, 0x692123611012674),
  (0xe76475, 0x693123611012674),
  (0xe7a475, 0x694123611012674),
  (0xe7e475, 0x695123611012674),
  (0xeb2477, 0x696123611012674),
  (0xeb6477, 0x697123611012674),
  (0xeba477, 0x698123611012674),
  (0xebe477, 0x699123611012674),
  (0xec2477, 0x69a123611012674),
  (0xef6479, 0x69b123611012674),
  (0x126e495, 0x69c1247ac012674),
  (0x1272495, 0x69d1247ac012674),
  (0x127a495, 0x69e1247ac012674),
  (0x12f6499, 0x69f1247ac012674),
  (0x133a49b, 0x6a01247ac012674),
  (0x137e49d, 0x6a11247ac012674),
  (0x138249d, 0x6a21247ac012674),
  (0x2bd496224d, 0x6a3012674),
  (0x2c5496624d, 0x6a4012674),
  (0x2cdc96a24d, 0x6a5012674),
  (0x2cec96a24d, 0x6a6012674),
  (0x2cf496a24d, 0x6a7012674),
  (0x9a224f, 0x6a8679385012674),
  (0x9a624f, 0x6a968977f012674),
  (0x34dc9aa24f, 0x6aa012674)
]
private def learned4 : Array (Nat × Nat) := #[
  (0x34ec9aa24f, 0x6ab012674),
  (0x9e6251, 0x6ac789324012674),
  (0x4d6ca6e255, 0x6ad012674),
  (0x4f04a7a255, 0x6ae012674),
  (0x55ecab2257, 0x6af012674),
  (0x2ce4d6a26d, 0x6b00137c7),
  (0xda226f, 0x6b16793850137c7),
  (0xde6271, 0x6b27893240137c7),
  (0x4dece72275, 0x6b30137c7),
  (0x4dfce72275, 0x6b40137c7),
  (0x2bd516228d, 0x6b50147c6),
  (0x2cdd16a28d, 0x6b60147c6),
  (0x2ce516a28d, 0x6b70147c6),
  (0x2ced16a28d, 0x6b80147c6),
  (0x11a228f, 0x6b96793850147c6),
  (0x4d7526e295, 0x6ba0147c6),
  (0x4e05272295, 0x6bb0147c6),
  (0x2b4455e02d, 0x6bc679385),
  (0x2b4515e08d, 0x6be679385),
  (0x2bcd16208d, 0x6bf789324),
  (0x3cdd1a208f, 0x6db679385),
  (0x3ce51a208f, 0x6dc679385),
  (0x3ced1a208f, 0x6dd679385),
  (0x3cf51a208f, 0x6de679385),
  (0x3cfd1a208f, 0x6df679385),
  (0x3d051a208f, 0x6e0679385),
  (0x44e55a60af, 0x72468977f),
  (0x44ed5a60af, 0x72568977f),
  (0x4dede728d1, 0x760679385),
  (0x4e75e768d1, 0x761679385),
  (0x8d0, 0x38b3467c9678778),
  (0x8f4, 0x78646781c)
]
private def learned5 : Array (Nat × Nat) := #[
  (0x8d4, 0x4aa47981d46781c),
  (0x28f, 0x80c46781c),
  (0x914, 0x78547981d),
  (0x2f3a77babdc5ee2baf3c, 0x3123785bf2377e078a24e8ab2633792dc78b2e089d2dd34d7d0678778789324),
  (0xf3d, 0x7bd23638d04681536779a01267467877846781c34d7d0),
  (0x113d, 0x2dd78932479d822),
  (0xbcfd5ed9ee936, 0x7bd04662c23638d09a73b3674969ab1f001267446781c6787783497cc),
  (0xf37, 0x7bd23638d04681236779f01267467877846781c34a7cd),
  (0x1137, 0x2ef78932479a825),
  (0x37c179dabdcd70da2cf9, 0x30078c1c32674e98cd00523a7b7cde77204a7174ab4593ab5c967877879a82501267434a7cd34d7d0),
  (0x179dabdcd704a0f1a, 0x7b704a71723a4eb4ab45b2783073783063ab5c978b22a8bc1be2377e03791c001267434a7cd79a82567877889a82634d7d0),
  (0x6f82f3aad38ce2ce1e3b35e, 0x21268d01768c1a58de1b59bc1bccde00579a825),
  (0x1be0bced5ee6b8094, 0x3468c1dacdf0b659a58aaef57b9ae82978d2fa37845b59b4584ab772cde0058cd1c378c8285684283597943567a026728456728267b8272357be04565b45978736738d2367bd39a1df0467ba1276542397b89ac1d1acd0f42791c17bd5a337b2952377e03791c07bc1c4bde00a8bd1c278b22a8bc1be34e7d134f7d234a7cd79a8253497cc0126743457c867877846781c89a826),
  (0x9afa2d5674b37, 0x7be2353d50456cc35958a01267434e7d1),
  (0x25602b0cf9, 0x7bd23638d04661b36745901267467877846781c34a7cd),
  (0x15a2ad2, 0x7be0458102354284564273567a00126743457c83497cc),
  (0x9580ac134516ab39, 0x7be23579404561a35945801267434a7cd),
  (0xdf05e76af735c, 0x82b59a1da59c75c68c0349cd033cdf0b6aef70c9ae82959b82e56882d45978726728436728356728267b82c0ab744cde0058cd1c378c30678d2fa37845b4ab71904a65104982a7bd5a3bde00a37b2958bd1c22377e078b22a3791c09ac1d149a1cc7bc1c48bc1beabd11589c2458ac2df78a24e8ab263acd0f43457c879a82534a7cd34e7d16787783497cc89a82679d82289d823),
  (0x56fe6bb358, 0x7b804970a2391f149a1f039a5a90126743497cc34e7d1),
  (0x13bf8ceb674d5cf5c59c24d9e3646c, 0x4163574945783c957a2a459d58d56c4193593e63497cc34e7d1),
  (0x4efeb3b57d78bcdf66b319d6ce9ab99f0f7c, 0x4145783c945762a59d6d557a2b30457be2575ff23583178c30637849849a76b09a73d2377e059b75b45978737978d7ac2acbdf0623672837ad28bbde0753457c80126743497cc),
  (0x13bfbced6feaf719d6ce84d926c8b559c1ab9efb7bf, 0x40a57b3cc45762a59d6d557a2b30457be2575ff2358317ad5a27ac5a178c3067bc29537a2c42377e037978d3672be67a82437b5a3bce0997ab2e1ace0e1acd0f437849878a24e8ab2633457c801267434e7d167877889d8233497cc79d822),
  (0x277f79dadfbd6233ad9d49b22d4de4b3835745f5e36470, 0x3bd59d6d53597d60457be38b22f2358318bc2e07ad5a278b31237a2c423853d01267479d82234e7d1),
  (0x4efef3b5bfacebd6233ad9d09b24d916a6f259c2b4e2faf1b, 0x7be04562a57a2b22358314574143575397ac6fe7ad6ff5787303797e00477bc0577b323783447a2c33567a15797825694265897800126743457c83497cc3477ca),
  (0x78b84d8de4f1a, 0x7bc04762d2373064783050126743477ca),
  (0x1be0bced6feaf6ad3, 0x2c067b83267a8247bd833bce022bde00a8bc2298bd8353567a19de0167ab2e19bd197abd115acd0f48cd0056cd006cef007cde77959b7594593f059a7769bc1ad78c83637849849a76a09a73a9ab8309ad82f78a24e8ab2633497cc67877889d8233457c879d822),
  (0xdf05e76b7f57b, 0x22bce8248bc2e067a2bd78b30a56782d568837cef00749a76acde7799ab8309ad82f7ab2e179d822678778),
  (0xdf05e76af579e, 0x7cde09acef021),
  (0x1eb2cf7, 0x7bd23638d0466e13675df34b7ce46781c678778012674),
  (0x5e76b7ef5dce0e6fefc26d0, 0x74109b6249bc1a967b28e49b7127bc2db9be17c79e81679b81304965c0697af0467bd23638d46781c3497cc012674678778),
  (0x37c179dadfab41ebb9e1, 0x7b82391aa0497129bc76e49b48139b57e67b28d9be17c7bc2cd79b79d79f79736783bbef057cde007cdf001bce839abc8380126743497cc34f7d234b7ce),
  (0x179d5683d7deb79e0368cdfda2f9bf, 0x7b82391aa04971239b57ebef0567cd27367c5927ce272cdf030ace0258ac1a39bc76e49b4817be59167b28dacd2da7bc2db79e79969b59836954d37978d01267434f7d234e7d13497cc)
]
private def learned6 : Array (Nat × Nat) := #[
  (0x37c179dadfa4d95a46d1, 0x24112855428a5100367b92397b839b57d049710bde074bdf05e49b486abd2448bd2438de018adf0ba8ab11b58d23f58a4953583f858c3739bd1888cd005acd003cde83d36849738a24068a2382387e29be17c8ad2d438978c67d59379b79d79e79937978d78a3187ac2ae7de26d7ae29acef83c7ad29e67a83a7ab12057a4943574162357d3356387578386abc83856782d01267434f7d23497cc34e7d134b7ce678778),
  (0x8ae345d271159, 0x4ab23824046848d38a48612361114681f3497cc),
  (0x1be0bced6fd26cad2, 0x62467b28e09b7407bc2dbcde0058cd37358c3f835849558a10a8ab83fabd2d9bde00d49b70d5bd3789bc1a135b39c68a23869b6f15bc3758ad2d49be17c67d6e779e81679b81304965c0697af3697dc0467bd23638d36783e7de26d7ad29e7ae29a67a83a7ab12057a4943574162357d378a31835638756782d578386abc83846781c3497cc46981e012674678778),
  (0x6f82f3aad39bda2b9a326d0, 0x7308cd005578414cde74045780809b6250576391454bf0567b478c2ff23638d5673895797825694265897803457c8123611012674678778),
  (0x9dfa2d5670b3d, 0x7be2353e60456d535958d01267434e7d1),
  (0x56fd16af5d09c2be67c208d, 0x3b157a40d59e6d74576233457c8),
  (0xdf05e76b7e93649c3cfa2b8d17, 0x3b159e56957a40e3593f12357be0458439ef12f35747ecdf03057b29309b740acd2da7bc2dbcde0058cd3c259d8427ac2b77ad2a737a4857ab11f68c36659b48c59a7582377e067a4962367da45978737978d36784168b22d8bc11e8ac11d8ab83f45649c3684979de016abc8389ad1cc5688409bc1a934f7d20126743497cc3457c879d822),
  (0x6f82f3b5bf49b24e1e7d15c, 0x2402387e238a4863897898ab11a36823968a844abc8383497cc),
  (0x6ae78e36755ec46c, 0x7a25782f935740e56c4193497cc),
  (0x37c179dadfa4d9270f3e, 0x8115784150457be3585fe23584645740d57a3cb6cd006acd003cde2618bc22a78d59f78b4847ac2b759d84237831f2387e237a48559b48c2377e038978c7ab11f45978737978d67a31b36731978a2d48de2018ad84589e2d19de016abc8383567a15688400126743457c867877834e7d13497cc78932479d822),
  (0xf3f, 0x7bd23638d04681636779901267467877846781c34e7d1),
  (0x113f, 0x2d178932479e848),
  (0xdf011b737caf6, 0x11ade8476ad3b949b70d36a32e9bc1a46ac3c559b3d249a7079bd1882364bf59d6d504965a79b6c01458084593f09ac1d245740d59a2ea7ac2b29de0163597d65792d03577d456a41f4568100457be567387356604bcd002acd00379c81b9cd00479e8481236113457c879a82546781c67877814681f01267479d822),
  (0x6f808daaf759e3d69ab55be, 0x32e2366033672af36a3b91576bd67a3bf6ad0117ad0100157c23597d656738735660412361167877814681f012674),
  (0xdf011b737cb3c, 0x5e378a2373783068ab11a8ad17978c1872377e068a49789b79379b79d37978d36836636738d2364bf9be6d014580a9bd3d259b1a49bc70d49b84749a70a9ad1c759a6c99ab118abc838ade84b04965b68c3c26ac3c57ac3cb4593b63597d635b7d856882d56a41f4568100457be567387356604bcd002acd0038cd00557a84a34b7ce6787783497cc12361179e84879a8253457c814681f012674),
  (0x6f808db9be, 0x6390577300567b457841478c2ff23638d4574ba3677874596d559d84c8cd0059de0160457be5673873566040126743457c867877847981d14681f12361179d822),
  (0x6f808da8b4, 0x745abc117bce08b9ab6ea9bc6ef69a1c669b18acef0289ad7349bd7362697fe9ce6f3ade00fbde00a69c1678ad72d8bd72f0ab61c9cd73789c81989b8180576390597b13697dc0467bd0567b412660e57841478a31978b30b23638d4574ba36778759a3f059b3e559c3d456882d567387356604cde84d89a82646981e0126741236113457c867877847981d14681f),
  (0x6f808da46f, 0x10f6ab728abd73cabc09cbde00abcd74009b62609a62e8ab3ef8bd3c89bc1a49ab1ec57841459b80a59a80945780878a31978b30b0576391454bf36a7dd3677da0567b43597d65792d03577d456a41f456810567387356604cde84d59d6d545984e0457be9de0163457c867877812361101267479d82214681f79e848),
  (0x8d35a22d48e113a67b4565eb6f58, 0x6d359c3da9ce15337a2c4abe100),
  (0xdf011b5160b37, 0xa8bd3c8bde3a078b3127bd2883783a837b4517bc0a967b3ab78c20e5ae6d84ac71cbcd8385ab3a45ac3a58cd1b4aef0b0acd0e3abc117abd106ade0c15ad3d004a64e9ae6cc9ac6ca9ab6c945a4b59ad3d135a7d7cde84d59d6d545984e0457be9de0162377e037978d36738d23684f57b40a57841434a7cd67877889a82679a8253457c879d822012674),
  (0xdf011b516159d, 0x3b359e6d77bd2889ef12e37b472cdf02ebde00a7bc0a98bc3e38bd3c8bcd77978b313abc11f67b3e73784981376297ab3eb59b6d078a24637a2b759c75c49c7139be17f49a76c8ac2607ac2da09a73e9cd173cde84d04965b59d6d545984e0457be9de0162377e037978d57b40a5784149ad1c79ac1d89ab1ec67a3f259a8513597d636738d23684f3497cc0137c767877889e84979e8483457c879d822012674),
  (0xd6847057bbd6eaf6b3a, 0x2c47ab3e437a3da),
  (0x234d688b579d11c2270af7579cd659ecf5b78bd6fef7f79c, 0x3eb7ab10d37a2a7abd15c7ad1589ce6d359c853abc09c8ab3ef59b6ce9bc0a3),
  (0xdf011b51606f2, 0x17c7ad2a79be6d037a39e59b1a85bc6d99bc76e45b4b049b847bce09abcd85449a70abde00aade00f8bd3c88ad3c778b31278a31f35b7d8cde84d04965b59d6d545984e0457be9de01679c79b2377e037978d89b2e879b79d57a40d5784149ad1c79ab1ec7ac0eaacd85267a3f259a8513597d636738d23684f79e8486787783457c878932434b7ce34c7cf79d822012674),
  (0x469ad0d719bf45ac4e0de779d, 0x20e8cd17a78c39d9be6d05bc6d959b3ea45b4af78b22a8bc261bce09a6787783457c889e849),
  (0x6f808da8b0, 0x6d79ef12a59e3b38cd20ecdf02d7bd28878c3d9abc3e437b3db59c6d39ce1558bd21f7bc0a978b3ea67b3e759b6ce9bc0a3bcd856bde008abd3ca7ab8508ab24e78a3f43788557ac0eaacd85267a3f259a85157a40d57b40a3597d635b7d8cde84d59d6d545984e0457be9de0162377e037978d89c2e279c79b89b2e879b79d36738d23684f89e8496787783457c878932434b7ce34c7cf79d822012674),
  (0x469ad15a68b523711c9e3379c7bebd648ed7bf, 0x36e68a3ee3683e88ab09c68b0a5abc3de8bc3dd3ab11159c6d338b224abd2d99ce1598bd2d679c79b59b6ce9bc0a389b2e879b79d36738d79e84878932434b7ce67877834c7cf),
  (0xdf011b6f38f5b, 0xe568a3f38ac3dc36836838a25659c75c68b4078ab2de9cd1668bd00aabd008bde85823a53137a40f7ab2c159a6caacd2da57a6c29ac1d256882dcde84d79c79b2377e037978d2387e238978a36933d69d3c35694245673873566045792d057d6c87de01d67d3b859d6d59de01678a31d78b30f5788117bd28557b6c57bc0a967b3e759b6ce9bc0a389b2e879b79d45984e3597d636738d23684f4578570457be3577d479d82279e84801267467877878932434b7ce14681f12361134c7cf),
  (0xdf011b6f38cf6, 0xabde1b68bd0a89ae3a18bc1d459a1d85ae6d89ac73eaef0b4acd0eacde84d78b30f5788117bd28557b6c57bc0a967b3e759b6ce9bc0a389b2e879b79d45984e3597d636738d23684f45a4b447a2b67ae6c409a62a57a2b37ac8592577f65792d03577d412560f4578570457be79a82501267412361179e8483477ca67877878932434b7ce),
  (0x6f808db79c, 0xabde1b68bd1c29ae6cc9ad70a59a3f249a496ade0c767a85a7ae6c457a2b37ac8597bd28557b6c57bc0a967b3e759b6ce9bc0a32577f65792d012560f04965b89b2e879b79d7de01d67d3b836738d23684f59d6d545984e9de0163597d678b30f5788114578570457be3577d479a8253497cc01267479d82267877878932434b7ce12361179e848),
  (0x37c046d, 0x2a17ad17c57a6c1ade00f7ab10d67a3f28ad20d9be6d0abd39b59a6c98ac19e59b1a45ab1259ab1189bc740abc7445bd40809b6230ab61957b2927bc2dbbcd85b8cd2d778c30278a31d57d6c85788114578577de01d67d3b879b79d36738d23684f59d6d545984ecde84d2577f65792d035a7d73597d63577d40457be12560f9de01679a82579e84834b7ce67877801267412361179d822),
  (0x8d88b4, 0x38d2365613677873564b65694236787783457c846981e)
]
private def learned7 : Array (Nat × Nat) := #[
  (0xdf02cf2f3ab37, 0x117abc82f9ab5dd9ad3d13593b723585c89a82634b7ce),
  (0x1be03682b52f3b5be, 0x62467b28d09b7407bc2dbcde003acd33b9bc1a15ac3a769b76635a3779bd1865ad0128ad00f78a31979b813567790356561bde00d5bd37835b39c5bc33c67d6e77de01e57d33e35741657833778d2f323585c69d6f59de0163697dc0467bd23638d46781c79e84846981e01267467877879d822),
  (0x1be004a9b415a979d, 0x6ea9ab11869a1c5abc8389ad70a49a840ade85f0467bd56879135656123585c3697dc23638d46981e79a825678778012674),
  (0x6f8012b79c9bec571a2f57a, 0x710bde00849b83fabd0a08ab09c),
  (0x8f56b55eceb157c, 0x4a846a6f623a1116ab10e12361114681f),
  (0x23cda8ad056b3df6af77bf, 0x62c67a2bd09a73c7ab2d9abd8623ab34f9ab1e969c6f369a6ed9ce1599ae1b679c81446781c79e84846981e79a825),
  (0x8fcdfcd6d5eccf7, 0x73eacd0eb09a62c7ac6e246781c),
  (0x1be004abc65e2e08f36a2b415acad2358de723395bf, 0x4ab2382404686e838a34d8ac0e6acd2da7ac2ae67a86458a49557a35d3583fc49a70a69a7649ac1d469c6f258b3729ad1c28bc20c9cd1658bd00abde863abc86168a2388ad2d423585c79c81467d6e77de01e57d33e69d6f59de016cde0029bd1897bd28267b6e47bc0aa57b35469b6ef9bc0a389b2e879b81312361114681f79e8483497cc46981e79a82546781c78932479d822),
  (0x13766fe2f693667d45699ec6af, 0xe658a495acd2da3583fd7ac2ae58b3791356075677a03497cc79e848),
  (0x9535a91b8d62d19bdfab4eaf6937, 0x28668d3647bd1b636845a57b4579ae58a4ab71959a1eeabd10604a6519ab70379a82534a7cd34e7d189a826),
  (0x4a9ad5e7446ebce1ac5a337bf9ce56fd5a7158, 0x58c9ce15859c1697ad2a268d36436849757a49449a86768a251abc09c34e7d13497cc),
  (0x22f5be059e45615a75be, 0x13bcf083abc11a68b3c168a3c08bd21e8ad00f),
  (0xbcea4e37c15bf, 0x4919ab11849a847abc83879a82579e848),
  (0x26faad057c5e7c11f3be, 0x6e57bd07667b28dbde14d7bc14446781c79d822),
  (0x26fbbe157c023d278cf9, 0x742bde07609b6247bd46446781c),
  (0x127008fabe9d60d5f57a, 0x1216ab6f756a49346a4a849a49023a1274ab1263497cc12361114681f34a7cd),
  (0x47b45c8ef15d, 0x4ab2385264686e938a4d83ad7eb12361114681f),
  (0x5efb7c315878c84de2b8b16, 0x1c28bd0729ad73f58b253ade0c379a825),
  (0x479d69e32d5c9af2c655ad17b, 0x7dc23632c3691b836a4e469a6eb6ac32d9ac1d446981e79a825),
  (0x8f3ad6f855a0d5c9af2c66f38ad6, 0x7dc23632c3691b836a4e469a6eb6ac0ee9ac0e3acd7470ac61767c2737cd2cfcde03a8bc87079f81778b30a46981e89a82646781c678778),
  (0x8f3b06f855a09377ad5e70da2fbf, 0x2cf7cd273cde03a67c1e08bc1d49ac70939a4d1acf0d59af1b004965c0697af79f81778b30a79a82567877846781c),
  (0x11e477bdf6f855a15bf, 0x26967d4457de87236738d2367dd36a54456a871bcd1c47bc28d67b6e57bd07658b0729ae70c7ac6e257b4578bd1c249a1cc67a29e4ab44b6ad7399ad73f7ad2ccaef0b84ad71e04965c0697af79f81709a7ad06a7ae04a7b73ac7ea3af7ed4bd07c78b30a35741657838a2357d335638734a7cd67877879a82546781c3497cc34b7ce012674),
  (0x23c8efbe156824dcda335d, 0xbd7ce26fcef022bce86b67c1e08bc1d457b1f29ac7079ab704acd0f39bd194abd11367d2699de71639b4e77de0cd49d466adf70b39a4d9ade76d04965c0697af3ab7e93ac7ea78b30a35741657838a2357d33563877ad4d737a5312377e037978d3ad7eb79a82567877846781c),
  (0x11e477df0ab4126e6d1, 0x1f39ab70639a4d1abf0f89af1b067b2827de2697bd29967d445bde8734ad71eade0c19ad8747af4d07ab4ed37a5312377e037978d04965c0697af04a7b73ab7e93af7ed79a82534a7cd89a82601267446781c),
  (0x11e477df0ab40da935c, 0x82c0ab7464ab71b67b282abd106abe0fabef0587bd2ce9ab6eabde87369a1c5ade0c179f81704a7b789a82646981e01267446781c),
  (0x8f23bef855a0937, 0x748cde0418ac128bcd09f38a0b18ae13f0bc614acd707abc703aef70c9de7169ac1d69ab1e99ae1b749d46669a6ec9ad87656954b3697dc23638d36787504965c0697af3ab7e935638778a31879d82246981e67877846781c),
  (0x4791df7c2ad0, 0x3fc35838358b37958a0c38bc03a8ad86ebcd73a68a24f67c6e6abc86d8ab2de7cd04dabd06ccde743bde74249b80e9cd1629bd1849bf1763677da3797e023654223753136a4d637a4d767a6e36ad0ce57c3a67ad0c909b62709c621ade73f14949a56a49357a4949ab1f09ac1de9ad1cc49a8775ac4e335a5573574162357d378a31857838a56838935638779b81379c81409a7ad3ab7e93ac7ea3ad7eb46781c79d8221236113497cc678778012674),
  (0xb5df09ad051a13b8bd45626b379c, 0x80b59c1684593f09cd74359a732cde03aabc09c3457c8),
  (0x2d48efbe1568ab5c8ded36, 0x18d59b80a9bd7424593f0bde06c59a733abd729acd0456ab122cde748abc73abcd8799ac1d69ab1e909a7ad3ab7e93ac7ea36a7dd3595473697dc0bc61509c62078c2ff09b6268bc72e78b30b8ab72b57841478a31967d26a7de73157d4054578081454bf4568100457be2355613567a05797810576390567b43677da3457c80126741236113497cc678778),
  (0x4791df7c246f, 0x1a169b6f09bc735bcd03a9bd06e59b3e5cde747bde746459809acd0e3abd10659a3f59ac6eb9ab6ea69a87a8bc72e0ab61c0ac6185784144578081454bf4568100457be78b30b78c2ff0576392355613697dc3677da0567b40597b089b2e879b81356942457978156a42215680f0156710355633567a003666b56787846981e3457c889a8261236110126746787780137c70347c33497cc78932446781c),
  (0x37c247004bde75efb35c, 0x44737b2954ad71e7bc1c4ade0c134a7cd79a82589a826),
  (0x9ae934516ab37, 0x7be2357940456cb3595b201267434d7d0)
]
private def learned8 : Array (Nat × Nat) := #[
  (0x9bea2d566cb39, 0x7be2353f10456cf3595b301267434d7d0),
  (0xbcea4dc12ad7a569acd9670d1b, 0x49149b70d9ab1ee9bc1a568b329),
  (0x9aeb4688e17a1bcf91d1a31358, 0x3063785c078c14178b22a8ce0298bc13ccef0be9de5818bd071adf57a39d4f6def013bde0d139a1f1ade830abc117abe0fa34d7d079d82267877889d82334f7d289a826),
  (0x44e2f3a6f368d13ce6fd9bf, 0x7b604b72023b4cd4bc43ecdf03478c20e8cd17a3bc5af01267434b7ce67877834e7d1),
  (0x11383799ce66f8d1acdfd6749e7359, 0x57e9be881bef050bcd09babe5a7abd1968ab5e339a1df9ac76c49a49878a2468ac2602397e534f7d234e7d13497cc67877889e84934b7ce),
  (0x22706f378cdefef8273968d66feb3a4f3, 0x4eb23a7b73ab5ad04a71aabd1069ab8824ab45b9bd57d01267434e7d189a82634f7d234a7cd),
  (0x3799ce5a359bf279d5faaf5158, 0x8819be57ebcd09cbef05089b79e34f7d234b7ce),
  (0xde6d1acdf93ccd6ab39, 0x881bcd0a39be58b9bc5cd89b79e34e7d134c7cf34b7ce),
  (0x6f339cb46b37f35b279df077c0f1b, 0x884abc5dbabe5a739a5188ab5e378a2378ad154ade0116ad18f9ab107abd5ad3ab4eb56a42023a7ea9ce5803567a13ac4e6cef02956821039c4ff8ce59e8cd74989c79c2397e578b21f8bd57438b52538978bbde06f9bd57d79b79d36739059b88535979623585c34c7cf34e7d134b7ce67877879a82534f7d23497cc),
  (0x3799ce5a359bface13cef83be0, 0x31cdf0556ac1a656a420bef57e9bc57c3567a09be17abcf0845672fe8cd20e8cf20678c88659b88535979623585c89b79e9ac0e38bc5d88be59d78b21f8bd57438b52538978b34f7d23497cc67877834e7d134c7cf89a82634b7ce),
  (0x1bcce72d1acdfd6709e77c1, 0x4c778d1fc23b7ee8de0853bc4cfbcf57c9bc0a3bcd8819be57e3bd585bef059def8878bc5d8bde06f78b21f9bd57d8bd57489b79e79b79d36739038b52538978b67877834f7d234c7cf34b7ce),
  (0x19bf279a674e3bbe1, 0x4c478d1fc23c7b58de57704c7233cd58667877801267434f7d2),
  (0xde673968d66feb384f3, 0x5a9ade0c639a5188ad5bf9ad1c978a24e59a5cc8ab15f3597968de017abd0086bd00c23585cdef88956b41d3567a156821068d2129cd5ac8cd5a639c50838c52238d51e3bc0afbcd07e3bd4c94cd430bde5ab9bd05fbdf88889c79c79b79d3673902397e536b54136954f36838c38b52538978b9ac0e334e7d134d7d067877834c7cf3497cc89a82634b7ce),
  (0xe73be09be1bcd5a66b504aab5d66d79c, 0x703abc09c49a4988ab5e378a2378ad154ade0119ce5806ad18fcef0229ab1ee59b5cd39c509bce5aa68b0a59bc0a389c79c89b79e8bc5d878b21f8bd1813497cc34b7ce67877834f7d234c7cf34e7d189d823),
  (0x337e739df04df0de6ad335a82555af59c, 0x316ac1a6cdf05559b58bbef57e9be17a8cd20e78c43e4bc71f9bc70dbcd88b59a5cc9ac0e389b79e8be59d78b21f8bd18104b64949b48734e7d134f7d267877834b7ce34c7cf89a8263497cc89d823),
  (0x66fc9e4739df04df237e6f3, 0xff8cd20eabe70578c4509ab1074ac71cabd71904a65149a4988ab5e378a2468ac260acd88c56a42004965435979456882d3567a02791851272fb2672f45672f279b79d78d59f4ab45b36739023585cbde00978b21f8bd18167877834a7cd79a8253497cc34b7ce89e84901267434e7d189d823),
  (0x1ce77c0ad379c3c763395bf59e0256b3a937, 0x57ebef0529be17babe7058de017cdf0349ab11868d1c868c1daabc83859a85ebcd0a39bc4534ac71c04a6519ad70a9ac76c89b2e8cde00534f7d279a82534a7cd789324),
  (0x1ce77c137c5699b45e3b19cadf9ad412b59d, 0x34cdf05268c1a5abe5a059b58bbef57e9bc1987ab10d9be17f9cd173abd19767a4969ac1de9ad1cc49a88e37a2b77ac2da79b79d2377e037978dcde00559d58d9de01634e7d134f7d23497cc79e84879d82234b7ce),
  (0x15a646e78bd6ff37e6b504cd67126d37a, 0x58b59b1a59be17c68c3667ad2a736849737a43f68a0e54bc71f8ac19ebcd0a32377e037978d89b2e879b79d7ac0ea67a49636738d34e7d13497cc34b7ce678778789324),
  (0x39cef826f8ad32373c5de3b9bf35a8256b38936, 0x21abc2e3cef7158ab1099ce15668a4978de01736836468d18e59b5cd49c47bbce5aa9bc890abd1979ad1cc79c79bade00f8ad18679b79d36738d04b64949b4873497cc34c7cf34e7d134b7ce678778),
  (0xe73be09be2b4c8dcf1778ec670d6a095, 0x5d97ab10dabd027abc021bce5aa67a5cfcef7159bc0a37ac0dc9ce156bcd7208de0174bc44037a2a7cdf03368d1c839a1cd7ad1bf9cd713ace7089ad70a49c47949a89159a5cc9ac0e3acd88f04b64949b4872397e52377e037978d89c2e279c79b89b2e8bdf05fade00f8ad18679b79d36738dcde00534c7cf34e7d134b7ce79d82289a8266787787893243497cc),
  (0x17c19ade782af6737, 0x106abd0279ab5dbace5a889a82634c7cf34e7d1),
  (0x739df04df15a66d579d5f05e2ef1d35a82526b737b, 0x109abd19768a5179ad1cd39a8938ab2e3abc021cef5809ce1562683658de01712665368d18e26918a59b5cd39c509bce5aa69b5d42397e534f7d201267434c7cf34e7d1),
  (0x23a09b2b3873637bad6cdaf59f, 0x39212655826751626a0ef67a0ea35a58e6ac59b7ac5a167877834e7d1),
  (0xe7335b9aee784e6c6b504a2b4da3a2507add6ff37e6f7, 0x7b623b4ce04b7213bc584bce08b9bc894bdf05f9bd5abbde00adef1519cf56759c1698bd1659cd5ac78b31439c50027851827a2a978a29d4bc43f7ad5a22397e536954d3792ee2377bc04765e79c79b89b2e879b79d36738d2367bd0467ba78d2f501267434f7d234e7d134b7ce67877878932446781c34c7cf79a82547981d),
  (0x1e74ad368e8939eb273b59c5ef933b9bf, 0x4c326836f23c7b568a3ee04c7233cd5868ab068def008abd1669cd5ac01267434f7d234e7d1),
  (0xe7359ccf09ad4128ad368e8939eb337b, 0x5d878b21737831f8be57578a2e3bef0518ab0fb6ab3e168a3df59c5b48ac0419cd047abc0398bc03acde8974cd430bde5ababe1579bd18e9ce58059b5cd39c509bcd5c82377bc04765e38b5253892682387bb04865f89c2e279c79b36738d2367bd0467ba56a4203567a12357d634c7cf67877834f7d234d7d034e7d13497cc78932401267446781c89a82648982047981d),
  (0x4707a03ce1eb671b9bd4675a2d9e1, 0x31f3785c178a19e78c2078ac0d88ce576ace2cb34d7d067877834f7d2),
  (0xe7335b39dcdedebb19c35aab4eaf9be0, 0x89204989478d2fa78a31f3785d88bc022cef5809ce158ade0116ad18fbdf05f78b21f9bd5ab8bd5a5bde008bce5aa38b26589b2e82377e137b2e679b81a59b5cd36954c56942658978056a42079c79b36738d2365613567a12357d634c7cf34f7d267877834e7d13497cc46781c789324),
  (0x1ce4ded37b9ce2ce15a6ad779d6f86b7c99c, 0x1fc8de08578d42c8bc5d837831f78a1648ad0c268a51726836512653526a0cf6ad18f68d18e78b21f9bd4308bd42f2397e539a2edbcf57c1376061398063792e738b26589b2e82377e137b2e679b81a67877834c7cf46781c78932434f7d279a825),
  (0x1ce4dec73b9bdce70d6aad3, 0x5d878b21f8bc0858bd51f8de1fc38d88978d4c427832137831f78a1648ad0c268a51726836568d89812656203566a12766904964103963e23c7b504c7234cd89bade2cc3cd586cef02cdef89aabd166279163cde04879c79b79f79736738d56a4202365613567a149b4879ac1df7ab2c53ab4e7bcf57c38b26589b2e82377e137b2e67ad2a81376061398063792e779b81a8cd15eacd1739ad1cd39a2ed2397e52357d659b5cd34c7cf67877801267434f7d23497cc79a82589d82346781c789324),
  (0x15a1be1abe3d0162ecf8, 0x68bde2ce8ab37c7bd282)
]
private def learned9 : Array (Nat × Nat) := #[
  (0x1ef6cf9, 0x38d2367bd3675d00466e446781c34c7cf012674678778),
  (0x1ce66f646f, 0x35669b6ef3697dc0467bd46981e012674),
  (0x7397accdedebb39c5681ac77c2f3a, 0x3922674c212666803963e23c7b526935a04c7234cd42b67d2698ab09c7de087abc2977bc89e67b89d28a0c458a0c3ade2cc79f5643cd5868ad164abd166579161cde048bcd5c8bcf57c36738d69b5d436935b23689f69a2e967a83a78a31867877801267434c7cf34f7d279a82534d7d0),
  (0xe726f639dcdee7386b5, 0x89e67b2827bc0927bd5a3ade00fbde00adef8a08ad1648bd16578a31878b30a35741656782d57838656889c2357d67ab2c53ab4e739a2edbce5aa37b2e67ad2a81376061398063792e779b81a79c79b36738d23689f34e7d167877834c7cf46781c79a825),
  (0x39ccd666f66b4, 0x4be45774e4564c08ab09c78a31a126392abc75557841626779459a3f12357be0456ce59b3ec35755dbcd5c83792e779b81a45978736738d23689f46781c0126746787783457c834d7d0),
  (0x11d0e6cf5937cbce967517babdcef99f0f17, 0x82d5683e056727f68b2187be571268517bef05068a0fb8be1408ab2e378b316abe14234f7d279d822),
  (0x1ce4ded37b, 0x51bef5756ab3108be21756a42078b5d83567a037831f56731878a8a35787a235740eabe14267b89e57a3e49de5817bc03babc0398bc03adef00239d4f8cde5ac59c5b479c79b2377e138b2659cd8a12357d636738d37b2e689b2e83598a223689f39c509bcd5c879b81a2397e59ab1f57ab2c53ab4e739a2ed34f7d267877834c7cf3497cc79d82234e7d134d7d078932446781c79a825),
  (0xe7337a7a03ce08e04727adb569a359e168b456e2f99be, 0x618ce209bdf57d38c8999bd1828cd04aacd04389b2e834f7d2789324),
  (0xe726f6368cef95aeb38, 0x43e78c20e4bc7758cd204cde8a58bd5c037831f78a19e8ac0d868a5172683671267fb267384cef02626a0df68c1a56ac1a62397e579f797bcd0a479b79d2387e238978c78b22a8bc19a89c2e279c79b9bc8a4def0158de13dace1437ac2b72377e037978d56882d56738167a83a7ab2c53ab4e739a2ed34b7ce67877834d7d079a82579d82289d82378932434c7cf34f7d2),
  (0x1ce4dec6d1cf0b56f37d15a, 0x5b77bd06467b27f7ce26f56782d5681a567c5b859b87ebdf57d59a7577cd27c9bd18868c247acd0419ac1df39a2ed2397e54597877ad2a77ac2b72377e07be571bef057bce08c79b79d9bc8a437b53037978d34d7d034f7d234b7ce3457c879a825),
  (0x9399df3c592fb7bf, 0x3211276542784c704964923b7b604b7223bd585def01527913e78d1fc8de13d01267434f7d267877889d82379d822),
  (0x368cde9a2d17c7addf0233b9e1, 0x89938c2098ce06179f79779b79d2377e02387e238978c37978d34b7ce34f7d2),
  (0x739368cefa6f4f16, 0x266ac1a6cef8a956a4208cd0342355fd68c1a5cdf0652593ed59b87ebdf57d68b0719bd06fbde8a826836f7ac0db4bd4378bd5c059a87d1267fb56882d3567a0ace13b9ad1bd37831f68a31c67a31b26731a5673188ac2468ad23749b4872397e54597872377e037978d78d1fc8de13dbcd0a479b79d78b22a8bc19a89c2e279c79b34f7d234b7ce34d7d03497cc89d82367877878932434c7cf3457c8),
  (0x23a55f6f3f79d4acb465a2e4d3, 0x7b723a4ea04a7183ab5c9abc1179ab5c639a51701267434d7d089a826),
  (0x937abede752b2095, 0x717abc11704a6519ab70489a826),
  (0x474abebd61ef579fbcea5649a2ad0, 0x7b723a4e904a7183ab5c9abc1179ab5c639a51667b28d67a2bd01267434d7d089a826),
  (0x11d1e7137dbdf1bcd26f57d69c3d61ab137a, 0x82d5681a568c3675678ad59b5b33597942673922357be12665304565b0498ac2688ab68a33168b0718bd5c04ab45b78b22a2691a28bc19abcd0a4bce08c7bc19b89c79c45978879c79b36739034d7d067877801267434a7cd34c7cf3457c8),
  (0x268cdeeafb57b4ad9bcd27317e8be24eda339bf45da4ddeb17be, 0xc867a516ade76d39a5db9ad1cf9ab1ee7ad4c556882d27a2c656726959a5cc12765467d4c235979404964123c7b52357d92397e604c7237de57335c39639c1719ac0e34cd42c37d52b5cd75f9cd7713cd586acd77478d1fcdef00a8de0702797a734c7cf01267434f7d289a826678778),
  (0x2f384d1abea564de6f19, 0x5cc9ac0e359a1eeacd5ae56882d3ac4e227b2895672827bc0a912765467b4e935979404965123a7b723585c9ab76b04a719def7733ab5ad7bd5a3bde8af7ab5c237a53849a49778a24e68a25145c4ae8ab0a7cde03a68b0a549c47a37b52f45b4af8bd5c08be59d8bc5d849b4842797a79bc0a479b7a924b7f2abc0a04ac4554bc0ae36838c34c7cf89a82634e7d101267434d7d03497cc6787783457c834b7ce),
  (0x179c4addef89e66b556ccd622b9be0, 0x4e123a7b778c20e04a71c3ac5ae8cd1b4acd0e39ae58a9ac5cc59a1c99ad8306bd00cade00fcde00201267467877834e7d189a82634c7cf),
  (0x49c95d2799ad77c2b37, 0x4d323a7b778d1fc04a71e3ad5838de1afade0c19af5659ad87d26739245978736738e13660d01267467877834f7d289a8263457c8123611),
  (0x2f3895b56cef8566d35a, 0x3ccde7746bc1dbacd0e389a826),
  (0x5e7049c95b4ae9bcef7c4742799ad55b3358, 0x8894cd42c38d20078d1fc8de0d3cde041acf579acd5c79ac8b359a8b2def8b18ad5bf8ac5d778a24e39a1f18ab1e589b2e879b7a924b7f24bc0ae2387e238978a36978f26739223660e34c7cf67877834f7d234d7d012361178932434b7ce),
  (0x472df093cf37f1be, 0x8894cd42c38d20078d1fc37853c34c7cf678778),
  (0x24ebdf1ad77c24f3adf45655af9bf, 0xcf26a5236ad16a38b51f59c5678bd07438d5779cf1508de8b56ab06aabd15f9cd77149c47078c20e8cd25d89f2c979f79789c2e279c79b36738e13660d37853c2387e238978a36978f26739223660e34f7d23497cc67877812361178932434c7cf),
  (0x11c88d9be1279ab65ebb9beabdb5ecd671bf, 0x40e3577a257a3fa5783047ab2c658c58878c59e27a51d8ce04938d5771277ff37853c3497cc34e7d134f7d2),
  (0x6f844a093d8acb3d9ebaf58, 0x7b82394f004971639d5819de13aabe10027a2c601267434f7d289d823),
  (0xcdf11b167515956cbd65e3557b, 0x7a257830435740e6bc03c57a3e4bcd2633497cc89d823),
  (0x37c24f378eace22b6ad7abd3568dec474, 0x1f9bce08a8bc22a6ab50d78b50ecef02639b8a6ace13b9de58139d4ef3675552673948df56d37853e23760c1277ff26a32f1267fc26839167877889d82334f7d2123611),
  (0x13ce2bb57abdf6784938d58, 0x22a78b5f98bc25b8bd228bce08aabd06a89f79837853e23760c1277ff67877834f7d2123611),
  (0x6f849e693d78b55e95af19f579356a6fa095, 0x61bdf7118bd5c049b48378b3106ab8bb24d7f54df42a9df133cef026ace13bbde14d9de71637853e8ad2378ac24636a32e23660026739423760c1277ff34d7d03497cc89d823123611678778),
  (0xdf093cde3af16abd2b5de34af2, 0xdbace13b7ac5c39de58137a8ba39d4ef2397b80498bc59b87e9bd182acd0316ac30389b79e49d45d8ac24667a31b59a87d9ad1bd8ad2374597873675552673948ce207cdf1fa8cf2068df56d37853e23760c1277ff89d82334d7d034f7d20126741236116787783457c83497cc34b7ce)
]
private def learned10 : Array (Nat × Nat) := #[
  (0x2af44f378b4efa6fad5a, 0x40e57a1a82357d69bc70d3593e949b4836ab8bb24d5ea29d8013577a29df1330497b81296095788bd8ce2072398ba78c5c137a5c38cd04acef026acd04356a0de68c33036a32e37853e49d14878d1fc7ac0dbace13b8ac24667a31bbcd039cde8b58de13ddef0152387e238978a36978f23660059b87e59a87d9ad1bd8ad23745978736755523760c1277ff267394bde14d3497cc89d82301267412361167877834d7d03457c8),
  (0xabd13cdeb33be35ac67d5ee938, 0x1339df568cef02159d147bce13c7ae29c8bc22a37a48578b48437853e23760c1277ff89d82334f7d26787783497cc123611),
  (0xabd13cde2d3be6ac91b26f6f1a, 0x133cef0219df568bce13c59d1468bc22a6ae32b78b50e26a50d2397b804970d49b8bf57a40e3577a25788bd8ce2071267fc2683917ab11f67a31b78d1fc35979456a4203567a056731839b5c8bcd039cde8b58de13ddef0152387e238978a36978f23660026739423760c1277ff89d82334f7d26787780126743497cc12361134d7d0),
  (0x2af44f378b4efa6fa46c, 0x7b804970d23950e49b48478b21f8bd2158cd5c178c8c039b5c89bc1a656a42037853e3567a0567318bcd039cde8b58de13ddef0152387e238978a36978f23660059b87e59a87d9ad1bd8ad23745978736755523760c1277ff2673946ab1246ac8be0126743497cc67877834d7d03457c812361189d823),
  (0x157a279bc5a77d37d, 0x21cef133bce13c8ce2079df6d68bc22a78c3d959d3ba78b3ea59c6d23597d60457be2358c159b87e59a87d9ad1bd8ad23745978736755578d1fc9cd047cde8b58de13ddef0152387e238978a36978f23660026739489c79c37853e23760c1277ff89d82367877801267434c7cf1236113457c8),
  (0xabd13cde2d3be, 0x8a8bde06f49b1929bd8c24bd43778d1fc8de13d37853e79b79d36755526739423760c1277ff3497cc34b7ce67877889d823123611),
  (0x13cd5a737cace2b5d67179d, 0x712bef0550497b88cd20e23919378c1ac9be88139b88acdf031cde0436ac1a668c1a59bc19989b79e49b1928be59d78b21f8bd18137853e23760c1277ff01267467877812361134e7d189d8233497cc34b7ce),
  (0x13ce6f91bf2363572f38475, 0x8688ab5e335740678a23757d15b8ad08f9ce7157de01dade011cef022def08559c505bce70ebcf70f39c7e60497b879c79bbde06f67d36368d59636855223660026839156882d5672f278d59f3597949bc0a479b79d3675552673949cd0a268b0a58bc5d878b21f8bd18137853e23760c1277ff49c47a4bc0ae49b19234b7ce6787780126743497cc12361134c7cf89d82334e7d1),
  (0x9e737c8df91b1ab979c, 0x5dbabc09c39a5188ab5e378a2378ad08fade011def085bce5aabcf57c39b50c2398c59ab107abd8b068b0a59bc0a426839179b79d3675552673948bc5d84ab45b78b21f8bd18137853e23760c1277ff34c7cf34b7ce67877834e7d134f7d279a82512361134a7cd89d823),
  (0x13ce6f91bf6ce5675a34739, 0x5789ab107abf0f6abd773def00639a518cde8832397e5bdf05fbde06f79b79d3675552673944ab45b78b21f8bd1818ab5e378a2468ac18289b79e37853e23760c1277ff34f7d279a82512361134b7ce67877834a7cd89d823),
  (0x4f39be46fc8d8b38, 0x6def0f6cde0ffabf706abe7059ab1f439a7e40497b88cd20e23919378c1ac39b8c749a4988ab5e378a2468ac18268c1a5acd8c49bc199bcd8c66ad18f6cd19089b79e78b21f8bd18156882d56a42056c4193567a05672f278d59f37853e23760c1277ff0126746787783497cc34b7ce12361134e7d189d823),
  (0x4f359cde74d6b9bf, 0x7b604b71f23b4cd4bc43d78c3013bc5af68c88537853e36855223660026739423760c1277ff26839101267434b7ce67877834e7d1123611),
  (0x13ce6f91bf59cde748e9be0, 0x5a9ade86939a5188ab5e378a2469ad1ca8ac1826cd006acd003cde8c959a85e59d58d56c41935979423585c26739489b79e8bc5d878b21f8bd1819de1383567a056882d5672f278d59f37853e23760c1277ff34e7d134b7ce6787781236113497cc89e84934c7cf89d823),
  (0x13cd673381, 0x7be2357940456d135956645978736755526739423760c1277ff01267434f7d23457c8123611678778),
  (0x279cdf237eb39, 0x8cabcd0a42397e59bc5cd39b51135979423585cdef1759bf8cb79b79d36755526739489b79e37853e23760c1277ff34c7cf34b7ce123611678778),
  (0x13ce6f91bf, 0x7d62358c835918b59b8cc),
  (0x279bc6f37f79d, 0x4cd23b7b63bc5af04b71f4bc43e37853e23760c1277ff01267434e7d112361134b7ce),
  (0x279cdf1671be0, 0x5db9ab107abc09cabd8b0bcd8cecde00539a5188ab5e38cd5c178a31878c2fe56782d56818e68d0172673944ab45b78b21f8bd1812397e539b19578d1fc8de8cd37853e23760c1277ff34c7cf79a82534b7ce34d7d067877812361134a7cd89d823),
  (0x13ce6f9be1, 0x7b623b4c704b7223bd585bde06f79b79d3675552673944bd43778d1fc8de8cd37853e23760c1277ff01267434f7d212361134b7ce678778),
  (0x9e737c, 0x5a99ad1c8ade86956882d39a5188ab5e35672fe78a24678c1878ac1828cd005acd00359a85ecde8c9bcd0a49bc5cd59d58d35979459b8cf68d0179de01623585cdef8d02397e539b19578d1fc8de8cd8bc5d878b21f8bd18179b79d36755526739489b79e37853e23760c1277ff34e7d134b7ce67877834c7cf79d82289d823123611),
  (0x4f3df04d748e8f17, 0x5a9ade00f39a5188ad5bf37853e23760c1277ff34e7d134d7d0123611),
  (0x4f3acf91d22b6f19, 0x5abbde07339b50e8bd5c037853e23760c1277ff9bd8d134e7d134d7d0123611),
  (0x9e7be08df5e7737c474, 0x81bcf01c6ab3108bc22a78b8d35787a235740e57a3cb7ac0d4abc263acf01b67a31b8ab24e8ac24678a8d29ad1c856882d68d01759a85eace0266ac3c556a4203567a05672fe78c5c18cd00537853e23760c1277ff59d58d35979423585c2673949de016acd003cef0076787783497cc89d82379d82234e7d112361134d7d0),
  (0x37c11be56bd5e95e4f18, 0x81bcf01c6ab3108bc22a678778),
  (0x9e7be08df5e7737cf16, 0x73bde7108bd5c049b48478b8d55787a235740e57a3cb7ac0d4abc263acf01b67a31b8ab24e8ac2469bd8d1ace0266ac3c556a4203567a05672fe78c5c18cd00537853e23760c1277ff59d58d35979423585c2673949de016acd003cef0070497b82398d434d7d03497cc89d82367877801267479d82234e7d1123611),
  (0x4f3df046faf3b9be, 0xfade70a8ad5bf49a49878a8d60497b82398d49ad1c856882d5672fe78c5c18cd00537853e23760c1277ff68d01759a85e59d58d35979423585c2673949de01634d7d03497cc01267467877879d82234e7d1123611),
  (0xdf013ce37d79d, 0x20778c8ce8ce205cde8d7678778),
  (0x4f335ab476f399bf4ada4deb7e095, 0x8b04ab45b78b30a56782d5681c859a5cc9ac0e3abd105acd71c9ad70a04a65126739437853e23760c1277ff9bd8d134a7cd67877834c7cf89a826123611),
  (0x279de72afaf19, 0x8b04ab45b26739437853e23760c1277ff34a7cd123611678778),
  (0x279ef81e3af17, 0x41c56b8b43567a0bde20356730a8be21778b8daabd1059ab1ce9ad8d22397b80498d9ade00f8ad5bf49a4981267fc2683919bd8d135979423585c2673944ad44668d0174ac45078c2078ce205cde002bcd8d88de59f37853e23760c1277ff3497cc67877801267434d7d012361134a7cd34e7d1),
  (0x279ef81e3b7be, 0x7b80497132394fc9cd15f39c897abd0081267fc26839179c79b36755589c79c59b5b335979423585c2673949bd8d14cd42c68c2128cd20468d01749c47078c2078ce205cde002bcd8d856882d5673187ab0f7abf01a8ab24e8de59f37853e23760c1277ff67a31b78a8db01267467877812361134e7d13497cc34c7cf34d7d0),
  (0x13cf7c0f1d, 0x7b804971023950e49b48478b21f39b5ab8bd202bde8dc8de59f37853e23760c1277ff9bd8d10126743497cc67877834e7d1123611)
]
private def learned11 : Array (Nat × Nat) := #[
  (0x4f356b91d22ff17d9cfaceaaf8d1b, 0x5c6ab3e1bdf02aabc021cef580bce20b39c4fc8ce59536855223660026739423760c1277ff26839134f7d234e7d1678778123611),
  (0x6f39cfb46b37e73b, 0x59e78c20e8ce0298cd5a6cef58038c26489c79c34e7d167877834f7d234c7cf),
  (0x13cf7c0474bdf9565a359bf, 0x3b357b40b59e5693577a29ef12a578310cdf02d6ab09e7bd2898cd20eabc50427b50178c4ff39c8df7bc0a9bcd26135979456a4203567a05672f278d8dd23585c67b50b2673948bc22a9ce1558bd21f78b50e39b5ab9bd8d189c79c37853e23760c1277ff34f7d23497cc89e84967877834c7cf12361134e7d1),
  (0x4f3df00252f7f57c, 0x84657a3cb6cd006acd003cde8e068c8de7ac2b827a50f2ab1147ab10d12a5ee67a51628a51039a5128ab10c9ab10859d58d9de01656a4203567a05672f278d8dd1286552897a58be21759c58c9ce1558bd21f78b50e39b5ab9bd8d12397b889c79c37853e23760c1277ff35979423585c26739467877834e7d134c7cf1236110126743497cc79d822),
  (0x279ef801297bf, 0x20e8cd0b378c59ecdf02f8ce0296bc1db68c1dacef0b79ac5a8aef57bace0dabcd83839a5188ae59c8ac5d7abc11e78a24eade0d08ab25fabd8e159a58a9ae1b38bc22a8bd21f78b50e39b5ab37853e23760c1277ff9bd8d135979426739456882d56b41c3567a05672f278d8dd23585c2397b867877834e7d134f7d234c7cf89e84989a8260126743497cc123611),
  (0x279ef80129158, 0x20e8cd1b478c4509ae58acde0024ac8b159a1c9bcd82f9ab1ce9ad8d28ad5bfabc11e78a24e37853e23760c1277ff9bd8d135979426739456b41c3567a05672f278d8dd23585c2397b86bd00c8bc22a78b5f98bd00abde8e224d7f44de02067877889a82634a7cd34e7d134d7d00126743497cc123611),
  (0x13cf7c0094, 0x5007ac0ea39c5acacd260cde002bcd263abc11f67a31b9cd15f8ac24d78a5e38ab8e327a2c67ab3ca57a40e3577a28bc22a5782f878b5f96bd00c8bd00aabd008bde8e22397b889c79c37853e23760c1277ff24d7f44de02059d58d3597942673949de01656b41c3567a05672f278d8dd23585c34e7d189e84989d82367877834b7ce3497cc01267479d82234d7d034c7cf123611),
  (0x379ef808e957d8bdbd609ef159, 0x5007ac0ea39c5acacd260cde002bcd263abc11f67a31b9cd15f8ac24d78a5e389c79c34e7d189e84989d82367877834b7ce34c7cf),
  (0x279ef808e97be, 0x20e8cd1b478c4509ae58acde0024ac8b159a1c9bcd82f9ab7059ad8d28ad5bf49a498abc11e78a24e8ab8e527a2c67ab3ca57a40e3577a28bc22aabe0515782f878b5f96ab3c46bd00c8bd00abef00eabd00837853e23760c1277ff24d7f44de02059d58d3597942673949de01656a42056b41c3567a05672f278d8dd23585c0498e467877889a82634a7cd34e7d134d7d03497cc79d822123611),
  (0x279ef808e9158, 0x20e8cd0b378c59ecdf02f8ce0296bc1db68c1dacef0b79ac708bcd82faef70cace0da9ad8d249a4988ae59c8ac5d7abc11e78a24e37853e23760c1277ff56882d56b41c3567a05672f278d8dd0498e48bc22a59a58a9ae1b38bd21f78b50e39b5ab9bd8d1bde8e635979423585c26739467877834e7d13497cc34c7cf89a826123611),
  (0x13cf7c0474, 0x84657a3cb6cd006acd003cde8e02ab11412a5f47ac2b827a50f7ab10d68c8de67a31babd25f78a5e38ab8e759c58c9ce1558bd21f8be21778b50e39b5abbde8e689c79c37853e23760c1277ff9bd8d159d58d3597942673949de01656a4203567a05672f278d8dd23585c67877889e84934b7ce34e7d13497cc79d82234c7cf123611),
  (0x1be059e3c71eb79be, 0x84657a3cb6cd006acd00323585c3567a05672f23497cc678778),
  (0x279825673e7592ace6fda3557b, 0x59e78c20e8ce0298cd5a6cef71538c52149c47537853e2387e238978a36978f23660026739423760c1277ff34e7d16787783497cc123611),
  (0x4f3df05eff37ed59, 0x28837b4727bd3b349c71357b40b9cd16a3577a26ad32c57831036a48323660056a4203567a05672f278d8dd59c50539c7e659e4ee39e7e82398e835979423585c7bc0a9bcd2618bc22a78b48437853e67b48149b7100498e49bd8d136755526739423760c1277ff3497cc12361167877889e849),
  (0x279ef82f7f159, 0x2a8ce595cef71568c8ea49c475abc09ebdf05c6ab8ebbcd261cde8e92ab11412a5f47ac2b827a5243ab1117ab10d23a52667a31b38a486abd25f78a5e33685522683912387e238978a36978f23660059d58d35979423585c2673949de01678d8dd8bc22a38b5a59ce1558bd21f78b48449b7100498e49bd8d189c79c37853e23760c1277ff34e7d13497cc89e84967877834b7ce34c7cf12361179d822),
  (0x13cf7c17bf, 0xb3cdf02f8cd20e6bc1e178c1e29ac708bcd86aaef70cace0daade0d149a4988ae59c8ac5d7abe0fe78a24e8ab8ec9ae1b38bd21f8be21736b32778b4846bd3ae49b71023660037853e23760c1277ff9bd8d156b41c3567a05672f278d8dd0498e439a7e459e4ee39e7e82398e835979423585c2673946787783497cc34e7d134c7cf89a826123611),
  (0x13cf7c179c, 0x2588ac246acd0ea78a49867a49649a479cdf0377ac47167c46d9ac1dd7cd3b449c7137bc0a9cde00289f79837853e0498e459a51a39a7e459e4ee39e7e867b5b77bd00b3675559cd16b59c50539c7e62398e857b40b57c40937a2c47ab3ca57a40e3577a25782f86bd00c56b41c3567a05672f278d8ddabd008bde8ed59d58d35979423585c2673949de01623760c1277ff6787783497cc12361179d82234e7d134d7d034f7d2),
  (0x9e7be0, 0x11fabc01367a3bfbcf0867ad0107bc3ccade86a49b70dbcd8ee7ab3ca57a40e57b40b9bc19a3577a28bc22a5782f867b5b778b5f96bd00c7bd00b8bd00aabd008bde8ed0498e456b41c3567a05672f278d8dd59d58d35979424d7f49de01623585c4de02036755526739489c79c37853e23760c1277ff3497cc67877834d7d034e7d179d82234c7cf123611),
  (0x9e6095be04efa6f5359, 0x704abd05a49a4988ab5e378a8c3abc1ad37853e23760c1277ff3497cc34b7ce123611),
  (0x9e779d04a9be6f3ef7d, 0x8ac49a1f0abd1069ab8f09bc70e4ab45b49b48478b22a8bc13c9de71649d45fbdf57037853e23760c1277ffdef8ef3497cc89a82634a7cd67877889d82334f7d2123611),
  (0x9e77bf, 0x48478b21f49b7708bd25c89f79837853e23760c1277ff9bd8d1def8ef3497cc67877834f7d2123611),
  (0x4f3bce8255ef4cf8, 0x8f17bd075bce090bde8f237b29523760c1277ff123611),
  (0x4f3bce82559eccf9, 0x8f09de7169ab1e8bdf7119bc70d49d4686ab33249b48136755569b5bb9bd8d136978f23660026739423760c1277ffdef8ef3497cc12361167877834d7d0),
  (0x9e779d8bdcef8ef6f16, 0x821abc8c38ad23779d822678778),
  (0x4f3bce8255ef73be, 0x1db6bc02356b41ccef0bb2357d69ac707adf70bacd0e93593f48ad5bf49a4988ac5d778a8f53bc097bce13c23b52d59a87d9ad1c44597873675552673948bc22a3567a056730a8ce20778c5c18cd2158bd21f78b52f37b5c437853e23760c1277ff34d7d03497cc34c7cf89d8236787781236113457c879a825),
  (0x78c2be1ab246c, 0x7a257831035740b56a4203567a056730a3497cc678778),
  (0x279de7412af7b, 0x4175788113577d40457be2358f76ab06aabd4633ab12723a5edabc26328a5eb8ab24e8ac24628c52078a49845740a38c46249a46657b3cc49d71659d75d9de8f68cd2158bd21f78b52f9ad1c437b5c437853e4597873675552387e238978a36978f23660026739423760c1277ffdef8efbde8f20126743497cc89d8236787783457c879a82534d7d0123611),
  (0x13cef3a095, 0x8acabd05b49a4967ab83abdf71167a8f449b4814ab45967b8f37bc8f836755526739423760c1277ff9bd8d13497cc34a7cd123611678778),
  (0x4f3bced5f526ecf9, 0x5bd36a5456ab8ae37a2a79bc5c87ab28a7ad28b39b50b7bd5b737853e79b79d36755569b5bb9bd8d136978f23660026739423760c1277ffbde8f22397b80498f934d7d001267412361167877834b7ce),
  (0x4f3bcebdeaafacf8, 0x25168a8ab8ab22768b0608bd5c04ab45b78b22a8bc13c9de58139d4f1bdf570bce0907bd07526839137853edef8efbde8f22397b80498f937b29523760c27b2961277ff34d7d034a7cd67877889d82334f7d2123611012674),
  (0x279de75ef557d, 0x2bc78a4987ab28a49a8fa7bd5b778b30d67b8fb36755526739437853e23760c1277ff3497cc34d7d0678778123611),
  (0x13cef3af7a, 0x7567b50b7bd4f139b4f739d5819de8c378a5e3abc1168ab068abd8fc27b29626739437853e23760c1277ff9bd8d1def8efbde8f22397b80498f934f7d234b7ce012674123611678778)
]
private def learned12 : Array (Nat × Nat) := #[
  (0x13cef3b57c, 0x75d59d3cc9de8c357b8f778a316abc1166ab06a7ab069def8efbde8f22357be04565b0498f945978736755526739478b52f37b5c47bc8fd37853e23760c1277ff12361134d7d00126743457c8678778),
  (0x13cef3af16, 0x4f439d5812ab1299de8c312a602abc26318a52e8ab24e13760b1277ffdef8ef2397b81286550498f92897a537b5c47bc8fdabd8fe34f7d289d82367877834d7d0012674123611),
  (0x9e779d, 0x236bc1dbcef0bbbce0c59ac5c7adf57aade76d39a5188ad5bf49a49878a8ffacd0f5abd8fe8ce20756b41c78c5c13567a08cd21556730a8bc22a8bd21f59a87d78b52f9ad1c437b5c47bc8fd2357be04565b2397b80498f937853e45978736755526739423760c1277ffdef8ef34d7d034f7d23497cc67877879a8250126743457c8123611),
  (0x13ccd6ab37, 0x1fc78d4468de1af4ad8b29af5651267fc26839137853e23760c1277ffdef8ef67877834a7cd89a82634f7d2123611),
  (0x279ab6566d35a, 0x20e8cd25d78c450cde03c4ac8b36bc1db89f79837853e23760c1277ffdef8efbcd90067877834a7cd34f7d2123611),
  (0x279c568e6f35b, 0x8b58de0d3cde041acf579acd5c72387e238978a36978f23660026739423760c1277ffdef8ef34f7d234d7d0123611678778),
  (0x4f33573c5e6b4b36, 0x41c2357d656b9023593f437853e23760c1277ff123611),
  (0x13cd16eb37, 0x1fc8de1af78d3a29af6cd35a7d70457be5ad75e235794ade0c13599019ad87d37853e45978736755526739423760c1277ffdef8ef67877889a8260126743457c8123611),
  (0x13ccd5cf17, 0x8b58de0d3cde041acf709acd7070497b823951839a9039ac90459a90545a4b349a4988ac5d737853e2387e238978a36978f23660026739423760c1277ffdef8ef0126743457c83497cc34c7cf123611678778),
  (0x4f3abec6f88e846c, 0x36bef0518cd5c16ab3e178c8b959c5b456b41c56a4203597948be217cde8b52387e238978a36978f236600267394cdf57f39c5042ab104abe13a9de58139d4ef12a5f427a5fb7ab8b849d45d7ad0c867a31bade25a8ad23789f798def8ef24c7f34cd42c78d1fcabc0a09cd15f8ab24e78a9063567a056730a78b8dabcd90089c79c37853e23760c1277ff34d7d034c7cf1236116787783497cc34f7d289d823),
  (0x279d5f637c474, 0x3de59c6d23597d60457be2359073ab103abe13a9de58139d4ef459787367555def8efabc0a09cd15f89c79c37853e23a52638a5c58ab24e78a9063567a056730a78b8dabcd9002387e238978a36978f23660026739423760c1277ff78d1fc01267489d82334f7d267877812361134d7d03497cc34c7cf3457c8),
  (0x8b5abdce74eb246d, 0x3de59c6d23597d60457be012674),
  (0x13ceafb1be, 0x3e159c5b456a4203597942359096ab051bef0368cd5c178c2078ce14acdf71438c52149c4752ab1043ab103abe13a9de71639d7e70497b823990812a5f427a5fb24c7f37ab8b84cd42c49d45d78d1fc459787367555abc0a08be2179cd15f89c79c7ad0c867a31bade25a8ad23789f79837853edef8ef23a52638a5c58ab24e78a9063567a056730a78b8dabcd9002387e238978a36978f23660026739423760c1277ff34d7d06787783497cc89d82301267434c7cf12361134f7d23457c8),
  (0x13ceafa46c, 0x3c6bc8b7cde8b635840256b41c3597941267fc2683912387e238978a36978f236600bde8f2abc0a07ad0c867a31bade25a8ad23789f79858a3cd59d75d9de138459787367555267394def8ef8ab24e78a90656a3336ab2f678d59f8de90a37853e23760c1277ff3567a056730a78b8dabcd9003497cc67877812361134e7d13457c889e84934f7d2),
  (0x9e757d, 0x4175788113577d40457be23590b45740d57a3e47ab2c659c3d327a51d59d75d38d5779de1388de90a7ad0c89cd15fade25a67a31b8ab24e8ad23778a9063567a056730a78b8daabc0a045978736755589f79889c79c37853e2387e238978a36978f23660026739423760c1277ffdef8efbcd9000126743457c834f7d289e8496787783497cc12361134c7cf),
  (0x13cc8db57b, 0x1508de8b59cf6d4cde04859c3de9cd90979c79b45978736755589c79c37853e2387e238978a36978f23660026739423760c1277ffdef8ef3ab06cabd90cbde8f20457be3597d601267412361167877834c7cf3457c8),
  (0x9e646d, 0x3d959c6d478c20e9cf1508cd25d8de8b5cde039abc90d3597d60457be45978736755589f79889c79c37853e2387e238978a36978f23660026739423760c1277ffdef8efbcd90067877801267412361134c7cf34f7d23457c8),
  (0x4f3, 0x3e159c5b4abc0399cd047cde8b656a42035979423590e3567a056731878a5e36ab06aade06d8ab068abd90cbcd900bde8f2def8ef89c79c37853e1267fc23760c2673942683911277ff34d7d03497cc67877834b7ce34c7cf123611),
  (0x37c13be, 0x1679d822),
  (0x13399be, 0x4f34c7cf),
  (0x12f57a0, 0x8834b7ce),
  (0x12f579e, 0x9634b7ce),
  (0x12f579c, 0xae34b7ce),
  (0x26b95be, 0xc189a826),
  (0x26b559e, 0xd789a826),
  (0x26b559c, 0xe389a826),
  (0x26b559c, 0xe479a825),
  (0x26b157e, 0xfa89a826),
  (0x2af9358, 0x10689a826),
  (0x2af5358, 0x11879a825),
  (0x12b157a, 0x12634a7cd),
  (0x46773833e0, 0x12a89e849)
]
private def learned13 : Array (Nat × Nat) := #[
  (0x6f8637f3e0, 0x12b89e849),
  (0x3c5e2c33e0, 0x12c79e848),
  (0x3c667c1181, 0x12d79e848),
  (0x678633f3c0, 0x13389d823),
  (0x27811c1, 0x13489d823),
  (0x6786780f9f, 0x13579d822),
  (0x277d1bf, 0x13889e849),
  (0x16293be, 0x13989d823),
  (0x456677d57f, 0x13a89d823),
  (0x45eef3f3be, 0x13c89d823),
  (0x9e93be, 0x13e79d822),
  (0x4ef9e2f15f, 0x13f79d822),
  (0x4ef9e3317f, 0x14079d822),
  (0x4ef9e3719f, 0x14179d822),
  (0x3d6677d57f, 0x14279d822),
  (0x3d6e77d59f, 0x14379d822),
  (0x3dee77d79f, 0x14479d822),
  (0x12793be, 0x1483497cc),
  (0x233b39c, 0x15e89d823),
  (0x1f3b39c, 0x16079d822),
  (0x127539c, 0x16e3497cc),
  (0x22fb37c, 0x18189d823),
  (0x1efb37c, 0x18379d822),
  (0x127137c, 0x1923497cc),
  (0x127137a, 0x1a93497cc),
  (0x6f8637f360, 0x1af89a826),
  (0x6f85f7f360, 0x1b079a825),
  (0x5efe2fb35e, 0x1b389a826),
  (0x4d7a33b9bf, 0x1b489a826),
  (0x4d7a37ef1d, 0x1b579a825),
  (0x5efe6bcf7d, 0x1b679a825),
  (0x22bb35c, 0x1bd89d823)
]
private def learned14 : Array (Nat × Nat) := #[
  (0x5e762f735c, 0x1be89a826),
  (0x1ebb35c, 0x1bf79d822),
  (0x26b86f4, 0x1c079a825),
  (0x26b84f4, 0x1c179a825),
  (0x4d71e3317d, 0x1c279a825),
  (0x4d7233af1b, 0x1c379a825),
  (0x5e766b8f7b, 0x1c479a825),
  (0x126d35c, 0x1cc3497cc),
  (0x26b46f4, 0x1d379a825),
  (0x3c666b517b, 0x1d479a825),
  (0x1eb735a, 0x1d579a825),
  (0x126d35a, 0x1de3497cc),
  (0x9e9358, 0x1e679a825),
  (0x1eb3358, 0x1e779a825),
  (0x126d358, 0x1f03497cc),
  (0x1e391c0, 0x1f8678778),
  (0x1e391be, 0x1fc678778),
  (0x1e391be, 0x1fd27890f),
  (0x1e351a0, 0x206678778),
  (0x1e3519e, 0x207678778),
  (0x1e3519c, 0x20e678778),
  (0x1e3519c, 0x20f27890f),
  (0x1e3117e, 0x217678778),
  (0x1e3117c, 0x21f678778),
  (0x1e3117c, 0x22027890f),
  (0x1e3117a, 0x22a678778),
  (0x1e3117a, 0x22b27890f),
  (0x1e2d15c, 0x237678778),
  (0x227715a, 0x24589a826),
  (0x1e2d15a, 0x246678778),
  (0x22b0f16, 0x24e678778),
  (0x122d158, 0x2553487cb)
]
private def learned15 : Array (Nat × Nat) := #[
  (0x5e7e2b357b, 0x25e89e849),
  (0x5efe2b357d, 0x25f89e849),
  (0x456f37f59d, 0x26089e849),
  (0x5e762f79bf, 0x26189e849),
  (0xa3a514, 0x26289d823),
  (0x5e762b357b, 0x26389d823),
  (0xe6e716, 0x26789a826),
  (0x11f4f9c, 0x2793477ca),
  (0x11f0f7c, 0x2873477ca),
  (0x1e72f58, 0x2bb79a825),
  (0x11ecf58, 0x2c33477ca),
  (0x2282f40, 0x2c9789324),
  (0xd60af4, 0x2d079e848),
  (0x55fe2b2f17, 0x2d279e848),
  (0x567de2f15b, 0x2d379e848),
  (0x56fe2baf17, 0x2d479e848),
  (0x5e7de3317b, 0x2d579e848),
  (0x5efde3317d, 0x2d679e848),
  (0x467737ef1b, 0x2d779e848),
  (0x5e7deb357b, 0x2d879e848),
  (0x5efdeb357d, 0x2d979e848),
  (0x3d6f37f59d, 0x2da79e848),
  (0x5e7737ef7b, 0x2db79e848),
  (0x55f5e2f159, 0x2de79d822),
  (0x5675e2f15b, 0x2df79d822),
  (0x5e75e3317b, 0x2e079d822),
  (0x5e75eb357b, 0x2e179d822),
  (0x2276f3a, 0x2e2789324),
  (0x2272f38, 0x2e8789324),
  (0x345d5a6af4, 0x2eb79a825),
  (0x166eaf4, 0x2ec79a825),
  (0xe6e6f6, 0x2ed79a825)
]
private def learned16 : Array (Nat × Nat) := #[
  (0x15a0f1e, 0x2f0678778),
  (0x15a0f1c, 0x2f2678778),
  (0xda0f1c, 0x2f3678778),
  (0x9a0f1c, 0x2f4678778),
  (0x55f5e38d59, 0x2f6678778),
  (0x5e75e38d7b, 0x2f7678778),
  (0x1e38250, 0x2fb27890f),
  (0x135dabaf1c, 0x2fc27890f),
  (0x15a0f1a, 0x2fe678778),
  (0xda0f1a, 0x2ff678778),
  (0x9a0f1a, 0x300678778),
  (0x4a0f1a, 0x30727890f),
  (0x135dab6f1a, 0x30827890f),
  (0x15a0f18, 0x30a678778),
  (0xda0f18, 0x30b678778),
  (0x9a0f18, 0x30c678778),
  (0x1a32f18, 0x30e678778),
  (0x11e4f18, 0x3113477ca),
  (0x1e30250, 0x31427890f),
  (0x1e304f9, 0x31527890f),
  (0x15a0f16, 0x318678778),
  (0xda0f16, 0x319678778),
  (0x9a0f16, 0x31a678778),
  (0x19eef16, 0x31b678778),
  (0x11e4f16, 0x31e3477ca),
  (0x4a0f16, 0x32127890f),
  (0x1e2c4f7, 0x32227890f),
  (0x1e2c517, 0x32327890f),
  (0x19eed16, 0x36a678778),
  (0x1a72cf8, 0x380679385),
  (0x15e6ad2, 0x386678778),
  (0xd5cad0, 0x387678778)
]
private def learned17 : Array (Nat × Nat) := #[
  (0x95cad0, 0x388678778),
  (0x15a6ad0, 0x389678778),
  (0x15e6ad0, 0x38a678778),
  (0xde66d2, 0x38c678778),
  (0x8dc6d0, 0x38d678778),
  (0x4dc6d0, 0x38e678778),
  (0xda66d0, 0x38f678778),
  (0x49c4d0, 0x392678778),
  (0x9a64d0, 0x393678778),
  (0x2b4c15e0d0, 0x395678778),
  (0x116cb58, 0x3a93457c8),
  (0x1168b38, 0x3e53457c8),
  (0x1168b36, 0x3f03457c8),
  (0x1164b18, 0x3fb3457c8),
  (0x1164b16, 0x4013457c8),
  (0x1160af8, 0x40a3457c8),
  (0x1160af6, 0x40d3457c8),
  (0x1160af2, 0x4143457c8),
  (0x115cad8, 0x41b3457c8),
  (0x115cad6, 0x41f3457c8),
  (0x1168ad4, 0x42346981e),
  (0x115cad2, 0x4273457c8),
  (0x1b459fa99c, 0x42b34c7cf),
  (0x1bcde3a99c, 0x42c34c7cf),
  (0x3d74dee99c, 0x42d34c7cf),
  (0x4574e2e99c, 0x42e34c7cf),
  (0x55f4eb299c, 0x43134c7cf),
  (0x1b459fa97c, 0x43634b7ce),
  (0x1bcde3a97c, 0x43734b7ce),
  (0x1bddeba97c, 0x43834b7ce),
  (0x1ad52f4b3b, 0x43b34b7ce),
  (0x1b452f4cfb, 0x43c34b7ce)
]
private def learned18 : Array (Nat × Nat) := #[
  (0x1b4d2f4d1b, 0x43d34b7ce),
  (0x1bcde3697a, 0x43e34b7ce),
  (0x1bddeb697a, 0x43f34b7ce),
  (0x4d6ce6e97a, 0x44034b7ce),
  (0x1e7697a, 0x78446781c),
  (0x1bcde3a95c, 0x44634a7cd),
  (0x1ad52b4b3b, 0x44d34a7cd),
  (0x1b459f695a, 0x44e34a7cd),
  (0x1b4d2b4d1b, 0x44f34a7cd),
  (0x1bcde3695a, 0x45034a7cd),
  (0x3decdf295a, 0x45134a7cd),
  (0x45ece3295a, 0x45234a7cd),
  (0x4dece7295a, 0x45334a7cd),
  (0x25615f26b1, 0x45734a7cd),
  (0x1ad52b0b39, 0x45834a7cd),
  (0x1b452b0cf9, 0x45934a7cd),
  (0x1b4da32958, 0x45a34a7cd),
  (0x1bcde32958, 0x45b34a7cd),
  (0x1bcde3a93c, 0x45d3497cc),
  (0x3d74dee93c, 0x45e3497cc),
  (0x3df4df293c, 0x45f3497cc),
  (0x4575278717, 0x4603497cc),
  (0x45f4e3293c, 0x4613497cc),
  (0x55f5278759, 0x4633497cc),
  (0x1ac5274afb, 0x46c3497cc),
  (0x1b45274cfb, 0x46d3497cc),
  (0x1b4d274d1b, 0x46e3497cc),
  (0x35ecdb293a, 0x46f3497cc),
  (0x1bcde3693a, 0x4703497cc),
  (0x3d6cdee93a, 0x4713497cc),
  (0x3decdf293a, 0x4723497cc),
  (0x456d274717, 0x4733497cc)
]
private def learned19 : Array (Nat × Nat) := #[
  (0x45ed274719, 0x4743497cc),
  (0x1d66af693a, 0x4753497cc),
  (0xe72938, 0x47c34b7ce),
  (0x24e0d5ead9, 0x47d3497cc),
  (0x24e15f26b1, 0x47e3497cc),
  (0x24e0d66b19, 0x47f3497cc),
  (0x24e0d6ab39, 0x4803497cc),
  (0x1b45270cf9, 0x4813497cc),
  (0x1b4da32938, 0x4823497cc),
  (0x35652706d7, 0x4833497cc),
  (0x1bcde32938, 0x4843497cc),
  (0x3d652706f7, 0x4853497cc),
  (0x4565270717, 0x4863497cc),
  (0x1a72938, 0x48e46981e),
  (0xe6e936, 0x49234a7cd),
  (0x24d8d62af7, 0x4943497cc),
  (0x24d8d66b17, 0x4953497cc),
  (0x1b4526ccf7, 0x4963497cc),
  (0x1b4da2e936, 0x4973497cc),
  (0x1bcde2e936, 0x4983497cc),
  (0x25126c257, 0x49b012674),
  (0x1272918, 0x49f489820),
  (0x1acd1f0b19, 0x4a13477ca),
  (0x1b4da2e8f6, 0x4a23477ca),
  (0x2411e4253, 0x4a4012674),
  (0x1acd6328d8, 0x4a53467c9),
  (0x11f28d8, 0x4a646781c),
  (0x12728d8, 0x4a746981e),
  (0x11ee8d6, 0x4a946781c),
  (0x8e68d2, 0x4ab14681f123611),
  (0x1bcde368ba, 0x4ad3457c8),
  (0x1b459ee8b6, 0x4b23457c8)
]
private def learned20 : Array (Nat × Nat) := #[
  (0x1bcde2e8b6, 0x4b33457c8),
  (0xda28b4, 0x7873457c8),
  (0x115e8b4, 0x4b946981e),
  (0x11628b4, 0x4ba47981d),
  (0x2304a28b0, 0x4bc012674),
  (0x115e8b0, 0x4be46781c),
  (0xa308de8ae, 0x4bf123611),
  (0x93c1188ae, 0x4c0012674),
  (0x1b580dc257, 0x543012674),
  (0x1b8da4253, 0x554012674),
  (0x93cd5c06c, 0x562012674),
  (0x4d8566e6b5, 0x56534f7d2),
  (0x4e04d6ab39, 0x56634f7d2),
  (0x1ad6742b3b, 0x56734f7d2),
  (0x1ad6782b3d, 0x56834f7d2),
  (0x1ad67c2b3f, 0x56934f7d2),
  (0x1e826d1, 0x79734f7d2),
  (0x22826f3, 0x79834f7d2),
  (0x1bcde2f161, 0x56c34f7d2),
  (0x1bcde3f1e1, 0x56e34f7d2),
  (0x3d6cdef5a1, 0x56f34f7d2),
  (0x6784df6f9f, 0x57234f7d2),
  (0x4d66b02737, 0x57834f7d2),
  (0x4d6ce6f5a1, 0x57934f7d2),
  (0x4d74e6f5c1, 0x57a34f7d2),
  (0x4d7ce6f5e1, 0x57b34f7d2),
  (0x4deef42739, 0x57c34f7d2),
  (0x4df6f82739, 0x57d34f7d2),
  (0x4dfce737e1, 0x57e34f7d2),
  (0x4e7738273b, 0x57f34f7d2),
  (0x6784e7739f, 0x58034f7d2),
  (0x6f84e7b3bf, 0x58134f7d2)
]
private def learned21 : Array (Nat × Nat) := #[
  (0x567ceb79e1, 0x58234f7d2),
  (0x6f86b7e75d, 0x58334f7d2),
  (0x6f86f7e77d, 0x58534f7d2),
  (0x6f8737e79d, 0x58634f7d2),
  (0x3d7d5ee6b1, 0x58734e7d1),
  (0x46fcd66b1d, 0x58934e7d1),
  (0x4d7d66e6b5, 0x58a34e7d1),
  (0x1ad567337f, 0x58b34e7d1),
  (0x1ad673eb3b, 0x58c34e7d1),
  (0x1ad677eb3d, 0x58d34e7d1),
  (0x1b459eef5f, 0x59034e7d1),
  (0x1b459f2f7f, 0x59134e7d1),
  (0x1b459f6f9f, 0x59234e7d1),
  (0x1b45f7ecfd, 0x59334e7d1),
  (0x1b4da2f15f, 0x59434e7d1),
  (0x1b4da3b1bf, 0x59634e7d1),
  (0x1b566bed37, 0x59734e7d1),
  (0x1b566fed39, 0x59834e7d1),
  (0x1b5673ed3b, 0x59934e7d1),
  (0x1b5677ed3d, 0x59a34e7d1),
  (0x1bcde2f15f, 0x59c34e7d1),
  (0x1bcde3317f, 0x59d34e7d1),
  (0x1bcde3719f, 0x59e34e7d1),
  (0x1bcde3b1bf, 0x59f34e7d1),
  (0x1bddeb759f, 0x5a134e7d1),
  (0x1bdeb7ef5d, 0x5a234e7d1),
  (0x1be6f7ef7d, 0x5a334e7d1),
  (0x1bef37ef9d, 0x5a434e7d1),
  (0x55fe6b2737, 0x5a734e7d1),
  (0x4d6ce6f59f, 0x5a834e7d1),
  (0x1cde6bb5bf, 0x5a934e7d1),
  (0x5e7e6f6739, 0x5aa34e7d1)
]
private def learned22 : Array (Nat × Nat) := #[
  (0x4df6f7e739, 0x5ab34e7d1),
  (0x66fe73a73b, 0x5ac34e7d1),
  (0x5efceb357d, 0x5ad34e7d1),
  (0x567737e75b, 0x5ae34e7d1),
  (0x5e7737e77b, 0x5af34e7d1),
  (0x3d755ee6b1, 0x5b034d7d0),
  (0x4574d66b17, 0x5b134d7d0),
  (0x1ad566f35d, 0x5b234d7d0),
  (0x4df4d6ab39, 0x5b334d7d0),
  (0x1ad673ab3b, 0x5b434d7d0),
  (0x1b45ebacf7, 0x5b634d7d0),
  (0x1b459f2f7d, 0x5b734d7d0),
  (0x1b45f3acfb, 0x5b834d7d0),
  (0x1b4da2f15d, 0x5b934d7d0),
  (0x1b4da3317d, 0x5ba34d7d0),
  (0x1b566fad39, 0x5bb34d7d0),
  (0x1b5673ad3b, 0x5bc34d7d0),
  (0x55f5ab26d7, 0x5bd34d7d0),
  (0x5e74db2d7b, 0x5be34d7d0),
  (0x1bcde2f15d, 0x5bf34d7d0),
  (0x1bcde3317d, 0x5c034d7d0),
  (0x1bce33af1b, 0x5c134d7d0),
  (0x55f5eb26f7, 0x5c234d7d0),
  (0x1bdeb3af5b, 0x5c334d7d0),
  (0x55f66b2737, 0x5c634d7d0),
  (0x4d6ce6f59d, 0x5c734d7d0),
  (0x5e766f6739, 0x5c834d7d0),
  (0x5e74eb357b, 0x5c934d7d0),
  (0x3d6cd62af7, 0x5ca34c7cf),
  (0x3decd62af9, 0x5cb34c7cf),
  (0x1ad66b6b37, 0x5cc34c7cf),
  (0x4decd6ab39, 0x5cd34c7cf)
]
private def learned23 : Array (Nat × Nat) := #[
  (0xda2f3b, 0x79b34c7cf),
  (0x1b459eef5b, 0x5cf34c7cf),
  (0x1b4e2b6d17, 0x5d134c7cf),
  (0x1b4e2f6d19, 0x5d234c7cf),
  (0x1b566b6d37, 0x5d334c7cf),
  (0x1b566f6d39, 0x5d434c7cf),
  (0x3566af66d7, 0x5d534c7cf),
  (0x22766f3, 0x79c34c7cf),
  (0x1bcde2f15b, 0x5d734c7cf),
  (0x1bce2f6f19, 0x5d834c7cf),
  (0x3d66af66f7, 0x5d934c7cf),
  (0x4566af6717, 0x5da34c7cf),
  (0x4d66af6737, 0x5db34c7cf),
  (0x3d64d62af7, 0x5dc34b7ce),
  (0x4d64d6ab37, 0x5dd34b7ce),
  (0x1e726d1, 0x79d34b7ce),
  (0x1b4e2b2d17, 0x5e034b7ce),
  (0x1b566b2d37, 0x5e134b7ce),
  (0x1bcde2f159, 0x5e334b7ce),
  (0x15a26af, 0x7a03497cc),
  (0x15a66af, 0x7a13497cc),
  (0x15e66b1, 0x7a23497cc),
  (0xd5e46d, 0x60414681f123611),
  (0x4de24e, 0x60d123611),
  (0x8de24e, 0x60e123611),
  (0x8da24c, 0x60f123611),
  (0x33ec11e17a, 0x61346781c),
  (0x33ec11e15a, 0x61746781c),
  (0x33ec11e13a, 0x61e46781c),
  (0x1ae427026d, 0x6220137c7),
  (0x8ee136, 0x7ad012674),
  (0x33dc11e136, 0x62c46781c)
]
private def learned24 : Array (Nat × Nat) := #[
  (0x11e0d0, 0x63146781c),
  (0x11e0b4, 0x7b046781c),
  (0x8de0ae, 0x7b4012674),
  (0x8f609a, 0x7b5012674),
  (0x8f2098, 0x7b6012674),
  (0x93c1304d9, 0x646012674),
  (0x8ee096, 0x7b7012674),
  (0x93c9ae096, 0x64c012674),
  (0x8ea094, 0x7b8012674),
  (0x135449e094, 0x653012674),
  (0x13d4128251, 0x654012674),
  (0x1454128253, 0x655012674),
  (0x1ad412826d, 0x6560137c7),
  (0x1bd4128271, 0x6570137c7),
  (0x11e094, 0x7ba46781c),
  (0x122094, 0x65e47981d),
  (0x8e2090, 0x7bc012674),
  (0x11e090, 0x66346781c),
  (0x8de08e, 0x7bd012674),
  (0x23895e24d, 0x665012674),
  (0x8da08c, 0x7be012674),
  (0x132078, 0x6670347c3),
  (0x11e06e, 0x66b0347c3),
  (0x11e02e, 0x66f0147c6),
  (0x1e7208f, 0x81346781c),
  (0x1e7608f, 0x81446781c),
  (0x1e8208f, 0x81746781c),
  (0x33dc11ef5d, 0x6e346781c),
  (0x33e5efa08f, 0x6e546781c),
  (0x3efc11ecfd, 0x6e746781c),
  (0x4d6411ed37, 0x6ea46981e),
  (0x4d6c11ed37, 0x6eb46981e)
]
private def learned25 : Array (Nat × Nat) := #[
  (0x4d7411ed37, 0x6ec46981e),
  (0x4d7c11ed37, 0x6ed46981e),
  (0x4d8411ed37, 0x6ee46981e),
  (0x4dec11ed39, 0x6ef46981e),
  (0x4df411ed39, 0x6f046981e),
  (0x4e7411ed3b, 0x6f246981e),
  (0x4e8411ed3b, 0x6f446981e),
  (0x23e77ed3d, 0x6f546981e),
  (0x6f85f7ecfd, 0x76246781c),
  (0x55f66b2d37, 0x76346981e),
  (0x4deef42d39, 0x76546981e),
  (0x66fe73ad3b, 0x76746981e),
  (0x6f8677ed3d, 0x76846981e),
  (0x337e6f339cef826f91bf, 0x88d27890f),
  (0x46c8dfef8527893a6bdd5f5afa6f3, 0x9d137a2c47ad0caade25a7ab3b027a9988ad95957a40e78a9f1357a7349a4795782f89ac1db56b41cabe101356a716be3256ab98256797f2367db78da353689a12377df89fa0f59aa099af93759ea0d3593b759d75d45985d9de9249ef91e36b9d9),
  (0x46c8dfef84de46ae, 0x2fa78d2ca2377e079fa0e37978e3679a23695472365613593b759d75d45985d9de924),
  (0xabda4f0de779d, 0x9cf78b9574ab46b8bc93e9ad46649a9f178a95c8ab963),
  (0x237fbe104a9bce6b6f17, 0x709acf0d349a9f18aca66),
  (0x2af71bfdf0acd812aad9379b5622759bf, 0x25c8bd955bde06a78ba67abd15f8bc2318ab95c8ac95b78aaaf9cd7139ac8b349c9da4ac9c778c9528cd25d89fa0fbcdaae49d7169de924),
  (0x8d957b8dfef856746f3, 0x7a6bdaac36b9d9abd06a49c4696bc03cbde0404cd911cdeab0bcdaae6ab3e149d71656b41c56a420049a882797a7356a7112798426798156797f78da3589ca6559aa093593b759d75d45985d9de9249af937),
  (0x46ff7c2ad0, 0xa90236376046a98367a0e67daa679f2ca7de26b78d97f78e97e),
  (0x23655ee37fbe1, 0xa0b9cf15059cab189ca65378aad356a71567ab23593b759d75d45985d9de924),
  (0xabdef815b26f38e082549a779c59b5678a6d15c, 0x9568bd0da78ba67bde00c8bc0a56bd1c968b1f69ad70b9ab70349a9f18aca66adf0bc78a959),
  (0x55ef7c113a379ce7273d15d, 0x1558bd955bde00878ba67abd15f8bc2318ab95c8ac20d78aa518cd930),
  (0x55ef7c0ad979d1bce3826b504a89549a6b3b, 0x838bcdab429a80059aa5c9ac917ace71dacd71c04a65149a9f1ade00f78a9598adab5cef028cde0484ac9c49cea269cd3d389c97959da0c9df922),
  (0x2af7be0569ab64de71c104ade7166cf17, 0x9538cd0b378c9c7cdf02f4ac71c6bc1dbacd9179ac708aef70cace0da9ae9398bd95578ba67bde00c8bc0a56bd1c968b1ee9ad70b04a6519ab703adf0b949a9f18afa108aea328aca66cde002),
  (0x46cabd9ab8de6b3a8adde79eb759f, 0x40e357a7357a3e45783047ab2c46bc02378ca3437aa36cef2598ce20a56b41c2377e037978d89f96979fa0e3679a2236561),
  (0x11b0d5c6b504a935eb7f9bf7add679af6f1a, 0x2a77ad3b137a9db59ea0d57a40e49c7139ef131357a73cef0269cd9309cf14f5783046ac98a8cd9528cf95056b41c2377e037978d89c97979ca5e3679a2236561),
  (0x113a3798255ab19bf8acce7e2faf1b, 0x5cbdf02aabd15fcef7159cd71349c9da8cea34),
  (0x11b2af7be03571bccd6a09559d135eb7ef16, 0x111abd95f3ab9dfbde00c49c7136bd0ad9cd9306bcab98cd95278cabaaceab88bd9557ac0ec78ba6723a5edbce95eacd9608bc2319ce15427a99828a9998ab95c8ac95b8ad95989c97979ca5e2387e238978c37978d3679a22365616ab3e156a420cde002bcd838),
  (0x46cabdc6fcd5c6f3, 0x9c778c9524ac71c8cd93aacd9179aea249aca5c04a65159aab749a9f178aabbcde002bcd838ade0116ad98526a3366ab3e159cab626836512960a049a883597941267fb2797a71279842679818df94d68da2d78da353689a1defab356842856a42056b41c79ca5e3679a2236561),
  (0x15a6f1959b5e726f735a, 0xa568b1ee8bc9479ab1e3)
]
private def learned26 : Array (Nat × Nat) := #[
  (0x8d91bfdf011b95a6ad978cbc762b179c7ae24d9274b3e, 0x2248bd96f38b9debde00c8bc0a56bd2a368b25157a9ed68a9f03574163683645783af68d3ad2387e238978c37978d3679a2),
  (0x11b237fbe02372b4d5b2f1978ec56012a6b5bce4d6eb7f59d, 0x9de8bc02e38b216cdf12e8bf9209efa0d59eabe49c7139cd17249a7077ada3737a2b77ac9732377e02387e238978c37978d3679a2cde002),
  (0x3ce9e32f178ac4e7ce2e095cdfd671a30d16, 0x60bdf0278bd165cef7159cd71349c9ddace96cabd1098ac0e5),
  (0x2372b4de32f178ac4e7c12ab3acdfcd6eb38d18, 0x715cef02549c479ace70849a9f08ac3df68aac036836879ca5e38a2562387e238978c37978d3679a2),
  (0x55ee37e46e569bc65e2f39f04aace8d6ad5859b66fe6b759c, 0x9717ab2c4bce02237a9dbcef13049c7139efa0d9cd16959e3ad68d3647ac0ea3689f067a9ef49a70368a3319ab1ee8bc3e068bac12377e037978d8ab2e379ca5e3679a2),
  (0x11b2af71bf357025567579c, 0xabfade0d2acdac29acabd9bc0a3cde002defab356842856b41c89b97a79ba6d78b3128ab2e378a31f9ce15679ca5e3593d56ab3e156a42059a82b45985d9ae93b78d2fa378abc2377e037978d3679a2236561),
  (0x8d957b8df9ab812ab3a, 0x8698bc977ade838bcdac359da273593d59de924defab356842878b3128ab2e378a31f378abc2377e037978d79ca5e3679a2236561),
  (0x8d91bf37abc7673eb3b, 0xa03456a054577531269a557841626779435755d0456d3359a2645985d),
  (0xabdc6fde32f1778ebc6d6746b559b11d0118af3, 0xea67a516acd12e7ac5002679a5cdf02e27a2c6126a05bcd779127a02456a0339ca3f7ab3e4cde04b9efa0d39aa6a4577539cd16c57a4118bc3e38cd3c959e3af9ac1dc9ab1ef59da279de924),
  (0xabdc6fd5a739f35ab56166c474358893af3917a, 0x971bce0227ab2c2cef13057aa229efa0d7ae29b59e3ad68d36567a51626851739aa6a68a3319ab1ee68b0a52679a5),
  (0xf3a78cbc5e6b6d1868b55f73c139c, 0x96cace0278ac0e5bdf060acd1728bd165),
  (0x15b2f3a78cbc5c8e86b128be6fe6b6d18bcf345aafb9e0, 0x9ed57a2b549a76c7ac973acd0e58ac50239ca3f9cdac86bc023),
  (0x1be056cbce88e0f1978bc56273e474358894b37f19c9adc5eda30d16, 0x2a37ada376bd00c57a9ed37a2b7bde96f49a76c7ac973ade00f8bd226acd0e58ad20d28b5038ac50239ca1ccefac9abd10928a257bce96e),
  (0x157b8dfef815a6ad979d11c2270f1978bbc6e73eb3a35ab56166c47435889384a579c, 0xa1ccef02539c507acea3b39a5178ac3df68aaca26836968b3e08bcac79acabd8cd9709bc0a3cde0028ab2e3),
  (0x23655ee37e6ae, 0x8698bc977ade838bcdacb128a892897a4269343126a08035658357416578ac604565b239a8659da27049ac459a82b6ab3e13593d559cac59ce1569ae93b8ab2e378c30678d2fa78a31f78b312378abc89b97a69da312377e079ba6d79ca5e36979237978d3679a257978156b41c56a42056842823656156799d45985d9de924defab3),
  (0x19eef5d, 0x9a2236a90367a48046a99),
  (0xabdef815a179d, 0xacd7ad01067a2bdade8387ab978),
  (0x46cabdc6feb7c6d0, 0x3aa5ab34a69c34835a3779cd16456954b69daa567da9b79ca973697dc046a902369a29de92478a9927de26b78e97e567a71356acc8ad00f5ad012defab3),
  (0x46cabdc6feb395be, 0xa862394fa04971325a3ac49c9dd125553368a6038a2565ab25425825239ca3f68a24f2387e258a3719cd1648ab2e338978c67da2b13680479ca5e37978d367acf5ac0f28ac0e85ad0128ad00f568a7278a9927de26b78e97ecde002bcdace567a71356accdefab3),
  (0x55ef7c06af67b1b4673a095, 0xa8bd0a8bde9728bc866abd1118ac9dd67c9d73ab9df49c71349a703cde002bcdace9ab94b13680423a5312377e037aa687ab2bd38a2562387e238978c37978d8ab2e379ca5e78a992567a71),
  (0x237ead07adde78ded59c39b1b44e7447413809316b515a, 0x228bc503cef2cb28b226ace0e08bd37258d3f658b40025851512853658a0e628a0e779fa0e67da2b7de26b78e97e),
  (0x22b8d1739d11d00dd15b, 0x241128a0728a502368a60),
  (0xabdc6ff7c06af67b4570da339d, 0x114abd37412a5f85ab3ac25a4fa5acad28acad3125a912ab5040367b9137a8b046a8c239a86049ad139ca3f25699ebce97137aa68acd9737ac2aecde002bcdace39aa6a9ab94b7ab2bd68a238568a7237978d67da2b7de26b78e97e567a71),
  (0x55ee37fbe0357b3da2b86d1, 0xa8623916f04971539ca1ccef02b7cea2abdf05a67c273abd16649c9327cd9319cdad48ab2e39ce15679ca5e78d97f78a9927bd28267b89e7bc2977ab2bd567a71),
  (0x23655ee37ecf6, 0x865049a8c3697dc046a902369a2367ad58ad96dadead0acd97356a3817ac2ae568a7278b98b78a9923574165789a08cd970cde002bcdacedefab378c986567a71356acc),
  (0x6f80d5e6b19afde72b7e46f, 0x35c56a86569aa9f049a8c3697dc046a90568a7278b98b78a9928cd970cde00278c986567a71),
  (0xad09afde7337e6d149bbd7ab3e095, 0x2737cd0b567c9c5cdf02e4ac71c8bc947acd9179ac708aef70c04a65178b98b),
  (0xad09afde7337e9377af34d812959d, 0x4df67c27323a7ec7cd0b52679a5aefa173ae4d2cdf02e126a8739a1df8bc9472691d79ac76c3aca4178b98b239a86),
  (0x11b2af71bf, 0x51439aa3b57a0eb9ac917acdad9257418125a91046a8c239a86049ad8ace0dc69aa2e7aea287aca5f49a9ef3697923679a2236ad7ade0107adacd67aad6cde002bcdace9ae93b35741678d97f5789a025699e567a71356accdefab3),
  (0x55ecda20945686f826becf7, 0x4e967b2823aba4023a7ec7bd0ddabd91a2679a53ae4d2acea3b9aba6a126a8739a51426935fbde00a57a0eb8bd0ed9ac917acdad97aea287aca5f49a9ef239a8678b98b257418125a9125699e046a8c5789a0cde002bcdace69aa2e369792),
  (0x3ce88e8ad01266f8337f19c58dbd649a357d, 0x37958b4008bc20c2584f967c4fb8bd00a39ca3fbde9729cd166),
  (0x157b36882515a1be08ce2c6deb24d1, 0xa2a67c2737ce02b7cda39cefa1c39c50437c52c9ce1592ab114bdf05abde068abdadc12a5f4127a882797a7239a86125a9125699e046a8c8ab2e378a99279ca5ecde002bcdace27a53437aa682377e037978d7bd28267b89e7bc297)
]
private def learned27 : Array (Nat × Nat) := #[
  (0x157b36882515a1be058ec670a2ecf6, 0xa0636aa6412a1146ab10eabd9722ab351bde00a69ca308bd3399ce15858b400ade00f2583445695f78ad345269a871269a5267add56a3817ab2bd7ad29e79ca5e0367b9125a9125699e046a8c69da319de91036979258c213),
  (0x2af71be36882515a1be0, 0xa8423a4e804a71957b0aa4ab9cd7bc89e67b2823aba407bd93cabd91abde00a9aba6a8bd94239a1ba9ad1bb9aeadb67aade28a2578cd204128a89cde002289962bcdace28d01958d0189de910239a8678b98b8ab2e378a99279ca5e257418125a9125699e046a8c5789a0),
  (0xda20945686f85eb59bf, 0xa8104c72323c4c24cd9b467d2697de0d52679a5acfa15126a8739a51426935f69aa6257a0eb9ac917acd7744ac9c567c2733cda217cd2cf36979279fa0e239a86257418125a9125699e046a8c5789a0),
  (0x157b368de749a2cf9, 0xa8404a71723a4e94ab9cd3aba59),
  (0x368ab437c2cf739bc5eaf3af7b, 0xbdcef0227ce26fbce0cc67ca4aadfa16ade76d7cd27d9ad9447adacd49a9ef),
  (0xabd9b455a04b1df0b3df37c737, 0x4e823aa8457b07604a717bde7737bda494ab9cd67b28d7bcae23aba59bcd03a8bc9479aca5778b98babd115acd0427aca5f),
  (0x2af66d104a2b437c2cf7, 0xc9ade76d57a5149ad1cd39aae3cdeae07aca5f49a9ef7adacd239a86257418125a9125699e046a8c5789a0),
  (0x1b44128ad08ac6f85eb35be39b66fa2f757f, 0x257128a0728a4f2368a4b8ad0c358a51525840058b37967ca4a39da1d7cd04e9de92c239a860367b9125a9125699e046a8c68a24f56899f),
  (0x6d104a2b422b1be17acd6faf386f639b3dfe73b9be, 0x38cdfa1b7cda4a39c50367c37928b21d58b40012853625853228a0fd58a0fc8be0febef050abeae58bc03a2377e0239a86137a8b37978d125a9125699e046a8c),
  (0x157b8df1b44128ad0, 0x9d767c27349c7717cd2cfcdeae69cd166abd068bde2ce7be27f7bd28267b89e39aa6a37aa687bc297bcd9789ab94bade2cc7ab2bd7ad29e67aae4defadf8ab2e378a99279fa0e79ca5e),
  (0x55ee37c6d104a66ff7c273635ad6f9ebb39c, 0xa8104c72323c4c54cd9b627a2c637a2c47ab166abd068bde1529cfa0b59c1699bd18e68d1ff26851768a0c28ad1648ab2e378a997127a8827916379ca5e2377e037978d239a8656882d567ae73cda2159ba5d9bc0a4bcd77d79ba6d),
  (0x8d957b368825337fbe19adbd6cd6b39d, 0x3613689f068e27168a0e557c9d68ac9dd35740e38a25657a3e48ab2e37ab2c478a32037a9db49a4793789da03747649c77159ca4779ca5e2367da2387e238978c56882d567ae778c9518ce2058deada7cea1337c27a7cd2cf79fa0e2377e037978dcef02cacd77b),
  (0x55ee37c6d104a66ff7c2cf639b1ad67395be, 0xae87ad0c8),
  (0x23655ecda2094cdfef859ec736, 0x7168b4ea3ab4dcbde77a268362abd10d68e15a7aba681267fb59ca0b37a2a72672a09cf1513ada1f7ad2ccadeaea8bd16578b9909cea1c127a8839c16f2791639cdae93593f17ac0ea59a755acd77b23a5139ad1cd9ab1f19ac1df45985d79fa0e79ca5e2377e037978d239a8656882d567ae78deadacef02c),
  (0xad3df0de726f67379ac3c662f8b36, 0xd6bde071acfa1568b1ee9acabdabd91a),
  (0x237c474569e6ff7c379c9bd9ad5e32b37, 0x1699cd1b268d1ff26850c39b9ca59c9c468b0a54ac7748bc947acd9179afa099aca5c),
  (0x11b2af66d104a66ff7c2cf6, 0xa3f9cd16539c5078bdaec9acabd59aaed78b990359794127a882672bf27994a7aba689aba6a37a97d39aaeb79ca5e239a8656882d567ae78deada9bc0a4bcd77d79ba6d),
  (0xad3df0de726f6f5a39bcd61e32b36, 0xedacda578bdaec9acabd),
  (0x8d957b36a82515a79bfdf0cdedeb4737, 0xa629ac91769a1eaacd774269a874ac4541269a559b3e6267794359aed59aaef78b990127a8827994a9aba6a45985d8deada239a86bcd77d),
  (0x8d957b368825337fbe1, 0x72304c63d4cd43259c169035a08456a053593f19cd77168d1ff1269a559a75549c4792685172675169ab1f19ac1df39aaf07aca5f49a9ef68a99a67aaee9bc0a4bcd77d36979279ba6d239a8604565b45985d356a7156882d567ae78deada),
  (0x55ecda2094cdfef80e6ccf7, 0x110abd76b26a360bde00a269a878bd0ed78b98d1269a56aba64acd76c26751636a5467aca5f49a9ef69a51c3697929ac1df9ab1f1239a86),
  (0x11b2af66d104a66fce6cf5a, 0xa0d59e3b39ef12ebde00acdf02e8bd3c878b3127bd2898bc3e068b36857841657b40b127a883789f127b4e259ca267bc0a93689f03579ed2797a749a76c3aca419ce15d67b2c068a24957a2b42672b0acd0eaace0db7ab2ba78a2ad8ac2b92367da2377e037978d56882d567ae778c9518ce20568c21268d0178cd2048deada9ac1df23a513bcd77959da273593f159a7559ab1f1239a8645985d9de91067aaf2defaf1),
  (0x55ec8e8f5b128095af7e73a, 0x972abd1147ab2c62ab50427a500),
  (0x2af66d123a2b4f37fbe068ecd64d6acf67ad89404ad17c, 0xa6837a2a77ab10d7ad158abd15c9cea2659c1699cda3f39caf4ade00f8ad21ebde00a2377e037978d8ab2e378a99779ca5e),
  (0xf3a23a2b4f37ed1b59e0939e3317d, 0x4fc39ca3f2683699cd16568b3c1),
  (0x157b36882515a79bfdf03475a3735935ab3d9eb64d1, 0x10d7ab5e9abd76b27a5f42ab80249a9f212aaf5bde00a8bdaf678b990127a881267fb2797a779ca5e239a8659da279de910),
  (0x8d957b368825337e736, 0x40e57a754357658457a03035a08456a057ab2bf1269a5267af77acaf367aaf23593f159a7559ab1f1239a8604565b45985d579781356a7156882d567ae768c21268d017defaf18cd2048deada),
  (0x337f57bdf01b45eb6094, 0x1c89ada3c59aa5cade00f3597948ad16478a95c2672bf9cda3f8aba697aba6839c50738a96437a97d56882d39aaf8567ae768d0178deada23585c79ca5e9ac94867aa5f),
  (0x66feaf7be079d4d6e6ba737, 0x16478a95c8ad00f9cda3f8aba69adea3c39c50738a964),
  (0x2af7be0368ce7273d15d, 0x31f378ab578a1642377e037978d89c97979ca5e),
  (0x157bdf01b459ec0955699ad4e6d39c, 0x15cabd10dbde00a7aba688bd16537a2a778b3127ad1583789f1ade00f78a9598adafb49a7039ab1f12397e639c5059cea2659c16968d0178deada23585c79ca5e2377e037978d),
  (0x66feaf7be0368bd6d5a66b5, 0xabde9728bd3c1abd11168b36823a5317ab2c43689d837a9db3ab9df49c7139cdafc39aafa9ad1c859da2759aa5c9de91068c21268d0178cd2048deada23585c79ca5e2367da2377e037978d9ac94867aa5f049af9)
]
private def learned28 : Array (Nat × Nat) := #[
  (0xabd91b19ec6b4, 0x94b9ab7557ab2bf59a3f126779445985d),
  (0x19bfabdef80da2f5b, 0x2bcef7157cea2a9ce15967c273bdf05abde00a49c9327cd931abd1668ab2e38bd1659cdad17bd2827ab2bd78a99278b98b35642856782d568afd359afe049af967b89e7bc29867aa5f23585c79ca5e),
  (0x157bdf01b4737ead0, 0xad8ace0dd9ae93c7bd28267b9cd4ab719bde00a8bd942abd91a04a6519ad70a9ab7037aea2849a9ef67a29e049ae778b98bbcd8387ada37ade00f8ad20d8ac2b978c9518ce2058cd2048deada23585c37a2b77acaff2377e037978d),
  (0x55ef7c06d135ae6fd26e095, 0x93c7bd288bde00a37b9dc7bc0a98bd94249c71367b9cd78b3129cd1694ab4563789c759c9c44ac71cacd9179aea249aca5c59a1c804a6519ad70a68d0172377e037978dbcd838ade00f8ad20d8ac2b97acaff78c9518ce2058cd2048deada23585c56882d567b00),
  (0x19bface9be49f2f7b, 0xa8404a71c23a4e24ac9c83aca41),
  (0x2af7be03689ad737e094, 0xa0803564d1269a504a71926750b4ab9cd67b0a97bcb0227b28937b2887bd93c39ba3ebde00a8bd942acd91778b9909aea249aca5c127a8859a1c827994aabd91a9ada3c9aba6a39aaf8239a862377e037978d356a719bd18e56882d567b0068d01759ba5d9bc0a4bcd838ade00f8ad20d8ac2b97acaff78c9518ce2058cd2048deada23585c79ba6d),
  (0x157bdf01b44d6b9bf, 0xa0d59e3b39ef12e7bd288cdf02ebde00a37b9dc8bc2b18bd3c17bc0a949c71357b40b68b36867b2c0acd0ea9cdafc3579ed3689f067a9ef39a9ec9ac94949ab01049b0357a2b456882d567b00bcd838ade00f68a2498ad20d7ab2ba8ac2b968c21278c9517acaff8cd2048ce20568d0178deada23585c2367da2377e037978d59da279de910),
  (0xabdef80da26b5, 0x97778b3128bc869378a5156882d8ad00f78a95c567aceade8388ab963bcd002cdeb0459da279de9102377e037978d),
  (0x55ef7c06d1, 0xa8726918a0496519bd75a69ba6304a719bde00a9bc0a44ab45c8bd942bcd838457a039ada3cade010456a0539a1f1abd91a7adacd0456d59ab75549a49e78b98d1269a557841667aafe59d3b759b3e659a3f126779423955935755d359b0579ba6d36979237978d9de91045985d23585c),
  (0x2af7be0, 0x865ade00f8cd33a8ad33835741658c3f858a402bcdace5789a0568a7256a54435833f56954b56779069daa5049a8c35656136a7dd3697dc046a9078a99378b98c2369a2367b0658d0188deada9de91023585c),
  (0xdf0de70da0d37, 0xa7967c2740ac7477cd26ecde03a7de9388bc947acd9179afaa09aca9d78b98c046a902369a2),
  (0x11bcd6046c, 0x9a0567a71578416356561),
  (0x6f84da11589beb4d916b9bf, 0x80b145a0459c16845681056799d3597d6045a92356a74235b0935735d57a86467a2be7ab166abd068bde1529cfaa469c1679cd74309ca7a67c2747cd2cf79ca9779fa98046a909ac1d63697dc2369a2),
  (0x11bd16246d, 0x808145a0457996a45681056799d3577d4045a92356a74),
  (0x37c26d08ac5ef962d15c, 0x29f67aa7d7ad2cc09a86fade0c378b98c79fa98046a902369a2),
  (0x55eef386d0, 0x24a2389fb38a3404686e98adb0c8ac97669daaaacd0449de92a58a35e5ac34b8be21b3583fc35a3aa58b3495ab34a56954b5be397356561235b0b4579af35b34c57872e69caa35bc03d8bc03abde0409cd047cdeb0a4599aa59a7329ab1e969ab089bd18968a25069baa18ab2e389c9799bc0a405763879ca9779ba96059a7f067a7e2687fc3697dc046a90056a80126a7678a99378b98c2369a2defb07),
  (0xb7bbcf3c5e2b047658ac5fb380b16, 0xd9acea1e8ac9763ac4deacd032cef02425b398bef0545be21b1257f7abe0fc58b253258252),
  (0x1b4411f39d8bdc5755a6d17, 0x3e059c6d268b36804563a368a4b0567264599ff2367da),
  (0x368823e73b17b78ba45e2baf5d8cf256d63359d, 0x64f04a71dcef02946a36dace0d868c24968ab0f56882d56737967ca4a7cd27c8ac976),
  (0x11588bf6702b38d16, 0x32bef053abe0fb68b251),
  (0x1be1368823e73b17b5bdde799f0f178ac3c65e3b15d, 0x38bef0507cda4aabe92c67c3797ab2bd7be27f56782d568b0f68ab11acdb1058b3ff358a4458ab0ecdf71449c9de4ac9c938b21c8be92a8ce92b58992523a7eb9de71667aacd3ad4d849d9d37ad2aa049a8c48a95d38a2562387e238978c37978d78c309),
  (0x157b368823e73b17bbcf33e22b093b23b347d63357e, 0xa4a7cd03867c3797be27f56782d56815a59ca473593f19ce715235909cef02459a7323ab103bef0509ab9194599ff059a7fcdf714049a8c),
  (0xabd9b4411f9be8bdde799f115878cc571a2f59c, 0x6d20454c159c3df45674a56882d5672bd7ab92cabeb1358b21a8be92a9de71668e36149d46967aa5f23a7ea368a602585fa49c9dd58a0c37ac0423ac0458ac041ade046defb074599ff2367da049a8c9cd04789c97979ca5e24c7f34cd91138a2562387e238978c37978d),
  (0x45a823e73b17b68ba4d9a32ad3, 0x6d20454c159c3e045649c),
  (0x55ecda208fcdf45eef3ccf88ac3c662b8d17, 0x3fc2357d358b37935699d56782d568b153589ee58a0c3ade2cc67ca4a7ad2ac7cd27b7ac2b168b3683689f067a9ef49a707acdb14defb0779fa0e4599ff2367da049a8c9cd04789c97979ca5e9ac947),
  (0x49b04d9630b17, 0xa922353fc04562b3589ee4589ab),
  (0x8ae1ab9afab16, 0x41c2357d556b23e35823d),
  (0xabd9b4411f9bebdf45edaf6b7bbcf33e1e2ef19, 0x62a0454bb57a2a545844858bb1758ab184579af6bd3285783c826b4e04ad71e23aa7c59d75d3ac4dd04a64f8bd071acd04609a73f49a70a9de14c3ada1f7ad2cc1267fc356a7246a36d68b251168233ade0c226823a56823868ab168ae1fb8adb129ad1d08de2ca9ac94778d2fddefb0779fa0e4599ff049a8c016a959cd04789c9797bd07548a95d8ab2e379ca5e),
  (0x157b45abc5cde71bf, 0x3f459a6cd3597d6045a929af937235adadefb07),
  (0x55ecda208fcdf5efa2f6d7b5bdde799f0f17, 0x41c2357d656b1db3593f359a87d68a0c29ad915ade71e4ad9c378d94e8deb1a9ac707acd04149a9f104a6508ad6fa8ac6f9368368356a7137831247898f68b98e26798d56798b78bb19defb074599ff2367da2377e037978d049a8c047a8f),
  (0x157b45a823f37d39d8acb3d91e66ae23b2cda2ff57e, 0x36bef0518cd6fc6ab3e178c8b959ca4756a42056b41c3593f1cdf71423590949c9df3ab1037ab100049a8c047a8f),
  (0xabdde7011f9be, 0x8115782f14579ae3577d4045a9278ea1157a3ca235ada8ef1f77ab2c48de94e8df94d37a9d178d9d049d71659d75dabd0c09de926abeb1c8be95459a87d23a5ed78b6fb7ad0c8356a71ade25a9ad93d37831f28a99947899667a9952679945679928ab95c8ad95978ab1b67b89ebce03f7bc03b5bc03d6bc03c8bc03abde0409cd047defb074599ff2377e089f96979fa0e89c97979ca5e2387e238978c37978d367b0d049a8c047a8f)
]
private def learned29 : Array (Nat × Nat) := #[
  (0x157b368824737ef16, 0x3de59c6d43597d6045a923ab1129cf150235adaabd15f13a5378de94e9cd74337a9b678d9b513780509c61f7ad0c8ade25a37831f47899667a9958ab95c8ad9594599ff2377e037978d89c97979ca5e78c9528cd25d89f9694cd72304c64047c9657cd2cf79fa0edefb07),
  (0x1be1368e6fd3391580469ad26fb39c, 0xc8ade1517ad9b667a3f29ad1c737a2c459a6ca7ab1669ac917abd068acd747bde1520ac6169cf6d459c16879ca5e4599ff2377e037978d),
  (0xabdde7011e46d, 0x8537ac0eaacd77b57a9ae67a3f29ac1d845761d59a6cd09c74359c4349af1b29cdb1f9bd18b57c27659b6ce3597d63577d4045a924599ff2377e037978d9bc0a479ba6d4cd72304c64047c9657cd2cf79fa0edefb078ab2e378ab1ecdeb1d047a8f79ca5e367b0d),
  (0xabdde7011f39d, 0x40e57a3e43579d67ab2c457c27737a9db68d3647ac0ea3689f067a9ef68a0e549a479acd77b9acabd56882d56727359aa098ac9dd67c9d73593d549c77159c4349af1b24599ff2367da9bc0a479ba6d38a2568ab2e378ab1e79ca5e2387e238978c78b3123789b578d94e8deada235b204cd72304c64047c9657cd2cf79fa0e047a8fdefb07cdeb1d2377e037978d367b0d),
  (0x157b36882462b115c9ce33e15f06f6, 0x28656882d68d3647bd2ce56789d3689f5bde06858a0c368a0c247a6fdabd166ade2cc7ab2c47ad2a7defb0779fa0e79ca5e2367da2377e037978d),
  (0x2af66d1048c5622b939c8be33d8d62f5b, 0xd6acfa12bde07168b2c256882dabd10d5672bd7aba6837ab2257ba5b67b89e57aa5a7bc298defb07),
  (0x157bbce023d9ecb3a, 0x9ce68b0a53683644ab4568bc94768d1694ac7749ac77b56882dacd0ea5672ae7acb2335741657816c2367da8ad9b738a2568ab2e378ab1e2387e238978c8bd1659cdb2179ca5e78b3123789b578d94e8deada235b204cd72304c64047c9657cd2cf79fa0e047a8fdefb07cdeb1d2377e037978d367b0d),
  (0xabdde7011ecf6, 0x2c437a9b67ab1667ad0c8abd068ade151bde1529ad1cb9bd191578416357b2359aa5c7ac0ea9ac917acd7744ac9c49cfa0b59cb2459ba5d359afe9bc0a479ba6d8ad9b738a2568ab2e378ab1e2387e238978c8bd1659cdb2179ca5e78b3123789b578d94e8deada235b204cd72304c64047c9657cd2cf79fa0e047a8fdefb07cdeb1d2377e037978d367b0d),
  (0x6f86f386d1037e6fd33846c8df4d60d6e6b0, 0x3e6359aed59b6ce2397e40454bd39a51b45743359a1ef56882d5784165674294599ff9bc0a479ba6d78b3123789b578d94e2377e037978d),
  (0x37c379c9bde6fd9f91be78c9adcd6ab37, 0x82d567269568aed7de9382397e49afa0939a51b),
  (0x37c379c9bd8255e3317c49bcd6166cad3, 0xd6bde071acf70968b1ee9acabdabd91a),
  (0x55eef3808f, 0x9189ac709acd774acf0d54ac9c57de26967c26f56782d568b2859ab2735955d357b2635a3aa5ab435abd91a9ab70345a9fd7aca5f49a9ef67ab258bd1659cdb2178b3123789b578d94e8deada235b2067d9b44cd72304c6407ce70147c965cef02c7cd2cfcdeb1d036a94047a8f049a8cdefb0779fa0e79ca5e2377e037978d9bc0a479ba6d367b0d),
  (0x55ecda20955684d6df7e937, 0xa5f67a2bd7ac0d57ab94bacf7099ab703defb07),
  (0x157b368e6fc12aad0, 0x89d58a10a67b89eabd1667bc2987ab2bd7ac2ae67a9ef49ab2a7de26967d9b49ac9174cd723acd77404c6429cd7714ac9c549c9d78ab2e367c26f78a99279ca5e7cea13cef02c37c27a7cd2cf79fa0edefb072377e037978d),
  (0xabd9b4737e46c49b2cea2b8f59, 0x77149c9d69cd16957c27768d3643689f068a0c2ade2cc35740e7ad2a757a3e437aa682367da2377e037978d7cd2cf79fa0e56882d567b2b049af1defb07),
  (0x1be1368e6fcd6b1be04aab4d26cf58, 0x1ff68d1692684ea59ca0b68b0719cf1518bd165ade0c878b3123ab9b87ad9b63789b54cd72304c6429cd771bde77a49c9dbabd10d37a2c479ca5e78d94e9ad9459ab94c23a7ea3ac4e57ac0ea67a9efacd77b9ac94937c27a7cd2cf79fa0e2377e037978d),
  (0x55ecda39bf35aace126d39c, 0x18e9bd15268d3649cfa0b3689f059cb2c68a109bde0688ad1648ab2e378a31f3789b54cd72304c642abd16649c93279ca5e2367da2377e037978d78d94e7abb2d56882d567b2b049af18deada2357d6defb07),
  (0x2af66d1cdf9ad5670936, 0x2e38ab25678a31f38a9d349d7163789da8adb2c9de14e49c77159c75c9cdb2e7abb2d79ca5e4599ff2377e02387e238978c37978d78c9528cd25d89f96979fa0e8deada56882d567b2b049af12357d6defb07),
  (0x47078da4de2f693a, 0x94778b3129ac4793789da),
  (0x1be1bce3ce88e137bcdfbc6c12af1d569a4de6b0b36, 0xb288bd16578b3123789b54cd72304c6429cd77149cb308bc0a568b1ee),
  (0xabdde7337e6b5, 0x9c73783124ac71d78baedace9162397e49aca5c39a51b59ab3135a3aa5ab1eb04a6519ab70349ab2f56882d567b2b78d94e049af18deada59ba5d2357d679ca5e2377e037978d9bc0a479ba6dcef02c78c9528cd25d89f96979fa0e367b0ddefb07),
  (0x2af68b549bacee6b646d, 0x7039ab1ed59a6ca04965b2597f9045a92125a77),
  (0x2af66d1cdf9ad126e6f3, 0x7234cd9b504c64278d94e049af18deada235b339ac917acd77459c3d949c9da4ac9c74599ff78c9528cd25d89f96979fa0edefb07),
  (0x157bbce66fe37c46c, 0x432456a054cd7230456ce04c64468d1ff1269a505963459b3e6268795267794049af1defb074599ff9bc0a479ba6d56882d56742935755d359b3237978d367b0d),
  (0xabdde7337e937, 0x61659c1680ac7479cd1b2acd9179af6cd9ac6ca59ab319ab70304965b045a92235b358de2ca78d2fa378b3479ca5e4599ff2377e09bc0a479ba6d78c9528cd25d89f96979fa0edefb0756882d56742935755d359b3237978d367b0d),
  (0xdf09b4737e6b4046cdf62b0b3b, 0x7234cdb1f04c63f9cd7774599ff),
  (0xabd91c337e6b457dbd6c11ab3a, 0x61d4579ae09c74357a8539cd168defb07),
  (0x55eef399bf, 0x94f78d9b58de15037831f78a2e34cd7238abb379cf6d404c63f59cb389bd18b59b6ce045a927ac0ea235afeacd77b67a9ef9ac94949ab3657c27635755d359b327cd2cfdefb0779fa0e4599ff2377e037978d89c97979ca5e9bc0a479ba6d367b0d),
  (0x157b3689ad011ab3859d55f6aff159, 0x2b77ac85337a9d157a9ae7ad0c845781149d716ade25a57831d67a99a9de9268ad24478a2e368a3eedefb0779ca5e2377e089f96979fa0e56882d56742935755d37978d04965b4599ff),
  (0x55ed16a6b40469ad9e2e6f3, 0x75e5ad3a2ade91578d94e9ad6cb8deb1a59a3f445a9fedefb07),
  (0xabdde70d6846d, 0x2a157a62a7ad2cc09a73fade0c28ad3bc68a3f359d75d4579af59a7579de92a9ad9425783e39ac94778b312378b3b38a25678a95c8abb3aacd043abe1016ac3d76be3253683688be21c8bd22536a33436b3d868b3e038b3dd6ab3e156a9b1abd06c59c6d259b6ce4568103ab90935a7d7045a92defb0779fa0e4599ff2367da2377e09bc0a479ba6d2387e238978c9cd04789c97979ca5e8bc03a6bc03c3bd07d23b7ee3bc03ebde040cdeb3956882d56742935755d37978d367b0d),
  (0x55eef386b4, 0xa03456a054577510456ce78b98d1269a557841659b3e6267794235b3c35755d37978d4599ff9bc0a479ba6d367b0d8bc03acdeb39)
]
private def learned30 : Array (Nat × Nat) := #[
  (0x1be1368cd749a15bf, 0x9ef67a2a049a76d7ad2cc79fa0e),
  (0x157bbce3c649a0f5c, 0xae704970756782dacd0425683e07aca5f49a9ef68b21867a0c88be0cb59ca478deada2357d6359b3d2689a6adeb3e9ad1d09ac9478bc03a9cd047cdeb3989c97979ca5e367b0ddefb07),
  (0x157bbce1ac449e094, 0xa08035658356a71579781567ae7367b0d8deada2357d6359b3d),
  (0x2af779c38b9342b7cf5904aab400d8cfa, 0x71649d9d39de92c8ad0c3abe10258a9ee5be3983583fe5ab37a25b37b58b379defb078bc03a5bc03dcdeb3949a7039ab94b125a9125699e046b29),
  (0x1b4737d1587bfbd6412acfb, 0x38bef050cdf714abe04e49c9d77cda4a9cd04789c97979ca5e),
  (0x157bbce3c6515e4d0, 0x7169de92c49d465abe1024684ac5be3983583fc8bd072035b415ab37a25b37b58b37967cb42125a9125699e56782d68b36856849c3689f049a703049b409ab94b7ab2bf67aacd7adb3fadeb3e68a2507be2802689a61269a5defb072367da046b29bde0405bc03d67b89e7bc03b9ad1d09ac9473574165783e359ca479cd04789c9792357d6359b3d38a2568ab2e378a31f378a678bc03acdeb392377e079ca5e2387e238978c37978d367b0d),
  (0x55eef391581272b400daf59, 0x7169de92c49d465abe0fc4684ac58a9ee3583fc8bd07268b36958b37926853349a70367cb4237aa689ab94bdefb072377e037978d046b29bde0408bc03a049ae7367b0d8deada2357d6359b3d7be27f67b89e7bc03bcdeb3968a24f56899f),
  (0x6d1cdf4d6c12acf7, 0x42acd7077aca5f49a9ef),
  (0x157bbce3c6449cad0, 0x71649d9d39de92c8ad0c3abe0fc58a9ee3583fe58b37949a703035b4467cb429ab94bade2cc7ab2bd7ad29e67ab457be27f049ae7defb0779fa0e67b89e7bc03b8deada2357d6359b3d9ac94738a2568ab2e378a31f378a678bc03acdeb392377e079ca5e2387e238978c37978d367b0d),
  (0x2af64708ac134e77cf59, 0xfb68a533abe92c37aa68),
  (0x157bbce3c6515e095, 0x32acda55abe10037a2c47abb477ac2b557aa437ad0c8bef053ade14c8be92a9de716cdf71467ab45defb079ad1d09ac9473574165783e38ab2e378a31f378a672377e037978d26836968b3e056882d8bc03a59ca4749d46a49c47756b41c356a71567b461267fb267b432357d6359b3d6bc03c9cd047cdeb3989c97979ca5e367b0d),
  (0x9cec5edaf779e78cbc5c49cd1823a094aaff3be, 0x51768a0d839aa578ac976acd032acea1ecdfa1b3ac4e023a7eb39c50326b326cef0243ad4da28b21d6be219bef05339d1498be92a9ad1d09ac947268369),
  (0x37c339d6bdcd74d624d156c91d09ee73c, 0x9ed49a76d57a2b5ade0c87ac50067a5167ad4f039c4f839a4f6),
  (0x157bbce3c6515ef58, 0x51639aa6a67a1009ab919abeb499dea1d39db4a27a2c6defb076bc03cbce03f78a31f378a672377e037978d9ad1d09ac9473574165783e356b41c356a712357d668b3e056882d567b461267fb8bc03a59ca47359b3d9cd047cdeb3989c97979ca5e367b0d239a86127a88128a89049b482897a62797a7267b43),
  (0xabdde71e328af, 0x4f28ad0c239da1dade2cc68a5339deb477ad2ab37aa687abb4b28a257128a89239a86049b4826836968b3e056882d567b462897a61267fb2797a7267b43defb0779fa0e7bd07567b89e7bc03bbde04059ca47359b3d9cd04789c9798ab2e378a31f378a678bc03acdeb392377e037978d79ca5e367b0d),
  (0x6f84e2e5159df91d22b515d, 0xa8912824b04971628a4f249d9d339da1d),
  (0xdf0bd0337cd7b78bcd74d6271756c89389ae4d328acefce74474, 0x9ed57a2a349a76d7ad2ccade0c28adb4d8ac9766bd328acd04326b4fe6ac4fd68a51739a4f639da1d),
  (0x6f85e8046e4ceb5ee6ba6b138bab64da693c, 0x2cc7ad2a36bd327ade0c257a9ed68a9f036b9d98ad9d349a46649c469),
  (0xdf0bd0337d39d6bdbc5e6ba6b138bab6449c4d7269945527b3bf, 0xb4e239a8639c4f804971639da1d),
  (0x157bbce3c6449c094, 0x51639aa6a67a1009ab919abeb49128a89239a86bce03f2679a57abb479deb5049db4f3683684cd9112367da2897a426935069ca4e36979226a3366ab3e156a9b156b9b038a2562387e238978c3574165783e32357d69ad1d09ac9476bc03c79fa0edefb0726836968b3e05689b3456b4c59ca47359b3d9cd04789c9798ab2e378a31f378a678bc03acdeb3979ca5e2377e037978d367b0d),
  (0xabdde70118f19, 0xdb7aca55ace15dacd032abe1009ce715cdf71467ab45049b51cef02449c9de37a2c4bef05338b21c7abb478be92a9deb5049db4f2897a426836936836826a33626935068b3e06ab3e1126a055689b356a9b156b9b0456b4c38a2568ab2e33574169ad1d078a31f5783e39ac947378a67defb0779fa0e2367da2377e02387e238978c37978d4cd9118bc03a6bc03cbce03f69ca4e3697922357d659ca47359b3d9cd047cdeb3989c97979ca5e367b0d),
  (0x37c28b5cdf35ec9a26f304aa5755b2f17, 0x87d59a1db9ad9159ac707ade71eacd04104a6518aca6649a9f1),
  (0x55eef38f18, 0x36cdf7148cda5349c9df78c8b93ab103bef0517ab10023a5edabe92628a99967a9958ab95c78ab536ab3e19de71656a42056b41c4ad9c349d9d0049a882797a7356a7137831212799026798d56798b8be954defb074599ff2377e02387e238978c37978d6bc03c59ca479cd047cdeb3989c97979ca5e367b0d78d94e8deada2357d6359b3d),
  (0x2af779c, 0xa55acd0327ac2b5abe10037a2c4cdf71457a6c37abb4749c9de7ad0c8bef05326821838b21cade14c8be92a9de71649db4f36836838a25667ab4568b3e08ab2e304965b5689b356b9b03574164579af9ad1d078a31f045b52456b4c5783e39ac947378a6778bb5459ca472357d6359b3d6bc03c8bc03a9cd0474cd911cdeb392387e289c9792377e038978c2367da4599ff79ca5e79fa0e37978d367b0ddefb07),
  (0x337cd7b04aab6567a6d19aebd6b3c26b5, 0xdbace13667ab459ac1db59aa459dfa0c),
  (0x157b6bd82562f4ad9, 0xdbace13667a3f29ac1d99df6d659a6cb2597fa045a92125a772353e6359b56cef02259b7357aca559ad944bce92e9bc19f37a2c47bc2959de75d05963469ca4e2377e037b5404599ff36979237978d3679a2236a8005672a59d3c67ab9789cd04789c95a8ac976acd0f478a95c8ab963cde77ddefb0736ba50bcdb55),
  (0xabd82559ef35b, 0xa7d046a9009a73a2369a29ab94c367b4549a707cde77ddefb07acd0f4bcdb55),
  (0x358cd755ee46f, 0x35d69aa9e3697dc046a90),
  (0x55ecdb00958bd2b40d6335d, 0x22cef0bdbce0cc7ce26f7bc29567ca4a37b5403679a2236b597cd27e7bd063bdf0bf57a0c9adf70bade70a7adacd2377e037994657b9cb4ab8ac49a9499acb5867a2bd7ab978abd116bcdb55),
  (0xabdb5ec12b17a, 0x9f846b44a47b9664ad71e7bd87cade9159adb5a2377e004a65137994649a9499acb583574162357d367a2bd35699d56782d57899c56841e56bb5768b22edefb077ab97836ba50bcdb55),
  (0x55edaf6095, 0x41c2357d656bb533593f44ad9c33783122377e059a87d4599ff37978d356a7126798d36798c56798b9ad93e78b9778bcb5bcde77ddefb0778a95c8ab96378d983bcdb55),
  (0x2af6d7b, 0x22cef1368bc977ace0db78b99067a516127a8839aa572679a5bce92e2799289ac1db126a059dfa0c9de75d59aa4545674c59d3c63593e656b41c356a7159b7599ad944235a92567ae79bc19f7bc29504565b8de2ca69ca4e7aca5537b5404599ff79fa0e36979237a2c43679a2237a8e236a90047a8d046a8c239a86049b5c36ba5078d9837ab9789cd04789c95a8ac976acd0f478a95c8ab963cde77dbcdb55defb07)
]
private def learned31 : Array (Nat × Nat) := #[
  (0x2af6474569c5e8d6a24eacfcd6c4b179e, 0x14568e3629dea1d59da0c26850c39d4f59df13668b08d2bc098cef023defb076bcb5d39ba589bc1aebcdb55),
  (0xabd91b012917a35a9346b3f35b, 0x9ed35740b57a2c257b3b268b0717bc29659ea0d8bd4f327b4f19ef13239da1d9de14bbceb5e12b5e87bd07512a9f22ab4ecbde77a49a76a23a5139ab1f139aa57defb07abd1167ab9783aba59acd0f4239a8656882d567ae78deada1267fb67bae1bcdb553679a2236a90046a8c127a8828b230128a892897a62797a7),
  (0xabdcd748e8470569c5e966d35a, 0x880bcf083bce08d68b1ee68c1da9ab1e4),
  (0x55ec8d80948bd1ad66b64d1, 0xdb67a516aceb5f239a867aca5537a2c4237a8e047a8d7ab97839aa57acd0f4bcdb55),
  (0x2af646c9ae82522f46b5, 0x9ef67a2b049a76a267b619ab1f139aa579acb6059aa45239a867aca5537a2c4237a8e047a8d7ab978acd0f4bcdb5556882d567ae73679a2236a90046a8c8deada),
  (0x179d2360251a706b4, 0xa872691a21269a59bc75926779459b3e645985d),
  (0xabd91b26ba094, 0xa882797a712799026798d78b9778bcb62359b6369ba4d3697923679a2236a90046a8c9bd197abd116bcdb55),
  (0xabdcd7412b17b, 0x23cef0bbbce9278ce951adf70b9de71678ca538ada5149a9f149daae3783122377e037978d36798c8cd21478b977defb0778a95c8ab963bcdb556bcb5d),
  (0x2af646c9aea4dd9f179e, 0x1b968e36259a87d5684289ae70c26848812648926737f3569e1aef0b749b70d68b08d26b09556b093cef0239bc08c79b9677ab9786bcb5d45985d8bcb652497ef14980dace9169ac707049b64acd0f4bcdb55),
  (0x157b2364d74da2937, 0x1da59a87d56882d68c02926728f56728dcef0be7bc92ebceb668ce92b78c30667b9cd3789cf9de7164ab8acadf70b9ac70749d466defb07abd116acd0f4bcdb5545985d78b9578bcb65049b642377e037978d),
  (0x157b23602548e071949b2b4defb3bf, 0x9ed35740b57a2c257b3cc68b0717bc2958bd9d437b9d249d71659d75d7ab97845985dbde77a9ab94cabd116bcdb55defb07),
  (0xabd91b26ba6d1, 0x14559da0c68e3629df13626848868b08dcef0232497f1bce14b49d92f9deb687bd0751267fb56882d49b70dace0db67b2c02672bf5672ae359afebde77a9bc1ae67a9ef9ab94c9ac94949ab677aca5538b22f37a2c42387e22377e038978c37978ddefb07abd1167ab978acd0f4bcdb556bcb5d8bcb65049b64),
  (0x55ec8d935d, 0x1d669aa9e9acb583697dc046a9067a2be2369a2367b69049b647ab978bcdb55),
  (0xabd91b012a6d0, 0x76bde74657b3350ab82c357b0936a7dd67b28e2369a26ab76946a9fa47a9687ab9787bc9444ab8acabd1167bd87c04a65149a945bcdb552377e03799409adb6adefb07),
  (0x55ec8d8095, 0x1b19afa099bd18e59a87f56882d56728dbde07567b9cd367b6b68d1fe3689c668c04a59b9cc8cd9433593d578c30659c4494ac44c3789cf7bd87c4ad71e4ab8ac04a651abd1164cd9119cd04789c95a8ac976acd0f478a95c8ab963cde77ddefb076bcb5d45985d8deadaade91549a9457bc9442377e037994078b9578bc93e9adb6abcdb55),
  (0xabd91b0d6b7bf, 0x41657819159b9cc3579cb9bd1b14ab773abd11678d94e57b2937bc9449afa0959a1da56882d567ae73679a2236a90046a8c8deada9ac1d09cd04789c95a8ac976acd0f478a95c8ab96368c04a8cd94378c989127a88049b6c2799419adb6acde77dbcdb55defb07),
  (0x55ec8d8f7d, 0xa8423a4d404a87c3ada1fade915defb072377e037994027b296127a88049b6c2799417bc9449adb6abcdb55),
  (0x55ec8d8cf8, 0xb6d359b63bde07569b99bbcdb55049b6c7bdb6e),
  (0x2af646c, 0xb6335964d69b4d5035a089bd06f1269a5bde77304a717267ae14ab9cd67bb6f59a1da56882d356a7168c04a567ae73697928cd9433679a278c989236a90127a88046a8c049b6c3ada1f9ac1d0279941ade9159adb6a8deadaabd11679b9677ab9789cd04789c95a8ac976acd0f478a95c8ab963cde77dbcdb55defb07),
  (0x11a094, 0x9a23679ff236a9045965b046a8c),
  (0x2af6cf9, 0x3a39bd06f69b1a25ad75eade915bde7469bc73545a9a859b9a92697fd9ada9e5ab73845980969a1d605a6320597b1145a043697dc046a90056a80126a762369a20ab82c3679cd4ab8ac59a1d849a9499acb5867a332defb07abd11679b9673597d656a3336ab76946a9fa47a9687ab978bcdb5545681056978356799d356a74049b71045a92235b70),
  (0x2af66d0, 0x70a49a949ade0ccbce0949ad9449acb587adacd36b37d7bc28e67a2be7ab978bcdb556bcb5d049b71045a92235b7067bb72),
  (0x55ee6b2b3c, 0x2957bc3cc37b3bb3597d62377e037978d367b737bd075bde77aabd116defb0767bb7257b9ad45762a09a73a57a2c13577d47ab978bcdb55045a92235b70),
  (0x2af6b36, 0x23cef136bce14b9df6d69de75d59db74ace0db67a3f29ac1d89ab1ec6bcb5d7ac8532377e037978d59c6d24599ff367b739cd04789c95a8ac976acd0f478a95c8ab963cde77ddefb07045a9257a2c13577d47ab978bcdb553597d6235b70),
  (0x157b, 0x18c59b82e9bd1b10ab746bde07526728f7bd87c7bc9444ab8ac9af6cd9ad6cb2597f804a64e49a49e59ab752377e04599ff37978d367b7367bb72049b71045a92125a77235b70abd116bcdb55defb07),
  (0x958, 0x91cabcb76),
  (0x1358, 0x91babcb76),
  (0x45a9ad37c2b37, 0x1d7269a879ac757049649acd04104b722cde775bde068bcd09c8ab74e8ac74f4bc4424bd439457a0369aa6f456a0536979278a99478c98878d9811269a53679a2267794578416236b09235a9235755e0456c9abd75649b48b57997cabcb769abb78),
  (0x22d4d69be1368de76f82b39, 0x16859c6129cd1780bc748cde041acd1888ac19e7ac2b778a31f37a39a3783997ad0c878d94eade1778de1755bd6da9bf6d19bc6ce9bd87e45b4b19ad1c7045a9235b7d82353f167a3f259ab792377e037978d89b97a79ba6d),
  (0x116a6b4df09b46f3b7bf, 0x418ac3e2acd3cb5789af57a9ae45762359d75d59c6d27ac2b778a31fcde77c09b7429de14d9cd17437a3eb3783ea9bc1a49bd18b59bb7a57b28578b955bdf0667bd2ce8bd25c045a923577d42353f12377e037978d89f96979fa0e7ab11f67a3f259ab79abcb76),
  (0x35a2b4c8dd7be59c1d64e32b3c, 0x36e3683e868a3ee68b0718ab0688bd3bdabd3be),
  (0x116a6b4df09b46f3aaf2, 0x22cef923bce92e9df6d69de75d59db7c38b22f7ce2707bc2918bc97757c6c757b6c678b30f4579af3577d456882d56799d356a742367da2387e238978c7bd07567b3e77cd04c67c3d659c6d29cd174cde07e3ab12723a53137a3eb59b6cf9bd06fbdeb7b79ba6d045a922353f17ab11f67a3f259ab792377e037978dabcb76)
]
private def learned32 : Array (Nat × Nat) := #[
  (0x2ce167537b579cf02b3cf17, 0x137cef025bce0898ac3e28ab3efabcb76),
  (0x8b535a6f848e0b3859d3d6d5e6b3d, 0x21cef921bce9278ce9518bc95778c3d978b3ea37831f78ab7eace92d9df6d69de75d045a922353f159ab799bc1a4abcb76),
  (0x8b535a6f84da379d, 0x2957bc3cc37b3bb59db7f57b9ad457811578b7d7ac2b77bd07537a3eb67b3e759c6d259b6cf9cd1749bd06fbdeb7b045a922353f179ba6d2377e037978d7ab11f67a3f259ab79abcb76),
  (0x1be1046bcea2b39bf59c2bee2baf17, 0x61d09c7434579af9cd1645783ef),
  (0x45a9ad37c26d1, 0x94f78d3968de1505cd75f9cf6d445c9fc59c3d937831f78ab818ad23c6ad32c68a3ee36a3e978c95257c27659b6ce8cd25d7cd2cf9bc0a4cde0398ab09c6ab09ebcdb8089c97989f9692377e02367da79ba6d79ca5e79fa0e37978d045a923577d435c7d956882d56799d356a742353f159ab79abcb76),
  (0x22d4d69be1, 0x68bde7428ab3ef9bd191abd72909b62659b80a5789af6ab122057639145a04457b0b36a7dd056a8078a99378b98c78d9802369a2367b8256a9b145681056799d045a92356a742353f159ab79abcb76),
  (0x116a6b4, 0xa870496492691c604b71f9ad75869aa6fbcd09cade00f369792cde0058ab74e8ad7504bc4423679a28cd752578416236b09457a0335755e456a050456c957997c78a99478c9881269a549b48c59a3f126779459b3e623585cdefb83abcb769abb78),
  (0x35aace49eb79dadfbd722b0af335722c526f9bf, 0x51667a0ea39aa3c7ac4ce9ad1cb2679a527a2a978d984126a08127a8803564704964923ba8204b71facd76c4bc4429ac1dc78c9523bca428cd0ff59aa6c49b9e42397e539b511abe17e9bea259abb78),
  (0x6b5df03ce1e2eb398ac2bccd5c8b1, 0xa8812798904970a78c1879ad1ca8cd0056cd006cdeb8549a49d59aa6c279185bcd0a49bca5d7ad17cade00f8ad1869bda469bea2556c41a5679a057c409357a732357d69abb78),
  (0x35aef80da208c78bace62b0af3, 0x896cef0257ac0db67a516ace8955ac0f1acd17f049892cde00539aa3c68d0179ac1dc8cd3c99ad1cb8de17b2679a578c98978d984126a05127a02456a03457b8635656056899c357a7359aa6c59da279de9102367da1358038ac19e9bca5d2397e539b51136a54537a2a77ad17cade00f8ad1869bda4679ba6d9bea252377e037978d9abb78),
  (0x46c23a3d70d6206c68e9cdab386ae, 0xea67a5167aca5a2679a557a2a2126a08568428),
  (0x8d937e23a3d715e59bf04701b1a3a736, 0x51457a1202574187ab83a125a9167a29e25699e567a71356b88acd17f9ac1df357416abcb76),
  (0x35aef80da337e57a93d6f3a474adfabcb37e094, 0x71f04ba824bc9bd23b4cb67c2732679a556782d126a875681c82691c69ada3c39ab8968d0178de17b78d984035658127a88046a8c59aa6c69aa6f3697927ad17c3574162357d63bca427cd17d79ba6d9abb78),
  (0x35aef80da2f1759cc5615e59bf, 0x89256882d78d2fa5672733789bf67c9bd4bc71f04b649049b8a78c9527cd17d8cd0ff2367da2377e037978d49b9e45792e5279185bcd0a49bca5d2397e539b511abe17e9bea25ade00f8ad1869bda4679ba6d9abb78),
  (0xd6bbe0368bc5e6f99be, 0x1ca9ad70a56c41949a9f1049a88356a7137830612798956798678c1878cd0056cd0062357d659aa6c2377e037978d279185ade00f8ad18679ba6d9abb78),
  (0xd6bbe0368bc5d672af2, 0x82d56889256729e78d2fa67a83a378a707ab2c7049b8a8abb8b2367da2377e037978d5792e5279185bcd0a49bca5d2397e539b5117ad17cade00f8ad1868cd17acdeb8c9bda4689b97a79ba6d9bea25),
  (0xd6bbe03688231e2eb39, 0xa8204b71f23b4ce4bc9c027a2a97ac0ea127a0267a83aacd17f45774e7ab2c79ac1dc8abb87578b8d78c9528cd17a3bca42cdeb8c37a2a77ad17cade00fbcd0a48ad1869bea259bca5d9bda4659aa6c2377e037978d89b97a79ba6d9abb78),
  (0xda2b38579c5612739bf, 0x705049a88abe0ff49a9f01279898cd95236836678c1a768c1a527919d9bc76e79ba6d2367da56899c68a11abcd09c9abb78abcb76),
  (0xd6bbe0368bc5d670af3, 0xa882797a712798926798804971078c3c99bdb8c8cd005cdeb8fbde00a8bd3c849b86a78b957ade00fbcd09c8bc11e8ad3c78ab3ef59da279de910abcb76),
  (0x6f8167846ecdf56fda2e936, 0x36668c3c23689f0568840bcd0028cd005),
  (0x6b168b825049ead3, 0x658035a0857997b356a72),
  (0x6d15794676b7e73623a0238964ad0, 0x26c7dea2b7ad2a667d37357a51458c3f9257418125a9125699e),
  (0x1be059e1b455e46b1cdf4d76b7f158, 0x367126b9268c3c256882d567b93268517258515046a8c239a8604970a49ab9168a11a58a11b2367da8cd00539aa3cabcb76),
  (0x1be059e1b45e2eaf2358e6fa6fb5bf, 0x23a68aa6e2687a3368a07289a8912824128a5100367b9239a8604971039ba3ebde008abd9758abb9449b86a8ad96dbcd0029ad1ce9abb78),
  (0x115aaf002500dc516, 0x2482687a368aa2c368a07289a898ae0b212824b),
  (0x37c0f179be91d0a2f159, 0xa3ebde00839b510abd975),
  (0x37c0b3c368c5eab7d158, 0x1f7dea2b7bc28d67d37167ba4956782d7bd28a568869abd10bbcf08058a11b8ad00f7ab11f67aacd7ad010abcb76),
  (0xd6bbe0368bc5d5e59be, 0xb9628ab970367b9239a86049710bde00849b9eaabd9758abb98aef014adeb9538a24a8bc1198ac9769bdb8cacd00359da279de9102387e238978c37978d3574162357d6abcb76),
  (0x37c06d1cdf91d22b357e78ec670a2d15a, 0xa1a39b1aa9be17bbef0529bc76e8de019cdf035bcd0a128d24249b9ea28c24cacd0e78ad20d38a24a79ba6d2387e238978c37978dabcb76),
  (0x4dee73e739, 0xa1ccef02139c509bcea3dabcb76),
  (0x37c06d123a4566f7ef1d28b4ded27315c, 0x23a68aa6e2687a3368a07289a890367b90497109bd19339bb9b9ce1568de01928d24212824179ca5e),
  (0x1e706b104a346449ead3, 0x658035a085792e4356a72)
]
private def learned33 : Array (Nat × Nat) := #[
  (0x11d22f979c39c0250e744d3, 0x50328b2268bc0a5128a8968b50c2897a3),
  (0x3689ac6f38cf804a1349a32d16, 0x403125a9158a36c25636b25837e58b0a6568b9d2677fb8bca6112636f36836e79ba6d2367da046a8c),
  (0x1be0368bc5cd639bf23a4564a2c939, 0x50a58b0a62584038bc503125a9128b22658a37c25699e128a0756782d36850656840c68ab9f68b223268b9e0367b9046a8c39ca3f04971039ba3e57ba5b67b89e9cd1649bd1867bc0ac8adb9cbcd76e79ca5e8bd96fbde008abd97578b3179bc19e8acb9a8cd97078c30678d2fa378a702377e037978dabe96b79ba6d),
  (0x46ccdfc5662b693867c2be22f4d17, 0x9e335840258b0a658a37cbcd97456782d7bc29056840c),
  (0xd6a46ecdf91d22b317c8ada4e19f0af84791ce9ab6094, 0x42156a294356a727bc974568221bcd0a568b9e636836e68aba18bc50328b2261289f6135a8a047a8d2357d6),
  (0x6b5df01b45e2e6b1cdf91d22b2516, 0x421135a7b35b39c56a294356a7209b7405bc3b57bc974568221bcd0a568b9e636836e68aba18bc9de49c713049ba26ac0f059ea0d39ca3f6ad0119ef91f9cd164ade96d8af2328ad24047848f38a9ea57b9e267b9e549bba0acd9769bc19e8acb9a2357d679ca5e79ba6d2367daabe96b78d2fa8cd97078c306378a702377e038b2248bd96fbde008abd97578b3172387e238978c37978d),
  (0x37c06d178bace2afcf1d8ce1ce62b8d16, 0x52cdf034acd0e568c1a58ac19e9bcb9bbefa1a9ce1569be17b8de01768d23b56823879ca5e79ba6d),
  (0x1ad77c06d178bace08e9159, 0x83dcef057bcd0a4bce092befa1a9bc8a47bc89e9be17c37aa3767b2827ac2ae7ae29a7ad29e56782d5683ee68aba4ade00f8ad1867bd93439b5109bdb9728aba38cd97078c30678d2fa67a83a378a70abe96b7ab2c779ba6d2377e037978d3574162357d6cdeb99578b90),
  (0xd6bbe0368abcb37e474bced6fd5a137e, 0x71f4bc9bd04b64967c273049b8a7cd17d57919c27919d9bc76e49b86a79ba6d),
  (0x35aef80da2af2cdf91d22b0ad0, 0x51457a1202574187ab28139aa3a125605abe0505691a0139807befa1a69ba2f9beba67bea2967b28225699e3697927bda3837b2957bc9742377e037978dbde07fbce08939b1aa9bc76e49b86aadeb988bc11e59da279de910bcd09cabcb769abb78),
  (0xd6bbe0368bc5d670474, 0xa3a39a519abe050168211139807befa1a8cd9709be17b78c30678d2fa378aab8de01768c1a568d18e56882d567ba79bda3e39b1aa9bc76e49b86abde07fadeb98bcd09cbce08968a11a8bc11e8abba559da279de91079ba6d2377e037978dcdeb99578b909abb78abcb76),
  (0x1be059e1b456719bf04a9ce15a7158, 0x2fa3781ac78d17b78c9529be7128cd0ffbef050abe70549a9f08de01736836668d18e68c1a59bd7109bc76e49b86abde07fadeb98bcd09cbce08968a11a8bc11e79ba6d2367da2377e037978d9abb78abcb76),
  (0x37c0f3859c2b4de3b37e, 0x1768d18e8de17b9bd1809de910),
  (0xf3878bace15a757e68b4672fc137a, 0x52cdf034acd0e568c1a58ac19e),
  (0x6f80da2f1759c02555a757e68b3c7633937c, 0x21cef715bce70e49c47b9bcbab9ce1568de017bef71268d18e49b93579ca5e9bebaa79ba6dabcb76),
  (0x11b37c0b3c368bc5d6706b1cdf8254e70ad3, 0x974bcd0a57bc2948bc9de6ac0f049c7136ad0119cd164ade96dacd9738ad2407ac2b768b9e638a9ea37a9e957b9e249b7109bdbac38b2248cd9708bd96f36836e78c30678d2fabde00868a3ee78b317378a70abe96b7ab2c7abd9758abba956a420356a7279ca5e2367da2377e02387e238978c37978d),
  (0x8d86d178b9ac737e0958ac9c65a32938, 0x9de49c7138bcba19cd16468a36e8ac24a8ad2403689e638a9ea57b9e267b9e579ca5e2367da2387e238978c37978d),
  (0x46cdf01b45e2e6b1cdf82555a5159, 0x70e9bc0a4bce092bcd84049a70a7bc89eade00f67b2828ad1867bd9349bd71049bbae9ad93f68b22138b2247ad29e8bd96f67a83abde0087ab2c7abd97579ba6d2387e238978c37978d78b98b56782d),
  (0x6b5df01b44118f17, 0x17d9be7127cd273bef05067c1ababe7059bc70e49a84049b86aadeb98bcd09cbce0898bc11e8abbaf56782d568bad39b7e5049a86239ba8cdeb99357416578b9059bb8e2357d659da279de91079ba6d9abb78abcb76),
  (0x1ad77c11388ae9bcd5a609556be6feb38939, 0x55cdf0318cd9526ac1a678c1acbef7129bc70e9be179bce08fade0116ad18f8bea338bca6759b51178b95539b88c8bd9339bd710bde008abd0e2abcb76),
  (0x35aef8227115d8ad9bcd5a6f5945882555af9bf, 0x9e6ab310bcd961578a738bc95735740e78b9e857a48a49bbb1acd9602357d6abcb76),
  (0x46cdf01bccd5cf59458b674dae938, 0x1c8dea35bcf0818bc95778d8466ab9e778b9e857a48aabcb76),
  (0x35aef80da208c, 0x95878ba528bc19a8bd00a9bc70dbde71049bbb336a32e6ac3c59bd1826cd006acd003bcd002cdebb256a420049a88457a027ab11f2797a756882d356a7137831f12799767a9952679945679928ac95b8ad95978abb02357d659da279de9102367da2377e037978d89c97979ca5e89b97a79ba6dabcb76),
  (0x6f8012a6f3bcfcdf4126939, 0xa5278b9578bd00a8bc702bde71048b9f3),
  (0x46cdf02cf08dc47089c0235e2d9be, 0x3cb57a9ae7ac2b7457bb337a9e949bbb504866136a32e4589ac6ac3c558a3ce9bd182bce8396cd006acd003bcd002049b718ac95b37831f7ab11f67a99556a420356a71567992abcb76),
  (0x35aef80da2f16, 0xa0d59e3b39ef91d7bd2888cd95237b9dc78c9da49c7139cd16dcdf02d59ca267bc0abbcd9619ce15527b9918bc9578bd9557ad2a778b9e837a9e9bde00857a9ae57b9ad49bbb1abd0e2457bb2acd960cdebb656a4207ab11f56882d356a7137831f67a9955679928ac95b8ad9592357d659da279de9102367da2377e037978d89c97979ca5e89b97a79ba6d049b71045bb4abcb76),
  (0x45aef80da2938, 0x974bcd09c7bc28d8abbaf56782d568badcdeb99357416578b9059b48c67b9e539b9e02357d659da279de910049b71045bb478abb7359b84abcb76),
  (0x46cdf01b4412af1749cde7737ead0, 0x50bef712abe7059be17d49a8408abbaf7cd27335742956899f67c9bd4bc71f04b649ade00f8ad1869bd710bde07e79ba6d9abb78),
  (0xd6bbe0368e6fd5a66b1, 0x7e539bbad239ba859bb8d578a732357d659da279de910049b71045bb478abb7),
  (0xd6bbe0368a4e6f3b9bf, 0x2fa3789bf78d89278c9528cd17a9bea2539b51159bb90578416357bba56882d567bb99bd710bde07e4bc71f2357d62367da2377e037978d89b97a79ba6d78abb704b649049b71045bb4),
  (0x45aef80da39be, 0xb9059b6cf578b999bdb8c045bb478abb7359b84),
  (0x22d77c06d1, 0xbaf568bba357416578b9059ba5d9bc0a48ab09cbcdbbbcdebbc49bbb878abb7049b71045bb479ba6d2357d6359b84abcb76)
]
private def learned34 : Array (Nat × Nat) := #[
  (0x116bbe0, 0x9fb23822446847838b34e8bc0a658b35549c71369caa968b2223584029cd1648bd96f58a3718ad00f69baa1bde00867da9badead79bc0a4abd0a0cde0027de01ebcd86057d33e9ae1b8567a7156954b69daa569aa9c79ca9779ba96049a8c357b093565613697dc046a9078a99378b98c3689a42369a2367bbd9de9102357d6359b84abcb769abb78),
  (0x45abc5f37e6d0, 0x35a69baa128a0c42697fe9bc0a48ab09c8ad16469c167bcd7489cd743ade2cc0bca7809ca7a7ad29f67c27467a8649ac1d67cd2cf57a35d69aa9c79fa9879ca9779ba96357b093697dc046a90126a762369a22357d6359b84defbbeabcb769abb78),
  (0x6f8737e6d14bdbd662b337b59c1ac6b7d15c, 0x2697de08767d170bcf70f39c7e6049a8623951039b8a07bc89e9cd77167b37c49c47a56782d49b83f5683ee28a0c468a0c258a0c379ca5e7ad0c867a83a),
  (0x11b0da2f9c4bdb564d6293a, 0x27856a4206ad32c356a7136a9e756727357c9d649b47a67c9d72367da),
  (0x45abc5f37f79c, 0x193239a869bd77039ba1804970fbde067bcf08249b9eaadebc038a2408ad1649cd77149cbc13574165783ef59ba5dabe96b9bc0a48ab09c7ab09d6ab09e4bc9142357d6359b8479ca5e79ba6d7cd2cf79fa0edefbbe2387e238978c37978d367bbfabcb76),
  (0x12f417a8ad1b4c9a759c, 0xa8604961423951749a9f039a9c168a0e59ac917),
  (0x6f8737f59d, 0x1cd9ad76d239a8604970649a94939aa14ade0d29ac77babf0f99abb78),
  (0x22d737f37a59d2b4c49c4d2, 0x1789bfa0a9cd16959b1a568d36568c367359b84defbbe),
  (0x22d5e2f9bf, 0xbc3368550268bc5acdbc41267fb56882d2672755672738ac19e59c9bc67c9bd0bc7489bc77c4bc775bcdbc22387e27cd2cf38978c79ba6d79fa0e37978d367bbf359b84defbbe),
  (0x1be178bbce08e115a68d4674e72d16, 0x92b8ce0299dea1dcef05d39d4f7bdfa199bd18778c306378a70abd975ace0d88ab11aabcb76),
  (0xdf0bc5e6f424e269b46a33a474, 0x72204b6494bd9ba049a8837830612798978c1879bd77078d94ebde0688de0f6abfa14abda568aba6e39a51768abc739b1aa49b9362797a72377e037978d8ac19e79ba6d3679a3136a753685502387e238978a36978f2679a5236a769abb78),
  (0x1be149c9b449a66d38ce8254e70d17, 0x30678c1873781959bd77078d94ebde0688de0f6abd704abf7068aba6e49a4992497f079ba6d2377e037978d9abb78),
  (0x6f85e2f9be4bd4de849c4d3, 0x298ce92bcef05d9de716bdf71149d4689bd18778c306378a70abd975ace0d88ab11a68abc939b7e5049a86239bc88cd04a68c9be36855049b9362377e037978d8ac19e79ba6d3679a3136a752387e238978a36978f2679a5236a76abcb76),
  (0x1be149cbce22b559d04abe7def8f5b, 0x25cef064ace079bdf711bde7709bd188),
  (0x116b37a7bd3c64da2cfa8ad5675a36475, 0x19467d2699bd7707de0f8bde068abd704abf7068ab2c849a9ef7ab83a67a2ae7acbcb7bda4967b28d7ce26f56782d5681a559b51139b7e5049a86359b84defbbe49b93679ba6d9abb78),
  (0x37c26d17ad02559f8ad0, 0x706abf0f849a9ef7ab83a7de26967a2ae9abb78),
  (0x8b5cdf4de8da2d1b68edefdeb4095, 0x177ade0c89bfa0a67ab459ad1c859b1a59ac1da56882d567bcd7ad9bb67d9b94bd72204b64959aa6c359b84defbbe49b93637a2b72377e037978d9abb78),
  (0x1be1bdf9bdc9eef5d, 0xa8204b72223b4c84bd9bb3bda20),
  (0x22d66f4d1b68ebd69eb8cf6, 0x1779bfa0a9ad1c859b1a556882dade0c85672ae59aa6c359b84defbbe9abb78),
  (0x22d737c97a9bd1344da359d68db4748e937c, 0xa8204b72223b4c64bd9b967d26956782d5681da7de0f89ac9c1abfa1439a5167ab83a67abd07adbcf27a2b8127a88049bce37a2b73bda207ac188bde06f59aa6c359b84defbbe2797a779ba6d2377e037978d9abb78),
  (0x8b578ba5ea6f424e, 0x69abd8ad7ab83a67a2ae7ac92dace025cef0647bda4967b28d7ce26f56782d9dea1d5681a539d4f7bdfa19bde77059b87e9bdbd139b1aa239bcc68d36568c367268bcaacd0418ac19e67c9bd79ba6d3679a32679a5136a7559aa6c359b84defbbebcd039cdebc6bce91349b9367bc19b78b9578bc19a89c97979c9c24abb77abcb769abb78),
  (0x26f424f9bedef8d62f58, 0x1a269ba4d269a8736935b04970469aaa749a9ed236b59abd06957a1209ad1ce9abb78abcb76),
  (0x19f2f7d, 0xa902369a2046a9a367a49),
  (0x4dea6fa46f, 0x1a169baa23697dc046a90),
  (0x22d737c97a9bd093e2b537d, 0x1aa239bcc39b8a767c9bd3679a2236bd56ac0dfcef02568c208ace0798ce07837aa5526a3847ac2b067a83a7abbd33574165781a7bde77059b87e2357d659aa6c359b84defbbe49b93678b9578bc19a89c9792687fc78c9887bdbd467b28f2677fb7bc19b79c9c2acd0419abb78),
  (0x116b9be4bd4de849f7bf7ad346da3a6d1, 0xa9125699e12541856782d578442568441457a0325735f456a05269a8704565b046a8c69aa6f049bce36979278c98857a1207ab83a67a2b02677fb9abb78abcb76),
  (0x8b578ba5ea6f4f38, 0x35d69aa9c357b093697dc046a902369a2367bd757a1207ab83a68d1ff67a2b068c04a8de04b7ac1888cd187bde06f9bdbd6acd0418ac19e2357d6359b84cdebc62687fc78c9882677fb126bd29abb78abcb76),
  (0xf39, 0xa902369a2046a96367a6d),
  (0x1139, 0x97a79bbd9),
  (0x116b79dbcfb4e26fa46f, 0x9fb23822f46846538b3418bd07258b9f4358402bde2ce47b70058a89d7bd2837bc28e67b86cabd34249d71669daaa68b22c9de86b8bc977568a72567a713ab12757b35478b98c79fa98047a8f049a8c357b0935656123a87b3697dc3677da046a902357d6359b84defbbeabcb76),
  (0x45abc5d2f46b0, 0xb7eace92d9dfa0c9de75d59d3cbacd0418ac3e257841657a40e2357d6defbbe59c9bc59ba5d359b847ac2b737a9e97ab11f67a9ef49a49049b4442377e037978d3679a2236bdb9bd19969baa89bcbd8bcf912bce913bcd039cdebc6abcb7679bbd94abb77),
  (0x3c5ef3e93823711c95f13be, 0x3663689f068c29368a11a56882d8ab9ea56728d38a2357bc92e8ae92949a49067b9e53679a2abcb764abb77)
]
private def learned35 : Array (Nat × Nat) := #[
  (0x1be149b1d6677f57d, 0x1292ab4f412a9f2239a8604971649d9d539da1dabcb76),
  (0x45aace927046eabe5efa2b717c, 0x82d56789d5683df58a40268a36e3589e33689e658b07268b0712357d6359b84defbbe79fa0e67b9e53679a2),
  (0x45abc5d2f57be, 0x2301289f628b4f3047a8d239a8604971649d9d48bdbdf8ac24a47848f38a9ea8ab06859c9bc359b8438b22f8bc97778b3123789f139da1dabdbde9debdd57b9e2357bdc2387e238978a3693533ab12723a53137a9e97ab11f67a9ef2377e037978d3679a2236bdb9bd19969baa8bcf912bce913bcd039cdebc649a49049b4449bcbd8defbbe4abb7779bbd9abcb76),
  (0x22d5e2e97a, 0x9ea38a24a8ab11a8ac97668a9f0acd0433683646ac29468d28656a42056882d356a715672827bc28c7bd2cebdebe057b9e2357bdc2387e238978a67b9e579fa0e3693533679a2236bdb49a49049b4449bd19969baa89bcbd8bce913bcf9122357d6359b84defbbebcd039cdebc6abcb764abb7779bbd9),
  (0x11b337c938368bdf1679158, 0x9e235740e57b28657a3cb68d365acd0412685338ac11d68a11a7ac2b737a9e97ab11f67a9ef49a4902377e037978d1267fb26728456882d56728267b9e5abcb764abb77),
  (0x116af1723924e0da37bf, 0x436ac294acd97657b9e28ac24a35741638a9ea5783ef8abbe256a420356a715672827bc28c59d75d7bd2ce9de14d2357d6359b84defbbebcd039cdebc69bd93559b48c79fa0e67b9e5abcb76),
  (0x116af1723924e08dc716, 0x2301289f628b4f3047a8d239a8604971639da1d49d9d49de9298bdbdf47848fabd9758ae2358ac24a8ab256defbbe59ca479cd1749bd935359b8438b22f8bc97778b3122377e037978d3789f149a490bcd039cdebc6bdebe33679a2abcb764abb77),
  (0x8b578b91c927046e, 0xa0c59d1459df13756882dcef02556728dace92d7bc92e68e3619debde3689f0abd068bce0898ac11d68a11a8ab9ea38abe4bdebe33ab12723a5317ac2b737a9e97ab11f2377e067b9e567a9ef37978d3679a2359b84defbbe9bc93649a490abcb764abb77),
  (0x45abc5c8e4938, 0x9f735840258b08e46b6f858a3528bc9778ab0896bc09456954b78b98cbcebdb35656136b7de3697dc3677da046a90236be569b9eb9bd9352357d6359b84bcd039cdebc6abcb76),
  (0x1be1bcea5f527246f, 0x6f9bdbd5bde7229bc70d04b648049a8c046a9046b9f979bbd9),
  (0xdf0b4d8ef847804a0239eb0ad0, 0x26967d4c67de0f82679a5abfa14126a8739a51426935f257418125a915789a025699e239a8657a1209abb78abcb76),
  (0x45abc5d27337c, 0x9a5126a0826751603564739aa5759b1a59ac1da56882d356a71567be87ab83a67abd068d1ff2684cc68c04a7adbcf8cd1878de2ca37a2b727a2b878c98978d9847ac188127a88239a86acd04104664804964923ba823bc4ca8ac19e04b7223bda209bc199279185bde06f59aa6c359b8446b9f979fa0e2377e037978d69aa6f3697923679a2236be74bd43a4bcbe1bcd039cdebc6defbbe79bbd99abb78abcb76),
  (0x6d1bdf11d012ccf7, 0x9a5126a8526751626a12339aa566aba4fabd06936a5467ab83aabcb769abb78),
  (0x6f85e2e9392382ce08e8f5956989384a157d, 0x92dace0259dea1dcef76f39d4f49bc1a52ab12968c36712a5f426853327a5347ac2b7bce08968a11a8ac97637aa548ab975acd0e2abcb76),
  (0x1be178bdef88e825228cc5649a6738, 0xa1d39d4f39de9298bd0718ae23668b50c28a510),
  (0x1be178bde7527247059c5ef9a70094adf3d655a624e, 0xbc88cd20d68c1a58ac19e9bca5839bbec26836f8ad0c268a3ee8ab068abdbeb28b230128a89127a882897a42797a72693572679a5239a868bc97778b31679bbd9),
  (0x116af1749c82501306ae, 0x5a8ab74eabd74bbdf74d578416457a036ab1236bd07b357658456a0526aa8526ba83035a08126bed57978156a42056b41c56842856799d2357d62377e037978d59b87e59aa6c359b8469ba4d36979204565badea1f3ad4db3ab12723aa843bd07d23ba827ab11f67abea04a64a239a86bde7709bdbe93679a2236be74bd43a4bcbe1bcd039cdebc6defbbeabcb764abb779abb78),
  (0x37c2f177a05ef9a7006e8bd2b41a3224c26813519f157c, 0x23028b346128a0769daaa368a4c9de9298bd0728ae23458b37e5ae39f25840325a35958a89d5ab06b),
  (0x37c2f177a05ef9a7009403745e95a0d19126356496224f, 0x34769daaa2ab1299de92e12aa06bce08936aa4f8ab975abdbef7bc28f67bbd47bd07657b358269a872677fbabcb76),
  (0xdf0bc5c8e806e7acab41ab357d, 0x4f439da1d2ab1299de92e7bc28d12aa06bce08967bbd436aa4f8ab9757bd28aabcb76),
  (0x6f85e8137dbdf11d15a024c2689466af873c, 0x40325850a58a89d58b07267b50b8bd4f339b4f7),
  (0x116af1749c8238128098, 0x8a737aa55cef025acd0418ac19e9bca5839b5106ac0de28a236ace92d8ae9299dea1d39dbf28ab068abdbf128b230128a892897a42693572679a5126bf02574106ab121125a9168b22c7ac2ae57a38256a38125699e568a72567a71356bee8bc97778b3167ab11f67abea04a64a79fa0ebde77069ba4d9bdbe9369792239a860367b93679a2236be74bd43a4bcbe1bcd039cdebc6defbbe79bbd9abcb764abb77),
  (0x6f85e2f79d4bdbd026fb7be69c023812806e04cd5f15ec6af, 0x25cef7218ac19ebce08c9bca5839b51028a236ace92d8ae9299dea1d39dbf2128a8928b5ec2897a426b32a2693572679a5126bf0257410125a9168b22c7ac2ae25699e568a72567a71239a866bca5036b53f03ba936ab06a8ab06867a83a8bc97778b3167ab06979bbd9),
  (0x116af1749c823812957c, 0xa08035658126bed57978156842856799d356bf457aa6b3574165783ef8ab068ade06d7ab0692357d679fa0e2377e037978d59b87e59aa6c359b84bde77069ba4d9bdbe93697920367b93679a2236be74bd43a4bcbe1bcd039cdebc6defbbe04bbf3abcb769abb78),
  (0x3688252afacf7, 0x360269a8726a1231269a56aba4f26751636a54669aa6f369792239a8639aa56abcb769abb78),
  (0x8b578ba4e411c094, 0x3602697a826a123279a886aba4f1275f436aa0612a1292ab4f439da1d9de92d27a5347ac2b737aa547ab11f67abf6ace025cef721bce0898ac9768ab975acd0e2abdbf504bbf30367b9239a862377e037978d69aa6f3697923679a2236be74bd43a4bcbe1bcd039cdebc6defbbeabcb769abb78),
  (0x179d3688254def57d, 0x11f67a9ef7aba5449a8acabcb764abb77),
  (0xdf0bc5ef3a97b49cace2f7c095, 0x2968c1a58ce92b56882d78c3065672ae378a7067a83a8ab0687ab069abdbf837a2b77ac92dace025cef7218ac19ebce08c9de7169bc70d04b64949d4672377e037978d3679a2236be74bd43a79bbd9),
  (0x22d5e2e939, 0xbf7046a8c049bf9bde77059b87e9bdbe959aa6c359b84defbbebcd039cdebc64bcbe1abcb769abb78),
  (0x116af17, 0x8e8bc977bcebdb78b3172365518ab11c58b26636878935855f38a7e33897e2238be669b9eb9bd93549bbfabcd039cdebc62357d6359b84abcb7689bbda),
  (0x6b578c5e7633f79e, 0x3cc59da0c57b8f79df9217bc0916ab08acef0212357d627b991abcb76),
  (0x22d527179d, 0x3f758da2357b8f77bc2958de94e3583fc6ab06a37b9d278d9d058b3cfabdbde49d71659d75d9de927bcebfc8ce95178ca538cd2152357d6359b84049a882797a72679941279973ab12723a5f327a99849a4908bc9577bd07727b991bde25c8bd95578b9e837831f2377e037978d89f96979fa0e36799378abfbdefbbe4abb77abcb76)
]
private def learned36 : Array (Nat × Nat) := #[
  (0x116a938, 0x94f8de15078d9b59cfa0b4cd72359c16a04c6429cd77149c9da78c9526ad32c8cd25d36a9e7cde0396ab09ebcdbfddefbbe2367da56a420356a715679922357d6359b8489f96979fa0e89c97979ca5e049a882797a726799412799737831f2377e037978d36799378abfbabcb76),
  (0x116b79c, 0x9338bd9559bd46878ba6749d7168bc0859de9248de94e78d9b54cd723bcf70f04c6439bc0a4cde0394bc914defbbe37831f2377e037978d36799304b64949bbfe049a882797a726799412799778abfb79bbd9abcb76),
  (0x116b1bf, 0x9538cd25d78c9bfcde0434bc43aacd1826ac1a64bd7229bd77059ba0abde0749bf175defbbe8ac95b56a420356a715679922357d6359b8489f96979fa0e04b6498bda5278b9578bc19a9bc70dbcdbff49bbfe049a882797a726799412799789c97979ca5e37831f2377e037978d36799378abfb89bbda),
  (0x8b5, 0x61cef0268ce9516ac1a678c1acbdf71159b87e39b8aaace0739bd06f9de716bde72249d9d04bd9ba78d94e8dec008bda5278b9578bc19a9bc70dbcdbff04b64949bbfe37831f049a8889c9792377e056a4202797a779ca5e37978d356a711279972679943679935679928ac95b78abfbdefbbe59aa6c2357d6359b8479bbd99abb78),
  (0xb36, 0x9aa459c01),
  (0xad4, 0x9b2459c01),
  (0x6d1, 0x9ff459c01),
  (0x8af, 0xa00459c01),
  (0x8b1, 0xa01459c01),
  (0x46c, 0x85d459c01),
  (0x46e, 0x9a2367c04),
  (0xf1a, 0x987367c04),
  (0xf16, 0x993367c04),
  (0xad2, 0x9b3456c05),
  (0xaf2, 0x9af457c06),
  (0x1be0, 0x85c235c07),
  (0xae, 0xa80236c08),
  (0x6d5, 0x7dc236c08),
  (0xb4, 0x7b2056c0e568c0b),
  (0xd0, 0x9a7056c0e568c0b),
  (0xb0, 0x638067c11056c0e),
  (0xd37, 0x7279abb78569c03056c0e),
  (0x135a, 0x1d669ac13369c0f),
  (0x17a, 0x61578cc09578c0c057c12),
  (0x115b, 0x72c578c0c78ac0a057c12),
  (0x1159, 0x72b578c0c78ac0a057c12),
  (0x159d, 0x73359ac02059c109acc14),
  (0x179c, 0x9cabcb768abc17),
  (0x19be, 0x418acc16acdc18),
  (0x0, 0x7480bcc15defc0dbcdc19cdec1a)
]
private def learned : Array (Array (Nat × Nat)) := #[
learned0, learned1, learned2, learned3, learned4, learned5, learned6, learned7, learned8, learned9, learned10, learned11, learned12, learned13, learned14, learned15, learned16, learned17, learned18, learned19, learned20, learned21, learned22, learned23, learned24, learned25, learned26, learned27, learned28, learned29, learned30, learned31, learned32, learned33, learned34, learned35, learned36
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
private theorem checked0 : checkWindow 1917 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked1 : checkWindow 1949 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked2 : checkWindow 1981 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked3 : checkWindow 2013 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked4 : checkWindow 2045 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked5 : checkWindow 2077 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked6 : checkWindow 2109 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked7 : checkWindow 2141 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked8 : checkWindow 2173 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked9 : checkWindow 2205 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked10 : checkWindow 2237 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked11 : checkWindow 2269 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked12 : checkWindow 2301 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked13 : checkWindow 2333 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked14 : checkWindow 2365 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked15 : checkWindow 2397 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked16 : checkWindow 2429 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked17 : checkWindow 2461 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked18 : checkWindow 2493 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked19 : checkWindow 2525 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked20 : checkWindow 2557 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked21 : checkWindow 2589 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked22 : checkWindow 2621 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked23 : checkWindow 2653 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked24 : checkWindow 2685 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked25 : checkWindow 2717 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked26 : checkWindow 2749 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked27 : checkWindow 2781 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked28 : checkWindow 2813 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked29 : checkWindow 2845 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked30 : checkWindow 2877 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked31 : checkWindow 2909 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked32 : checkWindow 2941 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked33 : checkWindow 2973 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked34 : checkWindow 3005 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked35 : checkWindow 3037 32 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked36 : checkWindow 3069 30 = true := by
  decide +kernel

private theorem allChecked : ∀ i, premiseCount ≤ i → i ≤ finalIndex → checkStep i = true := by
  intro i lo hi
  change 1917 ≤ i at lo
  change i ≤ 3098 at hi
  by_cases h0 : i < 1949
  · exact window_sound checked0 (by omega) (by omega)
  by_cases h1 : i < 1981
  · exact window_sound checked1 (by omega) (by omega)
  by_cases h2 : i < 2013
  · exact window_sound checked2 (by omega) (by omega)
  by_cases h3 : i < 2045
  · exact window_sound checked3 (by omega) (by omega)
  by_cases h4 : i < 2077
  · exact window_sound checked4 (by omega) (by omega)
  by_cases h5 : i < 2109
  · exact window_sound checked5 (by omega) (by omega)
  by_cases h6 : i < 2141
  · exact window_sound checked6 (by omega) (by omega)
  by_cases h7 : i < 2173
  · exact window_sound checked7 (by omega) (by omega)
  by_cases h8 : i < 2205
  · exact window_sound checked8 (by omega) (by omega)
  by_cases h9 : i < 2237
  · exact window_sound checked9 (by omega) (by omega)
  by_cases h10 : i < 2269
  · exact window_sound checked10 (by omega) (by omega)
  by_cases h11 : i < 2301
  · exact window_sound checked11 (by omega) (by omega)
  by_cases h12 : i < 2333
  · exact window_sound checked12 (by omega) (by omega)
  by_cases h13 : i < 2365
  · exact window_sound checked13 (by omega) (by omega)
  by_cases h14 : i < 2397
  · exact window_sound checked14 (by omega) (by omega)
  by_cases h15 : i < 2429
  · exact window_sound checked15 (by omega) (by omega)
  by_cases h16 : i < 2461
  · exact window_sound checked16 (by omega) (by omega)
  by_cases h17 : i < 2493
  · exact window_sound checked17 (by omega) (by omega)
  by_cases h18 : i < 2525
  · exact window_sound checked18 (by omega) (by omega)
  by_cases h19 : i < 2557
  · exact window_sound checked19 (by omega) (by omega)
  by_cases h20 : i < 2589
  · exact window_sound checked20 (by omega) (by omega)
  by_cases h21 : i < 2621
  · exact window_sound checked21 (by omega) (by omega)
  by_cases h22 : i < 2653
  · exact window_sound checked22 (by omega) (by omega)
  by_cases h23 : i < 2685
  · exact window_sound checked23 (by omega) (by omega)
  by_cases h24 : i < 2717
  · exact window_sound checked24 (by omega) (by omega)
  by_cases h25 : i < 2749
  · exact window_sound checked25 (by omega) (by omega)
  by_cases h26 : i < 2781
  · exact window_sound checked26 (by omega) (by omega)
  by_cases h27 : i < 2813
  · exact window_sound checked27 (by omega) (by omega)
  by_cases h28 : i < 2845
  · exact window_sound checked28 (by omega) (by omega)
  by_cases h29 : i < 2877
  · exact window_sound checked29 (by omega) (by omega)
  by_cases h30 : i < 2909
  · exact window_sound checked30 (by omega) (by omega)
  by_cases h31 : i < 2941
  · exact window_sound checked31 (by omega) (by omega)
  by_cases h32 : i < 2973
  · exact window_sound checked32 (by omega) (by omega)
  by_cases h33 : i < 3005
  · exact window_sound checked33 (by omega) (by omega)
  by_cases h34 : i < 3037
  · exact window_sound checked34 (by omega) (by omega)
  by_cases h35 : i < 3069
  · exact window_sound checked35 (by omega) (by omega)
  exact window_sound checked36 (by omega) (by omega)

private theorem finalEmpty : database finalIndex = (0, 0) := by decide +kernel

private theorem anchored {h : Coloring} (hp : Packet h) (ha : Anchors h) : CupCap h := by
  by_contra hn
  have contradictionClause := derived_sound hp ha hn allChecked finalIndex le_rfl
  exact not_holds_empty (value h) (by simpa only [finalEmpty] using contradictionClause)

end OMA.CupCapCertificate

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro h hp h1 h2 h3 tail
  exact OMA.CupCapCertificate.anchored hp ⟨h1, h3, tail.1, tail.2.1, tail.2.2, h2⟩
