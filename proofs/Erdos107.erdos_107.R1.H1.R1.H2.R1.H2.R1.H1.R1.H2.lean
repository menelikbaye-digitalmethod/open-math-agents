import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# An anchored cup-cap case on sixteen ordered points

Packet constraints and the absence of the four witnesses give a finite clause system.
The first branch fixes the sign at (5,6,7) to false; reversing the order handles
the other branch. The stored reverse unit propagation certificate is checked in the kernel.
The certificate checker and the translation of clauses adapt the merged Erdős 107
proof by @i-kacba, commit 78acf1ed67.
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
  h 6 7 8 = false ∧ h 7 8 9 = false ∧ h 5 6 7 = false ∧
    h 8 9 10 = true ∧ h 4 5 6 = true ∧ h 9 10 11 = true

private def slotWords : Array Nat := #[
  0x156056346246146046236136036126026016345245145045235135035125025015234134034124024014123023013012,
  0x148048238138038128028018567467367267167067457357257157057347247147047237137037127027017456356256,
  0x159059349249149049239139039129029019678578478378278178078568468368268168068458358258158058348248,
  0x14a04a23a13a03a12a02a01a789689589489389289189089679579479379279179079569469369269169069459359259,
  0x39a29a19a09a78a68a58a48a38a28a18a08a67a57a47a37a27a17a07a56a46a36a26a16a06a45a35a25a15a05a34a24a,
  0x57b47b37b27b17b07b56b46b36b26b16b06b45b35b25b15b05b34b24b14b04b23b13b03b12b02b01b89a79a69a59a49a,
  0x3c12c02c01c9ab8ab7ab6ab5ab4ab3ab2ab1ab0ab89b79b69b59b49b39b29b19b09b78b68b58b48b38b28b18b08b67b,
  0x78c68c58c48c38c28c18c08c67c57c47c37c27c17c07c56c46c36c26c16c06c45c35c25c15c05c34c24c14c04c23c13c,
  0x2d01dabc9bc8bc7bc6bc5bc4bc3bc2bc1bc0bc9ac8ac7ac6ac5ac4ac3ac2ac1ac0ac89c79c69c59c49c39c29c19c09c,
  0x58d48d38d28d18d08d67d57d47d37d27d17d07d56d46d36d26d16d06d45d35d25d15d05d34d24d14d04d23d13d03d12d,
  0xabd9bd8bd7bd6bd5bd4bd3bd2bd1bd0bd9ad8ad7ad6ad5ad4ad3ad2ad1ad0ad89d79d69d59d49d39d29d19d09d78d68d,
  0x46e36e26e16e06e45e35e25e15e05e34e24e14e04e23e13e03e12e02e01ebcdacd9cd8cd7cd6cd5cd4cd3cd2cd1cd0cd,
  0x6ae5ae4ae3ae2ae1ae0ae89e79e69e59e49e39e29e19e09e78e68e58e48e38e28e18e08e67e57e47e37e27e17e07e56e,
  0x5de4de3de2de1de0debceace9ce8ce7ce6ce5ce4ce3ce2ce1ce0ceabe9be8be7be6be5be4be3be2be1be0be9ae8ae7ae,
  0x37f27f17f07f56f46f36f26f16f06f45f35f25f15f05f34f24f14f04f23f13f03f12f02f01fcdebdeade9de8de7de6de,
  0x1bf0bf9af8af7af6af5af4af3af2af1af0af89f79f69f59f49f39f29f19f09f78f68f58f48f38f28f18f08f67f57f47f,
  0xadf9df8df7df6df5df4df3df2df1df0dfbcfacf9cf8cf7cf6cf5cf4cf3cf2cf1cf0cfabf9bf8bf7bf6bf5bf4bf3bf2bf,
  0xdefcefbefaef9ef8ef7ef6ef5ef4ef3ef2ef1ef0efcdfbdf,
]

private def coordCode (a b c : Fin 16) : Nat :=
  256*a.val + 16*b.val + c.val

private def atom (a b c : Fin 16) : Nat :=
  if a < b ∧ b < c then
    c.val * (c.val-1) * (c.val-2) / 6 + b.val * (b.val-1) / 2 + a.val
  else
    560 + coordCode a b c

private def coordOf (i : Nat) : Nat :=
  if i < 560 then ((slotWords[i/32]! >>> (12 * (i%32))) % 4096) else i-560

set_option maxRecDepth 10000 in
private theorem coordOf_atom : ∀ a b c : Fin 16, coordOf (atom a b c) = coordCode a b c := by
  decide +kernel

private def value (h : Coloring) (i : Nat) : Bool :=
  let x := coordOf i
  h (Fin.ofNat 16 (x / 256)) (Fin.ofNat 16 (x / 16)) (Fin.ofNat 16 x)

@[simp] private theorem value_atom (h : Coloring) (a b c : Fin 16) :
    value h (atom a b c) = h a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  simp only [value, coordOf_atom, coordCode]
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

private def guardLits (j : Nat) : List (Nat × Bool) :=
  if hj : j < 6 then
    (![ [lit 6 7 8 false], [lit 7 8 9 false], [lit 5 6 7 false],
        [lit 8 9 10 true], [lit 4 5 6 true], [lit 9 10 11 true] ] :
        Fin 6 → List (Nat × Bool)) ⟨j,hj⟩
  else [(0,true),(0,false)]

private theorem guardLits_sound {h : Coloring} (ha : Anchors h) (j : Nat) :
    Holds (value h) (ofLiterals (guardLits j)) := by
  unfold guardLits
  split
  · rename_i hj
    rcases ha with ⟨h1,h2,h3,h4,h5,h6⟩
    interval_cases j <;> simp [holds_ofLiterals,lit] <;> assumption
  · rw [holds_ofLiterals]
    cases hv : value h 0
    · exact ⟨(0,false), by simp, hv⟩
    · exact ⟨(0,true), by simp, hv⟩

private def premise (w : Nat) : List (Nat × Bool) :=
  let a := slot w 0
  let b := slot w 1
  let c := slot w 2
  let d := slot w 3
  let e := slot w 4
  let f := slot w 5
  match w % 32 with
  | 17 => guardLits (w / 32)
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
  · exact guardLits_sound ha _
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

private def premiseCount : Nat := 5122
private def finalIndex : Nat := 7109

private def premiseWords (j : Nat) : Nat :=
  (if j < 80 then (if j < 40 then (if j < 20 then (if j < 10 then (if j < 5 then (if j < 2 then (if j < 1 then 0x642b2100126420d1306420e0106420d14e6420e12e6420e0642ae1000e6420d0642ac1000c6420d1ea6420e1ca6420e1aa6420e18a6420e14a6420e12a6420e06428a1006424a1000a6420d1e86420e1c86420e1a86420e1886420e1486420e1286420e0a86420e0086420d00064207000642090006420a0006420b0006420c else 0x12a8420e08426a1000a8420d00084207000842090008420a0008420b1fc6420e1fa6420e1da6420e1f86420e1d86420e1b86420e06435810064338100642b8100186420d064356100166420d1f46420e1d46420e1b46420e1946420e064334100642b410064294100146420d1f26420e1d26420e1b26420e1926420e1526420e) else (if j < 3 then 0x84338100842b8100188420d084356100168420d1f48420e1d48420e1b48420e1948420e084334100842b410084274101f28420e1d28420e1b28420e1928420e1528420e0842b21008427210084252100128420d1308420e0108420d12e8420e00e8420d0842ac1000c8420d1ea8420e1ca8420e1aa8420e18a8420e14a8420e else (if j < 4 then 0xa4358100a4338100a4298100a427810196a420e0a4356101f4a420e1d4a420e1b4a420e194a420e0a4334100a4294100a4274101f2a420e1d2a420e1b2a420e192a420e152a420e0a429210130a420e10ea420e00ca420d000a4207000a4209000a420b1fc8420e1fa8420e1da8420e1f88420e1d88420e1b88420e08435810 else 0xe42b410152e420e0e42b2100e427210130e420e010e420d08642e0f000e420a1b8c420e0c4358100c42b810018c420d016c420d1f4c420e1d4c420e1b4c420e194c420e0c42b4101b2c420e152c420e0c42b210130c420e00ec420d08642c0f000c420b000c420c1fca420e1faa420e1daa420e1f8a420e1d8a420e1b8a420e))) else (if j < 7 then (if j < 6 then 0x124358101242b8101972420e124356100172420d1f52420e1d52420e1b52420e1952420e1242b4101242541010e4320f0e84320f1064320f0e64320f0864320f00124207001242090190420d0170420d1042b41010429410104274101042b21010429210104272100ec4300f0c84300f0c64300f0864300f018e420d016e420d else 0xe8620d0862ac1000c8620d1ea8620e1ca8620e1aa8620e14a8620e12a8620e08624a100008620600086207000862090008620a0008620b0008620c1fda420e1fd8420e1fb8420e1db8420e12a4380f1fd4420e1db4420e1d94420e1b94420e1974420e0174420d1fd2420e1fb2420e1db2420e1f92420e1d92420e1b92420e) else (if j < 8 then 0x1d2a620e1b2a620e192a620e152a620e0a6252100a623210130a620e00ca620d000a6207000a6209000a620c1fc8620e1fa8620e1d88620e1b88620e08635810086356100168620d1f48620e1d48620e1b48620e0862b410086254101f28620e1d28620e1b28620e1928620e1528620e086252100128620d1308620e0108620d else (if j < 9 then 0x18c620d0c635610016c620d1f4c620e0c62b4101b2c620e152c620e0c62b210130c620e010c620d00ec620d08462c0f000c6209000c620a000c620b000c620c1fca620e1faa620e1daa620e1f8a620e1d8a620e1b8a620e0a6358100a6258101f4a620e1b4a620e194a620e0a6334100a6294100a6254100a6234101f2a620e else 0x126358101972620e126356100172620d1f52620e1d52620e1b52620e1952620e1262b41012627410126234100e86320f0e46320f0846320f00126209106358100190620d106356100170620d1b50620e106254101062b210106252100846300f018e620d016e620d0e62b210130e620e010e620d08462e0f000e620a0c62b810)))) else (if j < 15 then (if j < 12 then (if j < 11 then 0x152c820e00ec820d06482c0f1fca820e1d8a820e1b8a820e194a820e0a8334101d2a820e192a820e152a820e130a820e00ca820d000a8205000a8209000a820c1fda620e1fd8620e1db8620e1fd4620e1db4620e1d94620e1b94620e1974620e0174620d001462091fd2620e1fb2620e1db2620e1f92620e1d92620e1b92620e else 0x1db8820e1fd4820e1fd2820e1db2820e128358101b72820e1972820e128356101f52820e1d52820e1b52820e1952820e1282b41010e8320f0e68320f0e48320f0648320f0190820d0170820d1950820e108252100648300f018e820d016e820d130e820e010e820d06482e0f000e820a0c82b8101b4c820e194c820e0c82b410) else (if j < 13 then 0x1db2a20e1b92a20e12a3581012a2581012a356101f52a20e1d52a20e1b52a20e1952a20e12a2b41012a2941012a2341010ea320f108a320f0e8a320f0e6a320f084a320f064a320f0012a2090012a20b10a25410064a300f130ea20e01aca20d018ca20d016ca20d086a2c0f084a2c0f064a2c0f000ca20c1fda820e1fd8820e else (if j < 14 then 0x1fd5220e1fb5220e1db5220e1b95220e0175220d001522090190e20d0170e20d14c2b8101b52c20e12c2b410064c320f0012c20b0170c20d10c25210018ec20d016ec20d130ec20e084c2e0f064c2e0f1fdaa20e1fd8a20e1fb8a20e1db8a20e1db6a20e1fd4a20e1fb4a20e1db4a20e1d94a20e1b94a20e1974a20e0014a207 else 0xa6409000a640c1da8640e086556100168640d1948640e0864b410086434101d28640e086432100108640d12e8640e00e8640d0864ac1000c8640d1aa8640e18a8640e08642a10000864090008640a0008640b1fdb820e1fdb420e1fb9420e1db9420e1fd7420e1db7420e1b97420e1fdb220e1fd9220e1fb9220e1db9220e))) else (if j < 17 then (if j < 16 then 0xc64b4101b2c640e192c640e152c640e0c64b210012c640d130c640e10ec640e00ec640d08264c0f000c6408000c6409000c640a1fca640e1faa640e1b8a640e0a6538100a6438100a6556101f4a640e1b4a640e194a640e0a6534100a6434101f2a640e192a640e152a640e0a643210130a640e10ea640e00ca640d08664a0f else 0x1d92640e1b92640e1265581012643810126556100172640d1f52640e1b52640e1952640e1264b410126494101264341010e6520f0e86520f0e26520f0826520f01b0640d0190640d0170640d1064b410106434101064b210106432100826500f018e640d016e640d0e64b210130e640e010e640d08264e0f0c64b810016c640d) else (if j < 18 then 0xec8500f0628500f018e840d016e840d130e840e010e840d06284e0f000e840a0c8558100c84b810016c840d0c84b410130c840e010c840d00ec840d06284c0f1daa840e1d8a840e1b4a840e194a840e0a8534100a847410152a840e130a840e00ca840d000a8405000a84091fda640e1db8640e1fd4640e1fd2640e1f92640e else (if j < 19 then 0x170a40d10a432100c8a500f0c2a500f018ea40d016ea40d082a4e0f016ca40d086a4c0f084a4c0f064a4c0f082a4c0f062a4c0f000ca40c1fda840e1fd8840e1db8840e1fd4840e1484b8101fb2840e1db2840e128556101d52840e1952840e128434100e68520f0e28520f0628520f0190840d0170840d1084341010843210 else 0x16ec40d130ec40e062c4e0f000ec40a1fdaa40e1fd8a40e1db8a40e01d6a40d01b6a40d1fd4a40e1fb4a40e1db4a40e1974a40e0174a40d1db2a40e1b92a40e12a5581012a4781012a438101b72a40e12a556101f52a40e1d52a40e1b52a40e1952a40e12a4341010ea520f0e2a520f082a520f062a520f042a520f0012a409))))) else (if j < 30 then (if j < 25 then (if j < 22 then (if j < 21 then 0x152c860e0c863210130c860e00ec860d06486c0f04286c0f000c8609000c860a0a8734100a8634101d2a860e152a860e0a863210130a860e00ca860d000a8609000a860b1fdb840e1fdb440e1db9440e1fdb240e1fd9240e1db9240e1db5240e1d95240e0175240d001524090190e40d0170e40d1fb4c40e12c4b41010c43210 else 0x42a6e0f084a6c0f082a6c0f042a6c0f000ca60c1fda860e1db8860e1fd4860e1db2860e128756100172860d1b52860e1952860e1286b4100e48720f0e28720f0428720f0190860d0170860d10865210108632100428700f0e86b810018e860d016e860d0e86b210130e860e010e860d04286e0f000e860a0c86b8100c86b410) else (if j < 23 then 0x42c6e0f1fdaa60e1fd8a60e1fb8a60e1db8a60e1b96a60e1fb4a60e1b94a60e1974a60e0014a6071db2a60e1b92a60e12a758101972a60e12a756101f52a60e1d52a60e1b52a60e1952a60e12a6941012a6541012a6341010ea720f042a720f0012a60710a738101b50a60e10a7341010a63210082a700f042a700f130ea60e else (if j < 24 then 0x64a8c0f062a8c0f042a8c0f000ca80c1fdb860e01b9660d1fdb460e1fb9460e1db9460e1b97460e172758101db5260e1b95260e1526b8100175260d001526090017060a0170e60d0010e6051fd4c60e1db4c60e0014c60912c758101b52c60e1952c60e12c6b4100012c60a0170c60d10c6b41010c63210016ec60d130ec60e else 0x16ec80d130ec80e064c8e0f042c8e0f1fdaa80e1fb8a80e1db8a80e1db4a80e1b94a80e1db2a80e1b92a80e12a9581012a858100192a80d1972a80e12a956101f52a80e1d52a80e1b52a80e1952a80e12a8b41012a8541010ea920f042a920f0012a80910a9581010a93410062a900f0010a809016ea80d130ea80e016ca80d))) else (if j < 27 then (if j < 26 then 0x1db92a0e00192a091db72a0e1b972a0e1fd52a0e1fb52a0e1db52a0e1f952a0e1d952a0e1b952a0e152ab81001752a0d00152a090014ea09130eca0e1fdb880e1fdb480e1fb9480e1db9480e1db5280e1b95280e0015280901db080d150938100170e80d0196c80d1b52c80e1952c80e12c8b41012c8341010c83210018ec80d else 0x8642a0008642b0008642c1fdb940e1fdb740e1fd9740e1db9740e1fdb920e1fdb520e1db9520e01db0e0d01b70e0d01970e0d01750e0d01752c0d01daec0d01b6ec0d0196ec0d0174ec0d10ec721010ec521010ec32101fdb8a0e1fdb4a0e1fd94a0e1db94a0e1db74a0e1d974a0e1b974a0e1fdb2a0e1fd92a0e1fb92a0e) else (if j < 28 then 0x188642d0168642d1f48642e1d48642e1b48642e1948642e086534300864b4301f28642e1d28642e1b28642e1928642e1528642e0864b2300128642d1308642e0108642d12e8642e0864ae3000e8642d0864ac3000c8642d1ea8642e1ca8642e1aa8642e18a8642e14a8642e12a8642e00086426000864270008642800086429 else (if j < 29 then 0x1b8a642e0a6558300a6538300a6498300a6556301f4a642e1d4a642e1b4a642e194a642e0a6534300a6494301f2a642e1d2a642e1b2a642e192a642e152a642e0a649230130a642e00ca642d000a6425000a6427000a6429000a642b000a642c1fc8642e1fa8642e1da8642e1f88642e1d88642e1b88642e086538300864b830 else 0x130e642e010e642d000e6428000e642a1f8c642e1b8c642e0c6558300c64b830018c642d196c642e016c642d1d4c642e1b4c642e194c642e0c6534300c64b4301b2c642e192c642e152c642e0c64b230130c642e00ec642d000c6427000c6428000c6429000c642a000c642b1fca642e1daa642e0a653a301f8a642e1d8a642e)))) else (if j < 35 then (if j < 32 then (if j < 31 then 0x172642d1f52642e1d52642e1b52642e1952642e1264b4301264743010e6522f10a6522f0e86522f00126427001264290012642a10653a3001b0642d0190642d1064b6300170642d106534301064b4301064b230106492300ec6502f0c86502f01ee642d01ce642d01ae642d018e642d016e642d0e64b4300e64d2300e64b230 else 0xa8534300a8474301f2a842e1d2a842e1b2a842e192a842e152a842e0a847230130a842e00ca842d000a8425000a84291fd4642e1db4642e14653a301974642e0174642d1fd2642e1fb2642e1db2642e12659a3012655a3001b2642d1f92642e1d92642e1b92642e126558301264b830126478300192642d1972642e12655630) else (if j < 33 then 0xe847230130e842e010e842d000e842a0c84b8300c855630016c842d1d4c842e1b4c842e0c84b4301b2c842e192c842e152c842e0c84b2300c847230130c842e010c842d00ec842d000c8429000c842a000c842b000c842c1fca842e1faa842e1daa842e1d8a842e0a8538300a8478300a8556301f4a842e1b4a842e194a842e else (if j < 34 then 0x1b92842e1284b8300172842d1d52842e1b52842e1952842e1284b43010e8522f0e68522f0c68522f00128425001284270012842910853a3001b0842d108538300190842d0170842d1950842e108534301084d4301084b4301084b230108472300ec8502f0c68502f01ae842d018e842d0e84b630016e842d0e84d2300e84b230 else 0x10a4923010a472300eca502f0e8a502f0c8a502f0e6a502f0c6a502f086a502f0010a42c01aea42d018ea42d016ea42d130ea42e000ea42a01aca42d018ca42d016ca42d086a4c2f000ca42c1fda842e001a842901b6842d0196842d1fd4842e01b4842d148538300174842d1fd2842e1db2842e1284ba301f92842e1d92842e))) else (if j < 37 then (if j < 36 then 0x12a4743012a4543010ea522f0eca522f108a522f0e8a522f0c8a522f106a522f0e6a522f0c6a522f086a522f0012a4270012a4290012a42a0012a42b0012a42c1db0a42e10a59a3010a55a3010a53a301d90a42e1b90a42e10a5583010a538301b70a42e1970a42e10a556300170a42d1d50a42e1b50a42e1950a42e10a53430 else 0x14a53a301d94a42e1b94a42e14a538301974a42e0174a42d10ea542f0c8a542f106a542f0c6a542f086a542f0014a4291fd2a42e1fb2a42e1db2a42e12a59a3012a55a301f92a42e1d92a42e1b92a42e12a558300192a42d1b72a42e1972a42e12a556300172a42d1f52a42e1d52a42e1b52a42e1952a42e12a5343012a49430) else (if j < 38 then 0x10c5583010c538300190c42d10c556300170c42d10c5343010c4b43010c4943010c4743010c4b23010c4923010c472300010c4290010c42c01cec42d01aec42d018ec42d016ec42d130ec42e086c4e2f000ec42a000ec42c1fdaa42e1fd8a42e1fb8a42e1db8a42e1db6a42e16a59a301b96a42e1fd4a42e1db4a42e14a59a30 else (if j < 39 then 0x1fb4c42e14c4ba3001b4c42d14c4b8300194c42d0174c42d0014c42912c4ba3012c47a3012c4b83012c4983012c478300192c42d1b72c42e0172c42d1f52c42e1d52c42e1b52c42e12c4b43012c4943012c4743010ec522f108c522f0e8c522f106c522f0e6c522f086c522f0012c4290012c42a0012c42b10c55a3001b0c42d else 0x175242d0015242917055a3017053a3001b7042d17055830170538300197042d15053a301d95042e15053830150498300175042d01b6e42d16e4b8300196e42d0174e42d01b2e42d0192e42d0172e42d12e4b4300012e4290012e42b01d0e42d01b0e42d0190e42d0170e42d10e4b43010e4b23010e4923010e4723001b8c42d)))))) else (if j < 60 then (if j < 50 then (if j < 45 then (if j < 42 then (if j < 41 then 0xa865230130a862e00ca862d06486a2f000a8625000a8629000a862b1fdb842e1fdb442e1fb9442e1db9442e19453a301db7442e1fdb242e001b24291db9242e001924291724ba3001b7242d1724b8300197242d0e72562f1fb5242e1db5242e1524ba3015249a3015247a301d95242e1b95242e1524b8301524983015247830 else 0x130e862e010e862d000e86281dac862e0c86b830196c862e0c875630016c862d0c86b4301b2c862e192c862e152c862e0c86b2300c865230130c862e010c862d00ec862d000c8625000c862a000c862b000c862c1daa862e1f8a862e1d8a862e0a865830194a862e0a8734301f2a862e1d2a862e1b2a862e192a862e152a862e) else (if j < 43 then 0x1b6862d0196862d14873a30148738301486b8300174862d1db2862e1b72862e1d52862e1b52862e1952862e1286b4301286543010e8722f1048722f0e48722f0012862a0012862b10873a30108738300190862d0170862d1b50862e108734301086b230108652300ec8702f0c48702f01ae862d018e862d016e862d0e865230 else (if j < 44 then 0x12a6250012a6270012a6290012a62b1db0a62e10a75a3010a73a301b90a62e10a738300190a62d1970a62e1b50a62e0eca702f0e8a702f0c8a702f0e4a702f0c4a702f084a702f0010a6280010a6290010a62a0010a62b01aea62d018ea62d016ea62d130ea62e018ca62d016ca62d084a6c2f064a6c2f000ca62c16873a30 else 0x14a79a3001b4a62d1b94a62e14a7383014a698300174a62d0014a6291fb2a62e1db2a62e12a75a3001b2a62d1f92a62e1d92a62e1b92a62e12a7583012a658300192a62d1b72a62e12a756301f52a62e1d52a62e1b52a62e1952a62e12a7343012a6943012a6743012a6543010ea722f0c8a722f104a722f0e4a722f0c4a722f))) else (if j < 47 then (if j < 46 then 0x190c62d1b70c62e1970c62e10c756300170c62d1d50c62e1b50c62e1950c62e10c6943010c6b23010c6923010c652300010c6290010c62b01cec62d01aec62d018ec62d016ec62d130ec62e084c6e2f064c6e2f000ec626000ec62a000ec62c1fdaa62e1fd8a62e1db8a62e16a75a3016a73a301fd4a62e1fb4a62e1db4a62e else 0x1fd4c62e14c6ba3014c6b8300174c62d12c75a3012c69a3012c65a3012c7583012c658300192c62d12c756300172c62d1f52c62e1d52c62e1b52c62e1952c62e12c7343012c6b43012c6943012c6543010ec722f108c722f0e8c722f104c722f0e4c722f0012c62a0012c62b10c79a3001b0c62d1d90c62e1b90c62e10c75830) else (if j < 48 then 0x1b95262e152738301526b83015269830152658300175262d0015262919073a3017075a3017073a3001b7062d170758300197062d15073a3015065a300175062d01d6e62d01b6e62d0172e62d0012e6270012e6290012e62b0190e62d0170e62d10e7343010e6b43010e6d23010e6b23010e652300010e62b01d6c62d0e4c762f else (if j < 49 then 0x12a8291db0a82e10a95a301970a82e10a852300c6a902f0c4a902f064a902f0010a8290010a82b018ea82d016ea82d130ea82e064a8c2f000ca82c1fdb862e1fdb462e1db9462e19473a301fb7462e1fdb262e001b26291db9262e1726ba3001b7262d1726b8300197262d0e52762f1db5262e1526ba3015269a3015265a30 else 0x18ec82d016ec82d130ec82e064c8e2f000ec82a1fdaa82e1db8a82e0c4a942f0014a8270014a82b1fd2a82e1db2a82e12a95a301d92a82e1b92a82e12a9583012a858300192a82d12a956301f52a82e1d52a82e1b52a82e1952a82e12a8943012a8743012a8543010ea922f0e6a922f0c6a922f0e4a922f0c4a922f0012a827)))) else (if j < 55 then (if j < 52 then (if j < 51 then 0x10e8b23010e852300018c82901b6c82d0196c82d14c8ba300174c82d0014c8290172c82d1b52c82e1952c82e12c8b43010ec922f0e6c922f104c922f0e4c922f064c922f0012c82a0012c82b01b0c82d1b90c82e10c958301b70c82e1970c82e10c956300170c82d1d50c82e1b50c82e1950c82e10c852300010c82801cec82d else 0x1fd9482e1db9482e1b97482e12b4962f1fdb282e1fd9282e1db9282e1728ba3001b7282d1728b8300197282d0e72962f0e52962f1db5282e15287a3015285a301528b83015287830152858300175282d0015282b17093a3001b7082d170958300197082d0017082c0012e82701d0e82d01b0e82d0190e82d0170e82d10e8b430) else (if j < 53 then 0x1fb92a2e1db92a2e00192a291db72a2e172b5830172ab8301072b62f1fd52a2e1fb52a2e1db52a2e152a9a301f952a2e1d952a2e1b952a2e152ab830152a9830152a583001752a2d00152a2700152a29190b5a30170b5a30170b583001970a2d01750a2d174eb82f0014ea290010ca2c130eca2e1fdb882e01b9682d1fdb482e else (if j < 54 then 0xe52d62f0852d62f152cb83001752c2d01b70c2d01750c2d01daec2d01b8ec2d01d6ec2d01b6ec2d0196ec2d0016ec2a14ed9a300174ec2d0012ec2510ecb43010ecb23010ec723010ec52300010ec251fdb8a2e001b8a291fdb4a2e1db94a2e1db74a2e1b974a2e174ab8301074b62f0c74b62f0874b62f1fdb2a2e1fd92a2e else 0x1fdb522e1db9522e0c75362f0a75362f0875362f1055362f0a55362f0655362f01fd8e2d01db8e2d01fd6e2d01db6e2d01d96e2d01b96e2d01752e2d01db0e2d01f90e2d01d90e2d01b90e2d00190e2a01f70e2d01d70e2d01b70e2d01970e2d00170e2800170e2a01750e2d01db6c2d01b96c2d1072da2f192cba300872d62f))) else (if j < 57 then (if j < 56 then 0xc864a000c864b000c864c1fca864e1daa864e0a875a500a86ba501d8a864e1b8a864e0a8738500a8756501b4a864e194a864e0a8734501f2a864e1d2a864e1b2a864e192a864e152a864e130a864e00ca864d000a8645000a8646000a8647000a8649000a864b000a864c1fdb942e1fdb742e1db9742e1fdb922e001b9229 else 0x18e864d0e86b650016e864d0e86d2500e86b250130e864e010e864d000e8646000e8648000e864a000e864b0c8758500c86b850018c864d0c8756500c86b650016c864d1d4c864e1b4c864e194c864e0c86b4501b2c864e192c864e0c86b250012c864d130c864e0c86b05000ec864d000c8645000c8646000c8647000c8648) else (if j < 58 then 0x1fb2864e1db2864e1286ba5001b2864d1d92864e1286b8501972864e1d52864e1952864e1286b45010e8724f0c88724f001286450012864600128647001286490012864b0012864c01d0864d10873a5001b0864d10875850108738500190864d0170864d108734501086b4501086b2500ec8704f0010864801ae864d0e86b850 else (if j < 59 then 0xeca704f0e8a704f0c8a704f0010a6460010a6470010a64a0010a64b0010a64c01cea64d01aea64d018ea64d016ea64d130ea64e000ea64a000ea64c01aca64d018ca64d016ca64d014ca64d000ca64c1fda864e1fd8864e0018864801b6864d0196864d0016864814873a50148738500174864d12a8744f0014864500148647 else 0x12a6745010ea724f10ca724f0eca724f108a724f0e8a724f0c8a724f0012a6450012a6460012a6470012a6480012a6490012a64a0012a64b1db0a64e10a79a5010a75a5010a73a5010a7585010a738500190a64d1b70a64e1970a64e10a7565010a736500170a64d1d50a64e1b50a64e1950a64e10a7345010a6b25010a69250))))) else (if j < 70 then (if j < 65 then (if j < 62 then (if j < 61 then 0x14a73a501b94a64e14a738500194a64d1974a64e0174a64d12ea744f10ea744f12ca744f0c8a744f0014a6450014a6470014a64b1fd2a64e1db2a64e12a79a5012a75a5001b2a64d1f92a64e1d92a64e1b92a64e12a7585012a698500192a64d12a756500172a64d1f52a64e1d52a64e1b52a64e1952a64e12a7345012a69450 else 0x10c6b25010c692500010c64b0010c64c01eec64d01cec64d01aec64d018ec64d016ec64d014ec64d130ec64e000ec646000ec648000ec64a000ec64c1fdaa64e172a7a4f16ea7a4f001aa6471fd8a64e1db8a64e01b8a64d172a784f152a784f12aa784f0c8a784f0018a6470018a64c0196a64d0e8a764f1fd4a64e1db4a64e) else (if j < 63 then 0x12c756500172c64d1f52c64e1d52c64e1b52c64e1952c64e12c6b45012c6945010ec724f108c724f0e8c724f0012c6460012c6470012c6480012c6490012c64a0012c64b10c75a5001b0c64d1d90c64e1b90c64e10c758500190c64d1d70c64e1b70c64e1970c64e10c756500170c64d1d50c64e1b50c64e1950c64e10c73450 else (if j < 64 then 0x10e6b45010e6945010e6b25010e692500010e6460010e6480010e64901b8c64d16c6b8500196c64d0016c6460016c6470016c64814c6bc501fb4c64e14c6ba5001b4c64d14c6b8500194c64d0174c64d0014c6450014c6470014c64b1db2c64e12c6ba5012c69a5001b2c64d1b92c64e12c6b85012c698500192c64d1972c64e else 0x1690784f0019064817075a5001b7064d17075850170738500197064d1db5064e15073a50150738500175064d0013064b01dae64d16ce784f168e784f0018e64801b6e64d0196e64d0174e64d01b2e64d0172e64d12e6b4500012e6470012e6490012e64b01f0e64d01d0e64d10e75a5001b0e64d0190e64d10e6b6500170e64d))) else (if j < 67 then (if j < 66 then 0x10d27a4f16927a4f001b264b1db9264e19275a5001b9264d1712784f10d2784f1692784f0e92784f001926470019264a1726ba5001b7264d1726b8500197264d10d2764f1fb5264e1db5264e1526ba5015269a501526b850152698500175264d00152647001526490015264b01db064d16f07a4f19073a5001b9064d0ed0784f else 0xca84c01db864d15387a4f10d87a4f0eb87a4f10d67a4f19675a5010d6784f1fdb464e17347a4f17147a4f16f47a4f10f47a4f10d47a4f0ed47a4f1db9464e1734784f1714784f16f4784f10f4784f10d4784f0ed4784f1694784f1094784f0019464710f4764f10d4764f12b4764f0e94764f001d26471fdb264e17127a4f) else (if j < 68 then 0x12a84b0012a84c1db0a84e10a99a5010a95a5001b0a84d1b90a84e10a958500190a84d1b70a84e1970a84e10a9565010a936500170a84d1b50a84e1950a84e10a9345010a872500eca904f0e6a904f0c6a904f0010a8470010a84b0010a84c01aea84d018ea84d016ea84d130ea84e000ea848000ea84a018ca84d016ca84d else (if j < 69 then 0x1974a84e0174a84d12ea944f10ea944f12aa944f106a944f0e6a944f0014a8470014a84b12a9bc501db2a84e1b92a84e12a958500192a84d12a956500172a84d1f52a84e1d52a84e1b52a84e1952a84e12a9345012a8945012a8745010ea924f10ca924f106a924f0e6a924f0c6a924f0012a8450012a8460012a8470012a848 else 0x1daa84d18ea9a4f18ca9a4f14ca9a4f001aa8471fd8a84e18a93c5001d8a84d1db8a84e18a95a5018a93a5001b8a84d172a984f10ea984f16ca984f0018a8470018a84c01d6a84d16a95a5001b6a84d16a9585016a938500196a84d0eca964f1fd4a84e1db4a84e14a99a5014a93a5001b4a84d1f94a84e1b94a84e14a93850)))) else (if j < 75 then (if j < 72 then (if j < 71 then 0x12c84b0012c84c10c99a5001b0c84d1d90c84e1b90c84e10c958500190c84d1970c84e10c956500170c84d1d50c84e1b50c84e1950c84e10c8745010c8b25010c872500010c8460010c8480010c84b01cec84d01aec84d018ec84d016ec84d130ec84e000ec846000ec848000ec84a000ec84c001ca8471fdaa84e1aa93c50 else 0x16c8460016c8491db4c84e14c8ba5014c8b8500194c84d0174c84d0014c8450014c8470014c8491db2c84e12c8ba5012c87a5001b2c84d1b92c84e12c8b85012c878500192c84d12c956500172c84d1d52c84e1b52c84e1952c84e12c8b45010ec924f106c924f0e6c924f0c6c924f0012c8450012c8470012c8480012c84a) else (if j < 73 then 0x174e84d0014e84501b2e84d0192e84d0172e84d12e8b4500012e84b01d0e84d01b0e84d0190e84d10e8b6500170e84d10e8b45010e8d25010e8b25010e872500010e8461ac8bc5001dac84d170c9a4f18ec9a4f18c8bc5001d8c84d18c8ba5001b8c84d170c984f0018c84801d6c84d16c8ba5001b6c84d16c8b8500196c84d else (if j < 74 then 0x170958501708b8500197084d0e70964f1508bc501db5084e15093a501508ba50150938501508d8501508b8500175084d0013084b01dae84d01f8e84d01d8e84d18e93a5001b8e84d166e984f0018e84c16e8ba5001b6e84d16e9585016e8b8500196e84d0016e84a0016e84b0016e84c14e93c5014e93a5014e9385014e8b850 else 0x1472984f1072984f1728ba5001b7284d1728b8500197284d10f2964f1072964f001728471db5284e1528ba501b95284e1528b850152878500175284d00152845001528470015284b1b093c5001db084d16f09a4f18d09a4f01d9084d19093a501908ba5001b9084d14d0984f0eb0984f0e70984f17095a501708ba5001b7084d))) else (if j < 77 then (if j < 76 then 0x12d49a4f10d49a4f0ed49a4f1db9484e1948ba501734984f1714984f16f4984f10f4984f12d4984f10d4984f0ed4984f0eb4984f12f4964f10f4964f10d4964f12b4964f0e74964f08729c4f1fdb284e1b28bc5017129a4f15129a4f18f29a4f001b2845001b28491db9284e1928ba5001b9284d1712984f10f2984f10d2984f else 0x16eb38500196ea4d0016ea4814eb3a5014eb38500174ea4d0014ea4910eab25010ea92500018ca480018ca4c0016ca480012ca4c0010ca4c130eca4e01fb884d1fdb884e15389a4f10d89a4f0eb89a4f1b68bc5001db684d10d69a4f01f9684d10d6984f1fdb484e1b493c5017349a4f17149a4f16f49a4f10f49a4f16d49a4f) else (if j < 78 then 0x170b5a50170b3a5001b70a4d170b5850170b385001970a4d0e90b64f00170a4800170a49150b3c501db50a4e150b9a50150b3a501b950a4e150b385001750a4d00150a4900130a4b1aeb3c5001daea4d188eba4f168eba4f0c8eba4f186eba4f18eb3c5001d8ea4d01b8ea4d16ceb84f168eb84f166eb84f01d6ea4d01b6ea4d else (if j < 79 then 0x1fb52a4e1db52a4e152b9a50152a9a50152a7a501f952a4e1d952a4e1b952a4e152ab850152a9850152a785001752a4d00152a4500152a4700152a491b0b9c501b0b5c501b0b3c5018d0ba4f16d0ba4f1890ba4f1690ba4f1870ba4f1670ba4f190bbc50190b3c501db90a4e190b5a50190b3a5001b90a4d1690b84f1670b84f else 0x1712ba4f16f2ba4f14f2ba4f1672ba4f001b2a45001b2a47001b2a491fd92a4e192bbc501fb92a4e1db92a4e192a9a50192a7a5001b92a4d16f2b84f1692b84f1092b84f1672b84f00192a4700192a4900192a4c1db72a4e172b9a5001b72a4d1b972a4e01972a4d00172a4500172a4700172a491fd52a4e152bbc50152a9c50))))))) else (if j < 120 then (if j < 100 then (if j < 90 then (if j < 85 then (if j < 82 then (if j < 81 then 0x1674ba4f0a74ba4f001b4a47001b4a491fd94a4e194bbc501db94a4e194b3a5016f4b84f12d4b84f10d4b84f0ed4b84f1694b84f1094b84f0e94b84f1674b84f00194a4600194a4700194a491db74a4e1f974a4e1d974a4e1b974a4e12d4b64f10d4b64f1294b64f1094b64f0c94b64f0874b64f1fdb2a4e1b2a9c501b2a7c50 else 0x10ed9a5010ed385010ecb45010ec745010ecb25010ec925010ec72500010ec450010ec47001d8a471fdb8a4e01db8a4d10d8ba4f0ed8ba4f0e98ba4f001b8a451096ba4f0e96ba4f1db96a4e10d6b84f1096b84f001d4a471fdb4a4e1b4b3c501b4a9c5001db4a4d1714ba4f12d4ba4f10d4ba4f1694ba4f1094ba4f0e94ba4f) else (if j < 83 then 0x170c7a5001b70c4d01970c4d0e90d64f150c9c50150c7c50150cba50150c9a50150c7a50150d3850150cb850150c9850150c785001750c4d00150c4500130c4b01daec4d168eda4f001aec4a01d8ec4d01b8ec4d166ed84f0018ec480018ec4a01d6ec4d01b6ec4d0196ec4d0016ec480016ec4a0174ec4d0014ec4c0012ec45 else (if j < 84 then 0x1972c4d10f2d64f1092d64f0e92d64f1072d64f0872d64f00172c4600172c4800172c4a152cbc50152cba50152c9a50152c7a50152cb850152c9850152c785001752c4d00152c451b0d3c5001db0c4d1890da4f1870da4f1670da4f190c7c5001d90c4d190c9a50190c7a5001b90c4d1670d84f00190c4a00190c4c170c9a50 else 0x10f4d84f1694d84f1094d84f1674d84f10f4d64f1094d64f0e94d64f1074d64f0e74d64f0874d64f00174c461b2cbc501b2c9c501b2c7c5001db2c4d1712da4f18f2da4f16f2da4f1892da4f1692da4f1872da4f1672da4f192cba50192c9a5016f2d84f1692d84f1092d84f1672d84f1072d84f172cba5001b72c4d172cb850))) else (if j < 87 then (if j < 86 then 0x1690f84f1670f84f00190e4800190e4a01d70e4d01b70e4d01970e4d00170e4600170e4800170e4a01750e4d00130e4b01fdac4d01db8c4d10f8da4f1098da4f0e98da4f01fd6c4d01db6c4d18f6da4f01f96c4d01b96c4d1b4cbc501714da4f16f4da4f10f4da4f1694da4f1094da4f1674da4f194c7c50194cba5016f4d84f else 0x175304d0015304601db8e4d01fd6e4d01fb6e4d01db6e4d01f96e4d01d96e4d01b96e4d1094f84f01db2e4d1892fa4f1692fa4f1872fa4f1672fa4f1072fa4f1692f84f1092f84f0e92f84f1672f84f00192e4a01b72e4d01972e4d1072f64f01752e4d01db0e4d1890fa4f1670fa4f01f90e4d01d90e4d01b90e4d14d0f84f) else (if j < 88 then 0x1b52461db9524e1952ba5016f5384f0eb5384f1695384f1095384f0e95384f1675384f0019524910d5364f10b5364f0eb5364f1095364f0e95364f0c95364f0a95364f1075364f0e75364f0c75364f0017524818d71a4f0e771a4f0ed7184f0e77184f16951a4f16751a4f16d5184f1695184f0e95184f0e75184f0017304b else (if j < 89 then 0x16ca86d000ca86c1fdb944e001b94491fdb744e1db9744e1974ba50001974491fdb924e10d93a4f10b93a4f16993a4f0e993a4f0a993a4f1b72bc5010b73a4f10773a4f1972ba501097384f0e97384f0a97384f1077384f1fdb524e1b539c501b52bc5017153a4f16f53a4f10b53a4f18953a4f16953a4f18753a4f16753a4f else 0x12a8650012a8660012a8670012a8680012a86a0012a86b0012a86c10a95c7010a95a7010a93a7010a9587010a938700190a86d1b70a86e10a9567010a936700170a86d1b50a86e1950a86e10a934700eca906f0010a8670010a8680010a86a0010a86c01aea86d018ea86d016ea86d130ea86e000ea86c01aca86d018ca86d)))) else (if j < 95 then (if j < 92 then (if j < 91 then 0x1b94a86e14a938700174a86d12ea946f10ea946f12ca946f10ca946f0014a8650014a8670014a86b12a93e701fd2a86e12a99c701fb2a86e1db2a86e12a95a7001b2a86d1d92a86e1b92a86e12a958700192a86d12a956700172a86d1f52a86e1d52a86e1b52a86e1952a86e12a9347012a8b47012a8947010ea926f10ca926f else 0x18ca9a6f14ca9a6f001aa8671fd8a86e18a93c7001d8a86d1fb8a86e18a95a7018a93a7001b8a86d172a986f152a986f170a986f14ea986f12ca986f0018a8670018a86b16a95c7001d6a86d16a95a7016a93a7001b6a86d16a9587016a938700196a86d10ca966f1fd4a86e1db4a86e14a93a7001b4a86d1f94a86e1d94a86e) else (if j < 93 then 0x1b90c86e10c958700190c86d1d70c86e1b70c86e1970c86e10c956700170c86d1d50c86e1b50c86e1950c86e10c8b2700010c8680010c8690010c86b0010c86c01eec86d01cec86d01aec86d018ec86d016ec86d130ec86e000ec868000ec86a000ec86c1b8a9e6f1fdaa86e1aa95c701aa93c7001daa86d172a9a6f16ea9a6f else (if j < 94 then 0x174c86d12ac946f0014c8650014c8670014c8680014c86b1db2c86e12c95a7012c8ba7001b2c86d1d92c86e12c9587012c8b8700192c86d1b72c86e12c956700172c86d1f52c86e1d52c86e1b52c86e1952c86e12c9347012c8b47010ec926f0012c8650012c8660012c8670012c8680012c86c10c99a7001b0c86d1d90c86e else 0x1f0e86d01d0e86d01b0e86d0190e86d0170e86d10e8b47010e8d27010e8b2700010e8660010e8680010e86b1ac8bc7018ec9a6f18c8bc7018c8ba7001b8c86d16ec986f10ec986f0018c8670018c86801d6c86d16c8ba7001b6c86d16c9587016c8b8700196c86d0016c86714c8bc7014c8ba7001b4c86d14c8b8700194c86d))) else (if j < 97 then (if j < 96 then 0x1708b8700197086d001708681508bc7015093a701508ba70150938701508d8701508b8700175086d0013086b01dae86d01d8e86d18e93a7001b8e86d16ce986f0018e86801b6e86d16e9587016e8b8700196e86d0016e86814e93c7014e93a7014e8ba7014e938700174e86d12e95a7012e8b6700172e86d12e8b4700012e869 else 0x16f2986f10d2986f001928651728ba7001b7286d1728b8700197286d10b2966f1528bc701db5286e1528ba701b95286e1528b8700175286d001528670015286b1b093c7001db086d18d09a6f1908bc7001d9086d1908ba7001b9086d16f0986f16d0986f0ed0986f01d7086d17095a7017093a701708ba7001b7086d17095870) else (if j < 98 then 0xed49a6f0eb49a6f1fb9486e1db9486e1714986f16f4986f10f4986f16d4986f10d4986f0ed4986f12b4986f0eb4986f1db7486e10f4966f12d4966f10d4966f12b4966f1fdb286e1b293c701b28bc7001db286d17129a6f18f29a6f14f29a6f10f29a6f10d29a6f10b29a6f001b2867001b28691db9286e01b9286d1712986f else (if j < 99 then 0x14eb3a7014eb38700174ea6d0014ea6b0012ea6510ead27010eab2700018ca680a8cb66f0016ca680012ca650012ca6c130eca6e000eca6517389a6f10d89a6f0eb89a6f01db686d10d69a6f01b9686d10d6986f01fb486d1fdb486e1b493c7017349a6f17149a6f18f49a6f16f49a6f10f49a6f16d49a6f12d49a6f10d49a6f else 0x1fd50a6e150b3c701db50a6e150b9a70150b3a70150b387001750a6d0ed0b46f0a90b46f00150a6900150a6b00130a6b1aeb3c7001daea6d188eba6f18eb3c7001d8ea6d18eb3a7018eb1a7001b8ea6d16eeb86f16ceb86f168eb86f0018ea6816eb3a7001b6ea6d0196ea6d0c8eb66f0016ea680016ea6c14eb3e7014eb3c70))))) else (if j < 110 then (if j < 105 then (if j < 102 then (if j < 101 then 0x152a6700152a691b0b9c701b0b5c701b0b3c7001db0a6d16f0ba6f18d0ba6f16d0ba6f1890ba6f1690ba6f001b0a6a190bbc701db90a6e190b5a70190b3a7001b90a6d16d0b86f0ed0b86f1690b86f00190a6700190a6800190a6c170b5c70170b5a70170b3a70170a9a7001b70a6d170b5870170b387001970a6d150b3e70 else 0x172b5c701fb72a6e1db72a6e01b72a6d1b972a6e01972a6d10f2b66f0e92b66f00172a6700172a69152bde70152bbe70152b9e70152b5e70152a9e701fd52a6e152bbc70152b9c70152b5c70152a9c701fb52a6e1db52a6e152b9a70152b5a70152a9a701f952a6e1d952a6e1b952a6e152ab870152a987001752a6d00152a65) else (if j < 103 then 0x1d2a671fdb2a6e1b2bbc701b2b9c701b2a9c7001db2a6d18f2ba6f10d2ba6f1892ba6f1092ba6f001b2a67001b2a69001b2a6c1fd92a6e192bbc70192b9c7001d92a6d1fb92a6e1db92a6e192b5a7001b92a6d1712b86f16f2b86f10d2b86f1692b86f1092b86f00192a6500192a6700192a6900192a6a00192a6c172bbc70 else (if j < 104 then 0x1714ba6f16d4ba6f12d4ba6f10d4ba6f1694ba6f0e94ba6f001b4a65001b4a67001b4a6c1fd94a6e194bbc701fb94a6e1db94a6e194b3a701714b86f16d4b86f12d4b86f10d4b86f0ed4b86f1694b86f1094b86f0e94b86f00194a6500194a691db74a6e1b974a6e12d4b66f10d4b66f0ed4b66f1294b66f1094b66f0c94b66f else 0x10ecb27010ec92700010ec651dabde701daa9e70001daa67001d8a671b8b3e701fdb8a6e1b8a9c7001db8a6d16f8ba6f16d8ba6f10d8ba6f0ed8ba6f1698ba6f0e98ba6f001b8a65001b8a6910d6ba6f1096ba6f0e96ba6f01d96a6d1db96a6e10d6b86f1096b86f001d4a671b4bde701fdb4a6e1b4b3c701b4a9c701914ba6f))) else (if j < 107 then (if j < 106 then 0x1750c6d00150c6500150c6700130c6b001eec68001cec6801daec6d001aec68001aec6a01d8ec6d18ed5a7018ed3a7001b8ec6d0018ec680018ec6a01f6ec6d01d6ec6d16ed3a7001b6ec6d16ed58700196ec6d0016ec660016ec680016ec6a14ed38700174ec6d0014ec650012ec6510ed3a7010ed347010ecb47010ecd270 else 0x152c9a70152cb870152c987001752c6d00152c6500152c6700152c6b1b0cbc7001db0c6d18f0da6f1890da6f1690da6f01d90c6d190cba7001b90c6d16f0d86f1690d86f00190c68170cba7001b70c6d170cb87001970c6d0e90d66f00170c6600170c6800170c6c150cbc70150cba70150c9a70150d3870150cb870150c9870) else (if j < 108 then 0x1712da6f18f2da6f16f2da6f10f2da6f1892da6f1692da6f1092da6f001b2c6801d92c6d192cba7001b92c6d1712d86f16f2d86f10f2d86f1692d86f1092d86f00192c6500192c68172cba7001b72c6d172cb87001972c6d10f2d66f1092d66f0e92d66f00172c66152cbe70152c9e70152d5c70152cbc70152c9c70152cba70 else (if j < 109 then 0x1db6c6d01f96c6d196cbc7001d96c6d01b96c6d1914dc6f1b4cbc701734da6f16f4da6f10f4da6f1894da6f1694da6f1094da6f0e94da6f001b4c67194cba701734d86f1714d86f16f4d86f10f4d86f1694d86f1094d86f0e94d86f00194c6510f4d66f1094d66f0e94d66f00174c6600174c681b2cbc7001db2c6d1912da6f else 0x1752e6d01fd0e6d01db0e6d1890fa6f1690fa6f001b0e6801f90e6d01d90e6d01b90e6d1710f86f1690f86f00190e6800190e6a01d70e6d01b70e6d01970e6d12d0f66f00170e6800170e6a01750e6d01fdac6d01fd8c6d1538da6f1718da6f1518da6f16f8da6f10f8da6f1098da6f0e98da6f01fd6c6d01fb6c6d1b6d3c70)))) else (if j < 115 then (if j < 112 then (if j < 111 then 0x1930660175306d0015306601fdae6d01fd8e6d01db8e6d01fd6e6d01fb6e6d01db6e6d1896fa6f01f96e6d01d96e6d01b96e6d00196e6800196e6c1694fa6f01b94e6d1094f66f1892fa6f1692fa6f1692f86f1092f86f00192e6700192e6800192e6c01b72e6d01972e6d1092f66f0e92f66f00172e6600172e6800172e6b else 0x175266001752681db13e7001fdb06d001db0671d913e701b913e7001fb906d1b913c7001db906d01db706d0c971a6f01b9706d0e97186f00197065001970671d513e701b513e701b513c7001db506d16951a6f001b506919513e7019513c7019513a7016d5186f1695186f0e95186f001950690019506a0c95166f0017506a) else (if j < 113 then 0x16f53a6f16b53a6f18953a6f16953a6f0e953a6f001b5266001b5269001b526b001b526c1952be701952bc701fb9526e1db9526e1952ba701715386f16f5386f10f5386f10b5386f0eb5386f1695386f1095386f0e95386f0c95386f0019526910f5366f0ed5366f10b5366f0eb5366f1095366f0e95366f0c95366f0a95366f else (if j < 114 then 0x1974ba70001974691db35e701db2be701d92be701b935e701b92be701fdb926e1b92bc7010b93a6f0eb93a6f16993a6f0e993a6f0a993a6f1b72bc7010f73a6f10b73a6f0c973a6f0a973a6f1db9726e1972ba7010b7386f1097386f0e97386f0a97386f001f52671d52be701b153c6f1b52be701fdb526e1b52bc7019153a6f else 0x12bb7e6f1db75e7001fdb66d01fd966d01fb966d1b975c7001db966d001b966a1db59e701db53e701db4be701db49e7001fdb46d18fb5c6f16db5c6f1d95be701d94be701b95de701b94be701fdb946e1b953c701b94bc701b949c70001b9469001b946a1fdb746e1b759c701b74bc701975bc701fb9746e1db9746e19753a70))) else (if j < 117 then (if j < 116 then 0x1750a8d00150a8500130a8b1aeb3c9001daea8d001aea8818eb3c9001d8ea8d18eb3a9001b8ea8d16ceb88f0018ea880018ea8a16eb3a9001b6ea8d0196ea8d0016ea8814eb3c9014eb3a9014eb38900174ea8d10eab2900196ca8d0016ca880012ca850012ca8c0010ca8c000eca851db95e701db93e701db8be7001fdb86d else 0x152a8500152a8700152a8900152a8b1b0b3e901b0b9c901b0b5c901b0b3c9001db0a8d18d0ba8f16d0ba8f0ed0ba8f190bbc901db90a8e190b5a90190b3a9001b90a8d16f0b88f14f0b88f16d0b88f170b5a9001b70a8d170b5890170b389001970a8d00170a86150b3e90150b3c901db50a8e150b3a901f950a8e150b3890) else (if j < 118 then 0x10d2b88f00192a8700192a8900192a8b172b9c901fb72a8e1db72a8e01b72a8d1d972a8e172b5890172ab89001972a8d00172a87152bde90152bbe90152b9e90152b5e901fd52a8e152bbc90152b9c90152b5c901fb52a8e1db52a8e152b9a90152b5a90152aba901f952a8e1d952a8e1b952a8e152b5890152ab89001752a8d else (if j < 119 then 0x12d4b68f10d4b68f00174a86001f2a87001d2a871b2bbe901fdb2a8e1b2bbc901b2b9c901b2b5c901b2abc9001db2a8d1912ba8f1712ba8f18f2ba8f16f2ba8f10d2ba8f001b2a87001b2a8b192b9e901fd92a8e192bbc90192b9c901fb92a8e1db92a8e192b9a90192b5a90192aba9001b92a8d1712b88f1512b88f16f2b88f else 0x1d4a871b4bde901fdb4a8e1b4b3c9001db4a8d1914ba8f1714ba8f18f4ba8f16f4ba8f18d4ba8f16d4ba8f12d4ba8f10d4ba8f0ed4ba8f1fd94a8e194bbc9001d94a8d1fb94a8e1db94a8e194b5a90194b3a901714b88f16f4b88f16d4b88f12d4b88f10d4b88f0ed4b88f00194a8700194a891db74a8e1d974a8e1b974a8e)))))) else (if j < 140 then (if j < 130 then (if j < 125 then (if j < 122 then (if j < 121 then 0x16ec880016ec8a0174ec8d0012ec8510ed5a9010ed3a9010ed589010ed389010ed349010ecb49010ecd29010ecb2900010ec870010ec890010ec8b191abc8f171abc8f001daa871538bc8f001d8a871fdb8a8e01db8a8d1538ba8f16f8ba8f16d8ba8f10d8ba8f0ed8ba8f001b8a871fdb6a8e01db6a8d18f6ba8f10d6b88f else 0x170dbc90170cbc9001d70c8d170d5a90170cba9001b70c8d170cb89001970c8d00170c8600170c8700170c8800170c8c150cbc90150d3a90150cba90150cb89001750c8d00150c8500130c8b01fcec8d01faec8d01daec8d001aec8801d8ec8d01b8ec8d0018ec860018ec880018ec8a01d6ec8d01b6ec8d0196ec8d0016ec86) else (if j < 123 then 0x10f2d88f00192c85172cba90172cb89001972c8d10f2d68f00172c8a00172c8c152d5e90152cbe90152cbc90152d9a90152cba90152cb89001752c8d00152c8500152c8700152c8901fb0c8d1b0d5c901b0cbc9001db0c8d001b0c88190cbc9001d90c8d1db90c8e190cba9001b90c8d1710d88f16f0d88f00190c8800190c8c else (if j < 124 then 0x1d4cbe901b34dc8f1914dc8f1b4cbc9001db4c8d1734da8f1914da8f1714da8f18f4da8f16f4da8f10f4da8f194cba901734d88f1714d88f16f4d88f10f4d88f00194c8900194c8c174cb89010f4d68f00174c861b2cbc9001db2c8d1912da8f1712da8f18f2da8f16f2da8f001b2c87192d5a90192cba9001b92c8d16f2d88f else 0x1b0e8a01f90e8d01d90e8d01b90e8d00190e8800190e8a00190e8b01f70e8d01d70e8d01b70e8d01970e8d00170e8600170e8800170e8a01750e8d01fdac8d01fd8c8d01db8c8d1738da8f1718da8f10f8da8f001b8c8701fd6c8d01fb6c8d01db6c8d1916da8f10f6da8f01f96c8d01d96c8d01b96c8d00196c8600196c88))) else (if j < 127 then (if j < 126 then 0x1fd8e8d1b78fc8f1b8f3e9001fb8e8d1fdb8e8e01db8e8d001b8e8a01fd6e8d01fb6e8d01db6e8d001b6e86001b6e87001b6e8801f96e8d01d96e8d196f3a9001b96e8d00196e8600196e88001b4e8b1714f88f001f2e8700192e8a01b72e8d01972e8d00172e8a01752e8d01fd0e8d001d0e8801fb0e8d01db0e8d001b0e88 else 0xed7188f001970881d513e901af51c8f16f51c8f001d50871b513e901b513c9001db508d16f51a8f18d51a8f16d51a8f0ed51a8f001b5087001b508919513e9019513c9019513a9016f5188f16d5188f0ed5188f00195087001950890019508a001750860017508a0017308b0175308d001530861daf3e9001fdae8d1d8f3e90) else (if j < 128 then 0x10b5368f0eb5368f00175286001752880017528a1db13e9001fdb08d18fb1c8f16fb1c8f1d913e9001fd908d1af91c8f16f91c8f1b913e9001fb908d1b913c9001db908d16f91a8f16d91a8f0ed91a8f001b9089001b908a1af71c8f01db708d18f71a8f0ed71a8f001b7089001b708a19713a901970da901970ba9001b9708d else (if j < 129 then 0x10f7388f10b7388f001f52871d52be901b153c8f17153c8f001d5287001d52891b52be901fdb528e1b52bc9019153a8f17153a8f18f53a8f16f53a8f18d53a8f16d53a8f10b53a8f001b5287001b5289001b528b1952be901952bc901952ba901715388f16f5388f10f5388f0eb5388f001952870019528910f5368f0ed5368f else 0x10d95a8f001b9489001b948a1fdb748e1b759c901b74bc901975bc901db9748e19753a901974ba90001fd2871db35e901db2be90191b3c8f171b3c8f001db2871d92be901b193c8f17193c8f15193c8f1b92be901fdb928e1b92bc9015193a8f14f93a8f10d93a8f14b93a8f0eb93a8f001b9285001b92891b72bc901972ba90)))) else (if j < 135 then (if j < 132 then (if j < 131 then 0x10ecd2b00010eca70010eca91db95e901db93e901db8be9001fdb88d001db8871db75e9001fdb68d01fd968d01fb968d1b975c9001db968d001b9685001b968a1db59e901db53e901db4be9001fdb48d18fb5c8f16fb5c8f001db4891d95be901b195c8f1b95de901b953e901fdb948e1b953c901b94bc9001db948d16d95a8f else 0x1db0ecae10ed9ab010ed5ab010ed3ab01f90ecae1d90ecae1b90ecae10ed78b010ed58b010ed38b010ecd8b01f70ecae1b70ecae1970ecae10ed56b010ed36b010ed16b010ecd6b01d50ecae1b50ecae1950ecae10ed34b010ed14b010ecf4b010ecd4b01f30ecae1d30ecae1b30ecae1930ecae1730ecae10ed12b010ecf2b0) else (if j < 133 then 0x1d96ecae1b96ecae16ed58b016ed38b00016eca90016ecab14ed3cb01db4ecae14ed9ab014ed3ab01b94ecae14ed38b01974ecae0014ecab12ed3cb01db2ecae12ed5ab012ed3ab01b92ecae12ed58b012ed38b01b72ecae1972ecae12ed56b01f52ecae1d52ecae1b52ecae1952ecae12ed34b010eddeb010edbcb010ed3cb0 else (if j < 134 then 0x170ca700170ca900170cab150d3eb0150d3cb01db50cae150d9ab0150d3ab01b950cae150d38b000150ca700150cab1fdaecae1aed9cb01aed5cb018eddeb01fd8ecae18edbcb018ed3cb01fb8ecae1db8ecae18ed5ab018ed3ab018ed1ab00018ecab16edbcb016ed9cb01db6ecae16ed9ab016ed5ab016ed3ab01f96ecae else 0x1f952cae1d952cae1b952cae152d38b0152cd8b000152ca700152ca900152cab1fdb0cae1b0d9cb01b0d5cb01b0d3cb0190dbeb0190dbcb01fb90cae1db90cae190d5ab0190d3ab000190ca900190cab170ddeb0170dbcb0170d9cb0170d5cb01db70cae170d9ab0170d5ab0170d3ab01d970cae1b970cae170d58b0170d38b0))) else (if j < 137 then (if j < 136 then 0x174d5ab01b974cae1fdb2cae1b2d9cb0192dbeb01fd92cae192dbcb01fb92cae1db92cae192d5ab000192ca700192cab172dbcb01db72cae172d9ab0172d5ab01d972cae1b972cae172d58b000172ca7152ddeb0152dbeb0152d9eb0152d5eb01fd52cae152dbcb0152d9cb01fb52cae1db52cae152d9ab0152d5ab0152d3ab0 else 0x196ea71fdb4eae001b4ea7001b4eab00192eab00152eab00190eab00170eab1b8d3eb01fdb8cae1b8d5cb01b8d3cb01d6dbeb01b6ddeb01fdb6cae1b6d3cb0196ddeb01fd96cae196dbcb01db96cae196d3ab0196d1ab01b4ddeb01fdb4cae1b4d9cb0194dbeb01fd94cae194dbcb01db94cae00194cab174dbcb01db74cae) else (if j < 138 then 0x1b50ab19513eb019513cb019513ab001b950ad16f518af16d518af0ed518af001950a7001950a9001950ab0ed516af001750a8001750aa001750ac001530a6001530ab1daf3eb01b8f3eb01fdb8eae1b8f3cb0001b8ea5001b8ea7001b8eab001d6ea71b6f5cb01b6f3cb0001b6ea5196f3cb0196f5ab0196f3ab000196ea5 else (if j < 139 then 0x18d71aaf0ed71aaf001b70a6001b70a81971deb019713ab001b970ad12f718af10f718af0ed718af001970a6001970a8001970a9001f50a71d513eb01af51caf001d50a7001d50ac1b513eb001fb50ad1b513cb018f51aaf16f51aaf14f51aaf18d51aaf16d51aaf0ed51aaf001b50a5001b50a7001b50a8001b50a9001b50aa else 0x1db13eb01b7b1caf18fb1caf16fb1caf18db1caf16db1caf0edb1caf001db0a6001db0a7001db0a81d913eb017591caf1af91caf16f91caf1ad91caf16d91caf1b913eb01b913cb016f91aaf16d91aaf14d91aaf0ed91aaf001b90a5001b90a8001b90a91d713eb01af71caf001d70a6001d70a81b71deb01b713cb018f71aaf))))) else (if j < 150 then (if j < 145 then (if j < 142 then (if j < 141 then 0x19153aaf17153aaf18f53aaf16f53aaf18d53aaf16d53aaf10d53aaf0ed53aaf001b52a7001b52a8001b52a9001b52aa001b52ab001b52ac1fd952ae1953bcb01fb952ae1db952ae171538af16f538af16d538af10d538af0ed538af001952a6001952a7001952a9001952ab10f536af10d536af0ed536af001752a6001752a8 else 0x1fdb92ae17193aaf15193aaf16f93aaf14f93aaf10f93aaf16d93aaf0ed93aaf001b92a5001b92a7001b92a9001b92aa001b92ab1fdb72ae19173aaf18f73aaf0ed73aaf001b72a6001b72a90ed738af001972a7001972a91af53eaf001f52a71af53caf001d52a7001d52a91b53deb01fdb52ae1b539cb019753aaf19553aaf) else (if j < 143 then 0x19753ab0001974a5001974a7001974a9001974ab1b7d3eaf1b5d3eaf16fd3eaf001fd2a7001fb2a71db3deb01db39eb01db35eb0197b3caf195b3caf18fb3caf16fb3caf18db3caf16db3caf0edb3caf001db2a5001db2a7001db2a8001f92a71b193caf15193caf1af93caf1ad93caf0ed93caf001d92a5001d92a71b93deb0 else (if j < 144 then 0x16f95caf16d95caf001d94a8001d94a9001d94aa1b95deb01fdb94ae1b959cb01b955cb01b953cb001db94ad16f95aaf16d95aaf12d95aaf0ed95aaf001b94a6001b94a7001b94a8001b94a9001b94aa001b94ab001d74a91b75deb01fdb74ae1b759cb0001b74a7001b74a91975deb01fd974ae1975bcb01fb974ae1db974ae else 0xedb9caf001db8a7001db8a91d9b7eaf1cfb7eaf1db75eb01db73eb001fdb6ad18fb7caf1db97eaf1af97caf1b975cb001db96ad001fd4a71d7b5eaf001fb4a71db5beb01db59eb01db53eb001fdb4ad197b5caf171b5caf18fb5caf16fb5caf16db5caf0edb5caf001db4a7001db4a9001f94a71d95beb01b795caf1af95caf))) else (if j < 147 then (if j < 146 then 0x196eca00196ecb00196ecc01db4ecd10f4f6cf00174ec600174eca00174ecc00192ec900172ec900172ecb00152ec700152ecb001b0ecb1fb90ece00190ec900190ecb00170ec900170ecb00150ec900130ec700130ec9197dbeaf175dbeaf0eddbeaf1b7d9eaf001fd8a71d7b9eaf0edb9eaf001fb8a71db95eb01db93eb0 else 0x1970c7001970c8001970c916f51acf001b50c7001b50c9001b50cb16f518cf001950c7001950c9001750ca001930c6001930cb001730cb001530c601fdaecd01fd8ecd01fb8ecd01db8ecd01fd6ecd01fb6ecd01db6ecd001b6ec9001b6eca001b6ecb001b6ecc01f96ecd01d96ecd01b96ecd00196ec500196ec700196ec9) else (if j < 148 then 0x19753acf19153acf17153acf18f53acf16f53acf10f53acf001b52c7001b52c8001b52c9001b52cb171538cf16f538cf10f538cf001952c5001952c7001952c912f536cf10f536cf001752c6001752c8001752ca01fdb0cd001db0c71af91ccf01db90cd001b90c5001b90cb001b70c5001b70ca01d970cd01b970cd001970c5 else (if j < 149 then 0x1974c5001974c9191b3ccf171b3ccf18fb3ccf001db2c7001f92c71b193ccf17193ccf17193acf15193acf16f93acf14f93acf10f93acf001b92c5001b92c9001b92ca001b92cc1b173ccf19173acf10f73acf001b72c910f738cf001972c7001972c91db53ecf001f52c71b153ccf19153ccf17153ccf001d52c701db52cd else 0x1fd96cd01fb96cd01db96cd10f97acf001b96ca001b96cc171d5ecf01fdb4cd197b5ccf191b5ccf171b5ccf18fb5ccf16fb5ccf10fb5ccf1b795ccf15395ccf1b195ccf17195ccf001d94c8001d94c901db94cd15395acf17195acf16f95acf10f95acf001b94c6001b94c8001b94c9001b94ca001b94cb001b74c5001b74c9)))) else (if j < 155 then (if j < 152 then (if j < 151 then 0x1d970ed01b970ed001970e6001970e8001970ea001970eb001970ec1db51eef01fd50ed1b951cef1b751cef01fb50ed01db50ed19751aef001b50ea001b50ec01d950ed01b950ed001950ea001750e6001750e8001750ea001750ec001930eb001730e6001730eb197dbecf1b7d9ecf1d7b9ecf01fdb8cd171b9ccf01fdb6cd else 0x1b953cef1b753cef01db52ed19753aef001b52e6001b52ec001952e6001752e6001752e8001752ec1d9b1eef1d7b1eef01fdb0ed197b1cef001db0e6001db0e801fd90ed1b791cef01fb90ed01db90ed001b90e6001b90e8001b90ea001b90ec01fd70ed001d70e801fb70ed01db70ed001b70e8001b70ea001b70ec01f970ed) else (if j < 153 then 0x1b96ec1b9d5eef1b7d5eef1d9b5eef1d7b5eef01fdb4ed197b5cef001db4e81db95eef1b795eef01fd94ed1b795cef001d94e801fb94ed01db94ed001b94e6001b94ea001b74e5001b74e91b9d3eef1d9b3eef001db2e81db93eef01fd92ed1b793cef001b92e6001b92e801db72ed001b72e8001972e81db53eef1d753eef else (if j < 154 then 0x19753b0f19553b0f001b530801f9530d01d9530d01b9530d0019530801f7530d01d7530d01b7530d0197530d00175308197dbeef1b7d9eef1d7b9eef1db93ef001fdb8ed001db8e81d9b7eef01fdb6ed001db6e6001db6ec01fd96ed001d96ea1b975ef001fb96ed1b971cf001db96ed001b96e5001b96e6001b96e8001b96ea else 0x1db93f0f1d793f0f1b593f0f001f930801fd930d1b793d0f1b593d0f001d930801fb930d01db930d001b93081b973d0f001d730801db730d001b730801f9730d01d9730d01b9730d001973081db53f0f1d953f0f1b953f0f1d753f0f1b753f0f19753f0f01fd530d1b953d0f1b753d0f19753d0f1b553d0f01fb530d01db530d))) else (if j < 158 then (if j < 156 then 0x1f95071d953f1001fd950d1b795d0f001d9506001d95081b953f1001fb950d1b953d1001db950d001b9505001b9506001b9507001b9509001b950a001b950b001b950c001b750c001975050019750c1b9d3f0f1b7d3f0f197d3f0f1d9b3f0f1d7b3f0f001fb30801fdb30d1b9b3d0f1b7b3d0f197b3d0f195b3d0f001db308 else (if j < 157 then 0x1db70c001f9706001f97081d973f1001fd970d001d9707001d97081b973f1001fb970d1b973d1001db970d001b9705001b9706001b9707001b9708001b9709001b970a001b970c1b9d5f0f1b7d5f0f1d9b5f0f1d7b5f0f197b5f0f001fb5081db53f1001fdb50d197b5d0f001db507001db508001db50b1db95f0f1d795f0f else 0x1db526001db527001db52b001f95271d95bf30001d95291b95df301fdb952e001b9525001b9526001b9529001b952b001b952c001b752c0019752c197dbf0f1b7d9f0f001fd906001fd9081d7b9f0f001fb907001fb9081db93f1001fdb90d001db905001db907001db9081db73f1001fdb70d001db707001db708001db70b)) else (if j < 159 then 0x1db949001db94b001fd747001fb7471db79f50001db7471d97bf50001d97471b97df501fdb974e1b97bd50001b9747001fdb27001fb9291db95f30001db925001db927001db9291db79f301db75f30001db727001db72b1d975f30001d972b1b975f301b975d30001b9726001b9727001b9729001b972b001fb5271db59f30 else (if j < 160 then 0x71000000510000003100000011001fdb85001fdb87001fdb88001fdb89001fdb68001fd968001fb967001fb96801fdb96d001db965001db967001db968197dbf4f001fdb47001fdb48001fdb491b7d9f4f001fd947001fd9481d7b9f4f001fb947001fb9481db9df5001fdb94d001db945001db946001db947001db948 else 0xb100000091))))))))

private def learned0 : Array (Nat × Nat) := #[
  (0x117dbaad8, 0x11841c8c896f9af1e446e73a8eccd9f38339b74022928001bcffc779ff0a73fd),
  (0x46171eafd13b865a0b38a39451ba0d00a011, 0x23038d0a2f8c0b0554778a88e61a52cb0f250558e7aa4bccf3ef89e7d80acfac330ba01714d03a7050d9e2a310a54133760d106008a8021bcffc779ff0a73fd),
  (0x230b8f57e89ca394106805404803, 0x11843c8cf3efacaf0c199abc752dd4e50050260071a20c01bcffc779ff0a73fd),
  (0x19328416058003, 0x46041e01809c28c0085c4a91b7402),
  (0x8c2e3d5fa27326884a3acd236374a083d06802408003, 0x46085e58dcc4aa4d05d400b38910903cf52a8bdec9e28019a2b61585602eb050a0a030567d6199abe45af08571799c20313a5a30730d28dba01149400),
  (0x1185c7b745b08ed6923806802402803, 0x2307ad8a2fa233e1e4a0c1fd65a038cebac074a601b3c540806b0c4b4601e808099bb009a0293e82916404436be99036b821f27241a4e251c214ee3fca2533b59e25ab3445dc29d12bd3535aa3f47b4468f0866b8b1e943a3b88c46b08c85a9fb17528a4de6bc1c8ce838943184266266db4e695d9c79912df31e4c4634569ad99c2bf33736a66a68c18c688300a505f1320bc37c8acdba010454012928001bcffc779ff0a73fd),
  (0x46157e89d5e94828eb30a28981f80d004803, 0x460f4b5010a6e14d354e72c3facb483006c70a9c4652690924bc05857a068b38613be01e01310085e74b57c060238cc7df7125fc62bcd81c46b19f0f25521c663c31c747e28d10601320bc10b1501e1991b74022928001bcffc779ff0a73fd),
  (0x1185c7abf44e520c91471b20d004803, 0x23027309e7d809413a33357c571799d2d18398694b2d0244b7970cebac074e0a1b3c54625a30266ec02680a4fa0a47d0150b2022431b1281b5c0ee3fcabb2e559a22ee2cf70f086e21f27241a4e309c380a186dabf3371d1f8a344180dba010454012928001bcffc779ff0a73fd),
  (0x1185c7a27324838a29d407a364669c4068024e7003, 0x1183d2dc29c128085d445a842492f04a3e298f2975765cae2cf7163731426e1775002c079dfc9a79809e4e627d05225ae541604604a09e164040b4c700616520bc33641630eafccdcda99a8ed22c36e804525000779ff0a73fd),
  (0x7c651086005, 0x46059b0382026bc604616511b7402),
  (0x230b8f5ac89cc92cd1a228c6c8cd06802402803, 0x46140b4197680e9c1409003826b420d9e2a313a88a1a0610ace9384062f848850e8f79d4f0c3a5a30730d28779ff0a73fd),
  (0x230c285a864907137598260ea034, 0x1183d2dc29c1280d13445a84251f14c794babb2e57167b8afccdcdba01149400),
  (0x8c2b5113992598514689d407a0d004803, 0x4608291640404fb85c5e19cc2740e269e6025ae55d400b20cbb4185948079eacda99a8ed22c36e804525000779ff0a73fd),
  (0x46171f0a1139375985146889812a7101c803, 0x4602fc37c0fab1a174e851a280f4b70a7040611e91152a0c09d6),
  (0x1185c7a2728c6409bacc28a3444c0fc04002403803, 0x230429a80f4b539cb0e14d35c4940bfacb45519550600d9631121c34101249780b0af61365381a2ce184ef40d991c1c46b042c542928001bcffc779ff0a73fd),
  (0x230a27578648a2820, 0x460ca7184eff09cf704f55db8b2e557e66e6dd008a4a000ef3fe),
  (0x230b8f44e518c82cc28a3444c0fc04002403803, 0x461411269e606d4cd4dba01149400),
  (0x8c2e3d6a2273245196621f41a5146883d06802403803, 0x23025e09288805857a0900fc0d16700c40f18572a0e23404ba0998f0c75768243e80a85901101e0134319d481b318e9a078c4b460d971609ac7c4c82f042c541da4581bcffc779ff0a73fd),
  (0x44e5141e014, 0x1183c54625a306c70504cdd8115004779ff0a73fd),
  (0x230b8f44e648a32cc28a344518340a002403803, 0x4604e6094956279dfc1617f01e0100ccb56080c346165186ad1f1896847280285d00402600702682a0ed051698e021d18841630e115004779ff0a73fd),
  (0x8949b98212e30c04803, 0x8c095e1a28e8162270b20220300e081b50d0585b89905e07cd081bcffc779ff0a73fd),
  (0x46171eafd13ad23686489883401201c02803, 0x1180d65000192d2e363850b89c39f1c198c220c5f0c0ad0179154bf8b72b924b3f566a0601b5c59ee08ce80111362b1b98e136f5132c7b0381f4f700950301108a7601654741a12bc16045892a5326a82e4939b0315920266ec0240102eb47c4a3e286a7b844659e078044c78c218118326e0d630b288604ea94341659681a33bd486553814540a09c24a2820042800d8d8dc01ad59051c2156a9dcabf33736a66a3ac1885282f89905e1da45837c8acdba010454012928001bcffc779ff0a73fd),
  (0x2d844c8e56814406802402803, 0x11839dc315921ece0e04cdd84f8084090040605680381f42ca8e85d68f97f18d114ece1a2930353dc23524403c022634638f78c51811831859443ac1885282f9b740208a8021bcffc779ff0a73fd),
  (0x8c2e3ca414518e8681486a, 0x11846e5395282d33d270660482ad35fd5a486f3ff),
  (0x1185c79ff28a2610d0c512a71004803, 0x8c1e96a02175c29a6ac6e647f5966fb80b47d426149400),
  (0x1185c794518a0bd0a003, 0x8c13e6b4cf490516a3fa2d11800de068af40c227042c5407cd081bcffc779ff0a73fd),
  (0x1185c7ad228a2610d0c512a71004803, 0x230a0d9fcf45),
  (0x20d438868628a10740250a003, 0x8c007e03103c1244486cf1518969a099bb009004902c360345a8115004779ff0a73fd),
  (0x230b8f5a46410f145438868509c40400250a003, 0x11800fc062078248890d9e2a312d241337601200d0345a2e832c9fd9e92d31b941683c0e23404ba0ea724b11249780b50703451d0b202127d942309dfc853ce8ed22c08a8021bcffc779ff0a73fd),
  (0xa290c0780a404803, 0x23078a86c70518968804801c779ff0a73fd),
  (0x8c2e3d6c2265a48e4fc83401201c02803, 0x8c27a4b4c6fd0518abfa310319660312d0813a1003ab95574bec25bd1446183988cf23f99de7eb22c1000810a0121843cc2287900fa0f943419128f8ab3cbac506dc09eac231e1847fc1e03c0989c203343a3f486c1150c726a1235d5aa6763ac1884c82f0ed22c2928001bcffc779ff0a73fd),
  (0x230c5f71e4c43e03401201c02803, 0x11800945951d3dcdea0d148e88cb3cc08c193706b28682cb2d034677a90caa7009cbc65143803c0978a0db2138d94622076139ee1a435c572608aecd49c59828d6ac857a83051c2156a9dca254213220e68dd021b9a019b32f93421148e4d3cfb4112d73d75a2754afccdd1d99b3e70673460c63441806f9159b74022928001bcffc779ff0a73fd),
]
private def learned1 : Array (Nat × Nat) := #[
  (0x222b8e5a67f8c12cc0c81f004803, 0x2306fd3dc0253ed0422ca8e8342579ef24e058116b3c4a8495319ece743b532c753c2ce851a8409921da4581bcffc779ff0a73fd),
  (0x44571cb4cc12cd24e78c638640522d43e02002802402803, 0x1184ca11a738ad72be7ed8c45fb8151973b0605693da25cb3c938b83881ee8210757161a12bc3646482c08b0381f40e1e9c4953108a76c3bdf1e76aaccfa40f9fb17059a2307db7e8e968cbe0b567b804a4f8084758310ed22c36e8041bcffc779ff0a73fd),
  (0x44571cb54a207c06802402803, 0x461118599566f801cced53181844e1241160b12bc3451d0b34245968464939b0315920266ec3fa1a4048021689768bad1f3c0ea07fc1dc353dc1b32cc03c022828d04c08c193706b189d4230b288604ea8bc33536a66a29417c4c82f042c5407cd083b48b0dba010454012928001bcffc779ff0a73fd),
  (0x88ae396a94518a02402803, 0x1183ce44b46818e84607081e6ab90d1b9cc80c03f5ae64a0922243678aa3509e13c9cc312d244925f1804af094956099bb03335782c2bd1f405a0480345809e01a2d17dd966e832c8c88391fd0d27f66961a28e8d78eead12ed164042874618ff83b93eca041599e8eccd9f383389905e0858a83b48b0dba010454012928001bcffc779ff0a73fd),
  (0x88ae396bad53da260a08c412a2d004803, 0x8c1e7263a1191b9cc8fa02d5ae64afbb89d1a7a1bfb34b2f8846b449a02b41b9fc839355c7e81b8e90c72700c04775002c0e23380f3bf23b3367ce0ce0f0cc8769161b74022928001bcffc779ff0a73fd),
  (0x222b8e44cb4cc18cf7544304a034, 0x23067298ea5e35e3c48dce656b992a35275128f94513598fe8693fb34b47666cf9c19c4c82f1b74022928001bcffc779ff0a73fd),
  (0x1115c72d544c838c19ed19e0f44a0b406808404803, 0x8c008e0310781c4778a2f6019d7545149d0ff976ad14280ad06e81b8e9d400b10a0120786641bcffc779ff0a73fd),
  (0x222b8e5aa899071833da3744c14119e3101e9e91680d004803, 0x118011c0620f0388ef145ec033aea88567a94527443a0f07faaf42b3bd89e77f03e85224d09d6a99d83c3322928001bcffc779ff0a73fd),
  (0x88ae396aa0e3067b46e89819e3101e9e91680d004803, 0x8c0efe27aad80f00b13706c751c7488cddd03704ad4e1544a8544fa0a4da99a9b74022928001bcffc779ff0a73fd),
  (0x1115c72d541c60ca29ed1ba33c6203d3d20d004803, 0x23079c98eaf62781768dce6449a143fb34b5ae64ab44bb51a84ea251873fe0ee828d05d400b10a0121780402b0f540f3ba0b342b12d72af9c19c769161b74022928001bcffc779ff0a73fd),
  (0x44571cb54a28c40782d404803, 0x2309a5bfa3105a25da312d30ff83b827420414682080040850090bc02003cee8525000379ff8a73fd),
  (0x88ae39132d330651467baa2180981a023, 0x8c1110310c4049a143fb34b1da458525000779ff0a73fd),
  (0x1115c72d5306b34a294124633c1e0b406808404803, 0x1182d6c8677794527443a0f07fcbb568a1702404575570eb1a17d6a98900c35f449c1270a0d5105b981051d3a863681b8e813a1002001075002c428048379ff8a73fd),
  (0x11862fc4501201c02803, 0x2308f12d739635e0e48dc1ccc827304a09e178682829e244f3bf81f42f27d0522cd0b41da160dafaa1ad5987abeecf356f12080e596440b3c2b4d984a30e7bb3dcf72601ee0933db86ad2018684c50d0942800d8d8d25198fc48343e5078472d335771a8444ba0581900c07a01e47666c6d4cd4736efa110641a20c00f0cc86f9159b74022928001bcffc779ff0a73fd),
  (0x41c2d01a808, 0x11835bc663e92063e3),
  (0x88ae396aad33065144b0c404202011807, 0x2300e983ab9e0246da25bb7c2c5ec98ed4b145f2c8dce64c883910cb585ae64a6bc774135a623509d43a30c828d045e10587a3d12143da7db53c621883f31a93fa1a4fecd2d1d99b0e6ddf7ce0ce2641781e1991b74022928001bcffc779ff0a73fd),
  (0x44571cb556920e4100d404007, 0x2301df850206141ae6363720660fe1e8ddb178682b3c2b50583b9ef2303fe5da7f49a0379ff8a73fd),
  (0x44571d09d6aa0e28a08404007, 0x8c06fe5736d9178298121d314040ab5ce641d5c60503c446da961b3c54bd69518f22e1886206050c9fd9a59ff2325a286681888459a188203001283f40c8eac356900c21e67ce0ce0f0cc8769160454012928001bcffc779ff0a73fd),
  (0x1115c708c0c408404007, 0x2309272cf12e3dd91c7b31a4356951fb1703d078a5e8f11689768502053fe0ee2836b5f00f420a3413023064dc1ac616510bc3352868688343e6129e9ad335736a66a844190688301b74022928001bcffc779ff0a73fd),
  (0x46171eb60a21350c408404007, 0x8c06b28007c1698de9d2d15572496e2cf721389fa232cf5aa772894634bf63217a3c40a040ab2c8851a9220a0dad7c03d082879cc08c193706b185944afccdcda99a9b74022928001bcffc779ff0a73fd),
  (0x8c2e3d6c2d5476b48ff94518802011807, 0x8c17320e874cc786081236d46e5be162f644b760190cba145f3a2836e06218819d1ab3fe0eefecf49058e009905e0786641bcffc779ff0a73fd),
  (0x8c2e3d6c2d75a47fd069e107808c06803, 0x1182e644b77398f0c22180828dcb7c1244499107213d58403103c3678a9af1dd3fe0f00e08e06218aa1d1fa4246ba8eccd84c82f1b74022928001bcffc779ff0a73fd),
  (0x1185c7ad444e4dd0694518c500518960780d40a807, 0x1183561c29c1280f07445e6225ae64c794babb2e57167b8b28d2a1319c9cc33f4183fc2f07f0666ae944f533a83a009ad08675d4990e0857e66e6dd008a4a000ef3fe),
  (0x230b8f5b0b51692ce3fe4dd0694512c0f05a83501008c03803, 0x8c1b7ca0c1fdc29c12ca34a84c672730cfc5e10322306c0a077e4db6b450a1c8d8dc018861a4f8860a3842a2533b5aa870028730ef5e881236b01c5386d4cd46f9159b74022928001bcffc779ff0a73fd),
  (0x1185c7ad85a8b49671ff26e60d0694512c3105a83501008c03803, 0x2301e20502062f5b4e2f0cd8ee1011cc34a596148ae3eddc59d2abaf973220e68dbf84c570217ce031b1b804f8860a3842a2533b5aa3f48741e0ff7ce8a2bd91046e0160db4090e983b43a7ce0ce0f0cc86f9159b74022928001bcffc779ff0a73fd),
  (0x8c2e3cd12ce1680d404007, 0x8c0404730d28ee6d32cb07f504da2e14d84501dfb870fe0a1012a435e46c6e10cc7d25147d4660f804e1eca950651a20c01bcffc779ff0a73fd),
  (0x46188a01c02803, 0x1184e09c26df4263395060fe894ced651a52d51fa39867e8741e1118360bc20b3fdf3a4dbe485010287a3cf1457b2140f10c46a405836d2f5a5463c8b8090e998143b0768742cd0f1056662d34373f9aa44d3500101800941fa0647561ab480610f314343659a22e684228f0866a3934f3f5920b5cf5d689d538d4352658f4228790300f181e38e00e861174ff11d99b1b53351cdbbef9c19cd18318eb06214a0be2641782162a03c3321da45837c8acdba010454012928001bcffc779ff0a73fd),
  (0x2d744e5141a807, 0x460d5d1983f85143785e19b8d106036e8041bcffc779ff0a73fd),
  (0x4615465045a807, 0x461341710692aa08648210b949400),
  (0x8c31116c2d554646c5219b1680d404007, 0x230100114d99208692a8c425c49a0aa908628df4c368f5c2a33119107357a78c8dce606f9159b74022928001bcffc779ff0a73fd),
  (0x11862238e5aab49082a328a46cfd8c406a05004007, 0x460200208688453620d78391906c93621fe8dce4d6ba200a03bf0a1012660f804e1ec8b343f27dc188950f96a9bba2306c26df2436372c515ec8823700b06da8eccd8da99a9b74022928001bcffc779ff0a73fd),
  (0x2d54203181e0b406a05404007, 0x2307b1a581d119d75209ad08501df8508091b1b928350c5031f18ef3fe),
]
private def learned2 : Array (Nat × Nat) := #[
  (0x8c2b656914728a46c5103c0a60dc0380b, 0x230877a38dc633ccb0360818d08458ce32406c2c22f0cd15e9a99043447163d26bc1c88b5e0190db13621fe8dce4d5f99ba3b3363460c63441806f9159b74022928001bcffc779ff0a73fd),
  (0x8c3111132d240260d519452361b8631403f20f01a80803201c05803, 0x2300238388e7018870363700677aa0b895628e10c9623092a13e2a93416fe14ee20d25aa6ed10420d04910f16ceb43d1e7b56db309cbd2623848c883997ae1146e7308d4c9d6ba21940c1306863c2eae90281df8cc1fd25dbc6283840a293a22333a1cdbbe0f0cc86f9159b74022928001bcffc779ff0a73fd),
  (0x8c3111c72d55a48409b9452363101a80804606403803, 0x23094eb863435203fe2f07f0c75cc8ccd5d12de62513d4cea0ad8ceba9044c4cd5cba0506d689c6c63220e64dc1b11b9b6c5b3e94466f2b550f912a2213f43f1668840200e8c05c600a1ce0743a604d1043678aaa11ec18862ca3c6d9658dba1d0784160ee7fcbb8fc7f91f6df96b66706d4cd41e1991b74022928001bcffc779ff0a73fd),
  (0x230c445aa89c9b9451a228cea03c16a0d411807, 0x1184a75c31a1a901ff1783f863ae64666ae896f31289ea6752dc5ab97445b3e94466f209ad08c870428f1b65aa87c310c349f10c20b1876b66706dd008a4a000ef3fe),
  (0x8c289969a372fa2585a807, 0x11850fd5086813ee113f9aa2264178379ff8a73fd),
  (0x4615b2b4d88a7528228c4b03c16a08c03805, 0x8c06226746c0625a12bd3cd3486b8098369c597290cef4575e7a0414b8c76a5a80d5853c6606441c84b5cf0305c046e680e14d35c49039af1e63fa1a03f08595410cbfa21a54287eafccdc4c82f1b74022928001bcffc779ff0a73fd),
  (0x8c2b64c927528a31c4b023, 0x11846c0ce188abd3cd3486b8e2cb955d86318ed4b5406928dcd01c49a0aa830e208618fe8c415f99b89905e36e804525000379ff8a73fd),
  (0x8c2dd5001ff546a44a28d14b40d45f807, 0x23094f2901ff6da5e03335762e9ed144f5487c676aa4d05c41a4b863432086688eccd8dba01149400),
  (0x5a63452d14006a0205f007, 0x460e21551ea87d8f44a26ae87a20b1983f839b77cdba01149400),
  (0x11856c992340345d625a21c33842107, 0x460efa5765ca62affd501a4b8b3cd46e680e24d05fd7abaa8f54579ada513574dba01149400),
  (0x118569a38400648d81451a2968870960780d45f807, 0x230a252a10d051e19e7f2e784b76fb732e031da96264178379ff8a73fd),
  (0x8c3111c72d55a68009b945146258361d40782d41a81501008c03805, 0x46138c8ba654db3551b99b19fcf4654de64e18d0c4b5ccc3e33b51e32c63c30d549a023744d35c688410cd05ea25a581d12196b009ad0862a24990e082159424fd1216b992a3544744a88cc3b4ed3969cb083c74d878c5e8f10675d485020547666ca541944c82f1b74022928001bcffc779ff0a73fd),
  (0x23094518e28883823, 0x23083f2a0349505b7ce24d05c29a6aa830e7f4620525000379ff8a73fd),
  (0x461888e396aad34004dca28960d87501e0b506a1a00402303201c02803, 0x46043801808e2e25581c473940c1319c64c2eae90a26ae8cc11b4a84f8a44a71bf857b6addc8ba7183637021f19d947086552682e20d25c31a1aa10ab51e1540d0c78f75c686cf1518a89e410cd05e1058305a90f47a2b3b76d5383684e5ea3edb6a7a36d0281dfb6cdb926db5a285138091b59b53351cdbbe0f0cc86f9159b74022928001bcffc779ff0a73fd),
  (0x8c2b65b7a3955051ca2a30, 0x118415a2e9c637338687e1cae24691549a00d10602928001bcffc779ff0a73fd),
  (0x1184c998c, 0x4611e9715fd26bc1c95d83a2bf33736e804525000379ff8a73fd),
  (0x8c2e391336f550514521402be21404007, 0x46138c8ba0ad0f8cedb99c30bc20b7123481e8f3d549a0188e1246df2c6451496b829a2ee0d315c0839b77cdba01149400),
  (0x8c3111c72d55a68009b94512c1b0620b506a1a00402303201c02803, 0x1183e89c29a6a8307e7f4434a850fc9fa29a2543e5aa6eea9c1b51183636cf9e26df2428af64ae1bf8823700b06da04874c1da281d2cc240c43e6d4cd41e1991b74022928001bcffc779ff0a73fd),
  (0x2309a3, 0x8c26a6e2c7a55e8459af08957e66e68c18c6f9159b74022928001bcffc779ff0a73fd),
  (0x8c3111c72d5420688a291b06a01c02803, 0x1183ea11c7160da3d75ae88015198c515ec85836d0243a60eaea4677b1a5831c4ac3e4dfc34e1a86a0a0db55421ee7f4954fb6f04226d06d8d9e8350c5031f19983e01387b22cd150ff83d0661af5a288a0a0220610f3134d4002c4ac080c00150fa80601803ce9a2507e8350fc9b53354220c83441804c82f0409920786643b48b0dba010454012928001bcffc779ff0a73fd),
  (0x28a0d004007, 0x8c1a40308798351d581e38e0858a81bcffc779ff0a73fd),
  (0xb64c98c41423f004803, 0x8c1c80958050d542381e77f47666c6dd008a4a000ef3fe),
  (0x2d93686890019328a0d004803, 0x8c0fbe67c3bc66173a38aca05c5c03582782527389f4581786683e80a0356910c2c9f20868842b39ca29379af07226e5948eccd8688301b74022928001bcffc779ff0a73fd),
  (0x230ad9554b4cc92a313045c620340ec02402803, 0x8c1accfecf34a293fabd28d3f8f9467b3984a6729af1e97165caaea1594e72b3a801603cefe3317301808e0fa02830c9f227aae84e36498ef39215a08410d251b9a038934157e66e6dd008a4a000ef3fe),
  (0x22038857a8e1001925242612c034, 0x23094f36d2f03f8f95174f684a6a73732e031de728eccd8dba01149400),
  (0x4615b2b4d00192546514a09171880f41a0760122f802803, 0x8c1e90db4e30fe6a9aa6d458ba6542516f1b99b198f0c346e8b6a42ee0677a9386e3d87dc485135841808cba80164ac028331f600f3bf89e4e75765ca128279c59ed8d6ac8515c34e24690a38432a945a46a13e4d3cc0c03dc096b950d5a40afccdcda99aa950651320bc3b48b06f9159b74022928001bcffc779ff0a73fd),
  (0x45f880dbc9b94518a25404803, 0x23001c430cb548d4b0fecd31539c6149400),
  (0xb6620373710b4d1ca3626e5144c0c51f80b804803, 0x11800e218728a46a664310987f3d21b6a2ec5d32a124978dccd8cc7861a950651320bc1bcffc779ff0a73fd),
  (0x461710aadb79ff4b23341d807, 0x1183d486747a144a7448c44adeb46dbf869a9129e1320bc6dd008379ff8a73fd),
  (0x11856cad75a6800c92a35225143711707a0a41a00917c01c02803, 0x4602256f5c8891a980d54230924be3fa8bedb4bc22e9ed0ca4cb6e65c0271b24c779ca3745e269e6025a3401c20780c03f049112312d1e1f6562bb2e546a13e27939d549a0b8b3db30095e1292b07d015b7133c711a080b0af54e67d224ca570d9be42b27c0d164256cd51868b81a28e89f4148740a9164040afccdd1d99b1b53351c95c010b150769161b74022928001bcffc779ff0a73fd),
  (0x230ad9880dcdc42ab5a6af500192522514370c618a02403803, 0x1180895bd722246a6035508c2492f8fea2fb6d2f08ba7b432932db997009c6c931de728dd1789a7980968d007081e0300fc12444a3509f13c9ce6012bc25256068a3a1f40562c80841615ea9cca927d940068b3d2b66aa3b33636a66a10b150769161b74022928001bcffc779ff0a73fd),
  (0x440710aad5ea384006484c0c407a0d004803, 0x2307a90cebb8289ac2a4516d2b00a0cc7d803cefe27aae8dba010ef3fe),
]
private def learned3 : Array (Nat × Nat) := #[
  (0x230ad95a66d0d1200546a44a291b0dc0f41483401201c02803, 0x8c2718db3d21536a29fccef4ac0284280490e1a401e7878ba654251f14ce19eb7336331e1868e4d391ba3123509f269e60601ee04b5ca86ad201868c30f8cec625a3abb2e5552682e2cf6db899e38834970c686890cdc8219a0bd4603228b2451fb4d887fad53d557e66e8eccd8da99aa950653460c6264178769161b74022928001bcffc779ff0a73fd),
  (0x71caad1b9fe26e60ca28981880d004803, 0x8c00402ca0a45e19b93ee1344a4ea5135852b00a01e77c10086003011d6a9bb8cc7e23f1e840e23651192ba0d2541d1f8a0f0cc8769161b74022928001bcffc779ff0a73fd),
  (0x556a4c6203d1420d004803, 0x8c1ea433aee0a26b0a56014198fb0079dfcdba010ef3fe),
  (0x230b8e5568dd002937025146e8c40c40f46c8340d004804803, 0x46042301808e159f581c47097d0071712a4333584675dc140c162894e0958b7d1219b8ca08e5aa6ee2e95440d1600bc09e05895688c1b025273936ab613e8ca6d4cd41e1991b74022928001bcffc779ff0a73fd),
  (0x46171ce295faab6de8dd001ff5225146e8c40c40f46c8340d004804803, 0x23000b3a8e3d03cefea2b8644f27393e829539b24128278590101147ed1786866c49b9c394f19f28b5228cca8caddbf86989905e36e8041bcffc779ff0a73fd),
  (0x230c4455689cc9292322505d5258, 0x4612e86ae53b16cfa5c371ead4e13515c34d6cce0dba01149400),
  (0x230c4471cafd55ad346e800c9137306a44a28981881881e8340d004804803, 0x1184ba1ab94ec5b3e970c686b50cdc5e0100b282927e8d0639f151293a894d53289ac2ea00592b00a291465198fb0079dfc4f561b6d4673fa8c836be986b5643891a428e10cd6cce06f9159b74022928001bcffc779ff0a73fd),
  (0xb55c32371a0a792c0c41423f01a012, 0x8c0a84162f64be7b08a2fa2419aeea0a150663ec0ef3fe),
  (0x15eaa42282081d803, 0x8c1ef26290bc8b47c00c0470786641bcffc779ff0a73fd),
  (0x710b55c32bd46e689002a444051c6829e0d89606203d0d43f01a0680244185f003, 0x1180a902c5f280e2a11b523845a3ec2b46203946b100fae330b9d4956b11208f05c5c03582781625584a4e713e8d43a3f14dba01149400),
  (0x4617168014f9170d831004803, 0x8c09ce128b804f3bf82e2eb03c02c3d8be9d472b0ef3fe),
  (0x8c2b555ea373448015222028e3414f06c4b03101e86a1f80d03401209a4185f003, 0x8c28d8e1c3f9c29a6a907e67f6110330b9ca356402e2e01ac13c3441806f9159b74022928001bcffc779ff0a73fd),
  (0x230c4471cb555fad357a8dcd1200324a8d489452363101e83402402402803, 0x46134d7f5accea0059c2a350cc7d803cefe27939c25a37256cf853a8da33aea85e19a0fa028228fe087ca94a293a90ad04208692a8c4256a9dba253b5712682aa51a4332d584e1251410064d3cc0343da0507b3300f7025ae5435690060c5a36a66a29417c769161b74022928001bcffc779ff0a73fd),
  (0x8c2dc51daab40051d069451ba340628d705c07006007, 0x8c0cda2d993ca04ab25427c06c57c2e09180b1328081656fe1e81186e82a26499e4d213899632a9d0604ee2462256f59a4d64f2468830042c5436e8041bcffc779ff0a73fd),
  (0x11851daab420800a3a1f41a5146e90d18a0f4e20d705c07006007, 0x2305388ca4cb44a678271b3db867bb6d3598ba612dbd1c0675d6a110642928001bcffc779ff0a73fd),
  (0x230c4471cb55699b4420689002a328a4d48d86e07a0a41a01201201c02803, 0x23013e2548f56fe1960589994894e98e4bc1346a6d5cba04952a13706c8b67d288cde4604eb2d4ca544a4ea33bd48a2a38934f3001457e25a3401c20780c03f0491128742790584e89e4e730095e1292b01615e8dafa61a8da4068b3c625a39470860d1474aa4d04e101a0b2021711a08b1b43dc366f93eca021593e95b35461a379912db576728af4f191a993a3934f5ae8c6b2c5a9478ca27f1406b66706d4cd4d183189905e0858a83b48b06f9159b74022928001bcffc779ff0a73fd),
  (0x8c2a10c11450dc31435003, 0x1183e89c29a68a29127f45a23001bc2b21180c04703457a061138be7900388c905895e10b1501f34203c3322928001bcffc779ff0a73fd),
  (0x1185c5abd470a895006e2822145a003, 0x23027c9869840e814e400154571788f62fa53980a62a4f84002580c40f0711a025bce4c78630e8fc51c95c0264178769161b74022928001bcffc779ff0a73fd),
  (0x46171ae215e2943fc1b8d60c505228435156168024d3003, 0x23072fbee02d5610b63ea119407a598ef3e12d1a00e103c0601f8924be0491120b0af4625a581a2d233a3609ca941ab9d02bd3cc706616e14d854a832842c541da4581bcffc779ff0a73fd),
  (0x1185c499128a260d60c512a2d004803, 0x8c1e96a02101c29a6a8ae3e7f5966fb80b47d423149400),
  (0x1185c694518a0bcd3003, 0x8c279aaf27a5fd16899c2d21800de068af40c227042c5407cd081bcffc779ff0a73fd),
  (0x1185c4a3828a260d60c512a2d004803, 0x230a3b18ef39),
  (0x33e6b06282914203cd3003, 0x46088904807e312d2c0d1690ef3fe),
  (0x230b8e716aa94a2843247f95121e28aa80370c510a0a404803, 0x23044482403f189692068b45fd9e6abd1b033a8f203103c1c46809747812497c9c92c416a3bb874752a805e6ab91cd21ae38b2e55768e827aae91b9a02d732546a13c6051cc3451d0b202127d940afccdc769161b74022928001bcffc779ff0a73fd),
  (0x8c3111c72d55a66d1081a228a4d48d86e07a0a41a01201201c02803, 0x8c19ca428048c779c81e77c46e6802010c16b99280c04746a13c7e3d081c46c9807b812d72a1ab48061a3d29ec4a43a3dc40aeec415c9191072712682b54dd48a3f68947ca35e3ccaa4661538a21b11003fa1a0a4c2414183f2a14723fe0f4afccdc747e289905e0786643b48b06f9159b74022928001bcffc779ff0a73fd),
  (0x461716b5d008c41423f004803, 0x23072b29ce4975002c8621340f3bf8ef3fe),
  (0x230b8c5b2e2d2c17b0b23f004803, 0x23000b3a8e5603cf5ea721555c7db97c844355c808eccd8dba01149400),
  (0x16c9a228e3703610c06808083003, 0x4602e705c5c0331f7c2527699f0ef1acf348e3ea0a37d30d106036e8041bcffc779ff0a73fd),
  (0x8051006e2181601000e, 0x8c1ee2459e5c5120f03840f),
  (0x8c2b655f9a2402880a3b815403403706c2183101e8340404185f003, 0x23016fa56c1d174560068b24cd4ad8ac50c4721de038a84cb4c299e8ed22d1f62e013c8002b03804701a8fe159dec6da3f0d10600786641bcffc779ff0a73fd),
  (0x1186221a2402a9110147702a806806e0d84306203d1401a81a0200d04185f003, 0x8c0548162f88071508da91c22d1f615a3101ca35946ac822411e35827816255abaabb0949cc6441cd1b9cc2d748057a6a6e2c7a4403be1ae79b57e66e3a3f14d18319b74022928001bcffc779ff0a73fd),
  (0xc90c414016008003, 0x460bd90b054828a454252730ef3fe),
]
private def learned4 : Array (Nat × Nat) := #[
  (0x230b8e4403414f2581880f45006a0743f083003, 0x4602b0158a182eb074cb42b99a95b57a6a68e43bdc58f4ad739635e0e48dc1ccc8a4100e2a11711c267a3b48b47d8568c457e66e68c18c688301b74022928001bcffc779ff0a73fd),
  (0x16ca2640264c528d033040c83003, 0x2302860ac0b74721de4f2544cf7ad9410061a20c01bcffc779ff0a73fd),
  (0x8c2b65c5a26344804a39831a0a78362582063f01a00e0124185f003, 0x8c0fbe67c3bc66173a38aca05c5c03582782527897947d0ac83c28d210cb42babd3537163d26bc1c8c896d23509f57e66e68c18c688301b74022928001bcffc779ff0a73fd),
  (0x461888e396aaaa420689009835465148d9fb0dc1b06203d0d40d004803, 0x11802808f48f84a4e6245f586441cd1b9cc2d748531485e401120060238394831010928639254e72b3a80164ac02807d2044fa3e29ec4a20577633aea8333588bc3341f4050451fc09b96721f2a528a4e8884be88568237f20620cd54410d2551884a2333f5aa76e894ed5c49a083c3322928001bcffc779ff0a73fd),
  (0x230c4471cb55081a2402648c1aa328a46cfd8d01461b06206a06802402803, 0x8c056a50401807a410a29150acfac330ba51219bad5377174aa20b8b805e04f22306c0949cc4daad84fa328dafa61ad590a449e0a38432a94860201be0eaea4a27a906cf1636a66a0f0cc86f9159b74022928001bcffc779ff0a73fd),
  (0x71c804c921f28a344518621401a004803, 0x23019b8bc08c44a4e832a9c0a25d503b42004d6b8430c608516c8202fe5aa6ee068b0016255a2306c0949cc4daad8da99a9b740208a802525000379ff8a73fd),
  (0x118622227324a489ba9128a7501a0bf, 0x1184a74c73e2b572e8129a8516cfa5119bcb863435a866ed6cce0dba01149400),
  (0x461888e396aa10344804c918354687d48a0d28a46cfd86c1881883505206802402803, 0x11835084a3e2a2337931e8d0b5384c9f4148b202017a9128949d09a798290bb8289754aa52184b5ca83b42004d6841b3c546218b02001075002c958050e900990a01203cefe27d22067a438665ab09c24a282004da99a8ed22c36e804525000779ff0a73fd),
  (0x8c2b656aabf28e5146886e21c318860a006802483003, 0x1181430cb3d80ac30903c020080c711c877a58f6333cfbe831f892b68e37f0821996b6e800358f274827420024e0a128c741d5d50343241a20c01bcffc779ff0a73fd),
  (0x4615b2afca28d00dc3188603c16814804803, 0x8c0a18659ec05618481e010040638962e092b68e1988316fe1048e43bd8f4033a000d33d760282ea413a100127051a20c01bcffc779ff0a73fd),
  (0x5ae805529b20dc45d2c10c07a16010003, 0x4600470711f40351fc8b5e221ed910786641bcffc779ff0a73fd),
  (0x4616e6b5d00aa5364e046e86e4b445c860c407a08004803, 0x11800fc06a3f8248bd43d54644936d7101c82c2bd895a3a068b7d2ba4685677b0858a81bcffc779ff0a73fd),
  (0x230ad236868900a1f41a5148d86c18818804803, 0x8c008e0310781c47d0a2f6d0acfac45af10666b0a5601403e91c962e19bf84131e4e909413c36be986b5642a327a28e10caa52181358f83b48c19e9162c80804fa2c37133c1786683e80a08a3f6a250de0d9e2e313a795e9a990ace72086886c43fd6a9bb90cee17163d2b5ce591183614526f35e0e48dc1cc9b96519148a41e11ca3c6d1508f61f8ff25a66b0e34fe56591244343d0d0f68f11ef0283d99807b800800a0080101900c2bf33747666c844190d18318d10600858a80f0cc86f9159b74022928001bcffc779ff0a73fd),
  (0x64cd90a51880f485008, 0x46070c0246da45bdb42c5ec8ef3fe),
  (0x8c3111c72d95aaafd692105465148d9fb1ba2912c0c41762d01a808, 0x2301088b66760102ce015104cd60ea38e2c0a87ae049cc05d3999983e0),
  (0x8c2e046e8a44ae3081c803, 0x4601670104aa1511ec0b13e0180840813241bcffc779ff0a73fd),
  (0x4615568d8d91477026345225807a3085d85906a02083003, 0x118023c16263112a9a020a7e5f2fb02c38e812370105b0e2eb04c8a3f89409561954ec9552481b32d116bc41b5f4ca8c9e8a38430df22b36e8041bcffc779ff0a73fd),
  (0xafd1d2364026c8ce1fb1ba290cd2560b202083003, 0x8c011e0b13188954d01053f2f97d8161c74091b80caa83105c542eb068cf9450a73fd),
  (0x1185c62d957e8d9009935486c9c09fb31a3745211819c0f46105916a02083003, 0x23028584e12415816e5eb7600106f93caf25712580414fcbe5f605871c0246e020b5a4506b5196b0f33e1de8e5250cc41a255492335ef60d99686883003c33236e8041bcffc779ff0a73fd),
  (0x11862238e718b656aabf5a48d908201326a90d93815465148d9fb31a374520d019c9606203d2143085d85906a02083003, 0x4614924a90680d993ccc7150b66764721de66b074cf6b48ba3721046e0049c308ba4a8b34911a20c01bcffc779ff0a73fd),
  (0x8c3111c738c5b2b555fad246c840d12013266c8a3aa328a46cfd98d148340672581880f45006a2143082c83509802083003, 0x46027e09cbdc0a8a08010708d880b1949a40412b4281df82c08f105ad22835a88955419f0ef571f6e8e3ea0be7d3946fa60b17c636d25951884b89341552926dfc2085c48d31e4e92f09e23593b8688301b74022928001bcffc779ff0a73fd),
  (0x1185c738c57eb491c1a240264c9c947306a8cd8945236634682581880f45006a06a03804003, 0x2305532b2c4f546212569128ae53db893410246e08bbebccf877aa9086105b8a7aab391c565146ac81b101444823c650468d609e058956140ef425a4b85641e146920199ac4663ed0c09d2178668419a9c845054431e22086888d427cd887fa0f08e5ae72c7e3fc1699aba3b3364220c83441806f9159b74022928001bcffc779ff0a73fd),
  (0x38459c2905e85a198164e7003, 0x46009605898c76aac00829fa6ebf5),
  (0x230b8f44ee10d12ce31a374520d91987486103501c020e7003, 0x1180844040b380543c0a87ae2ca0ac9f702082370024e381652645d6098b666d2812a82e24682b20f1b7402),
  (0x230b8c57ee19692387086890099327251cc1aa343e6c5069453c646cc68d04b03101e8a006a03804003, 0x4607140246da77be302c5ec8a349a1b5f4c35ab20655399470851813da894cece851b1cc34a5aa3f4b3445dc6a4c2cb07f50558e1a28e06f9159b74022928001bcffc779ff0a73fd),
  (0x1185c7abf326b350f9e32860f450815, 0x460f8e3352b4779c505c4aa22533b3a146cb547e96688b949400),
  (0x230abf47064d0f9b13c646c528d01880f450808, 0x4614902114146c43fd6b9cb38d49c5961e4048db4cf7ad9410020b17b28eccd8688301b74022928001bcffc779ff0a73fd),
  (0x11862238e718b656aabf5a48d9082013266c8a3aa328a46cfd98d1ba290680ce4b03101e90a1842ec2c83502a02083003, 0x2309a0b89109552926a8d259bf84131ebdf0b0e38525000379ff8a73fd),
  (0x11862238e718b656aabf5a48d9081a240264cd91475465148d9fb31a4cc520d019c9606203d1421a8850c21761641a81505c02083003, 0x1180a081513f0caa7f09cbdc008384cf8778d880b02095a8e3ea0a37d3058be31b693c209c982838b0d106036e8041bcffc779ff0a73fd),
  (0x230b8e718afd69238344804c993928e60d519b128a46cc69331483412c0c407a2845d8830b20d404003, 0x11852492a41a03664f166922dfc78ccc7150b66761b5f50dccd411c87799ac1d33dad22e8dc8411b801349f05811e1a28f8663ed0c09d222553642282a218f110434446a13e6c43fd078472d73963f1fe0b4cd5d1d99b2110643460c63441806f9159b74022928001bcffc779ff0a73fd),
  (0x4615a46d0d120132651d0fa0d28a78c8d8d01309606203d06a03804003, 0x1183e986da4d0caa7328e10a3027b51299d9d0a36398694b547e96688bb8d4a0171234b2c1fc4048805641e505f4428d2746b55a89f49b7061689cc8cd407a5b853a257a6a64c3f1dc58f4aa11e63168a46bc1c8c0917abb07446e0e64dcb295f99b9b53351c95c068c18c6f9159b74022928001bcffc779ff0a73fd),
  (0x1185c7a2432451d0f9453c62902b803, 0x2305591da09613c9cc0b13242504f0caa7317866c7428d8e61a52cb07f505f44e14e086d7d30d6ac884e1c051c2151299dad51fa59a22e3441806f9159b74022928001bcffc779ff0a73fd),
]
private def learned5 : Array (Nat × Nat) := #[
  (0x8c2b55aba0f1ba290350c20ae0e417003, 0x230a49254a8a6fe14e329324c025786f3ff),
  (0x8c2e2d42aa323628417803, 0x8c011e44aa9c821a4aa3109),
  (0x8c2dcd6aad26b2a150094754687c8da312fc374521412be284610b506a15c1c803, 0x230882a1eaa06fc1084482452a416aa327a552682e2529016a51b54fb98b675b10c3e5066b90cc7da2100ee0611ec3451e0d10602928001bcffc779ff0a73fd),
  (0x4616e6b55132d26b2a150094754687d069452368c4fd98c2fc374520a116a0d40a0570720202a803, 0x8c04a80084d4182e58b0601198fb81f85b920068aa93410104aade286dc45150162712113a43052949f70615c37f1046e03a3f14204c91b74022928001bcffc779ff0a73fd),
  (0x230b735aa898a3aa343e834a29fb3183741e8c306a0e42a803, 0x8c026a008950583008305cb27dc18331f703f0b708254b4801a2aa4d040412a81044f6f1436e228a80b13881806f2113a43a3f14204c91b74022928001bcffc779ff0a73fd),
  (0x1185b9ad544cb49aca85402648a3aa343e834a291b4627ecc617e1ba2902d83d27e4841a8570720202a803, 0x8c2682aa02e5c41a48ac4ea2081401293984fa5301271c18294e2c8f5c6a333149400),
  (0x4615b0b490099228e7c494a1f41a514f191b1481b86203d06a03804003, 0x8c15149502146526501847c0fc2dc02080c28405805441419ae236372c0939308254b02095a1a28f8663ed0c09d205a9484228aa1a9084430ad13c9cce24d05677dd84a09f55210c7abea8a37d30db4a82795f4dc4cf08f56b8d6acf44a1bca847b91084b282fa2261f9283c23917829ad537770a74c7e3fc1699abb8d4a206cc782010bd11836356f980a4650151988c57ca17cf930b17b84dbe48da99a8e8fc54220c83441806f9159b74022928001bcffc779ff0a73fd),
  (0x1185c720128eb350f91b3184cc5288407a05407003, 0x2304ab25427c552682dfc415c48849410066e2678a8ca951286f21ef715aa6ee459c311149b1080773a010206113c0b12c0b843e020a96038ab84021799afc61d1f8a344180204c91b74022928001bcffc779ff0a73fd),
  (0x1184c93814ae3086b803, 0x2300dc8462651388fc0589f00c0420ef3fe),
  (0x118555a26472804c92212366346d8c21ae03803003, 0x23041693ee101644242817a4230dc84e4381388722e25592aa55b7f105282010dc4cf0a4a000ef3fe),
  (0x230c44710b5555a3946e804c914723663452a5a4b00f46101501c02003003, 0x8c18402e9cf8bd1e22089654aa956141ff85c21cb7ef1051a0642836b44e3633572e826e0d916cfa5119bcad50de44a95887bdc48b5e20d8dc01a8da4a8c9e8a384335b33836a66a3441806f9159b74022928001bcffc779ff0a73fd),
  (0x4615b0b551ca374026490794754687d0691b2662952d2581080f46101501c02003003, 0x1181c308b7bc908a2a546212e24d0554a5698b4aa5765cae1c3f9c59f8a912918861f2b2c6ddc68e00d10602928001bcffc779ff0a73fd),
  (0x8c2e3d5eace31a2601e815, 0x8c146c741c51658639def8d31de6c264178379ff8a73fd),
  (0x8c2e31c5c2844e648a3aa32364ccbf91810820c0d803, 0x1182a9489047a7cc0f058996e14e084e3638caa7344526c5d9b54e8041ab8f7783a41e410d25518848ef3fe),
  (0x8c2b611ca374026490794726ea8d0fa0d3c646c9997f14a2612d2581080f46101501c02003003, 0x23004b1daab10589909f303c65539b850d83a146c730d294092d2cb0e3545ef8aa4d05c4a5807812e03089e00837cc45ff01054b10085e62d2bd5d972b8b3dc22ce1b09c3810f939a2533b5aa3f4b3445dc69abad34ae57e66e39b77d088320d10601320bc1026481e1991b74022928001bcffc779ff0a73fd),
  (0x230ad84728dd0099241e51c9ba1f41a78c8d8a51301b92d10e4b00f46101501c02003003, 0x2300419d093683a1d488ce09fd9a6b84c0f4f94444201dc0c23f08042f138d8e62bbe8bb36aabb2e57167b909c3811299dab90a35aa3dca852c4c0790130bf72f8846209c942b4892bf33736a66a3a3f14688301b74022928001bcffc779ff0a73fd),
  (0x8c251d5121f28a30c1a805, 0x11843c4cf2eaabd3530604a8e2cf700b1344270e0198fb6894ced6a8f72bf3373460c6344180204c91b74022928001bcffc779ff0a73fd),
  (0x4615a46d0d120128e4dcf892943e834a29e32363404c06e4b03101e82906a03804003, 0x2303368b664f28182c0d89545d15880816508c3722717301812a00e2581a8da4331f700b134947086552682e228a950a598020e00a8a7c04113c0c0379089d2182964431bd0020e981236d419ec0162f6451a54ad739346e5b88d4b68c8a50a58b7e0813240f0cc86f9159b74022928001bcffc779ff0a73fd),
  (0x230a0128ee010f94514a340621d321630c1a812, 0x4606c626e0d8271731119bb83025471946cb54378663ee0162695961c6894cf1549a0b70a1c711455174d7150a59b6f0fa0041c0833d802c5ec9b53354220c8344180204c91b74022928001bcffc779ff0a73fd),
  (0x8c2e19b732040251dc021f41a514680c407a30c1a803, 0x8c21bc894cf16a9bbb70a1c71946d174eb96583fa2306c8a9f4aa0be889b7c90a34b502089e7427b40c0379089d236a66a344180204c91b74022928001bcffc779ff0a73fd),
  (0x1c336e64051dc021f14895c61003, 0x11802161a90181847b6e267836be991286f1470865aa6eeaa4d05c690fb892068ba75cb2c1fd5083f22306c8a9f4aa0be882a332936f9236a66a3441806f9159b74022928001bcffc779ff0a73fd),
  (0x461556804d920f28ee010f91b2662944c08407a05407003, 0x4610de5aa7d2894cf22d9743711056ae19710c3e4c87b6a1ef7131de6cb4cd5c8b38718b4aa71a43ea8c9e965871b5b3384220c83441804c82f1b74022928001bcffc779ff0a73fd),
  (0x230b6e5a46d0d120126e7c494a1f41a514f191b1a0260370c41180f41483504203804003, 0x11811f80c03b89c6d121143ea0c1f9509033893415529704c2fdc4139281236d419ec0162f6451a5b8c14b670a2f06c44098f8412547ae4fd92adf9ec52ba5a144f526b66706d4cd4747e29b74022928001bcffc779ff0a73fd),
  (0x14743e3441e821, 0x46133b5a8f3e892eb0855d5149400),
  (0x8c30a15e93754487c688981880d419005, 0x8c19faa03d2c85083385382038b08889f081b3238945bc31e18c264178379ff8a73fd),
  (0x8c2e3dc32bd41ca0d068c458e74c19005, 0x8c021274b44c0e2c28945bc138da263ca5d419499ba28f59546cb4c700779ff0a73fd),
  (0x11851399226e87d069451a22606205a07a0d404003, 0x23094eb572e831cb7916cfa44a3e14429f74466eeb4cd5dc6a5e280f4b5893bce14d85549a0b86a03711454a3c65150a5d8302545765ca008381c59ee01044f02c4d109a76d6a4ec9d09ed0300de422749063850c0709520e16048db5ad99c2bf33752a0ca844190204c91b74022928001bcffc779ff0a73fd),
  (0x118513a2441a514520c3, 0x23083fa82fa259546ce14e09c69bbc269db5a93b27427b4379ff8a73fd),
  (0x230b8f5a8a146883d, 0x2305da1d2d1841a526b2c1fc379ff8a73fd),
  (0x230b87550aeca329128a33435003, 0x11812bcc093e02c08c5523482f0d0dc49c238736152a0ca1bcffc779ff0a73fd),
  (0x230ad844eb49aca2450a648d914641a514bf0cf2be334350c206a35c0d803, 0x8c1b18451fc50f5512554ab546568dfc29cc02579124db6a9f720b02322d9d68bc3378863208bc14d6a9bbb8d1c05a6526831f91c48d21d00815524f6b2c1fc379ff8a73fd),
  (0x8c2db9691b4344804f892943e834a29e32363104603d06a08404003, 0x4604af0581186042885e19ca8f4c084e704e13e8941a6095c37f0308f4049c243451e0c14be571f6ee2ce941b31e2a706d4460d8aebe5dab7cc17cf930a8cc44dbe48515ec8594bd5ae7268dcb706a3592252743224de6c49b46435e9454ba1951c6332e9867a5c80c047269e600e1c104b5ca86cb8b04d63e6d4cd5f3833842c540786643b48b06f9159b74022928001bcffc779ff0a73fd),
]
private def learned6 : Array (Nat × Nat) := #[
  (0x10a51394519e0e81a803, 0x8c2016502549d50228b804f01881e0922143678a8c4ea61786726dd008779ff0a73fd),
  (0x11855522770e648a313741a514678960783081a803, 0x2301868202fe1896840b12f0132950a0dad31e4fc24a958ea79893706c5765ca88ce09c59ee4274c33a01060e23440c23b81052e83a39225ae88182e24253605021b0afccdcda99aa110641320bc3b48b0dba010454012928001bcffc779ff0a73fd),
  (0x89d4199054487ca289914642809803, 0x46030d189684080bf81329382c4bc219de824a89022a008ef3fe),
  (0x461716aa913c2444a648a328326e87ca28a312c0f085003, 0x2305a10c4e9e04ca54433bfa0e907aa14c5020a5c753cc4182de096b9931e4fcaecb95c59ee42738057e66e6dd008a4a000ef3fe),
  (0x46171ee2d6b239506264371d618409c17003, 0x11841394f4bfbaa04520049c730d284925e00c40f014464b2bc1cc779d21b0400711a23b48b0779ff0a73fd),
  (0x230b8f716b596a2274726489ca35506a8ca297519e0f0508cd1840d40d803, 0x1182408b85e50394c356e22509cf71c5972abb29731d73225d31cea458a0c7e40581181b3c5c1244e9d0083178668433bfa0e90790434957e66e6dd008a4a000a73fd),
  (0x8c2e3513a3543e514ba8cf0780d40d803, 0x2304811d00832e17940e530e0e9022b711284e7b8afccdcdba01149400),
  (0x46171eb596a2aa44f0911ca013248d4a313743e834a28cf12c1881e0cd1840d404003, 0x11814b808a628305bc12d73263c9f95d972b8b4c95429904dcb3911a6317309b2fd8c84201dcbd1e201847e0a0ffc271b44506df09eac7501ab0e153114193db893412928001bcffc779ff0a73fd),
  (0x46171eaad13a0d28a50c678cd3a40d417803, 0x460f0a3a9162b28d28124429cc33f18861a2f02301017f045401),
  (0x1185c7ad455689dc32015066410694541633c669d206a05419803, 0x23082dac898f278a00ea8114e402f8ac0bf049166730d28ea786204b175954682492f016a6580c4371712a827ab1ca0609a83293174e76831f90dba010a73fd),
  (0x8c2e3d55a8328a264679d30740d40d803, 0x1180108062078248850d9e2a313aa5641989d4f073880fcb28204779ff0a73fd),
  (0x1185c7ad455689dc32bd402834a289919e2586683a06a0540d803, 0x1185330182de18f297418fc874533504813a80d58),
  (0x8c2e29c3937, 0x23092da810d854e708264178379ff8a73fd),
  (0x1185c7ad455689dc32bd4028390694519e2581e0cd1840d40a803, 0x230a670388d10308fc25ae644e36898f2975065263b48b0779ff0a73fd),
  (0x1185c7a278488e50099246a5189ba1f41a514678960c40f0668c206a05404003, 0x4614ce0711a20611f84b5cc89c6d131e18ea0c1fd6551b1d07e441a9a0e1533d5d972b8b3db712348aa53296a8fd2d31c057e66e264178769161b74022928001bcffc779ff0a73fd),
  (0x89d1299026eb34a28991467480a803, 0x46030d189684080bf81337c02c4bc3a9e6224a95822a008ef3fe),
  (0xb5d1394519e0e81a803, 0x8c12a45040245c027a5804301881e0922143678a8c4ea417866e6dd008779ff0a73fd),
  (0x46171cb55139923644dd66a9141a5144c8cf1840d40a803, 0x8c030492976dbe7a029129d6ae5d00c1774040a8c5b3e931e9a4451fbdc376d02030d885d927402040a0340c4b420308fc0589981337c0a0dad138d8c268d4cea79893706c43e55888cddd6aa698388d16b66706d4cd4769161b74022928001bcffc779ff0a73fd),
  (0x4615acb54c9191522834638cf1840d46b803, 0x230a55a547e86fe196a44a75ab97445b3e970ddb510bb25ad99c09905e36e804525000379ff8a73fd),
  (0x8c2b596aaa9402648c8bac19e4bc508c21740d46b803, 0x8c2956951fa1bf865a9129d6ae5d116cfa6218163870344112c4a325a9ad99c09905e36e804525000379ff8a73fd),
  (0x11856b2d532464548a0d1a22ec07803, 0x1184ba1ab94ec5b3e9521ecae18d0e211a0a8c05217809ed6cce0dba01149400),
  (0x230b8e714b5555a27402648c8a9141a5148c8d113033c668c20740d46b803, 0x46129d52011cd5cba016259c5b3e970e0681d13d22181628d00d25a9ac822588a04a90b94d775408a09221462a6a89064254e5a827aad81b0b113706c01007487cab1119bb80c410014466b5534dad99c1b533536e804525000379ff8a73fd),
  (0xe396b2cd2323081d803, 0x46047e030102271b18e847e13706c43e55888cddcda99a9b74022928001bcffc779ff0a73fd),
  (0x230b8a6b2648c89191840ec6b803, 0x11823f52aa55aa32b66fe196264178379ff8a73fd),
  (0x8c289e122394026491a9b228c87d06945232344678620783346103502a35c04003, 0x11802152a484c3511459a58877af3e2d9740a0db36ae9b4d4af30b84811d00810308ec2eb04ca04aac431905aa9b22e23801ca6c1730bf020a6263ae644ba6a3891a455276aa3c6d9658dbad335771a9a24d35004a3e01b53354220c8264178769161b74022928001bcffc779ff0a73fd),
  (0x8c2b595e9923228348c8cf0d80f0e98c33960d40c003, 0x118036008298026b420d9e2a3122540108b0243f7060bb403018920068ac8f8b6f13f0a44a756696136f2986ae5d02836b62d9f493706c8853ee831f95119bbad33573bdee0e1a80dc651b21f2aa51e18ab2c31dad99c1b53354220c8264178dba010454012928001bcffc779ff0a73fd),
  (0x16aa2541a2645186c0780ec57018, 0x23008b0020d8060b6a09ad084a6a001053018912a4d234c3646402486036a66a102648769161b74022928001bcffc779ff0a73fd),
  (0xc619e0e81a81a, 0x2301fa80c40f04910a1b3c54779ff0a73fd),
  (0xe396b22741a5144c8cf0d80f0e583515c0680c003, 0x1180188061fbac8ea904911c3153781ca6e8a0dad26e0d8aa4ed5119bbad335736a66a844190dba010454012928001bcffc779ff0a73fd),
  (0x46144e515650c712a72c1a803, 0x460d585012fee14d354f8283faeb1128f7f0681908002c0b82490187ee0288a1c49a082488d551d5286ba8ca074f8ed22c08a802525000779ff0a73fd),
  (0x11861220128c7c50fa0d28a1b03103c06a05404003, 0x8c0a326f14a16246f1d4f07501ab0e14e0911469934d40128b6a0c04580106c026b42141b5c5eb7615c8520105303017180e53783678a8c54e0591320b2a8d9c6a6f8924bc12d73263d3715d972b8b3dc05889c2b02e0e44eb81626884d3b6b52764e84f681806f2793a630536d19921a372dc46a5b445af006a3592252743224de6c49b4677a90ccd5d1954e0321af55f99b9b533507cd083b48b06f9159b74022928001bcffc779ff0a73fd),
  (0x46128e87c67835, 0x8c23dca828a96a99db89341448fb6aa1f70843ed149400),
]
private def learned7 : Array (Nat × Nat) := #[
  (0xc90d01b62885c018, 0x4602550102e40d994c2617784e5e90813241bcffc779ff0a73fd),
  (0x8c2dcd6a94754687d069452860f061803, 0x8c1414b5ce60d78392370733229c6282ea4674758382320d9e2a0288986244a8d8dc00487ee51c2185b33880c44c552682900345c4515378a1b8853ee9327d40b1389089d247666c37c8acdba010454012928001bcffc779ff0a73fd),
  (0x1185529b27024652d0db1443081d813, 0x460b7f228bba0983601812a00212409c8f00612a80b13e2548fd0813241bcffc779ff0a73fd),
  (0x46157e8e9c0aa033a36c5110a18404c0d00c, 0x46027c4a92bc05898c5c1228b06063318900084908124b04e478),
  (0x11856cabf848688d91473624645e03c0d44286103b02602083003, 0x1180914010920b060609c98e2e2578cc41a0caa834a81080653994f4c3b892b35469cac7b6fd2c4614553af6fe3c7174790cd60d0d8dc66e66a02ca0206b276a390ef0a077e128280cf5d80a0ba905811e47a9080511a8ce8e92011ee44a3e01243023b3363460c6344180204c91b74022928001bcffc779ff0a73fd),
  (0x2d934451c3703c09a4185f003, 0x2305d819f0ef19c6488e2b281a18e8d609e1a20c01bcffc779ff0a73fd),
  (0x8c2e316cb8b7025ec810270a603c06803, 0x2306ec2b89832f52dea7c138d681bbaa0454b04608eccd8dba01149400),
  (0x10e18c36413053, 0x8c1b80362218a344f1b7402),
  (0x8c2e316c99328e4386317b1b24081d05309803c06803, 0x11823986c6e00cef5428e10caa4d05c4a74b7f08263c9d227a5c8d681ba5804304a9d48eccd86f9159b74022928001bcffc779ff0a73fd),
  (0x1185c72d58486890099327251ca291b19c2f01e06a18408404003, 0x118010c12375a58f6304d6848335cc675d48a03bf0a29d65e13c46b27684b4e82000ac0288c8062078394e7020a601b3c5c6274f0bc33422d780af4d4c86770908a0a2086888d427cd887fb8b1e95ae72c6bc1c8c0917a3707357e66e8eccd8d18319b74022928001bcffc779ff0a73fd),
  (0x16aa014b428c6703c, 0x8c1ec68335cc675d48ef3fe),
  (0x11856aa0132451d51a0d2867e46703c07409c04003, 0x11826008002b290d8253e09c410d25c381a0caa84712682a3408d067b1aa8f544112be33a39c3d1e7988daf1429daea81152c0218b805001881e1b3c546244a8e6ddf36e804525000779ff0a73fd),
  (0x230b735ae648a3aa343e4c45106c04c02006803, 0x11813206553a87812e5526829309480117f82c2fe711dfcdf3bc41018c10c89b060b541e8f3c272f4988daf1cdbbe6dd00822a00949400),
  (0x8c2dcd6bad544c804c913928ea8d0fa0d2623383602606a05404003, 0x8c03721188486a36909c4cb16505851c21865544aa93414984a4010c001617f388efe6f9de2080c58865ae13ee101896848335cc50a778266e901445037c8acdba010454012928001bcffc779ff0a73fd),
  (0x16aa011463381e03b, 0x8c11e48335cc675d48ef3fe),
  (0x461556649c094318414407003, 0x11825585c21c2554ab1b1b80351b48a38430df22b36e8041bcffc779ff0a73fd),
  (0x230a26848b48d120128e87d0694523650c6706c1781681e03504205404003, 0x460a813a01023293200c24c07812e00447467aec00511a8ce8e922d7860b5290821a4908a2a546212e24d0554a7937f0cb6adb661397a4c46d7a82dbe1429e2279398c75cc84a41d12d1a203011c1ca770254f00ad2248e4c0c515ee2352da3229d81a28f060a7212ede370a74c7db7dd699ab9372ce5963e0a847b9c68fd22333a6e2678b54cec736efa110641320bc0f0cc8769161b74022928001bcffc779ff0a73fd),
  (0x461850b59139473c650c6d8a207836404003, 0x23009200224509c8700288dc060238388e6160bf633bd4c9f4158b8954398694753c30e851b2cb07f3bd7a2a0b6f96688bb8538271a6ee2ca021118360503bf26db5a6d4cd41e1991b74022928001bcffc779ff0a73fd),
  (0x11856c2bf32675c518ce, 0x460f0c5961e4e34e58cf6b52370731a20c01bcffc779ff0a73fd),
  (0x1139453ae0e813803, 0x23020786cf15018084312234779ff0a73fd),
  (0x8c2afd13abd28eb30a28c706a0b807803, 0x8c29c0b20188e45390ca4d212497867c3c8c78638d10601320bc1bcffc779ff0a73fd),
  (0x8c26d0d12012525148d86c18823031003, 0x8c0996271b186553913706c3900c488cddd64782b8cf0c5969ee0b0bf8101868c4b4204cdd2030fdc12a7b2bb2e53229ea753d4c1c4750ceba91429e8af4d4dc59ee2d73d51b1b8035ab22138702d50de28e10a8953cca06098baba419a9c4515384091b5858b880769840c8eac0f1c700748f43a0f082c1dcf083b1ef2318460f8db41ed6883d2bf33747666c6d4cd4d18318d10600858a837c8acdba010454012928001bcffc779ff0a73fd),
  (0x4615acafd13abd40051d0694518e33807803, 0x4604cb138d8c32a9c89b8361c80624466eeb23c15c67862cb4f7064fb027939c25256068a3b0585fc2e0140101869d4ebe281d3e6d4cd4dba010454012928001bcffc779ff0a73fd),
  (0x230a27400648a394519c09807803, 0x2309bda2306c6d95864daad84f4448c54f95765caaf4d4dc59ee4270e06e21beb54379058c3abf33736a66a68c18c688301b74022928001bcffc779ff0a73fd),
  (0x1184da210344800c914526a46c630a319c31013003, 0x230a3d8100df8861f2831f880100138d3aa5a66ac0e9c14193a680638e0083c203d209685610126e903cdd615a18c4f444826b420d9e2a18b9adf3833a110641a20c029417c2162a0409920786641bcffc779ff0a73fd),
  (0x5ae648878ce12c1a81a003, 0x4602fe0406300b12b10e861236aba0949cc639f144f3ec09905e08a8021bcffc779ff0a73fd),
  (0x8c2b551320032496c8797d1980b806806, 0x11808486a3690b282c28e10c9309489f708aa93416f9e1e8d1b4dc477f2d70c36fe1a68d9b24bb3638461b96d8d9ea843dcc725e1fc4be138996831350495288e4ae01a20c02641786f9159b74022928001bcffc779ff0a73fd),
  (0x230b7341a31c670cd49e40807803, 0x11825dd0d824a0cd788ba6b8dbbb2e1903337c44d4220c81bcffc779ff0a73fd),
  (0x4616e6b551320032451d0690f18e5f4670350a003c06803, 0x11811f80c03a89c1ba21144a1184887e1982a0efe0045fee24d04182ebaa8a754195123027d526a7f0cb4fd521b044001640218002c2fe70ddb4a7bb192c76282031651e36c115004a4a000ef3fe),
  (0x8c2b65552d3324514878c712c0b807803, 0x8c1ab0a02629c29a6ab30587f5d60fc016c804b895a05d35a07a690d71c59728924be57618c7f4340c76a5aa0efe46e680e24d055f99b89905e36e804525000379ff8a73fd),
  (0x440400648c8b8043cdf88102e, 0x23025f1fd0d31252e2db4bc0d681d45d3da6e65c08dc3091d99b09905e36e804525000379ff8a73fd),
  (0x230b8e6e68990019228e9d4c1945286344878c72fa3384b0350a003c06803, 0x11825d8fe6aa21b0496da699174ca9b99b18924bc46da9663d405fd75937ef0f8640ccdf11348002cb86eda4994ea963d521f872a9f00e51e32caa54006526a02c2fe042892b5cc951a84ea1d18641a1ec82d3fd68976ad335752a0ca844190688300454012928001bcffc779ff0a73fd),
]
private def learned8 : Array (Nat × Nat) := #[
  (0x1185c79ff28a8706389612a72807803, 0x8c1ab0a02639c29a6ac905d7f5d60fc016c804bb149400),
  (0x1184da210344800c914728a4d48d8a319c258360c404c03c06803, 0x8c1998b4cf490518abfa3100405fc0b12f049a8198f0c23900c28dcb7cfe6a921235d43608a8747e96b9ebad13aa71aa049cb4e4c069504e3be4d878c5e8f100300c0334fc0a0ffa1a28ec5c028140e9f219d3c33b99c62a7db7133c5aa6768953e91d99b3e70671320bc0f0cc8dba010454012928001bcffc779ff0a73fd),
  (0x8c2b65fe238324a90d01451a2eb12d10e19c21017803, 0x8c09f261aaa43a054abb2e522411e2f0cd1c59e690544c579ada392b80dba01149400),
  (0x4613423452d10e, 0x11847a5c59a99aeee0579ebcafccdcd18319b74022928001bcffc779ff0a73fd),
  (0x8c2b65fe2aa324a90d01451a2eb12d10e19c21017803, 0x11854151b9a0149400),
  (0x1c72d8540344be8ce, 0x8c1ae8833d911a992ad33574220c81bcffc779ff0a73fd),
  (0x4615ae648a3945236eb12d10e1463384b03a0a40d417803, 0x2306bb20cee85a67a48747e9c6a842d750733ea0ca7c13951884b893417f5eaeaa3d50415c88ceba92f47880e9c100300c03c3322928001bcffc779ff0a73fd),
  (0x8c26d1081a2400648a29352361b8670960d80a41a003, 0x8c01be0451c9699ab38d3a8074e0b10d0f5c286c2a10c6575576b42b09b6561812007004004a01f38c73e289e7d800e8ae0107e10883209905e0786641bcffc779ff0a73fd),
  (0x8c2b65552bd324681500d1758968870ce1084bc07803, 0x11813e4c34c20740ac2000ac4151311b9a0149400),
  (0x1184da210344800c914726e5149a91b146338360c407403c06803, 0x11835d9067742d33d243a3f4e354216ba8592ca525765ca44936dc59e6a9f04e05aa12af35b5c49a0ad533b361edc67d419fd7abaa8f54449ea645bd3c415c88ceba92f47880e9c100300c03350a0a0ffc3001bc135a106cf15218082ea81152c0218183f53a808431010012a82094d3d47666c39b77c1e1991b74022928001bcffc779ff0a73fd),
  (0x8c2e3d6ba390dc438360c40523081d003, 0x4603ab064f8001801c4a6a90127053f9dce0eae544b46b18f0c243a3f4b44ea9f383389905e1da4581bcffc779ff0a73fd),
  (0x11856c23928e60ca28d10dc438630cf0d8310148a11840e807803, 0x230a2b8041f800e8400ed2e819a7110a2d943a13c8d4c95c6a86ad533b449ea60680fcea02102488903cefe525000379ff8ef3fe),
  (0xc91471a21b86202914016029003, 0x230382812007074540018ef407a4104a4e6),
  (0x11856c19228e60ca28d10dc438630cf0d8310148a11840e807803, 0x230a872372df),
  (0x51c6886e05208404803, 0x8c17540e9c1485009012007),
  (0x8c2800c914728a344870cf0d83105d05807414807803, 0x8c173c25bbd0fe868280d58540944251efc843ed03a70406475601d44568976b8d3d75aea20e14d35c49a0bfaf57551ea8ea81152c0218183f5049112079dfc4fa879808c91811061b3c54135ad8c4e9e47666c264178769161b74022928001bcffc779ff0a73fd),
  (0xc91471a2318518c40b009829003, 0x230a8789e88904d6841b3c54779ff0a73fd),
  (0x4615b2b4cc914728a43c638cf1740d407803, 0x8c2a000b02344a3dfaa87dc194fa83b48b0779ff0a73fd),
  (0x11856ca0032451ca290f18e33c360c417405407803, 0x8c2360670c455e9e69a435c7165caaeb4008500902001003cefe6220684f55d2a0efe46e680e24d05fd6b2aa8d6074001a93802c3d00f2727ba00e8ae0107e019a8a2d12ed71a7aeafccdd1d99b0e6ddf36e804525000379ff8ef3fe),
  (0x230ad828e514878cf0d80d00a803, 0x11847b95077f21d09e5aa76ee24d051a993ad3358551ac110d0f527005802002300f7001d15c020fc2110642928001bcffc779ff0a73fd),
  (0x461400648a39451a228c6786c1880e807803, 0x8c131c7201856482ea1235d71a64a8d42784925e180d2a501ab0b54cedc29a6bf005b05811a63c308bd1e20947bf448fb6fe9f78803ec8ca7d443a9c401806019a8b2372df5aea2a049bb01359f0c5513048082435448283fe8b80500ac092503d406d78e89905e0786643b48b06f9158454012928001bcffc779ff0a73fd),
  (0x461368840d120032451ca293523628c360c407403c06803, 0x8c01ca0451ca218692a10d05a66ace34ea0010013850d82812a4b42b09b65618074570083f07f23654046e826b421711c227a3a0194728baba707574a25bcb83678b0c4e6819ea2e3354309a9290e8fc54220c83441804c82f1b74022928001bcffc779ff0a73fd),
  (0x2309b44206890014526a46c630a319e1b013003, 0x46147b0201bf10d0f5c69d52d33560040040e9c15685610074570083f0049ba44f44483288504d6841b3c55f3833a110640786641bcffc779ff0a73fd),
  (0x71cb551ba00364518c194518e31004803, 0x460ac113cefe44936d0f95601e0100585fcb53a901018b22527541613a115004379ff8ef3fe),
  (0xb651b19228a36450003, 0x1184e2a1f19daa93408515b42f027953836a36aba2f156e1293989b55b1b533536e804525000379ff8a73fd),
  (0x461400648d914628a43c6386c1883641a003, 0x11846c0ce188abd3cd3486b8e2cb955d68018881a541dfc8dcd01c49a0aa830e7f46200800408500901e77f13ea36b5cc951aa8d2d335871a7f310d0f43d00f0020024e4f74601ee003a2b8041f857e66e39b77d088321b74022928001bcffc779ff0a73fd),
  (0x230b886de518ff94518e33c1980b, 0x460182494bb6df3ab94894f345284),
  (0x1185baabd3222548100f, 0x11840e9be2269ac9714994c28eccd8dba01149400),
  (0x461880e215ea38400648a314518e33c4b10206a0b80780d, 0x23012924c7e76f9d5ca44a79a29421fc4be126a3cdb4bc22e9ed18ed4b6e65c08eccd8dba01149400),
  (0x8bedcd699ff12a40807803, 0x8c20930c81990d4bb24ca67),
  (0x230ad9400648a31374ea60ca294321e31c6789606a03c06803, 0x11801992652cc32eb254e718fecd31b66aa1fd5208ba6542492f1b99b198f0c346ea3eaecb948002cb8b3db70ddb50fbaad4f8073891a451e32caa5401b899e02c2fe449d48b44bb410a24a3509f5aa7aae34f5d5f99ba3b33652a0ca264178dba010454012928001bcffc779ff0a73fd),
  (0x230b8e5b0648a3137306514638cf06a35c07803, 0x8c097863d3544952a8c09d74466ee0b0bf8e40312d4ea404062cb23b1d478db22527541613a8d4c95699aba1106408a8021bcffc779ff0a73fd),
]
private def learned9 : Array (Nat × Nat) := #[
  (0x230b8f5566489b94518e33c4b03513e0b807803, 0x23051a1d007e124978b2bc300c23f18f2973a9d4430275d063f1a80d5844a676aecb95699e81c43313900c4e1533d6a9f138b3db70ddb4b23aa5c48d228f19657e66e6dd008a4a000ef3fe),
  (0x1185feaaa44e648a3137544834a28c719e2581e09506a27c07803, 0x230512280d582100f4e153100c23f0c09d73900c906bac5f98d48ef3fe),
  (0x461716b595519228c4dd3aaa241a514a18c719e2581e09506a27c07803, 0x4609d73900c83011fa0d82801807753d2fe422891406ac38534d7f6a484001610d80221d1f244a676525000379ff8ef3fe),
  (0x230b8f716aa8c91463fe4dd3aaa241a514a18c719e2581e09506a27c07803, 0x460061392a06848d750d822ad5525),
  (0x8c2aa91c99228c644a28c7, 0x8c27b909ba99c5972a252765764fcafccdcdba01149400),
  (0x230b8f472648a31ff26e9d4a294321e31c678961880f05d03513e0b807803, 0x2306662d302b416a4c8225844925e18f527541dfce24d0554a91949400),
  (0x2309b442068900192364518a293523643c518cf0d83106c83a1ae03c06803, 0x118333105a1c2d33d25aa676fe8c41121868202fe05aa5077a420fe6a909c6ce59a22eb44ea9c6a912372df5aea429cb4e4c0695134d404d878c5e8f104a3df806018066a380eac7c1359f0c55190a0ffa7821885c028024041281d406d4cd5f3833842c540786643b48b0dba010454012928001bcffc779ff0a73fd),
  (0x230b8f5acb515522757a8e4c923528c4dd0fa0d28a5d4eb0a319e2581e0a119a4286103a06a04c0d803, 0x2309679374c8445e62a853144b46b280d5831e4fce15311c49a0949400),
  (0x1185c7a27506640a29d619a2501d003, 0x23019b1cc34a178118b2bc1c1625e0968d6),
  (0x1185c7ad457a64467835, 0x1181f90e851b20d29759618e264178379ff8a73fd),
  (0x8c2e3cc914626e9d4a29750dceb0eb10e14633c4b06c1880f0148a119a3081d03502606c07803, 0x8c00be730d28e44c72caf07126a5625a358c7a96280d5870a99ee2469154a952bb2e55a63804201ddc5a64a0b18743a3e4894ced6aa86a3326146e5be7f35496482dad73d75a27548eccd9f38339b74022928001bcffc779ff0a73fd),
  (0x230b8e5aaaad13ad33246c89bacd52251468bac19e3081d03502a06c07803, 0x2303f425408452253adfc32dc381a3572e851a01b16cfa4a04a94430d21729ae7f2364c746b0974d45aa9a682c61dad99c09905e36e804525000379ff8a73fd),
  (0x1185baaab4007fca1bac19e0d40d803, 0x1181fa12a04229129e6fe1a6db4bc22e9ed38703487e030a340351d99b09905e36e804525000379ff8a73fd),
  (0x230ad9556af500192322a44a28d17589686783a06a06c07803, 0x8c25e1174f69b694f43e33b70c686a43d945e027a8c0521712a45054bcfe46cb732e012de788dc30d1d99b09905e36e804525000379ff8a73fd),
  (0x46171cb5555ad3400648d914626e60d669451a2eb12d0cf12c3081d03502a06c07803, 0x11825485c0279410181786770fce322e99536cd546e670c7f3d1953799236d4b12d1ac63d4c16b992a3527544aa5caecb95c59edb891a451e32cafccdcdba01149400),
  (0x461400648d91466229d4c19452ea344373ac4b4758870a319e1b06202919a3081d05206a06c07803, 0x2308f4b8b2e535ddbeaec9f8c76a5a373405ae64a8d35444b5cf1fd27f552a62b2c88168976ad335771aa5a27939c9a6a004a3bd2f4788040d784a3e00126fe074e080180615f99b9b53354220c80f0cc8769161b74022928001bcffc779ff0a73fd),
  (0x8c26d1081a2400648a293523628c360c407403c06803, 0x230a3d8100df5a25dcb4cd61c69fc83a70588687a04801c010010074570083f00cd4c8283ff0c006f2e6138ea81152c0218183f53a8084c3a331394659808c904aa3209ad083678a8c4e9e21aa5235a9046a3591b126d19dea4333574655380c86bd28aa308441901e1990df22b36e8041bcffc779ff0a73fd),
  (0x230a383686890019328a1b01a003, 0x2309cc44343d5ae8b200800803a2b8041f8),
  (0x2309b44206890014526a46c5186c1880e807803, 0x8c29eab5bb84ea75f10cb5c189684099ba412021a58f5e33dad433aea466a710126fe074e080cd4d15e9a9a0b1867163d2874774a29379af07246e0e64dcb28c8a9980a03d57e66e8eccd8d18319b74022928001bcffc779ff0a73fd),
  (0x230b8d7f89d463827, 0x8c23606722495e9e69a8b1c57e66e6dd008a4a0006f3ff),
  (0x1185c7ad77f831c62027, 0x8c112882b3310b58f2d33d2),
  (0xaf51c2a226207c7a005, 0x8c1a006217d08508187812c),
  (0xaf51c18d5381f406005, 0x8c0be81e08fcc440f080943),
  (0x1185c5abd470a88c693f0fa07c06005, 0x2302f887812a25ea702a8a187914729b53936a66a39b77cdba01149400),
  (0x230b8b57a8e0c82a20d82109f87d03e03806003, 0x8c051c3c82d94d4a18ac5b510084e0c045801a9d094d4b3157fe3b48b0779ff0a73fd),
  (0x2309b44206890014526a46c5186c1882301d003, 0x23043e08cb305341966326f07a27fa040c11108b62b179027093802231060b5e5eb328c084f2353255ae6808dd4ed0544aad335771aa6e1e9ef84925e18ef3d5765cae2d4d80e2c2a72d3a138da2e0cbc53f64da82f1c439dda0c87e15077f19107270a69ab54cec0c037a9e98700839ce24d04415940126ec35d1404f2231fd44822488d18110440222c051152a888e04d67c433a786278a82c40d12c8201b103c121fb80d53547666c844190dba010454012928001bcffc779ff0a73fd),
  (0x230b8b5a6d5ca42353045151897012e09c1a82106603804003, 0x1182e301d38386c8c80246fe0e1068ae646970e8d114ee02321f04b7a5a7f17b500f9e7ea715a96d1a9a0cb8b6602e14d344422d1724501e89fefe82ec0c03793c9d3158b6a301f00204c90ed22c2928001bcffc779ff0a73fd),
  (0xa28d107a05409803, 0x11801bc6038481844f0813241bcffc779ff0a73fd),
  (0x230b8e716b55552264728dd1a94628a8c43206c04e0d41083301c02002003, 0x8c10f8232cc14d06598c9bc1e89fe8103044422d8ac5e4141b7c9fc5f5c29a681806f2fd64a4f2231fd4480c088204cddc313c54365c603b53e0201de048dfcae6a809553d09c24e7f49fdaa69816ed292f5a54b44bb4c093a9ff2745064f651c8d4677a90df22b36e804525000779ff0a73fd),
  (0x1185c738b5aa8e4c91450c833c360cd04e0d41083301c02002003, 0x8c17181b3c541d2278c46ee0201de048dfc1359815cc8d1190f8229dc13f8bd9fa9c5319378d4b68c4422d97245040818316cd280c0378ac5e46ae5ce13849c6051e0a0dbe5060fcd534c0b769497ad2a5a25da1a12bdc29a6a9a0cb540d54604278ff83c02c08d7f4fbc3d1734832e7a1d4e228aa7e8bc14d1995f2353255ae680894ed5548d20409922928001bcffc779ff0a73fd),
  (0x230b8b5a6aa15ca35304511188a304e1445781a01c07402003, 0x2305c606c8c807489e0e106808077970e8d2b991a7ea7114406208c87011458ae1cefc9e58513835826628eaa466c4422d9724500813241bcffc779ff0a73fd),
  (0x8c28dc9c2b9304a890f3e24622948508a04e08407008, 0x8c217a4d3cc1fc96c8967067057ea0eae313751086c8c80b0e3615908c1c20d01237f2f9dd45c3bd8ae67690c899214f2a6d4cd44c82f1b74022928001bcffc779ff0a73fd),
]
private def learned10 : Array (Nat × Nat) := #[
  (0x46171ce31c5ad75aa8e5542243241906786c19a09c1a82101c02002003, 0x23069d2731997065b2aa0d61fc8a99380767e40f44255090e8f72a120e265362f801cc44036819541158bc88bc14c0d15e232d9c56db4013849d6b969ad12ed05c5c45bb4a4bd695234d2c3fe59c28be48506d698118326e0d6302754a1aa003011636a66a3ac1881e1991b74022928001bcffc779ff0a73fd),
  (0x3041b82d005, 0x8c0a8404037cbe79003ab8c0786641bcffc779ff0a73fd),
  (0x230b8e716aa1121440d809c04005, 0x11808b00511890cef30711901b55109c1ac2a91990b0e369cb4e8091bfb832d92b9aa0fe42f5509071fd0cf45e0a64d3501f0080a8e0ff5ae5a62504600e2b12d12ed469a580c16bcff9670a2f923023064dc1ac616511b53351320bc0f9a10769161b74022928001bcffc779ff0a73fd),
  (0x8c2e18da210344a110018228a4d48d86c18823002803, 0x8c2a881b23202c5ec83953c145f442836f8779ff0a73fd),
  (0x1185c738b554898da210344608a29352368c46786c04e02002803, 0x2305c603a7090d9e2a3009ac624483fb34d70aa8c048dfcae6a81fd0d05a25daa80d24ff93a28327b19dea4410cd06107e88a0fa2882342f04640b12a094118038ac40c16bc7583109905e0813240f9a10769161b74022928001bcffc779ff0a73fd),
  (0x8c2e39c638b5aeb551caa84486d1081a232446c320cf04e0d407003, 0x230a7114527543a13c60551d17829a353255ae680894ed5548d2133131286a8a00d50c653ea0060180d4f6c079d34204c903c3322928001bcffc779ff0a73fd),
  (0x230b8e716b5d6aabf57a8911b9b4344648d918328a46c8b82706803802803, 0x8c28deb44bb621a1e8103643fe9f0018eac020fc03a703024dfe1ab4801c2078c2c9f1158ec1831743678a90ad0425da7e312255478db2a11ee241a4c4d49650584ea1d09e24e4721bcffc779ff0a73fd),
  (0x8c2e39c5aaa528a10c91fe304a890f1455401b8a089718a0d00f003, 0x118032d4d3b80f44ff114ae62b197d3f8be8a2fa20a82d2e14d34bf2b40081f77f4f0c181d5002a2b81e38e27905001d1e85951d082b9204d63e1a51ccbe79003663f075718d53c905282f842c542928001bcffc779ff0a73fd),
  (0x230b8e716b5d6aabf554af512237368688c91b228a46c8b82706803802803, 0x46036b024ddc0180841328f0b2a3a0201ca1a12bca074f82c40b189e2a0eae2c1b31f06d54a3fa1a0b44bb4ff83c29ec4a43a3dca4c2414183f102c11541a080703f49f65010ac9f185a402eb47c4a3e286a7b831e45c6055244c82f0df22b08a8021bcffc779ff0a73fd),
  (0x7f8e18c128031c5a032028, 0x1184d2a2d926b571646aa2fad42db8bf592949400),
  (0x46171ce2d6bad557eaf51ca24368688c91b228a46c3211704e0d007003, 0x2309992cf0a98b5f147bbca5aa792170bc90d97160e83780829082754c189cfcdac5f9a98bd88ce984fcee022b23cfd4e298c9bc4081822211785635744334b2cd158862120330d82d12ed0300dea6832d0b064b8534d30213a7fc1dc7d3c00c07771e8b0cfe9635052c98281113d98d65cb15c6169006056705c3ec5b8804350fc01e1e20381f201000801aa5a332be46a64a8c48516b9a02a91a41d1f8a29417c2162a1b74022928001bcffc779ff0a73fd),
  (0x1c72d55548e4a2175, 0x4612be466318b5cd01129da949400),
  (0x1185c738c716b5d69aa8270608ba8a50dc5c54513e18609c1086901c0209d003, 0x4611ee43aa84a848388403b3e00730308bc222710fd64788a76345e0a64cc51d1995e2d72d356df108d3c88b878f8a73fd),
  (0x8911a9fa2e65c49e013, 0x1181524987e6882c08),
  (0x46171ce31c5ad75aab4d1caa8448aec9c182288294638640da30c1383201c0c002003, 0x8c241ca83be1f029290c6f304d6582321c0998a517cbec2fdce28d4b4d6b95f2335500b0a800487480806f17041a0757160e232036aa79f89495105184e9b81c39df93cb0a2706b0aa553855058080428158d5c5cb15c330d801e1e22dc23c0a0444030020040020858a81bcffc779ff0a73fd),
  (0x1185c5aa336031c13815, 0x8c0de409ad79f090710c8a7),
  (0x1542bb46ca883206d0b44f813815, 0x8c1658099bcc4643810cef82662945f2fb0bf7388a73fd),
  (0x230b8e716b5d542245764e0d817514a5cc638640da4f813815, 0x460b2c04cde62321c08677493313a46657cb5cb4d1aaa9a1d1ee542aa4161c6c779ff0a73fd),
  (0x8c2e39c5ad75a6aa1122bb270608d80a50de31c3206d18a4f8138b50980389d003, 0x460870119d1a4cc4e91995f2d72d34689e27eb248bc42aa9ce57114ec03e80a5ee01281e01100c6d604d550b97348684af2e08340b102c1d5c58388c806cc7c115004779ff0a73fd),
  (0x230b8b5504e15c98214a1b86285916a0249d003, 0x230429272f2b0d095ee0cb641615ebf8c8103458a4cc51d4e72b88a75f2e4e9e3e80a5ee01281e0110858a81bcffc779ff0a73fd),
  (0x17e14a434460340420e49d005, 0x4601690103ee1515cc020f501c105),
  (0x46171ce31c5ad7556b4d542245764e0c11b0288294638640da3141383409803802803, 0x46120e5419fef8503085aab88a76326628e5cb15cb71db01e38e00eaac15908d5b7c417cf202e1e3e0d98fc36aaa8b282927dc464f2c289c1ac042c5436e8041bcffc779ff0a73fd),
  (0x46171ce2d6bad557eaf51caa84486d1081a23246c88d86419e09c07003, 0x2301db0060112dd8ae079d3cb9aa72a9558006aa20c16b817170ad12ed0941381a9ee15c9259ff2ce145f2427aad8c08c19af18126e0d6313a84616510c09d5286a9a451fb419aa438b3a536a66af9c19c2162a1b74022928001bcffc779ff0a73fd),
  (0x71caf11c992, 0x1184fc5c5972ad7391),
  (0x46171ce2d6aabf57a8e4da2103446488d86419e09c07003, 0x4615594466e66c4a856a9f0aa310954e710afccddf38339b74022928001bcffc779ff0a73fd),
  (0xe2954b5754418814805, 0x23007d01c5681158f05fc8248677e1331441d60c41bcffc779ff0a73fd),
  (0x4615aed5d1b9295466c09a06d0c408412805, 0x8c26c4e1944db890022313b510f40871e7cbf2b410a59b158c380703e84674008ac7936a66aa54194758311b74022928001bcffc779ff0a73fd),
  (0x16ba2526a30c1c803, 0x8c08b80601c44b7980889b351e27a4d42e0da99a89905e36e804525000379ff8a73fd),
  (0x2a33605f85288c0680841c81e, 0x4601f70102d20107b02a2b990a59b),
  (0x8c2e296baa9368608d817514a1b8b886d18a1886183404202002803, 0x8c0a26a22061c38e712ede7158c861e8f25a97c5232f8412de6116cc71b998d43f14e26a172a9425df0080a8e0ff03aabe88d578453b293355d542ab80898481358fa34f222f9e405c3c7c1b31f83ab8c6a9e4849bc78da99a89905e0858a80f9a10769161b74022928001bcffc779ff0a73fd),
  (0x1185b9ad75528911b9b05205fc870c520a0840a805, 0x46028c1541f8a21d180e2cda9efd370e3a4429e7c987e721ceea),
  (0x1185c52d7472aa49c1825466c09a9ae18e1b46285a04e0840a805, 0x2303a329f04c510518dac940551a63873638ba7b47bc900321a7b7324546aac2dc4b421f8a722313d3d4a865f1508812ad90c6f57c0de4a39bc00806c826b2c1190e48eccd94a8329b74022928001bcffc779ff0a73fd),
]
private def learned11 : Array (Nat × Nat) := #[
  (0x8c2e296ba395524e0c12a33606b86386d18a1885e85a04e0840a805, 0x8c248a8d44edb99b1a22fcf70c5184c2fdd460738aa0e41041c4a21e800828f17e568214b36099bb40e07d08ce801158f44cd588da99a8e8fc552a0ca3ac188dba010454012928001bcffc779ff0a73fd),
  (0x230b8a5ae8ed55a395526d09c1823605d4528c72e21b46286217a30c1383404202002803, 0x1182bc0b35b713c0b96a24242b1aba1f7ed130bf78b649a199ae1ef0748820e26aa412041478bf2b40266ed0381f4233a004563d133144542ac66b3ff82c38d99a73a0246d60eae2c36ab01b53351d1f8a3ac188dba010454012928001bcffc779ff0a73fd),
  (0x46171ce296aa3b5568e5549b4270608d820c14a31c368c517a30c5d82706802002803, 0x4600d9020ab609ad78d67ff10274521914266a560091b5a040c132c17c0eae2c5635706cf1e0ccd6649c2550d82122131243a3ecb55590b962b8607542dc76c078e385282f842c5436e8041bcffc779ff0a73fd),
  (0x8c3111c72d65aa6d0c120c24e9f48682904002402803, 0x46117d2fceaae137f93f59b88ce800c18bef7009545011932c7b40c2822ca8e8452ba0b06af0d1486199acdaa92692709503820d16cfa51098922337743a3ecd6cce0da99a9b74022928001bcffc779ff0a73fd),
  (0x5b3101c32d146ea111a29024e1914601e, 0x8c1cf2dacc74f6637aa4c600c0ad1174b00bf8913732f3),
  (0x8c2e396baa95766089a1272ea1913e9310da314148270401e804803, 0x8c22fcdac940f63ab45d3da0c18d0dcc914bf738a3556759e49cb5caf8f789ca3313a709bfd0fb7bd3f59ba22de8505a48a3b359ee012a8a0231650de0715ac4674008668847666c6d4cd4758311b74022928001bcffc779ff0a73fd),
  (0x11851caa946c6089a81e, 0x8c18f8a2a1085951d08a57470e6c61a29183335b37324552a0ca1bcffc779ff0a73fd),
  (0x15498226a23404803, 0x23051d0684af1640460b0af54563e01a2c60858a81bcffc779ff0a73fd),
  (0x46171ce296aa3b5568e554abb3684e0c11b0418510938a518e190368c517a30c5d82706803802803, 0x8c11fe5c3c841c20695a9252f88465e29141625785675f0d0ec022d5a899ab42d55660f025a9eb7ac853cd97274f04ca3d10d0949740b01e0110206be1e807803ab29b53351cdbbe10b150dba010454012928001bcffc779ff0a73fd),
  (0x8c2dcd54a2446a6c0b890c1861ec55803, 0x23024d818071211436a3c749bc068b861c4480be4a197cd0e67892ede7),
  (0x1185bab8a4728dc948bf, 0x8c212ea38d0d5298d38736352a0ca1bcffc779ff0a73fd),
  (0x8c2dcd54a244008d5519b02885d4b888c1861f4108690f62bc55803, 0x1182721b697808845e8ba7780601e1bc068c3c0c5210f2a9017c94440c10b56c25dbce7eb23d128c60a73fd),
  (0x117db9c3e5281689f059, 0x8c17e87aabe5b59862253bc),
  (0xdd16cb73552b451b9b44684d4528c70c85001493e15e03804003, 0x8c263adaafd1524919ea93051018b0f55bc2b21197ce7087e29c5fc48949847922be67c0de4a39bc02c38d81236b075c05174b00b87c20df22b36e8041bcffc779ff0a73fd),
  (0x8c2e39c52395528915da373688009c2a33605114093524e5d4528c70c8500b886d1180a49f0c316a1f4108690f62bc0700817e2b455803, 0x4611807c00e6e14bcc0c22a97f122505a4817a6754414628e343515084a94c69c39b1b7357059e648b5caf919ab73712d052a0ca1bcffc779ff0a73fd),
  (0x16ba2526a30c34803, 0x46045e0300e22226cd4789e8a73fd),
  (0x8c28e554a36304a04528c70524f84180e0102b455804, 0x4604253d5ff215abc93e2a73851802f97d820afddf037905871b261274040378091b5a861c4510518dac9401d5c5b873638ba73a7bc9003679137324536a66af9c19d4a8329b74022928001bcffc779ff0a73fd),
  (0x46171ce2969a39552aecda200270608d820c2884d49397514a31c321402e21b50313e18620c138b50fa0843487b15e038040bf15a2ac02003, 0x23014628872d70e3a09f3fe0bf73817c4230ad24248af982c38d81236b6aa49a0eae2e2d9f486cf1e8862e0e146009384a9d008151c0e2f801cd1098901845e1057eeb555c8444d91309383f626e88d5c51aab9826b2c5962d4229d94464392a11444fe284d6cce0da99a9b74022928001bcffc779ff0a73fd),
  (0xb5d51a312bea2885821, 0x11833b50e50c90a7a0),
  (0x1185c72d76b28d551a902ea5c8af90b0422bc56803, 0x8c1f1516cda1a98e743c0c570c518a255d517829ad710c52a0ca1bcffc779ff0a73fd),
  (0x46171ce291ca2546e6d0c9182546830fe17518e23ca00c505242c108af17e2b403003, 0x11845c5b69b4b52f8a8ba62d16cda1b89b143cb5370d9bea3d5d9197c22d53126ae5cedcd5b51084ab54f2424de3c5c3808365c595c1dc0743a4049bb54a8328eb06236e8041bcffc779ff0a73fd),
  (0x230b8e7148e512a37368648c12a3360830fe18e2ea5a06388f0c850062a0621609c108af17e2b403003, 0x46124d6aa40116cda1b89b143c0c570c518d5c59144452a1c8a16a16dc432d78bf59282757752a0ca1bcffc779ff0a73fd),
  (0x888e28c1368544638b406405009c57803, 0x23045b2880c559644b0f4da22d926b571646aa412752deda85b717eb2552a0ca1bcffc779ff0a73fd),
  (0x22238a6e4889aa1825448794018e2d023c3214004e2bc03003, 0x4610a959e66516be28f7794b54f242e1c041b2e2c1d0e90126ed04eaf2d9c7f9b598a0eb06236e8041bcffc779ff0a73fd),
  (0x8c2e39c52395528951b9b4324608d820c3f8638939752d031c478642803150310b04e0845780817e2b403003, 0x1181bb4091b5826b25075c045fc824b87c535524d8b67ef174dfdb8abd44337a5aa3ec8842550e450b7331a24e47ad4c8208677e27f14554a23ca855e1f38338eb06236e8041bcffc779ff0a73fd),
  (0x8c2e39c52395528dcda1923046c1061fc31c4d0939752d031c478642803150310b04e0845780817e2b403003, 0x8c2adadcbe109378f170e020d97160e874809376826b252fe2768cc4e911abd8eb06236e8041bcffc779ff0a73fd),
  (0x1185c738a5aa8ed55ad3472aa55d9b44006489c182360830a212714a31c3206d18a30c5d82701c2745f803, 0x8c16bc43229413376aa120a0246d6a20a31b59281ec456075716e1cd8e2e9ce85eaf43de4801b3c89b992297ee7146aaf842126cfd2bc81806d31a264233a004563d0889b1266ae81e04b8b357813e8283110364f02e5020608aa0b015015e1e8f28402140ac6ae2e58ae1986c05910a01e1e22dc23c0a04440e07c80600400800400d5ac5d68f8327b6060b5c0b8b84da99abe706752a0ca3ac1882162a1b74022928001bcffc779ff0a73fd),
  (0x4615aeb551caa96ae8d4c12a3360190be0a305009c19803, 0x460872266274232cc1119b118c9bc70ca268103044422d8ac5e409c24edc480001118818078071190a222950e45100a22e2111321b2e30865af17eb252e56400eac7d4a832842c5408a8021bcffc779ff0a73fd),
  (0x4616e8dcd13c0d6ae800c08c72f828c6288c052a2c6182703e2bc03003, 0x118271d9206308845b3f591b15c7642709395c1dc65512e8bc159b69780020ff0300e2049bc1bc068c5d3bc51e3a090144a1e062b86513),
  (0x38e5528911a98226a5d5450c30fa0cc07008, 0x8c11901b2e301c20d03a7062e1f9a048dfc9849d15cde610084e8bc14c4b798094d405ae2184d42e5474fd92e8181113686d4cd44c82f1b74022928001bcffc779ff0a73fd),
  (0x1185c73746e6d6554a2481ad5d00235304510ba8c72f828cb80c505230c1387d0420cc0f8af01c02003003, 0x1182720fd6468884652b83b80601c40937828f1ce6a5b468bc159b697818d1196f01a316cda22e9de17f57f480a250f0315c3289a89580114eca4cc4e9128c629506514a0be1bcffc779ff0a73fd),
  (0x4616e8dcd422900d8430afa8b0d642857803, 0x4612f66d5a6f174158f750aa2eced8766ce87474a1e062b8651352a0ca1bcffc779ff0a73fd),
]
private def learned12 : Array (Nat × Nat) := #[
  (0x46171cdd1acaa9449035aba002708d4c11295465106397c1465c0360c505230c1387d0420cc0f8af01c02003003, 0x8c1e527bc2a9b598eacefbb8ba0ac7ab795176f312e818512b041a12bcae0ee0581d4058116049c1c4b798092a53075718429e555284b9350b95060fb0fc538994d886c8c82100f0a381c5f003988806d070834061140b87349735816e25a06d4cd47583109905e0813243b48b0dba010454012928001bcffc779ff0a73fd),
  (0x1185c738a5aeb4d1caa944a8dcda1923046c1061272d031c3214018aa29030c304e0845780817e2b403003, 0x230abe10849b2e48a07ea7100c03698d132119d002226c49989ea8e9fb36a66a3ac188204c91b74022928001bcffc779ff0a73fd),
  (0x2d7710db969a256aa5d46382918609c19803, 0x230aaf132e8006ca582321e8082919fb17151e39c6d4cd4dba01149400),
  (0x46171cdd1c52d75aaaad69b59472aa606b5746e888da2003244e11a982252a8cd820c28849cb40c70c85f0519700d8314148c304e2d43e82106607c5780e0102fc03003, 0x8c227a4ca6c54703888806d0308a05cd615b69b4b52da38ba62d16cda1b89b143c0c570ca26a2561111ac193e828278172810304550581b533552a0ca3ac188204c91b74022928001bcffc779ff0a73fd),
  (0xaa4be0a318a0cc0f8ae, 0x23085ca8e0ff269a8000849c4a2da84e5e436a66a264178769161b74022928001bcffc779ff0a73fd),
  (0x46171ce2969b59472aa51b9b4324609511b041849cb40c70c850062a0604e0845780817e2b403003, 0x23022817357c0300da7ec5a0467400889b131a41642289d3f8a293314436a66a3ac188204c91b74022928001bcffc779ff0a73fd),
  (0x230b8e714b551daab472aecda1923045109386419e09c07003, 0x8c2b0c09d5f950ac413e8282cd1564f02e5020608aa0b015ab0e8cb6751868507a7fa00840ab54c49b9ab6b572e72c98c6140f100e2b10b27d200c030079d351084aa34d2c815a62d534c0b769497ad2a060b5e0c9ee093693860c530d6afab44bb4ff83baa72d4145f242836b44d1a9a0a8951711006bc6049b8358c4ea11859443027545e19a9b53350813240f9a101e1991b74022928001bcffc779ff0a73fd),
  (0x8c2e2955a39368688c91822525148d8dd19e4f82c803, 0x118415a2e9c622edb687c6762820005e04615c37f0a0788db3e78653ea0060182f5a547fd3e0193dc06ad201158eadcce18611678602c1024e38a9c1b40d15e858bdc26df240b12bc51489068a3c2113a830274cda99a8e6ddf14a0be10b1501e1991b74022928001bcffc779ff0a73fd),
  (0x8c2dd155aa8368688c112928a46cbf0cf1880f457003, 0x2306db22f056140bc9174e30ae07784e1276d9f3c008950515ec81626987d3c01615086051e0105330d095e33bd48162629447dc194fa85eb4a8182d79ff4f8064f701ab4804563a860c5a1cdbbe29417c204c91b74022928001bcffc779ff0a73fd),
  (0x15598228a31460003, 0x8c14741a12bc591eb00638e05857a2c16000f3c201a2cf0858a81bcffc779ff0a73fd),
  (0x8c2e39c638a5aa8ed55a39368688c918224e46c6e86419e09c07003, 0x8c20daa9d62c9b7c93733631457b2e1a80c2c2a10c0a3c020a661a12bc677a902c4c5288fb8329f50193dc06ad20186b182f86640a0c18281b00ccd5c2b02e49eac50564232f9e400eae309378f06cf1551e32c312238a1ac4ab924b36a66aa541941e1991b74022928001bcffc779ff0a73fd),
  (0x5526406205a07a0d40d018, 0x11816f01812a0947c30041c04d3cc008227896b9536a66a102648769161b74022928001bcffc779ff0a73fd),
  (0x5526403706c1881681483b06a2b80d018, 0x2302da830116129a800083609a46a01053012d7320ed638da99a8ed22c36e804525000779ff0a73fd),
  (0x8c28ed55abd472aa4c92cd28a1b86786c188168148c307608457003, 0x8c178045d3701da5e9d09d85a93b272275d05860a1d0c212de748949d89a92b18f58f19dea46c49b8ea37c1447dc33cfc2048db4191d580600f0300de0589a4da99a89905e36e804525000379ff8a73fd),
  (0x118555a393244e1529b226e5144c0cf0d8168e90c207635c04003, 0x1184645b896837f4ab4464b08949d92a47ea1e8fc31d73245af001d3848cef52288fb8048db4191d59b7402),
  (0x1185c72d5476aad5ea395526d1081a23244e094acd5465149a91b14a1b8678c40522841d8d713e2b807003, 0x8c28f710d0f41da1001035f00800a0080101900c0075913624dc67b5b0e93d310a7955464b87402048403c134f300308fc25a34460ac82d12ed3fe9f0162f640f3bf86ad201158ea183168da99a8e6ddf14a0be0f0cc8769161b74022928001bcffc779ff0a73fd),
  (0x8c2e396aa3b556af51caa9368840d1192252b3551a9128a4d48d86e18c33c5083b1ae2b807003, 0x23013e2548f56fe196a44a740b1330cef5231c978d5cba0604eb144a711254a916cfa51299da233705aa6ec4d3cc168a3d8968d088687a0e8a74652659c203416443204146c0107c83274d00c71c0107880714882c2bd70d9beb1b2a89f65001c58b03cf08068b3c61ac9026b42145f242836b44e36309a35326e0dad6cce0da99a89905e0858a8102648769161b74022928001bcffc779ff0a73fd),
  (0x8c2e396bad5476aacda210344648a2935236374370c618a0ec6b803, 0x8c12ac5040185c1232554ab144cc41186e5bf87a0544c91389966793486553a0c09f46b2792918895b79ae37acf68b99ee5149d10e83c20b0773fe5dab451ec1d14eb7133c8867d004146c0107c83274d00c71c0107880515f80e29105857a8932941359e90ac9f87d95807162c0f3c201a2cf4220c83441802162a0409922928001bcffc779ff0a73fd),
  (0x46171cb55699b4420689002a328a4d48d86e07603804803, 0x46147204ca3d10d0f41d38181035f00800a0080101900c03c33208a8021bcffc779ff0a73fd),
  (0x4616e8b5d12200324518c19451a23101e93f18435c04003, 0x8c2956dfc6452a57f2252756e26f68d3ec9b67cf17cf931457b2160db4093848ef3fe),
  (0x8c2e39ba2d7476aad69a395508910019228c60ca28d11880f49f8351ae2b804003, 0x8c0b780c09504a3e60020e03f9e901632e5b69c619c9e88ba6545f3ec96b99298f27646a4ea8927640b134c3e9e0182b2c0414cc4b5ca8409921da4581bcffc779ff0a73fd),
  (0x1c73745ae8ed55ad3472aa0a318328a3183603c1860ec098ae, 0x1180458182da8020d8129aa809ad28fe46db6d38c3393d025ae662e9952d732531e4ec8d49d5124ec81626987d3c03b48b0779ff0a73fd),
  (0x1185c738a5aa8ed55abd4726d1081a232460c94acd546a44a29352ea46c6e86e18c33c6c83b1ae2b807003, 0x2305e63531142e12050d0214e804081847e8b65d0271b2d2a57f3574da4664c08949d8c75cc8968d1182b300414c08b5e003b59719dea46c49b8a23ee19e7e106475601d655689769ff4f80d5a4022b1d43062d0c35945aa6ee88c1b1b99c31372d454eb262793982527593c5001cdbbe29417c769161b74022928001bcffc779ff0a73fd),
  (0x8c2e39c52d74726489cacf364518ba9721300f06103b1ae06c55803, 0x8c121277af412a04297a5f086a2281397a1aa973c5b2e8141b664e86f51a992b574da44a4ecb5c30cc75ccb52bcc22d780264178379ff8a73fd),
  (0x8c2e39c52d3472aa10019259e6c8a318328a5d4b90d1130500620cd1840ec1a8d703602055803, 0x460d8c43d544451fc48926daa32b50581189552adb57e00bc33745e0a6dfc6462e8c92252755ae13edc4ded1a7d91eaf9b6d9f3c5f380c515ec95c37f0b06da049c241dacd1ef23f465f0888cdc56a9bab7338626e5a86dd008379ff8ef3fe),
  (0x1185c738a5aa8ed55a39368840d11925064dcc19295465149a9752365c84c06e19e3109f1d21840ec6b8af03603855803, 0x460bd90b2b2228be495192e13706d54eb3633bd48d893713e828288fb8679f84653ea0b23d4064756b3499c03acaad12ed3fe9f01ab4804563a860c5a36a66a39b77c5282f9b74022928001bcffc779ff0a73fd),
  (0x230b8e4768e4da1a232449c8d86419e09c07003, 0x8c11ea9552ad4894eb7f0cb6ae5d06392f0677a945b3e91254ae5129c621a1e8ca4c44466ee894cece13d28020f60083be0b0af56aaca386cdf03cf08068b3c61ace280f4b70a99e0501a49a7981d09ec02c4c40611cc4b468970af11813a64f02e5020608a80af15ab320e103d658dc06cf15542330a3c658624471331352863065cc2709391d18158d1b5f4c35ab206a369147086552682e2556dc59d2abb55a57a78683c239699abb5b33836a66af9c19d0883209905e0858a83b48b06f9159b74022928001bcffc779ff0a73fd),
  (0x8c311403803, 0x230a1e802002),
  (0x8c2e3d1ca751a033c4b035, 0x23017520cf624246ba0b8b95699e92d51f231e184fe9f790ea71144f521320bc6dd008379ff8a73fd),
  (0x230b8f5a48e4da1a232446c320cf0c43081382101c02003003, 0x4612e5716992aed4b11299dad31c05aa3f482c3050e86118eb99074e1233d67cb984da72f2a2fdce0048db53721317c4234664c20611f82c5ec8569123f9e8a251f004e3670a2f9d12d1a20c87e0ffa7c03840f0d5a401b3c54935218c2777114ec43122083451e1429d51d60c4264178769161b74022928001bcffc779ff0a73fd),
  (0x230b8f44e648a28a30d80f09f8c307609c09803, 0x11814a0de28c9d4f075891bca03561c29c12228d3269a8025ae644a2da98f0c706022caecb956551b0020d87167b809ad085605c1d09d802c4d109a76c62446abf33736a66a264178769161b74022928001bcffc779ff0a73fd),
  (0x1185c794518830d0a019, 0x8c27a4b4b331fd135a0a270),
]
private def learned13 : Array (Nat × Nat) := #[
  (0x1185c7ad728a31c62027, 0x2304483fb537),
  (0x8c2e3d69239324514370a30d83101e13f1860ec13803, 0x1183331054f72d33d2408180fe82ec562da8301160041b009ad0862ad18175a2129aa47f23684b5cc98f0c24246ba85ac790e8fd2d533b44ab420414c04c82f0ed22c2928001bcffc779ff0a73fd),
  (0x230b8f5ae8e4ff94518830c1a805, 0x460254060b7805d6884a3e598f0c24246ba85ac790e8fd09905e0813241bcffc779ff0a73fd),
  (0x8c2e3d69239368688c914526a46c678c40c44fc6182703402003003, 0x1183d4867a5e9447db41630e8747c91299dad55a54e5e549b9510010701fcf45269e6004113c4b5ca83b5a40d91900e54f02c5ec8a0db8145f3a83cb24190fc1ff4f824da4e1ab4804563a9b53351cdbbe102648769161b74022928001bcffc779ff0a73fd),
  (0x46171eb491c9b4344648a291b19e1886182704202003003, 0x8c1706dfc5dd2c5898266ee4fd62c810300091b588845e158d5c0eae2c3335d06cf2b189d889cc6e5c1978a0a78b5060fc848d750b58f2a0a2a5a67a4e14d356a99db893417f4f0c891e0d543c20c35a60300de4f274c844e91331312928001bcffc779ff0a73fd),
  (0x46171eb5d692372904e0a20a50c803804003, 0x2305faa6eb14706604b4cf49fd05d93caf93d57e4161c6c091b5a040c00ac8460eae2c5635717ce700d9e50199ae56797597f18d3de3147fcb39091aea253b94466e81bcffc779ff0a73fd),
  (0x8c2e2d1288e27c22c57803, 0x230582a7ee98552782e14d8212061a049b2265d006d4cd5088321b74022928001bcffc779ff0a73fd),
  (0x230aa844a4e0c118e2d01909f08b04e05457803, 0x1184e95c5925abb15d572294ad2dacbf5928266ed2650e22356a5c496a3e70671d60c41bcffc779ff0a73fd),
  (0x222b8a5a8aecc11b031c5a0320c505009c0f803, 0x8c2412a82299aa926ac40cf8b66be6f1646122cab5716441637ad42db8865af17eb254220c81bcffc779ff0a73fd),
  (0x118622ad444a4e0c11b02d031c320c527c22c1381503e04c57803, 0x1183a00998df08c6ed414a4409d6ad5c925b8b3a5712710aecdbd53ad518caf536a66af9c19c758311b74022928001bcffc779ff0a73fd),
  (0x118622ad444a4e0c11b024a5a0638640da3142d13e18609c0a83215e03802003, 0x230061a0492284a614884c61c15faa6ea210ac8465f3be15c925aa15527167b8e24b521389faa71be41e118431bd08403bbe00734140e009acb10e89c01845e1190d64ca6c444ad60661b00502260403800e07cabf33736a66a10b1506f9159b74022928001bcffc779ff0a73fd),
  (0x230ad444a608638640b40a40a805, 0x11846f55c92597ee707167b85f150a1389f932e800201b2f81bc846376a0a6ef57e66e6d4cd4758311b74022928001bcffc779ff0a73fd),
  (0x46188ab51129383046c0a11252d031c320c517a1689f0c304e0d00a8af01c02003003, 0x11840a553ad5130bf71110d6634001040730820e211965804147813ad70035ad0607521a87e0da99a8e8fc536e804115004a4a000a73fd),
  (0x8c31156a2253244e0c11b02ea5089296818e190518c517a1689f0c304e0541c0af01c02003003, 0x118116c270938180700041fc82c6e95b6d038b3a5112b58aecb900829601c5622f5a54ae34b8182d796eaed0d4f6c0cd6bdf383383e68436e8041bcffc779ff0a73fd),
  (0x3725ac608d81680c80a103027, 0x118492dc59012b91f5439142ad2dac865af17eb25),
  (0x46188ae3db92d644e894c91383046c0ba9252e631c320a318a168618bb04e0541c0af01c02003003, 0x8c17eae0cc61375192209223a00fe15908c0c22f17cf090ccd6aae492cb5362b8b3dc56de102226ca1389facb221265d00751bddf037908c6ed04eb62800d6502288ad35b017582659abc0a04a813c0b857e66e6d4cd4758311b74022928001bcffc779ff0a73fd),
  (0x118622b8f6e4b5913a253686489c182360510528c70c828c6283c1862ec138c101c02003003, 0x2304532a120958851e432d78bf5929ba19d04cddee22c29058dd2a919b56cd8ae2ce955d9720141835a5630d51ae15c35b96a6b5050360812bdc3335713c50015ab645cb9a4b820d122be60711900d98f82c38d86cb8c0246d6f9c19c1e1991b740208a8021bcffc779ff0a73fd),
  (0x894bf0a518e0e4128ae, 0x23085ba0a157269e600205a44b32185465f36a66a264178769161b74022928001bcffc779ff0a73fd),
  (0x4615a88955c9294181b861803, 0x23089f9329b17c00e62201b61398c018450705e565cc6e9398dca2109536a66a3ac188204c91b74022928001bcffc779ff0a73fd),
  (0x230b8f6b24e15ca0d2885f85297218e3146182704209411803, 0x2304daaa72d4265d00e24f044643e88845d4fe2f6aa466da97c52c428f0a82d25c91422d9afb8536037462802055c0c03842478e36a66a844190204c91b74022928001bcffc779ff0a73fd),
  (0x46171e895111351321b90306b1860e501003, 0x460f2b7066309ca8ce1389facb2213a00fef801cc0c22e0889b2),
  (0x4614768e4da1a232433c07003, 0x2308b69724503f4eda0601b44563d0889b1266b6e1a12bc16045a00359408a2225bcc049529ad35b544212a4d42dd05adb0ad5b456df10e2ce95ab973abb2e4044c24080bf4be790354f24571e465c3c7c1b31f83432024de3c1b2e2c1dad9b7137f44659e894ced6aad4235245145f242836b4c08c19af18128e1084dc1ac627508c2ca217cd1e50d69c5c4400c15a00c0ea80787880300280559e6e6806b5cf5d689d545d3fb8867f2e356748c849924e6c0c50ca090fdd1d99b1b53357ce0ce3ac1885282f89905e0858a81026481f34203c3321da45837c8acdba010454012928001bcffc779ff0a73fd),
  (0x1185c7ad544eb491298224e4cc310260422bc07803, 0x460c737066309c26351073685e4550c46065fc5b8fd3b681806d1158f42226c55c925820304265d02e2cf7046437426fd15920b81a12bdef02a02c08b1712a424a94ca080187c3293900c04d42dd04815a00359408a2282c7015f99b9b53351d60c4264178769161b74022928001bcffc779ff0a73fd),
  (0x4615a8894c113424e4cc6386204220007803, 0x8c18e6e0cc6138812a20e6d0c4c2a5fc6f55c925b8b3dc84dfa282bafdef02a208051170ec208985c4563d08668857e66e6d4cd4758311b74022928001bcffc779ff0a73fd),
  (0x1129350d609807803, 0x230740a080511190dc2e28ec779ff0a73fd),
  (0x44a30c17803, 0x23085ba0a0702694a6061138490459b53351320bc0f9a10769161b74022928001bcffc779ff0a73fd),
  (0x44e895061352660b807803, 0x8c2b761a12bc12020181183189d8450c61cdba0106f3ff),
  (0x22744a4d4998c51860b807803, 0x11800280937600638e39594609ad180f3c194318330095e1a56ec624408243f50300e082d6f42162a1b740208a8021bcffc779ff0a73fd),
  (0x11856a2253686089a13318e20007803, 0x8c2b74493178303aa01e1e200ab3d10cd61088320a505f0858a81bcffc779ff0a73fd),
  (0x230b8f5aa89d1298224e4cc310260422bc07803, 0x230adcad13aa7ce0ce1bcffc779ff0a73fd),
  (0x1185129b42663146188207403c05803, 0x8c0edea20a313f8beb871d06aa49a5f91562d9f4b84ffb0bd33910bfcd3e7f62213125a25dae357009262f06075403c71c01802009392082bfa40d06c81030569adfad4fcf51dd9e7fbc645d609bde05415409aa30149040288ac4342800a02e28ec5951d0684af0d91923139f81243501806d30226a233a004563d0889b1266b7c0b56f0fc7e507e16d44a674d6cce0da99a8e8fc51d60c429417c2162a1b74022928001bcffc779ff0a73fd),
  (0x11851ca245767c0c11347c04cc3208d04c084120ad, 0x2303b7a7f17e510518dac941c27fdb873638ba73a9f3f49b9922aa714a46a2767b1858bf4333e706752a0ca1bcffc779ff0a73fd),
]
private def learned14 : Array (Nat × Nat) := #[
  (0x8c2b651ca245a2aecda1384687c0c11347c0a389988d04c084120ad, 0x1184b022e98eb7331a87dfb4e24e2153969b6ac704698cc7b39e0bf739aa4e6e0c6b84493178303aa3e706714a0be1bcffc779ff0a73fd),
  (0x46171c8e5121b43244e11a1f03044d1f028e2662345e82616a09056803, 0x118452cf630b2a6bfc0c5648209ca01337628a023024010018e380fae1ab924b315fc8e2ce95679272d72be576ab4f9c19c5282f842c5408a8021bcffc779ff0a73fd),
  (0x11851ca24368648c11342ea4cc6e85804c03c05803, 0x8c18e07b4014303aa36afc10c4c2a078788f549797f18d46a48801567967998a253b95ae7af174fee219fcb8d5c47c9f562eb04def02a0aa04d5180a45001405c51d8b2a3a0d095e0b022c110aa8929934662747bc4e56a89e14313026e0d4233a004563d0889b147666c6d4cd4758310a505f0858a8102648769161b74022928001bcffc779ff0a73fd),
  (0x46171e890c11ef0de19407803, 0x2309dcad52cf44a00a4dbc60a00280b8a3b0d095e0b0bf8101810a505f08a8021bcffc779ff0a73fd),
  (0x230b8f44e89062821, 0x2308359372cf284f06b54ee4379ff8a73fd),
  (0x230b8f4486085286f18e3143108204c08407803, 0x460a3b0d095e2e014016a0e140e9f4246ba50c6356a99da255c72fd0cc18d718f6636acefbc3d5f348d4910fc4a3ad73d75a27548eccd9f38339b74022928001bcffc779ff0a73fd),
  (0x9c9820de30c07803, 0x11812bc3451d82c44e1700a00601bca078c14306b07cd081bcffc779ff0a73fd),
  (0xc114518e30c07803, 0x23051d8684af1700a00b1138a074f81806f07cd081bcffc779ff0a73fd),
  (0x230aab44c8e55d9383045109a98104c13007803, 0x2304c190005753e09e4e0d61c496a2a6e837bc0a8a330bc5c51db87363175a3e1a2918bc278b732450d5a582321cd1a8c698d18e52a0ca1bcffc779ff0a73fd),
  (0x8c2e396baab5764e09aa7318e1ac1301509803c04003, 0x8c18725b8ed91995f0327b65ae5a61ab4e91a278a7297e2f1306409d050d81f90005753e09e4e0d61c1897b892d47c1dbaa9ba0def02a28c0521190dc2e28ec779ff0a73fd),
  (0x1185559383044d45186a18609804003, 0x2301831383581190dae24b50281e22a70b92f5a56a381c49a52996e7f506474e080bf80c22709208b2d94880b12bcda99a89905e07cd083b48b0dba010454012928001bcffc779ff0a73fd),
  (0x46171cb5d55abb2706089a8c71463146182604213007803, 0x1184b65fc743382c737bc0a89c5730464370b8a3b0d2b9a049b980300886075414a0be1bcffc779ff0a73fd),
  (0x8c2e396ba393244e0c114426a5d4878c71463141e0c304c13007803, 0x8c05304e0d600714db892096a94900b12bd505b206886e514046232cb45941493e2f415c09c2e2548a060aa255cb2fd0cc18ac9013376012008175a3e1a9ee0193a680638e03eb9cae492dc59d2aa954e576ab4b4cd5df3833a1106414a0be10b150204c91b740208a8021bcffc779ff0a73fd),
  (0x461472890da1923044cc6e8a518a30c4105807403c05803, 0x4615c80c0ea807878802acf4433f971ab9e43227cd78c09435ca094138b54b3c506d689eab626eb924cd714b9430824040189e2a0eae2c364649b533514a0be10b150dba010454012928001bcffc779ff0a73fd),
  (0x8c2e3d6ba7528a31407803, 0x4613d25a6372fe9e19053c501e1e23900c2015679091aec433f90858a81bcffc779ff0a73fd),
  (0xe396aa3930651462821, 0x1184c956b9a023509d550f08829e30a4a0006f3ff),
  (0x1185c72aa47260d6690f, 0x8c213c8747b11a992aa0efe5ae680e24d04a4a0006f3ff),
  (0x230b8e472c44c194521e31c62803, 0x1181bb009005826b4749d950aa574c031c701f5d2596440b4cd5d08832042c5408a8021bcffc779ff0a73fd),
  (0x11851c9b43244cc6e8a518a30c4105807403c05803, 0x1181e0c0f0f122533b00ab3cb55746219fcb8d5d461c9649c92c43451d8b8050281d3e432270624408243f505889c0601bca18c19815d0446b8210b1501f3421b74022928001bcffc779ff0a73fd),
  (0x11851c9b4344648998db19e30c4103a01e03405803, 0x8c2a42b5d488a23ee2a95d34e6490b2b4595b6d038b3a51a8bda74b229c69d516ed47269a80503a7cc0ae52badb2311b6e1397a8fb6daad0db8129a3c432270624408a153c41e5920c8eac121fa9ff4f800c71649b49c0c0379190d92658f4079dd835690142ca21158ea18316861aea8a29150ac09236bc74674710ca99436a66a39b77df38338d106014a0be1026486f9159b74022928001bcffc779ff0a73fd),
  (0x46171ce311c9b4420688c91832525149a91b28636c6786a1842e81d02604203c06803, 0x8c2a42b5d488a23ee2a95d34e6494b2b4588674f2b8dd81a8bda74b228193d90c4886269a805eb6b8272f51f6db50a100625347850a9e1ff4f80d5a40309ddc453b086075436a66a3ac1885282f9b74022928001bcffc779ff0a73fd),
  (0x461368840d112928a4d48d8a31880e807803, 0x8c29f07fd4d43569008ac750c18b439b77c5282f9b74022928001bcffc779ff0a73fd),
  (0x8c2e391c98328a31c6286a06802405803, 0x230376026295024010038a6c5d68f83ab8b0d4f761b19041625903661261eba80885588674f03e68408a8021bcffc779ff0a73fd),
  (0x46171ce311da39368840d11923064a4a293523636c6786a1841801d02601e03405803, 0x4602bd058958068b4c2527319c89113d11231576461aec0a08010a0ea40c9d34031c701f5d72812a42e21fc2162a04099236e8041bcffc779ff0a73fd),
  (0xe396aa393065146281d, 0x1184c956b9a023509d55059e828b54a4a0006f3ff),
  (0x1185c723b4726d0d11923064a4a29352362946d8cf0d43083003a01e03405803, 0x4615315524f8511f688403c2a10a33624dcae3760193d90ce8e6024e2e4d3500cf6d817adae0a1006b436e04a68f1ff4f8142bb0162f643569008ac75186bb6180b0565785baa04503407e96010c0c1fa9d404204abb4e2ce95078472bb55a5a66ae6d4cd4736efbe70674220c829417c6f9159b74022928001bcffc779ff0a73fd),
  (0x8c2e3cda1a22525149a91b1840e807803, 0x11836e050a9aa0f2c93fe9f01ab480613bb88a7620c0ea807878802acf2d13aa8867f2f9c19c758310a505f0858a81bcffc779ff0a73fd),
  (0x8c28ed1c9b434464867803, 0x4607b8064e9a1ab47c0f3bb8ba732186bb0049bb050a2790430c04c52a2e22100714d8202fe189e2a0eae2c1625786c8c941e11c605771699abb8d5dd14522a15a310935219190d92653621a28f0a14ea8889af0bd3323057589849a80a03d0100780e011c4002580d5b81b1a4a6d4cd4747e28e4ae04220c83441805282f84099207866437c8acdba010454012928001bcffc779ff0a73fd),
  (0x8c26d1081a23044a4a293523631007803, 0x118513c821860202fe05895e1a28f060ae48c4f1526db5a1b232450aec03804736a66a0f0cc8dba010454012928001bcffc779ff0a73fd),
  (0x46171caa91ca002362882d8c21060bc04003, 0x8c069241023d5083f112aa5505b7c9f303dc29a6bfb08828df4c369c704139281237f2b9b6c8bc14d51884ad73407126823a3f146f9159b74022928001bcffc779ff0a73fd),
  (0x1185c7239400648a398228a46c610270a603804003, 0x2306db15c37f45e0ac049c722e9c63733861b5f4d0fc395c48d2147086552bc0162f705148988042f0ac84662be54be7902a706d19411a1b3c55b66dc936dad05895e312208503ff068a3c36a66a3441806f9159b74022928001bcffc779ff0a73fd),
  (0x8c2aadb7a39550800a394514430c19812, 0x2306db22f0562b81df174e300112a37338687e1ca0589a5c48d20d10600813241bcffc779ff0a73fd),
]
private def learned15 : Array (Nat × Nat) := #[
  (0x230b8e6de8e55420028e514520a221630c19812, 0x46026b02c4a8fecd3401077b84fa22b9b6ca0c1f917829aa0a2a5ae680e24d0554af10409922928001bcffc779ff0a73fd),
  (0x8c2e396aaaa472514520ce21630c19812, 0x23012a01626b0041defecd34ae6b9384fa241a1eea0c1f917829aa0a2a5ae680e24d04688300409922928001bcffc779ff0a73fd),
  (0x46171cb551ca0028e608a286e2f83389f90b1860cc0d003, 0x23009384e5e40044a82b02e40b134aa95e4142bc6a9c1b5b67cf136f921457b41615080822797cf200757186d4cd4204c91b74022928001bcffc779ff0a73fd),
  (0x1184da210344800a29352361bc360c411809c1a803, 0x11841f9416df2a155270a69ae24d04d74503fa89055111c433a780937f0a153c189e2a0e23211d99b1b74022928001bcffc779ff0a73fd),
  (0x230b8e472800c91473045148d86e2f83381385306603804003, 0x230af281806f2793a642274860af0ad33574220c81bcffc779ff0a73fd),
  (0x230a39368840d120032451cc112928a4d48d8ce0d831046003, 0x2302278105420300de162f68604890a2f9d5a2754e3579c2b21197cf200757181b5798121fb80d5df0a0788018060182d78327b82f5a54f9c19c204c903c33208a8021bcffc779ff0a73fd),
  (0x230b8f5a48e4c91ff28a1b85186c1881686183b04e0d419803, 0x23013422533b02c4a8b556940107001044f076b480601bc9e4e98409922928001bcffc779ff0a73fd),
  (0x11ca0c3f63186100e, 0x11810bc404f818aec3),
  (0x8c2e3dc5ad6324b38a3a751302101e8cd02a06c07003, 0x23051127cc0f10085ee14d34c5a57aa120f7f61d4aecb960e041b8b3dc2100ee7429ce1387021d1f244a676afccdc688301b74022928001bcffc779ff0a73fd),
  (0x1185c7b8b4726496720f28e9d44c0961080f40a89f05c06c07003, 0x8c1ab0a028d1c29a6acb2227f61d2fc81e84925e108a1731e1847402010e8fd21235d5aabd632932c6883009905e2928001bcffc779ff0a73fd),
  (0x46171eb5d1cace28e46cfd8981080bc07003, 0x46134d7f650ce1303dfa049a7cab122553c2010bcc579b18f0c23b412e8747e9091aea1f1041320bc525000379ff8a73fd),
  (0x230b8f472649672a441e51c8d9fb2662604203b05e06c07003, 0x2300419d093683a1d488ce09fd9a6b84c0f4f954a2051ad5d9729120907167b887c9ce1387022533b5aabdaafccdc688301b74022928001bcffc779ff0a73fd),
  (0x47251c4c0a30780ec0d803, 0x46007743a1844223a4c75cc8ceba91320bc1bcffc779ff0a73fd),
  (0x8c2e3d6ba39324b39079474ea46cfd89812c2101e81513e06c07003, 0x11857b016af6b893e2),
  (0x1185c7a274726496720f28e9d44c0961080f40a89f05c06c07003, 0x118438d6551b2a93413a14e6e257b0652658d10602928001bcffc779ff0a73fd),
  (0x1185c7a39368840d120032451c9b94526a46c670960d831046003, 0x1180258ed5589cc34a4f981eb2c38dc2a67aa9341712212a8d7b816af888042f31695eaecb95c59ee4270e044a676b557c01daf7a0cd765a638082d7a93969c9f8c0a2617ee9b0f18413928968d10308fc312208283ff0c15e901808e1b23201243001236d59a22e0e54f02c5ed1e10ce060b980c87ec030028a0db8145f3a7f35484e36700559e5a275510cfe55f99b9b53351d1f8af9c19c6883009905e0813240f0cc8769161b74022928001bcffc779ff0a73fd),
  (0x1185c72d65aa64967947266260ee1d218405407003, 0x46073e4aa9562eb04d4681937f0cb2812a8d5cba0c779b0b84398b67d26290bc4e3633870fe8861f2351b484049b93706c5224ee8349c4a3842a2337754654e894cedad99c1b53351a20c02641786f9159b74022928001bcffc779ff0a73fd),
  (0x46171cdcd55a264726488d98d230260be8c21ae03803003, 0x4601b908c4242710e4594168b895627dc229552ad1a992b7f1055ae1865040210f7b998ef361320bc1bcffc779ff0a73fd),
  (0x46171caad13359472648c897f1842ec6b803, 0x46095628200e9552ad1a992b7f0cb5ae186264178379ff8a73fd),
  (0x230b735a68dcc911b2fe460be88418420c6b803, 0x4614ab4a9290dfc414fc604a1ef72),
  (0x1185c737355689969a3932451c8d9332fe260be88407a3080a82f03603803003, 0x46008586a1d69524e5fd9a62a738c6d98187e2a790f88345d32a46abec2010bcc5afa37336370e1fc459c38890488d46d25224f0a8c9ea1f87294708652a0ca3441806f9159b74022928001bcffc779ff0a73fd),
  (0x1185c72d55a68e4c914730646c998981461b04203d1840541781b01c02003003, 0x23038610807722dee48742790f951a35325546212b5cd01c49a0aa95f76e26788943796aaf99da098599f1e779c50e8040acb22061da765f108d841e397a2070ace32162f58283ff0d10602928001bcffc779ff0a73fd),
  (0x8c2e39552bd472aed00192236460510c205e03804003, 0x1182f702caf00a291210085e15908cc57bc97cf77546212e24d04a4a000ef3fe),
  (0x1185c738c5aab4d5ea39400648a398328a46c4c06c07a3080a82f03603804003, 0x118401cbe2119414f20ad224dfc29c515eeb54dda469baa161c722d9c5b733861b5f4d0fc395c48d2147086552bf2459c308403c2a10a344a1beae3761b89bdaa706d4460d8d5b6ccbd6d704e5ea6d9b724db6b450afc130bf7104e4a01074cda99a8e8fc51a20c00f0cc86f9159b74022928001bcffc779ff0a73fd),
  (0x8c2aad1336f6b28e554147306514bf15f0ae06c04003, 0x8c105a9502109f706b7f0a745e0acd53ee4591ebc5d38c8b6716dcce186d7d343f0e571234851c218688300df22b36e8041bcffc779ff0a73fd),
  (0x8c2e39c62d55a6af51ca0032451cc19452362606706c07a3081a82f03603804003, 0x1181fac8a6c611208f43e5468bc14c821a4aa31095ae680e24d0554afdaccf8f44a1bea8428cef7a0b7137b571f6ea9c1b5118361f8f9c6d9f3cd5be60be7c985466226df2428af68ae1bf85836d026bf46d4cd4688301b74022928001bcffc779ff0a73fd),
  (0xb551ca00324881188ce3a8958610350280b804106, 0x11805b80410187e4ca00840032aa28283ff054662229b188335c8506db0a2bda315800570dfc2c1b68823701d1f8a6dd008a4a000ef3fe),
  (0x230b8e5aaaa95ea39400648c1acd236338ea03d0d43081a82e03603804003, 0x8c17ba28a4482c256856423020a965f3dc8c57bc91670c104e4a04d7f52a04237f206208692a847b08403ba1d09e43e54a8d4c9517829aa31095aa76eb5cd01c49a08e8fc536e804525000379ff8ef3fe),
  (0x1185c73746e6aad132d3472648a3a912365fc8c0982fa2584203d2143086b82e03603803003, 0x2306aa1fca166da6d287480e1e8ebc340854a94ec3293204925e07812e8ba65463d7d40106fa355f617087cd5b018c45ff01054b10085e66bf18c5afa0e8fc51cdbbea541941e1991b74022928001bcffc779ff0a73fd),
  (0x230b8e6e8aad132d3472800c914752246cbf9181302584203d2143086b82e03603803003, 0x8c29e4dfc414272f514100743dee4281ff91a6ea8502072f6bfedc4cf0a4a000ef3fe),
  (0x38e44e51ce902e, 0x4606c626e0d827132d119bb8caa735aa1bc6d4cd4688301b74022928001bcffc779ff0a73fd),
  (0x46171cdd155a265a68e50019228ea448d8dd1302584203d2143086b82e03603804003, 0x8c122415908c515ee97d6000b0e38459c30020e98123700786641bcffc779ff0a73fd),
]
private def learned16 : Array (Nat × Nat) := #[
  (0x8c2e39c62d55a6af51c9b44206890019228e60ca2935236260370ce12c1b01e86a18406c07003, 0x4615fb54e0dadb3e79ab7cc17cf930a8cc44dbe48515ed15c37f0b06da049c9441b012256016e66c6e1c3f88403c0dafa61a8da4a449e1508cc28f19628e10caa57f8e93d31d0081596440c392c816afe00601803ce9a0cd4281358f9b53351d1f8aa5419468830042c540813240f0cc86f9159b74022928001bcffc779ff0a73fd),
  (0x8c2e39c62d55a6af51c9b44206890019228e60ca29352363384b06c04e06c07003, 0x46023501447445bdd8010971043495462121e132016a52389341195514832ecc4f2732a94f24a810833a3a42520eb7f0d32100ee15a449416df188db709cbd4db36e5c286c2a10c643a18428af74a06098a15ef5017447f2e78c75cc858b881757480ed80c4b46883840f0d9e2a3122083451e0c006f1cdbbe264178769161b74022928001bcffc779ff0a73fd),
  (0x2005483403603c1840ec3d106, 0x11804c00111d05691209cbd47db6d40511a8a2bdd14175245af0c2c5c40ef3fe),
  (0xaf55208407a42809008, 0x8c1ef2459c30c52a5812370),
  (0x46171cb5d6aaaa57a8e50019228eb355191b19c1b0610600760d4108800f40b80d008, 0x23012d05466202c4f828af68040b72555fd0b06da62b0000939288360602089e0ed814e96870ce8e94acf6287ca9517829908a2a6fe40c410d2551884ad73407126823a3f14204c91b74022928001bcffc779ff0a73fd),
  (0x1185c738c5aaaf51ca10344800c91473065148d8ce0d83106102705c06807003, 0x23070893e82d1644245e8f112aa558054560a0ffcdfc2bc010910a05e96d4db08d1b502723c45d38c6e670c3637006a36943f0e571234851c21954b0380638b88615aa8428d1286fad5377064fb0079dfd6736bab86d56e26f6a9c1b51183603840f13c9ccb2c6dcf23669766c708c372db1b3c9b36306cf153dc96012914c3f23e20a48b0f08f22711f862441068a3c0bd3326d4cd4747e28e6ddf1a20c029417c6f9159b74022928001bcffc779ff0a73fd),
  (0x230b74880aad1320032460c6e8ce18604802003, 0x4606014801a24fb835bc4fc22f05641613b174e31b79ac8b0135469f64a9c1b5b67cf0523282f9f264dbe48515ed15c0ef0b01c06d4cd5088321b74022928001bcffc779ff0a73fd),
  (0x8c2aacc90dd1a03384b0211ae0c808018, 0x11819b45b327940c1606c4aa959ec4040b28ba2b16fe1961186e5ab3658545ca31cb782717304c82f04099236e8041bcffc779ff0a73fd),
  (0x8c2e39ba440556800c918328a374680ce12c0f4618211ae0680c003, 0x23083622337726df24b52764515ed2256090b01c000895018b0500e25802089e6d4cd4204c91b74022928001bcffc779ff0a73fd),
  (0x46171cb5555a39400648a398328a3384b0c30760840d003, 0x2309bda2306c6e29c8db36e49b6d6a0b0c143a18450304c505d498eb991757480ed82db99b1896f2e70d40636be986a3690ce8eb87e1ca0589a5508cc28f19628e10c6d4cd4747e2a950651a20c02641786f9159b74022928001bcffc779ff0a73fd),
  (0x8c2e39c62d55a6af51c9b44206890019228e60ca29352363384b06c18823007003, 0x46109e43a3dc8d4c95505152d53b75ae680e24d0554b0603840f0dabcc0c9f4c0f3bb1089d2195328305820162270196040487ee1026481f3420454012928001bcffc779ff0a73fd),
  (0x1185b9ad75568e55419228e60d519451a25f05106c01e02006803, 0x46109e469baa8753bc12021b7338625dbda963d51c48d206f3ff),
  (0x4614726d0d1003, 0x460dbe70a69aa0a609fd7aba9f04e13c9ccea81142518e8248870686484001583678b8c4e9e20869243574dc49a0aa960e19d1ce1e8f4550851acad1600c030b54ddd5c6ec1d2c8a064f66dc4ded53836a2306c2f5b5c7db6d428401b6cdb926db5a2854f00501e83804701ac1ae2ce9568976abb55a5a66aee357c8c0af420f2c93fe9f04cb1e88c86d134d4024da4e50b2884563a944d5d129a7a1ab4843062d8c2c5619abbc6441cd1c9a71b53351cdbbef9c19d088321a30631a20c029417c1e1991b74022928001bcffc779ff0a73fd),
  (0x230b8b57a8e15114531a62c978a121403c04803, 0x4606ec04c52a04802407155902c4710580aa78cc14e17d0fc0ab1ec1543122243a27c82404130d44c433be822a008ef3fe),
  (0x1185c6a7528a31cd6029, 0x4611b057a79a672d2dfd5a486f3ff),
  (0x230b8d28e9d4d70cf18a05404803, 0x1184f355e8d83fad65339860e800348100486f3ff),
  (0x230b8d28e9d4a28cf18a0f004803, 0x460f1518ac221b1c141337601361235a07a6ab91d5f99b9b740208a802525000779ff0a73fd),
  (0x230b8b4706495214726ea88a298d31633c6283c1421a86102e03603c04803, 0x8c09f261a8003a155a8eb5101c52a099bb009004882c0520588ea70be94f1980c48891ec0e83f01d412020909610219df4aecb95c5b0992ca524e496244937822a008ef3fe),
  (0x8c28e0c92a228a31417803, 0x230a3b9a435c7165caaec318c752f09208b57e66e264178769161b74022928001bcffc779ff0a73fd),
  (0x46171ce2d6aad34706d1081a2324a90a39372525149a91b146284350c211406c07803, 0x11851ec0829a86cb8b04d63e0ed85016b0a98881a886b3c0080095068207a759064e9a018e38020f110ac9f03ceee333154674740c35d831527c0e011c400258e8fc50858a81026481e1991b74022928001bcffc779ff0a73fd),
  (0x8c2e396aad3368840d114526a46c3702907603804803, 0x11851ee21a1e83a7030206be010014010020320180786641bcffc779ff0a73fd),
  (0x8c2b4cc9147322a88c689810806c07003, 0x118303d3e51838534d56a436fec3a5f903d16207b21140c690d704021838b2e53f1e84aec318fe8681af1e657e66e3441804c82f1b74022928001bcffc779ff0a73fd),
  (0x8c2e39c5ad55a68e0da210344649521472525149a91b14a28c5086a1842280d803, 0x460a0635e3d22010c1c59729f8f7a575ef2459c301d5d48ce8e9211454a85860c55ff8827250246da162f64613bb81e38e00ec2e63bce44b46883840f04d6841b3c54624410243f701ac2c4d49495f99b8e8fc50858a83b48b0dba010454012928001bcffc779ff0a73fd),
  (0x46171cb55699b4420688ff14526a46c528d114630807003, 0x1182f642c1b68c2777024e12078e381d5cf00761712d1a20e103c135a106cf15189104090fdc2162a0ed22c08a8021bcffc779ff0a73fd),
  (0x230c4471cb55699b4420688a29352362641e83401201c02803, 0x46147b020a641b2e2c1358f842c541da4581bcffc779ff0a73fd),
  (0x46171a9d4a29ae18a05404803, 0x1184f355e8d83facb2339860e800348100486f3ff),
  (0x8c2e353a94518a0f004803, 0x460f1518ac221b1c141337601361c35a07a6ab91d5f99b9b740208a802525000779ff0a73fd),
  (0x8c2e2d5e98d2821dc08003, 0x8c05f4a730147b1788822ab15c14e392b80dba01149400),
  (0x461716af51c2a228a634639413160a4508c203603c04803, 0x8c05f4a72d447b03a28ea00212c206193e49627a07561e01c52a6d4cd4dba01149400),
  (0x46171ce2d6aaaa5a68e0da210344648528a31423084f803, 0x8c09f21d0b08c342b01a2cd1f404e3f0cc14e72aa9ec4711590ce8003481004a4e00b024dd809d87c62444824041219df4aecb95c5b0e83b61b4e49620b5854c440d44359e004004a834103d3ac83274d00c71c0107889f65010ac9f03ceee25a36461aec18a93e07008e20012c06b0d1fd27f19dea451586551884926a432321b26326ec994d881847e0d147850a754444d79b53351d1f8a392b8068830042c540813240f0cc8dba010454012928001bcffc779ff0a73fd),
  (0x1185c5abd47063cc581503c06804803, 0x8c10ac6193e47d0138744581f86602195b94e72aa9ec4711590ce8003481004a4e00b),
  (0x11862238e716b5569a38368840d11926229d4a298f26a46ca098b18a2844a8c30680780d00f01201c02803, 0x1182d45478e6a9c2fa70d85e3d8155464b590098430c9f21d58794f62500e295204e862e9cd8133760136215765ca2e0141c5b0e940e9f076c363122244b46798a93e0487ea20012c747e29b740208a802525000379ff8ef3fe),
]
private def learned17 : Array (Nat × Nat) := #[
  (0x1185c5abd470c44f8aa228a5041482716803804803, 0x460e3e515082e1c734c327ca8eb510eac3cfb80b54e42c00e2951f511462bf806278a86c40f0711a025bce4c786309905e1da4581bcffc779ff0a73fd),
  (0x230b8e716b5569a38368840d11925446c0a29352362844a8c305c06804803, 0x230a3d86cb8b076c3ae2cb955db118266ea0206be090fdc06b1118d1574e49627b92c187259068a3a1640424fb284613bb10a79b88687a6220680e1c501e38b00800a0080101900c07a01e1cdbbe0f0cc8dba010454012928001bcffc779ff0a73fd),
  (0x8c2e35421450dc314d5021, 0x460f2b4e6360e0cbc55e9e6b8534d7f4f0c671e20a4a0006f3ff),
  (0x230b8d470a10ff14514a0f4d50c3042068041a6, 0x460cbd57a79a6709b1fd135816254060b80251f18c779c8020e006475625ae542c5ec86ad20186c4a04113c365c58409921da4581bcffc779ff0a73fd),
  (0x230b8d31e25c6213f066068d3003, 0x11832f55e9e699c9e67f41766582f4b14dc0ac5b51108b43b48b0779ff0a73fd),
  (0x1185c694518830cd3019, 0x8c197aaf4f34ce1363fa26b),
  (0x46171a8e0da210344800a2935236264518c40786a89f8c304e068d3003, 0x4608907f6a6c312d081306c01762800422c0c589c4a6a5a72b8e020a6063a35c3646418cc82072a781ab4804563a8e6ddf36e804525000779ff0a73fd),
  (0x8c2e39c6ad54706d1081a2508800ff14526a46c528641464fc6182704206804003, 0x11846c5679271ecb263de35a099bb91c9e18c4f1557a79a1b5895fd3c319c788186c52048dac4b5cf03b626351638690d715f99b9b74022928001bcffc779ff0a73fd),
  (0x2213863e0b34f796911e0a14e027, 0x11848762e928366b7b6d62fc7522dd5a45727e87c),
  (0x46171d109c5b864706389a9ef0504fc13803, 0x2300d88281830ccd5c0506305605b0f228e536c56b2c4a8b35b42cf24e10cd128c4554467441ef1570786641bcffc779ff0a73fd),
  (0x230b8e884e2dc32bd4706415114526aa80320a30504fc4a82704203804003, 0x4600ea20588e3c8a38c42fa29b5390f0ad80083e40ea9d87a7be06475662affc35596082b281190ee229dacc6b1600a22a1896847b2c980828f042c5408a8021bcffc779ff0a73fd),
  (0x716af51c20c28a25c6283c05206804003, 0x11827004422d29a0cb06022c3d16180107e81c51a0d57140414c0c674402262f0d9e2a231bb46237701236b1d60c41bcffc779ff0a73fd),
  (0xe2d5e94531e264370c503404002003, 0x11827004422e29a0cb06c2be3d16180406901c0f90858a81bcffc779ff0a73fd),
  (0x1185c5abd470514c78990dc3141088103404003003, 0x8c051c3c8b314d40f01a2c30f44126217d0040af87856c06cae40703f401b1788a76b),
  (0x1185c738b5aaaf51c236320a88a29353c6a804c86453c28c4b8c527e2541382103403804003, 0x8c1f20da45f22e99727eb386d5e5277bc94467441ef15731ac601f99a15c85198ac05301e44038a78415c986cb8b076c5c09d8b6209a4b8534d414f18fe9e18020f30ed22c2928001bcffc779ff0a73fd),
  (0x1185c738b5aa8e11b1b4420689422003247f95114526a78c8d8a553c28c9f89521630c1089f03403804003, 0x2301470f20b65353802b151c4422c88353b0f4f7c0414c00511a06c8c80647566332081d5ca81c585072a781ab4804563a8c363112de7225352cc78632bb2e5716c54a7a61c8044c0628650487ee3a3f14736ef8a505f1320bc3b48b0dba010454012928001bcffc779ff0a73fd),
  (0x230b8e6eab65c5ad5554b4d1c236368840d1200324514528a314230c4f803, 0x8c07561ab47c193df8ba7341700a0255400a074f90c89c189112090fd406b1929c8581f4f282c8f640f1c700762412497c7f43414183f1e045105889c6ba82d5051501806f2793a64227488c86c93313147666c3441804c82f042c540813240f9a10769161b74022928001bcffc779ff0a73fd),
  (0x4617168e1542bb28860445821, 0x1183208453b198caf5279614aa4674998a51b7402),
  (0x3021945d803, 0x23002800c3f7281ffe0921945282f9b740208a8021bcffc779ff0a73fd),
  (0x15e2385a263832015, 0x8c164c099bb4f68b088ce881d60c41bcffc779ff0a73fd),
  (0x230b8b470aa168a363045101e08b1762bc04003, 0x1182c453f64dabd3cd70a69afe82ec9e57a88a76831ac6c18d8d4cb05e9a435c57674ae2c92d5cb1a17ec660c0ea8048dac0f1c72bf3377ce0ce29417c2162a1b74022928001bcffc779ff0a73fd),
  (0x1185c5a385a28d8c114417a0f0458bb16a2bc0d003, 0x4607563da2961838149959697ee71119d1018ac90c67030266ec114eba0480209f01081e38b0f403c01d8dd539c40e6ddf7ce0ce29417cdba010454012928001bcffc779ff0a73fd),
  (0x230b8e5aeaa55d9b43048c8ba9400da314468bd2f606804803, 0x11855a012455124e6c2cdc0218ac901337607812d4f50484ba05899ab501200803c7160080103d00f1b53351cdbbe29417cdba010454012928001bcffc779ff0a73fd),
  (0x230b8e6eab5d1c2d146c6d09c1f0304510ba8c70da3145e83c2f62ec5a86915e06856803, 0x23014628876f70e3a29fc5f9b592845d3da709ff70fbf6947767a7c94c26126af781514602908004b0187ee7b2c98125780636352cd6d05fb198133768607540246d6078e3803b1c88ac824622aa233a20c657a93e828278172ae492d5396a2a93417167b6e258e04422f2bf33747666c6d4cd4747e28eb06214a0be10b150dba010454012928001bcffc779ff0a73fd),
  (0x4616eae291c2362707c0d83e252063c9a8a518e1906283c0d62ec5a86915e06c56803, 0x8c0518a21cb5c38e8a7cff93d9cea7a90942b579082bff2f97d862a8182c38d8804280246d60301000300882486e03cec0dac9404680008ae062100f0e146022e9ed14095027d050a845113f8a143f14e278172a9cb51549a0a3b33636e804525000779ff0a73fd),
  (0x230b8e716b5d5eaa84484e0c11b028863cba8a52e631c3206d04e05457803, 0x461554278172ae492d548cfb8b3a57ce0ce1bcffc779ff0a73fd),
  (0x1185c738b5aeaa1122d12906489c18243c6c1f114431e5d4bf8a52e631c3206d0b48184502702a2bc0d803, 0x230981382bf57f41769ba8bc9e5790564253d5e045881ed5a90d1a435c7165caaed8f0b337b1a8b1942d420740205657859d46f704d6582321ac060202bf33747666c6dd008a4a000a73fd),
  (0x18f0d62ec13003, 0x1184000a002808c86e0187ee6dd00822a008a73fd),
  (0x230b8e716b5d542245a28d8a41922706090f1b07c4510c797514a5cc638640da8184502702a2bc0d803, 0x8c17d85f58f42c38d8ef3fe),
  (0x230a384486d0a2003, 0x1183818453b013e02103c022018dac09b1f82563e43a3dca84839539c438963b0c6c6a6326ec994d897e99f7c00e6a381c44403685e06c032c74810304b81938aa34c1714762ca8e85635703ab8b06863e2eb47d679272d33572f09e2190d3c345230666b60d9e441ab4b0f791f172e6a71a7ae1282711a96ea3325f5ae4c4dcc98d6a9678a2f9213d56c644614c78c218118335e30251c2109b8358c4ea11859443027551d99b1b53357ce0ce844190758310a505f1320bc37c8acdba010454012928001bcffc779ff0a73fd),
  (0x1185c5a24368688d912928a4d48d86e07a0a404803, 0x8c291e1ab4886164f860c5d215a08a847b1658db9372ce43a0f082c1dcff976ad147b41e11cb4cd61c69fc920d26886b3c04037c8a3f68040050040080c80610883203c3321be4561bcffc779ff0a73fd),
  (0x4617168e1121b43446c89494526a46c370c21140500d803, 0x11813246d7d40caa834721e00b023ccf6b4a5408457a6a644aa6c663ed1043456fe3c6422829c58f4b7339a100860b5ce48c5a2914526f35e0e4db3e78fc7ce2d0f9d321f2c15198cffa7c0323ab1457b21ab480613bb88a75c0c0ea8208dc0061b005836d03c71c01d9041d3828266ec57e66e8eccd8d18318d106014a0be10b150dba010454012928001bcffc779ff0a73fd),
]
private def learned18 : Array (Nat × Nat) := #[
  (0x718b655e238344800d91471882101e86a18405404003, 0x2300468caa7c33e1e00b12b43d1e8a38fa86e6734041530fb6da8da71c6d9f3c7e3e70505ec058bdd146920422828d7839188df63225ca8eccd8688301b74022928001bcffc779ff0a73fd),
  (0x46171ce2d6aaaa5a68e0da21034464861003, 0x461620145f2c27aae84e3648a0db1),
  (0x1185c738b5548e0da210344801521b228a1b8360c41081a86101503602011803, 0x8c099032aa0c3cb0299ebb019d1d20e103c1604780c0562255384025c84f2739ad0370969d0960c712a0420bc334076c86af4d4dbf903104344211414e2c7a5508f314526f35e0e4aec1d0c8b222d12ed5ae72cb4cd5d5f99ba3b3361cdbbe844190d18319b74022928001bcffc779ff0a73fd),
  (0x230b8b5548e0da210344801521b228a4d48d86e0d8310460840d43080a81b01008c0c803, 0x8c175233a3a41da4810827428a4de6bc1c81ca9e1912df141b7028be756b9ebad13aa71ac8a8eccd9f38339b74022928001bcffc779ff0a73fd),
  (0x1185c5aaa470890da1a25486c8a293523609c0d803, 0x8c1006282d08283d902600706403001d919079649ff4f80d5a40309ddc453ae060754104e4a079b9c09b2106cf1524d48608089c62441068a3c02c0d43001bc440368e8fc51d60c429417c1e1991b74022928001bcffc779ff0a73fd),
  (0x230a38368688a291b1880d00f003, 0x1181b24c8a9a1ff4f824da4e2716143569008ac750c18b439b77c5282f9b74022928001bcffc779ff0a73fd),
  (0x8c2e2d55238368688a298123606804803, 0x8c2c66305881689770a2f966e65c027aae84e3648a0db13fe5b88d448cc88392a0d0435d9ce42b27c61b2420f08e5ae730b4cd61c69fcc4359e0387140100141900c23b3364220c80f0cc86f9159b74022928001bcffc779ff0a73fd),
  (0x230b8b5548e0da1a228a31410803, 0x4616335a25dab4cd5dc69eba0f08d145f2cb5cb7db997009eaba138d922836c51a96e9ff2dc43a3dc6441c96a99daa0d0435cf38891e0c8564f8c077747666c8441906f9159b74022928001bcffc779ff0a73fd),
  (0x8c2e396cb8b5aaaa969a3846c6d1081a2400648a2803, 0x11858cc60b220a2f966e65c027aae84e3648a0db1),
  (0x8c2e39c5aaa4708d8da210344801521b228a1b06203b06a06804003, 0x23087819ed69471f502095306d23d9f8f9c0a8cc604113c51a4837339a076c0adb1b3c3c23c89c49a19d1d230274866a71104344211414874774c5a2914526f35e0e44dcb28c8b25ad12ed5ae72cb4cd5d1d99b0e6ddf4220c8344180204c91b74022928001bcffc779ff0a73fd),
  (0x1185c5aaa470890da1a25486c8a293530246c13803, 0x8c1454a84798844e91af0721808fc644b7c4e3672d73d75a2754e359301c20786d5e646a5bc83cb24191d59ff4f824da4e1ab4804563a8c364a0c0ea8078e3803b2480c3f5032c8eafccdd1d99b0e6ddf7ce0ce29417c2162a1b74022928001bcffc779ff0a73fd),
  (0x8c28e0da1a228a4d48d8c407409807803, 0x8c110e313a783d1e890cee100c0306bc1c8193d9ad7392321b627db6d428401ad0db8142a6a83cb24ffa7c126d270d5a4022b1d43062d23b3361cdbbe29417c1e1991b74022928001bcffc779ff0a73fd),
  (0x1185c5a384486d0d114526a6048d803, 0x230b1020f08e5a25da28be584f55d09c6c93fe5b828201060037ad335871a7f26441c82800d819649886b3c6bc7994183f00638e0083c4a834100fb2510ac9f1b18b830d9381c43000c3f704ac9a6c4a85548d22a310957e66e8441906e830842c5408132437c8acdba010454012928001bcffc779ff0a73fd),
  (0x1185c62ab4706d0d114526a46c62803, 0x1184e3d5d972ad147b3220e40e94c03678a9aece741e11c04146c625a3ad73985a66b0e34fe41337644359e0041f204802c193a680638e0083c407162d2765401e78421593e8eccd908832042c5408132437c8acdba010454012928001bcffc779ff0a73fd),
  (0x1184da2103448015194526a46c6d86c18823004803, 0x8c2b2a03011c3646403953c5a25dcb4cd61c69fc8a0803886b3c14006c02002a110640786641bcffc779ff0a73fd),
  (0x4616eaaad5ea003fe7ecc68d01760540d803, 0x8c18265025585d39f25408451a066dfc34db697845d3da70e1fd0fc395487b4144f5247666c3441804c82f1b74022928001bcffc779ff0a73fd),
  (0x1185bab8a556af5001b23605d4c68982143085d83b02a06c07003, 0x8c11fa9502115195c37f10e46578e45af001d3848cf6523f9e847e10c040503170a05),
  (0x4616eae2955abd470800d92a328a5d45d83b02a06c07003, 0x460bc022d1fa0e9c255195b8cf6523f9e847e10c0404a12540846da5e0dfc78e2e8f21af6533157fe209c944b4689080781800de8eccd8747e28ed22c36e804525000779ff0a73fd),
  (0x230b88556dbd1c1b028a1b8870a30d80f0148c30762b80c003, 0x1180345202ed3789e252253cd14a10fe5cf096edf31da962516d4666ae8301162891d6008360675d48105301da4586dd008779ff0a73fd),
  (0x1185c638a5568e0da210344800c91b2546a44a29352ea46c360c41180d404003, 0x46070b19dea4a44a78a23ee1fc5c0198b980c09504a3e40020e031de7204113c4b5ca83b6556da5e1174f685605c9aea0c02c4d2e1a80e1f4f013c9d32113a43011f80cb2a10c6f504d6842e10e46244701236d01808e1b232012430058bd9072a78aecb94517cb4292e16e65c0271b24506d8a3b3360813240f0cc8769161b74022928001bcffc779ff0a73fd),
  (0x8c2afd55a3840064ca3a1f36278c8d8dd0dc36c620a118409c0d008, 0x2305d483b49d19d1d628998c502f503840f0a88f61391e0061fa8ef3fe),
  (0x4615b2afd559a254a6c8a39b12322f01e06a2143081d81303602083003, 0x8c21f90d0216129aea0cbb34a91fb08d39c67475a110641a20c01bcffc779ff0a73fd),
  (0xaaca386e1420e813803, 0x460f544b008633a3a0062078ef3fe),
  (0x8c2b655faab344a94d91473621b86703c0d44286103b03602083003, 0x8c2cb02eae9008298116bc0),
  (0x230b8c5b2e295faab4706d1081a2400a8d4894526a5d48d8dd1b61b06208c1b20d404003, 0x23025537f1e34a94ecdcce6865264b6cf9e0a8cc628d2741db2d0ce8eb072cb206595c1604882489d22553827939c2504f0bc3340d147c3027483678b9e11035464f4331f70821a2108a0a219dc2874774a29379af07226e594645958d887fa3b33636e804525000379ff8a73fd),
  (0x230a384486d0d114531e4d48d803, 0x11820ace851b13ee081647b2894ced658718a0db8138d9cb54f88a2937ad139271a72c644b7d6bb2d8323ab00eca283cb24ffa7c126d270d5a4022b1d43062d0c36501b5f4c3637006b5642a119851e32c51c2195e9a9aa93417167b6e2593cbf88c9730be57e66e39b77cd18318d106014a0be2641786f9159b74022928001bcffc779ff0a73fd),
  (0x230803, 0x8c2c96e24d05543c201e38e00c0422ca8e8342582d12ed5a66ae4fb28016045b8d3d71858ea24a9791a96ea0f1595ae2b422b208f78ab9ff15831e1806441c0c6b2e1190d926626250d901119b723760f3665f26851551d99b0e6ddf4220c8374184688300a505f1320bc10b150769161b74022928001bcffc779ff0a73fd),
  (0xe3d6cb464001b862821, 0x11846b4f779419c78859e5d66a2c6d689a32393c747666c6dd008a4a0006f3ff),
  (0x116dc398f596294e693f04215c0d003, 0x8c192e9fa740453b4b360cc3501903d13fc5632f88845d47666c6dd008a4a000ef3fe),
  (0x11816cc5b68ce1d1b200504a40f18a50dc3149f82103402003003, 0x11816c0353db0301180643ee008350040b505565f129aac728e000938d85854302089e7abc981b32003ab8d3de154634581679982cd2c35920b4e359795d9a2b8b32d572144603c88204c90ed22c2928001bcffc779ff0a73fd),
  (0x1181c5b465a68d9679f0520514f18a30d83141403a04e06806003, 0x8c10ea232cd0c68b01fa9c557668a22116d4d0659a80c871665a1384a07a2c32b90a2004462071588c06961e8d33060b608eccd81f3421b74022928001bcffc779ff0a73fd),
  (0x46071ce2da33874708d90029028a604f194318e28c628280740840a81305c06804003, 0x1184865c59a2ab48ae576c6c59ada0c63b4a311565341966a03204564c9fa87a4fd0fc3d1550ee1dc08cb2c175a3e0c9ed835b3080a22a0487ee18d8d4060280b8a3b0d09607bc2a9679982cd2c35a25da8eccd8dba010454012928001bcffc779ff0a73fd),
]
private def learned19 : Array (Nat × Nat) := #[
  (0x8c0e2dc4a3846c800a298118a08404003, 0x1182ddcea5862cb1690487ee6582f4fd80f99a2b70180a02b1ab8465960bad1f171476199ae43569a068a493de35a769384ce3c42cf2eb59a22c6a2c6cd21ad2d134647278ee359880828f00e29204cddc503a7c091b58c4f150757160e232036b302810d6145f2cb5cb7c506d8b3c7a23c08a20b1139c297a1910728b268e0601bd4183e9ae79c688f0a010798603bba8e792278f0442b27d1d99b09905e0813240f9a10dba010454012928001bcffc779ff0a73fd),
  (0x1181c7ad2470800a289921e31c620bc06a0b80d003, 0x8c13107f3548492608947bf501e9a8bc150ad02e8b824b67449e030fdc051140248922012e066b068ce65da393c76893c7164f60d458d9a435a35a072b5cb7cc88391aeee370a5e83011f9c59d22832ea138d9d10cbb95d9c7abf33747666c3b48b0dba010454012928001bcffc779ff0a73fd),
  (0x8c0e3d1c200306514378c406a0b80d003, 0x118352cc74b88947bf2000b42e014c061fb9ad03912497cca40659d80d02488f5ae7247f3d1da29a32d1664175680433a78a08008c4f1512de268eccd8769161b740208a802525000779ff0a73fd),
  (0x1a3a3828a6b85089504c0d457003, 0x8c12e263b52c8002d0947bf675d582e10d06244480c3f71da458115004779ff0a73fd),
  (0x11c1fe0dc1b01e0293540ec57018, 0x2302da894d4b06022c63a35c0106c096b9e020a603b48b0779ff0a73fd),
  (0xe3d69a3828a1b8360c406a0b80d003, 0x8c0b800c09504a3e48020e031de7204113c4b5ca83b66707081e09ad08061fa8c488f04acccd5cba22d9ef4589e302c4d42b02e82c5ec8c047e2793a828be584e3648a0db113d47242126cc88390924be3516366b40e4d78f09fd0d15ae724d14d19ad99c23b3361320bc102648769161b74022928001bcffc779ff0a73fd),
  (0x8b68e9a33874708d06205a07a6a81a81513e07c0d018, 0x1181954830d38cef5c28a50acf4358cf3f02805c4198b980c09500a07b8947c606ccb8008380c779c97071202089e25ae544c82f0409921da4581bcffc779ff0a73fd),
  (0x45b474d19c3a3846467c6886e1461b01e1aa21609c0a81315c0680c003, 0x4600cc1e8b9acda8aca2942b3d0d65017440c04584b7808ccd6b0041b07f599cb337b19e8ee04d6840e103c6244900c3f51320bc1bcffc779ff0a73fd),
  (0x23038f470800c19452ea1b06203505c06804003, 0x1182e894086b097664679e002ead019d12790c89f1891120288a012b350ceba9020a600ed9a45605ea30a2e02c4d865a794b14f21009703399768e4f1da24f1c593d8351636690d68d681ca3310d5ae5be6441c8d75069089d20246dae14bd06023f01c5850b17b2e2ce90506dc2832ea138d9c27ab08517cec432ee57671eb459a036b32abf33747666c264178dba010454012928001bcffc779ff0a73fd),
  (0xdd620b8b5a2800a286e0c80980d003, 0x2305142e8067210937133bfcd777110ce9e18911227939d5085584a4533dd19417a1901c43000c3f747666c102648dba010454012928001bcffc779ff0a73fd),
  (0xe2dc4a385a251d519b05224383603c07604c0d003, 0x4601283d1afe139790662e68ac0c45211ec0c04587a065a889fc19d7520083614d50f254a1d02c4ea2836c4135af10849b3220e41bcffc779ff0a73fd),
  (0x6eae2dc4aaa470b45001b228a1b83603c07609c0d003, 0x8c2c0a1e11e4674748c09d2211416410d14d7b3690c8a75451fc5149f550855a8f0aa22d7807bae340829823b3361cdbbe6dd008a4a0006f3ff),
  (0x6eaaa91c2d1344800d91451880f4850350240b80d008, 0x8c21e067b5a51c7d408254c1b48f67e3e702a3318cc7da1469205149f4c53341906c93dc9601f91f04e23f068a3c1813a43a3f14688301b74022928001bcffc779ff0a73fd),
  (0x3755b3105c5b895548e1689a24006c8a286e0d83101a82105c06804003, 0x8c0fd2331731487b383025419d754429e840b13914527d542156a3bb48f77930020e03d4a86162f646023f0a2f96138d926441c8d750510966f18967c04113c1358f83b66e07081e030fd412b36062e6547666c10b150204c91b74022928001bcffc779ff0a73fd),
  (0xe2569ad128a63c638a30d83101413f07409c0d003, 0x8c16682321d4fd4e21a80c85101883d13fc4422d8ac5e409c2500088c4182d81ef0aa3d19b4a3a2580511523b33636e804525000379ff8ef3fe),
  (0x460882e2dc4aaa4708d8d1200306514c79752361b06203504206804003, 0x118019e2677fae8a02542156a3c2a8f7258068a3b1700a0030fdc12b388c047e2793a8271b24506d890849b3220e46bbb881359f10ce9e282002313c541c46406d6703621fedccca9679982d12ed5ae72d174fe9c6b3582c44e47666c0f9a10dba010454012928001bcffc779ff0a73fd),
  (0x2302d93e2514638962163080d803, 0x23017f02c4c104062224a8b4ce4f39fcd522c40f68c48551c9e3ad13463486b4a04359c69983852f468a34eb3c2ad4183f33c0795400f08eccd84c82f1b740208a802525000379ff8a73fd),
  (0x1c7c435b2d19c39b018e250850c206a27cd3003, 0x4607da199ada514a14cf504a804c11949960b0bf95e75d8203113393ce8e4f1c22a008ef3fe),
  (0x11816cad0400648c89b028a31c4a10a1840d44f803, 0x2308689fc4be5a25dc0b0bfa219ec02030f8b1d5ed159d2209732bb0c870a5e8690d69c59f92832e971a6608eccd84c82f1b740208a802525000379ff8a73fd),
  (0x8c1105c4aaa470800c89b028a43c638960d83106103503603c04003, 0x460a94194996a435fd7403382c2fe198fb5133bfc1018b94527d542156a3b36967b3a892a08212ce67bb4ccf41e28507fe5ae5be271b24506d899107208a8021bcffc779ff0a73fd),
  (0x230441712aa91c200322514638960d83106103503603c04003, 0x2309d22bb390715dc6b5bb84d7b3b10ce9e57e66e8eccd8dba01149400),
  (0x230441712aa91c2003225144b06c1883081303504206c04003, 0x8c07a27db6d43d4438a0b4218acee099bac061fb8e6ddf36e804115004a4a000ef3fe),
  (0x11816c2384006c48d8c61884281a808, 0x2305d48cef5d076920751be4091b6b671e836220267b5a8135a1058bd9198fb4e2ce90506dc0a2f9d28a4deaece41689c91912df47269eafccdcd18319b74022928001bcffc779ff0a73fd),
  (0x5b26890019328e6b83703501e4185f003, 0x23027384b4e813d2e40e9c108002b0380470786641bcffc779ff0a73fd),
  (0x716b55001b21a01b01e2561840ec83003, 0x11813203cb0282c08f195514a8a3f88947c20cbb322d78039b77cdba01149400),
  (0x38d712689659fa19c16c352f218415c17008, 0x4610f3579f526793486d2648caa95521af8728e000939288254c02095a3a3f14688301b74022928001bcffc779ff0a73fd),
  (0x11816cb8b712b551c1a240064cd9183362b2cd706e0d8310352562143081a81b0104185f003, 0x118375ce51c017aa98024e4a14200c415ff8a0d88315536451fac8904782d67c5e010d13c7944021842939e3f1f3908be7c2c5ee8546631469200ed9ec6747483840f01acf4ae4294663ed38b3a428a4deaec1d11d99b0e8fc536e804525000379ff8a73fd),
  (0x1181c5b895548e0d12003066c4a291b0dc318360c40d4308138350360200c803, 0x4600470711d00310e4677b58b896c521afea330a8663ed0ba73728a4fa50404d7a4619eed333d57e0048db5780431e83c50b17b313c794283ff0a2f968525c227aae84e3648a0db1322cfab3ccc16482d0bc3345a66b06b40ddc68f09043448863c46c43fd6bb3ca588bc4a81084209d1bf914c1133947666c8441901e1991b74022928001bcffc779ff0a73fd),
  (0x441712aa96891b3da460f590a1760540d803, 0x11825b17804328cc2a89e2142e9cdd517bc141013),
  (0x4605b3105c4aaa40051d419ff2ea46d0e19c4fe7b4f58a32bc4285d83b02a06c0b803, 0x460c1a174aaa5040711c9e39061a768a1d1164f60082afb3d0d68865dc8bbe09c297a2d10d146621aa0cba5c69982cf67f3bdede459c301d5d48ce8e947666c3441804c82f1b74022928001bcffc779ff0a73fd),
  (0x2302d9882b5dc4aaa4006c0ba91b35c7b44c1eb1465792b10a1842081d81513e06c0b803, 0x8c178e0e9c25199400cef5228ad00a03d28fe7a119aa074352f89f10c8fc2180b843920088c5c28140602383c33236e8041bcffc779ff0a73fd),
  (0x11816caaa400519419ff28aeb007803, 0x2300278b8952178678504075a2942c593d870a5e910cbb94193dad127f47666c6dd008a4a000a73fd),
]
private def learned20 : Array (Nat × Nat) := #[
  (0x4605b31056bb89554800c89b028a5d48d9ae31a7b4371eb1462852b10a18409c1a81513e06c0b803, 0x46133071a78eb3b5fd1c6b5b44f56198fb4515a09487b599eee05e8088ea8114674742808dd3f91b203103c1cb40896edf10140c5728108644c8ef3fe),
  (0x230441716e2555238344800a291b0c408404003, 0x8c086403011d3e7a50388dd10145825bc04fc6051fcd522c40f68c4855689a31a435a5021ace34cc1c297a3451a759e156a0c1f99e03caa0078212d06599bd8d681b9a8b1a4b0df8950210c55ffb7f228104e4af134f0f76999eabf00246daef8f20f41e2858bd95aa7aa141ff8135a10a2f965ae5be27aae84e3648a0db13220e46bd9f83678a8c488204acf063b52c4a3e0068a3c02c0d40501a4600378196720647566034b0c664106ad201158ea30d98cb984d97ec6646a5bc8eccd8747e28e6ddf1320bc0f0cc8769161b74022928001bcffc779ff0a73fd),
  (0x38d476688c99b21a028c670c43a44286103501c02083003, 0x1180844594190b6678331c6266a570040b3a826641712341513242b20f02c08f1b5f523593b451a48004200224fd632aa055e87984a3bd075752453620cf6b50507fe1a20c01bcffc779ff0a73fd),
  (0x38d476688d918d144338429d20a60d483003, 0x11804e0010920b060809c98e6620c8160478b2809195502af43cc893f58d8dc527dc0867b5a48a6c38d106036e8041bcffc779ff0a73fd),
  (0x71ab611daba344290510ce0b40f5791d22141645702e, 0x11835b55e58919ea8132ca1632931c2709217add41b1b8000837d1a49494691b020a7e5f2fbc6d5f183c33236e8041bcffc779ff0a73fd),
  (0xe356c23b574688a38a41443384203d0d4bc8e910a1845742c85302a2b817106, 0x11809f81514104e5ee1954f667c3cc6c40595c5600041c2af3ea4a37d30104ad1b4e38165a1d594c60d106036e8041bcffc779ff0a73fd),
  (0x15d450362290b2015, 0x23038f97cfb80b17c11047a9ea841abf33736e804525000379ff8a73fd),
  (0xe356c23b574688d91471482886708407a1a9791d22143082c85302a0b883003, 0x1185a205605b95a9262794de5e13cc8926d84a4ac),
  (0x71ee356c23b574688c99b228e6c48d8a219c3104203d0d4748b210a18414c0a81b01c02083003, 0x8c26768942156a882146fa643d53e56912c6d38e22ec4d565f68162fbcae54b97ca9a22411e0b5a297804344f6890ac83c28d2406f9159b74022928001bcffc779ff0a73fd),
  (0x38f71ab611daba34464cd914736246cc68ce1881a8e91642143081d83503602083003, 0x2303040b02453310640084905c4ae0b280809c98e66b0706c6e38d6acb05811e32aa055e8799128f801446a2eae90cf5d8116bc0076d16048dc041b430503bf142d0a33a3a4060238d10600786641bcffc779ff0a73fd),
  (0xe3dc6ad8574688a390e18c1a8e91020a60b807803, 0x118131c6c6e00caa7328e10a894ced6a821a1a979469ba81397bcbd4b79ad03b5e80880953a8bc2798d64ed094958afccdc6f9159b74022928001bcffc779ff0a73fd),
  (0x38d3443401d053, 0x8c21e6af371ccf4768d88e61a20c01bcffc779ff0a73fd),
  (0x38f71ab615d1a236451c8d86e21c318c58a20d47488103a01e02083003, 0x1182a84bc279a1f10409463ab54cec1a192224f5319ed1c750c696583fa82dbb469ba89e8f48bd54c07aa9922411e080bf816b468503bf08a802525000379ff8a73fd),
  (0x71ee356c23b574688c99b228eda5199b12366343710e18c62c670c40d44286103503602083003, 0x2307ae9d46f919d75267b5a8135a10a168f2000ac03103c0937f03a704072d18740208b103e0ef3fe),
  (0x38d4768e0d119336451db486e18c28c670c42143081a82103402083003, 0x8c18366699e05d5f08b62640b17ae02059c0b13d8a34903a2d0a0eaea4674749d27ad07081e15172a2e9ce0dafa90187ea0c125db98782bd0f3048dd6453620cf6b5026b421a20c01bcffc779ff0a73fd),
  (0xe351da383446c9b498d148288670c20a60d41081403402083003, 0x11819e05b13219ac1b0102ce0589ece93d685447b8ba73836bea5b98782bd0f33a2d0c67b5a45d1b90823701a20c01bcffc779ff0a73fd),
  (0x71a8ed1c1a23266c8a3b6931a288670c407a1a8850c20a60d41082e03402083003, 0x1180a081513f0ca4d209cbdc67c3cc6c405abcfa928df4c0083846d38e082725026d241614fc082278a34901d1f8a344180204c91b74022928001bcffc779ff0a73fd),
  (0xaf91d9d618404c0c005, 0x8c16ec6618201306c0b0263),
  (0x118220b8b712aa91c2243445149391b0c408404003, 0x8c048a2c18205c4ae1988323a04f605da50010921d48bb09c8f1174e70cd60e0d8dc76e61e0af43cc0511a99ebb017574845af000829803b69319d1d20e103c061fa8254ea165010140efc50b488d64ed0948a60b11380cb480cc7da0647561a28f8604e905e99a0d9e2e313a78c57f0988df447269e1ab4886164f908a0d57214a6c440486771b671e820868cb5c784853ce38b3a428a4de6bc1c8c0917abb38f71a7524dcb38c896e2310795a20f47fda115f99ba3b3363460c63441801f3421b74022928001bcffc779ff0a73fd),
  (0xdd620b8b712aa969a385a2800d91450dc7e0360840d44286102702a1440d003, 0x46054c3f1ef4459c3008227aa2283076cdc0a89f81c2078021302249b6030fd43c23c82c44e1cdbbe1026481f3421b74022928001bcffc779ff0a73fd),
  (0x2003266c8c68c41080f43510a02a02083003, 0x23004782c4ad225536041530402181f8f9c0b17ba03011c51a480387020786641bcffc779ff0a73fd),
  (0x38b5aa800d91470d80f12b10a1840ec83003, 0x230b3d8ce8e9),
  (0x6eab6620b8b712b55552d3470b454a2103465250019336451dc09455961b8630a20d83103510a18402083003, 0x8c09dc128c746b4b98343242000ac33a39c06207839698076d2e6b40dd2c45e254084032d2c62affc4139281238004910e72b7383d1e88d880b09cbd47db6d4281dfa3b3361d1f8a39b77cdba01149400),
  (0xe2549c511460f014808, 0x460f6b5e8dfa33aea4091b58ef3fe),
  (0x230441716e25552384486d14a14524e46c04003, 0x23054aaf00861949940611f03f0b78082033f1f3815198c51a4803b69a05811ea435fc021001127eb3d078a453620283ff026b42142d327fc1e9078470cc7da0d147c3027483678b8c4e9e5a2752b3ccc16482d2d335706475713c794821a2108a0a219dc2e34784d887f86ad2218593f0a4d45b99a82d734f6fe452429e709b9651452704721146bc224a397b9912c8342d2a181d500f1c741133947666c3a3f15088321a306314a0be10b1506f9159b74022928001bcffc779ff0a73fd),
  (0x1b7b402282081d803, 0x8c1efc7e10c08b47c00c0470786641bcffc779ff0a73fd),
  (0x8c06d0d19b228a48c8b83d0d40d004803, 0x1180a902c5f200e2a11b523a45a3e82b46203969c100fae590b6d9f1768cc2e722411e068b001717002c4ac0949cedb4bc04fa2c1ff07a41e11c1ab4886164f860c5d1f4050b44ea5699abc5d1e42159ce410d11c68f0c593476e66a0b5cd3d188ef34508726e5945149c11c8451af08928e5ee644b211d99b0e8fc54220c868c18c6f9159b74022928001bcffc779ff0a73fd),
  (0x4605b26d0d119328a0d004803, 0x2309d4ad107a71a3c27fd164d783923b33636e804525000379ff8a73fd),
  (0x2302d97128e0da1a228e7c4a283d0523081a03801e02483003, 0x4609e73396968e4f1cd572138d33059e154a3ad486244482403f0345aed12eb8855d50ce65413d574271b24c8b4f23b33636e804525000379ff8ef3fe),
  (0x45f88a8ed42b692327588283d33240807803, 0x8c178487caa0e916f2d4c3e03407e86a5ec1245a0a73fd),
  (0x4607128e0da1a228e7c4a291920a0f4148c21740e81a00f01241805803, 0x8c1836748b785d15801a2c9158a1c65da81412741d4b7d09413d174e70cd4ae8d6acb6e61e0af43cccf4768cebaa18593e27a5c8856741acc346ce3d0e2ce90d78392bb390886730644b7d1c9a7ad769f06c2c2038a848002b0bc33457e66e68c18c688301b74022928001bcffc779ff0a73fd),
  (0x8c0b611c107, 0x2301a338b3a435e0e4aece40c896fabf33736e804525000379ff8a73fd),
]
private def learned21 : Array (Nat × Nat) := #[
  (0x2302d97128eda31f118a0a407803, 0x46003f049122068b58625a928f0aa59e6606732f1c69e386f3ff),
  (0xe25488c505228407803, 0x46003f049112068b58625a90ef3fe),
  (0x4607128e0da1a236451ca286e20a0f4148c20740d004803, 0x11851e4d57211a435a71a660b3c2a947b5219c9e7472d46309dfc0fa88b44bae19d1d027aae8c8b4f2d76a220ad422e0140a07a880803c22d1f403103cf746523b33636e804525000379ff8ef3fe),
  (0x4605b31051d1f1360340678a12143084f803, 0x8c2660e30d69678559a42d25405b4309dfc0d15e81e79505899642b3986550499ef5c3393ce8eccd82162a1b74022928001bcffc779ff0a73fd),
  (0x1105c4ad13e27b46810d18a27c04803, 0x460a93194996b880e41615ec4ad050345aca43d9d50855a8f0aa0858a81bcffc779ff0a73fd),
  (0x11816cc417128ed001f128a7b4680c512827c04803, 0x1184345689771fc4be8867b00b0af62c65881a2d068a78ee34cc167b5390ac9f47666c2641782162a1b74022928001bcffc779ff0a73fd),
  (0x11816cc41712800a39913e26c0a29ed1a033c5090a18427c04803, 0x1184cc1c69e3acef67689ac6a4360d7900a81e77f186d508e5a98495040ef3fe),
  (0x11816cc417128e0da1a228e644a28d00dc4286103401c02402803, 0x8c0220bcb60c0e2c2a90f6718593eb3ccc2278f290ace771a3c26bdaa4f77931ea4250ad224331f60517cb4292e113d574271b24ff96e19169e47666c6dd008a4a000ef3fe),
  (0x71a64c9c90c1423f004803, 0x11800557972281e79935508eafccdcdba01149400),
  (0x71ee356c23b32651c680cf3a8430bd8fc05c03804803, 0x8c1f608d2138be422218e4b355c8abc80540f3cc05641e5aa676329348517ada24d5f33dad8afccdcdba01149400),
  (0x222993364b34ea90c1883641d807, 0x2303bd85623b145eda36be980515f91679728cf34068b740f0f8842c5436e8041bcffc779ff0a73fd),
  (0x1115c7b8d5b08ed1c2ba528688c99b228e340860c407a2803503b1f80d01700e01241803803, 0x8c256487af09b87282b6f8622dedaea00585120f01e7aa4310a0159f58cb2870dafa98ba738af43cdb987819e7df19ad585c2f20e9b568ac0b746657ab2c1fc9e537a824e82f09e63593bc8926d84a4ac1a20c01bcffc779ff0a73fd),
  (0x38d3443382c834, 0x8c1f52af43cc6d3eb19e7df1a20c01bcffc779ff0a73fd),
  (0x118220b894706d14a1a236451ca291b0dc4141e8290d44286103401201c02803, 0x8c154287c410bc279ad533b0945c089357c171738cd6af3a45b88d3ec16583f97ca9a505f421590793e2190a2f6d10153645a3e48904781a2bd05ad5c27daac356910c2c9f20088c42b3a0d661a2b90a51f4050e2ce90d78391372ca20ad4462bf855d9c84433983225be8e4d3dc69fa2d76aa30245c63bce4674748968d101808e0e5a955f99b9a30630858a80f0cc8769161b74022928001bcffc779ff0a73fd),
  (0x2302d9554e1d1c20028c5146203d1420d004803, 0x11820a45901013ee26178679164f62219773452855a24fea01f38fe3e5094ce535e3c2e34cc16793eba801621402463bce4f73dc81e77f12d72a1ab4811d99b0ed22c36e804525000779ff0a73fd),
  (0xe3d6ca3b5548e10014628a1b8d60c50523087e003, 0x46084612497c63bce4fe93f8968d15a25dc0e103e219ec00c03f05857a09224e2c6588c4b480345a082b339a29e3ad33c547666c10b150769161b74022928001bcffc779ff0a73fd),
  (0xe3d6caaa70e8e10014628a1b8628291423087e003, 0x2309ec4432ee8b1962b449fda29429fc4be50098224a118c779c8968d107081e0b0af406a3c81a2d23393ce8e5ac8d57211a435a47666c10b150769161b74022928001bcffc779ff0a73fd),
  (0x4605548e0a31450dc0f41490a1840d004803, 0x8c084a03011cf57939def250711947bc9f56799838d6b31f4f2c42b27c61b5885691270a5e828be596b96f89eaba3fe5b8a0c9ecc893783c33236e8041bcffc779ff0a73fd),
  (0x2304417128e0da29436451ca291b0dc48c1e8290d44286103401201c02803, 0x8c2d60685a74815dd9147ed),
  (0x8c08e0d991b, 0x8c2748aece41c5880ad70ff57e66e8eccd8dba01149400),
  (0x460882e251c1b45286c8a39452361b89183d0d44286103401201c02803, 0x230b5a826b1f0858a81bcffc779ff0a73fd),
  (0x4605b1105c4a38368a50d914524e46c8b83401201c02803, 0x4607aa32ca1c0780405618482031a3a96ec6620cce968babd0f35960fe679f7d414022ea00c1996b6282d0809382827420076d6e3027483678b8c4e9e0d147a2c80802800d108a0d241a4c42b3a0867718fa028178668168ccdc59d212723c28a4de6bc1c89b9651056a2576720644b7d1c9a7b8d3f457e66e68c18c688301b74022928001bcffc779ff0a73fd),
  (0x38f5b28e0a39452ea3101e0c206802402803, 0x2304f399c31147278e312d09a26b18274205e402a0800408500901e77f198b9827aae84e3648a0db13220e40c047cb73fb9af1e13486b48cc4351d99b1b74022928001bcffc779ff0a73fd),
  (0x1bab8b712a8d489451460a004803, 0x2303cd81e01035ddc442b4081018b90ce9e5d4018312d080937623b33636e804115004a4a000ef3fe),
  (0x8c0b65c5b8947051ca29751880f06105206802402803, 0x1183c54363828c4b3e02400e09dae8504019ff07a542156a3c2a9b99ce2d13a959e661174fe9c6b5c9ee7b90d5a401bcffc779ff0a73fd),
  (0x11816cb8928a3141e0290d430804803, 0x1183908d55a5b8d3303393ceb3c2a91cb519ee4b00187ee0b0a6da25a428eb52049104038a546278a86c70502400e8eccd8dba010454012928001bcffc779ff0a73fd),
  (0x4605b2e2dc4a3836451ca29750781a86105206802402803, 0x2304f399cc3047278e6b40e5c69982cf0aa3dcf72d132b54766e06ad1f5d40184080245d0728126ec020a3c09daf061b5d940f5122d7808eccd8dba010454012928001bcffc779ff0a73fd),
  (0x2302d9882e2dc4a38368a50d914728a46c919170d43082903401201c02803, 0x4602bd058982068b48495168c277c03c02467279cfe7a296207b10086442b3951890aa393c75a268c690d693e7a50945c471a660a0435967855b852f43dde4cd1469d4183f1ea425060234cf01e55003c056912198fb00611f8c779c8a2f9613d574271b244b46880c04735d414645a781cb529096b7342d3a40aeec365c5826b1f076d7a5cc2f8c64dd8889af47666c3a3f147257009905e0858a80f0cc8769161b74022928001bcffc779ff0a73fd),
  (0xe3d6cb8728e67c371ac19e4346282914230cab0b405c024d3003, 0x1182164492609fcf455021acb44d184b46833cd06459cb6d135901c207b3802c01a8f23ea1144c82f0ed22c2928001bcffc779ff0a73fd),
  (0x8c0e3d6cc417128e1001473e2514370cf21a3141e82914230c2c0b413e0b804803, 0x23042318ef391f405824daa04b797338cae19d75cd14f1d1c8d699d6bf70a5e8a0cba4f549795402f59e1586ab908d21ad23b3361d1f8a6dd008a4a0006f3ff),
  (0x882e25689f121a30c04803, 0x23001cc4ad055c5402a842ad4785506f3ff),
  (0x1181c7ad9882e251c20028e7c4a28cf21a3141e82914230c2c0b413e0b804803, 0x8c2d801b2e2c779ff0a73fd),
]
private def learned22 : Array (Nat × Nat) := #[
  (0x1181c7ad9882e251c20028e7c4a29ac19e4346282914230c2c0b413e0b804803, 0x11846b51c9e399cb4b689690313c543638283b6c202400e1bcffc779ff0a73fd),
  (0x2302d9882e2dc4a38368a50d914728a46c8b83401201c02803, 0x1184f1d1c8d6b44cad339860ba8030810048126ec04ed866b40e4d572138d33059ed8215a444517cb09eaba138d927fcb70c88391ee4b035d414429e60160468cc7d5184ef0079dcc844e90ca994182d7c1a28e82800e0b2021241a4c4fb5709391a23b33608132437c8acdba010454012928001bcffc779ff0a73fd),
  (0x38f5b27c4a29ae18a05404803, 0x1184f1d1c8d6b44cad339860ba80308100486f3ff),
  (0xe3d6c9f128a31cd6029, 0x4611ad47278e672d2da25a406f3ff),
  (0x38f5b2e1cd019f1306b0628c32ac0b804803, 0x4608591249827f3d15409472d1355459cb6d633019c0160fa8453460c61bcffc779ff0a73fd),
  (0x8c0b6555387470800d014628a30c04803, 0x23093fad12ee3f897d10cf60494184589e3331c5ad14f1d1c8d699d6c731de7225a3401c20780c3f50491021b3c5462b630266ec026d8a5500bcd681c9aae423486b4e34cc16793e9ee4b00d14742c80849f6500c277603c7160b11380c037a3b33607cd083b48b0dba010454012928001bcffc779ff0a73fd),
  (0x23038f5b2e2555387470518a29ac18a0a45086a2c83085a034036024d3003, 0x460f453f945a25a3404926083840f05857a0351e40d16919c9e747278eb44d194086b23121568a34ecf01e484b5a06cb8b076d782641782162a0ed22c2928001bcffc779ff0a73fd),
  (0x46071eb65c4aaa70e8e0a314535c6b0628a10d459061034036024d3003, 0x2303dc86ad1f3ded8a2e9cc4093760276c9164ef2115004779ff0a73fd),
  (0x23038f5b2e2555387470800a3145146284350c206806c04803, 0x1184f1d1c8d6b4430f338622312d0813a100200102140247b9ee41db5881e77f0d5a4030db28b103d9ad039355c84690d691d99b1b74022928001bcffc779ff0a73fd),
  (0x118220b8b712aa91c224368a50a2803, 0x46042501808e7abc981c46506cb8b076d78099bb0090040c2d20175a3e1a9ee4f793eacf33071ad9615a4480c23f068a3c182d90e14bd0517cb09eaba138d922836c4ff93a28327b3224de67c9b0a2b622253b65aa7aab5dae08a3f69b16b600800a0080101900c00769b24a2364643651d99b0dd0611a20c00f0cc8dba010454012928001bcffc779ff0a73fd),
  (0x5b28e15438546c7c0628bd0d62d404803, 0x1184f622c6f844324f6862a2b3c52d383ab9ec7560c1c0a4cacb4bf73888ce880c56486338181337608a76025d02c048021ee01293e02103c0221e80791d99b1b53351cdbbe29417cdba010454012928001bcffc779ff0a73fd),
  (0xb65a3aaa470e14f83e226a5fc5e88302a2bc07003, 0x8c22a5164f61a17eec4324f260e4eb3c04c415ff9ea4254dc84c62abcc2b5791407392781748eccd8dba01149400),
  (0x71eb655523870a520f81442fe31c320bd0b40a4cc02102a1a457803, 0x4604260ad61a9bb9ecf55f92393c74e2350b3cc01a2b67080428265d00030100463768246eb7c0de46d4cd4758311b74022928001bcffc779ff0a73fd),
  (0x230441716e25552385506d14a003, 0x1183f79a18a8930935264ec6f781504002588ac820187ef164f60c6800024af088649e501ce49e05d2cf19e68a35059ada0f6593270b2711965809db3ccb05e9a435a71a58618d8d4be5f62cd19c2fd8cc161c6cf062c8607540246d6770ee00f1c70076cd175a3e0c9ed85635703ab8b1714762ca8e8356960666b60d9e441a2918f791f2311a27064a28d4b751992fad7262145f249cc664c88c298f18430230651c2109b8358c4ea118594450db31119b723b33636a66a3a3f145282f89905e0858a837c8acdba010454012928001bcffc779ff0a73fd),
  (0x38d554d11c2a372704cc628620504f8618bb0980b807803, 0x230adf13315144659e9c2c9d6a9db0636354495fa5fb19cbc279ab92d6),
  (0x554d5d1b9822887f09a1817c0ca8fd933, 0x2309f645cff76e1fa1104931b68b9a2313b57233aafccdcdba01149400),
  (0x38d554d5d1ba003e0608a21fc2687bdf032a3f64cc31024, 0x1183fde2e92836d2ef6d5cf4ae319c3130a97f6d2),
  (0xe355538546e8009c1f0304510f788f18a1881413e1862ec108af0980b807803, 0x8c08aa5fc4ec2f4a2a22fca3f2da67e9db40c036b5524d1158f42226c62d9ef2040c2265d0b163f79b7816b436d10442aa4c24d5ef02a3280534100a20200f040025b5b33836a66a3a3f14758311b74022928001bcffc779ff0a73fd),
  (0x38d68eaa9c2ad046e8009c1f0304a88d814418a188140c304205426003, 0x8c244f174dfdb345d3715b164818c752ddd0206145736b5963e2dbcd6e209262d53b65762bc88c4ed5c8cea2518d5696d65fac9499438166af00c50ca090fdc06b6a27f00f280e724f02e8465960bad1f158d5c2e28ec162571ecc6d0d5a68199ae4345263e70676620cc8441905282f9b740208a8021bcffc779ff0a73fd),
  (0x71eb61552d146e8410013828849cba8a30c40a004003, 0x2307ef45931f26126ad039bdef02a08004b6502fc2d90d62b9b600c3f70102a82e1ff62195f824865044c28140f11198c6062b262f58d8894ed5a196bad12eb3da33cb4cc18da99a8e8fc56620cc29417cdba010454012928001bcffc779ff0a73fd),
  (0x38f71ab615538546e5209c1f0304a88d814424e5d4518c50c40a06182102a13004003, 0x230b1a97ec670c564eae4bfd388d40b8a3b68adaa1a293167b6b20f2383fe46237c8ac779ff0a73fd),
  (0xe35552275a4895c2a37270608a212721e314310280d630c5d8210980b807803, 0x23098aa20e6d5718ce189854bfb691fa76d6aa49a81030a2d9ef36f02d8b1fbc22b1e81130c3436d16e1fa04f02e099add88c86e0fc2da7e251c9849a8ac4347bc0a8ca014d0402882404101007820012dad99c1b53351d1f8a6dd008a4a000a73fd),
  (0x1181c7ad8554aa0a21272ea1881402102a02008803, 0x118489e2e9bfb668ba6e2b62c903190206145736b6de6b6aec5795a5b5966af04fe01e500ad09e05c08cb2c175a3e2b1aba2092606ad2e0ccd6eae4674bf5928628650487ee035b605c51d8684b13a96ee0b56f1658f8a232cf5a26eab54ed9128c51ef6d7094138e2cb05c1928a352442196bc2836b44f55b2b719b54232e9cc664c08c19af18128e1084dc1ac616510c09d536a66af9c19d9883321106414a0be37c8acdba010454012928001bcffc779ff0a73fd),
  (0x71adcd1db463048cd9f1810504fc13803, 0x8c16d659a2b15a8aea160ca3190e83d13fccb05f08cb2c158d5c1ab4b83335bab912757668a525000779ff0a73fd),
  (0x6e67f4a186d05009c09803, 0x11803290b43c8f45541196582eb47c779ff0a73fd),
  (0x8c0e2db9a3b68cb491bb3e43c514f79812ea50c518c50780a09f82702606806003, 0x460b303193802321e44422da160ca53419613849c7a2c3002231038ac40c16bcbd69506b6db3f62daadcb055d9d238b6da0711901b2e311889098109e07cd081bcffc779ff0a73fd),
  (0x15e23931e6344b86c4301f40d00c, 0x11804580111f83045a0f0bec202500444de98881c),
  (0x88ae3d6babc4725150e08e12e1b0628280fa04c0d00c, 0x460c3c310bec4083a83c2b60020f9038b0c3c8a347a28ba176dd31580422aca84159498cb300858a81bcffc779ff0a73fd),
  (0x46088ae3dba2d770eaf11c9454e68704b86c18a0a04a8270260680400c, 0x118145c7a2c32168ac038ac48c4858182d8b832512cd6d69cc57d5a8af18c8764fd0fc235b783d3df0323ab07cd081bcffc779ff0a73fd),
  (0x23044571edd16c38b6e6b5d1dbfc68ce1d69239320cf90f1453de5d50e14318e28c6283c0504fc4a82702606804003, 0x4612514e62d6e0c5d0fdb6d86b6df129a9aaecd15b69a638b32d8ba654ae4c851ab6e270b272fd64a0288a8314328a505f2928001bcffc779ff0a73fd),
  (0x46071eb61c5b894768e4a297518a1881e02804204c04003, 0x2303df894d4d064756aecd143568fb8b32d174e68ae42885c0281815ca0187ee095b804925e4432ee141b707b31b4c78611ff07859e5d8cf1e890d4bea1ccf470a5e80b1139689a33733448b268edc4cf16a99d940e9f5060fa0601bda23c2bfa786448f0642b27c6259ea8e792278f04401e04593ba8c07771320bc0f9a10769160454012928001bcffc779ff0a73fd),
  (0x46071eaf11c99228a43c4b02e03403c06803, 0x4604c11252e2a0435cd681e366f0d6c84a3174fb0e44ebb709da2000b0894cecea77221aee55a9ddc8743086023f3852f431da9a271b2a209732832e3716748afccdc4c82f1b74022928001bcffc779ff0a73fd),
]
private def learned23 : Array (Nat × Nat) := #[
  (0x1181c7a2757a60ca28c718603c06803, 0x230996b8b35b572148dbbb2965782b640635904a072275cea75120b1874220c81bcffc779ff0a73fd),
  (0x1181c7ad857a8e4c194521e31c4b0c305c03c06803, 0x1183548fe4bb2d134b43608efebacc8002d44c067675d58ba2785a29a2b8b32d57264310cc9c4925e23509e31e184873bb96a99da256e31320bc525000379ff8a73fd),
  (0x23038f5b0e251daaa472648a28960d41801303503403c06803, 0x8c0b8e0c0bfc582fd80212227d0541391e0591090d8dc01a8da451c2151299d8cc7d95a9ddc5149f10e84f1c8063008600ae4cb48002c2346d46c9d78080c49c575d21aeb76e5d705d9b1c230dc99c4871388fc305b91ac9e5abd352576dc4433a786244489e4e630095e12914c162271a306307cd0837c8acdba010454012928001bcffc779ff0a73fd),
  (0x38f712648a3a1f5225146706a3940981a82e, 0x8c0bf62c171c9f4150302ff164424008488230dc84e4c71389963637006a3690caa7228e10a894cec021802d4eee04062e433a786244489e4e609495837c8acdba010454012928001bcffc779ff0a73fd),
  (0x38f716e25552395768dcc918328a0a03502606a06c04003, 0x4603cf3116e81ea21cea18d0c43170405fc0b5b98e44580cc7da3a01024212890e84f2cb0a428a4f8a8428d478510e6ddf36e804115004a4a0006f3ff),
  (0x1c7b8b3045143603c0d430804003, 0x4610783fdb708747b9689a32d533b540632281ff9a2187a2430d219d3c140f101017f0c4f152f5a540b12bc365c60454012928001bcffc779ff0a73fd),
  (0x1181c4abd30651463823, 0x1184cb55c85138b34551c62ed10c3ca4a0006f3ff),
  (0x19218c0a013008, 0x8c079e6236bc3d4438a0b421cdbbe6dd008a4a000ef3fe),
  (0x38f5b0e2dc4aaa472aecc918328a0a03502606a06c04003, 0x230b73a35321),
  (0x1181c7b8d5b0e255e937306514878c712c06c07803, 0x460067899d66ba2971fd9a5b4338e5a1aa510cc9cfe50b23509e439ddcb54ced12752b7137d4454aa72018c8403c8924bc6c9d5b163abd9e8d382c2fe31e190d14d1410b7489905e08a802525000379ff8a73fd),
  (0x23038f5b0e2dc4a3b5548e4c91452861b01e02804c0d404003, 0x1183574a25398cc7e43a0104834a65b386bb6eecc50098232932e2e9f602c2fe6e1d4a080c351299d892a085a9ddc4201dd05860a1d0c231da9a271b2a209732bb6ec70a5e86bbb8d4197138b32d572dd6433a7862b751816e81800de065b949a6a00947bf0d147617a6605c02800c3f7014450afccdcda99a8a505f1320bc3b48b0dba010454012928001bcffc779ff0a73fd),
  (0x23038f7128e4c194518e1b04608404e0d409803, 0x460c3c310bec4083a83c182802116060b6a080c2c5605b0f228d42edba1e9ef84643b094d4d124982633214c560118f0c25021acaecd150d4bea1ceee679150e2ccb5c297a02c44e5aa677164d1d5c85128307d0300de8922340511534488f2011164f22314744b0c0882219d3c2641781f3420ed22c2928001bcffc779ff0a73fd),
  (0x1c6abf57a67c1e03b, 0x460b9912d1a263c320604f589905e1da4581bcffc779ff0a73fd),
  (0x1c7a1f236294c503c1840ec2881a, 0x11808d48b5e090434743e208b54ced1284280a23a28db800084b86c23c0784790ad22439b77c6f9159b74022928001bcffc779ff0a73fd),
  (0x46071eafd552bd32460d0f99f28a46ca18a50dc6285103c04e1440d003, 0x118538c6c6e00ce8ea16ccdc51c2151299d9bc0ce5a9434b127a80b1369089d2182de05149f15c996b8b6ef07081e030fd46f9159b74022928001bcffc779ff0a73fd),
  (0x44e51ca19d63a41f428803, 0x118011c0621c0388e71b1b8033bd4c5c4aa1470851cdbbe0f0cc86f9159b74022928001bcffc779ff0a73fd),
  (0xe3d6b99228e1b8510270fa03c83003, 0x11825e04f2731fedb809463ab44d181a192344f5643608633a39c8002b2f404407008e39b77c1e1991b74022928001bcffc779ff0a73fd),
  (0x71e8ed552bb32460d0f91b2861b8c50a20784282c0270fa1440d803, 0x8c09901e04b86554082c08f00447467aec08947c00a23519d1d20e103c06b79916bc120868e87c4116a99da256f23a91707402056585214527c1cdbbe6dd008a4a0006f3ff),
  (0x1181c7ad87128ed5523932460ca291b2862943608c1080f01402706a04c04003, 0x230022bab01d01881f164e341cb77b45345881bb2e2ccb55cb7a0569122100ee3001bc0cb78a1d09e469ba81e8f3d5e9a934306e09cbd25eb6b8c46d7abadb226db5a672d28505a106cf1518addc6d4cd4d18319b74022928001bcffc779ff0a73fd),
  (0x46071eb61c5b89476aa91caa832449c8d86205008404003, 0x8c10f2232cc10b06518c9bf1e89fea203104422d8ac5e4141b707fc1e10e77704e1273f5920dc4cf16a99d8022315a268c0601bd1244680a22a68911e4f22306044110ce9e5765c8313c541c4640305af2f5a54ae34b8365c61816f504adda50304c191d5882b281756741ab4804563a8c36e1286db228af702c591972b2007563e049bb00828f00e2921cdbbe10b150dba010454012928001bcffc779ff0a73fd),
  (0x23038f5aee255ea37400608a297518e8681482704206804003, 0x4609d04fd92c221174453b705416966c198858a34040ab0f46271e46160898481017e9fb16d06cc7e0d0c815b960ab3057145f3ae14bd0be5f706cb8b71668ab44d1a2c9a3a8307d2b86fe160db41d1b5b4488f51d12c049bb81f34203c3322928001bcffc779ff0a73fd),
  (0x45b6e6e1ca29fd56a25c6295f0420cc0d003, 0x8c192c9fa740453b73360cc42c1943d16184422d01c56207cd081bcffc779ff0a73fd),
  (0x46071edcda32003045155a97e11c16c9f82107206804003, 0x8c192c9fa740453b73360cc42c1943d13fc5632f88845d0a82d20207dc193db06a5af062df02535554086b33c7a22b86fe42b27c020f33852f4024e3630af64fd7482832ea145f3ab44d1a2c9a389905e2928001bcffc779ff0a73fd),
  (0x1181c7ad86e6800c114556a5f84705b27e30c1083902406804003, 0x8c1aa05703bcfe868802254128b6ab43e74182d78a2bd90d5a402b02e80b1350c278568adf28bc1444c82f0409921da4581bcffc779ff0a73fd),
  (0x46071eb61c5ad7712af51b98228a5d41493f21630c138fd04206804003, 0x8c20aa8bb542219c71fd0d16860dc2516d5687ce936f92060b5e28af64356900ac0ba8b13c6309e15a29a295c5607160aeacdbe82c2a101044f06cc7e5f3c801d5c606cf15119cfc315bdcff83c21ca1a4310a2dc4f7cda99a8e8fc51320bc102648769161b74022928001bcffc779ff0a73fd),
  (0x1181c7ad8882e2dc4aaa57a8dcc11452ea0a49f86b21630c138fd04206804003, 0x230067ac4a40378bf8a0b6f09f70eab30577166fa88c1b09b7c90a05e41457b213849cae0778b013d0b0a8404113c0112a198dc12f9e400eae30182d797ad2a0d9e2a1ab4806c6e00ac0b802c4d0dc2768624468c278328e10b10cf9d1299dad56fb36a66a1026486f9159b74022928001bcffc779ff0a73fd),
  (0x28a1bc14808, 0x23037701236b189e2a0eae2c779ff0a73fd),
  (0x1181c7ad8882e2dc4aaa324608a29750dc0a41382105c06804003, 0x1185bf07d3ca13c9d32113a43028f15d9720684af571e468d4910779ff0a73fd),
  (0xaa913abb3243382d0d702402008018, 0x4601b908c5622717305d39c030254282024008380be15401236d0813241bcffc779ff0a73fd),
  (0x71eaa913abb324b355a8dd19c3101e8d718006804018, 0x23070e93e5fe2b81de2c04d4e70d48022540283240c1728291940546621457b2165bfc0712c01044f0813241bcffc779ff0a73fd),
  (0x8c0e3dc62d8712afd552bd32460ca291b0dc42c6182704206804003, 0x8c2de21397a4c46d7940c131457b86743b4505d48baba40b171267aec01db800dafa61a8da42f9a40677a98ccd5f28e10a894cecde0672d4a1a589462749eb0ea45c2549fa02c4e4309e490e84f2cb0a428a4f8a3c2891a990ab932d5660ae3441806f9159b74022928001bcffc779ff0a73fd),
  (0x38d5b1169a3abd340640c19450dc1b01e0291860ec57018, 0x2306a92d138e3f91b910cc9db69782352753fe4e9174fad124ed37137d4451a6d0a3549a6a00945b506022c008360a247601053019d76025ae64da99a8ed22c36e804525000779ff0a73fd),
]
private def learned24 : Array (Nat × Nat) := #[
  (0x1c7ad88b4898c81373066784c0c42160d409018, 0x2309c72d0f45684f887f1f344a2de0302540041c01632e4be7d84433276da5e08d4278ff83c45d3eb439434dc4cf16a99d8409922928001bcffc779ff0a73fd),
  (0x46071eb61c4aaa57a648c19452361b81493f21630c1d82704206804003, 0x1180950010700305bc0b1a945f3ee04a3e14413ec4466fb1727e5b84ed20b18744ae064d3cc04b5ca81044f076e040c8eac356900ac0ba8b13c60589a8613c299c9eb6de6b6d14d14cf87998f0c857214ae2dc055e9a92bf33736a66a844190d18318d10601320bc102648769161b74022928001bcffc779ff0a73fd),
  (0x37044ee1d5e2391881681e83502a27c0d018, 0x2303850cef5241a532511f6d402e20cc5cc128f8e0c0950c779d8020e012d72a04113c204c90ed22c36e8041bcffc779ff0a73fd),
  (0x221a2770eaf11c94514a1b85182927e30c1d82113e06804003, 0x8c01a0d828dcde2ec3670d741a532a02e884b46c18ed4d128b6a3335741808b1448ea0041b033aea40829803b7056dd3f2048db4191d5c5d3ec0b17b21ab4805605c0162686e13b4742761058c38c278357e66e264178769161b74022928001bcffc779ff0a73fd),
  (0x6e68e4c789727e0cc0d003, 0x8c019485a6f47a27f88845a158b6a3b48b0779ff0a73fd),
  (0xdcd5e23943c1b84b83c0524fc0d003, 0x23077598ac022181b42083880108b03170731a2be0414c1395c706ab8a1d1f8a6dd008a4a0006f3ff),
  (0x2bc4722643708c4302040f006, 0x23040e07a209310bec02057c3c2b6036572),
  (0x8c0db95e2394e6264372180422040f006, 0x1184945c18ba27315f3f4edc631da845b8486f3ff),
  (0x4c86e27e2047a003, 0x118057c040b603664315450c2b02d8747e28ed22c36e804525000779ff0a73fd),
  (0x8c0db95e2391321b8312180422040f006, 0x230b8527056a),
  (0x46071eb61c4aaa472648c19454ce46c3706205230c1d82704206804003, 0x4611723f50f2e03e4446745a62df531937a6220704422e07a3c906c2be0203500107e81d70c42c51a3cdc2db69a645d32a0fccd4dccd10c5600b447857f4f0c010798415c98c2b9502089e0edc204b79d894d4d46a13c63c3090e50d2188516e2678b54ced12b833852f4138d9428be5c506d94412e65065c6aedc107d3ca13c9d32113a4264178204c90ed22c2928001bcffc779ff0a73fd),
  (0xe3e20ad757a8e51b99243e46cbe8c407a3082903510004817008, 0x4606620a840628af64040b705836d315802049c9441b03218851544fe40108007d3f5114d8e2249b8410d1c8450d21f1041d1f8a6dd008a4a000ef3fe),
  (0xe3e20abd4728911b99228eda50f91b2825f46203d1841481a88005c06804049, 0x2300e981236d008424162f64594158a26623a04f61511ec0b132c5d37e1b5f4c351b49b886f94708544a676b55c38082278d10600813240f0cc86f9159b74022928001bcffc779ff0a73fd),
  (0x1181c7c41554d655ea394488dcc921f2361b84b06c1880a46103b06a1a04003205c06804049, 0x23013b1088e902c1b033aea40829803b70f27dc405e8f115c9968507fe6ce1945149f95086338b0c8140bd26396f0272d48021161320bc1bcffc779ff0a73fd),
  (0x8c0e3d6babf554af51c99228e60d0f99f28a46ca18a50dcbd81e03b04e04c0d003, 0x4616f109cbd26230f0505d490249619d1d286c10c8450d0ef3fe),
  (0x46071eafd5540f57a8e4c914730687ccf945236260370ce0780a46103b04e06804003, 0x8c0bd21391e0505d48d8dc019d1d451c2151299dad57115e8dfa50304e278660a2bdc17574863ae6408298058b890246d62641786f9159b74022928001bcffc779ff0a73fd),
  (0x46071f105552276b2af51ca2446e648a398343e46c6203d1840d4bc08005c06804049, 0x460e2027ee1e5e8f10283ff3670a6140bd2d51b595c99684e4788b6702e2cdf46c6e04270e06e21be51c214688300df22b36e8041bcffc779ff0a73fd),
  (0x1181c7ad8882e2dc4aaa472648a291b0dc1881482704206804003, 0x23039288254b0246fe62bdccae6c611649922892e4228690f8822d533b44ae260d94bc0822783b712289aba3311dc18b8821d09e128f808b9a091a369abd3524460d80c8eacac3339766c708c372611b21ab365c0c6cc574d944d9b18356900968d10fc8f81991f44e23f19c487184eee305c34c0b7f03840f0187ea991148b922802c44e36a66a3a3f14d183184099207cd083b48b06f9159b74022928001bcffc779ff0a73fd),
  (0xe2d5ea39440634ea03d2140ec09008, 0x8c11fca8d8188b7b9882c00),
  (0x1181ba2d86e6af4a3a30, 0x11843a1a29a2c593eb7160af174159598288d10602928001bcffc779ff0a73fd),
  (0x46071eb61c5b8944caf51ca9432460d0f91b1303101e90a1840ec1a82102406c04003, 0x23040585020328df4c0205b86d26487e4ca19552aa435ec6c6e6ab305771668ad14a099f3f9af008689e3f710cd6016047ad30f8008400449fb1066b9114d8c45ee2c331f68a293ab730a0469f603e8fc0be7c9854662355b0a28af64b73fc15c37f0b06da8cbe0c09392970f35104a9662dc54e93d61d008236253eb2c7c0821a3b671f943e208dc4cf16a99da3b3361d1f8a844190688301b74022928001bcffc779ff0a73fd),
  (0x716aa913abd32446c2d03d2143086b81f02406c04003, 0x8c10562c88489f2fd8461b9160aa027154c5d60a1d210c3a0104504051b388418a54b546c0c01074c413928020e00246da3a3f141e1991b74022928001bcffc779ff0a73fd),
  (0x460718aa9139832be2d40d803, 0x1180204e8415acb0a427dc3aae4cb55982b86f3ff),
  (0x8c0e3d6c38b712aa95ea39550a50c918343e5148d8981880f4850c20760d41081f02406c04003, 0x2309d845d192881f70dc4df55c852b8b7196da0f62c8f5d1183615c37f3fdf3a5f3e4c2a331136f92024e3828af642cb8c2d13751b5f4c351b496a9db14708544ae2e6d4cd46f9159b74022928001bcffc779ff0a73fd),
  (0x37344e51417803, 0x46008c1954e02f0ce0a286f8d106036e8041bcffc779ff0a73fd),
  (0x46071eaa913abd4485145115f16a0bc0c803, 0x23013d2cb07f3a1056a0b6f09f70eab30577166fadc5c6c379ff8a73fd),
  (0x1181c7ad8716e25552bd472aa14a19243e5148d8980dc1b06203d0d43081d83504207c0901b01c0200c803, 0x460f9d5a271c7fc1ee2c87436d39b68a688dcdc5a2182aa2ed8c2894e0451fac6504611208f178668410d1d0f88237133c5aa676895c71a183722306c2b86fe4dbe48093928a07fe1452242c8f80412a58503c40ac84666359cc579b16ed292f5a540b12bcbe79019f23631e45c605c688403b9b53351d1f8a3441806f9159b74022928001bcffc779ff0a73fd),
  (0x1181c7ad8716e25552bd472aa14a19228a46c4c06e12c1b06203d0d43081d83504207c0901b01c0200c803, 0x2300460caa701786785143a22c9c744305505895e8bb540c084f1fd0d168a68cd0c1b91a7d82d0f9d26df245f3528515ec95c37f0b06da049c94412a598af3631e1847fc1e10eb8e9b53351d1f8a3441804c82f1b74022928001bcffc779ff0a73fd),
  (0x38f5ae649101821301b84206a18405407003, 0x8c011e410d1c8954f21d0783f18147fbe75689a334508728df4c369c702c5ee0a291210085e15908cc579b02c4af2f9e4063c8b86f9159b74022928001bcffc779ff0a73fd),
  (0x5a08804205b0d47486108302a04c83003, 0x8c1814b44d2dfd8441f8a9e885f7a51be98890479ea7211b4e380b12b46f9159b74022928001bcffc779ff0a73fd),
  (0x23038f5b0b5d5fabd4726491014730687c9988407a1a86101502606c07003, 0x460a9e3f1814448249689c702c4d267e5051643a06553bb4293c33e1e6d14d157804338b32d89e3f6ae4c8621993a34f722f884615a448515ee05972059e1587bc8fc40217a32f83315ee65c1c44e804111670c2c40f8410d1db38fc9080774623be8eccd8688301b74022928001bcffc779ff0a73fd),
  (0x1181c7ad85aeafd5ea3932451ca291b2662603708407a1a86101502606c07003, 0x11802197849e44f0ec68671cfecd2d686051f8a132100f31643a19e8d3b4534571665a2010bd5c990c43327315e6c8d4278c786121d721302e3e87c4106883009905e2928001bcffc779ff0a73fd),
]
private def learned25 : Array (Nat × Nat) := #[
  (0x71adc95e94726620c0d803, 0x2300411d09366ce1cc88cdf5a29a28d10602928001bcffc779ff0a73fd),
  (0x4606e4aa913abd28e60cc61332fe06c07003, 0x4609543a0102504049658522b932d716e462e10f84021799afc61d1f8a6dd008a4a0006f3ff),
  (0x8c0e3d6c38b712afd552bd472aa14a19228a46c370960d83101e86a1840d41081f0360200c803, 0x2300910461b909c8702710e45c4aa1d00826ce1faa43da0a080a18b724301e425f108c2b4890a2bdc2e0a76161c71199500dafa61b1b8087c9c9b886f94708544a676b55c88985fb944f52104e4a00837c67a9f012362022e3c03011c1c382096b9547666c6d4cd4747e28d10600786643b48b06f9159b74022928001bcffc779ff0a73fd),
  (0xe3d1399228eb34a183c04e06c04003, 0x4616f20f479e1397a4c46d78a0ba919dea67522e0e80408ef3fe),
  (0x1c7abf44eaf4c914728a0f06102706a06c04003, 0x230a7b1d4f530711a233aec04b5cc99f0f231e18eb2dc98a06098baba4198fb63441804c82f0ed22c36e8041bcffc779ff0a73fd),
  (0x46071eb5dc4abd32451c4c86e4b42586102706a06c04003, 0x8c0788141ff8bd6bf0a16f3198fb4410d1c8403ba1cee757265a7f3549c59a2ad1346689eaca43dac3d1e7af40442180826235200620798ef3c0711a233bcb8747e28ed22c36e804525000779ff0a73fd),
  (0x1c7ad74728dcc91470dc3081381501e02083003, 0x1181ff850b798503c40f479e5eb0ecc461e1027414360864001597a0220ef3fe),
  (0x23038f5b0e255fa3b554af51c99228e60ca291b0dc9684b03c1841601383502a06c04003, 0x230b7a07a7fc09cbd26236bc4f2730a15ef09483a0e103c06b94a3532157265a410d1c8403bb8b0c843a18463ae644bb94140f5122d78287c4116a99da257271320bc525000379ff8a73fd),
  (0x22db4728aeb007803, 0x46004f1712a42f0cf0a080e9b7402),
  (0x22f2d88b4899a21463062657b096, 0x8c1aa47f3d25689c736d2f088664e7fc9d11a93a8a73fd),
  (0x23038f5b0e2dc4a3b554af51caa85286489b9452361b84b06c1880a4350c204e0d41081f0360200c803, 0x118013c5c4a90bc338282014895cb22e9f5c5972b6e26fad0bcd111798af404475408a7514a406207b671c365634c0e2345b79adb4534512d732e2ccb4c793f2b927c28ae549614ac2b48937f2281457b8f12e4008298058b89301718048dac1db92abd3524220c868c18c769161b74022928001bcffc779ff0a73fd),
  (0x221b7144e834a28bf, 0x2309f645c3426e0670afccdcdba01149400),
  (0x110d6a22770e8e4c8a0d28a33c1e02706a06c07803, 0x2309f645d0306e2014822590a04a90b804f17ae5cdbca65063f21d00826ce1aea02e884b79d2f404475408a7501095f99b89905e36e804525000379ff8a73fd),
  (0x443554e1d1ca3528c645069452ea1b86102706a0540d803, 0x118242d780433692c589e2271746495b5e53712b02e120487a3f0e80413670d750174425a3441c20780d72f3bd7a2b34a9d699daad53b622d7860e9c251293b2a327919dea43335744c82f0ed22c36e8041bcffc779ff0a73fd),
  (0x89ca39451a242813803, 0x11853d8ea7a98388e9),
  (0xe35c3b6831a2608500e, 0x11810c93e7a5080a065021ae6bc7a15f99b89905e36e804525000379ff8a73fd),
  (0x110dc6a2770e8e4a394531a2848502702a27c0d803, 0x23039da0902f1758269f10c8a04aa08093f3a0104d9dcc85c21c80c0470711d025bcb867b98b6f0fb8ba7d88349c5b886fabf3371d1f8a3441801e1991b74022928001bcffc779ff0a73fd),
  (0x8c0e3d6c441716e251daaa472aa14a19228a46c3102904e08404003, 0x23002b00c40f2012f46193f01caf7a1b04312de741d02a41d29c0105535e8dfa7522e05e19a116f73174e6f13c7ec830d1acb1f020868e87c410a08042d533b44ae66515cc0c56010827252100ee048db505860a1d0c24664c05cc2fc2c5ecc433f570a5e863b5344e3650a2f9713d5762836ca209732832e3716748aedcb49a6a00947c00647561ab480613bb868a3c0387120581a80a0348c006f032e281b5bf4da99a8e8fc51c95c0264178769161b74022928001bcffc779ff0a73fd),
  (0x1c79383e0cb052898, 0x1184b5da185e2cef28269e601b3c48da99a89905e36e804525000379ff8a73fd),
  (0xe3d6c2aa3684e0f83e26585109a8990c40f445008, 0x1184c7e2182ac5915245d8d4d0cb5cf68cf34109a2b86feb3bca09378f0127060d97161bcffc779ff0a73fd),
  (0x46071eb61552265766d0a41383e0608a20a50c430c2c8c103602006003, 0x2304923240c668263f15cc35675f91eaaf9278175164549a297fb432d688657ee2cb05198c62b719b2e5cd25c08d8915f30388c80b0e361b2e30091b583b73612ee6acbc248994d88ac4727c00e6ca81c8440369b53351d60c437c8acdba010454012928001bcffc779ff0a73fd),
  (0x23038f5b0aa91323946e6d0a4138304510528c70c8188148c318203804003, 0x23006345730d64936eb3b1b597849132e803d95f8ca9bc44637693c0ba0246d62b1ab81d6328666b568a5fed0cb58b87c196a6c488657ee2cb05198c62b719b1108ca179154b922801973701447815908cbe7382b8c672fe31a634638f78c51b53351d60c41026486f9159b74022928001bcffc779ff0a73fd),
  (0x6095110e18e168148ae, 0x1183be0be2a12b86b7020a40199ab8779ff0a73fd),
  (0x38d554af51294426a2bc0d003, 0x4609b2408184221195b79ad98d19f4220c81bcffc779ff0a73fd),
  (0xe355522744a648c12a2288294638290420540d003, 0x46045e1115ea199adcc6642ab92e4576e744f02e056b9c90c6f443a270229d909974005871b118dda6d4cd4758311b74022928001bcffc779ff0a73fd),
  (0x46055489d129b4324609511443de2946382904206804003, 0x2309bfb713158ba666884255b54d43240c6414c661791562b9b5b6f35b15ab6808984a207c497f19d5765c80d98fcbe790170f1f571e4649bc78365c583a36b026e76e2cb055b8cd9724507ce0cecc41990883204099207cd081bcffc779ff0a73fd),
  (0x4606e4aa8da1824185000a008, 0x8c262a884255c582bab8f2324de3cacb874365c595c37f0746d61bcffc779ff0a73fd),
  (0x71adc95daa224a4390300e, 0x8c124415908d1098a97cef8),
  (0xe35b92aa57a895c2982544f88a21fd24a4382d08a02a2bc07003, 0x8c1fea9b9099b68bb0569ba8ba7d85f2fbe209262b973e3f0e5420afdc9849c2040c210085edbcd6cc68cf98aefa57e66e6d4cd5088321b74022928001bcffc779ff0a73fd),
  (0x8c0e3d6c441716e251daaa472aa1531b452864804003, 0x8c0184811ca9b78e31f8ff54e1cf620b0093721318aaf30ad5e42010a1b68bb17cbef0ccd6f174fb15c9724412e6576e7ee2cb055b80817041a0711901b2e30915f303a7070b0e3604dcf48644c9080772812a04fa0a04b79837113e43a2704f02e09a85b9fa9c32653622b11c9050383e00736540e42201b40cb9e1ecc6d44659eb3cc45689baad53b644ae70e0c9451a9220a2f920180802e2200593b9aa11974e633260460ca384213706b189d423027545f347943734048dd618ac9013b7b1190932498bc181d500f1c72bf33736a66a3ac1885282f89905e0858a83b48b06f9159b74022928001bcffc779ff0a73fd),
  (0x8953a13518608004803, 0x8c18f6818088453b00b2a3a0d09620b56f0779ff0a73fd),
  (0x1c7ad85548e51b9384e85109a8a518e1906183404002402803, 0x8c12222c80902b21180c04064d8fed0cb5cbe738024866114eceb3d064bf8c698d18e44a76cb54b3d11ba08ef3fe),
]
private def learned26 : Array (Nat × Nat) := #[
  (0x38f5b08991ca37270510939757bcca09883404002402803, 0x46131f8b1be0d03185a196bc432bf0c0eaab3d065198c617f18d),
  (0x71adc9552bb28849d04020, 0x8c18be181d551098a97f19d),
  (0x23038f5b0aa91caa83685109887c06802402803, 0x4611746d9bf69c1d5e2e9f6060e058824985fb9c95cba2370de93ed04488cb3d689baad53b644ae867eacd5030113dc02564c0484f80845951d0684b105811624a64c467400889b1266e844939b0315920266ec7165820480215b8cd8bad1f2e4e9ee0c944353dc235244145f24078045398cc98118326e0d6313a84616510c09d557e66e6d4cd45282f842c540813243b48b0dba010454012928001bcffc779ff0a73fd),
  (0x38d44ee1d0fa0d28a1b8630c30400b804803, 0x11821184926098ef3b5021aeaecd6c4b4680fa02a355c8cd9b469b76688382321647aa8633a9b101a80a226158170309dd8124409d27a83853ac0589a09e4e9abf3374220c8264178769161b74022928001bcffc779ff0a73fd),
  (0x71adc8c909e, 0x46137d4460d8ae9b289b3631b533536e804525000379ff8a73fd),
  (0x44a640371d218409c0e003, 0x1183cc04b468934a5607081e2492f00601f82c2bd36a66a10b150769161b74022928001bcffc779ff0a73fd),
  (0x8944b8c407a28404803, 0x11835089a7981d201312d72a079dfcda99a8ed22c36e804525000779ff0a73fd),
  (0xe35b922770eaf50fa0d28a1b86303d06827c04803, 0x4600823a2e900611f860ba302c2bd03459c07804461ba482488913d56cd9c7089b8360947c56de6b688cdf4c78641b53354220c82641782162a1b74022928001bcffc779ff0a73fd),
  (0x117dc6a2770eaf1069450dc314850c204e27c0d803, 0x1183d48a25398ce8f13a0952834a65b386ba804c112541063bcec4b46883840f1949960300fc1615e9aece86dd9a6068b388564fabf3371320bc10b150769161b74022928001bcffc779ff0a73fd),
  (0x8bf10d6a22770eaf11ca0d28a33c6203d1420d004803, 0x11820ec59010206e3c17ae5cdbca65065da2807ce19dea4253530a26af98ef3b3a4026ea00584b5ca81e77f1da4586dd008779ff0a73fd),
  (0x71adc96a22770e8e4c921f41a514370c607a0d004803, 0x230ba59080770308fc305d181615e81a2ce03c02230dd30124448cc7d88ba7d827aaee209732bb74a13ae8eafccdc2162a1b74022928001bcffc779ff0a73fd),
  (0xdcd1399228a36404803, 0x11800540f3bfaf2e1613c9cc4fa0a42504f0b202017867030b298dba010ef3fe),
  (0x1181c6b725a889d1c99243e834a28a306808404803, 0x8c25e8e15d354197103b42057214a09ad083678a9807b818861a1ab4801000810a0121840221bcffc779ff0a73fd),
  (0x1181c6b725a889d5e23932487d0694506808004803, 0x230ba686cb8b18968c0ed0541337601200a395946309dfdc297a09eabb5065c6115004779ff0a73fd),
  (0x23038d55489d1c99228a0d004803, 0x1185d34365c58c4b4607682a099bb0090051caca3184efe27aad89b83622337d70a746aedd400fba7b7174e14100214006c6c6e00d6ac843a31082c61d699da94708536a66a37c8acdba010454012928001bcffc779ff0a73fd),
  (0x88ab5db79ff12a3f004803, 0x8c007312b93d71534a1884c),
  (0x1c7b8d5b0dcd6babf68e640a286e18c31404803, 0x23001cae2a5b89596cd0ce39fd9a5ad0f453faea44d3cc2219938968d046a13c0e103cc0257b6d2f001807e2492f03451d1ff0781f4059174fac1244882c2bd1640428733d19c657458cb133997c068b409f65010ac9f36a66a10b150769161b74022928001bcffc779ff0a73fd),
  (0xe355f99218836410003, 0x23004f0bc33e0949cc671e1c4f3bf8ef3fe),
  (0xe3dc6ad86e6b5d5e99228a08004803, 0x4617530d9e2a312d201337601200c5d595a30dd506b56414708768a68a63c3215e9a91a30631320bc37c8acdba010454012928001bcffc779ff0a73fd),
  (0xe3d6babc472634a091712e0f407803, 0x4604fc30d2f41d029c8002a8ae2f11ec5f08630050d61e882b92205776392b80dba01149400),
  (0x38f5ae8995e2390dc504c591712e0e804803, 0x8c09f81d02a0c34278b432b1f404e3f0cb90c72521ac3c5d40184080240938283b75628201062a5044002580c40f1d1f8a392b80dba01149400),
  (0x38f5aeaf11c94331605404803, 0x4604fc0e815061a13c5a1958fa0271f865c8639290d61e2ea00c204012392b80dba01149400),
  (0xaf11ca1c28203c7c003, 0x8c09f861a5e83a05390005515c5e2392b80dba01149400),
  (0x88ae3d6babc4729d50e14331a31ca08bd05203c08003, 0x118258d046119864fc5a63721d0aad055a6882c014305f23ddd645c02806f3ff),
  (0xe3dc6ad86e6b5d132393245148b87c06808004803, 0x46083a40dc766193f1698dc8742ab41569a20b0050c0153ee02d1f5114090fdc06bad21ac3d01c52a40ad5c5d39b0266ec026eb062bf9ca08008c4f150daeae9c92c4160458388d01254be25bcec4a3e2980a4731e1841a28e90e67a0b202121593e4fb848613bfc433f531103a27aaed5c9724412e6576eaa264178769161b740208a8021bcffc779ff0a73fd),
  (0x1c7ad75788e4a2a1a2181f004803, 0x11813f0c34278740a91f40502f0cd0821a3a1ccf231103a392b80dba01149400),
  (0x88ad1da219028a2610d3aa19a02483003, 0x1183d15689c71fc84c8b1c4c2492f09f41482c08c1640403e80a05e19a1b7402),
  (0x23038f71ab61c4aaa472648a291b0f80d004803, 0x4600201650522f0cf09f71345938e5a1e8a7f33bd0e1a390575d685a8d10cc9c9a7982352751954e025ae54a26b183b420198fbe09ad084a3e299f0f318add2d14d14c78642bd352576eb8282004283d99807b8431c961ab481d400b2f20150400204280486100881f75b6e2678b54ced12ba89147ed362202afccdcda99a9a30631a20c0264178769161b74022928001bcffc779ff0a73fd),
  (0x38f712aecc91473204dc6821a0d8bd0620fc06804883003, 0x2307ce8a2bd93fd09a1615084f2732d13462f9ecc128b81a26b1a90d8305c5c8331f7c4a3e299f2531da458525000779ff0a73fd),
  (0xe25692bb1a08697a0c41423f01a012, 0x8c0a84162f64be7b30a2f9d521b067fa134663ec0ef3fe),
  (0x8c0e3dc5ad7712aa95ea39550aed1b9923645148b83404202402803, 0x46148201c54215a3148b47d03946b100fae330b9c8904782e2e00589581293984fbb02d10d13fa4bc63dd7c0806f8fa028076840410d1c67a88826b420d9e2a2820050e84f13525d28a4f8315ba4283d98687b4300f70a8b6690c72586ad205e402a080040850090c20111d1f8a2641781e1991b74022928001bcffc779ff0a73fd),
  (0x71f105c5ad757aaed1b9923645148b8c406808004803, 0x46148201c54215a3148b47d03b4200728d61b3c5c135ae2a22ec22411e433bb8821a390a2da0345800b8b801625621d09e54214628200425273136ab6300f70141d4c343be88077c13cefe1ab4803062d1b53351d1f8a29417c6f9159b74022928001bcffc779ff0a73fd),
]
private def learned27 : Array (Nat × Nat) := #[
  (0x3041b82c003, 0x8c008e03108c1c46497cf200786641bcffc779ff0a73fd),
  (0x1181c7c41716b5dc4aaa57a8e5542bb46e648a291b06802402803, 0x23014a80e29b189e2a0eae2c36bb1856912145f3ab44d18133763442d01800de0480200d15e81844e175a3e0b12bc353dc068a3a30213c7fc1e059010a1ccf427d94042b27c61bb101f761228fdc6c4a7d0f88223b3360858a80f9a10dba010454012928001bcffc779ff0a73fd),
  (0xe2555227576648a28dd18a35c04803, 0x46066d16cc9e50254c1b15f0b82460102ca1186e42a26489c4cb01457e32a9c41c2079c203519d758035a91b166e94527c51e144279398365c59804af0949580ed05413376068a3a05857a0480285901081a2ce3959464fb2802162a1b740208a8021bcffc779ff0a73fd),
  (0x89cc91471ba1b8518c41b208002803, 0x11815445d15a0100df2812a40eaea45c4708ce32507008e0d0c740620e80f4820949cc159dec4f3bf83c33236e8041bcffc779ff0a73fd),
  (0xaa913abb32451ca28dd1463106c83404202402803, 0x2308091402b42f8a842e95442c1530100df14522a03d2082527303b4200acfac279f60135a10ccd5f18861a74804c1000810a0120786641bcffc779ff0a73fd),
  (0x460712aa94a003, 0x8c05fc085ba4162560c4f150949cc1b5d984f3bf81f76728a4f81a1ed0c03dc06ad20186eca2820042800d8dafa61b1b8035ab206a36914708544a676b55d911a990ab932d576748e2dd788c86c94374525d02c0080101900c07a01e00ee80e34fd16b9a019107347269c8ddb40d99872a52fc54e67d0fcd09c49a0abf33736a66a39b77cd18318d106007866437c8acdba010454012928001bcffc779ff0a73fd),
  (0x11815599218836410003, 0x1184e1dc417a8ae09d54e0da4fa0a425273136ab6164ee8279dfcda99a9b74022928001bcffc779ff0a73fd),
  (0x11815599228a36450003, 0x1180ce9c49c38bc09e54e0da1293989b55b1b533536e804525000379ff8a73fd),
  (0xe3d6aa2741abd004803, 0x2304148b202027dc122f0d010371c1b7402),
  (0x1c5aab28abd004803, 0x4608291640404fb8885e19d1b7402),
  (0x8c0d1d55992252514620d90a40d004803, 0x1185dadc69fa225276416182b5c30cc73e2a372e1129a8ab4ca52149f82a738754a636e25db1065da0cef52289ac6331f604fbb5134f3012d72a0ed080135a10c430e3a4026bc80552b00a02001021402407dda450400a3b33636a66a264178769161b74022928001bcffc779ff0a73fd),
  (0x8c0aacda193, 0x2309c3b890e454e0da5149bc9b9650d106036e8041bcffc779ff0a73fd),
  (0x8c0d1d559b4324514620d90a40d004803, 0x460d2724eeda1ab480779ff0a73fd),
  (0x8c0e25a3aab368648a28d90a40d004803, 0x460cce71a7e882c3056b861ad329731c9788323c04952c0cef52269e605129d04b4680ca4cb07081e1b3c544e36300d6a418968e8dcb849b836abb36f04cdd90a4fc1539c39c203548c06e0480301615e8b2021711956d8b375bd66f2eacdc0345ac4fb28061bb789f76a51e32c8eccd8da99a89905e0858a83b48b0dba010454012928001bcffc779ff0a73fd),
  (0x38f5ae89d5413846a608ba86e65023404803, 0x8c10961a12bcf779402c2bd59e5ae068b15a163f8fa0292662748639309c1aba233730858a81bcffc779ff0a73fd),
  (0x8c0e3d6c2273684e0c12902ea294371310da08004803, 0x230960ab714771662a4cb1edb86f4a232cf5aaee28834a1536f720602264c048e24c6c5948888a75f465f06a9425d5c7918577632e1e3e49bc78379ff8ef3fe),
  (0x71adc9542bb26849d0301a, 0x8c13381791551098a97f14a),
  (0x1c6b72550e151b9823f84d0938647bc7e50301a, 0x11845d1b66fda704578ba7d817a6822092617ee72572ee6afccdcdba01149400),
  (0x23038f44a8dcc11272ea46c321311b6314148c304002402803, 0x460e050c0ad45fb9c9388e32b93086dc184815dd1536f738b2c17064a2e24ae55b8b6a7316b5462d87eacd40c03688ce8011136283b72905662ad0df86e1bd24cb1ec0e07d0ac3d540c044f700959301213e021114ec02ca8e83425782d5bc3edbc86d4cd4758311b74022928001bcffc779ff0a73fd),
  (0x38f5b0b5d1caba46e608a203409802402803, 0x8c109c8639307d014b260242706ae2ca8e912a0c868a472f09e6b3cc8c779ff0a73fd),
  (0xe356c37357a8915d93865849cba8647bcca098820, 0x460e7759e63e7b31c62195fb6b2504662747bc4e49963fc5d3eb6818c2229d9e2c6f806075531a2c4d0cb58bf89306f3ff),
  (0x46071eb61c5b735ae89dc3abd5508915d9b4270609481272ea294321310da4346282904005004803, 0x8c0ec01a12bc4564e02c29b4fdd2c038a604659690cef626628eadcb05c5bbbaa0d036559c0f70095930121707101650520eae2c9c1ab93ee140daee46dd008779ff0a73fd),
  (0x11816c37344caf51ca245768009c18228849cba8c70c84c41483404002402803, 0x4617777b804ac98519955aa8b06af16547515cdb03335ab8b2c10d1488b44bacb53622b72bc2d955710cafd67a0ca3318c6620cc1bcffc779ff0a73fd),
  (0x23038f70e8e4da1922706094814424e5d48d8a518e190988db0da434628291860d01001409802402803, 0x8c0048c9b7b859414aa777827dc28895de55d9722b97767127c47fcb39b89682d52cf446eea8d49116b9cbb3106636e8041bcffc779ff0a73fd),
  (0x8c0e3dc39b43244e0c8182520510939752362946386426236c3690d18a2f4148c30f80d01001409802402803, 0x4612514e648ee0db355b6d0aa6dee64c0482ca8e8345231ef2402dda92e24f59c59f92352dd311034b5c9891bbbd23b33636e804525000779ff0a73fd),
  (0x5b2e1d5413859e608f182904005004803, 0x1183a5d3f64e08cb2d3bce26c980909f01083ab8b114ec02ca8e836791068a4646a5a64cc520779ff0a73fd),
  (0x23038968eaacda1921b636404803, 0x1184488bf22aa352460bd33a0601b6149f82a531b111362e237b89963fa8883e64c048229d805951d0684af48c06e0b022dbd6fe092a536867069eb7ac9a85caa777c5ae7e8b34b0dc6bbdb852f45060fa4939b1475a9062b2404cdd80480205d68f84a09c3c0ea05c9d3c8c3a706a7b8214f3628be484f55b01e01131e30860460cd78c093706b189d4230b288604ea94377025d02c14006c010020320180f403c8eccd8da99a8e6ddf1d60c429417c4c82f042c540786643b48b0dba010454012928001bcffc779ff0a73fd),
  (0x8c0b65c53893686094828e14a03804003, 0x460be60b0e3648a48c091b5a880c40ac8460eae2c5635717cfb10d9e3c199acd1a9231270978527e0a94c6d1d99b1b74022928001bcffc779ff0a73fd),
  (0x4605b2e25c3aa9368648c12905962944cb2818a1885e82904203804003, 0x11826b99206305e45570666915cda85632197f12246e5bb0a3e141b31fa34f224e18e45c3788365c59ca3800746d68cc42cb92280126ed4fcee40601b44674008ac7a1113624cc530976f738977e6559c0a330b8da99ab310661d60c4102648769161b74022928001bcffc779ff0a73fd),
  (0x38b55230c0d803, 0x1184530994d8b2a0721100da6d4cd4758311b74022928001bcffc779ff0a73fd),
  (0xe2d5498226a42c4981a, 0x11806c01412e86645e02c4ea2226d9508a20a73fd),
  (0xb65c5aa9324608d82901320a5938c304224c04003, 0x2309b54560c646e5ba2b190d1a791428f8506ccb81b2e2cb86f103a36b25d032049bb43d3ad08ce801113624cde051988610849b2e48a0065e00da99ab310661d60c4102648769161b74022928001bcffc779ff0a73fd),
]
private def learned28 : Array (Nat × Nat) := #[
  (0x8c0b65c4b875526d0c9182360a41658a513231c6286205230c5d8b504224c04003, 0x4606ae158188199acd444b424c96724e12ea35df95298db89782649086c9ddfc060200246eb1756761bcffc779ff0a73fd),
  (0x2d97128dd539b426849c10803, 0x8c0188a226745635705e4550ccd665fc4889384ba8e7921858ea0601b44563d0889b136a66a39b77c758311b74022928001bcffc779ff0a73fd),
  (0x16cb89472aa5539b45204d414011, 0x23015c28ce83175a3e232cc03569398d15b24e12e1bcffc779ff0a73fd),
  (0xb65c4a39552a9cda18226a28c14003, 0x23051d8b824c0d095e0288a01617f28cecf04912c080c5d47bc28c4b4201c524115004779ff0a73fd),
  (0xe24c129114a0a410803, 0x11801c40c2278c0912020a840eae302bbb197cf200b17b21b3c54613c90c4b520813241bcffc779ff0a73fd),
  (0x4605b2e2555a395528dd539b432460893ab514a28c3112116a08404003, 0x8c2f062e22004b7980906bb189d4230b289c297a0c09fe26a17250c658d78f028307d51ef0e091bac13bc31337845920a48eccd8da99a89905e36e804525000379ff8a73fd),
  (0xe3dc4aab68aaa553a23368ae4c10a505208404003, 0x8c0e547e3fb9020612d116f6de38e7eba3899740122be61057ee829bbc46376b2a6f10b0e364c24e8091b597041a5101882010a01d5c58388c8158d5c0301003678f0666b3189d4249c25ca18cb28f787048dd66d4cd4758311b74022928001bcffc779ff0a73fd),
  (0x38955689d12aa7368a8d481352660a090803, 0x2300622888a50487ee2b1ab8865af00d5be05ab78199accd78c08c2ca21813fc49c25ca18cb1b740208a8021bcffc779ff0a73fd),
  (0xe2555a2768a895539b4304a8c9a8c705048410803, 0x2302578695bb0585fc030fdc1018b82489651ef144c2fdc4159408a76636a66a6dd00822a00949400),
  (0x1181c5389556aa4da1922706c8c112714a28c3112116a08404003, 0x4605784043827ec5b5698132d0ff13f128c8201459402988004b038b36030fdc853d00248a55101882b1ab8541a58666b30c869c49c25c8926da8e792058116432d785c3b08c2c751253266bc4d04563d0889b1266f16312d08b959002778943e548884c4111967a2533b5aa7c4e34fd16bbc423524646e5c2d0cb615982bab72a28527e1164fb9c59edaa531b546572a848355f99ba3b33636a66a3a3f14736ef8eb0620813243b48b0dba010454012928001bcffc779ff0a73fd),
  (0x38f716dc555abd5528dcc11b026843c1408b04e04c08803, 0x11822e9920633672278ae6d71049315c8fac5d37f5696d6872285b8ad8966af03a96ee8103089e144acb1f1158a8e2a8ab56a9bc082bf74462764c24ecbf59288086a54114e18a194da99a8e8fc57ce0cecc41985282f9b74022928001bcffc779ff0a73fd),
  (0x38b5522ec07803, 0x8c1fb24c24d59402988004b36a66a3a3f14dba01149400),
  (0x4605b0e2db8aab57aaa4c11b026843c1408b04e04c08803, 0x1185e351a92238d3f4),
  (0x460716dc555abd552608d829031c4d03208505022c13803, 0x8c1700962304ee0903240c6060b5cdfc8aa2b9b506ad2c85248cb34b0d1a89138d3975aef1e8dc555185b4166af02785122b151c010710aa2ad2fd64a432d780828f00e2921d1f8acc4198dba010454012928001bcffc779ff0a73fd),
  (0x8c0b65c4b87472aa4da1923046c1480a513231c6286205230c5d8b504224c04003, 0x118416964bc1b8d3976620cc1bcffc779ff0a73fd),
  (0x2302bd44aaed112b83e25c862821, 0x4610ae6d6666ca9e4e2e9bfc5736b6e262b103e25c5960be70676620cc1bcffc779ff0a73fd),
  (0x460712aad549b43246c8c11270c408404003, 0x23067e2b3057541452e2c4459206332a7938ae6d8429e79688b6a1d1f456ef247bbca221989acf3115aa6f088c4e9197c1b8d3f45aef227e9db5020610ac64346e5ba8842555284bab8f2306cc7e8d3c889378f170e020d9716570dfc1d1b58126ed04ef2020afdc9849d88086a0c50ca090fdc06bc718d133119d0022b1e8444d8933781414f1aa39e488424d97245035e302313a84616510197802853be3028f05c51d8684af05811625bcc0495298906bb27d05ce14e15b79ad1350bb712f184793c02504e0b23d9145f242836b44f55b09c6c626e0daaecdbcda99ab310664220c83ac1885282f89905e0813243b48b0dba010454012928001bcffc779ff0a73fd),
  (0x118155aa83246089a12705208404003, 0x1183ca0f7bc92cf3114413388103096a9bd22313a0bc8aadbcd6e219faa32f832fe294aecb916b9698ac643571e468d3c881b32ec40f897165825c3808365c5ab71470746d65c91409f4178126ed12dccc30b1d40c0368b23d854a2930fc5349b83508ce801158f42226c4433441b53351cdbbef9c19d088320eb0620813243b48b0dba010454012928001bcffc779ff0a73fd),
  (0x46071ee1d5e97518e23014a071162bc04003, 0x46037f024dde573259058dd27e9d156e582acc15db006838b35b8ba6b86f1441b70612d25114220c81bcffc779ff0a73fd),
  (0x71eb5d13b87400ad51888c2be22c57803, 0x1184eea219774560c65a138cc9273cfd646a7ec96),
  (0x23038f718b616bb8746e800c121e2885d45288c0524f8458af03403804003, 0x8c17180e913c364640105420708345f3ba8b877490c6f30b0e36048dfcaebcb22518c4665788bc1455b960ab30570813241bcffc779ff0a73fd),
  (0x1c6ad85ae8dc9c21e26a5d4528c70524f84581515e06807003, 0x460af93d57e4894ee967986c432bf8ac18c8cbba5924db970bca6865ac0e913d5c5f78105420ac8465f3ba95b888b2f092218de6ca9bc42c38d8409921be4561bcffc779ff0a73fd),
  (0x23038f5b0e1d1b9383045109a8a518e238a008c052a289f08b15e03804003, 0x460c8d3f538c8bc155689774433ba8ac18cc926dd128c63432d6465f06ae3c8cb870106cb8b2b86fe0e8dac09bcc38b797439432b54b3d114d91fea3f40af2a1a12bd5d7459724500581164226c0c657a81806d1253263ac188204c90ed22c36e8041bcffc779ff0a73fd),
  (0x71aaf4bf0a518e2281281a, 0x4601586562c40205a4c623285445d),
  (0xe3dc6ad83686489c18226a2946394018a30c450fd04205004003, 0x460f2859e63e7ba8562182a8684af45d9da0b022d0e8fb892a535aa59e429e5a2c8a91350bc68213488c4f88403cbe00736540e4065e69b898aa21095414f1acf4541b79adb432d65765c80898495c79183663f24de3c5f380c365c595c37f0b06da0e8dacda99aa110641320bc0f9a10769161b74022928001bcffc779ff0a73fd),
  (0x1c6ad846ecc09c18243cf899613524a4382d01515e06c07003, 0x4600c664924915cc35a098fc432bf465dd25c10681c46406cb8c59d7e40e9c1cf5509096f302100f31645489a85e33d1506865acae2fbc2b21197ceea36a66a264178769161b74022928001bcffc779ff0a73fd),
  (0x71adc9542bb2644950300e, 0x8c124415908d1098a97cfd7),
  (0x8c0e3dc6ad857aaa11bb30270609f132c4184d49296821c1689f08a02a2bc07003, 0x1183fd53721336d1760ad5e5174fb0be5f7c4124c572f3ae0c945397f686cb8c074e0e7e1ca84b798082bf76e227c4d42dc9849c2d137544659e7ec4d96a8fba1d79c10085e62ba1c0c232a040c231a2c4dbcd6d5f99b9b53354220c8264178769161b74022928001bcffc779ff0a73fd),
  (0x46071ee356c2395508dcda1922706089a8a52d031c3214018a2301493e1862287e82115e03804003, 0x11845d9b67fa1f872a8ba7d8d549350206137113e8b62cedbc71911967b56fea4e1cf620b0096a8fba6e4263155e6873ba82b5793832511008505f2fbd399248666b73f62a8ae4b922097318cc85576f3ccbc248915f320a6ef7c0de4431bcd9537885871b026f36afccdc6f9159b74022928001bcffc779ff0a73fd),
  (0x71f105c5ad65504e15c982658830d710e18e0a48181515e03856803, 0x46011e0041b25bb10c082ad83042753d30c409d144049c3240c640851515c769698dd21b041541dec4c3f54b973497041a0711901b2e301d383896f30129a804d42dd119679b53351320bc3b48b0dba010454012928001bcffc779ff0a73fd),
  (0x71f105c5aa846e4e15ca35304a40a21ae14a31c5182927c2288181515e03856803, 0x8c14244201d8f55f913835759e154894628f7b9a8967060308b60eae302709386c8c80041b20e1068bd5f58105420ac8465c3ba4be77521d1f75aaf40829bbc86379b2a6f10b0e361bcffc779ff0a73fd),
  (0x38f5ae8c4af8c31fa06c9d003, 0x460ced214f2c8747dc8403b32a072),
]
private def learned29 : Array (Nat × Nat) := #[
  (0x1c7ad744ee1cd82b54625f8528c711857d4513e1862287e82107209408003, 0x4607c1129aaa0cd55d4086a8020d26542b042b3b49a7980081694394322591702a22e90849b032f444e0d5cda99a89905e36e804525000379ff8a73fd),
  (0x44a5f8528c71140e41281a, 0x8c216e82855c9a79800816912c8b8151174da99a89905e36e804525000379ff8a73fd),
  (0x46071eb6220b8b712aadc3a395508dcda192270608d82902884d4d70a52d031c4706428028c6282918640c7e82115e03804003, 0x8c07921ea05c4b7982040c226a16edbc721050380197a444659eb55e8c1130903663f25dbd89fb2591270697ce0301c54c1b2e2cae1bf85836d0746d604de851995e22f05156e582acc15dc5bcf889799114ec6a203109e05c8aa0b036a66a2641781f3421b74022928001bcffc779ff0a73fd),
  (0x8c0e3d6c38b712aad1caa846e6d0c91825204d43202904e08404003, 0x23030903663f044c601b2e2cde06803a36b8ba6b8049bbdb75a7a0b0b744659eb52bfc9a35da2518c1203648c9b10b92280281b02d4d6ad82c24551448184740ccd5c4f140056bd29004461f47e06b3ff446596966e01355bfe50255c9f41743f2d5145f242836b4060200b8880164ee66bc6049b8358c4ea1185944302755c297a1431965060fa6d4cd50883209905e0813240f9a10769161b74022928001bcffc779ff0a73fd),
  (0x1c5aab30451466803, 0x11812bc3451e02c08c1813be2f0ce8779ff0a73fd),
  (0x23038f5b0e2dc4aab5506d0c91825204d43202904e08404003, 0x1185e991a9222372df),
  (0x1181c7b8b712aad541b43244e0c129024e2946394005208404003, 0x8c27b110c93e2c8a92cefe8685fba7a9095372133832510ad5e49cbf515d8b117cbec260e4ef81bc99537885871b1057fe048dacc557993c0b90757162010a05635706cf220ccd6c7bc900c67442352d37167e48dce5d6bbd408cb2d0180804cde5012375862b2447666ccc41985282f9b74022928001bcffc779ff0a73fd),
  (0x8c0e3d6cb8b556aa09c1820c40a010803, 0x11824d4987ef3de054100097164f61a18a880c3f788649ee0c944125782cf14b4e628c59ada0993b1a311551159047b2c993859393c0b931a00050305c31b1a8ac6ae171476232cb05d68f97ec660ccd6c1a2918356961ef24046a5a68dce5d1d99b1b53351d1f8acc4198dba010454012928001bcffc779ff0a73fd),
  (0x38f71ab616ba372704d0939757c0ca89986205006807803, 0x8c18da7b25d16798f90005a8b1fbccebf6da196b340e6f88657e1791555c633862b254662745fc4ed0d8222233786620cc1bcffc779ff0a73fd),
  (0xe35b92bb65849d05028, 0x8c1cda18ac951098a97f126),
  (0x71ee356c38546e4e0c113424e5d46388d0c40a05d82115e06807803, 0x1181db5020611fb1746de38c9c2c9db67fb8636358ba7d85fb19e209262b97ac3f1f94dc3f4111967ad57ab415d7ecabb709849abde0544100a2ca014c40025abf33736a66a3a3f14dba01149400),
  (0x71ee356c2ab550e151b938304a88d828026849cba8c711a188140bb0422bc0d003, 0x118489e2e9bfb668ba6e2b62752ddd920632040c25963e315cdadb79adc4124c5aa6f0aec5795c8a522313b5696d65fac94b35780628650487ee035eb49e05cbe70676620cc8441905282f9b740208a8021bcffc779ff0a73fd),
  (0x23038f5b0e2d55aa846e4e0c11b026849cba8c70c40a010803, 0x11806c8140d80aa2890ccd5c4f140056bd738b2c17064a22e1d840c03689068556e28e9fc505508a1a731461158f42226c4433441b53351d60c40f9a10769161b74022928001bcffc779ff0a73fd),
  (0x716aacc10a319604c570c9, 0x8c1a565b9b78bd0938301130041c82eb04ca04ab93a1be1714762a06d0342578281b01545120b130c272f20666ae278a006dd008779ff0a73fd),
  (0x38d3044d4518c50504f81381a, 0x8c024e0084002722db2b126038ac4222bd55c6970305af2f5a54632cc03559617eb251190e018a1945282f83e68436e8041bcffc779ff0a73fd),
  (0x38f71a8dc9c18226a28c6282827c1300d003, 0x2301ab9380574495fa4025e4bc279a1b0445725acb54b3da1742a235bb6500a62321b8061fb8257b11714761a12bc1622703e68408a8021bcffc779ff0a73fd),
  (0x71eb5d1ba1e27c5ec0d803, 0x8c00ec4e0d5c8450c224afd),
  (0x71aaecc91386584d595028, 0x460b30119d0a634589a196b2bb2e4),
  (0x38f71a8dcc9138304cb09a90f18e0a09f0bb09806c07803, 0x4617b3439ddcb54b3d11add868a472f09e6ae5ed012020328053),
  (0x1c7b8d716aad1b9922706089a90f18e28c6282827c30c26003, 0x11834b95c89306ab2c2fd64a2321c0314328243f701af6a2e2548a01968b406e6540e4065ec85282f9b740208a8021bcffc779ff0a73fd),
  (0x38f44eae4ba90f40c09c0d803, 0x4603575aa3e84e01d90e450908899),
  (0x38f5ae89d1b93846a6089ab2a21e28c130fd03603c04003, 0x23050a8684af3dda680b0bf96796b820306685d0a2321b4353db0503c406476c5eb0ecb761c9027422100ec40015c9c1aba1b044439ddc115004779ff0a73fd),
  (0x71ee2d55a2746e4e15ca353044d4ba93321e28c618fd15e06c04003, 0x11856f416ade2232cf5aaf70ca014c061fb8257b71712a4810304a0196ad31ba1680dc8281c0dba01045401),
  (0x16b227270ae4c11352ea4cc878a318a0a09f0c30740b80d003, 0x46012709c8b60088c44457a8305af2f5a54632cc03559600a22d1190e0090fdc06adf21d1f444659e6dd00822a008a73fd),
  (0xc113521e28c1413e07409c0d13a, 0x8c024e13916c01118888af5060b5e5eb4a8c659806ab2c0144582321c0dba010a73fd),
  (0x46071ee2dc4aab70eaa0da192270608d829028849c528c728028c628621863f4108cb09802064803, 0x8c0f6c0c8ed83569a16ec9859e5ae7ba5d50d82227ee99685d0a40015d9402988c86e0187ee095eec9c1abad57ba1714761a12bc162270197b944a3188ccaf15b960b8b7b6114ec64f02e456bd8130e7f266f5e8d49116bbd50388c80d9718432d78b959003ab1f020a3c09dea42162a03e68408a8021bcffc779ff0a73fd),
  (0x856e1d4088c27c22c57803, 0x2309b54560c646d904c9273cc657ab3106636e8041bcffc779ff0a73fd),
  (0x38759ea04ef86d0509585d803, 0x8c00a6030fdd9474c8248bc119658962e0022a008a73fd),
  (0x1181c4aab368648c11270c408404003, 0x1180319924a74571da100850a83bdc0602010c526048dd609def92a04232a0720308bc225ef5bf8bc27cc0e020a8c9fb2644139388a763261fac4cc520ef5e69e0c5927437c048dac9e05c9dc3b81506960eae2c563570b8a3b064f6c190d3c367910666b60d148c1ab4b2149232352d35ae7e8b34b0dc6bde0fa3f0355bfee14bd02504e13e82e5065a50fcb54517c90a0dad13d56ca39e48593b99af18126e0d6313a84616510c09d5286f4e32a9c06435e8c635228a1c8e24e1d53bc99b123b36a66a3441802162a1b74022928001bcffc779ff0a73fd),
  (0x1181c5aab5a24e141937252514f58c20760540d803, 0x118243d7804338126a4c57a913c695c297a03a70987e5aaa0cb44677a92a70bb54a1325143906883009905e36e8041bcffc779ff0a73fd),
  (0x11816cb89556b44c913826e4a4a28961889586103b03603804003, 0x1183f90c5217a372e11012730a4fc1539c3b897c02617ee209c954639fa80d57175826048db4f41e29409560b17b2141ff85c21c8a2f92141b5a271b191d99b1b53351d1f8a6dd008a4a000ef3fe),
  (0x1181c32363245006205b, 0x1184ec6147d9a36f962f9c0628af64dba010ef3fe),
]
private def learned30 : Array (Nat × Nat) := #[
  (0x8c0b65689922ea5c84c1eb0780ec0d803, 0x8c121ebc0219c096344f1108525c28dc30d315ea232bc731d732264178379ff8a73fd),
  (0x8c0b6568a363245d4b90d1130500f58961883081d8af05c06c04003, 0x8c14dc2492f19206318f0c38ae6d50a3ecd1b7cb3857c22f9c0628af642c1b6812709076f86a0355d9883309905e36e8041bcffc779ff0a73fd),
  (0x11816cad146c648baacb1a2260a00961884f86103b05c06c04003, 0x8c070072b6f409384a83080075732e14ec4c7861c28dd646db625eabb8503ff0503c53d2f885c2bc45628009905e36e8041bcffc779ff0a73fd),
  (0x11821e2363245006205b, 0x1184201417d1b857c21457b21bcffc779ff0a73fd),
  (0x2302d9712aad68a363244dc949452eab2c370961889586103503603804003, 0x1184b86148882370c346578e63ae641d38481236d0b2f8c5c24115b932a80f4e5765cd0ece26209eec3f1a589c10cbc2c209ebe293e82d164fa00b0230677a90caa70178674514391c49c3aa706d26ef8225a3441c207abf3371a20c0264178769161b74022928001bcffc779ff0a73fd),
  (0x1c5aab28abd807803, 0x46095217009e5040585e19d1b7402),
  (0x23038e712aacc91373064a4a29752361b92d0961889586102706a06c04003, 0x118430cc7323a372e112de640d858e149f82a7387546572e25f208b47d2f40440100780e011c06be3a3509f3621feb5cfd1679982c905a47666c2641781e1991b74022928001bcffc779ff0a73fd),
  (0x1c7ad9556648a29750dc2586202921430804003, 0x1185f2006207af46fd07140b13c694b85e3c3f3dd074e13104b98091b6abb0c80b17b233bd48c76a58a2f9628a1c86bc78519886b8b3f246e72ee24f595f99ba3b3366620cc3441804c82f1b74022928001bcffc779ff0a73fd),
  (0x1c5aab28a09c07803, 0x230be42f4044),
  (0x11816c2ab4728d8c91452361b8620c204e06c04003, 0x4611928ba654dc4ac11293b3730c450174463ae650f47e0968d107081e035f2c8b5e003a7093a010433bd48091b6b671a328a1c8162f65c297a1b110171263628be4d4197138b32d54a61e5f3ec15c990abf3371a20c0264178769161b74022928001bcffc779ff0a73fd),
  (0x8c0b591399236460ca29752e42601e2563a40ec0d803, 0x46090b6d258abc021a2e8c944f1136e2565104b99c59969debd1576554ae4aa566953a1e8fc5451faadaf28c75cc916bc0),
  (0x230445718e2d6b20e306834af9153a40d40d803, 0x460aaa545b2abc02188a3f7c4f1c143e552b4ca555c996ab3057),
  (0x46071ee2d55a373248d49b98341a514ba8981889586103b06a06c04003, 0x8c276117464a207dc37137d57214ae2df3a219bcb6d07b4460d87fbe755d7cb936f922f9c0628af64ae1bf85836d024e120edf35689ba93e82d2e120444936d6a8c7a0c7e4164fa0740208160462252753624da33bd48666ae8caa7054e176d9c68c5e19d1450e436a66a3441804c82f1b74022928001bcffc779ff0a73fd),
  (0x1181c7a3b5568dcda19246a4dcc192941a514ba86e1889586103503603804003, 0x8c17800e9c24d89370cef6133e5108343e16981420873b175826048db4be2119229202812ac162f642b4890b8439145f24271b18e804093706d59613045a3f5539c3aa531b546572e25f3c4b46883840f36a66a344180769161b74022928001bcffc779ff0a73fd),
  (0x460712aacda1923064a5c0aa328a5d48d86e1880a45082706a06c04003, 0x46096017009e8240a85e1a02d3297418fc83e8fc0c746b1d0081355b088639204b7992bb36f596130451fc4d89368ccd5d5aa7c4a73951539c3aa531b546572515965c4be5af404407008e035f410584ea3324246af988dcb7d1c9a7ad77ca71af924d35012c45e0947c02100f0950210600379b53353460c60f0cc8769161b74022928001bcffc779ff0a73fd),
  (0x155a0f0dc9685186c0780a4df018, 0x4605d806022c3335740106c144f54020a6033aea4dba010ef3fe),
  (0x460714d1d55992252e04a286e0d83101483b06a06804003, 0x8c0b98331f741812a144f520041c0339c280822783b7d241a5286f0339694fb38d3f4416182b5c30d2c37e18f58f158174048db40b13513c9d35893bc162f646023f0a2f92141b5a271b191b97093706d8527e0a9ce1d5298da3b33636a66a264178204c91b74022928001bcffc779ff0a73fd),
  (0x23038968eaacda1923064a5c0aa328a5d48d8dd0d8310148a106a08404003, 0x23038483a5300246da0403905d609858bd915451250255c0108b8a2662278a002e23801823b8947c00a88f62b11c4677a90ccd5d1954e030277c5f34b9450e4712fa60e103c061fa8197d10dadfa091bac688300ed22c36e8041bcffc779ff0a73fd),
  (0x1c5aab28a50c1a81a, 0x8c29bc0e2380666ae8caa701712ae313aa8a28720d106036e8041bcffc779ff0a73fd),
  (0x460556515bf9430500d40d003, 0x2301fb80c06504911c932774625a10c047e141b5a271b189b836aa7387712faa6d4cd4dba010454012928001bcffc779ff0a73fd),
  (0x23038a712aacc91373064a4a28284ac0d40d803, 0x461294418fc8b4bb20666aeb8d3f42894ec82c3056b8618ca4cb31c9780b0bf810b748c4b42141b5a271b18e8040a372e11254b44dc1b55d9b7acb0988527e0a9ce1d5298da3b33636a66a264178dba010454012928001bcffc779ff0a73fd),
  (0x3, 0x118103c06be58388e004add41b3c54655380c4eaa28a1c8e25f5c9a6a00b8956128f80950210600378197d66fa062a34034a06098bab3a04efa80c8eac3569037f1cb184f0827dda9508cc28f1962863065cc2709391d1817bf232126493178303aa01e38e00eefa645db8d997c0dafa61b1b8035ab21a29df147086552ed0a4c245c39b345f65d36a66aa54194688300a505f0858a83b48b06f9159b74022928001bcffc779ff0a73fd),
  (0x23038b556af51ca2428c60ca29d618c238be0cf1880a01380f, 0x8c26f310c7056a8c7b8d3f45a652a8949d56b84fab8dd9469bad10458e148ae44e40a5ea02c50304d065b918cb304156982eace8dba0106f3ff),
  (0x8c089db72bd448ae8a297c, 0x4611928ba760dc4df6206ecb8b32d),
  (0x23038b57aaa11223728c60ca29192f8288668272ae0bc07817, 0x8c081513c7057a7bead329554554883135c8926e9ce1a9561cbc87caa56585238b0a5572fb4db41ecff6dc4433795a26eab5463dc69fa22527541613ab5c27c379ff8a73fd),
  (0x460716aad5419228c60db4945232318470db19e3109f0cd1283081d0351800bc0780d, 0x1181bf57a7a6280a6b89e34a25ae6563730b853b187e71463c30dc69cbc28dd65adba88d5f6c13bec8141914460d8130bbd5d6d9236db126db5a5eabb8503ff1d422f3840605500b82800c83a704024dfc092214031d68017d836a66acc41984c82f1b74022928001bcffc779ff0a73fd),
  (0x1c5aab05205460009, 0x461016281826bd0da45d1b99b7402),
  (0x8c10ad1a9754ca0f410807, 0x8c17aabc87cdc096344f110),
  (0x23038e716aacc91912ea4306203d07430004807, 0x8c074b13c795797111aece127dc045c240519bef26290c3cc144079dfc252724292e113d5748dc30d6b9fa2cf330002fb08eccd84c82f1b74022928001bcffc779ff0a73fd),
  (0x1c7ad92ea4301e83a, 0x1183384b84809af1e146621a8eccd8dba01149400),
  (0x23038b556aa0c91b228cda4a28d10dc318470db19e1b0860c427c3344a0c20743000f82f, 0x8c17a6da4b15790f9c5d19203ceff13c44db895909eabb8825cce2ccb4ef4842bb2aa572552b34a995b481ad518f2e17908949d9199302372df5aefc0e35f7d0f5e11d210c0041c063a3580829a096b95074e0a04df74135a10a08010a0f660107e0031d58337dc0b17b228a454b984e1168fa0ad18a0288c8062079808c91da4581bcffc779ff0a73fd),
  (0x1181c7b8c5aca90c19d42be57417817, 0x1181374e70d4a1f2a922554cb2b4455c996ab3057),
]
private def learned31 : Array (Nat × Nat) := #[
  (0x71a89db72bd44860ca297e, 0x2309d845d192881f70dc4df55c85286f3ff),
  (0x46071ee2d5ea3955089107146306514bf0a422e750af95d0420bc04817, 0x8c074b13c705796cd2d3295546fc4ae4cb5c5bf1b6d07b3fdf3b10cde5689baad518f44a4ea82c2751a7d82d73976620cc1bcffc779ff0a73fd),
  (0x460716aacc91b228c5146e8d11b633c668cb, 0x8c03e6bcb566278d2b853b187e714251f16147d998f0c346a13ea029b16b9fa2c905a71afc8832ed0020fc1147ed300f70748e84191d695c74700c00c0506481d5c401271c4460d8148ca02c5ee2baf9746df2c4dbe48be5790a29123900bc5681702b02401e77a0188260e5f855385d90a5a1278a124d294c0e2c08ac4c312496e0b02283678a88ce7e0d5a401a28f1b38d18c4eaa1859562f9a5c602422a11980300d6005f60da99a8e8fc51320bc102648769161b74022928001bcffc779ff0a73fd),
  (0x38b55231410809, 0x11831e8998a608a38f6547286d4cd4758311b74022928001bcffc779ff0a73fd),
  (0x8c0b65c5992270609482cb18a4f81d809, 0x8c18e8c98fbdc199a45736a851f0a8cc430303aa97274f03efcc9c26b0e402f00c4111651a025bcc09a85caa72d32fe2448dcb751a791170af10d91901791500c0358017d836a66acc41985282f89905e0858a8102648769161b74022928001bcffc779ff0a73fd),
  (0xe2d5498017a09810007, 0x460fd92617eeca0760410710020f9024dd80414780e2b3826b240c0eaa18a198da99a8e8fc514a0be10b150dba010454012928001bcffc779ff0a73fd),
  (0x4605b2e2d55a39552b3cc129031c31407809, 0x11848a91845537eb842cdc02099bb0091b8882bf7261fb29622f994222b263ef3b412b15cda8162574292460d148c8d4488bfbf40b282927cc082e2548121fc0b045f28182e233a00444d88bad1f2658fc1a9ee0453b383274d0083c407df980c0358017d836a66a3a3f15988330eb0620858a8102648dba010454012928001bcffc779ff0a73fd),
  (0x8c0b65c5b89556e1d1c93859e609480c718a0e807809, 0x2301b281272804d65820b0404674ca7c94b4fd39c2010b444230930fd626629062bf90ef4831e099765088ac98fbc9d0df28c4443b412b15cda8541a58b8a3b1654740b12ba1492306434f0d148c1ab4b11a969aa77e931a2b60601ac00bec3310660813241bcffc779ff0a73fd),
  (0x15ea38550b3cf19423c231d4606d0d64f007809, 0x2301b281272404d65820b0104680018a93e3193762010b444230930fd62662900601ac00bec04099236e8041bcffc779ff0a73fd),
  (0x8c0b65c5b89556e1cc913859e609482cb18e3149f009, 0x2305fb930fd91041c4ca03a00828f0020f904dc02071b74b34551647a40487f08c45544674418ce06114ec007df9953bf5abaaeb3bd20c78265cc336d93a1be5147da4fa0b8ed04a940c170e814c2a0d2c5951d02c4ae175a3e190d3c3452306ad2c46a5ba8ddfa8060230397e7002fb06d4cd4747e28eb0620858a8102648dba010454012928001bcffc779ff0a73fd),
  (0x11816ca3946ea41399802e00a05d80f, 0x460445651cfb15cda9c199a428d9f46621818ac94b959033106608a8021bcffc779ff0a73fd),
  (0x1181c738b712aadc3992270609480a518e28c6293e, 0x8c22984cba019514b08c29304efda0301181c46406cb8c01c5500e9c1cbe7d8896f30518e7e4d42e45d609aa72d32fe2448dcb74a04aba34d2c4e13522e1ff4b757686a7b60b0e367080c02800c83201702400c01dfb16b9fa2cd2c35920b4b1b9842f22a01806b002fb06d4cd4758310a505f1320bc102648769161b74022928001bcffc779ff0a73fd),
  (0x38b55231c14811, 0x11845309974032a2961185266d4cd4758311b74022928001bcffc779ff0a73fd),
  (0x1179c6abb3e2cb0ba970, 0x460da2882666adc445b585706f3ff),
  (0x88ae355ea25576889001f12ea5c06188b, 0x2308b6ab6da25a26d9104dae2b24a32b7f08ba6fe7e91b1b898ab6d2ef0300d6005f61f3833b310660813241bcffc779ff0a73fd),
  (0x46071ee2d55abd552aed532352526c1480c71465c0360c317655c2982102a2bc07831, 0x8c088b15cdb19477ead116d5414407e9db48424ea021c1408a228747d1698dd2b72c1561cbce2dfc4f769a44331359e622b54de11189d08ac7a1113624cba10464368244002196bc5cac8013bf780e29927437c884254ff83b83a7071505c68292384b798094d406de6b44d42e40c0358017d836a66acc41990883209905e0813243b48b0dba010454012928001bcffc779ff0a73fd),
  (0x38f44e4e09a88b, 0x230967ad46df4448c44e91840c0358017d80813241bcffc779ff0a73fd),
  (0x45844eb4912138, 0x8c25dd10cee8ff9672d52cf),
  (0x22770e4e1409fd26aa38a108f25e2285d80f, 0x2309ae45c1816dc8827193d504740a237f40e815b159114040aa1869b95a1d22d93a6d9474c82261f31a000005f61088321b740208a8021bcffc779ff0a73fd),
  (0x46071ee316c22770eaa09c17551c508878a317655c2980f, 0x23036fad51f42748008710041243688d7f53f53829fa72444bf99331472595cc8b39655b960ab0e5e),
  (0x71aaf46388e1460a02980f, 0x8c07facac5881243698cb30),
  (0xe3d6c22768a4e09aa0a11e2ecab80f, 0x2304e0a2ce5c3f5d2710cee968bfa2d52cf8ac88a88ba05947428897f3),
  (0x8c0e3d6c44170eaf5542bb54c4e11a9293605114714218e28cb806c17a0a0618bb2ae14c0a80f, 0x1185fc4f769a4433e759e622b54de11189d0889b1266ff0235fdd1084a9ff077410e78829239a196b36f35b716fec894630865af172b200300d6005f60da99ab310664220c8102648dba010454012928001bcffc779ff0a73fd),
  (0x1181c3aa844aaed1132c4184d4ab831, 0x4601c36de3908093d93f4e492cae6561cbc1d029054171c5d31671662a253501b889f1350b71108c40601ac00bec1b53351320bc102648769161b74022928001bcffc779ff0a73fd),
  (0x1c7ad85046090f32c21cacc3508a2ae0550202f, 0x46070707571825bd14367732d116f3f897e7ba92cfd4e0892a6a459cb23b48b0779ff0a73fd),
  (0x46071eb61c5aab70eaf55da3754c4e11a9822526c14814451c508528c71465c0360bd0b44f8618bb2ae14c108150262bc07831, 0x460e5c88663e8b292d6769a1eeee60d97180e9c1c4b79845915226a178d0cb59c572f2b17fb0d095c2211841604a2021c127437c5b24005414a15a92701c5505f3ba8b8774a1d1f75a6770b54b3d11bfd34109a5021aa4cba011084abe0525654a48431bcc4628fa0a6ef04eff30fcb5553bf905641f0300d6005f60da99a8eb0621320bc102648769161b74022928001bcffc779ff0a73fd),
  (0x1181c7ad8716e2555b8746e6d0c91383046c14814414a344638a327c30c57808, 0x23072f2b0a6a7165ac2492eda185e2810d527437c4d3cc19514b0a829f058112259c1c1358f80e2a80757185f2bc83646405604807008c035ff14639f8bac135765c8a94264a04aba32d9c571a5c0b8b88936938100e0170ffa5babb4353db05871b0040065500b82800c83201703c01c04801800bec1b53351320bc10b150769161b74022928001bcffc779ff0a73fd),
  (0x71eb5d13b874484e1962813fa8c45295f0b22d49e009, 0x8c0ebe22b2700f1cbb263ef2159db15dfd10e8fbad116f),
  (0xe3d13b874484e1409fd4622946295f1861645a809, 0x23064988a75f5a2fe8078e522b24a32b7fe274dbeb54b3c0c0358017d80813241bcffc779ff0a73fd),
  (0x70e89596a8126a294638c50521645a809, 0x1184d722e0a79c03e46dc7d00083e50363d81c57c114ebed8ad500f1ca2110640858a81bcffc779ff0a73fd),
  (0xe1d12a8126a2345a809, 0x46135c8b829e700f91b71f40020f96c593c81b1ec0e2be2110640858a81bcffc779ff0a73fd),
  (0x1c7c4144ee1c9c12956a8c4528c718a57c1492f186228ae85916a0241b8ad, 0x8c09ec808708541910740a55a562a25bcc102145c5d31626a16edbc7211084aa0a39203cebe22e005b889f32b8008867ceb54de111bffa7e9cb3f53844ca6c400bec1b53356620cc264178769161b74022928001bcffc779ff0a73fd),
]
private def learned32 : Array (Nat × Nat) := #[
  (0x38f44ee1d541385724a55aa3114a31c6295f05230cae85916a0241b8ad, 0x46074f03c71e5cc51c4564b1337f34fc8e022600896573c3f2d50300d6005f6075831042c540813241bcffc779ff0a73fd),
  (0x8c0e3dc62d8716e1c9c2352526c1480a518e314af82927c30cae85916a0241b8ad, 0x460d03541446c98fbc8424ec5736c43a3e910cc4d688b6ad53783f48d288c4e8444d8a021c12658fcb4b8d51084a8a8322114ebe429e6cb93a7a063e841491c25bcc00fbf336f35a26a172a9e00d1257da2f05156e582acc15c0c0358017d836a66acc41990883209905e0858a8102648769161b74022928001bcffc779ff0a73fd),
  (0x1179c6abb3e2cb0ba972, 0x460f89882666adc445b585706f3ff),
  (0x117a22b8d6deaf55d9f12685c861809, 0x11845b55b7c4ad136c8826d715925195c0297274f03c71e7e91b04563d0889b10300d6005f60da99ab310661d60c410b150204c91b74022928001bcffc779ff0a73fd),
  (0x38f71adcdb7abd44aaed5322214a5c83720818a30c2c809, 0x1180e500f3afb2b13e1158f64ce018f779444331359e623174dfd6a9bc3e70676620cc1bcffc779ff0a73fd),
  (0xe3d6c2d74484e11ab2d288294628c31145742c809, 0x4609c245e0aa7eb24e219dd2d17f444a318229d7cb93a781e3948ac9280601ac00bec042c540813241bcffc779ff0a73fd),
  (0x1c6b45576d099613514a5c82c820, 0x23098f440f898b1900adc444453af97274f0858a81bcffc779ff0a73fd),
  (0x1c7b8d5b0b5da2a245764e11a9822525109a8a52e41b86295f1865742c809, 0x46131f59de5110c154f767722eced8b22a4428e69f01ca81f8090d4f700c8eb04a6a01350bc43a3eed0426995c0433d1501108c80601ac00bec1b53351320bc102648769161b74022928001bcffc779ff0a73fd),
  (0x8c0e3d6c38b70e6d0c91383046c14814414a31c6293e186038048ad, 0x8c0e9e078e3cb989d08ac7a267014b54b3d11c03b713156da5de884254ff83ba063e841491cd0cb59b79adb8b8045765c8a94265197c1ab8f2306864049bc78ae3a38266ec1652225c2bc4364640123612b40b81581201c02301806b002fb06d4cd5088320eb0620858a8102648dba010454012928001bcffc779ff0a73fd),
  (0x11816c38b5568911b93826849cba8bd11609810009, 0x8c134cb3cc7e2c7ef1ecc35681cde4c2fdd0d82310237a6506ee208dc5ef074b432d60041f2049bb00828f13a1be71658207159c135920a825f56e57910cafc303aa86286602c4b6ae26851989d17f13b5aa59e1791500c0358017d836a66a3a3f14758310a505f0858a8102648dba010454012928001bcffc779ff0a73fd),
  (0xe3512abb324cb0938bd17609807809, 0x2307e8130bf76506ee208dc4093763717ac04d6488211043143336f35b2fe24caecb90da99a8e8fc54220c829417cdba010454012928001bcffc779ff0a73fd),
  (0x110da2a2570a8dcc127330231cbe8bd116054048ab, 0x4604693f62e680870db67fbb5524d8ba7d916cf79b87e8458fde6de38c7e3024985fba0aebf6506eef78de0411b8a083750300d6005f61ad99c2bf33736a66a3a3f14204c91b74022928001bcffc779ff0a73fd),
  (0x46071ae2d6b22546e648c132c31c4d09397528443c6394017a22c5d82616a14807809, 0x46137f6e240317489d0e5afb66b7c40c7d0c98fbdb79ad9d48b58ae3b6aec575658f8ab48ad5416ca59b8041337601380e6862a29c21a0317ff8a834b2f50205fa684321a844124c57301ae0c94539923ab71110bc8a80601ac00bec3e70674220c829417c204c91b740208a8021bcffc779ff0a73fd),
  (0x46071ae2d6b22546e648c118e26849cba94221e31ca00bd18622c5d82616a14807809, 0x11847d50e5afab924c40c7d1104dadb79adabb15d56915a5fa198b3700862b2404cdd8048ddd9476e45649465701e0601ac00bec3310664220c829417c204c91b740208a8021bcffc779ff0a73fd),
  (0x46071eb61c5aab46e6489c1823604d0938c718614807809, 0x8c1fb24c2fdd941bb882371024dd809ad7d031f436f35a43a3e8a9c51d5b960b8b8105aa6f088e0305d6098b895216505243227cb93a794067327cc08090fe00f1c78b64601608be6344cc4674008ac7a1113620601ac00bec1b53351d1f8acc4199088320eb0620858a8102648dba010454012928001bcffc779ff0a73fd),
  (0x1129350da0a00a809, 0x230740a083751196582eb47c779ff0a73fd),
  (0x44a6090f9b026a0a029009, 0x46015a0102bc08984c021038327b82f5a541ae0481b31f06cb8c2196bc0eac7c09376042c5408a8021bcffc779ff0a73fd),
  (0x1c7c41716b59542255726090fb2c18a414148c304205007809, 0x1180250162a296c98153d89220afe8082ae90044764c7de81a0f5010e0c571da5a63742a07955077b130fd54360825cb9a4020e91707100757161b23241c208896f301254a64310049a85b8246eb4147242c9dcc00bec1b53351320bc3b48b0dba010454012928001bcffc779ff0a73fd),
  (0x38f6e28955c98243e4d4ba90d1862d410009, 0x8c03828096745414081c5700545000b0228343b0092a531158f6b4c6e89a85ba063e841491c0601ac00bec1b53351320bc102648769161b74022928001bcffc779ff0a73fd),
  (0xe3dc5aab44aae4c121f26a5d46388e21a0a4508c316a08007809, 0x11804180e2b88020de0941420eae2cbc52288ae060d91921a21b8c64398388600487f6041489058dd2d33cf6df02a4fa0b800bec04099236e8041bcffc779ff0a73fd),
  (0x38b556608508b4, 0x23005084a4e22f148a2c18103451d13e829002fb06dd008779ff0a73fd),
  (0x15e19230450045020, 0x1181d803452388ae065725c86326f8dba010a73fd),
  (0x46071ee2d55a253246090f9b026a31c471400522846188a16a08007809, 0x2308b132a3fd318ece09227c4563d90cb5f40c7d0dbcd6d5dc0c38b2c156f02c429e6cb93a7a110640858a81bcffc779ff0a73fd),
  (0x1b937144ae155d1827c47f5041400b0050078ab, 0x2302189f8ff510126a9b9c88985fd2021c36da2ec16380c4139245d3ec2f92561a291e209262bf33736a66a6dd008a4a000a73fd),
  (0x1c6b726e2895c29827c4cb0fe9250c85002c0b502803c048ab, 0x1181c782c5f397ce7044262a5fc4995cc0d2063e8),
  (0x46071ee2d55b8744a6d0c91383046c14814424e2946394018a4f8508c316a148048ad, 0x230391058e034ddcf65f24ad388e32b93086df0362a0794020e903ab8b0d9192e0c9441c208a7324771658225bcc15bc0a1350b741e1190fcb55b889f20a39254efccf80e55951ca01f819204e886b3b78b370088cb2e0246ca18ac9013c09a1d1383f626e221188914901338110ac83e03602d1a9222d73975aa6f08dcdb40c0358017d836a66acc41985282f89905e0813243b48b06f9159b74022928001bcffc779ff0a73fd),
  (0x8c0e3dc5aab5746090f3e26584d4321400b009c0a00f, 0x460fdd26085ad0c5484049f4593d846e72eb5c91221927acf12c469dd47bbb98f673a90c4004dce447a9c809d0df18ae040b1c062a0d2dc19288827242f9256190d4139924868a470d9e468eccd9988331b74022928001bcffc779ff0a73fd),
  (0x71ee35542bb6604e0c121e7c4cb09a9250c81882c0b504205007809, 0x8c17d4c98fbda098fc5730d88657e8cb9d8b83881ed12c075716b3a4bc364649eaceb070822161c796b969896f302147345f39c11a6331350bc8b22a4cf4540bf8933432d636a66a264178769161b74022928001bcffc779ff0a73fd),
  (0xe3d1b93846a6090f32c14a160138210284f007809, 0x46173512c8227bc2b81c464b6a9310d97167ab3ac1d38805871e2e1dd25f3ba8851cb90c4001da4581bcffc779ff0a73fd),
  (0x23038f716b5d55aa8368cc09c18243cf899614426a294321400c409c5a82102803c048bf, 0x118061cb98c601418d448dbe2a06f89dc0fa35245466578b5cfc9b99f9ab72c171703cae60749149005641f07cd081bcffc779ff0a73fd),
  (0x8c0e3dc5b87368c80c91383046c14814414a31c6293e186038048ad, 0x8c1e448d4c98364642d780b07008c005f60779ff0a73fd),
  (0x8c0e3dc5ad7556aa0da3302706090f3e26585109a8a52801885a82102803c048bf, 0x4618200c5648091b98133760a505f08a8021bcffc779ff0a73fd),
]
private def learned33 : Array (Nat × Nat) := #[
  (0x878350700249d007, 0x8c02b202057811309845401),
  (0x1181c7b8c5ae4e0c121e2884d4baa1c65443c140520420541c009, 0x8c25aeb3a931a17429eecee1196581a9ee019c118684ae0581285b1fd80210396ec392f5876428e5c811bd1546d9274dbe4e0d5d128c6235245466578b5cfc9b99f9ab72c1002fb06dd008779ff0a73fd),
  (0x23038f716b5d55b873686489c182360a40a213514a31ca00c527c30c5a8520420245f8ad, 0x4612445ae72e8d30ed1b64110237a31a0004e86f8465960a834b2f50201ab4b8321a82b97b47170480d98f90d82210cb5e2e56401b2e31941bb8263650746d804e08806c108bac1343a3eecbc2498f84094067354efcc228e3df01cab2a39416c720181d51988330eb06214a0be0f9a106f9159b740208a8021bcffc779ff0a73fd),
  (0x23038f716b5d55b873244e0c113528431c368bd0a405404807, 0x4612c1716f68ada7355c40816c0942f58760b12b91a922068a4c5ae72e7bb0dd6796ba369bb1108c2408de93f74cb42e8531a0004e86f90d82232aedc1196582a075d941bb8263650300d6005f619883304099236e8041bcffc779ff0a73fd),
  (0x2353048784714021a0f0148a10284f00793a, 0x11815c42505088ae062f148a070414c643986886e0041bc0910000829310cee92e0e20005f60dba010a73fd),
  (0x71eb5d1a98243c510ba88e280434148a10b00501900f, 0x11804140108a81c56401447a0e2324be79006cb8b07704e4e9b7c9c1aba2518c0858a81bcffc779ff0a73fd),
  (0x1c6ad7550aecc9138468cb09a8642802d410007, 0x2304e19fae0f5a26d8894eea2b1114432bf64d8feb5cb4c453b3a34e711108c8634588bf8933432d65765c80601ac00bec3310660813241bcffc779ff0a73fd),
  (0x8c0e3dc5ad7556e1cda1922706090f1b0658a40a21353c65d4528c711c190a010d18a0a49f0a11862d41001406402456807, 0x8c303af80ff812437068a47573052e2cb055b95da338280ac83e0360856688aaa714c63e1021bcffc779ff0a73fd),
  (0x71ee2d6b938304878d832d2885d4528c711c500868291420501900f, 0x230555ad72d354e28a5b29111a5232a0b654fd0f61a21b88644f8243fd46705015907c779ff0a73fd),
  (0x1181c7b8b70e6d0c91383046c14814414a31c6293e186038048ad, 0x1184b751a7912373970d9190b5e02c1c0230017d86620cc1bcffc779ff0a73fd),
  (0x23038f716b5d55b873686489c182360a40a213514a31c3214018a0a49f0a11862d42901401e0245f8ad, 0x46182a6570560c16b90e67a06a7b8214f36781d40b93a783274d0083c4232cb40fc12842c540813241bcffc779ff0a73fd),
  (0x8c0e3dc5ad7556e1d121b43244e0c11b0520510528c72803149f0a11862d42901401e0245f8ad, 0x1184e5d6b92223715546a2768c22a8bf4330243f831a266233a0099c16966e010c5648099bb0da99ab310661d60c429417cdba010454012928001bcffc779ff0a73fd),
  (0xe3dc2a363e0609961347c050899828, 0x4613d888649f163f79678963431513d964c9c2c9c317ffad72442fd33e1791500c0358017d847666c29417c204c91b74022928001bcffc779ff0a73fd),
  (0x1181c7b8b556890c91383046c09a12726631c140c30a405407809, 0x8c3022b5cb4d1ac17b832514e628ca9bf659576e3283777bc6f02eb04ca03398b64603de2722226c40c0358017d836a66a3ac188204c91b74022928001bcffc779ff0a73fd),
  (0x46071ee2d55b873686489c182360a40a212714a31ca00a318a4f8508c316a0245f8ad, 0x460c1728304c2eb47c353dc03274d0083c407e09499c18130bf71046e2098d9409c1700d82c5aa59e88e070281e01b53351d1f8a10b150204c91b74022928001bcffc779ff0a73fd),
  (0x8c0e2dc4aab, 0x2309cbad77fd46e5ba8d34b0353db03201700f0624fa0b859c0bb8d7ee70a5e82a8a1d4183e93c509145f242836b44f55b28e4921588e460460cd78c093706b189d4230b288604ea8be68f17866a50df94924cd99126f3624da33bd48666ae8caa70190d7a6ccbe06d7d30d8dc028a1c851c2182f22a01806b002fb06d4cd5988330d106014a0be1026486f9159b74022928001bcffc779ff0a73fd),
  (0x23038f5b110513b8757aaa15daa62708d4949b051c31c519700d80a0618bb2ae14c0a80f, 0x1185fe45d60994043b2849060601ac00bec04099236e8041bcffc779ff0a73fd),
  (0x8c0e3d6c44170eaf5542bb54c4e11a929360a38519700d80a0618bb2ae14c0a80f, 0x8c08d42227250a0e427ee9a3f62da3c09219d224ab72c1561cbc2321b40511410094f71668ab44d1a2c9a38243fa281d3e4f274da224294318c5aa6768960cc625a1172b200300d6005f60204c90454012928001bcffc779ff0a73fd),
  (0x46071eb6155387550aec9c12926a31c360292ae05409831, 0x46131f885cb9164549164d1b432d73da33cb3b4d0f78c52253b65aa59e88dfe91084ab4109a414ddef81bc9953789425210bc8a80601ac00bec0a505f0813241bcffc779ff0a73fd),
  (0x1181c7ad8882e251daaa57aaa15daa62708d4c11292e01b0ab85302a04c07831, 0x11807210a260092a6a5021ac3c099cfe7a2ab0e5e67894605895c4b11a02c40c71668ab44d1a2c9a3ad533b01447a0e23241b31f9089d268890a89120cbe76886cf15285d423160d49974008c6ed04f0686bc6094622219c48951c924e14bd02b20f8b87fd180ffca0cb48517c90a0dad0300d6005f60da99a8eb0621320bc102648769161b74022928001bcffc779ff0a73fd),
  (0x1181c7ad770eaf4a289818655c17819, 0x460a6a124980a043595872f1fcf45428390cf09ddc59a2ad13468b268e3c099c844e93444850300d6005f604c82f0409922928001bcffc779ff0a73fd),
  (0xe25422b318455c26817, 0x4601a017c9c8a3a7f44f5628ef3fe),
  (0x46071eb616bb8970eaf5a2192440514c609807a55c2981509a0bc07819, 0x23072e44338e45957eb436e0ff7b88a291522ce1e1590844f2720dafa667e5051643a05f0cd14708768a68ae2b97958c1c01418601c55c513d48413928ce709140ffc3060dd418400e8fc51a20c00f9a106f9159b74022928001bcffc779ff0a73fd),
  (0x8c0e3d6c38b5aee255eb44528648a291b3182601e9570fa14c0a8f709a0bc07819, 0x1180a9c6d7d3058bdc1786685193b0517b890434720cd52459c300715721d078210944209cacff9752a107e3f1fd635ab45689d3a832f44f9ff49eb7f5c2c1ca1651643e2080601ac00bec04099236e8041bcffc779ff0a73fd),
  (0x1181c7ad8716e25552bd6888914a192364680c818228a46c371570fa14c0a80f, 0x2300d4acb07f39ca06a0e0e09e580ab0e5e7166fa050619b886f80e2ae289ea4209c94673848c048344a676b560e85605e0f40c709414265a9e8d454b0162532f148a5b2910151400684ae12c8220b1030c579c03ab8c0711920d98fcb878f81806b002fb03a3f146883004099207cd080f0cc8769161b74022928001bcffc779ff0a73fd),
  (0x1181c4aaa44eaf51219228a31cab853, 0x2300c0b64ed838ca04a3a7f49e5808ac0b2561cbc130bbc040aa45d37e7166fa281ff86c6e002262a6e1d4a30120ca384281806b002fb01026486f9159b740208a8021bcffc779ff0a73fd),
  (0x38f5b0d110014518e308ab853, 0x23072e44338e4593df163abd057643453465a66acb436e0503ff2110642928001bcffc779ff0a73fd),
  (0x23038f5b1105c5b89476aa95eaa8576a994a19246a6c8d01903044a48d9700d855c3e85302a03c04031, 0x2302350889c94283909fba699d2248f02483f62da2321b4803ff8b87fd56e582ac3978506dc3852f471668ab44d1a2c9a3a8307d68890aa3924860c1e9ff078439ddcb54ced12c1e00a2282e5640090fe813b7e940f18219e2e313c5436c1d94306b6860dc88c1b09bc1b01035e0300d6005f60204c90454012928001bcffc779ff0a73fd),
  (0x1181c7b8957a514bf09807a30cab815, 0x8c306e0589601604480e2a80b0e3628be74ff83c3852f443893eb44d19b899e2d533b5060fa422749a2242a2448351c9240601ac00bec0409922928001bcffc779ff0a73fd),
  (0x1181c7abd528648c10c20b255c29815, 0x2302761066a91ad5a48741e15872f1fedb871668ab44d196a99db4508744a10a51be986d38e04a0a10b17b85e2914514890a07fe0d1478005f606f9159b74022928001bcffc779ff0a73fd),
  (0x23038f882e2dc4aaa550a98da294344648d91a03206088d808, 0x8c0a88161c6c08c1aa6ef2a145f24e14bd1398cc93706b189d42a0c1f4a1c1fa8e4921830804cba004637689670704d63e0eae30be79006c8c80ac0900e011806c1f232d9c5ae72e8dcb751c981abb2e4469a585bb4a55c69702e2e224da4e1a9ed8aa01707a01d0a00320c805c0900301806b002fb06d4cd5988330eb0620858a8102648769161b74022928001bcffc779ff0a73fd),
  (0x23038d716b59552bd44a8dcc918228849cba90f18e410140c30a405407809, 0x230c080889b127d8222c9cc45c3991403742670242eb47c353dc0323ac129a804d42dc121fc20a48e119660dbcd6cc68cf81806b002fb06d4cd5088320eb0621320bc102648769161b74022928001bcffc779ff0a73fd),
]
private def learned34 : Array (Nat × Nat) := #[
  (0x8c0e35c5ad65546489c18228849cba93321e31c140c30a405407809, 0x8c30206344cc444d88242292808764f8f7099c0908cb2c175a3e0289005c51d8b2a3a0d5a5c190d4034523ab92e4577084408dec4021721afcb46a48888cb3d1299dad73d547666c6d4cd4758311b74022928001bcffc779ff0a73fd),
  (0x1c7a26578e14c91f0304510998c71080a00a809, 0x4613d88b0380d146a22192793a46126705e9c2c9d67b1b0889be655db88dc020317ff98d0005ae488ca0dddef1bc14037446a31a232cb05d68f8a834b2fd3421ab4b8321a818ac025725c81791500c0358017d847666c29417c204c91b74022928001bcffc779ff0a73fd),
  (0x2d968eaa95eaa82706084200d, 0x2301250b8a3b2820281a2918c55ffa352d346e680525000779ff0a73fd),
  (0x46071ee2d552a870a6489c182360510938c71861480a809, 0x23098face9a6681cde7b40162c7ef3283777bc6f0500dd1a196b0bad1f0c50ccae26843569497f18d88657e5bb6711a9222d7845014450090fe04659834534531a33eaee110f78c523318c44a76cb5610dc5960ab719b2196bc5cac80985fb8263651046e2030d842f22a01806b002fb06d4cd4747e28eb06214a0be102648dba010454012928001bcffc779ff0a73fd),
  (0x8c0e3d6c2d7554af5542373244e0c114424a294638640b005007809, 0x230c0f06075403f0522ca8e89f09d868a4468a68a5b2aadc5960a3318c56e3365cb9a4b829c8020de0757161b23241c11a0041cd020a8025dcd597849132e8001447a161c79f01ff32a3fd1187f02c0fe4be7380248665713425fc634f78c521d1a144a76c1791500c0358017d836a66a3ac1885282f8409921da45837c8acdba010454012928001bcffc779ff0a73fd),
  (0xe35b93715766d15120c24a4380a007, 0x11808805951d206be70d1486161c789384a97cef844262a1bcffc779ff0a73fd),
  (0x71adc55ea2570a6d0c12a24186389a92518e1901485802803c04807, 0x8c30364f8f7c541a58b2a3a7f6692190d4034523c4124c573090dc44f9f01ff32a3fd2188020921cc4659721d1383f626e525000779ff0a73fd),
  (0x46071ae2d6b2d444eaf512b8546e6d0c9182598a88d818e24e4946386417a0a4618580a405007809, 0x11860405c4b2140c12165052823079030a113e1393956e00083788644f9d27ab020a3e090fe00f1c78b045f119d0022b1e8444d89338492e5cd2010748b838803ab8b0d91920e10444b7981350b741491cdbcd6c0c0358017d836a66a8441907583109905e0813243b48b0dba010454012928001bcffc779ff0a73fd),
  (0x23038f5b1105c5aaa57aaa1c2a373686489c1825446c0a218e24e2946386418a2f4148c30a405007809, 0x46113843b0284cba00813a232a3fd1187f06b3b780f3a78248612cd8b05cc66d5b960b8b84a5963e2b4cedd11967a2533b5ab08e48a4802b20f9b53351d60c410b150dba010454012928001bcffc779ff0a73fd),
  (0x5550eca22b52be5745a809, 0x8c07befec6a89f70ea709ab0bc8a80601ac00bec0a505f0813241bcffc779ff0a73fd),
  (0x1181c7ad8882e2d5538757aaa1c29b43244e13a1825446c14814431c49c528c70c83145e8291861480a009, 0x2301c788ac7a03ce9e4ce028b98c62d533b4449ee890a21b898aa2109541491cd0cb59b79adb8b0575670984b2b7c9ec160740ad1544c261aae40b12d97899e2fe33a8cbe0e1c7962b8f232e1e3e49bc78ae3a38b29110d91905681702b02403804601b0968d49102f22a01806b002fb06d4cd5088320eb06214a0be10b150204c91b74022928001bcffc779ff0a73fd),
  (0x46071f105c5aaa70eaf5543853686489c274304a88d829028849c528c70c83145e8291861480a009, 0x8c115a090fe0b3700ab4e1f01808c4f8f78b23d20388c8165474078e3c36791068a4668a68a233a20456412352d37167e48c46891b9a02d784d31a33e005f60758311b74022928001bcffc779ff0a73fd),
  (0x70a8c8a20640520985a809, 0x2301ef13ee0168a35059a2a9384341b7402),
  (0x1c7ad968ce14a41440c86682c014, 0x11838a42c3911ea92f4ddcf6b3cc01388d42393c7),
  (0x38f5b2aa95e385290518c11442fe31c320850522ec2c0b502803c048ab, 0x8c085a4c3f71a18a913a1c06aa49b164f622d8b3c4324f6adfd4b3c04d373911ea72010128216380cc570214043d27c7bcd16140c6745932e807c07fc230fe012c279983e13de47c699b8d199402311a247666c6d4cd4758311b74022928001bcffc779ff0a73fd),
  (0x38d44ae14c11354e64946386428020c2c0b502803c048ab, 0x1184719b7c0db7113e4147f6f80ff9951fe8248693f626e2211880c0358017d80813241bcffc779ff0a73fd),
  (0x8c0e3e20b8b554aa0da19230451093809, 0x11822b55a8ae8243f831a266233a0099c29270e7b4dce442025042c70198ae042cdc0288cb3c9f1ee2d53b644a31a8d49116bc2897c92b24524015907c060230a834b104e482e28ec5951d0388c82fd342190d403452386cf235725c8e2ce915dc27062b24174e6c099bb009c230503c070a4d6e0c944517c90a0dad13d56ca8465d478caa8119a4e63326bc604a286d94708426e0d6313a84616510c09d50bc8a80601ac00bec1b53351d60c43441805282f89905e08132437c8acdba010454012928001bcffc779ff0a73fd),
  (0x23045b712ff15e1923049ccc094105209804805, 0x8c249ad544a22d9a5350b6f6ae2cc59a2b4c65992b515e67029a6a85253f59b8f83da5147dae0c944464370b2a3a4e64921a291d5c97223b33636e804525000779ff0a73fd),
  (0x116d6bb593047f4148a104c3ec0f005, 0x1180284252b8978a451159121a21b8c643988cb3667029a86052800bec0a73fd),
  (0x4608b6b5dc4bfc68ce1d69192304a40a29750c85046282914209809009, 0x2300509789ff0949c4301200582fd0f98553f62daae4cb55b960b8b3456ae742aee1500e07e8020de0757161b2324bf4332708680710c00601ac00bec0409922928001bcffc779ff0a73fd),
  (0x23038f712648c114518e19014809, 0x46046a3f62da22272d5b960ab305771668a8507215d97227ec9d1e042aae3c8c453af8b29110d9190ce088cad02e05604807008c3ea228061fd02585613d58428be74ff83c3852f42e4e9e010789689a34593474396c0a0c1f40f1c8ad533b689690fead240829090ce9e51d6a430acf9125a313eb450300d6005f602162a0409922928001bcffc779ff0a73fd),
  (0x1181c794556a238a085b2ba1645a809, 0x11811a8444e5a141c84fd93a3c0854453af8041e203c72230af65c297a0a2f9d5065d47fc1e10e3549fae906707e8b54ced689a34593474487b8d10f787d4139063db0300d6005f602162a0409922928001bcffc779ff0a73fd),
  (0xe3d6b93930487c8b809, 0x2303dc0323b10d5a44419aa48567a0a73fd),
  (0xe3d00231148824ae84d, 0x46060a5a66ac2c1389687ce89eac04220c81bcffc779ff0a73fd),
  (0x38f5ae4e4c121f2368c4af809, 0x11836308ac2ca1f104),
  (0x8bf105c4939304da50fab551a574e8807, 0x23007c802144038b4442b48858357aa0a230d4f701986c0845070321840503067412a40a0d581806b002fb010b150204c903e6840786641bcffc779ff0a73fd),
  (0x46071f105c4aaa324680c1145236ad51888e0b605007009, 0x1183e81377e128307f706166b2c879b3c2e0042138ba6fc36be98e7281b7050528e10a894ced6ac2da1d0783ff0b42b02f11183604a0a132d4f4148ca09b7c9272a4f2f148a5b29110341c28a83f1452221a28e859c2c13ee1d279606571d1cad02e056048002fb06d4cd46f9159b74022928001bcffc779ff0a73fd),
  (0x55489cd11923045155a85b02807c07809, 0x23070e93e3dc2b83b82c886c020c201419817c84266370c2b48a8327b82f5a5428af64356900dafa6184b1451c2141f3420df22b36e8041bcffc779ff0a73fd),
  (0x38f3f41646000f, 0x46108768a68c51be99684a38da4211008543a3f146f9159b74022928001bcffc779ff0a73fd),
  (0x71eb5d131923045151894010a16c0a00f, 0x460f9d3fe0f0b44d190e354b4419a20cd1a2fe17c0a0c2056915064f70010770515ec86ad202b9c1a7e38306165003e6842928001bcffc779ff0a73fd),
  (0x1c7ad71485045a809, 0x4610783fdf3a871aa5689a31063db6887bc525000379ff8a73fd),
  (0xe3d6b9394406090f94510a16407809, 0x46185f3f1b162f9a348ac2c9066a9),
]
private def learned35 : Array (Nat × Nat) := #[
  (0x71eb5cc9220304514a08850b207c07809, 0x2300c20327b80084261ab4806d7d301419a184b1851c21c5fc2fb453463f1f38b43e74ff83c21d8621670c2148ca09b7c90a241f36a66a0f9a106f9159b74022928001bcffc779ff0a73fd),
  (0x8c0e3d6c441712aa8d1192340608a291b56a5f8470850b60ec0a009, 0x11816b8353dc030115064e9a0083f40f1c88c2bd901447a28a4542bc3193f86043e208b54ced12c2f01c56401b0ba8bc1442162a0409922928001bcffc779ff0a73fd),
  (0x71eb616bb4744c6491018228a374af8850b60ec07809, 0x2309c74430555a1f3b161a65177069ff07817c8424fe18d0ec3134306e0ad22a4dbe48515ec8c258c038ac86d4cd42162a1b74022928001bcffc779ff0a73fd),
  (0x45b68e5141a809, 0x460d5d19875a5143a05f34c8d106036e8041bcffc779ff0a73fd),
  (0x2d86e6d1d13344272608a28a428057c42809, 0x46107b6d9fec7fbe762e9f5ad138e8b30cc0c9ee22182a86ad2345dc1a7e3830379ff8a73fd),
  (0x2d868eb4da218267e878a28dd18857c2c809, 0x23082ac4338e45d9db166198851cd0327b803cef61ab480779ff0a73fd),
  (0xe3d6c3476886099fa1e28a3745215f1845742c809, 0x46105545d3e310ce3905667458cb11870d0b4cd59687ce9ff0784220c81bcffc779ff0a73fd),
  (0xe3d6c2d768eaa8c91b2304cfca291b1ba57c4285b1b23081d809, 0x46138e5a1f3b16619a2182a9fed8d064fda8be16c8ac2ca1d869141002142020591ef13f8676860dc4dbe485148915a05c0ac0900361950f8823713e044a76c005f60da99a9b74022928001bcffc779ff0a73fd),
  (0x37344e608a2809, 0x8c075a0c9ee0666ae86ad2028a1be2f9a50616530d106036e8041bcffc779ff0a73fd),
  (0x1181c7c41712aa8d1192364680c818228a46c0a009, 0x11806140511e8141980ad2242f9390517c909eab626e0d888cdf5b8c35a2533b5ab0d4128284bc522868a3c1b5f4c35ab219e8d38c048528e10ed14d14ae3a4b8b0575670c8209ca16b9cbabb2e40b0e3c62bce11b96eab8f230711925f3c80b878fa34f220d9e2a2339f862c2b862b2404cdd80601ac00bec1b53351d1f8acc41985282f84099207cd0837c8acdba010454012928001bcffc779ff0a73fd),
  (0x23038f882e2dc4aaa550a98da294344648d91a03206089391b, 0x11836e0501e01fef1a0a040e8699fc020af2d533b5a268c0205591231534462c1fcc5208984c193dc17ad2a0d5a3e2e8dd0a074f8c4f1506cc7c1b2e301d1b601386c2870a601e1041f3420454012928001bcffc779ff0a73fd),
  (0x8c1105c5b89554aa1531b45286089391b, 0x4612195696d8e2cd14b34552bb1604622ac632cc8fd6488266ec1190dc229d80091ba0243fa68890a078e44a080894319c355c8277a418f04cb80c0465147da7682540300b8c4f150711903028f05951d02c4ae185a402eb47c193db06cf220d148c1ab4b11a96ea373405ae7e8b44ea566961b8d86d3624766848dccf91b19122f31e45c0601ac00bec23b33608132437c8acdba010454012928001bcffc779ff0a73fd),
  (0x70eb44f81454b431c4733a18a0a45080f, 0x4600fd0041bc0715c41d5c584a0a211593a1b2328f345fa7e87b0710c0041484121fd0017d80813241bcffc779ff0a73fd),
  (0x2d13e0a40a28c618a1601900f, 0x11803f40108a81c56401447c0e2328f576906cf150858a81bcffc779ff0a73fd),
  (0x2302d98b6e25a33875a2b3cc19453c6504368c50522842c0b506403c04807, 0x2308bc37eb854fd0f69661bc121fd0c58701196626345815d9a29983e171665a6987159c1fa1eed3551d9acae34bc7810a8fa8275147da8eccd8dba01149400),
  (0x460712d1969ad1324b3cc19453c631ca08c50522843500f, 0x8c19227ea1e0452b888cb32354c1a3e17e9450a201c0fd31a2c1104b98582710020de57668a1282881d5c5b8b32d3cd4941b23295c8511ef0aa0710c0a3ad48082908243fa002fb0afccdc204c91b74022928001bcffc779ff0a73fd),
  (0xe2dc4aaa5a21b83690d07a2841d02f, 0x8c15207982886526604a4e21f02982c05100107c81c5a1515a6aa734d8a293eaa10ab5217747ba328674740017d80858a81bcffc779ff0a73fd),
  (0x1181c5b8968caa969ad1324b3cc19453c65043690d18a0a45086a0b00501900f, 0x230c381ef0aa51cb300715901cc3983a7050d9e2a3161c8160450017d80858a81bcffc779ff0a73fd),
  (0x2302d98b6e2dc4b46554b4d6899259e60cd81452821b4148a10b005007809, 0x8c25e8a0b491c2c38a8a3ed1654741a61d0f03a80041e203c72242b390616900305ae0858a81bcffc779ff0a73fd),
  (0x716e2568947546a44a28c507a2841780f, 0x1182a40f3051290bba194998129388674740f814c1602880e15900107ca9ccf9038b30a2b3588564f8017d80858a81bcffc779ff0a73fd),
  (0x4605b316dc5b8968caa969ad1324b3cc1a1e28a294a08cf0522842c03402827c07809, 0x460f67521b0633aea9791d290a5a33d4e40079dfc0e2c2858bd91870ec0e9c143677344f2132196cacf48141604528f0aa28a4faa842ac343da1ee7b90d70ea6bc77400bec23b33636e804525000379ff8ef3fe),
  (0x116dc4aaa5a31459f8a519e3101e8a10680504f809, 0x2307b3a90d8319d7545149f5791d290a5a33d4e407b9ee40f3bf81c5850b17b21ab480779ff0a73fd),
  (0x11816cc5b716dcd6bb895aad19552265a6b44c92cf3065145294119e2842c03402827c07809, 0x4605b00d70ea7bc9f4182b11aece728b0ec0716608564f8c3878074e0a0b02283678a868a3c89e426a3c6d8625a70c048d5423dccf47f5058c4a1d87704cdd80601ac00bec23b3360813240f9a10dba010454012928001bcffc779ff0a73fd),
  (0x16cc41716b44a28a318a0d00a809, 0x8c0711133bfd756812a10ab3dcf721ab47c5d1ba140e9f2196bc312d08133741aece703c72242b27d1d99b1b74022928001bcffc779ff0a73fd),
  (0x45b712b454914752231c5082f, 0x4600a23cd52012938c652668b617d1fc2fe0205519d76ba8cecf044c6a005f6022a008ef3fe),
  (0x11816cc5b882e2db9ad7712b55a32aa44cb4d6899259e60ca28a528228c5085806827c07809, 0x460a903cc144329338252721061a617c34005073c135a10c587b521b06bc8e9627909b3d205058114a3c2a8a293eaa10ab0d0f680107e0f73dc81e77f0d5a4030e1e809c3c8cc7d8002fb01bcffc779ff0a73fd),
  (0x712aa9688d118c28c1e0a10a40d40a809, 0x8c09c82f8680250510141843cd022010820f46bf8cc3ae521ed6a3c2a8a293eaf43693dd71a09ad083678a8017d807cd081bcffc779ff0a73fd),
  (0x3895a2514638c40a40d41280f, 0x2300af03663e0084101b2328f466d1ef0aa0710c00205594731a8243fa0813241bcffc779ff0a73fd),
  (0x1c4aaa5a2318518a10a40d40a809, 0x11861f4675d483a36c07cd081bcffc779ff0a73fd),
  (0x22dc41716e25552d128a294518a10a40d407809, 0x8c185aa325a5791d29e60a217087513c84c252721061a667a40a2f86815085581418451dda47bbc98a08098041d43d4e402e9cd809c3f86cf1518b0fc162f64611c882261303ce9a005f60204c903e68408a8021bcffc779ff0a73fd),
  (0x11816cc5b882e2db9ad7712b55a32aa44cb4d1c2d1324b3cc194514a16007809, 0x4607b93de4fa1ab81ca26ad93f87c198fb00ce200281e009eaba138d922836c4dba010ef3fe),
  (0x1c4ad1273144870a11980e88400f, 0x460f6b521520bd1028f30510ce8e804913a12939400bec0ef3fe),
]
private def learned36 : Array (Nat × Nat) := #[
  (0x2d528f0dc8c9172181681e83a21007c3b906, 0x11835dc662e4a5610f0602380083810647781053819d754392b80dba01149400),
  (0x2d95aa800c993936451e1b9190dc4383610c0b40e81a10803e1dc04906, 0x2306199ad0372043b4960da00938283b88304d6b828200c020fc0507b3228fda8eccd8dba01149400),
  (0x11816cc5b882e2db9ad7712b55a32aa44cb4d1c2d1368801679b23065142c009, 0x1180598040b080420f06cc7a7db6d4284018a0d882287620ce2100e2c18740ae3e957c27e2086526702c08a0f47981b3c5c3451f0384170a8cc22f9a3435691058bdb18593f13c84e1a90890cee12086884212708335410ace767a3d6a84799c59d2116f6d28a4de6bc1c95d83a1372ca3231020301205148b81806b002fb0d6cce15f99ba3b3361cdbbe392b80204c91b74022928001bcffc779ff0a73fd),
  (0x2302d94706d1001b228a16407809, 0x2302f30a080309c2463206d8281e180211c05035c48373c8a6c380a24431527c2010a8182d68827290ccd622f9a343569101236c208688419aa085673b8b3a40757125149bcd78392bb0743f1f38162f74c87cb136f920d9e2828907d5f99ba3b33636a66a3a3f141f3421b74022928001bcffc779ff0a73fd),
  (0x8c0b65c4a38368800d91455962146c8a039620c2c809, 0x4616af199b060c8ec5791d2914d873425ee079df0c57f2a90a8e28c9d830b27d3e7fd44f1e5194504410d108335410ace7716748e14202149cf02a27d28a4de6bc1c95d83a282ac6845588120a1425273990aba0d1470afccdd1d99b0e8fc536e804525000379ff8a73fd),
  (0x2303895548e168a0059633c6205b39620c1a009, 0x8c1b06a42a39791d28ca4ce89e3ca419aa1c59d242939e35e0e4aec1d0a293e82c08a845f3e643e58f73dc8687b403cef828af64356900017d857e66e8eccd8747e29b74022928001bcffc779ff0a73fd),
  (0x8c0b662db8968c8e16798328ab2ca08c527e72c2c809, 0x23023318d160111398aecd153f64eb8b32d70a5e86987159c1fa2b90a25060fa3c08547d41328e492114ebe2ca444604890a2f963220e4781d40020f11aece703c72242b27c0c0358017d847666c10b150204c91b74022928001bcffc779ff0a73fd),
  (0x11816cc41716dcd6bb895aad19552265a68e1689b4528801679b230651565809, 0x4607d806476233360c8a6cb290a8e5449c0bc8e946526702c08a89e3ca419aa1c59d2068a3c85273c44aa70a29379af0725760e830124a117cf990f9651d9b0079df0515ec8c388913f10e4fb8782c38c0d6ad5279608729d28413918123613900bc20012806c430578858b268e0601ac00bec2bf33747666c3a3f14204c91b74022928001bcffc779ff0a73fd),
  (0x460712aa91c2d1400b2c6e8c40a40d007009, 0x11862202c38c8cc7d63900bc2001282b0240017d8),
  (0x34728e87c370c40522841d009, 0x1180da409382af4f56076974079dfc674740ef3fe),
  (0x8c0b656ab47368800c9b4136451e1b8a51461b06205a1b20d007809, 0x230c420740ae038b047d2af82527389f88c04d6b81b3c5c1c20c90cee1208688419aa085673a1d1dd71674845bdb4d78392bb07426e594005f615f99ba3b33636e804525000379ff8a73fd),
  (0x88251d51af719ebb40a809, 0x8c1dfe432d6e261c4026369),
  (0x4605b3105c5b895aad1d552385a26d1001b2702514ba91b596374360c41b20d017809, 0x460f151896901b1c141337601388e5e9ed60eaf2cb84808ce8e8521520adaab41c20b9e60a222def05b29e0830d304a4e23d526467b3980a07b8b013b4662210842c4d78f2aa310a00422d138e94182e9af2d635d5ac4958e90852d08cc7d803cefe0716161497089eaba138d926462342c5ec8a29170af10c03622c9f6ae33f2821949a10d4844a293eaa10ab1410067b9ee4283d99147ed002fb08eccd8dba010454012928001bcffc779ff0a73fd),
  (0x882d1d552d12361b88b05a1420840a009, 0x23088544e3a5545ef0bcb060a0809916bbd174e6c7a9c801d3828ef3fe),
  (0x8c0800c99b228a36c8b009, 0x4603c117cd1a14200c8335438b3a4141b106bc1c95d83a2bf33736e804525000379ff8a73fd),
  (0x118220b8968eaa91c2d14006c8a291b0dc3186d9161880d410809, 0x4618900270fe162f64281e00a2f9613d5742836c4c8c488ef3fe),
  (0x8c0b6620b8b712b55a3aaa470b44da200364e04a2975236b2c6e8db18836417809, 0x4607200246d8162f64f579303ab8d145f327bc9f4c883940d2ba28a5046b9a9d9f1da9063b122b1241b3c546231618ed4b8b30cc08984c4a1d601e74d06711e1ab4811d99b04099207cd083b48b0dba010454012928001bcffc779ff0a73fd),
  (0x46071d105c5b895546d14a18328a5d48d809, 0x2305d70ce8e828a4fa0e94c03678a8385643dd49404146c625a400c0483cc144099bb02b48904a4e20270f428be584f55d0b013b1410066441c80107c850752064e9a6bb39c0e2c601e39121593e4fb28061c4982c08a6fe3981a28f06d7d30d8dc01ad590cac6986024294708768b1148dcd00d887f9ff07a44a76adc4f8d6b9fa2d53e55a2752b3ccc166961ac905a5a66ae1791500c0358017d847666c8441905282f842c5408132437c8acdba010454012928001bcffc779ff0a73fd),
  (0x1181c7c41716e25552d154c6d14a18328a5d48d809, 0x4600f90042760716309f6500c389359132310cf622c34c8b04e217c9c8128288e44968569123cd4940b0228517cb09eaba6fe3981a28f06d7d30d8dc01ad5906441c9958d30c048528e10e6bc7851b9a03453465ae644b44bacd894fa352413fe46287c410f78562d53115a660e0601ac00bec23b3360858a81026486f9159b74022928001bcffc779ff0a73fd),
  (0x8b4b41000a4, 0x1184e3a217deb4306e3d5f36b43e749b7c91b533536e804525000379ff8a73fd),
  (0x1c7ad88b4b555523928c4dcc18c618a0f44a03a, 0x2309c72d0a656857307f3b004b46b44332731e4ec8d49d5056672253b5),
  (0x1c6aaa57a800a31ff41a3141e83a, 0x23097836cba18b99a625a359b79ad98f27e4220c81bcffc779ff0a73fd),
  (0x38f71ab622d2aa6b2800c914626e60ca28c66ca3141e8cd1280e817805, 0x23094c20c4d56dd9a670053e2e9f6370ca644a4ec63a97e209732bb8983f94ca82bb11689ab2d389746e5beafccdd088321b74022928001bcffc779ff0a73fd),
  (0x23038f8b4d1d553595a0800c91373065146336518a0f45089418407817805, 0x23046c9fd0d112d73ab44bb8c752f4433d846e680b5e265c5996ab927c1954e0512eb86747403856401809015a44851c4b0017d847666c2641782162a1b74022928001bcffc779ff0a73fd),
  (0xdc9acabc324835b28c519a25017805, 0x23094c20c4d56dd9a670053e2e9f618ea5f8825ccafccdcdba01149400),
  (0x4606e4aa9ac99228c4dcc1a0d6ca3141e89418407817805, 0x460048018ac815a4481c46b0a2f9212d72c4dc1b1119be98f27e577136e2ccb55c93e0caa70002fb06d4cd42162a1b74022928001bcffc779ff0a73fd),
  (0x23038f8b4d1d553595a06489b98328a375b290d18a0a45089418407817805, 0x23058193c5015660ae70053dc5bf1c5d37e15816888c1b15d7cb97cf930a46504dbe485148915a05c0ac0900315901c4740cebae28b138dc32991299dad4cf443a0f082c1ddb683d9ff89a074a601b3c540828d8c4b48002fb06d4cd42162a1b74022928001bcffc779ff0a73fd),
  (0x16c2d78b08d8c921e89c4104a034, 0x460c383f94ca251f150d823ad136c31e18510cc9d1b96fb310661320bc1bcffc779ff0a73fd),
  (0x1181c7b47554b40c918328a5045190d18a2841a009, 0x2303e51fd0d1129862b44bb8c752f4433d835a0728dcd016bc4f23509e3fe0f08733d16a99da24ca33941e6408df62b81b364ead675d58ca25b85c39844c0f5189684049bb00828f02789d2694a62492d5ab9740b013b05811516cf780107c868a3c1b5f4c2c8f7975656b62caf8b1962071630602429470870300d6005f61ad99c23b33636a66a2641782162a0409921da45837c8acdba010454012928001bcffc779ff0a73fd),
  (0x38f5b316dc39ff33e514639ac20a0d0d3005, 0x1181f384a6262810d645e0a8cf3c00ae07833a2b9020a3c038a48135a590ce9e1320bc115004379ff8a73fd),
  (0x38f5b316d1d3875a4b40a29ae3583141e03435027c179a6, 0x8c0a340414c01131306cf1518b1407f29944925a8b013e0041f26632e08161801c58e33a35a7ba93034257042c541da4581bcffc779ff0a73fd),
  (0x1181c7ad98b68e9c3ad2470b40da20036451ca29ae35845c6283c0a40d0101a813e024d3007, 0x460e283a916a099bb1658b48123740487f47eb8ac5d68f8c4f15330438229d80353da86c8c71654741a022816c5085788601808c503d441c381916bbc002fb0115004779ff0a73fd),
]
private def learned37 : Array (Nat × Nat) := #[
  (0x23044571eb662db46554e1d692d0368800a39452362948b90d18a2842903404027c04807, 0x8c029ace34187c26633d0d6195504a02374cf5d8896f0119d1d07f2994b320203856412496a030120160450569120d14782c04f9186848020f90491123012215e65f998cb82c996e07163862b6319d1ad3dde501b2e2c1358f83b8a28827ec8e4f1cd57211ad0393486b4699b8d1b9a01b10ff0300d6005f611d99b09905e0858a8102648769161b74022928001bcffc779ff0a73fd),
  (0x1181c7b46472b40a39373065143708e21a3141e8a10740d01002f, 0x2300e42145f51e04841e04a40107e880941038ae062b0044564218881d430c1e1e9d647c25c0884671254be633a2d5d9a2882b9271665a251f155c99018f0c246a13c8733d16a99d930f2f44975845bd3c051190ce8e80300d6005f604c82f0409922928001bcffc779ff0a73fd),
  (0x23038f8b6e25a32393065144710d18a0ec1001f, 0x46075e114aec25bcecc6745abb34531e184e2ccb50e8fc2d533b572144cf168d122c528e5981320bc525000379ff8a73fd),
  (0x46071f16dc4b4647260ca28a511c504868c507614810009, 0x23074598cc8457668a86052db899e38b0571f090089120d59c2c0b29110b0e32229d7c6048915a05c0ac0900315900107c81d8a50300d6005f602162a0409922928001bcffc779ff0a73fd),
  (0x46071f16dc4b46472b40a3937306514528c6282434628a10a40d010009, 0x118022816c520688c607314c0e9c1409374026b3d0d9e2a2339f800bec0e8fc536e804525000779ff0a73fd),
  (0x8c0e3dc4b46472b40a3937306514688c722e4346283d1420e81a020, 0x2308af98ce8a57668a236291c5996a1ac3d058114ae42896a99d8688c64e5196a3ad49125d6102bbb0d971609ac7c00bec042c542928001bcffc779ff0a73fd),
  (0x8ecc78bc12a0781780b, 0x1183064cd0bd08a57016c96c3b48b0779ff0a73fd),
  (0x23038f8b68eda33875788e53a94521e434628bc0500d01001503c0bc0480b, 0x8c0f9ca0435c4a618b66f0d35a078d91d2e2e9f51caca36e2776408ded1299da1aee55a99e8874308c752f8938a93a96e86220743d3ac88846731a2bee2ce900c0358017d857e66e264178204c91b74022928001bcffc779ff0a73fd),
  (0x220b8957651cc18c719e3140a809, 0x230c472f4ed65d59b8a8428d4785106f3ff),
  (0x8c1115c7c5b712d19c3a39306514a18c721a3141e03404007c04807, 0x4601c91e03b28517d48161e18881d0f4eb222119c3c2da18d15f06022c9c9ee83568f8ba374024dd8aecd144a3e721a67f04ca42e2ccb54086b2d533b0201bcae42899e2d1a2458a0041fa3f9621472cc01806b002fb0264178204c90454012928001bcffc779ff0a73fd),
  (0x8c0e3e2da3b68ce1d5e23928a50c8790d18a0a01a02003c0bc04805, 0x1181ee83568fa738aa1741ca02034c0937601051e01c524115004779ff0a73fd),
  (0x441712aeca398318e33c62809, 0x230376026b52027156a3c28822a0086f3ff),
  (0x46071edd22da3b68ce1d5e23926e60ca2a6728643c6394121a3143503404007817809, 0x1182ad1c08b925ea4e3f48d49cc57c444df2141c831990886052c7809b08a5701f09702c12d5b69a6092a5f8ba65463c3091a84f21ccf46e2678b54ced125a33fab4904f15a0083e40c0358017d81320bc10b150204c90ed22c2928001bcffc779ff0a73fd),
  (0x118222b8f6e916dc4b4670eaf11cad028e4dcc19452863446391721a3145083404007c04807, 0x4611747064a2db4d31398afc5d32a3f50f26318751a84f08d8a50490c00894710b28ba1ccf407315009ac7d6a99da707570771588916287a2c33fa58d0c0ace29417c2162a0409922928001bcffc779ff0a73fd),
  (0x8c0e3dba45b476d19c3abc4724dcc19454ce50c878c72824346283404007817809, 0x8c315e1a12b8779ff0a73fd),
  (0x8c1115c7c5b882e25a32aa70eb49681b4400648a398328a99c8d8a528245c6790d18a2842903404027c04807, 0x4600460187f40e26a812434262f914e22e8e045c9c1928b6d34c3f566a9cc57c46745c5d32a0c5648818f98c6642234d2d04cdd88507210c7248123745aa676a7386c5d68fa243dc1e042afe8f7d451f688a7600d4f6a2ca8e83404502d8b103b160aecd15c5996ab98ae281d3e433a78677338c58a76e66888dcb7d1c9a7ad78a326a4a41791500c0358017d83460c629417c204c90454012928001bcffc779ff0a73fd),
  (0x1181c7b74712aa95e23928c60ca2a6728631ca086b0a408004807, 0x4600460187f40e26a812434262f914e22e8e045c9c19289fab354e62be233a2c3159236d34c40c7cc6332101337645d32a428390863924091ba2352755aa676a7386c5d68fa243dc1e042afe8f7d451f688a7600d4f6a2ca8e82f22a01806b002fb029417c204c90454012928001bcffc779ff0a73fd),
  (0x23038f6e916dc4a3b68caa9c3abc472518c19454ce31ca090d18a1481a02003c02403805, 0x8c1568e045c92f5271fa46a4e62be2226f9b69a618cc848ba6548507210c0a50f01361f0bf48d49d56a99d88a57016096a892d19fd5a4892a5304f15a4d62bc160450698b3281d3e433a780c0358017d836a66a102648769161b74022928001bcffc779ff0a73fd),
  (0x1181c7b748b6e251db46554e1d5e23928ca08c19454ce294a090d18a1481a02013e07804807, 0x230307ad533b4319088904e47c2fd08a57016096a24a97c1604518eb9b074a601a23184b46e81051a319d160e62981131306cf15119cfc3162d00107c8017d81d1f8a10b150769161b74022928001bcffc779ff0a73fd),
  (0x23038f8b6b5dc4b465788e4c194514a3190d14112e434628520404f404804, 0x8c03908517d4780dd878129150482202504c560098881d1057241e9d641d382888467014464049ba0c67458398a604d67a1b3c544673f01806b002fb03a3f14204c91b74022928001bcffc779ff0a73fd),
  (0x472514c78a518e20c1001f, 0x8c0090030fe82b3af824869114aec22119c0c0358017d80813241bcffc779ff0a73fd),
  (0x23044571f16dc4b46554e1d5e23928ca08c19454ce294a089721a3142903404027c04807, 0x11845d1c19289fab364e62be233a2cc6c5b88094131580220ae481358f83b8ac281d3e3162d9b69a645d32a430c1e8d49d56a99da70757448b144e9625fd2c68f85870041fa18159c0ec5ab7334447269c68c18c5282f842c542928001bcffc779ff0a73fd),
  (0x23a5a0514a18c718a6a00f809, 0x1181bb0132908123740201bc2eb47c1d5c586ad340d9e507bc6b4ce2c70020fd08a8021bcffc779ff0a73fd),
  (0x1c7ad98b68e9c3ad25a0514d71433583141403435027cd3005, 0x4607b40d01141ab47c16c508ba0e507563e04147800bec042c5408a8021bcffc779ff0a73fd),
  (0xe3d6cc5b474e1d692d028a6b8639ac18a0d0101a813e024d3007, 0x23045aacb1693a9c507eb8ac121fd19821c01808c229d805951d0388c80d14981b3ca0f7b630278ba0041f20762e4a074f8017d80858a81bcffc779ff0a73fd),
  (0x1181c7c5b882e25a32aa5a4b40da20032460ca2a672365048b8cf21a3145085206808004807, 0x460f0112d1ba7f2994b320203856412496a030120160450569120d14782c04f9186848020f91809106632e0b265b81c58e339d6a09222462c5da393c7355c846b40e4d21ad1a66e35ae5be8de2e15d9a28947ce71665aa04a155c93e1458b270a5e910cbb84e3670a2f9d5065d20601ac00bec23b3360858a8102648769161b74022928001bcffc779ff0a73fd),
  (0x8c0e3dba45b7128eda32aa5788e56819226e60ca2a6718c504868c51421481a02013e07804807, 0x230c5aa8128570a5e851629d419718a2f97),
  (0x8c117dc7b748b6e251db4655489d1cad03244dcc19454ce3746314121a314bd8a10a40d01009f03c02403805, 0x11802d05628085232838029e28e29db166e93cb0628a4f8a3c2895c996b8b34557717a005f60a4a0006f3ff),
  (0x8c0e3e20b89554b40da1923065153391b28228c8b8cf21a3145085206808004807, 0x8c268aaee2bdc5996b852f4572148a0c1fd65782ac82ba01c524753af8135a3140e9f219d3c3162f84e0dc8460992f01424d294c252710924b51602720b02280107cc5d3ea0d147836be980e2c51caca36e277630120ca3842a2533b6e66888e4d396a67a2372dc43a0f082c1dcffc5e2d13468b268ed1627c0c0358017d836a66a68c18c2162a0409921da45837c8acdba010454012928001bcffc779ff0a73fd),
  (0x23038f882e25552d0368648c19454ce46ca091719e4346285206808004807, 0x46066f2812a42d85c45c4708082be070ac80d99480602e0cef532b5606752de89e280826b3d38029e3162b9b166e94527c596148a3c2895c996ab30577166fb174df80107c8d6ac86e194c068b380e2c514708544a67710cd616a67a2d2cce43a13c82c2745605e234ad80e815a65ab856b9cba2306c2f156e120a10c355c2baabb46d5744daad84fc5f8a0801002fb06d4cd4725703310664220c810b1506f9159b74022928001bcffc779ff0a73fd),
  (0x8c0e3e20b89554b40da18328a46c62809, 0x23067438b3a435e0e4aec1d0c8c600507524c8ea20c9d34020f1114d5a03c72242b27c9f6500ccc550bc8a80601ac00bec2bf33714a0be10b150204c91b74022928001bcffc779ff0a73fd),
  (0x71a688a386e21c36c860c40400782680f, 0x8c17540e9c14674768126e833e1e609ad755e565946ac8070ac835960868830042c5436e8041bcffc779ff0a73fd),
]
private def learned38 : Array (Nat × Nat) := #[
  (0x71ae24d10d05e80e81904d, 0x2305658d65c857a1e633360ccf476a908f31a20c01bcffc779ff0a73fd),
  (0xe356c389476ae94a1a23266ca28b691a05048b86c2180f48401f09a03c83005, 0x1184a30cf6b62bce32198b906618146b564178ad828d7c48d2fb54148c05853f145eda45905c1cc6197c92b1b523c1596b40806f8b01380602387484317908803c33236e8041bcffc779ff0a73fd),
  (0x8bee255f23b326d00d93693367502c03b02842007804, 0x11804cc583038b895d39c35666b06c0a0c28ba73d014476a33dfc517b691641707cd081bcffc779ff0a73fd),
  (0xe356c45b7128ed1c2ba528688c99b228f145b486e28245c3610c1680d00a10803e13407906, 0x8c01c62eb06c0829c19a95d22d1f42e23841cc629d25a7331067174e715e879b730f033cfbe15dabc662e7b3e5e006022c00e310675d503a7051a20c01bcffc779ff0a73fd),
  (0x71ee351d94721c3186d8281681481a04d, 0x460b763310667518e811311abd0f35960fe35ab20cf3efa8280428d6ba332d6c505a10d106036e8041bcffc779ff0a73fd),
  (0x44571ab61c4a3b470ae94a1a23266c8a3b690dc5048b86c2180f45a0340400508403303e13407906, 0x4601850144760506a81c47d0a2f6d39cbbc45af090f958b713eb68a68eb29eae2cc631d25a789e44d174e71b987819e7df0aed5e33173c6883003e6842928001bcffc779ff0a73fd),
  (0x46071ee251c22452860c8d86e18c5046d86c1882805a0520680802680f, 0x4610df44a676dc4df96a8fdc5d22689f18800845818c640cebaa074e0a049ba013c6381d8c234211510ce611c9a790cee32159d0ae4294821a32d71e16ce3d0419aa10e8eeb8b3a428a4de6bc1c95d83a1147ed3215746c5ad95f99ba3b3363460c63441806f9159b74022928001bcffc779ff0a73fd),
  (0x1c6abd68851cc197a, 0x2309c6c590e88815b8d14d155c8528d10602928001bcffc779ff0a73fd),
  (0x71ed1d552bb46e6490f8d0282750620bd02807c07805, 0x8c23f71384416a99dc433585e58308930516987c141012419ec25f1c782c5ec8a29150ac84036be985809d9470874220c83441806f9159b74022928001bcffc779ff0a73fd),
  (0xe3d552bb40246c529183a83105e814, 0x460c1444a6765040496a88217c71e43dee2162f64a4a000ef3fe),
  (0x1c7a1f2361b06205906808007805, 0x11804708a3f710434743e208b54ced12842946fa6060b5a369dec6f9159b74022928001bcffc779ff0a73fd),
  (0x1181c7a3b554af5a220128e60d0f91b2fe294860c417a0f4bd02002807c3b805, 0x8c0b923335b01808e19e8ed20868e452ef41c3cbad533b22f198893050e9085941012596148ae4cb5c5c650cebaa1c95c06dd008a4a0006f3ff),
  (0x1552bd28c26062020, 0x4608d6070ef463c9f8677a91b7402),
  (0x46071e8ed552bd688aed1b99228e60d0f91b1a0504361d42183101e97a1400d01001403e1dc07805, 0x4618ce3fd5845f1c79689a3058bd968b19628a4545d2a90578cd0201be392b801e1991b74022928001bcffc779ff0a73fd),
  (0x38f44eb34a19413a80f425804, 0x2300d49ce5fe02830c2c04d0071590d6ac817582851c2141f3420df22b36e8041bcffc779ff0a73fd),
  (0x71e8dcc92cd43e46c6806e2827506203d07405025804, 0x8c0a7045bdc883354a1f1045aa6768963440807017c71e0b17b228a454a04a90568c51711c26dd008a4a000ef3fe),
  (0x1c7ad74728dcc913943e46c8c0a31882080a004, 0x11824542b0918a2bd9014486161c78272f398af732f9ee4419aa50f8820ef3fe),
  (0x46071ee2dc4aaa688aa11229427260c8d8c628236c360c41402085a0520680802680f, 0x118245451c6605677b17582636be98ff5611418d128e10ab44dd51299dad58d322cf2e0e634801c680cebaa3a4b4c429685658522a10a357265ae2e328a2c67896b95074e0a8742780e2c18126e84695b01d02b4135a1178ab709050861aae15d55d8a08015ae72e6441cd1c9a72378c90d9e2a005f60725703310663460c63b48b06f9159b74022928001bcffc779ff0a73fd),
  (0x23038f716e25552a852860ca291b0d831010009, 0x23017f8305c90042683335783a05684828428a4f861ac1cc883a2b932d576748e2bb8cd73cd93c502160bfa429670e30c081c5821589d5174df86b5640d46d26e1d4a51c2151299dad4eee43a0f0728e10ff561008154024dd8b44d59b276c020317044c6a09ad496976410ce9e18b1a8d0c1b91183613e82901809412826c9b55b0d880d164ee8a39e3c403be20a78913cefe141d48193a685e4540300d6005f615f99b9b53351d1f8a392b81088320a505f08132437c8acdba010454012928001bcffc779ff0a73fd),
  (0x19c3641a032, 0x46009b094b90279f6000bec0ef3fe),
  (0x11815e94730675410809, 0x1184cb5c59a2ab90a468a1ccb28e81b31d08d10602928001bcffc779ff0a73fd),
  (0x71ee355fabd32451cc1945286344ea03403e04c17805, 0x46189e46a13d15c7610e7772d73978981eb1384416a99da36a5e5d5ac4bcb58d126af90cb5b04c1b84083b4495288cc7df5e9eaccec0686526832b1a633e1e6d14d14c78640e4ae06620cc3441804c82f1b74022928001bcffc779ff0a73fd),
  (0xe3d6bb8957651d0f945286344519041980540480b, 0x23027189eac2094142b44d18ff61d178a8f689eac86c10d487b5af436904d6842d85d06274f104347219ddc005f60a4a000ef3fe),
  (0x1181c7c41712af56819228e60ca29431a228c1a02102a07c0982f01205c05805, 0x8c05fe0c63581018d0d6ac8199abe753d4ca3842a2533b5ab1b2329338811bc9061a643a13cb2c29150851a3532057265ae2e360e9c6babd3523460c637c8acdba010454012928001bcffc779ff0a73fd),
  (0x71a89dc3abc28e50c678340420540982f01201c05805, 0x4607ce1298626b40f14086b98ea5f6c81e6d98e844925b1021db395abc74b57c5b0baa1b00457e66e264178769161b74022928001bcffc779ff0a73fd),
  (0x38f71ab5d5e19228e87ca28d126228c678c41420e80a81305e02403805, 0x4613c8471500b5cb7e2197719ec3246d8787fb0e9689a33faf5735a07686c10cc440eb4588c7546d4bd0da43678a8ca4ce2041d61e8834135ad8c4e9e20cd52410d1c867772bf33736e804525000779ff0a73fd),
  (0x1c7ad98b6d19c3abc34051cd810c1880d017817, 0x8c0f9c2533954086b18ea5f67834e2492dc832670be19c1955006732ed1c9e39a435a47666c264178769161b74022928001bcffc779ff0a73fd),
  (0x71edcda33875788d8c91a028e4dd0f1b028a63cc68a32183101a01505e0240b80b, 0x23074508c619434d000885587f25c8c4b420f503a24a97e2e9950263663119e463c309b99a210ceeb46e5beb5e3762c9a389905e2928001bcffc779ff0a73fd),
  (0x46071f105c4ad032451c9ba753065149890c1882101e03a0a40d01081503e04c1780900e05c05805, 0x1184bb968868c433d83f8f94b5e2784a672c571d831d4bf1303d6270881020ed1254a2bab589796b1b3b01a1949a11643a1958d33458de33d9cc8d4278d78ee9ff07843b1b8dc4cf16a99da258db70a5e8331f60c56012832e313d57663457dc59d22bb8da281ea033aea450400a3b3361c95c03441804c82f1b74022928001bcffc779ff0a73fd),
  (0x34728ebd01a032, 0x4618d61ad59033358ca38438df22b36e8041bcffc779ff0a73fd),
  (0x38d3443381a032, 0x8c1596af43cc6bc6b19e7df1a20c01bcffc779ff0a73fd),
  (0x8c0e3cc994730646ca08520680540f81305e0240b805, 0x460ad82f0ce88d30ec2504d99b022436086b54ced5e54109ea7f5e86d289357ccf6b6026b5b19b1c22d953cd084517a8101602700c0470e90860ca4ce2046f28e4d3d5c8529147ed20868cd9c7a0830d110cee35ae3c2e2ce90d8b5b1af0725760e88dc1cc00bec2bf33747666c68c18c6f9159b74022928001bcffc779ff0a73fd),
]
private def learned39 : Array (Nat × Nat) := #[
  (0x71ed195e19243c6c0c689921c2f01780b, 0x1183068cd0bc8b64b647278e690d684952fad72df31ddbe8dbbad1d99b0ed22c36e804525000779ff0a73fd),
  (0x1c7ad968cb499f0972cc31017817, 0x23025b892a6517c3387f3420ce65da3121547278e690d691d99b0ed22c36e804525000779ff0a73fd),
  (0x1181c7c41712b40a39373065148d9412621b0620840780d01081503e04c0481d00e05c05805, 0x46061a1254be233a28c78612372df5af1c8088558625a102636621b1c6590e704b3268947ce34c38ca04358c560118d15f5a268ce2ccb5c297a2bb8da1741ca8699fd6a8f93451a7572146a0c1f81b0b0140f501fc72c870418780811ae2d8678734a80e64675d490b8df141002646388160450386ff0d0f689c9ee8283d98017d857e66e8eccd84c82f1b74022928001bcffc779ff0a73fd),
  (0x71ed18c919143c344870ce, 0x8c278e8e35ad6b96f99eee046e1846bc7751d99b09905e36e804525000379ff8a73fd),
  (0x38f8b6d19692bc32451cc891918c4c46703c06a05404807, 0x11835accf7702393c735e3c8dccb816b96fc5d2f046db1edb366cff6c69f682231103a4508003d10690434743b1cc87cab5b899e2d533b67df00893d4dd51b51d41d02186cc09ad08675d48a0db247666c6dd008a4a000ef3fe),
  (0xb611da202fa4585904d, 0x8c15b05e18151a6c7198d90),
  (0x71ee355d19336451c8d9190dc5041a82501205c05805, 0x8c0ca235ab20677a994708544a676b544110fc7404a09b2f5020279fec2831e8a0d8806c2c22c04e0ea0ae1143b147269e410d19b38f41061a25ae3c26bc1c800bec2bf33747666c68c18c6f9159b74022928001bcffc779ff0a73fd),
  (0x46071eaf0a39832361b8631412623384b03c06a0541280900e05c05805, 0x118639d689a3459347689eacbd0da4135a10ceba9141b646463a48b5e02b90a536220263b535c59d22bf33736e804525000379ff8ef3fe),
  (0x71ee255d99228e87ca29431a21b8eb1041980540480b, 0x118636450400ad533b0a0c7a893d4c1b0b0149400),
  (0x23038f882e25a32bd5a0648a398328a46ca18a50dc0f00a82505e0240b80b, 0x8c02c245bdc4821a3a1f1045aa676894214a36e00d83c106cc7a142004ff6dc0a0ba919f1d6329338811bc9d463a20c34c8742785f0d02cb0a45421468d4c81478512b932d71668ab44d186f9159b74022928001bcffc779ff0a73fd),
  (0x23038f882e256814726e60ca291b2821b0620840b40f01081503e04c0481d00e05c05805, 0x1180da57a7ab026b4219d7522817a4272f58d46d216027651c21da2c760a2bdc3220e8aee3a8a060986cf15175748310558661d7022613058750250eb019c7292edde1da45837c8acdba010454012928001bcffc779ff0a73fd),
  (0x34732451ca28c607805404817, 0x2301b4af4f5604d68433aea4504008503c11b1b802f8668a38438df22b36e8041bcffc779ff0a73fd),
  (0x23038f882e256819228e60ca291b2861b8630ce12c1681e03502a0941780900e05c05805, 0x8c0668410d1c5e095ad533b0f0be2893d4d0ec7312f8e73a83a0430d988b5e0026b4219d7526c4404506d918ed4d716748aee3b1689a345934768b1dc28af715f99b9b53351cdbbe6dd008a4a000ef3fe),
  (0x8c0e3e20b895a051cc19452361b0620840b40f01081503e04c0481d00e05c05805, 0x23056c234e112f0d8012826d127a999ef5d2f5020279ff06732805063d0f47a03206d81b0b09d415c311be88e4d3cb00d42b90a522d780410d19b38f42d71e156a3cee2ce90d8b5b0a0e0835e0e4aec1d11b8399918ef0d9e2a310558a060982261305874c0a04485d5d2094d3d064fa20c171c171730ccd5b1650522c17ec5717913f8ed26a4a4005f615f99ba3b3361cdbbe68c18cdba010454012928001bcffc779ff0a73fd),
  (0x71ee25c394628a33c1e03502a0240b80b, 0x230773896ba23f9aa4430d990e1a3a812855a268c09ad416a99d904197688334a38681120cc0c415617c75a08984c4a1d60ed22c08a802525000779ff0a73fd),
  (0xe3da32bc324878d818d1324386201505e0240b80b, 0x11832ecce0ce2393c73486b42f8dcd6b96f8bb8e346ddd68eccd8dba01149400),
  (0xe3d6cb465a48784b8c40420bc04817, 0x460a653f99de2492dc851cd0be19c67b1c86732ecb21ce2393c73486b4699b8d1d99b0ed22c36e804525000779ff0a73fd),
  (0x44571eb5da32d25786490f14531e6344c8a312e3101081505e0240b80b, 0x230197a1ae8a1f832c2318685f25b892a5f31e1848dcb7d6bc79822156189684098d9886c791af1dd47666c264178769161b74022928001bcffc779ff0a73fd),
  (0x38f68c899692bc324518a298f31a264518971880840a89f05e0240b80b, 0x460c384360867f29957a0ae8924b7044c4c408de45f3468c4e9e89e3f64186908677721d8f48865dc7fc9d1b899e2d533b1da458525000779ff0a73fd),
  (0x71ee35a33873245193a9451463104203c0680840a82f01201c0b80b, 0x8c23d0d98e84d76729d2d4c31d4be8dcb7c4925b90a1eb5ae78e2f86610e8c42393b244b1ea271b28c560118d15f12d744251f395d9a2a812855a268cafccdc769161b74022928001bcffc779ff0a73fd),
  (0x886d1d13b87472645059430780a46681505e02403817, 0x118135d0694c9ce1ab6de061174fb1405d137100a6cde1c25bce9d51b52f43693a83a0afccdcdba01149400),
  (0x110dc6b4770e8e4a319141a514a198b1464305e03c19a0541780900e05c05805, 0x23094ca0c4d6500b88dbbb304a6729c61810605ff174fb0d7771b64ead04061adc3a948674f0c4b4204f1ee8949d904610abf33736e804115004a4a000ef3fe),
  (0x1c7c4371ad1dc399228c6450f94528662c5190c2082f01e0cd0680541780900e05c05805, 0x2309ec4432ee8b203ab44345d51b51fc7ca04d6bc2530c4867771af1e135a072b54f556b96f9ff2dc46f1f082c6191d99b09905e36e804525000379ff8a73fd),
  (0x116da394528628c09805, 0x460b4204c1ba313abdd580e8ef3fe),
  (0xe3e2d2bc4006490f1b02182503e034, 0x1184bb968868c433d83f8f94b5cb7c4a672a36cf231d4be6220751d99b09905e36e804525000379ff8a73fd),
  (0x1c7b8d8b46489b98343ccb4860940f80d010809, 0x8c074abcb51a278ec34338e8ae6d910cc9d68532ad73973f99de8da9784a3e298f0c85771f68d4278d78ee9ff07847666ccc41984c82f1b74022928001bcffc779ff0a73fd),
  (0x38f5b1169552d328c4dcc1a0d13228c0a809, 0x460f3468671cbd0da621993826b4246a4ea313b21129daad33564220c81bcffc779ff0a73fd),
  (0x38f6e6874a1af6, 0x8c26768940296a821949400),
  (0xe3dc6c5a554af4a313730687d96a0d28a50c519041280d00a83803e04c04805, 0x1184ced6a777224ea52196b4312d081306e2f58fe4358707f299568c7eb7137d445a847484316b9cbb671c346d4bc25991c4a3e2b6f35b31e190cc41990883209905e2928001bcffc779ff0a73fd),
  (0x8c0e3e20b89554b40c19452361b06202102a1780f80903a01c0b805, 0x4618f931d4be622076209732bb8ff41630c8763f22cc7d03664e2041da2d85dd9d80d140c132694a62e8dcc4925b87a3cc2147342f86699e8d3b2b1a668b1ec0b0228504008687b44e4f74141ecc19c78b852f471665aa0c9ed5c93e19126f199aba32a9c06435e9458f00101aa160db8411b88103630746d8005f60da99a8e8fc51cdbbe0f9a10769161b74022928001bcffc779ff0a73fd),
  (0x38f554e1d5e1925486c8a31452ea3444c10c07a2506102118007c04805, 0x1182f4db4962af23a53bd21117464a27889acd2a76e2560ada40d6a9db21ebc22e17908cc9811293b1d210c46e5bed9c35d6bbf02808dd22d1f40e104c06024056912145f2e63a97e209730017d81320bc1bcffc779ff0a73fd),
  (0x23038f71ae2da3aaa70eaa0c92a43645189b98328a5d46889819e0f41081403e0240b805, 0x8c2fc8571d1cbe52e8a2912445a845681702b0241d210c018826832ed9b38e1a36a5e0711ac251f15b79ad98f0c85772022492dc8a3f682c08a06475a428e683451e0be19a67a34ecac6986024281806b002fb08441904c82f0409921da4581bcffc779ff0a73fd),
]
private def learned40 : Array (Nat × Nat) := #[
  (0x1181c7b8b554aa0a3137306514ba8981880f41081403e0240b805, 0x460cbb3383388e4f20d21adb732e05ae5bf174bc11b93b1ff2747f43368906605f20980c0480ace30162f66219d5b6d284145f2e63bcee1d7a70388dd3f9e8aaecd1540942ad134668b204e14bd1c5996a8327b5464f2ae49f0c89379b126d19dea433357400bec23b33636e804525000779ff0a73fd),
  (0x8b68e9a33873609fc4c0bd04203c04817, 0x118256c5c21d19ace320c34e428e699e86b14101c501e94264178379ff8a73fd),
  (0xe3d6cc5b68ce1d692bc1303105e82102803c04817, 0x8c242acf0e691868390ace2104e589f6410fc4a398a9411008542f8670ce65d96439c47278e6bc784d21ad1a66e347666c3a3f14dba01149400),
  (0x38f5aeaf11ca1f28a46c1d80f, 0x2304a098af7310085445905c5f3469066a943e2083a3f14dba01149400),
  (0x68c89dc3a7f1302f40f805, 0x8c021874b051b386b94101c501e94264178379ff8a73fd),
  (0x8c0e3e2db465a4af0c914728a46c4c0c407a0840a01f01201c0b805, 0x8c0742d9c7a0e96001aece2104e589f641cc54a088042a17c330894ced6ac830388e819e9744287ad0e8612372df5af20a0301202b38c3852f40b17b22e9cd9419718a2f9731de7627aaedc59d20017d857e66e3a3f144c82f1b74022928001bcffc779ff0a73fd),
  (0x1783640a012, 0x46009b13ce6c12954400bec0ef3fe),
  (0xaa913abb324ad4ea0c402874060012, 0x460b032b40b84f140c062108ac0b40ad22a148ca0515ec85871e2fa0245030505dc848dafa61ad59051c21400bec0df22b36e8041bcffc779ff0a73fd),
  (0x71e8811891610a1640a0c0, 0x23002e00d85f2b4e8e7e362cae6c60017d8),
  (0x71ee25102b5462bd06601421030007009, 0x4607d706476233360c8ac85a90a8d104e4656817040025056048002fb03a3f14dba01149400),
  (0xe255eabb46e649100d00d8bd06203d0284201900f, 0x23005698690d0e8b9298af541c20b8ccd8370253645bdc9487b317c71e0b17b228a4542b2d68017d81c95c06dd008a4a000ef3fe),
  (0x46071f105c5b8968caa96819228e60ca291b1301b06203d0420500f81201201c0b805, 0x8c0a9662bdcc416c5916bbd2282380c6434fc4a388042a01b218410d1d0f8822d533b44b214329339791d282c08a89e42633d2e83451e1ce1a920c34ccf48150e84f0be1a0180924b2c29150851a3532051e1448bc1455c996ab30573a71ae8dce3d6b9cab8b345577210b44d1a2c9a381806b002fb03a3f14204c91b74022928001bcffc779ff0a73fd),
  (0x44471eb48528d0, 0x460f6041a1f07fcbb9699ac2110641a20c01bcffc779ff0a73fd),
  (0x8bce3d6bb47554899692bd43e294680bd1040840a009, 0x230606b6d2f0104e507fc018c580a140c185e474b13c7ee21c879f8947),
  (0x45e71eb622d2d768eaa9132bd47287c9997f14a3404c0bd1040840a009, 0x460bfd5e474ad0ce3a278fdc43327104e508d3d0cc57a21fd0d15a3220264178379ff8a73fd),
  (0x1179c7c5a5aed1d5522657a8e4c1b2d2665fc528d0130438860bd1040840a009, 0x4603a55e57fb13c761a19c745736c5a128e7e33b041394443327315dd68d42790ec88ad73976620cc1bcffc779ff0a73fd),
  (0x38f57a8e0c9094, 0x1184321c59f918ea5e5ae5be264178379ff8a73fd),
  (0x1179c7c5a5aed1d5522657a8e4c1b2d14a3404c10e2183105e8c204205060009, 0x46191226126a2010a80602417c71e0ad224162f6400bec1b53351d1f8a6dd008a4a000ef3fe),
  (0x1c7c5a68eaa9132bd472b40c934128e60d9691b1ba3404c10e146430620bd1983081081418007c04805, 0x4611fb8866b11384416987c2f38e041950c0c8ed41808e1043473f1fec2001288a6c6a1d0786da0f6031084ffc4b056915147229174fad0f88237133c5aa676005f61088320d10602928001bcffc779ff0a73fd),
  (0x23037255489d5ea24324da4ea0c402830009017, 0x230c851ce1ab57265aacc15e2e9bf38b37d),
  (0x23038f8b4d1d552bd5a0649a0947306da59691b1ba3404c10e146750860c417a3304a0c20420506001f0240240b805, 0x11801200621505691210126a28be48985fc13706c44722c209ca0c580a140c146e21be8964551bc898017d836a66a3a3f14688301b74022928001bcffc779ff0a73fd),
  (0x221a276b251db498d3a82f407817, 0x8c205c8210fce70d5b6f0fb1712a5174fb0a060a20d2716e21beafccdc688301b74022928001bcffc779ff0a73fd),
  (0x46071f105c5b89554b40c91473065148d8980d83101e8290420500f81201201c0b805, 0x1183d08fe8689f87295a25dc20b38a219ec1af1e15ae5be8dbdccff7b8a1f1045aa676896460c54a09164191008540301202b4890388e8145f2f104b984f55dabb9171949a02492dc50400b572e82196b00b0228281e08bb9093a421916cf78851cd068a3c1b5f4c3637006b56433f2826ce1cd1643a05f0cd0cebae67a34ecac6986024294708768b21c0601ac00bec35b33847666c3a3f146883009905e0813243b48b06f9159b74022928001bcffc779ff0a73fd),
  (0x5b0dcd1db4747064cd9147306bd01e814, 0x8c1ad05f3ec02c38d19f0f046a14028bdb5b99ce116bc58ba7d633358d9f9414590e81a20c01bcffc779ff0a73fd),
  (0x1baad846a6c8c1af40b613483005, 0x8c02380c17848a6c3178ad82f9f605bb6791a85006f3ff),
  (0x38d5b0e251da26574a50d11934406ca28b693da3403610c0b60f48401f09a03c83005, 0x11863108a6c513ee0b),
  (0x1c6ad87128ed132385a0ae94a1a23268d5101b228e7c4c1c516d22906806c5e84302d83d028588840c003e03c83005, 0x1181afcad4c4a2ed8c19036d0a4284cf87991411c0502288d3ec15e7d495c749060b5a5f10906d210ab2fbf0ad25e7ae471b585845d39c6e723612826c4f48808042a002fb03a3f14688301b74022928001bcffc779ff0a73fd),
  (0xe351d9a2364634ea0cc02842007009, 0x4616af0647623335b08a6c399ea7e104e462001282b0240017d8),
  (0x5b08ed1a0d0, 0x1183d68cf944970f83),
  (0x38d5b0e251da26470b415d29434464d1aa2036451cf89838a2da4520d00d8bd08603d028588840c003e03c83005, 0x230c8e85871a),
  (0x38d476688c99b214a340ea03d21002483005, 0x1186384191d883011c199ad8452ef4cf7ad916f6d),
  (0x88ae3dc6ad87128ed132385a0ae94a1a23268d4d91473e260db4a1f2362906806c2180f4108142c44206001f01e02483005, 0x2301d2af392089e3f687c4116a99d949400),
]
private def learned41 : Array (Nat × Nat) := #[
  (0x46071f105c5b89554aa1681b45287c4c19452ea46c360c404207c04805, 0x1183618be49591411c0ac8420c17206d7d30d6ac8199abe51c21512c9104a09b13d220161c6851c90a3391f100854036478652671a108a0581147484305f34698afe18867308e4d3c3451f1601a819e974ae4294821a33671e820c344b5c784853ce10849c56a3ce874775c59d21b16b635e0e4aec1d11b8399372ca32323251640c9a7980100df12d72a0e9c143678a8c4b3e04cdd804e4002e0c50140f70341f00100040c0358017d857e66e8eccd8da99a8e8fc53460c629417c204c903c3321da45837c8acdba010454012928001bcffc779ff0a73fd),
  (0x227448ae8c99b228eda4ea03d0283001980f, 0x1181778e70d5914d8602830a161c680511d97c92b0711f428bdb42b210916bc28ba6fc36be990f9393710df28e10a3441801f3420df22b36e8041bcffc779ff0a73fd),
  (0x71ab622db894768991c2ba528688c9a2036451e28b693da1b83610c0b60508401f09a03c04906, 0x4603db16718c0c8ec49f705914d8a),
  (0xe356c2d0574689101b228e634f60ce0281a0840c001e02483004, 0x11806d8140d68c86c10a10200107580807097ad8e105b0e67c3cd1a7d815c749228762af3ea4be7d3ab2fb6066d5e369085377dd05692f1a20c01bcffc779ff0a73fd),
  (0x71ab622db894768991c2ba528688c9a2036451e28b693da2903706c2182080a10803e03c04906, 0x46009b09724a27a4402c38d0017d8),
  (0x46071ee25681b452864cc19452361b8360c407a0840a03303e0bc04804, 0x23029c0100e022deda162f6451c939eb9268b268ed16469791d2c4f1fb43e208dc4cf16a99da25924100854036478d08450666b117cd1a748e84c57f0c4339847269eae4294652670cc5cf20868c419aa1b38f42d71e1214f38874775c59d21b16b64460d85149bcd78392bb07446e0e64dcb295f99ba3b3361d1f8a68c18c6f9159b74022928001bcffc779ff0a73fd),
  (0x71eb5d1ca2031a2601e813, 0x8c0d524194e10e861116f7331de6c264178379ff8a73fd),
  (0x8c0e3d6ba3b472b41101473065144c05a07a05019804, 0x1181f7c190c20cc5d3028334d14d15c5996abaf3b57264063c308cf87723509e438d52419a345f2a4082728317252010750080700e8fc51a20c02641781f3421b74022928001bcffc779ff0a73fd),
  (0x8c0e3d6c3735ae8ed1cad0324880a39832525148d8981880f43501406603c04804, 0x8c0786142004906930a18d322b2162010a88b20b8be68d20cd528bdc590e84f3730a0469f600e23104139417cf930ad22aaebe5cc57ca136f921457b21664a8da99a8e8fc536e804525000379ff8ef3fe),
  (0x8c0e3d6c3735aeaa9132d03248809b9832525148d8981880f43501406603c04804, 0x1184e39687a2b425bb3f8b86251f14190c236d2f00083a9174fac2c5ecc5869902833428be4c5f209b4534588664e5f3ec15d79d8388d671665a7fc9d11a93a98f2765724f833bd48a2c95a372df47269e68c18c1f3421b74022928001bcffc779ff0a73fd),
  (0x38f71ad1cc9137306878a289404230404807, 0x8c0f7a1ee3f0190c210a39a8b0d320506699e8d3b2b1a607cd081bcffc779ff0a73fd),
  (0xe3dc6ad970eaf0c914626e60d0f145130258620bd07a2501081402603c04807, 0x1180610193e701590550250ab44d1a2c9a3b4592d17ca6833bd481f3421b74022928001bcffc779ff0a73fd),
  (0x38f5b2d19c3abc1a0260620bd1420840a1a806603c04807, 0x4607d8198bac0c8610cf7ae01590547278eb44d1a2c9a383e6842928001bcffc779ff0a73fd),
  (0x1181c7aaa44cb40c91373064a4a29752362606203d0d40840a03305e03c04804, 0x8c202a7e1ca5689770825488867b02fe4b4a02ac4590e868b25e3394d4a2c9721c6a920cd46571d21177c097053a0083a8040381c297a058bd9174e6c2516f55d8640924bd5065c428be584f55d1ff2dc31de726bc785198869a66e37167e4ae4c911b9a02d792c43e208dc4cf16a99da3b3361d1f8a3441804c82f1b74022928001bcffc779ff0a73fd),
  (0x46071adc8c928332260c8da7f2e405060013, 0x2302ae1ce1ab6ce1ae86c1200a0ca45d3ec70a5e8409d104d1aac412e65065c46b3db15d8642b90a5362202afccdc4c82f1b74022928001bcffc779ff0a73fd),
  (0x46071edc9552273248d4a39832363744c0db1880f41081418003c04804, 0x8c0e6c278a105d2ab0498d127dc4074e35ca080a2cb0c757265aaece91c5c98a80f4a31de6c9f1cb0c53940825482e0a765e849c0807004e5e50b17b22820045148a8503c10ac8423a3f144c82f1b74022928001bcffc779ff0a73fd),
  (0xaa913abb3243382d0d90280400b004, 0x460284090564279f605d2ab032184282024010750be38f0100e007cd081bcffc779ff0a73fd),
  (0x23038c55489cc90dd19c3106c8140120400b004, 0x8c1c3a4f8f70ae0ee0b22130083080c9f582b48a8523281457b21664cd5c996ab305707cd081bcffc779ff0a73fd),
  (0x71adc8c90a4, 0x46137d4460d8aebe5c9b7c91b533536e804525000379ff8a73fd),
  (0x23038f55489cc923528e60ca291b1ba2606d8c407a3641081406603c04804, 0x8c2190aeaaecc73e289e7d80643080107502c5ec8a39357172680386180a0cc0bf932129a7a331745b886f8e6ddf1a20c02641781f3421b74022928001bcffc779ff0a73fd),
  (0x1c6b7257a4dc1a033, 0x11816e44a3e2a2337d31e190264178379ff8a73fd),
  (0x71a89dc3a393244dd069451a22606203d02830419804, 0x1184a65b7350a807ce8ba7d82516fa2097318ef3b57726e0c86110629b0041d40201c0162f6451c9ab70694028330afccdc1f3421b74022928001bcffc779ff0a73fd),
  (0x1181c7aaa550b40c91373064a4a29752362606203d0d40840a03305e03c04804, 0x1182f645148a8580e00ac8420414d05fc9c3852f471665aa0c9ed5c93e0cef5228b26c8cc984fe7a2a372df5a26eab5cf546d7d30d8dc01ad59082c61d6a9db14708544b2608eccd86f9159b74022928001bcffc779ff0a73fd),
  (0x71aaf5a218328a5f819809, 0x1181f144a2db83386617cd33164e36207dc34534531e190ae42944c82f0ed22c2928001bcffc779ff0a73fd),
  (0x1181c62aa44eaf51219228eda4ea0c41b20506003302402408004, 0x8c32680564586d7d30cc5d16e21be51c214688300df22b36e8041bcffc779ff0a73fd),
  (0x1c7ad728e87c8da312be20c19809, 0x4607d706476233173c8a6c61066a943e2083a3f14dba01149400),
  (0x1181c7b89554aa1681b452860c949452ea46c360c40d40840a03303e0bc04804, 0x8c03300564d06d7d30bf93b198ba251c2151299dad593c3a4b4cd9c298a293e2cb0a41ad5a88bc145aa7dcab932d5660af16cfe1c5c9d21d09e469f60b5ce5da183722306c2f9f26aebe5d1b7cb136f921457b203835cae3a38587180206be0200ecad02e08004a0ac0900364e4c8c94134f3012d72a0e9c143678a8c4b3e04cdd8005f60da99ab310661da45837c8acdba010454012928001bcffc779ff0a73fd),
  (0xc90d01b60f05d016, 0x2300c280a2470711cc130bbc284008a0ba907cd081bcffc779ff0a73fd),
  (0x71ee24c914759a87d489450783041980f, 0x8c03000205516478282263a3a9ea633e4f85c21d940c13175748363700e33488cc5d128e10a894ced6a3548141a020cd1a37c8acdba010454012928001bcffc779ff0a73fd),
  (0x71eaa913abb32451d6683c1800cc04804, 0x23009a048284160bfa279f60e30c00326130102a84fb8816478282263a2f424e753d4c272f28ceba9141002140f046c6e00d6ac8198ba251c2146f9159b740208a8021bcffc779ff0a73fd),
  (0x324464370a20f815804906, 0x2300b080816606cc7a01083828400988daf),
  (0x46071ee31c4aaa5a060ca291b0b40f00a83305e03c04804, 0x8c02be0263641b32a8ceba91432821b3c546274f0ca4ce2046f245af048677710434720cd5287c4116a99da259402818261519805d1b987a3cc17f27e874278515ee14527c5961488d4c814785119107457265aaece90736ef9b74022928001bcffc779ff0a73fd),
]
private def learned42 : Array (Nat × Nat) := #[
  (0x1c6abd32451ca28960781f00a809, 0x8c31dc0506106231600420e044c26623520193e2b4534531e1902641781f3420454012928001bcffc779ff0a73fd),
  (0x71eb5dc3abc32451cc8945232344988a30781f01a8151800244e817, 0x2301ed93ee2520cd522c88513d10821d8e600b1ce430d99689a345934704d684d163b8623108cc3ae044c26115004a4a000ef3fe),
  (0xe1ca38961420d019817, 0x8c034f164d1c832e7b445d367a1ac331f61403e709905e2928001bcffc779ff0a73fd),
  (0x71ee35c399228e5148c93112c0f04a07c02a30019809, 0x2301b39d4f5304d684894cec62310ad5944044c260ce5140a0ca0ceba91346aa27aaec506d918ea5f577286115004a4a000ef3fe),
  (0x886dc9c3a836d245c19817, 0x11806ace72ef45d3ec43e560afccdcdba01149400),
  (0xdcd1394528628c0a809, 0x460b4204c6d2313a957a8050ef3fe),
  (0x1c7b8d70e648d91452ea4641e0151800cc17809, 0x2303521061a72dcfef164f60d78f0a3310d5ae5bf10cbb91b93b1ff27444b290dc651c0a0ca09a3558825cccf4359b386babb0c85a21a22820048a3f6a807ce31cf8a7f1f28281e08323ad1b1a4a333574a2ca3140c1325d02c2492dc4a2db8ba3730f47988eccd8da99a8e6ddf1320bc3b48b06f9159b74022928001bcffc779ff0a73fd),
  (0x1c7b8d68ce1d692bc3245194133e28a6345186c2cc3104203c0680840aa160660bc04817, 0x11820743d0b59885f50fccd28dcb7d6bc720785b40131ec251f39393dd0041f8),
  (0x1c7b8d70e648a31450d83104203c042054848c10660bc04817, 0x460cbb3386228e4f1cd21ad0c4b425ae5be098d991b93b10cee70402a663b534fe6a90226131287580ce528b21ce096ba2315804cf069c506dc2141c834c38ca04a155d9a2ad13468b268e870d1cff93a2d533b1e032ad10668820cba2419857e66e8eccd8769161b740208a802525000779ff0a73fd),
  (0xe3d6cb4670e518c88c40786a01280a, 0x23078a86c15f188c5c0d9920ce65d896ba247278ea04a14779ff0a73fd),
  (0xe3d13284324518c89451463101e0151820940480a, 0x2305cf1fd0d112de7ebd0da5689773572e804d68510cf622d9ef0c462c8b0d32d16531c297a45f3d734cdc6b5cb7d1b93b1ff2746b66708eccd84c82f1b74022928001bcffc779ff0a73fd),
  (0x38f886e35552bc508648a314514633c1e03502a30404816, 0x2305d10966495025320d857dc297a36e6a146e5be1b3c562f9ee45d3ec5ae7aa3118aa1334ab7069441630eb54ed912ca680815231da9a308e45061d7822613128758079d355f99ba3b3360813243b48b0dba010454012928001bcffc779ff0a73fd),
  (0x110dc6a27508518a294318e0d060833, 0x461285500f9cd13ab44a2db36418116c2eae14bd0040aa45f3dc8ba7d80898aa1334ab7069438cd22afccdc769161b740208a802525000779ff0a73fd),
  (0xe3dc6c41712aa9133875a06d0c914632260d0f1452362841a0c10660bc04807, 0x46192d68a50a079dfd403e70c38c1128b7a2492f62f9eb9a66e35ae5be8dc9d89a92b23b33636a66a6dd008a4a000ef3fe),
  (0x34728a50c638b9, 0x8c02a80205dc11316045401),
  (0xe3d6cc41712d19552d036860ca291b18e2f05c809, 0x2300aa008179044c5c66b068ce65d8c38c147278f17cf5cd21ad1a66e347666c6dd00822a00949400),
  (0x88ab5d1ca1e3160843d807, 0x8c03923c07a50a2fa90acf2),
  (0x1c7b8d882b5d5522670eaf1681b4400648a318343c514c791b28631c5e0a10684f46083305e02403816, 0x1180724780dda1468a15041421862c3d40e98995303cefe30e3062f9a6bfa62d044c36233a291b96fad79528865dcb44d19a2ca8a1a67f1fccd82d92d83c2d9894d4d1254be241af0c7ca83873611cdbbea54194769161b74022928001bcffc779ff0a73fd),
  (0x38f71ae2d5e1b43245188d8cf0d80f00a8c10660bc04816, 0x46062d7f679a08986c4a6a6abd1b0119d1463c308ce34e2372df47269e851b950d822ad73d78be5e8e165510e3549ff2745aa67689653c5d1ba140e9f18968463457d678560261cf4e4f747b9ee4020fc03394e274d1c419a355434b943183301a5d0fcf755c9722832e38825cc27aaec506d92bf33747666c68c18c4c82f1b74022928001bcffc779ff0a73fd),
  (0x68e640a286c06805419816, 0x230ca8940e9f1896822d96d8130e78947c50083f03b48b0779ff0a73fd),
  (0xe3dc6b8b54c6d14a19228c49c8d8cf0d80f00a8c10660bc04816, 0x46172c8ba7d6891a51b89bea22644684c8cbd0da41b0af826b4a0d9e2ab5ce5c6231600815246da964d3500113098943ac0672ad161a64a18c198186e54e67d0fcd084b5ccaa9832338d3ad14d14c78643873648be74aaf4d495dcaa9b53357ce0cecc41994a8329a30631320bc3b48b0dba010454012928001bcffc779ff0a73fd),
  (0x71ee34da1483246c8a312924e5d48d91919e1b01e0150660bc04816, 0x2301aaabb3a3134328e16524a13478bf9575265f6a94265c49edabf33736e804525000379ff8ef3fe),
  (0xe3d5ea39324518a28db19e1b00a8c01660cc04816, 0x2300aa00818038cbfa0898ad6475493e8291896848949d95493f0b218f04c39e282004c73e28041f80a07820c8eb44a2db8ed22c36e804115004779ff0a73fd),
  (0x1c7a2757a518a294318e0d060833, 0x46127e31cf8aaa3aa44a2db2c818016c2ea020550113151c66911da458115004779ff0a73fd),
  (0x1185c79431782e50a00b, 0x8c1844b4cf49040be3fa178),
  (0x1c7b8c57a8e4c914628a1b01a0151820cc04816, 0x4613d25a6372fe98b5053188221540132b6851b95091ae8b65b68be65a251f155c99018f27646a4eab54ced12cad0ba374281d3e312d09678560261cf141002601ee1393dd1ee7b90083f0141ecc769160454012928001bcffc779ff0a73fd),
  (0x38f718b5d5520028c5146386c18809404806, 0x118333105318ad33d2428dcb17ccb55c93e180d2a2f440e140f00506dc2d13467f4c5ad118b0a4a000ef3fe),
  (0x71ee311323928c5144b06c1880f06082501e0240300a, 0x118192cfe6a92146e55a275517ccb55c93e03615f3011921b3c5462cae838411550d2e25ae65c49f118f2763fe4e8b54cedf38338ed22c2928001bcffc779ff0a73fd),
  (0x38f718af51c99228c5146d8cf0d80f00a8b306603c04816, 0x2301b39d4f0704d684a03560506d72ca6ac70a7045eb7622f996ab9295444c8825ae64c05c603615f31e52e1b3c556934f8c462a84cd2a739a49058c3a2595e0102a44d3500611c880418441875e08984c4a1d601e74d0672b82fe564da99a84099207cd083b48b0dba010454012928001bcffc779ff0a73fd),
  (0x2881b004816, 0x118081c020c20503c0064f705eb4a8506d698118326e0d66d4cd41f3421b74022928001bcffc779ff0a73fd),
  (0xe3cda1483246c8a312928a49cba91b23236c6786c0780545983305e03c04816, 0x4612e046f2bedccfcd5d972b8b958),
  (0x38e5aaaf4a314518e0d404816, 0x2301e00a0dbe0a040ee14d34bd66545f3f446a64eb5cd02219a5a36d4b5a25da63c9f94193d9ff0777f4c5aaa18ad053190c239100830808984c4a1d601e74d0813240f9a10769160454012928001bcffc779ff0a73fd),
]
private def learned43 : Array (Nat × Nat) := #[
  (0xaf51c2a002a4f4038f2, 0x8c103462311c3d1051021d915037639b77cdba01149400),
  (0x71cb555e9463e260ca28c702a4f48482506601c15016, 0x23040d07a18b310bf0219a2d4c0e50f196331a2aea79a043c2d9a373408be6602406cd6b992acf27d31e4fce24d051a84eaa862b414c643f98dca4a0006f3ff),
  (0x2bd320514c79430d80d00a93d0480cc0b00b, 0x1184129c49a0b3a17f53dd18aa05d87f336459347118c362d96d9a2cab0947c51da458525000779ff0a73fd),
  (0x15ea38324518f894528631c6786c0680549e8c10480cc0b00b, 0x230a8eb866a26da5e117cfc22e9ed1fc7ca710d2f0fbaad478628945bf5524fc63e59614970b732e03fe5b863455d1d99b09905e36e804525000379ff8a73fd),
  (0xe396aabd472648a319128a31c6080b, 0x1184a0da27573572e86f830516cfa62f9fa4426a05a8d26929a596b861a0b0c144a4ecaa49f9ad99c09905e36e804525000379ff8a73fd),
  (0x38e5aaaf4c914628a31c6786c02a4f4848c106602415016, 0x4613255ae6808d49d5540bb22417516cb6c251f14c7cb3a379660102a808e590c03dc1ee7b90083f00ce588a074f8ed22c08a802525000779ff0a73fd),
  (0xc80c60d80d00a816, 0x1182d04130e78947c50083f03b48b0779ff0a73fd),
  (0x38e28c640c194518c1b01e0151820e404816, 0x1184ca9b99c345d38c710d2f0f9a61b66aa2a93403f8c98b5cc9568976a352753fe4e8891a4d6a9bba2264454cc8a8db52c9a6a00943ac0672d225ae64da99a8ed22c36e804525000779ff0a73fd),
  (0x1c72d547264949146322a44a28c1, 0x8c253ad5cba1c335145b3e98be7e9109a816a349ad70c34161828949d9ad99c09905e36e804525000379ff8a73fd),
  (0x71d101c52d5324a48a31ff322a44a28c1, 0x8c253ce19a89b697845f3f08ba7b50a4b85b99701ff2dc46f2d68eccd8dba01149400),
  (0xe396aabd324518a28cf0d80f00a8c106602415016, 0x2305a10261cf1410020107e0283d98323b05232d87f2e79c434bc3e69812cc94a3c3155493f18f96a06c2be020548c05c60226240d9e2a3165a09d34710668d1320bc1bcffc779ff0a73fd),
  (0x71c648a31451b633c360151800cc04816, 0x2307522d53771896848949d9118360261cf46c6a84d8d4c5040098e7c50083f0268650281e08323ad128b6e6d4cd4769161b74022928001bcffc779ff0a73fd),
  (0x38e71aaa8a31fe3221b01a033, 0x4606e48be6606996f56793e8947ca3dcf72afccdcdba01149400),
  (0x71ce35551463fc644d814513228c3605202a0cc04816, 0x23065e99c62e57a79a699b922f9982cf27d3dda667a0821fd3168c239100830808984c0f3a683396f189684098d988676fabf3370813240f9a10dba010454012928001bcffc779ff0a73fd),
  (0x1185c6a7528a31cd4025, 0x4611b057a79a6718b9fd31686f3ff),
  (0x6d0a4192364518939752364646d8cf0780546583301e02415016, 0x460c1c57a79a6685e5fd0bc0081540472e2699b90d21ae0ba3748be660503a7d6793e8c59694e4f747b9ee45b2db0323ac129a9a63e5c04b5cf1fd27f5a25daaa1a5c281e01ff2dc35cd50e24f6c506d923755a7165caaee5b4833468bf96e5a66aee36584a1cb0126d27160b8c0b0e98352d72bf3374220c83b48b0dba010454012928001bcffc779ff0a73fd),
  (0xe391c1463207c4a08bc03c0bc05805, 0x46035c7166a717ccc15e0bd9a417959e4fa66b0655409d0b64b6114ae02c12d4c68ab892a5e57e66e68c18c769161b74022928001bcffc779ff0a73fd),
  (0x8c2e391c946306b34a294321e31c4b8c502a0bc0480b, 0x11830e0fe53421b0496da699174ca91a93ab7133c449946febac9b99b18924b6394706408df2191c3b86eda16c2ecb23aa54f80724eca851e32caa574d4a8328ed22c2928001bcffc779ff0a73fd),
  (0x38e28c640a28c712e0d00a89f06404c04816, 0x2300ef37ced949d950a3c2a95493eacf33070e6cd17e5d11bcb993eca0184b0a0b02280406a81c0f75964401a1ed0020fc00211661cb647b96c0c02d786ad1f1746e8503a7c8674f0017d852a0ca1bcffc779ff0a73fd),
  (0x71c518c81450780d00a83202602415016, 0x460b8a0d72d21b3c5462cba89c6ad1203662516f0779ff0a73fd),
  (0xc619a1601c016, 0x4606220442a40b0228040af8688c70d9e2a005f60779ff0a73fd),
  (0x2d5472518c894518e3140a809, 0x8c0706b23b1ce5651a0b0c144a4ec264178379ff8a73fd),
  (0x375556800a319128a50c638c506805404807, 0x1184a10fe3e536d2f01298626b40e9a275745d3da2046f8df077a1f65629f00e49d9508eccd8dba01149400),
  (0xe38c91463e2514a18c718a0f01a01506404c1780900e0a80b005, 0x8c14daa03139c29a6ab30587f603cfc0df8816188924bd2b81e06b40f4d33721a435c7165cb17ccc04a2e02bb27e59e4fa7f49fd54cbcad12ed6e65c07fcb711bcbc18f9765a66aeafccdd088321b74022928001bcffc779ff0a73fd),
  (0x71e8e1681b4324518c898328a99c8d94318e5048b8cf21a3142903404005404807, 0x1184d99c3c6043f3428be7aeaa65e5b99702d72df3fe5b88eccd94a8329b74022928001bcffc779ff0a73fd),
  (0xe3d681b4324518c898328a99c8d94318e5048b8cf21a3142903404005404807, 0x2309b33878c08bea4f0fcd0954754ac83833959468949d91bcbda950652928001bcffc779ff0a73fd),
  (0x1181c7c41554b40da18328a46c62809, 0x230c60b8736652a0ca1bcffc779ff0a73fd),
  (0x8c2e2d1394528631c4b8c502a0bc0480b, 0x460a6d70a6c0a031054f828424ecd12496c408dee0d1c28b617543600872b28d058c3a110641da4581bcffc779ff0a73fd),
  (0x1c7aaa5a06d0c194523650c6389718a2f00a81305e02405805, 0x460a6d5018a2e14d356482ebfb01e7e06fc40b0e0fe5328924b616f2b67283c5091aea1b0455aa6768965f9689d545f97d87e684e24d05f38338ed22c2928001bcffc779ff0a73fd),
  (0xda19228c5153391b18e45c6783c19a0d00a83202602415016, 0x4610596f83bcb23aa5276542a997f128b7863e5f16785638d97a21593e4fb280612c081e38c0581140203540e07b8687b40083f0008458f72d80505ac300b5e1ab47c5d1ba140e9f002fb01bcffc779ff0a73fd),
  (0x1132372887bca1026, 0x11821983180297f18d),
  (0x1185c7ad2572830ba88b, 0x2303712024695a63747ec5b40c0358017d80813241bcffc779ff0a73fd),
]
private def learned44 : Array (Nat × Nat) := #[
  (0x8c2e3e202d25764d1653e04144cc929041160800a809, 0x8c0eaa183140bf8b72709ad3947047e91a5c17e1a026e24ddf5ab4c0a54f625aa714d0bc8a80601ac00bec0a505f0813241bcffc779ff0a73fd),
  (0x46171ef989c18228849df020a2844cc9286d0500980a809, 0x8c135ae0cc613861fa20e6d0c0eaa18a1994f82797f14a7125a8a9bf6a1fcc1ab924b03c71ee2cf70811bd88ac7a11136309bf450d7e593381244659eb54ee512cc09ec9a646a488b3ccc56482e2d13aa5ae7ae1791500c0358017d857e66e8eccd8da99abe70671d60c429417c204c91b74022928001bcffc779ff0a73fd),
  (0x23038f7146d09c18252049d9528e4144cc47828, 0x4604694043827ec5b8541a5ad0ff12fd64a190d38444d89f8fca0c5cdc49c25c99741ad30294465a0ae492d5298daa72d46e27c8e2cf6c0c0358017d857e66e6d4cd4204c91b74022928001bcffc779ff0a73fd),
  (0x1c79b47cc6489c18252051093be0654a39051422664944786d0500980a809, 0x8c30a70fcd09537ecaa983271330ae1cd9a2fcc22950652928001bcffc779ff0a73fd),
  (0x46071c6094814424e78d47028, 0x23059297f1220c5cdc8d49195298dc293f0713064aa46716b9fa2cd2c370e6cc8eccd94a8329b74022928001bcffc779ff0a73fd),
  (0x44070cb454223430049d47026, 0x8c263adaa69e2e9601ece78549cdcdccbcc3143323499f0bc8a80601ac00bec0a505f0813241bcffc779ff0a73fd),
  (0x16cc4070c8e568a843e06094828026849cbaa8e2844cc14026, 0x23092845d39d6d62fcdcc914f659323513b0c5ffe5fe621117e7a3310c5aa7aa8eccd9f38339b74022928001bcffc779ff0a73fd),
  (0xe3a20386472b45421f0304a414013424e5d5f028e2844cd0405a05009810032, 0x46117d2fceaad549343062fc5b3e944262510bef96a7e79eabf14462748ccaf96bcc496e5e26a62f6d6cce0dba01149400),
  (0x4447108dcc129026860547133, 0x8c27d316c9356a7e7b551d0446276d6cce0dba01149400),
  (0x230b8e880e1969a395a2a10c129026849cbabe051c5089988f4101681408b04c080190ab, 0x2304d296caaf3d9cf116cbd519cc40628666a93445fe62d1a922b733636a639ce18712219d628646d875d389fe628f785505e4540300d6005f614a8328a505f0813241bcffc779ff0a73fd),
  (0x46171cb4d1caa9508609481272eaf814714226623d0406d17a2102d02804c05419009, 0x8c08daa187113f8beb871d02fceaad549343062fc5b3e944262510bfcd6a7e79f8c074462727bc93967cc60a81d70083c4078e3c4563d0889b1709ff64cba0d3e7e943efda0300d6005f61ad99c1b53351d60c410b150204c91b74022928001bcffc779ff0a73fd),
  (0x8c2e3955ad3472a10c9138304a40939757c0a38a113311e820368bd108168140260a405419009, 0x1182940342573832d9058128fe3a18b640993313a3d188c8ccaf9679272d72d33dd86e8d203d3962021b03f2f588a408de94f82793a6e04466e2b54dd5c496a2a798d572496e2ce955daad0017d87ce0ce1bcffc779ff0a73fd),
  (0x882aad5d9817c04cc458ab, 0x23023093314a27437ea9bf680c0358017d80813241bcffc779ff0a73fd),
  (0x8c2e3955ad35086489c182520638939757c0a38a113311e820368bd108168140260a405419009, 0x8c0388a191b5c38e8a7f17e6d64a1174f6a1fcc7b84ffb5724969f3f99c59d29ecb26576c6c2a0d2c317ffacf24e0c869e5fa67c444dd9ef1573157fedccb811a96ea3798e0bc8a80601ac00bec23b3367ce0ce29417c204c91b74022928001bcffc779ff0a73fd),
  (0x368520c91b228c49c8d93324a3748c8db19e2102d03c19a1600a8cb02603c04816, 0x4616360c5ffeb3c9395d80a17e99f3de2ae62affd1a96ea3754e55332117e61d031f3ad12ed5a66aee36619f27d5a82f1b51dd9e7fbc64c68000243f87bc6f0ca0ddd461bb2083752806e82c9cc4281e008cb2c175a3e1b2e30506d686b9603023064dc1aca1cc002636518b2ee4517741b2968323aa0632e4990624f00c41721870503061791500c0358017d836a66a844190758310a505f0813240f9a101e1991b74022928001bcffc779ff0a73fd),
  (0x38e5aaaa9689922885d4a1028, 0x1183ffcbf4cf862b2646a5ba7b46791baa705e4540300d6005f605282f84099236e8041bcffc779ff0a73fd),
  (0x46171caad69a843244e0c129024e5d5f028e2844cd0406d17a2102d0280a405407809, 0x230cc818d0000487f0232cb0182d70eb06236e8041bcffc779ff0a73fd),
  (0x46171cb5569ad15086489c182520510939757c0a38a113313243d040bd1081681405202a0e007809, 0x1184b51c41ac2a6f332730464d3500021038943ac2f5a540c9ee435cc9aa99923de1546d4cd4769161b74022928001bcffc779ff0a73fd),
  (0x1185c72d5324608939752844cc4c86f18e2102d02802a0e007809, 0x23096a38835854de664e608c9a6a00042071287585eb4a8193dc06b99355276a894628f79272cf9945a25da140f00865af282f1b51dd9e7fbc65031f38a0dad35e302f78de1461bb208440164e604dbc60a174f8bac131712a46d4cd4769161b74022928001bcffc779ff0a73fd),
  (0x230b8e5aa648c11272662102d03c02a03c04817, 0x118081c281e000415e14289e020558a18c6a2432c5aa6ee2d0c20820d097eb2544616e08054d053191066380c4c284d3500113098943ac2f5a548d34b0193dc06ad1f219d3a2e8dd0a0cca972b2004c6ca313c541b31f096b990d971863c8b8da99a8a505f1320bc3b48b0dba010454012928001bcffc779ff0a73fd),
  (0x4615b26493a94518e0d404817, 0x8c02a6085124113098943ac1da458115004779ff0a73fd),
  (0x4614706493a94551c634638bc350a2012807, 0x11805ac3d40d07e66b311856aecb95c5cb8808156),
  (0x230ad9712ff11c1925049d4a298f540a38c68c71780bc03817, 0x11846c0ce0ce2bd3cd3486b8e2cb955d74608c61a047330698715430e20f019515031c2f92dc49536b8534d57e66e8eccd8769161b74022928001bcffc779ff0a73fd),
  (0x11856cb894706493a94531ea38a198d18e25c5e01505e02403817, 0x8c186263a978811bf0924b77e203c2f866dfdccca80c2753e0186b40e11d99b0ed22c36e804525000779ff0a73fd),
  (0x8c2b65c4aaa470648a327528a63ca198d18e25c5e01505e02403817, 0x8c25cae2c0f55d93f1acc3131d4bc408df84925b3f103516ccf8a366695f99b8ed22c36e804525000779ff0a73fd),
  (0x118555386324518c889702a0bc04807, 0x1184161596273f037e5014da40b0c44925e95c1dd35a07a699b90d21ae38b2e55764fcafccdcdba01149400),
  (0x8c2e396cb8b5548e16819228c7f8a294331a31c360bc02a0bc04817, 0x2308d819c19c57a798690d71c5972abae8c118c340898d14c0e529e3301e032a3f06585f25b892a5e31f338a3c735c29b0b8799b61cf760107e04a3e503399731a2ae9cb4e8f792738332f57e66ea54194769161b74022928001bcffc779ff0a73fd),
  (0x230b8e5aaaa8c9146306514a186c1782101e02802a03c04817, 0x1180558040af0226130084100d98f8193dc9e8d330d91947bc2ad67cceaa0efe058114433a78343da8c4b420a07800e1044c55ff8a0db112d73c8dcd00fe93fad73255a25da8d49d4ff93a2253b5712682005f60769160454012928001bcffc779ff0a73fd),
  (0x8c3101c42ab470648a32a328a50c878c719a2501a01505e02403817, 0x8c09b29486b14894f37f0d33f8f94253394851cc81e77f6da5e030e5e62e9ed1aeee131d4bc27aae9b99702d72df3fe5b88eccd84c82f1b74022928001bcffc779ff0a73fd),
  (0x8c2e216aa39324518c894518e33417817, 0x8c09b29486b14894eb7f0cb6ae5d116cfa621764ad4ea44161828949d9ad99c09905e36e804525000379ff8a73fd),
  (0x8c2e396a99228c60ca29431b633c360bc1080f0140cd02a03c04817, 0x2301c3a4ed44865d64a9ce31fd9a636ca683f99de873bca2e9952352756e267842841d1275201c58100422cb54ddc61cba0305b7445a82251f14c7cd037336346f33e020551c376d43eeab044c56433a789a5298c4b4212496e728e0c504008041f8058114b24090281e08323ad5963701a28f1508cc28d00d17c332a3c658602422a999e0300d6005f60da99aa950650813243b48b0dba010454012928001bcffc779ff0a73fd),
  (0x71cdd22014626e60ca1a5a12e7301e094, 0x460a686da7187f3d1a2e9952d12ed46a4ea7fc9d112804ad537754de6488b5044b5ca0a73fd),
]
private def learned45 : Array (Nat × Nat) := #[
  (0x1185c72d55568e4c9146306514a1bac4b433c1e0cd02a0bc04817, 0x8c09b29486b14894eb7f0cb6ae5d116cfa6218162d50094120068949d8c73e28959a26e66c6728e0c9a529b870345920482492dc191d6c3f01851a01a2f8665ad99c1b533552a0ca264178769161b74022928001bcffc779ff0a73fd),
  (0x230b8e5aa8e4c9146306514a1bac4b433c1e0cd02a0bc04817, 0x230992a352755ae680894ed554cd1949400),
  (0x11855519228c6444c90e, 0x11847a5c59729aeedf5764fcafccdcdba01149400),
  (0x461554b4d1c19228c9d4a298d21c0f017817, 0x2308d819c19c57a79a690d71c5972abaefa540d54fe866c833468be4b71254bc63e6944b5cf1fd27f712682afccdc769161b74022928001bcffc779ff0a73fd),
  (0x230b8e5aa648a318328a50c6d8cf1080f06685802a03c04817, 0x4601ac4a49b2dfc34d4894f1fc7ca129862db4bc0c752f45d3da2046f8e1c0d04925b8323ad87e030a7c039468068be19955334c6b40dd6897698abff6e65c0b5cb7cff96e2379a40581141a231d395c706cf157546d4960da0861b30c436504f3421ab47c5d1ba0017d847666c264178769161b74022928001bcffc779ff0a73fd),
  (0x230b8e5aa648a312726636c678840b40f06685802a03c04817, 0x8c334c62affd1b9a02d73255a25da8d4274ff83b82c08a55033282867c34463a72b8e17c6e6433a80368008bac1328334e50c60cc0ccb0017d836e804525000379ff8a73fd),
  (0x8c0e396cb895546d14a14628a49c8d809, 0x230c4a172e6a3030dc8cca015297e2a733e87e684e24d0422a00949400),
  (0x46071cb65c49b4528648d914628a49c8d8dd1a236c678cd02a32c04817, 0x2306a224e386128f8a4d294dbe81898f0c312496ea330a51b97092080e058114a9ce1d5298dc293f00a07820c8eb45d1b9868a3c712fca2f8664602422a99a90300d6005f611d99b1b53351320bc102648769161b74022928001bcffc779ff0a73fd),
  (0x1c71b43246c8a31272364cc6e8d11b633c4205a0783342c01519603c04817, 0x460aac2d94890a4fc03451db89832170888aa46711988628d9873c16425cac80131b2a8e1a0302306313a845f3479439aa526122b5cfd166961b873668bf350b4cd5d1d99b2950654220c837c8acdba010454012928001bcffc779ff0a73fd),
  (0x8c0e3dc53893684e0c11b052049c998280a405407809, 0x1186615941bba083755188882eb47c5c51d88ce800d5a4e1a290c99c0992709743a3da88cdc9539c3aa120d54a636b54f88da99a9b74022928001bcffc779ff0a73fd),
  (0x46071ee24da29428849c8d93302a03c04817, 0x46186e54a5f8a9ccfa1f9a12a9832713358140f00506d682636551c34060460cd78c093706b189d422f9a3cda99a9b74022928001bcffc779ff0a73fd),
  (0x23038f712aa8da2943246c8a314524e46c8c88407805404817, 0x46194b20cd1a2fe524161d3030116007246070e34f769a01f8d50d5a40e2ccb461c60ab927c59f12a5cc271c297a18186e5064f6a94bf15399f43f3427126820601ac00bec0409922928001bcffc779ff0a73fd),
  (0x8c0e3cda1923645189391b2664646d8cf1080f06681502603c04817, 0x2305a10260dc189d90bd40a80108b2d3294060bbc83135ce70d4a0b09d412006b2c2610f954a2533b46a642ae4cb4504009807b8228fda1ab47ca060982c08a24d486a94c6d6a9f12d73d67167b6140f04191d68ba3730d1478e260c85f0cc8c048455335c50e6b549848b873660300d6005f615f99ba3b33652a0ca1026486f9159b74022928001bcffc779ff0a73fd),
  (0x1185c4a9151e28c0a809, 0x46036a04d684eac0d06276d0ef3fe),
  (0x230b8f5a8aad5ea832860a46683402a0bc04817, 0x2303e298f2971298a283135ce51c09ce1a95920b6b2bc29d51b51d4367),
  (0x1185c7aab3245146d8cf19a05404817, 0x2301ce9d2d1303cefe251f144f5638c2ca331e18ea0c1fce30c01ca383595e18020551647549d4ea2044c56312d0813cd8a80a6d70a99eb4c0ac9a529a0900312496e894ced5d9728a08012818260b02296a9f138b3db0a07820c8eb45d1b9868a3c7123482f86646024201806b002fb0afccdcda99a89905e0813243b48b0dba010454012928001bcffc779ff0a73fd),
  (0x8c2e3d553865a06d0c8275306b315114523650c638cf0d82f06681518004c17809, 0x4611f25a86ba8704190908501c5811872fe0084588567e9d2d13060b6e020551405368947c5044c422492dc191d68ed22c08a8021bcffc779ff0a73fd),
  (0x230b8f41a51460817, 0x46035d5aa676848679120cc149400),
  (0x230b8f716aa9c32395a06d0c91464ea60ca291b41650c638cf0d82f06681518004c17809, 0x230cd9acaf0c541dfc63d49cea75e90ce9e),
  (0x1c7a83320b28eb03c06805404817, 0x2301c09ce1a93958a2b2bc1c4a3e2896b99),
  (0x8c2aa91c99228c644a1bac, 0x8c27b8e2cb9613805abb27e44a4ecafccdcdba01149400),
  (0x46171eaa969239324518a18c61b633c1e0151800bc04817, 0x118402d1299dc273825aa3f4e129b511798a1cee750336c25ae64c7cdbac905b7546d4750d9c861b3026b423f94ca4d294c504008924b70a07820c8eb4da99a8ed22c36e804525000779ff0a73fd),
  (0x46171eaa969239324518a294318c36c6783c02a0bc04817, 0x460ec45a67a482e6d1fd0cd8bf9b8),
  (0x1185c794828a1a860817, 0x1182941398dcb833025a67a482e6d1fd0cd86f3ff),
  (0x1185c7b8b554b491cad0368520c91463065148d8db19e0f0668150260bc04817, 0x8c1d4c894cee139c12d5045445a8286b0e0e51c290237e835d62fc4079fd9a6b859b541183e251f14c7a938c59b93f94ca4d294d393dd06ad1f2818262492dc191d68ba37317f3741a12b8da99a8ed22c36e804525000779ff0a73fd),
  (0x1185c7b8b554b491cad0368520c91463065148d8db19e0f06685802a04c04817, 0x8c06e82eb47ca080086a7b40d918e0c8ea03404502d9bb002fb06dd008779ff0a73fd),
  (0x8c2e3d692395a06d0a419228c5148d8db19e0f06685802a04c04817, 0x4619ba0d095c2f8eb4161d30327b8060b5e1ab47c5d1ba140e9f189e2a1b2e30c0cde389341553364525000779ff0a73fd),
  (0x461324ae0c106c, 0x4613a5715b40aecb90b7694ab8d2e7ce0ce1bcffc779ff0a73fd),
  (0x230b8f270608a21272664946e86d05005407809, 0x8c1f56f96610121fc3de3784106ea500dd0465960bad1f1d60c41bcffc779ff0a73fd),
  (0x6d0a41923645189391b1ba3446d8cf19a05465809, 0x8c216e4d350111ae3a0a392128758079d35128c50327b83dda681ae6fc131b298118326e0d6313a84616511439bd59df787abe691b96f9f8c0a5ae7aeb44eaa2fcd7b8d9ab02b32215907c515ee122be62617ee45af002c1b78823710206c6030d841d1b623b33636a66a3a3f15f383389905e0813240f9a10769161b74022928001bcffc779ff0a73fd),
  (0x1185c7ad22883141a809, 0x4615c744a31688c2dcfe6a9134d40414724250eb00f3a69b53351320bc102648769161b74022928001bcffc779ff0a73fd),
  (0x214a2518a08404807, 0x11844fc9963d3e01e811471e6d4cd4758311b74022928001bcffc779ff0a73fd),
]
private def learned46 : Array (Nat × Nat) := #[
  (0x230b8f5a48955c98243e830ba90d1862d410009, 0x8c302a4ca6c5b79e78899825a63746d4cd4dba01149400),
  (0x2265a4518a206a, 0x2305262cf2eb3de3147fc9d0379ff8a73fd),
  (0x230b8f44a4a4368c50d408404807, 0x8c0dc4808e79698dc9d2d124e54a0e0cc6165910a2109584f384f807a1051c906f3ff),
  (0x1185c7a275a48955c98243e830ba90d18608059809, 0x2302ff93e829404dc42ce70d698dd1b7402),
  (0x1185c7aab5a46d0c913828c608d81440da3145086a1860d004819, 0x11815c44563e1329b1038b40a2983044237aa120870e39c9fc5ed47248b52aaf54e5a8b0872e2d9afb853607127826e09ba12247a0b9c643a3e8429e6cb93a781f9c544659eb54ee512ce22b6aae1609c4e2ce94250508041f46ae5ceaecb90bc52296ca44054500d529215c523926a430300d6005f60da99abe70674220c810b150204c91b74022928001bcffc779ff0a73fd),
  (0x8806d1aa1822800f562069, 0x23098e2a46b48b5f14d53c909378f170e020d97166dd008779ff0a73fd),
  (0x8c2e3d559b4270608d820d2ea5a03214011a0a4618b50281a404819, 0x46124d8b6424d545f5505b23508af2fd0cc43227c121fc00c046070e020ee721a98bda7e46f119d002226c49963ec3f35e5147d8a9cb516317e2c21cb70a6c0e24f04df1379b826e84891e0601ac00bec1b53354220c83ac188204c91b74022928001bcffc779ff0a73fd),
  (0x8c2e3d692bb4184d03200f, 0x2303712024695a637a7ec5b8bf4330243f8119d002226c40c0358017d836a66a3ac188204c91b74022928001bcffc779ff0a73fd),
  (0x1185c7aa944a8309a88d, 0x11838e5698df206c7b),
  (0x46171ee2969225270609061750c850046834, 0x8c1c040e9c0cb87c403804656f304036728444d89339cb572496a9cb51c59ed8017d857e66e6d4cd4dba01149400),
  (0xdc8da2b8304830a003d, 0x1184c551084ab8af88571e4649bc78b870106cb8b36e8041bcffc779ff0a73fd),
  (0x1185c7b72556b49129b4270608d81752d0190a008d05230c5a8340281a404819, 0x1182d7d0e9012b48ad21913ee2c92c121fc2b99ca01808c0e1c041dce6ab7147119d004cb1ed031f4c253c154e710e2673105ce48017d836a66af9c19c758311b74022928001bcffc779ff0a73fd),
  (0x4617170a155abb7c44948710c0b02d40a009, 0x461318705266882f9d3767d85871e2f9df0818fa5509074253c1),
  (0x46171f0a155abb3684e1663e24184d4938a521c430138b504205007809, 0x8c0e3c163440be784a6e9333a880c748e79c1897a026e24e223ab4c6f95077e2a72d471339e48a4802b20f8ef3fe),
  (0x8c317dc7aab5a4894da1383046c09397514a5a0321402e2314828290d630c5a8340281a404819, 0x1180e79013711d2d145a6374ade7341d38183804601b3a0ae492dc59ee10cb5984e27eb2c884851cc0246e67c072a828e490e89c01e7602658f422e739b89bf8017d857e66e6d4cd5f38339b74022928001bcffc779ff0a73fd),
  (0x230c5f71eaad692373686489c1463046c0a212714a190368c517a0a4508c306805004819, 0x23020f85692f01808c7ab82c1c46405871e0d9e505f401cf78c52cf2eb44a7727fcb396a967a239d1204e886b3f20a0609166e012dcfe85ca654330d818ae0427c7ba5b0250140438827241654740b12b81513f8699c7002fb06d4cd4204c91b74022928001bcffc779ff0a73fd),
  (0x46171eb5d692d046e520a314414a1900a009, 0x8c12669bb8d1c19812d33d27f47be4fb82cf549785641f01808c818f981c46405871e1654741b3ca0be7380699c43de3145fc6350a372a253b9002fb01bcffc779ff0a73fd),
  (0x8c30a155210304508929400b02d40a009, 0x460be740c7d2884c62129853829334ddc38161c78be8092b924b7167b8afccdcdba01149400),
  (0x8528955121f26a31c1480f, 0x8c1148090ff8865b13e113f),
  (0x1185b92aa44e894da274304830a209918a0ec29009, 0x46074f03f38401081cb98cdc273182f5c40adbe21c598aa2109527c7b8e0bcacb878fab8f2324de3c2ca34036464042c541da4581bcffc779ff0a73fd),
  (0x10a512aa226a31c1480f, 0x230ceaa1d138),
  (0x46171edc9552275a4895081825446c10612518e1901485816a05007809, 0x1182d7d0e9012b48ad21913ee2c92c121fc2b99ca119d004ce75d031f4c253bd84f3a859b804a021d93e3dc170e5e6d4cd4758311b74022928001bcffc779ff0a73fd),
  (0x230b8f6e4aa913ad244a6d13a1825446c10614414a31c320c50521480a009, 0x23055738b31544212a5b29115c523926a430d14742ce7615b8cd972e692e0e2048a4801d5c585641f0d91920301181cceb096f3026a16e83c23000bec1b53351320bc37c8acdba010454012928001bcffc779ff0a73fd),
  (0x230c5f71eaa9692373685209c1463046c0a20a518e190628291861480a009, 0x8c07f60921980602317f19d071190ae492c36795b8b3dc7065e309cef5c29b042448f4173b2dc4dfd11967a2533b5ab3a6b3cbb1508cba731995064f60601ac00bec2bf3377ce0ce844190204c91b74022928001bcffc779ff0a73fd),
  (0x1185c7abf5564e0c120d3025a06290b1862d404818, 0x46124d8b6424d54825a813caa04a12c494b0fcd79610e5ab4f0354e5a86e0874020f138b3ce71278281b3140f1c942448f0300d6005f6108832042c540813241bcffc779ff0a73fd),
  (0x1185c7aab5a48949c182418604ba8642802341a018, 0x8c274aaec575c5925ab4278572294589b689923113a6e054e710220981c4ce618ce060300d6005f61f383384099236e8041bcffc779ff0a73fd),
  (0x11862fb8f5b0b48da148324518a21270c80a40a009, 0x1182e2c3619003a1d20684bc01078044bf981e7602658f422e7704b7981350b74173b659b8051196793e3dc5ab3a62ca8e9128c6acf12d0d05005f896cf612e1082732e44b20a894c0bce92bd3b35533b41a9ee019ce08503c046a48828be48506d689eab617567660460cd78c093706b189d4230b288604ea85e4540300d6005f60da99a8a505f1320bc1026481e1991b74022928001bcffc779ff0a73fd),
  (0x8c2e3d5598228a34414814, 0x460564038b16030120615ec856912145f44e1533d41a5f934f305a638025a3442c38f20b1870711925f3c801d382a2533b0d9e2ab54f88625a3b891a41809080601ac00bec1b53350858a8102648769161b74022928001bcffc779ff0a73fd),
  (0x8c2e3d1298241a51468814, 0x8c33680506145f20980a23d0180900e2324be7900569120d971628be481da0a8c048326e0d8894ce80c0358017d836a66a1026481f3421b74022928001bcffc779ff0a73fd),
  (0x46144e8914218228a3440a00f, 0x8c1f4428af65c29c10c258a84cd2a0715905f20985871e0711925f3c80365c583b4150858a81bcffc779ff0a73fd),
  (0x46171eb491228428c609069451a20a40a00f, 0x8c33680506145f20980a23d0711925f3c803678a856912180918312d34517cea146e5431c9a7fc9d16a99da259e00300d6005f60204c903e6842928001bcffc779ff0a73fd),
  (0x1185c7a265a451906859, 0x46091218091828be750a3729ff2745aa6760601ac00bec0409922928001bcffc779ff0a73fd),
]
private def learned47 : Array (Nat × Nat) := #[
  (0x46171eb4942146304834a28d119e0a40a009, 0x1181ee0356900323ad18594e2f9a56139c1384fa214522430120d12cf105604801b3c288e77c0c0358017d80813241bcffc779ff0a73fd),
  (0x1185c79484185145280e, 0x1183cad398dcb833025a67a4fe92186048906c8c80ac0900e01180c0358017d80813241bcffc779ff0a73fd),
  (0x230b8f7f8520c120c28a5a03221a05285807809, 0x118492dc58bfab91bd4fdc6e818f995a45697e866114ec02ca8e80f1c88243fa0d283430b3306276238534d5a67a4525000779ff0a73fd),
  (0x230b8f5b0b48a41463045146886419e0a40a009, 0x118066c0a0c28be4e401447a0e23242505097cec10d9e2a5e27c8625a48c04867f73ca15907c06cf2166b6a428dca8639356a99d89eac2145f3a89461cff83ba0b9e34622427b26996797628327b5533bc8d49102f22a01806b002fb029417c204c903e6842928001bcffc779ff0a73fd),
  (0x1fead2320830a28a51a20ec0a00f, 0x4601840083a80c9f142c5ec894cc9184b1a05066cfe7a281c56417c8262590442162a03e6841da4581bcffc779ff0a73fd),
  (0x8c2e3d132d2290b38c820c28a29468a1a0523080a00f, 0x8c02782c12d40107c892a65038b1a4fb828fe7600c2b953bd21025a3581ccf383a7050d9e2afecf4862a0d02c08a5a53e61a28f000bec042c541da4581bcffc779ff0a73fd),
  (0x1185c7ad2472521061451a20a40a009, 0x23046037f1774b1c669fb8dd031f308a760165474078e44121fd06941a185998313b11c29a6ad33d27f490c3067a16688b9e10a8428dca863934f64d300d9e45aa676b3cbac517ce98f0c144a30e7fc1dc2f22a01806b002fb029417c4c82f0409922928001bcffc779ff0a73fd),
  (0x16919041a8686283d42c0bc07a14, 0x2305329fcb9f12496a25a358580a00385640041f207164903662842c541da4581bcffc779ff0a73fd),
  (0x230b8f44cb491c94641a514528d10523340a00f, 0x11817044a3e28301160643080083dc0acda0be4130711ac7f3d14020ea096b950b17b2071604356900c39ea0581140e9c143451e06cf15180918312d350a372a1235d431c9a63c9d96a99d81806b002fb01026481f3420ed22c2928001bcffc779ff0a73fd),
  (0x8c2e3d6a2273244dd069451a2260360c407607c07807, 0x460f4b500b8ae14e09610e5a225b93703de251f14e9a0718f0c706022caecb95653560321840041eee2cf70e734f0159b484cd2a079de90620a8be41357e66e2641781f3421b74022928001bcffc779ff0a73fd),
  (0x230b8d2ea4301e83a, 0x118240cb8670ab711235e3d2afccdcdba01149400),
  (0x1185c7ad444ea10c921f41a514ba8a51a23101e8cd0280bc07809, 0x1181ab0e726bacb0c741a52eaecb95c5cf690a39803cefe27ab1dc286c2808dd31d1ac0e67b09a7980041d412d72a162f640e2c086ad2036a66a264178769161b74022928001bcffc779ff0a73fd),
  (0x230b8f5a8b491c99228c60d069452ea2946882919a05007809, 0x8c0c22701015635d19d4f075014dae14e09115cb0248892694a627aadc4925a978adb12d1ac2c04e55c85218f0c7070ac80083e56568c38b3dc576824071628e9662426ca727d940078e4461cf702c08a50697e1a28f0625a321d18807682a30120d12cf581806b002fb0afccdcda99a89905e0858a8102648769161b74022928001bcffc779ff0a73fd),
  (0x46171eb5169239324518c1a0d28a5d46882919a05007809, 0x23094aa0c415571f6e0e2315c59d297cf930ad22aaebe5c3678a0a39ef7ce0ce1bcffc779ff0a73fd),
  (0x230b8f368520c914624e344320cf0523340a009, 0x11846915493e3894cf571f6e4d3cc1c27d117cf9371726a25a34451489371192180906a0d2fd12cf103a7010ac0900e011806cf82d31c04173d25cc270c0cf31439dd46e5bf174fed6b9ebad13aa0300d6005f611d99b1b53357ce0ce102648769161b74022928001bcffc779ff0a73fd),
  (0x46171cb5d69359364518a297e1ba290678cd1060bc04855, 0x8c153c87b6448926fa565a84a4358a8cad1bf853b54fb9300f70451fb40e2c086ad208b675a050648191d6b891a418594b10c6405f349aa927b44a4e8a0be88fc7f81ff2ed70a74c1bcffc779ff0a73fd),
  (0x8c2dcd6ba27472aa0d91453d8374678cd2ba0bc04855, 0x1182a7c8926fa2f05643db22a8cad4f73dcb73386228fda9596a1290d636afc0038b021ab481c48d201419206475adfc6462e8c90c2ca555276c2f9a4c779ff0a73fd),
  (0x46144c8e5542bb28c60ca297e, 0x4613866e5f64e246911a93aaa927c),
  (0x230b716de8e548a0d19e57c1a809, 0x2306a822f0563fa53cdccd8dc335145c6a15207602f8eb44a1d62950651da4581bcffc779ff0a73fd),
  (0x46171c648d9146522834a28dd19e334350c20280bc07009, 0x460ac013c9c48bc158580a1b733630041f2e1b37c0e2ca45ccd340d98a30b480353dc0339f50941425e2914c0cfa2259f384a6badc4df1b79acc22f9f3d5f36db3e78ff83d2d19f25aa6eeae3eddc59d2b4306e54e0da88c1b0be7c98523286adf30aebe5d1b7cb136f922b8e8e28a448ad02e08004a0ac090005f60da99abe706752a0ca8441902162a1b74022928001bcffc779ff0a73fd),
  (0x230ad5400648c129141a344370cf0d405007809, 0x11867d4ae0ee36f359008308db3e78193dc0a2bd90d5a4030964c0a0cf81c56417c826161c791b96e8388c92f9e408d291908832042c5407cd081bcffc779ff0a73fd),
  (0x11851319228c60ca28a4, 0x11867d15c7dbb8b3a554e0da5f3e4d5d7cba36f9626df246d4cd5f38339b74022928001bcffc779ff0a73fd),
  (0x2d971089969a3946c5189b9451300d060833, 0x1183d21b69c61fc5c254cb75174caa1f34c0947c56e66c6aa4d00c793b2950652928001bcffc779ff0a73fd),
  (0x46171cb555e992524518c8a9128a0d060833, 0x230cb61fc7ca87cd30e246904a2dfaa927e),
  (0x46171cb656aa265a68d8c91a028c4dd48a0d28a3444c06c07607c07807, 0x11865bcfe946aa91a457a798e24f6dc5972abb9fa31de728de7e41808b0321840041ee05067dc335129041617c826afccdc1f3421b74022928001bcffc779ff0a73fd),
  (0x71ce296aaab324518ff991522834a28d10b40f46081f, 0x23029b8100e05232d80083de1f34c01419f),
  (0x1185c536f3fe4641e81f, 0x11816a12b5e237f0d354656e264178379ff8a73fd),
  (0x46171cb656aa265a68d900192364680a329141a514ba8a51a23101e8cd0280bc07809, 0x460ce12e12026bc79119887c5d2f06db3fa428e640f3bfb891a413d574dccb81508682a927f46e4ec7f2364c746b1168fa0733f64d3cc0020ea096b950b17b20716043569023b33636a66a264178769161b74022928001bcffc779ff0a73fd),
  (0x11862038857a8e10019241a3141e8cd1280e817805, 0x23026c24415052253cdeb348fe46cb6d2f06de6b825ae722e9ed18ea5e6e65c08eccd9088321b74022928001bcffc779ff0a73fd),
  (0x1185c42ab44cb4d1b2003245189ba0d28a3141e8cd1280e817805, 0x23053436d38c3f9740a9ae5e2e9950968d66e66c663c9d91bcffabb2e57167990fb2b15e9d9a9506536e8041bcffc779ff0a73fd),
  (0x230b8e5aa898c91b234051948a0d28a344370c619e0f46686a0280bc07809, 0x2301ff90cedf04911225a364c752f09eac71f0c207f49fd1b9a028327b712682aa68009a5298924b51602820e15900107cb8536135d9cea733340e2c9b86cdf40d98a42b27c61cff0a39f85ae64a8d49d4b984e1819f75a25da7fc9d11d99b1b533552a0ca10b150769161b74022928001bcffc779ff0a73fd),
  (0x8c2e39c5227470648a291907a3341d02f, 0x230cfe9fc8d96da5e025ae540e2c0c5d19218594adc4f656a9bbb732e03fe5b888cdb91d99b0ed22c36e804525000779ff0a73fd),
]
private def learned48 : Array (Nat × Nat) := #[
  (0x1111b91926aa880c897507a0e80f805, 0x8c021e95af4a1a88a2cd2c48b65d077a429ab957b692ae),
  (0x38e714b5555a27472648a32cd522834a297514a464688c407a3341d02f, 0x4612b6545788d5cba12b08745b3f76fe323174649b8d01c431906a520ab54ab0b85e421ebc23a42160083800829a0bf9fc4664c0dcc310fe46c98e8d612d72a162f640e2c089905e1da4581bcffc779ff0a73fd),
  (0x1185c738a5aaaad1399236451966a9141a5146886e07a3341d02f, 0x1180541bd6582444d868a506a44a74c746b096b962694a62492d45809cb572e80041f316cfa5119bbc42ccf70d9be0716296a65293eca01874088de8085148a97309c0ad18a6023248b47d35b33836a66a10b150769161b74022928001bcffc779ff0a73fd),
  (0x1185c72d53246c8d014641a374688cf0523340a009, 0x1180750020c2058bd9064f8a28be484a2dc98f96b26e0d80c04591b97006ad204466f20083ddb99ec8c25935a8d27109a800a0cfb70694269e60a410580e2b20be41312d1a20e6815c48d22a93b544b4020367d81d38282c08a0d9e2a1a28f0a14eaacb1b718969c301235478db01806b002fb08eccd8da99a842c540813240f9a10769161b74022928001bcffc779ff0a73fd),
  (0x8c2e3955a265a68e4a3137522514528d11301b0620c21760ec0a01f, 0x8c33f20c0458190c20020f75ae64a050665c33512350072808782f904c020ea17c71e018090162f642b4890017d807cd081bcffc779ff0a73fd),
  (0x1185c72ab44cb4d1ca003245189ba1e28a3444c0cf0d83105d83b0420500f809, 0x230676a2f0562b83b9174e30020c243e6980283322f8eb5b99c30327b854e0da6067e1b67cf136f9214740e428e65c48d22a119851e32c3012100c0358017d836a66a1026481f3421b74022928001bcffc779ff0a73fd),
  (0x8c2e39132d3472800c914643c830a28d119e3101e8bb0760500f809, 0x2309a6bfa19b709f442f8eb40a0c20a2bd9064f700107702c38f18109d2b99905f3d0d1a992a2f0533fa4feb5cd014193daa9a08269e60079de84b5ca86ad2036a66a0f9a10769161b74022928001bcffc779ff0a73fd),
  (0x46171c89969a39400648a321e4185146886e19e1881e8bb0760500f809, 0x2300e50f0215530af62ca444453af85623d01422a0c16b93f8be86a7b86a9e485f3c80c084e8a2fa246a64ae14d356b9a028327b7126825f9d54193a68041e20041fafe9635542c593eca003c72230e8242162a0409922928001bcffc779ff0a73fd),
  (0x230b8d7f89d46281f, 0x8c23606716395e9e69a66e457e66e6dd008a4a0006f3ff),
  (0x461470520c9146306514370c50c40ec0f809, 0x8c2430dabca55a2d29ef157530394591e8cc66440f02150ac090229d785946800c41112de7263c9f8be7dbabb2e57174169cbcad4e3083833025724f8e24d04f63ab0041e21f0b0efe9635542c593eca003c722005f602162a0ed22c2928001bcffc779ff0a73fd),
  (0x1185c694518c304d3017, 0x8c1d72af4f34ce0ce3fa19b),
  (0x46171caa96999228c644a28c60d83040f807, 0x8c32de0c0458190c20020f702b41a690d71c5972abb27e3fa4feafccdc1f3421b74022928001bcffc779ff0a73fd),
  (0x1185c72d544cb4ca42003245190f1b04185146886e19e2f41e8bb0760500f809, 0x1181f284a6728321842147327f65b00a0ccc3e698712348a84661478cb2a9a0e52082c2f904c060240041d40ace3063bce42c5ec81e77a12d72a312d00356900c3a0c301e4428be591a96ea37a0a0c0ace005f605282f83e6841da4581bcffc779ff0a73fd),
  (0x461556800c920c28a314ae859, 0x118415a2e9c637336354e0dadb3e791b7cb136f9270d9be8ba7c45148943ecac51e32c3012100c0358017d836a66aa54194204c91b74022928001bcffc779ff0a73fd),
  (0x1185c72d8716b4ca4284418514ba86e2ba16410005, 0x1182708442371fac924fe2f6229d7da97c52981ca145f4516cc054e3080f014770a69a5c3c7daa7920f84807f490c604274604f8a3532545e0a60601ac00bec0409922928001bcffc779ff0a73fd),
  (0x1185c72d544cb4ca42003245190f1b0418514688cf19a0ec0a009, 0x460f908ba65cda45f1b57949def254fc8dc7bc55c444ddc41349319910aecb95c59e6abd1b03389109cbcacd30e2a981ca538c20e0cc09c29a68f02151f0900fe92195c93e0b2911181224229d7cc07910a2f9646a5fa8dcd016bd08a8327b712682aa6840ad02e05604827d942010004062b20c2590214b36078e30f02b31725650041f207683c5d39a8b88e0074e021b23200c0358017d847666c10b150204c91b74022928001bcffc779ff0a73fd),
  (0x8c2e2cc914631e5041e89507407817805, 0x11838bccc09f2bd3cd3486b8e2cb955d64426290e5385f4e04a1c7b09bbfa13c114ae02c12d55f99b8ed22c36e804525000779ff0a73fd),
  (0x1185c5a383245184c94107a0e80f005, 0x230723b8b2e5355734aeae70c752f093a1331a2ae0b0228f74650688c60d9716005f615f99b9b74022928001bcffc779ff0a73fd),
  (0x230bfc5a6648c8aa013231c14826, 0x11846c8fd43c19cb4b119664af4f34d5723b8b2e5575e7a6343015f99b89905e36e804525000379ff8a73fd),
  (0x8c2e39c6ad97f87bc63829, 0x1184938f78d6acf1b1472788672d2d5e9e69aae4757e66e6dd008a4a0006f3ff),
  (0x230b8b70cb4d5ea383de5041489504c07817805, 0x8c22fcdaa9353f59c1ef1571190f0633220fd64929c2fa1ec26e2295c05825a8684ae1da4581bcffc779ff0a73fd),
  (0x1185c738b5a68e0c914628aa804c8642820a41d01403c03c04805, 0x23045cb6721d3a96f317494165895ab4b6d6d62fcb3c938b345527eb383de2ae8c45554e30818cb331f07b42321b85951d06808a05b42f104d255d972b8ba161254bc63e855384341ec86770a69a090fe9fd5a48c4f150d8e0a0ee8516b96f8017d82928001bcffc779ff0a73fd),
  (0x230c44716b55c32353048ccc094105209817009, 0x230926c5b2256aa2fab2ade53f59c3508af538c2059ada47c1ed2063e73a91642321b85951d16c0940d0114005f60779ff0a73fd),
  (0x1185c72d5554b4cc91464185143214120a0a41d01403c03c04805, 0x23059c08c8735385f463320c7b09ba06141114ae22c13893f8be84a0a16a94905e29143425702da1913d58e5fa19a219a5b8534d0487f4fead246278a86c8c930213a8d4c951995f2312145ae6808de8604b46ca9ec4a3fa4fea0c9edc49a08017d82928001bcffc779ff0a73fd),
  (0x2203885a68e51b13743c0f44a03a, 0x460a686da718a9ae5cfe5d045d32a12d1acdccd8cc78612950651320bc1bcffc779ff0a73fd),
  (0x1185c72d55a6800c914643c6c1061450c80a46683a02807807809, 0x1180541bd6582444d868a508a44a78fe46cb6d2f012ddbf174f68c752f3732e046f4364d294d1a84e8924b52188046023241d38282c08a0491261b3c55c366f868a3c1602750fb2b0625a3aa119851e32c30121154d0d102b5727d942309640852cd8020f90300d6005f611d99b1b53350858a8102648769161b74022928001bcffc779ff0a73fd),
  (0x230b75714800d820c28a5d48c8290740500f809, 0x1184bc22e887b6d9fd4652027f2364b8670896b952147320e9c140f3c486cf15184b16312d1d508cc2a93411da458525000779ff0a73fd),
  (0x8c2e39c5aaa470648a31451320f41d01f, 0x11807294c2fc0f01bb0f02522a09044049f18ac05311be67abeed5d972a9c6100b01c0b3c9f5c5d0593a5891f0b0efe96340107e9ee8ca4e51960288c8415c981053218572a1b2e2c747e28ed22c36e804525000779ff0a73fd),
  (0x1450780a40a01f, 0x8c01bc0083f4082908c2b3e189e2a1b1c14779ff0a73fd),
  (0x230b8e5a68e10019228c6c1061452ea4641e8290740500f809, 0x23046c897a1e3fa4feaa4691c4d0eb732e0),
  (0x230b8e5aab4ca42003246c8a320c28a344320cf0523340a009, 0x8c172a30962c4b46b2a934031e1848de8816b992a3509d2e6138602324365c583ba1f03b43845a3e806023039a1235e3ba874619128c38017d847666c264178769161b74022928001bcffc779ff0a73fd),
  (0x230c4471cb5554a37304a409a9812fe314461050d605009807, 0x4601c470e3a0a19b85aa926a0255d8b67d286c1096a89ea22fce1503ca4c15280f3b00827246b66706dd008a4a000a73fd),
]
private def learned49 : Array (Nat × Nat) := #[
  (0x230b8a304a40c097f20a25435013, 0x2300e228655e150502e1c7414f82582a2806a94903b48b0779ff0a73fd),
  (0x8c2e396aad35528dcc13e25204d4c097f11c314461050d605009807, 0x11845c221d111fae8f),
  (0x1185c738a5aaafd69a39552608528c70c83145e82902807c09807, 0x8c2098a79579b59282861c48ba73ae1cd8cf792037324546b4482a07940f3b0069a23204e8824a94c452ba97ee70359ffc4d42e4997401ea7202f8e3c6695654729188c51f7c0a4a161500da99abe706752a0ca3ac1884c82f1b74022928001bcffc779ff0a73fd),
  (0x8c2e191caa946c608a00580282cc078ab, 0x8c08662024d53e7fc930bfc3d4e40dac941430e228a60c0b1c06209c922e9ceb873632f92507bc9003452337324536a66af9c19d4a8329b74022928001bcffc779ff0a73fd),
  (0xe1969a37304f89481354fc4c8bf88e, 0x2309f4c5b24d5aa27b10c5c1aa7fc222fce3f5d1ed6cce0dba01149400),
  (0x230b8e6e9101c4b865a6aa51b9827c4a409a9252e61bc4720810a1601081416603c048ab, 0x230498b6b31d3d57e7174b0167927232fcd3ddf9888c4f56a9892a4be84417ce161c78bed13a7c43310126a958e8c985fe2861c4514c186d4cd4dba01149400),
  (0x38e6e9101c4294270a409a9252e64390410c0b61605a809, 0x4603ee5157d30f4c315298eb6a9318ba5807ab3ad19774a1d1d26e25a088c4f56a989220be7),
  (0xe39ba440710b4d1ba94270609f129026a494b990e11c1910410c0b02d40a009, 0x11844f56a9f4a232d08b649adc474a218b83551d0439dd47eba3cbf73817c71e0b3452d6cce0dba01149400),
  (0x8c2e39c52d557eaad69a39270608d812514a5cc378c70c83145e83c0521600a0b303e03c04807, 0x1180228162a2868724107450e1e8a9b9979a35a2603cf36432d64813a238518021420e6b3b7849529c3f14e4fe284a84510b37008b282926a172a4c23d4183e88cb2b2658f48185049f09d28e0ff1501f6f804044507d0020de02344aa9cb5000bec1b53351d60c42641786f9159b74022928001bcffc779ff0a73fd),
  (0x461716aecbf8c520a07c9d005, 0x460ef82196b2a8483885082be0101),
  (0x8c2e2d5d97f18e3148283c0524f00f93a, 0x23077c2a120e218a4cf814940806f003a2c),
  (0x8c2e396aad34726489c182360510ba92514a5cc378c70c83145e83c0521600a0b303e03c04807, 0x460ee943a3dc432d655090710a1057c02028ccaf80106f2d72d3020a808d24a02c38f17da2d204e886b3ff49c1ac1410175aa7c24e9b81539c4389a2b572496e2ce955e9e1aa954e576ab48e4d39f38339a306336e8041bcffc779ff0a73fd),
  (0x1185c5aab5a2a88bf82716a05007809, 0x1183be4f539010c4000b1c064e9b809f1ee9b7402),
  (0x1185c5ad1290608a21812fe190628290d61605a81403e03c04805, 0x2309813829337f47be9bb42c9f701ab521a0b0e40590e71c59259eae7534cd0eae4674f68cf2a9a2f0490dca848382e0c501e760119656f804040a07b88a0fa47666c3ac1885282f9b74022928001bcffc779ff0a73fd),
  (0x461716b44a4182288604bf8a518e1906283c0521ac2c0b502807c07809, 0x118467954d179ece750490dca84838f539008c51f7c0a4a1615000806f003a301d60c41bcffc779ff0a73fd),
  (0x1185baaab3e07bd5a8c72be0a4098ab, 0x1184941b58e8c5d3da70c3890f86fd432b093a6dc51ca468eccd8dba01149400),
  (0x1185c72d55a66d0a4192270608d814414a31c320c517a0a41d0520282cc0f809, 0x4601c450c866e1c7453e7fcb6b2508ba7b4e146021f8a727ec9a2658f4a383fdf008088a0fa0041bc0468c8ae3a41ece7510127c8bbf7cf539018ae040b1c06acbed49f1eeab924b54e5a8aa4d05c59edb89a31150696b3c938413920b2a3a2f92505ea03c321a79ef2400d148c5fa67db99702352dd46f45c5cb9a4020e91707102452400eae2c2b20f86c8c901808c1791500c0358017d857e66e8eccd8da99a8eb06214a0be102648dba010454012928001bcffc779ff0a73fd),
  (0x461552891aaa355205bc3b8ab, 0x4601c450c9f0e1c738965729729950813241bcffc779ff0a73fd),
  (0x1c7374880891532900dc4b8ae859, 0x8c1e52dacc74f785545d05659df768bab90f557186f3ff),
  (0x8c2e39ba38a5aeaa5ab9383044a4370c50c40a41d81403e0241b805, 0x8c263b174159b5794a2eced3dd9dc874749c30e22864f825b46a571d1cad02e0560480d4f701d0294062088323ac6e25a025bcc04a6a022313d87e29c42841d5284b9350b92658f4a855714707f8a80fb7c02022283e800bec1b53351d60c4264178769161b74022928001bcffc779ff0a73fd),
  (0x1c42a96aea99481752e431431009, 0x8c18f44cc539f01ca88a38f87e638079d562d7c517f1d06a639c6d4cd4758311b74022928001bcffc779ff0a73fd),
  (0x8c2e39c52d7476aa5aba353044a5481720dc3143103b0a40241b804, 0x2309992cf0a93dde5316be293f236b6ae536a5ca42226c54e1f944337a26627a3ea1291157221860e2589f0a18711c3d1b9e881245e0a6b5c430b962b8f81482dc23c6ab800182d71983e22b40b81a9ee0541910740a51651a0031044191d6096f30129a80a9425c9a85c81806b002fb06d4cd5f383389905e0858a8102648769161b74022928001bcffc779ff0a73fd),
  (0x1185c738a5ae8ed1cb5746e4e0c1129360294b906e18e3143102907609c2901403e0245f837, 0x23089da23362264aeadc4800453afa1c59e0ac0905f9d54853cd80c3fc03c726e1b37d47d1c003a36465f08dcd5b55396a0017d852a0ca1bcffc779ff0a73fd),
  (0x4415225106281f, 0x1184f09548cac3c599),
  (0x38b710a50a206e, 0x4611994e5e56aa4efdc198586f3ff),
  (0x8c2e396aaaa270ae4a22310dc3141d809, 0x4604110180b825bcc0ad4d21350bd3da33cf80e55fc96cacf24e03ce9ee0bcacf78c517319b4e6332894ed42f22a01806b002fb06d4cd45282f89905e0858a8102648769161b74022928001bcffc779ff0a73fd),
  (0x8c2e2c9c2a43045f8528c70b60ec1393c03e03c0493a, 0x8c0b5c0c0454353dc00210506476442b3ec8a6c9a6e9337065b2fe42f550907134f3001447af80ff84b20885641f36a66a264178769161b74022928001bcffc779ff0a73fd),
  (0x1185c72d55a66d0d11483244e0c11b04185109391b14a31c320c517a0a42901418207c048bf, 0x8c1a02a84838851cbbe039503cebe2295b43c2fc9f68200f479c4bb798ae3a395a05c0ac0900368f5430e20a81bc2706b04e9b8154d1e387a3b45e0a6a4cbed6b969a23371546212a9447d539c4389a3956df10e2ce956a9892bb2e40b0e3c8dcb751c981a210956a9e48ae3c8cbe790234f220686405c3c7c9378f06c8c80490c00e68cc582be860567002fb0f9c19c5282f84099236e8041bcffc779ff0a73fd),
  (0x46171ce2d6aad35508914a192270608a217514a08007009, 0x2302308889c22662744e9b80fd648a2f05346657caa5539453062d72d346e5ba2c0f59c3d1da34f22114ebe2ca4443646415a05c0ac0900e01180c0358017d80813241bcffc779ff0a73fd),
  (0x112235304878ba94021a0f0148a10284f00793a, 0x1182cb446c1393313a),
  (0x8c2e39c5aab5508909c182544878ba90d0780a45085802807807809, 0x1182cb4998a588c86e3d8ad20968bc3070297c9280d148c5fa67d679272352d33de47cb5caf919d2013ee232706b04e9b8059c0b85e4540300d6005f605282f84099236e8041bcffc779ff0a73fd),
  (0x230b8e716b55699483244e0c114424e5d45286421a0a45082002807804805, 0x460e304fdd30af4f35c29a699813e7f47be690d709f70288c3f8716496181d58124338b06af165474ae4674f68cf0666b60d148c5fa67d679272352dd114aee7bc6291baa71fb1a044a76aaa69041d5c586c8c9070ac815907c06d1fa1d1ee5265f688cdc5506822d53e154a23ea9ce202f22a01806b002fb0afccddf38338eb06214a0be10b150204c91b74022928001bcffc779ff0a73fd),
]
private def learned50 : Array (Nat × Nat) := #[
  (0xe29c4aab5528d8c11b005208007809, 0x46120c5416c88c22a88644f8243f8119d0059b8049963e28a3ed27c7ba229d805951d068a466e648a6d4cd4758311b74022928001bcffc779ff0a73fd),
  (0x22446e4d03200f, 0x1182198121fc17f13b119d006d4cd4758311b74022928001bcffc779ff0a73fd),
  (0x8c2e25519b011c0a44a826, 0x23025a8b060c058114a2ad903443710c89f002fb03b48b0779ff0a73fd),
  (0x8c2e39c52d7712aad54a243046c0939731321bc6386421a2f41482018207807809, 0x118493967ab3ad72be3dddcc8cbba50e679a8a60c70a3010fc538862010b03f97c07fc0969153f8a108cb2f5422884ce9111ad21892a53269e66a0bc6d4735128cc2f36a66a6dd008a4a000a73fd),
  (0x71cdd1b9b88556e1954a375464d4939730de31c3202704007807805, 0x118269cf670736b30c44a7790f0514303aaa8b5672fe244b3c93a2e9602d72be3dddcc8cbba50e8e929308f5060fa4f84ea1f8a710c40251c7f82c0fe5f01ff05e4540300d6005f605282f8409921be4561bcffc779ff0a73fd),
  (0x1c7373710b5555b865528911b99230449cb986f18e190148a104007807805, 0x118320d030a088a5711609c4128284bc52298c8730d10dc09691c46597aa11446e66c64ce9111b96e8017d852a0ca1bcffc779ff0a73fd),
  (0x1185c738a5aaaad54a243244e0c11b024e5cc4c86f18e190868bd052284100c103c03c04805, 0x11822a8121fc231155119d10633818b370093e3dd114ec02ca8e91b9b1868a466e648a8d6921c29b0b87a466e25a0b54ddd4a8328eb06236e8041bcffc779ff0a73fd),
  (0x71cdc96aa253048cc9a18121e0a413005, 0x1180515455bc43d36859644ad5c594ea45cb1b14f8b649b10cde9a8457b671fe67a3f8d548016a8fb166b694396be8185045822f8889b10300d6005f60da99abe706752a0ca3ac188204c91b74022928001bcffc779ff0a73fd),
  (0x1c73725aaaa512a37368608d820c0c80a413005, 0x46109544262449a90d6a5b006886e43a270232cbc99d252311202fd0cc43227c379ff8a73fd),
  (0x1c72d544a6d1060c704e07807805, 0x2303599270950ccae8884c484563dad513d40c2824cba01471fe0b03f91187f06d4cd4758311b74022928001bcffc779ff0a73fd),
  (0x46171cb551caa944a6d0c11b04184d4878640520980f005, 0x8c3496dc2d851aab4a1d138),
  (0x8c2e39c52d5556aa4da192270640c11b041849c6386421a2f4148a11860800a0c103c03c04805, 0x230926c5b3f76aaab8dcc491505b232a494514c188d690e2b9ea45d37f70e6c4dc692918455060e052cdc024f84e85822f8889b126749a5fa1988644f825a4c46e6da88e924b838803ab8b12d1ac1b23241c2b201806b002fb06d4cd5f3833a950651d60c410b150204c91b74022928001bcffc779ff0a73fd),
  (0x8c3111c738a5aee2554a256ae8d4ba97221a0a4ae8c116602455805, 0x8c2664b3b1ba2d7c506155c6a64109e8f4d502501ec9a40f502c4228511782992ede84399e6b5c431430e228a60c51cd441791500c0358017d836a66a29417c204c91b74022928001bcffc779ff0a73fd),
  (0x1111c53573e2a88ba972, 0x4613328b5f14b3c2ada990406f3ff),
  (0x3726b2a8d0f1752e40a459805, 0x2300a2c3d3685156c916be28867783531ff52a0ca1bcffc779ff0a73fd),
  (0x8c2e39c52d75a6d6554a256ae8891a9752e41b90410d11a0a4ae8c116602455805, 0x8c22e2d4be29b69b4c5b36887828aa2b3cd0ed28aa1a503dde52dacc522e98b37136270f49e7e91ac444d8c4337a2658f60601ac00bec1b53357ce0cea54194204c91b74022928001bcffc779ff0a73fd),
  (0x2309b4344520c91b23405189391b1ba344320cf0523340a009, 0x2304e11fac9445e0acdb4bc1bd0a845d3bc488c170f05154563e088463266274dc4b4111d2922518c465f08dcd5b56a9890a81326ae5ce8dcb751084aa063e71607acd53c911a791170f1f24de3c229d7c5948886c8c82b40b81581201c02300da4e54e5a8aa4d05c4d2110a59b03c7185c95940107c81da3e0a078028be48506d689eab617567663c610c08c19af18126e0d6313a84616510c09d517cd1e2f0cd4a1d10ad12ed3fe0ee82e819699abb8d9f10300d6005f60da99aa110641320bc10b150204c91b74022928001bcffc779ff0a73fd),
  (0x38954e6d05280e, 0x46109751c92449bc786048906c8c80ac0900e01180c0358017d80813241bcffc779ff0a73fd),
  (0x712a9cda18214a1b807805, 0x1181660615ec81c56451e12e1655101c464926f1e0858a81bcffc779ff0a73fd),
  (0x42a5b2e25539b43044945286405205007805, 0x1182fa5450a205871e160d5e5f39c03335997f12224e12ea3ad486278a86da5546a48c1bcffc779ff0a73fd),
  (0x389556aa4a288513e2cc07805, 0x2300cc8be42a0281ee2024d40e2c2930bfc185940a285109f09d1b53351d1f8a6dd008a4a000ef3fe),
  (0x11816cb895526d0c90d10c80a40a005, 0x1183cc89a5298968d612496a0e104858d2b882728315fc40b02292c2040248890d1478dfc72c625a40c048551e14450c60cc0d2b1229200ac83e036950c7861a372e157265aa94c6e149f838b3db145f2427aad84e3633453be7130644dc1b55499f01806b002fb0afccdd1d99b1b53351320bc102648769161b74022928001bcffc779ff0a73fd),
  (0x1181c72d9712aa0da29428c49c8d809, 0x2308c198186e287352a94bf21f9a12a983271270e6dd008a4a0006f3ff),
  (0x712aada2abb32060c528d10520500f804, 0x8c0308050680193e28be534128b764d3cc0080700041d406022c25ae542c5ec86ad20184b160ee87d4785114318336a66a0f9a10769161b74022928001bcffc779ff0a73fd),
  (0x712a9cda18214a1b80a01f, 0x8c17b23096602c38f28f0972f9e4049bc78379ff8ef3fe),
  (0x23038e7126d14a19228c49c8d8d10c80a40a009, 0x460fb12f8e3ca315682c2a00100de0757161b696d1a923181a5a31e186d0cb611b970ab932d174e6d164fb95298dc293f07167b60703e4517c909eab671306400e9609b836aa933e54f4b2b5cfd15f99ba3b33636a66a2641782162a1b74022928001bcffc779ff0a73fd),
  (0x1181c7b895526d0c11270520500f804, 0x1181535010e10827241506967e3fbe21977068a430c869cb445bcfd74717c71e5a63787fc1dc9384bb2a524118a3e1615010529128eb520201bc48a4806278a83ab8b0ac83e884c415c99686da5b01b4a8a94c6d6a9f138b3db145f24e260c89b836aa933e57e66e6d4cd4758311b74022928001bcffc779ff0a73fd),
  (0x23038f712aa0da294344648d91a03206089391b, 0x230c36aa52fc87e684aa60c9c49c3949400),
  (0x23038f712aa4da18224e0a40a004, 0x230d2e81c0f90858a81bcffc779ff0a73fd),
  (0x23038f7126d14a1a23246c8d018224e46c14814, 0x230218a021c13f1fdeb4c6f1688b79fae8e4147f6ca8ff4461fc02489f2f8e3c2024d4865b2058be92617f8a28510412a30b06af150696199acc321a712709735e302040365475a9143415189e2a0eae2c36d2a803a5f24524015907d1098822533b57265a03695150906aa531b5aa7c4e2cf6c517c938983226e0daaa4cf953d2f18f22e57e66e6d4cd4758311b74022928001bcffc779ff0a73fd),
  (0x155a21364b34a28d107a07c07805, 0x23047d03841322d7842f8664e90858140f7),
  (0x46071ee25549b43644a4a28d10523340a005, 0x11813550694a1c014e5a599cb1b2a8612c281da6141630e0e9c14160452cb09843e548894cec06d2a06cf150d1478a8cae55298dad53e2145f24271b18625a38c04847130644dc1b55499f01806b002fb06d4cd4204c91b74022928001bcffc779ff0a73fd),
]
private def learned51 : Array (Nat × Nat) := #[
  (0x46071ee24da29436460c949452ea46c6882919a05004805, 0x1180e340ec9181f8d53dda681ab48061c60acf89587e684a9426554c1938938754f4c40601ac00bec0409922928001bcffc779ff0a73fd),
  (0x1181c7b895506d14a183252514ba91b02807c04804, 0x8c095c1a64f4161d303011603f1aa1ab48061c60acf89587e684a9426554c193893872928001bcffc779ff0a73fd),
  (0x6d0d119228c49c8d809, 0x46069f5a652c2f94d1065da20b1870201c0748b709a7982cb09844a676162f640d165096b9554a636b54f88517c909a353184b16e260c89b836aa933e54f4c80ee87c0e07c803a632863065cc2709391d181a6071b4b8a4c245c39b345fa530c5648099bb009ce00daf1d1b1a4a6c49b4cf93614723519dea4333574655380c86bd36a66aa541945282f842c541da45837c8acdba010454012928001bcffc779ff0a73fd),
  (0x389552648a393728a07c04804, 0x2302ae21b03e39c352b5463dc69fa2250085adfc6629ca0412a410274417c3326b3ff80a0c2140c1633583a0107505d39b26253d0246d80eaea4677aa2584080491123118ac113098327d846e5c23335840807000c0488527e0a7c1352b1d2058bd903cefe15a449c094dc5f0fe6fe39628be48506d689eab6184b163012114893c2bd3b3596174a3c2e5c485d93706d55267c0601ac00bec23b33636a66a3a3f146883009905e0813240f9a10dba010454012928001bcffc779ff0a73fd),
  (0x71a6486803c, 0x8c2190aeb6c8c75cc8a0ba912de5c3a3f144c82f1b74022928001bcffc779ff0a73fd),
  (0x1c7b8d32451cf89b01a21b04202902a42460809, 0x8c03f001073c191d701419c199ad66746b51c9e39a435a5ae5be8dbbacc560121c6a957668ab54ceda27ab224f5333ddc0bd0da4ea1b390c36647666c6dd008a4a0006f3ff),
  (0x38d324318140c1, 0x461352578d3aaeb6c8ce5a50a0b423460c61bcffc779ff0a73fd),
  (0xe3dc6b8932451c9b98343ca44a28c70d80f0108151820cc17809, 0x8c0b9c331f607f0bf89eabb8b268eaee50da2c968945b60f47962492d8020fc0b617d064c260205519d76ba8cecf044c6a39b77c769161b740208a802525000779ff0a73fd),
  (0x222b8f882e25552385a06d0c914732060ca291b18e2f019809, 0x230ca93450e816cb6d164f604a6a5ad72df47666c344180769161b74022928001bcffc779ff0a73fd),
  (0x1115c7b8d6e6b5da323946c6409ba7543c834639310d808419809, 0x2300e40f020c428c621ea0741130d989953119d140107e10d3400785b41fcb700c8eb22e995094d4d31a2bedccd115d9a28ed22c2928001bcffc779ff0a73fd),
  (0xd1ca394518e28419809, 0x2303098327d8044c5833174c22a008ef3fe),
  (0xe3dc6ad76e2aa91ca3632451cc82754185146386c18821019809, 0x2300b58081560fccd208986d0a0e408ce891e042a0107e09f6ada0867b16502a2d96d8191d60ccd3d8ba6541ea0744a6a698ac0231a2bedccd115d9a2b45a6d13d56e5e2b60c4665ad73401cdbbe392b80769161b74022928001bcffc779ff0a73fd),
  (0x1c7b8d882b5dc4b71554b411b1b4400648a39904ea60d0614523631c360c417821019809, 0x1184d1968977345a6d8874d627aae91bd37149400),
  (0x1c7c41712aa9c3ad0368648a39913e260d0f29028a46c878c717830419809, 0x4610d6500f9ccf3c0019309b3a17f1fccfa089880040b999d1ad128b7a2de5491c9e3c5934735a072699b8da2d36ad72df1346aa27aaed1b8612bb0c547666c264178dba010454012928001bcffc779ff0a73fd),
  (0x1c7c41712aa91c2d0368800c914732060ca291b18e2f019809, 0x2309a32d12ee68b4db10e9ac4f55d149400),
  (0x1c7b8d882b5dc4aaa70eb40da19228e4dcf898328a46c878c70d83105e0840780840a9091820cc17809, 0x461a6f6dd9a082e9b1393dd12ed3e0647582535355d9a2b45a6d13d56f10cc9cbc56c2d734046f4e263e9c147d3523509e3fe0f0dc4f810e3548ed22c2928001bcffc779ff0a73fd),
  (0x1181c4aa8368a50c914726e4a4a292723607c04804, 0x8c1576279f615dc9b8326136e1d4a0898a8662e8a2533b5ab4e43169a4865af027a6819f4ce6b9aa0833468bf9491746e8e14bd0a07a8a832e222d780ae4294d8880b8b94205874c162e20f769a03011603f1aa208dc4061b083a36c0d5a4004e99061c60acf89571b1285cc270c0c3743f34254a132aa60c9c49c3abf3371d1f8a0f9a10dba010454012928001bcffc779ff0a73fd),
  (0x8c31151c99228e6454810f, 0x11843811299dc273dc5a9ddee2cb950e8612bb0c557e66e3441804c82f1b74022928001bcffc779ff0a73fd),
  (0x44e640a294318e07c04804, 0x4605b606022c251f145b0ba86ad20064c26020550612c502262a1da458115004779ff0a73fd),
  (0x1185c7a9228e6413a8c706885819a14, 0x1180550040be022631411d7e82c6e5699e90b65b67f4ba8251f14663f30ed22c08a8021bcffc779ff0a73fd),
  (0x8c2e3d491473209d4a28c742c0cc04a14, 0x8c2372b4cf4905318bfa62d044c260ce9d822a0086f3ff),
  (0x8c2e3dab29228e640a28c742c0cc04a14, 0x460d4d57674a250eb1c59960327ba705a749ce9dc352d73e70671da4581bcffc779ff0a73fd),
  (0x118622b8f6e8e251c99252451cc194518e07c04804, 0x8c1e56e0cbc5398dc86cb8b70a69ab4cf481dd0f8266ec414b24fe9634091ba0c2d20175a3e1a845818d3c35532946a13c851b95091aea1d1fa5aa6768969d4c7d3a28307d51ddb4503a7c8674f0454012928001bcffc779ff0a73fd),
  (0x230b8f28a3186281f, 0x8c0b2482bb110a372ad33d25aa676fe9635122c5149400),
  (0x46171ee25491473205146306c1880d01981f, 0x118687c1d5ca81396912de960566d14066ca0accc51cd44e14d35699e90be5b704d682fe97504a3e28cc7e61da458525000779ff0a73fd),
  (0x1c7ad7472881069451881681483502807c09a14, 0x8c0a902f86784139401418431725225ae54020ea03ba1f1d1f8a0f9a10769161b74022928001bcffc779ff0a73fd),
  (0x230b8f5ae8e51029243c834a28ce1881681483503e04c04a14, 0x1183ba0675db90c3660746d804e9f1066bb2d31c007cd081bcffc779ff0a73fd),
  (0x46171eb5d692395247fcc8145236318670c406a07c04804, 0x8c03362f95200a0c20827280083a8048db01d5ccbfb3d212dd8062bb0d6976220ba7d0201c0162f64135a10a2f9d141b707fc1e1091aea1f10443a3f43a3f141f3421b74022928001bcffc779ff0a73fd),
  (0x8c2e3dc638957e60d069451880d40a0c1, 0x8c1972160750be7db80418433a35cae42880acda28e6a207cd081bcffc779ff0a73fd),
  (0x230b8f718e255fa2757a649491a028e60d069451b63386203502807c04804, 0x8c1afcae3edcbd09397cd6809cbca160380504008105480a07822fe9fc4139418af6819d7580ee87c133760e8fc536e804115004a4a000ef3fe),
  (0x46171ee25a32d24726494914732060ca291b0dc318360c406607c04804, 0x1182004505a105063d04c6ce0d9958ea7a98cebb70746d804ea006c6e020b0dd28e10a894ced6ad3f38b345579adaaeb534fe6a90cc3ae1287580ce9eccf9298d106007cd083b48b06f9159b74022928001bcffc779ff0a73fd),
  (0x46188ae3dba38968cb491c99252451cc194523607c04804, 0x2307a98cebb73a8c740e8db165863813a8033e51608984d5d972abd353064fcce2cf706c6e00cc5d184e1c051c2151299dad51fa416182874308c7d408301160d5a4030e9e83678a8c5a7957e66e68c18c6883009905e07cd0837c8acdba010454012928001bcffc779ff0a73fd),
]
private def learned52 : Array (Nat × Nat) := #[
  (0x8c2e3dc4ad247264949147320608a291b18c07c04804, 0x8c07821420045f3510a0d7d51e0faa0be89c29c10d8dc04460d909c380a3842936f9244a67628af696ad3f0cc3ae3f9e8a161c78193dc096b950246d81ab4801d5c617cf201874f41b3c54da99a8d106007cd083b48b06f9159b74022928001bcffc779ff0a73fd),
  (0x1185c794518e0d50b009, 0x8c27a4b4b331fd316a0a63118472208984c0f3a684099208a8021bcffc779ff0a73fd),
  (0x46171ee25a319252451ca291b0c407c04804, 0x8c1e46ae46f4365c5ad33d22fceaa0ee87c1337620a5927f4b1a078e44091ba0c2d20175a3e1a9ee019d422146e55aa6768969d4a074f8c5a8331e45c606a09b99cea372df8ba7f710cfe56b9ebad13aa47666cf9c19cdba010454012928001bcffc779ff0a73fd),
  (0x1185c5b8628e608c08a51a21b81001f, 0x11815ec453afa981ca0ac0909fc5f47819180c4146a9e480d0c801c4648017d8),
  (0x22138661e5fc4c86e040a200f80e, 0x1183cb62990e30f17a568b489f95e8b23d188a75e0ac0900e011800bec06f3ff),
  (0x2bd47051ca28d10dc31c4180f, 0x8c22ae6311a0f7465088869070828090fe80c0358017d80813241bcffc779ff0a73fd),
  (0x230b8e716e25fe2aa70ce10c9147320a890614561e604528d118ea794609718a0f41001f, 0x2301909ef15706864463321c540e208a75e50f50e0e011806d44096f3910127c8dcd00be7dbad73255721468d4274c0d4318ac05882692aecb95c5d05a72f2b1057241b2e2c00bec0ed22c2928001bcffc779ff0a73fd),
  (0x1185c73897f8aa9c319221e25c628bc0680800f804, 0x8c10341e9d6cc461588ac2646eba6aecb954633e2cb2204fe2f4e2e82c5b2db30e7bb4e4f74601ee01808b06ad1f1da4581bcffc779ff0a73fd),
  (0x230b8e716e255528432451d5120c28a50c6890f18e25c6286206807c04804, 0x1184b95c5d05abb0c64e5e5663ea24365c583ba1f04cdd8048dd05dd453832f1145f44a298314e30838534d618eb05f9d54582bf0f85877f4b1a078e444c82f0454012928001bcffc779ff0a73fd),
  (0xb64c89ae12e05419807, 0x1180714780ec9a65bd2058628eccd8dba01149400),
  (0x8c2e35fe27528a31c5e0b9, 0x11805e4040aa19ac1c0472e2af4f34d33721a435c57e66e6dd00822a00949400),
  (0x8c2e39c5b89554b4d4219252451cff2a2520830a29431a243c6386206807c04804, 0x1181a30430c5a981ca3f50f01ea06878cb188ce8c311856aecb95c5d468159993157fe63455c121152d7325518cf8a79a051bae980a1cc46a13a2d96d9fd2ea0fe5ce274ba00b0e996568b082b28024dd8038a48f73dca727ba0083f0601ee01808b1d2cc35019b22ead001359f06ad201158ea30ea2c4a3e50cc7e61cdbbe3b48b0dba010454012928001bcffc779ff0a73fd),
  (0x230b8e717165c4ad55546494914728a4d4938c70c407c04804, 0x46018400840e056658bda841815d35ae6808db52cc7862abb2e571751a140f013969d00c35f141b7ce0cbc96568b082b91024e00162e200806f29e68170a69ac7c204e96618baba807574c2d98807f314bfa62d654c6c308e44661d70226131287581a9ed80f3a6833a8e3fa19eb44bb4ff83ba0b1b65060faa83bf89873fa8eeda281d3e433a786773389905e0813240f9a10769160454012928001bcffc779ff0a73fd),
  (0x4617128e51ba0c28a1b8630ce2bc0d409809, 0x1183e89c29a6a8307d7f4336a39a880a0c20be5481457b40107704139405871e0246d80eae30be76098109d315d863a3f141f3421b74022928001bcffc779ff0a73fd),
  (0x230b8e716e256aaaa4726494920e28e514370c619c0d404804, 0x11806d8821a48c86c35420fc9ea095416df38534d7f611051b700140d68d83c10a1002010838502f287a3cc0ccd602f9a89478db20ba9009c24e0403bcbd6ba15cd720f025c8d4c9517829988d755ae68039b77c6f9159b74022928001bcffc779ff0a73fd),
  (0x8c2e2dc4ad3470649492914b428c670270f604c07809, 0x8c06d8049ca41d5d49f8efb19ea0ca81aa8cf6b69066a557a3666bc7a5c597299c69a575b00622068862018825480f4798fcc7505f3512bf3371d1f8a39b77c1f3421b74022928001bcffc779ff0a73fd),
  (0xff1913600a40a809, 0x8c1dbe25ae78861b303a36c07cd081bcffc779ff0a73fd),
  (0x46171ce2dc4ad55546494920e28e514370c61880d404804, 0x8c341a0506105f2a40041d4104e5204ea4cd21ae38b2e535e3c07f433d5d8629f8ed451f524030d7c3c0980100e04b16fc7db6042c5ec826b42049112b44bb4c76a58a2f96141b6227aae96b96f9ff2dc46f52295b351456bc8cc3ae128758afccdd1d99b0e8fc51320bc0f9a10769161b74022928001bcffc779ff0a73fd),
  (0x230b8e716b5dc4ad55546494920e28e514370c618807c04804, 0x8c341a690d71c5972abaefa3157fe05073c861b308237102743e0eae544b7a5a80cd951cd442f96dc4a3e52373403fa1a0b5cc9568976a3509e3fe0f08747b8135a12a06aa70a69a282004832e7bfa5d40a0f660107e0c03dc0cc7e60675280c0458356902bf3371d1f8a264178769161b74022928001bcffc779ff0a73fd),
  (0x1185c4abd470640c606e11ca3010004, 0x11817dd430e20781291504820288c8c440d03875e0f4eb622b21c4b79c88093e319d103a3f14dba01149400),
  (0x389368a50c914726e4a4a293524e46c04804, 0x11807287810aa9857b165222229d7c2b11e80a115060b5c0e2324353dc17cec130213a8d4c956b9a0237a9631e18c62b0115d9728827297174167e3b5139795ad12ed7065e29fba60517d11ff077514c18e14d34093740041e2542328a0c1f4191d7026b3d414b262c15f9fd2c693eca003c722a396606662a8c3a950d9e2a2339f862d47a0d2915aa7c2b4cd5dc6d42b450e88b27dee24d055493c4573d45221fd17e9cd53d330605670381f23a3f15088320d106014a0be2641782162a1b74022928001bcffc779ff0a73fd),
  (0x46171ce2dc4ad546e5151886e11c31404805, 0x2304e11fac911108dca28fac5948888a75f53039428be893f74c0f014770a69a3e1201fd2430c09f12b40b8158120062b20388c95a25da604274ff83ba0b1b65060faa3b37c0e07e81e3910300d6005f602162a0409922928001bcffc779ff0a73fd),
  (0x8c2e31c5ad7712b555ea373248814920e28e8c4360c407a0d00a005, 0x8c0220bce4340e2c180c05c0e815aae2b6cad543986a912f151033aea86526710ad0420cd5513c759508f728f1b60581148742790584e83011a0d0f68601ee0663f30017d81c95c06dd008a4a0006f3ff),
  (0x4614fc1646000f, 0x4610887f669a51be99c24a68da4211008543a3f146f9159b74022928001bcffc779ff0a73fd),
  (0x230b8c716b5dc4ad557a8dcc9220524838a39454621b8360c402802403805, 0x1183e89c29a6a8307d7f4336a39a885fd4d0569151457b49f35e80602e05871e104e50569d1cbe7b098af682b9ae433ae980a0c20cc3ae0675320e9c1400bec03e6842928001bcffc779ff0a73fd),
  (0x46171cb61c5b894726495229228e514370c611c02403805, 0x460ac770a69a279391fd7ab84a0a1505850ea8da8bc54428d9b004d684329338504009066aa17cd440b02282831eaa11ee51e36c1a23185d07283616043a13c82c2741c20a140f500101aa602e30675db8103630186c20e8db009d4d86ad2018753087ca9506948a353257167e28bc14d5daad2d53e15a66ae005f610883203e6842928001bcffc779ff0a73fd),
  (0x230b8f5a48e4c929228e514370c602a02403805, 0x1183b9cfe5328968d612496e63c3085fcda21d1fa415998b54ced699e9224f537f5eae05073cea1b3baa36a2186cc09ad085040082c08a18567e1418f4344630ba0e506c2c00e1050a07a80080d519d76e040d8c061b083a36c002fb02641781f3420ed22c2928001bcffc779ff0a73fd),
  (0x230b8f5a851e0fbf519e0f40f805, 0x4611fa4399e0b54ced067b1224d5f19d75474843485084149400),
  (0x2bd5243100f02f, 0x8c15226182b4652c0874583002fb0392b80dba01149400),
  (0x230b8f712b50a3a9119e0f40f805, 0x1186a7a0e8eabf31d4),
  (0x46171ee256a2bd52451d4186c1880f41a005, 0x8c0f8a253364c7862a8faa003b53e0b0228343da0cc7e6002fb0264178379ff8a73fd),
  (0x8c2e3dc4ad470cb495e99252451d41a0d28a1b06203d02802403805, 0x8c1b8051c2146c09322533b09cbd22f0d0d6a8fd0a0d7d51e0fa8741e1417d11fef9d1452241581200621508094d4f9af4209ca06023a98af6817f36833ae980a0c20cc3ae0675420601ac00bec0e8fc50813240f9a106f9159b74022928001bcffc779ff0a73fd),
]
private def learned53 : Array (Nat × Nat) := #[
  (0x230b8f712ff169239324a48a39451301b06203d02802403805, 0x8c2676b547e91287021d0c284e7b863c991c5972abbaa2501e9682b331c29a6ad33d257e66e3441804c82f1b74022928001bcffc779ff0a73fd),
  (0x1185c7abc472648a3898, 0x1184ced6a8fd2250e043a18509cf70c779db8b2e557e66e3441804c82f1b74022928001bcffc779ff0a73fd),
  (0x1185c7b895a8b495e99252451d41a0d28a1b06203d02802403805, 0x461aa270a1b0264178379ff8a73fd),
  (0x2253bc214610c0, 0x11801200621505691210126a28be48985fc93706c002fb06d4cd4747e29b74022928001bcffc779ff0a73fd),
  (0x8c2e3dc4ad45a4af4c93f7548a48d014783efd4a28d01461b06208507a3080a0c003e02403805, 0x23002400c42a0ad22420251c517ce9f8d8b3fdb1a87ca956a99da250e084e70488ea98ee1de41f29a84a6c0e1356140d5291411d064fcc0c17544a69e8cda9e419ec482b33000bec0e8fc51cdbbe844190688301b74022928001bcffc779ff0a73fd),
  (0x8c2e3dc4ad24726495229228e5146203d02802403805, 0x11810a806cf2080947145f3a7e331cff83ba0b1c05a754e282004281e08be19b0281ee209ca0cf94581da9f315ed0af4d495dd5202c08a0d1478363700675d7c1d0ea7ea50cfcc6a4602431470887f754625ae543569001806b002fb03a3f14d18318d10600813243b48b06f9159b74022928001bcffc779ff0a73fd),
  (0x46171eb556929228e5141e81e, 0x2302b200d9e40711e628be74675d79470883fe0eefecf49058e0042c541be4561bcffc779ff0a73fd),
  (0x8c2e3d6929228e6410686e18a0f40f00f, 0x8c33d4851b95091aea18e4d5aa6760b0229125d60688c619d1e60e159000bec042c542928001bcffc779ff0a73fd),
  (0x1185c7ad75a48242c807, 0x460911145f3a2c8878ff83c21235d43a3f41bcffc779ff0a73fd),
  (0x46171eb494214728a8242c807, 0x1184e0911836384fa226df2428a44a138700c048344a676b56aac0c0358017d836a66a344180204c91b74022928001bcffc779ff0a73fd),
  (0x8c2e2dc4aaa4726495229228e514370c611c02403805, 0x1186a915d863096b9b31f5540301202bd56206cc5415d88b4eaa54183eaa0d0451d9be0703f48564f8c3aa8074e0a04ea75689d538da9c5ae680005f61f383389905e2928001bcffc779ff0a73fd),
  (0x46171aaf1491473fc1b8d60c507a0e8d3005, 0x23009f198cb816096a6746c04952fabd3cd31d7340b0229fd5d78968d94e51961a2318674798017d81da4581bcffc779ff0a73fd),
  (0x230abc324a48a39fe28a294370c618a0f40f005, 0x2309e6abceb97f490c67122060489056048018ac80e6ab8d33721a435c355c8ee2cb940c0358017d857e66e10b150204c91b74022928001bcffc779ff0a73fd),
  (0x716af49b98f1320ec10009, 0x8c07e6a732207d46908a75e),
  (0x230b8b712b4d1c19252451c9b94531e294370c618a0f404805, 0x230643a8a60c114ade2c10a406023039ab010127c25bce4c576998f0c557755e7f433d4766f81c0fd03c722005f60747e289905e36e804525000379ff8a73fd),
  (0x230b8b712af51c29228e6441e80f, 0x2307b418a93e19d7542010a8856820be6a254218ca3c314747e289905e36e804525000379ff8a73fd),
  (0x230b89360514c68c410a2080f805, 0x8c129a9f335dc29a6a8f1d47f6352fc842085671149400),
  (0x230b8b712b4d1c19252451c9b94531e294370c607a27c04805, 0x2306822a10d02157547f3d08677b49f872910756662a4f8402150bfa0d3486b86bc7a5c5972abbab2018090159c600a07b98ef390b17b20716144b5ca8c3ab10246d8005f615f99b8e8fc51320bc0f9a10769161b74022928001bcffc779ff0a73fd),
  (0x46171aff169a383405146302902a0bc04817, 0x23052f18fa9312496e7f4a345fd06abd3cd3486b86bc7a55f99b8ed22c36e804525000779ff0a73fd),
  (0x230b8b712aa8c92a452451c9b94518c02403805, 0x2301e607a81a17cd446230ad47769abb2e571756aa340d1fd7ab99f5063157fe0b02285d072a5836802839eea8da8861b30823710d0f6a503d40082980127050d571433aedc1dd5a2d12ed04d684140f01c69eb98ce88145f2c2836c44e364ad72df3fe5b88deab43678a88ce7e002fb08eccd8747e28e6ddf36e804525000779ff0a73fd),
  (0x230b89470648c82753e2514a18c712e2f04201505e02403817, 0x11819f146ccd0b64b63157fe24a978c68abad72df1da4581bcffc779ff0a73fd),
  (0x1185c72aa472c44c190f, 0x118574d6591006f3ff),
  (0x8c2e3dfe2824ea51417817, 0x11812dc5fcda092a6d416372e14d35699e90ed22c2928001bcffc779ff0a73fd),
  (0x230b89554648d929228e6415129028a50c878c718802403805, 0x2308f721ccef5aa6767f2995126af8924b53a4744428e6c5809e41d0ea7e6352feeae5689d538dab846f56ea033641604513ed5c300f70251f14f73dcb0e7bb4e4f741a1ed0663f31147ed064c26088558040698140f7105650049bb00714901e78f038b2c2ead001359f06ad201158ea005f60736efbe70671a20c03b48b0dba010454012928001bcffc779ff0a73fd),
  (0xe3dfeaaa5a06d0a291b28631ca089718a0d004805, 0x8c0f706065fc3568f82c08a174e620205500937601051e0d14782c8f7c11316826b4918090c0601ac00bec04099208a8021bcffc779ff0a73fd),
  (0x1c7aaa5a06d0a291b28631c4b8c506805404805, 0x11865fc160451807b80d0f681ab47c0406a8ba3740206c6005f60779ff0a73fd),
  (0x8c2e3e2daaa57a6d14214523650c6394112e3141e02606802403805, 0x11823012c719b7f17940c43cc6ace59c0a68b2a3a1190e63e12003452818d1bf1813e69cc6e5055a6a1235d431c9ab54ced12a0a8266ec027578e0cbc5c29a6ad33d27f7576b3cbb1689d501806b002fb0f9c19c204c90454012928001bcffc779ff0a73fd),
  (0x461888e396c38b712b55c32bd418604a08291420980f009, 0x8c10e6232cdcc6643a8a60c114ae22c138825050a7f17d2f148ad529203425702da1930213a8ccaf91890a235325002fb01bcffc779ff0a73fd),
  (0x1185c738b712b55552d357aa10c820c28a31ca082904c07804805, 0x8c1172752de1b390eacb12a5696db174941679271668aa6d62fc7bc55d188aaa7eb37539c36632ccd451f688c86e1654741a022816d0b892a5e46e680b5eaf84f563c41349886696e14d34f643397e8667f569218ac9000bec0a505f2928001bcffc779ff0a73fd),
  (0x11862db8b712aa95e9b4508648d929228ea894814523650c878c707802403805, 0x230c5498d1571254bc8deae11c8d682c08a300f707b9ee5873dd8687b40d5a3e2e83940406981051e01c52409eafd689769ff07741636cb4cd5dc6d5e8243fa01808c251f141c3818323ae0381fa4fb2806662a8c3aba33a35c63c3155e9a90017d84220c868c18c4c82f042c5408a8021bcffc779ff0a73fd),
  (0x1185c6bfc508514d70c735825c6286a3500bcd3005, 0x8c189ca029b55982c0924b67e01dc2d85e4ae078102c30335d680205500828f19d1b00472e209d845395283832f157a79ae14d34769160454012928001bcffc779ff0a73fd),
  (0x230b8d470a10a394535c344639ac28225c629a805e024d3005, 0x23061898ea5e2046fc2492d4093763f0f5816027809ad25fdd608684ae1da458115004779ff0a73fd),
]
private def learned54 : Array (Nat × Nat) := #[
  (0x8c2e351c28428e7f8a29ae286344639ac18a0f0291a801269803805, 0x11838b92c4600266ec6fe2ee048dd13f7182bd3cd70a69a2eb47ccc10e3fa3df114ec01a9ed45951d06808a05b584090fe8060230947ca070e060c8eb89f65001e3911998aa005f602162a0454012928001bcffc779ff0a73fd),
  (0x8c2e39c6b89554af1422003246c949147544a40a29ae286344878c73580f0291a801269803805, 0x23081abf00ee51b33440b0c5393dd0947ca064c260885580406982c08a315e6e0503dc0937601051e01c5241a1ed4c664118faba038b2c2ead001359f06ad201158ea30eb0c4b5cf1fd0cf5a25dab5cfc51baad0017d81cdbbe264178dba010454012928001bcffc779ff0a73fd),
  (0x11862db8b712aa8da2843246c949147544a40a291b286344878c707802403805, 0x4608c04b1c5cdfc85ccc17b230b6a15c69a59a2b4321a8ab51af7065e29cd846149a42bd3cd70a69a099bb0121fd3fbabb0275780301189f6ae094d4d1875740e1c0c8a3f698f0c20675088dcb7d1c9a7acf2ec428dca848d750c726ad73d75a2754e36b10ff83c21d1ee5aa676894380281e01ad03d34cdc909cf70d21ae1aae47141b64e2cb955dd600017d857e66e8eccd9f38339a30631a20c0264178dba010454012928001bcffc779ff0a73fd),
  (0x1185c7ad77f89d463829, 0x4611b941569ab4cf490c72686f3ff),
  (0x46171ce2dc4ad57f8aa9c32d3472a10c921e418514ba86e18e5046282953807804805, 0x1183e2a2d9a535317b6ae5ce9fa1f1aa792170f1f11b53060427412d5fa2f05346a64a63c3095daad2d73401320bc525000379ff8a73fd),
  (0x230b8e716e256abfc554e1969abd470ae942137520830a29e30dc31ca082904007804805, 0x1183e422e99736917c3bde4adabca53f30f1ef157119d10a60728c6d580f014707008c3e18a0061fd0223f612de72096afe209a498f0c50300d6005f604c82f0409922928001bcffc779ff0a73fd),
  (0x1185c49b432451c9b94523602403805, 0x1185844d5723b8b2e5577590ae4288c07912352dd46f58e82c6d968976ad335771b58ca6ac01442898ac0b54e5e567fc1e0f03a817274f1346ace0cbc50e8fe81c0fd03c722dc4cf16a99db8534d6796cc30acf9125d613ebab7f575e1b2e2c1358f83bac55060faa83bf94776d140e9f219d3c33b99c62d5b4593ef362542e24d055193baa92785221fc005f615f99ba110641a20c010b150dba010454012928001bcffc779ff0a73fd),
  (0x8c0e39c49b45285149397523631c14809, 0x46186e303128a94bf21f9a12a7343712780aa2d1da25a4149400),
  (0x1181c73895a26d14a14728a49c8d94318e31404805, 0x4613425519510fe239271c32eacdc6f9db2bd3b5950855a8f0aa3dcf721ab47c5d0728126ec020a3c09eb28b93a78323ae03c7223331542162a0454012928001bcffc779ff0a73fd),
  (0x1181c738b7126d14a18328a5d48d809, 0x8c31290fcd0954c19149400),
  (0x46071ce24da29428e5149391b28631c04805, 0x230c6b0d6ac8199ac051c219549a0b89acc49c70c0c0bfdbe76c82031751e154601ee0f73dc8326130442ac02034cb95900126ec01c52409acf8356900c3acb59e66037c8acdba010454012928001bcffc779ff0a73fd),
  (0x38f55651ca28d118e0d008805, 0x11835791299d8cd8d60605fe728ae96a9f10d6ac804061cb23d55c48721470861a20c037c8acdba010454012928001bcffc779ff0a73fd),
  (0x23038f7126d14a14728a46ca18d118e0a004805, 0x118648c0e1c681f8d5187182a9ccfa1f9a138934155359cb3c2b0c03dc1ee7b9064c261ab47c110ab0ba0e50101a65cac800828f00e2920300d6005f60204c90454012928001bcffc779ff0a73fd),
  (0x8c0e24da29432451ca292723631c04805, 0x4618c159e5d8a0c1f61f9a12d13463030aea3ad49545a3b44b4818567c18ac9013d67b8dacd281d3e33b99c5282f8454012928001bcffc779ff0a73fd),
  (0x8c0e3dc4aaa368a50a29272361b804805, 0x8c3246070e340fc6a86ad201871827bbca167c4a97309c3030dca94bf15399f43f3427126820601ac00bec0409922928001bcffc779ff0a73fd),
  (0x46071ee24da29428e5149391b0dc31804805, 0x8c087e2e2548e70d4940c164ac21e0503dc5d39b01c5640246d80e23a01d5d4c3522319dea68240a2219ac1229203a8634b4c3e006d2a0569120406148349c4517c90a0dad13d56c268d4d1299d93706d5aa7c4a94c6d539c38c04845961c6e2439154d6881806b002fb06d4cd5088320d10600858a81026481f3421b74022928001bcffc779ff0a73fd),
  (0x11816cb895566d0c914728a31804805, 0x2302148809351634ae4c2fed2b087082728038ac8048db01c47403aba9315fc433bd512c20400da5404911228be48506d689eab6138d8c8dcb849b836b7f1cb54a6370a4fc1539c3a8f0e17121c88eccd8da99a8e8fc51a20c010b1501f3421b74022928001bcffc779ff0a73fd),
  (0xe24da19228e4dc9494526a49c8d809, 0x230d6617309c3030dca94bf15399f43f342712682aa6b4d6b9fa38dad20d9e2a316b422fd6480400100752ea4c24400bec0df22b2928001bcffc779ff0a73fd),
  (0x38b554af51c19128a50807817, 0x8c08542f9a344049f1061a5316028a84318747e289905e36e804525000379ff8a73fd),
  (0x8c2e39c5aaa70c8e0c9145284260630c402802403817, 0x8c0736fcc86c856712b4d0c31527c9f2534402151641ee17f41a690d70d78f4b8b2e55775aa030120413948567193f202a162f64281e001e77f5a25da63bce4517cb0a0db113d5747fcb7000bec2bf3371d1f8a6dd008a4a000ef3fe),
  (0x4615481b04285918003c83005, 0x8c1b284504713ed4d0305ad),
  (0x230b8e716b5d6aaaa44ce1908192548880a398328a5084c0c60d83100a01f01201c0b805, 0x8c31ac0c0470191d88ccd77229b1835ab410654395c7472b40b8036b5c652670569154ac21c0b0228515ec9043496fe40c1a28f02c38f1061a35423dc2f867c6024697d00743a13c82c2744139422f05346a64a62bdcd6b9a0237ad622dea20601ac00bec0409922928001bcffc779ff0a73fd),
  (0x5aa841102314b0330ae81421002483005, 0x8c31ac0c0470191d88ccd77229b1835ab410654395c747),
  (0xb551ca37324880a3c373c045c3610c1880f48401f02403c83005, 0x8c015a61a41c3ac4183841722dee45f15082c5ec8a29150acb5a0c047000bec0ef3fe),
  (0x230b8e882e2d6bad5554e191ca10324b3d5222028e60c360c407a0500f8120120740b805, 0x8c0a9662bdcc416ca116bbd22b5b49f25344021500c05c2b75b277af486526725610e058114410d261a908b7f2060d147841868c8516caa11ee17c33e3012350e84f20b09d45e0a68d4c956b9a001806b002fb03a3f14204c91b74022928001bcffc779ff0a73fd),
  (0x38b57a8e1521912660ec07817, 0x46093e315ef22010ac8b20b9061a554218c264178379ff8a73fd),
  (0x1185c7441716b5d6aaaa44ce190819259ea9110147306514ba8d01301b86306c1880500f80903a01c0b805, 0x2301cdbf321b2159c4ad3430c549f27c94d104e522010a8fc7c397041b2c83dc2fe8355b8891a66e43486b86bc7a5c5972abbadc018090159c602c5ec8388e803cefeb44bb4c779c8a2f9613d5747fcb711bd6d930fc42835b004037c1d3828017d857e66e3a3f141e1991b74022928001bcffc779ff0a73fd),
  (0x46171d105c5ad7710b555522670c840c92a444051cc19452ea340370c60d83100f80903a01c0b805, 0x1180584821a483663d5421ee1420040406aa0cbb314175245af0c081b183a36c0275bab34a49487b5096f2e1d1f8a3441801f3421b74022928001bcffc779ff0a73fd),
  (0x8c2e2d6bad570c8dcc9147306344370290120740b805, 0x4604e413d58e1282854162229f04e2f151028200481075baa0dd419ec63293382831e8105304b170c0b02281b32a83abaa208692dfc8183451e1061a32145b2a847b85f0cf8c048d43a13c82c2740c0358017d80813241bcffc779ff0a73fd),
  (0x230b8b5a68e0c914728a3446302902a0bc04817, 0x46081a31188e1e8f30811bc8be68d20c34aa83be95d972b8bab57f5eaea7c138cfa8318abff4b06d0ea8da8861b30823711d1f8a39b77cdba01149400),
  (0x8c2e3a20b8b5aee216aaaa44ce1908192548880a398328a1b86306c1880a40f80903a01c0b805, 0x2308682a01073f91b242aea84b5ca83a7050275c00e10500602402c08a0ace321a1ed42c5ec8503c0145f2c2836c51b9a02d12ed5ae64a7fcb691ad6f8cfade2e6138005f604c82f0ed22c2928001bcffc779ff0a73fd),
  (0x46171d105c5ad7710b555522670c840c92a444051ca286e18c1b06202903e02403805, 0x118017006d6b95bad919499c2f9a352b08710434920c34adfc8195083f22f053505f4415a454413942d73401457b262bce0091b602c3a846e5ba165510b878f83ab8c064f708d3c88c7917181ae10281ee0683e000bec03e6842928001bcffc779ff0a73fd),
]
private def learned55 : Array (Nat × Nat) := #[
  (0x3243100f009, 0x23055c1860ad13cefe1d160c0f1c60017d81c95c06dd008a4a000ef3fe),
  (0x230b8e882e2d6bb885aaaa9133864206495222028e514370c618802403805, 0x8c0c7a0d8580284008cfade30171802034c505a1172b2007563e038a4813d710140f70341f0076b8c35690042c5408a8021bcffc779ff0a73fd),
  (0x1185c5a9114a5042c807, 0x11807287810aa984901652223024480c0358017d80813241bcffc779ff0a73fd),
  (0x8c2b65c5a3832451cff14531e294688990dc3186283d03c0bc7c805, 0x1183220452b82bbaaf1254bca42ee4c75cd29c2fa3545ee8eccd8dba01149400),
  (0x1185c73885aaaa9c321032451d66a9128a46c370c611c02403805, 0x460a6d501de82492d4861158b01371ef5cc633a211b9a02d732546a13c33a3a04b46c9808c90144640b02281c2b20688c701809015eb94fe8682d12ed0491127fc1e04f5638a2fa2074a608747b14183f01051b541a0809acf40e07e90ac9f27d94030eb910f952aa310944a76ab54ede1f9a1389341002fb02641782162a0ed22c2928001bcffc779ff0a73fd),
  (0x2383243406101e, 0x1180120062b20569120711d028be584f55d0017d80858a81bcffc779ff0a73fd),
  (0x1185c73735568991b98321a57457805, 0x8c0a0c4f2bed220a822f0536f59ecb5c27d0e84f06f3ff),
  (0x230b735568991890d14057457805, 0x8c19ecde85410e83c2445063fd5804f2bec379ff8a73fd),
  (0x1185c73745568e4c914728a3748686a1842c807005, 0x1182b0cff83d36d4515a2726b5c14d17d7509e4e20941425e2914c0d74b7133c44a1bcb54ddd1a7d90ac0b454e0da88c1b0be7c985232826df2428a448ad02e056048002fb06d4cd4688301b74022928001bcffc779ff0a73fd),
  (0x8c2e39c42ab32451ca28dd0dc318628d91981a861005, 0x46067216c2e29105400415f37acc16b26a80d9944ce876940952090508d5aaf02504d99e8ed1711be27a3a01c2b200daeb6e66c68deba0675d683a530020a362c04e80d167826b3d0381fa42b27c9f6500017d852a0ca68c18c68830042c5436e8041bcffc779ff0a73fd),
  (0xdd2202ab44c648c197f17a2800f805, 0x8c021cdfc29d2b60b354add28200f16ce2d1a56caa706d2f156ed5aaf09b55b1b533536e804525000379ff8a73fd),
  (0x214aab44c8dc8d97f2302f40f805, 0x46010f86a20e95b0590f7b9141007),
  (0x117db994786c43042882, 0x2304a51f8cec6da69887480dfd8758d10602928001bcffc779ff0a73fd),
  (0x1c7374880aad13239324a94a39832364ccbf8d01304305e88202807c07805, 0x8c2718db2529535fd9f8c0b4ac21f0d6bbc4139418af3631e186b44bb62e9952d73253fe5b48d6bb88b20c0388e813f5db09ccf5b899e09905e2928001bcffc779ff0a73fd),
  (0x230b8e6e9101c42d55568e4c92a528e60c8d9331a028cea10c0b43644101f01e0240b805, 0x8c0358dfc39d29221b4501b51a06462952dab974082bf81712a516cfa5119bbc430f9281828b5437906938a25af01772125f1c780806f81236c07575225bcb9ad99c0e8fc51a20c00f9a101e1991b74022928001bcffc779ff0a73fd),
  (0x1559471a21b814805, 0x8c0a6004036c1d5d6a58f54),
  (0x230b8e6e9101c42d55568e4c92a528e60c8d8dd1a028cea10c1883646001f01e0240b805, 0x1182f645148a859af126126a159084402151b53351d1f8a6dd008a4a000ef3fe),
  (0x230b8e6e9101c42d55568e4c92a528e60c8d8dd1a028cea10c188364610c003e0240b805, 0x2302842521ac2795f6dfc29d17829b54fb944a1bcb5c27e2d9c5ad5377469f642b02d153836a2306c2f9f26148ca1ab7cc136f921452245681702b02400daf3002fb06d4cd4688301b74022928001bcffc779ff0a73fd),
  (0x1185b9aab44c46d189162be57457817, 0x4601ac6fe20a9494210f6c613cafb),
  (0x8c2e3a203885aaaad1c99259ea94a39452363746806e1461b0ea10c1883646606a184050340c003e0240b805, 0x23083d1feac35a2726db51456b829a2faf56e2678571d1d1286f15a05c54e0dab54ddc0621109e4e40ad22a4dbe4911d530ac0bc19036e128284415eb0a2bd93b8776450ed0cb53c8281b02f148a165510193dc19f2363035e8dccd8c00bec1b533552a0ca3441806f9159b74022928001bcffc779ff0a73fd),
  (0xdd5b7b8031a26086014, 0x1181ca4416711f8f4235e3c67f434d1d99b09905e36e804525000379ff8a73fd),
  (0x230b8e710b55c321032451ca291b18c02403805, 0x118110d468198b89523f0a9850305841601a521ac4ac21cdfebdcc549f08042a018090db4bc02b48945d3da145f2cdccb80ff96e237af617721204037c091b603aba912de5c33ebc8135a10a08010a0782199ac05f0cc90a1073a42160503dc0ed7186ad201875d832933c160452bb2e50d1478b34a486d7d30d8dc01ad590e2cf30602422a327a5421c4a449e21f87294708657a766aa6b9d658dc28eed50d9e2a2339f80c0358017d847666c3a3f146883004099207cd080f0cc86f9159b74022928001bcffc779ff0a73fd),
  (0x16cb7387ce211ca368684104a034, 0x460a683f987086c125b69b48947c58ba65463c30db99b1a950651320bc1bcffc779ff0a73fd),
  (0x8c2e39c42ab32451ca294321e31c04805, 0x8c0f947f434c4a618b6d2f035a075174f68c752f3732e046f5f2b5cc951a84f1ff078879db6dfbc3d0e778b7133c8641e8df0aecc03dc224d5e49dac02492d83568f8cd8d616c2ec4083b0e50790ba2b50581140c0bfc19309808154020a3c038a483451e0d6ac84b1d4e080c3964754a9eea8044c5609ad1c6024228f0e187e1ca51c2180c0358017d847666c3441804c82f0409921da45837c8acdba010454012928001bcffc779ff0a73fd),
  (0x8c2e351c28428e7f8a29431a231c6283c0a402403805, 0x8c35866b40f4d33721a435c355c8eafccdcdba01149400),
  (0x46171cb6620b8b470a10c91473fc4dd51145286344638a318a1481a01503c02403805, 0x8c0d02a7ba307f25c88c61a1254bc63c3195d972b8bafb05811463455c343da1ef24e0d5a3e08946967c3d0ba3740206c60e8db000bec09905e07cd081bcffc779ff0a73fd),
  (0x8c2e396cb8b7f8e1969a3832451cff18328a9cd500d118e190a082903c03c04805, 0x11822e5b390e9d4b798ba4a0b2c4adb590c2cf24e5696da7bc55d4e30818cb331f07b459a2a4464370b2a3a0d0115104d2416d0b892a5e5765ca63e855c5d0b0968d93d90ce0e1050121fd0017d82928001bcffc779ff0a73fd),
  (0x230b8e5b2e2dc43fc70cb4d1c38432451cff183544515399e3540294688c70c85041482003c02403805, 0x46132e8b9f20dabca4ef7929ef157319911104d255d972b8b6116d239e9cbcad4e1f99aa3f1114ebea3eb94364640fa88a0ac0900e01181201f00dafd572146005f611d99b1b74022928001bcffc779ff0a73fd),
  (0x230b8e5b3105c5b8870cb4d1c38446ca10c91473fc4dd511454e650c528d118e5045185203c02403805, 0x11822a8b35b62311555147d6ad4494c66442981ca538c20ae492d5d9728243fa1e042a3e0f69c5d7d80c046114ec02ca8e81d5c58388c80d148c1b3c88c0d7f29ec4a7f569240ad0c315920266ec0275f830eb8c192b181e38c3c0acc005f605282f842c5408a8021bcffc779ff0a73fd),
  (0x8c2ff0c927528a63d500c71782541202f, 0x8c25cae2ea355d7460b64b6118c343b48b0779ff0a73fd),
  (0x1185c72d9882e2dc43865a68e1c2236508648a39fe26ea88a2a73286294688c74de28c868a10a402403805, 0x230972b8af042cd6ceaec3195a68698ea5e5014da24ec004a3e5033997058114590e701131a272d390d0f6a6987154c0e529e3307f6352079dfc5d5a0026b3e51d9b61ab480c66410f01021f8208fc84206107e8140f71141f4076bfc9f6508017d847666c3ac1884c82f1b74022928001bcffc779ff0a73fd),
  (0x1185c7441716e21c32d3470e114219241c51cff1375446c0a29354e650c528d118e9bc518a10a402403805, 0x8c0d02a7ec007f266bfa4d11254bc32aa48c7672a90cfe128f94331f88110ab03399705811402034d3969c8687b50281ee038a485d5a006ad2031990407167c135a20c2c9f1158ee42ec056b96fa352dd002fb0115004779ff0a73fd),
]
private def learned56 : Array (Nat × Nat) := #[
  (0x46171cb54c918228a49c998a518e07c04805, 0x4619960186be20aca01d58f8126ec020a3c162f641359f0c20fd0281ee2283e875831042c5408a8021bcffc779ff0a73fd),
  (0x461888e2dc42d570c8d4c123318e190a082914209804805, 0x2302fd0f814c1609c4a72d4425050a8f1d02f148ad529203425702da192fd0cc005f60779ff0a73fd),
  (0x1185c73885aae190819228e4dca293524e46c04805, 0x1184d29ab973c5af8a6a639cd53c90b878fa8fae50d91901581201c02300c3fa04b60910cd2dfd5a4862b2404cdd8048dd05d68f93eca00d4b5e30eb8cb92b283056203b6066042791995f235325462428b5cd011bd811fd0d04d9028b44bb4281e02709ad3fe0f02836f84f5638a2fa27065e28747b90687b9af1e65060fca83bf96a9dbc3f342712682aa6be89873f940e9f219d3c33b99c62d7c0040010bc8a80601ac00bec2bf3371a20c029417c4c82f042c540813240f9a10dba010454012928001bcffc779ff0a73fd),
  (0x46171ce216aa3928a43c6386205207c04804, 0x1183c90c084f3551d051d6a28d4c94365c597e755538c208746196b9a03893410741bc078e447c2cd20ab4e55168e0414846159f10ab582928001bcffc779ff0a73fd),
  (0x230b8e5aae18c918228a49c998c70d82102d03c07405407809, 0x8c1b7ca0bc70501e029e68171268214081c7f314aa862b00830808984cbd6950159960d91920c9ee01f3420454012928001bcffc779ff0a73fd),
  (0x1185c738b7108e4c190f, 0x46109e46a64a8747b96b9a02a0efe5aa7c2aa4efca4a0006f3ff),
  (0x8c2e39c42d570c8e4c914728a4d4938c70c407c04804, 0x4601826f9e1e9298085809a37f0cb27d052120a11ab55e18e7c5164fa2279f604a69e8326130102a835ab20662e902262b28e10caa4d05c4d84181b074b1d9c0c04594661606ad1f0708282e8dd0411b880c35f0b16460eac7c0937601051e04f60c4c39fca074f90ce9e19dcce3a3f14736ef89905e0858a837c8acdba010454012928001bcffc779ff0a73fd),
  (0x2d5556648a386e18c36c14009, 0x8c327c05067c6732b8b843c17c7820d98f4a06098508010186be2eacf1055a60a0b4207563e0414782162a1b740208a8021bcffc779ff0a73fd),
  (0x16aaab324834680db19c0f007809, 0x2300cf81593e17c7822e10f028400940c131417522eae90dba010ef3fe),
  (0x11855599246a50c6203d1b205007804, 0x4601ac02830c94980dbf86580e2b216026863bce024142356abc314e50279cd8415fb0ba5572e0a760403802c5ec93e82914522a2c9cbc2b48d0b843c1cdbbe2641781f3421b74022928001bcffc779ff0a73fd),
  (0x46171cb5555a3732451d66945284374b90db19c3108281401e0240b804, 0x4601ac6fe196949aadab9741ce55c8b67d286c108c779c2d50de314e5110c3e512803882548419ae85f1c780807017a1270b17b21397945148a8a08010ac842140f045f0ccb5b3381d1f8a3441804c82f1b74022928001bcffc779ff0a73fd),
  (0x324294670c418405006016, 0x1181f60190c209e2840083a81208e42c5ec85691207cd081bcffc779ff0a73fd),
  (0x8c2e396c2d5556648a398359a5146e8d01b6338620d918403c04804, 0x8c07ba4fb8345910995c1dc44a1bc0106116a9bb8327d64460d815a45429194136f9214761c0286140ad869027442e1eb20e2384d67fe99affc1712a4506c30091b603bb0b41613a8bc14d1995f23532536a66a3441801f3421b74022928001bcffc779ff0a73fd),
  (0x1ba2d95568e4c194513025804804, 0x2300cc81418417ca90010750080700827280246d8163528c579b0327c50757325f3ec8c7861a3509f1d1f8a2641781f3421b74022928001bcffc779ff0a73fd),
  (0x1185c73745aaaad1c99254a51cc1acd28a46c6e8d01b63384b0c41b230804804, 0x4602130083082c8f740ad7a93ee0d6e26788943796a9bb8ac0b44460d8450ed029194136f922b8e8e0c9f58514890123612b40b815812006d87a2f0535af62025bcb800bec1b53351d1f8a3441801f3421b74022928001bcffc779ff0a73fd),
  (0x46171cdd16aaab472648a398359a5148d86e18c07c04804, 0x118687c091b403abad4b1ea833ec4413d85094d3d198ba40c0458356900dafa61b1b8035ab20612c58c04845464f451c2180c0358017d81cdbbe1026486f9159b74022928001bcffc779ff0a73fd),
  (0x1921482083402a, 0x8c035c02890c2b48a98af94),
  (0xa15520a51880f484004, 0x4605380201c045bdd82c5ec8ef3fe),
  (0x386324a90670c407a050341081800240b004, 0x1180ec48a6ca0327d7104e50206c4cc57ca0a3b144f8654a08d583e0c989a1940503063a3f141e1991b74022928001bcffc779ff0a73fd),
  (0x2d5420649102311483380a25421030004804, 0x8c048602848c403eb84e5e61410020c8ec4643610503c1229b188335c86c6e615c0ef020a90209ca02b48a98af941d1f8a6dd008a4a000ef3fe),
  (0x8c2b55c323742064952220702515188ce1880503410818007c04804, 0x8c1ee44594e0be38f0100e00b17b228ec59290d6015b1507743e099bb022a008ef3fe),
  (0x1185c73745aae191ca1032451cc1acd28a49c8d86e18c07c04804, 0x11835d1067b197a1274b170c139794675d4826b42143282151980515ee116bc10b06dc0e8db009d8b8cc5cf0f4798199ac01808b0be68d0b8d0c1ab480821a49066aa6fe40c30964d508f720b09d43a13c87ca9517829a35325546212b5cd016a9dbb8934155362439b77c1f3421b74022928001bcffc779ff0a73fd),
  (0x461522514bf0a50b60ec0f809, 0x11806140511e8141950af5ca3c0729c49a08041e2530b2eaa162c5f2bf93eca003c72230af642162a03e6842928001bcffc779ff0a73fd),
  (0x4615465146281f, 0x461341711a08aa162c8564f949400),
  (0x8c2e396bad5554e191ca374206489caa328a46c670c402807c04804, 0x8c362e199ac45f346a1f2a545e0a6dfc818833552a31095ae680e24d04a4a000a73fd),
  (0x1185c72ab44c8e55414728a374be0850280242a806, 0x11836e4ff83d36d4515ae0a6b43fc1177069f8e0c1407804f8f74281038b22132b83b81bcffc779ff0a73fd),
  (0x46171ce216ab86472840c914728a4d49391b0c407c04804, 0x1182004281e08a05e517c33205061002d8e0dafa61b1b8051c21954d8d84e12719875c5eb4a8193dc06ad201876348943796a9bbaa107e54e0da88c1b1417d105232826df2428ec642c38f0827280246d862bce0be790170f1f0757180e23251a92298f22e303630b2c6e14776a86cf1518b612dccd8cda99aa950651a20c00f9a106f9159b74022928001bcffc779ff0a73fd),
  (0x8c2dd5c42ab6de514860c40b40a45083502807c0980f, 0x118110d290d628d0336ff5ee7e1ca4c539408254817c3322e25480a0c214055712d72a0107505d39b03ba1f1d1f8a0f9a10769161b74022928001bcffc779ff0a73fd),
  (0x4616eae2155a0028e514528a314207c04804, 0x8c1ea833aea52c1b403a36c02763c09ad0862315822613064fb0331748851cc8100e006022c030121b697801e77f0b17b21ab4802b48945d3da184b163012115087143f0e50300d6005f611d99b0d10600813240f9a10dba010454012928001bcffc779ff0a73fd),
  (0x230b8b5a68e0c914728a344630a302a0bc04817, 0x1186b80135a10ef3fe),
  (0x230ad9716b55c32d3470648a3937522514c78d11461b05e0150660bc04817, 0x46061b044c68233a315d972a981ca53cd02e2ea34780cabfa5d41fcb702d96d85f2db8cc7e2128f940ce65d3969d3832f13fa1a08343dd4183f2a0efe219d3c316c806883009905e1da4581bcffc779ff0a73fd),
  (0x8c2b65c5a3832451cff275522514c78cf0d82f00a93d0660bc04816, 0x8c0394a618d078cb1823b005765ca24a979c5d4698fa8c16cb6c312d04130e7a9e681358cfc251f28020fc0fe5ce7f4ba80c8eb91d99b0ed22c36e804525000779ff0a73fd),
]
private def learned57 : Array (Nat × Nat) := #[
  (0x230ad9716b55c32d3470648d914726ea44a298f1461b0508150660bc0489d, 0x46197134cdc8e2cb94625a12bb0c604f52608984cc76a58327d8129a7a336c893969d3832f13fa1a0a0c1f8d7353aa06aa274d1c419a345f0ca015b211746e8503d44675d4916bc00746d8afccdd1d99b0e6ddf1320bc0f9a10dba010454012928001bcffc779ff0a73fd),
  (0x230b8b5265145082106627403816, 0x4601e91e039442b3f94c2ee2a06aa198fb0419a34190c20be19407cd081bcffc779ff0a73fd),
  (0x8c2e396cb8b710b55553865a68e0c92a436451c9b94514a28c620a103e0244e804, 0x460548104e522fe834fc7a11a435c3fa1a0e2cb95503552bbadc20caaa4c3f10a0d6b015b240711d0a43da8c779c8ce53512d72a312cf8020ea0ba73607743e099bb009d9180c35f05874c0403801808b18cc8203cefe162f654766d86ad201158eaafccdc747e28e6ddf1320bc3b48b0dba010454012928001bcffc779ff0a73fd),
  (0x4426eae218786e18a0814d01f, 0x8c2438ad1696297969647a461e39a8c474d472cb86f3ff),
  (0x1185bab8b710ff11c38432451d5130f53c5044b8c507a0800f807, 0x8c11a00e08c85910a80a2481e0394a66c98a07a80b893419de5c2024f84b79c98ac0588269263c3195d972b8ba0b4e5e5620ae48365c58e8fc51c95c0264178769161b74022928001bcffc779ff0a73fd),
  (0x28a0f00a01f, 0x118687c13376045401),
  (0x8c2e39c438632451c9b94526a49c8d809, 0x1186c8d478e682c3a631a2aec39eec1808b1ef24e0d5a3eb3e1e85d1ba013b28281ea245af001dd93b832f1128f947f43414183f29c610618eb0010788191d72a1b1a1f0b0efe96349f65001e3911998aa30ec9551884c3f342712682aa6c7cd887fad12ed145f2c2836c44d1aa09eaba6e65c0b5cb7cff96e237b1d0c0ace0703e401d82a0f08e5a66ae8eccd9088320a505f1320bc10b1506f9159b74022928001bcffc779ff0a73fd),
  (0x230b8f41a5146281f, 0x4606e55aa676851649122c5149400),
  (0x1185c7b705a88e4da19228e5148d9fb18a0f00a809, 0x46133b5aa3f48950490e8612bb0c731cb78256af0182b10020f903b654aa438d6578620b1c459df78753af5873dd9eaf9a4118441ab47c515ee0ba37418967a1607546d78e940f5104cdd0010788675d28323ae22d77e078e446662a8d10601320bc10b1501f3420df22b2928001bcffc779ff0a73fd),
  (0x1185c7a3932451cc8acc, 0x11843811299dc273dc5aa3f4e2cb950e8612bb0c757e66e3441804c82f1b74022928001bcffc779ff0a73fd),
  (0x8c2e3dc5b88554e191cad0368648a3a834ea60d0694523650c518cf0d83105e0280680546001f0260bc04805, 0x11807216a8f9a1439f1e0204870419485491d2d132159fa32e6cc4a3e298fb2c03cefe27ab1d4183f2caf0c541dfc753af8865ad8c4b421a20c01bcffc779ff0a73fd),
  (0x1185c7b8b710aa9c32d2472b40da19228ea0d3aa0d28a46ca18cf0d83105e03c02a3000f81305e02403805, 0x8c03b4410d24816212a0ef553e09ca46a743678abaa36a2186cc31148413d968a0801300f70140f04675d28323ae1b1a4a37c8ac779ff0a73fd),
  (0x1185c7a3b472648a38ce12c0f035034, 0x460f5d3a9e1833aea565d960a080131cf8a679f7c283d90ef3fe),
  (0x46171e83ca38c61460f00a809, 0x23099dad51fa449ea6873ba0ea1b390c36604d68433aea4a4a000ef3fe),
  (0x46171ee2dc4370476aa9c32d2472b40da19228e834a291b2862948c86c1882f01e01503e04c04805, 0x1180d255083f105941505b7c286cc03678a8c4156044c260cecbd066bc094d3d19b65c9cc8cd405368924b70581141a28f03d1e60c047517f3681505a00a07b8080d50080020601ac00bec0e6ddf0813243b48b0dba010454012928001bcffc779ff0a73fd),
  (0x230b8f716aa9c336e32451ca28a20780cc04804, 0x11865011299d8be68d5aa3f4419aa90e83c2cb07f5420fcae3761c59d29fedb9505b7c5eb6b95d6d93e70672928001bcffc779ff0a73fd),
  (0x1185c7b704768e4c914741a514518ce0781a80a809, 0x4606e55aa6768518c51231502261318b6600cecbd066bc094d3d1cdbbe6dd00822a00949400),
  (0x230b8f710dc16a23b554e19b72d2472b40da19228e834a291b14a1b06203c02a07c09809, 0x230cda01596917cb6e3169e1489480947c56aa656831764c78612b90a3428dca848d750e354b830b4540d54b54ced393dd1807b820cb9e891744191d70cdb331436641a12b8161d30301160076622e8dd0a07a8916bc3546212e24d044c82f0ed22c2928001bcffc779ff0a73fd),
  (0x46171ee21b82d4476e19b72d24726d0c914728a46c0a809, 0x1182004281e10a1b33190d7c33357c3451e1d2d1839cd58363701129da0c04845961c651c21954d9a2cf12d1457b87b44702c5c420acd003b5c61ab48061d959f8c0a1046e2040d8c1d1b601806b002fb03a3f146e8308d10600813240f9a106f9159b74022928001bcffc779ff0a73fd),
  (0x46171ee21b82d44768e4da19228e5148d8640780a40a009, 0x8c027e6638b95e9e60b06af4b1180e2cb943335d37f1ca57757ae0c719478da8947c5505e3882ad34c7861273ac653d8949c21a10c726c593e64399e8e24f89fd5a493eb4520568642ad10121fd2a93b45aa67630eb8c0107c80c046281ea0313c5512a0a81db280083a40c9c001c3808ce7080d8e0a005f604c82f042c542928001bcffc779ff0a73fd),
  (0x8c2e3d6a3865a48e54219259c51ca286e18a0f40f007, 0x460e4d5aa676862ed5125d620d28f19d1daa46aa81c2b219f25301809063ecb02bd562cad1840d98a74b311058dca72f2b7065e2005f602162a0ed22c2928001bcffc779ff0a73fd),
  (0x46171eb51428c5, 0x1183310e968c20b1bb5960fe29417c379ff8a73fd),
  (0x46171eb51c32d2472648a39450dc3141e809, 0x2308dca0bb2a4e5e56076cddc1978a83b3859a22e781d40020f101e3910858a81bcffc779ff0a73fd),
  (0x46171ee2d5e9473fe33c1a033, 0x8c0b82251f150a37298f0c65aa676a81aa9122e89065cf1320bc525000379ff8a73fd),
  (0x8c2e3d6bad2472a0cff8c406807c04805, 0x8c0736fcc88885677acad1303cefe251f144f56118f0c23fe0f07484290e8fd21235d1320bc1bcffc779ff0a73fd),
  (0x46171ee2dc42d257a8e4a3a833fe9d46786c1880f40f809, 0x11833f950907a90f6a83821a428418675d61d2d5f43a3e4894ced6ad9d8021160636740c8eb8a4a0006f3ff),
  (0x230b8f718afd1d99254833836034, 0x11817790f9548305c939cd58b547e95c56d8740ad5961e48743b8bc55b986ab833cfbe279f608a3f81807b8002fb0392b80688301b74022928001bcffc779ff0a73fd),
  (0x386324a906d91618420c60009, 0x8c1f4428a449416cb8560481410020310a8281e08017d81d1f8a6dd008a4a000ef3fe),
  (0x230b8f71689dc32bd324a90a3a0d28a338621050760d40a009, 0x1183e894183f0a3b0e01430aa81aa80acda10668d17f67c2025353e6ca082728315ef245aef88a1d98d8dc043e4e430120ca384281806b002fb01026481f3420df22b36e8041bcffc779ff0a73fd),
  (0x8c2e3dc638b710afd1db865a4af51c99259c8d4a3a833fe9d506945236260360c407a0500f809, 0x46042a17f3682025340a0c227cda5018090010750413940569120b17b262bcd8517ce98f0c23fe0f0301230ee1dd21d1fa428dcab54ced12d9f902744359ed85c2f181c37f16e3b706767a336cf0d8950aa31090300d6005f615f99b8e8fc51320bc1026481f3421b74022928001bcffc779ff0a73fd),
  (0xe2955b8657ab39109311467781e8c20f8050651ce, 0x46042c10129a030120880dc27cda50ad2240a06d4413940a2fa216505262be34987ec00420e505b4c4fb6a8ef5e72a6da8311b52005f60dba010ef3fe),
  (0xda1a232449c8d809, 0x460134160bfc0084849f4148482840631ac2c9f444f3ec0323b93bb6822820049740b0503c10f479833357c6435f0be69e3a5a30730d28e73560d8dc01ad59087caad129da0c04845961c651c2196a9f12a9341713680e2ce955e9a92332614e6466b3445d5dd521fcf48501e967843d44b5caa0acd003b5c61ab48061d9c86cb8b07766c18ac9013376013b3546e5be8e4d3d6b9ebb6d3a85a26cadbcf45699e838db2970a6c317cd99c3d6a1330b62861b649c8d09a929145a650300d6005f611d99b1b53351cdbbef9c19d4a8329a30631a20c029417c4c82f0409921da45837c8acdba010454012928001bcffc779ff0a73fd),
]
private def learned58 : Array (Nat × Nat) := #[
  (0x46171e514620c3, 0x23024620accc428dcab4cf496a99dbfa4864489060601ac00bec0409922928001bcffc779ff0a73fd),
  (0x230b8f5a4648a39451881f429815, 0x118239c1c20e0cef53018090753c30e73561def8c0ad224b2c1fc515ee282dbe0b0e38e14e086d7d34270e028e10a894ced6a8fd21d0784460d87fb6e09b6d68a07fe183686b3445cf08669fac901158ea005f60da99a8e6ddf1a20c02641786f9159b74022928001bcffc779ff0a73fd),
  (0x1185c7ad232451c3607d0a60840a81f, 0x8c1a74e0cbc5398dca8307e5a67a4e14d3550d8d20bb2a7f4f0c30ed10a186d8d10602928001bcffc779ff0a73fd),
  (0x8c2e3ca41450d83141081f, 0x11834e9398dcb833025a67a482eca9fd3c306f3ff),
  (0x38f5a8a1467835, 0x2303f21d04a741a526b2c1fc0c0358017d80813241bcffc779ff0a73fd),
  (0x8c2e3d69148324518a28dd1a233c3605306a0840a81f, 0x8c11921b3c54c093e0c4ea655234909ce09c49c2384dbe50768e0e10444b5cc98f52c018090b4c7002b4892252744160eeae3761c59d2aa706d4460d828af70ff6dc17adae575b644db6b41d38485871c140ffc306d0c61da30017d836a66af9c19c769161b74022928001bcffc779ff0a73fd),
  (0x8c2e3d6a2d244aaed112b941831c3600f, 0x11844fc99ce54273187c07fc188c09c169d0248610406029cc6e4b98dd0a505f08a8021bcffc779ff0a73fd),
  (0x1185c7c295a48955daa241831c1480f, 0x118672899ceb862b2414a0be1bcffc779ff0a73fd),
  (0x1185c7c295acb4954225576ae55120c18e25c1a80f, 0x46086c119d0409228d0e8fa1331472196c65cac8013da5045401),
  (0x8c2e2d519b018e48c29815, 0x11822688677f025552),
  (0x46171ee2d6b3875a48955da225726c10620a0de31c918970d8314971570a60d40a80f, 0x8c1d02233a54998a327f1804e5a74f83981c198c44131784f696a86d31585732a73887ce0ce1bcffc779ff0a73fd),
  (0x46171ee1d692bb270ae4c1129360510638a30d83145d9570a60d41081503e04c1881d, 0x1180ff9f08c002486d4fe284233a0c9963d08a2c73f62d69cb4e95396a38331971369a4b13d9001aca021c15a7692821108060230388c80d97180e94c8541718740a412de602535009a85b920dd0446b8eb54ee5128c52210953dda68a9425d052caacf2ec5192daa3b37e129b028308070e6c2005f60da99aa950654220c8264178769161b74022928001bcffc779ff0a73fd),
  (0x8c2e3dc32d2304830a20c71461b0628bb0a6084098af, 0x8c1e0cb2c884ea2033e03fe01808c0e23201243686cb8c119d020e94c89963d096f30114eda4d42dd013712045114112cc88d71d698dc9fb16b44a3149cb4e8f769a3832f159e5d6a0cba8ff83b8017d836a66a264178769161b74022928001bcffc779ff0a73fd),
  (0x46171e6489486c2ae1f4298350420540f804, 0x23043688ce832658f4092295509042a72d4114ee2a325b544289b893c14fe2f6e1c739548cdb52da351cf22432d78b959045b35f588a32099bbe122479bc0cd41769ee16d380807001a2bc6ae5ce161c6c5c3feab79be05c5c4d534c0b7694ab8d2e145f242836b45623918118335e3024dc1ac627508c2ca21813aa2f9a3c5e19a943b481b5e3a51c8d4677a90ccd5d28b68ab44ea80c0358017d836a66af9c19d0883204099207866437c8acdba010454012928001bcffc779ff0a73fd),
  (0x5ae8949aa0a18e28c2980f, 0x8c10da090ff046740a8f13d),
  (0x8c2dd1b9a275528009a88f17a228ab815, 0x4609c13f5d288b3975b697837c74c8ba77893b0921e3a028ce83),
  (0xdd2202a63e01b035157, 0x8c1cbb174c7516525b6ad37),
  (0x1185c73745ae89d54b574004e11a9295466c09aa0a0de31c519700d82f4ab85302a03c18811, 0x23027c2861c42595c4e1c748f46eda1cee659e1547bed4c3425702c0942db4681d0291a96d18a8294129a8116cc721f8a7026b5e26a172a9425df01ff10c40251c7f80921b446da93712d04476a222118c0c0358017d836a66a264178204c91b74022928001bcffc779ff0a73fd),
  (0x8c2e396bb8946aa8cba90f18a2ecab8ab, 0x230508a2ce5a210940873bb16b8862861c45192daa3b37c0c0358017d80813241bcffc779ff0a73fd),
  (0x22245d6b2d5cf88c3, 0x11842a947249acf33287a6d00601ac00bec2950650813241bcffc779ff0a73fd),
  (0x1185c72d75a6d65aba2246aa8cd81342e01b0628c317655c0781d, 0x230249c3d36951e39cdb45c5a96d1c5bb563dda6edacc522e98b37136270f6ab10cde91189d10c89f2e50c2090fe0541621fa46b119d0022b1e8444d881806b002fb06d4cd5f3833a950651d60c4102648dba010454012928001bcffc779ff0a73fd),
  (0x46171cdd16bad36b2aa5aba224004e11a9295466c0a220a0de31c519700d83145e8c317655c2981501e0c40e811, 0x1186d4c3425743f14e54a12e0b0251f01ff28e3fc2d932a092184b98c61ef18a44b6a84ced5c00bec04099208a8021bcffc779ff0a73fd),
  (0x8c2e39ba38a5aeb5555ad36b2aa5aba224004e11a9822526c0a20c71465c0360c507830c5d9570a60541881d, 0x23073c28c24d59e6650f4da0f64d1c5ada3459cb510cde9a99042d710c44627418a198b943080a2280487f0233a00bf90493314451e326a86d605d609a084402808780301181c46406cb8c01c5321791500c0358017d836a66af9c19d4a8328eb06214a0be102648dba010454012928001bcffc779ff0a73fd),
  (0x230b8e714b5d6aad36b28e5aba374448009c1822526c0a20c71465c0360c51862ecab85302a2fc1881d, 0x11842e49a79828e6f012ce0e09ac7c1ddaca32d9d6e6adaa9cb51549a09b53351320bc10b150769161b74022928001bcffc779ff0a73fd),
  (0x2d7304510f683d12a1600a80f, 0x4601bd2749762a0905128c500a23d269e600b1038404669eef262f9e40259c1c1c38106cb8b36a66a3a3f14769161b74022928001bcffc779ff0a73fd),
  (0x1185c738b5ae89d69aa226a7bc378c745ea78fc0a30d82ecab8530422cc5780f, 0x8c1a749cbbcdc189790c4007c07fc0921b53889488ce91595a2c7ea704e964508846151984a229d8c9d3700bac13515c304f1411549db14095527cc000601ac00bec04099236e8041bcffc779ff0a73fd),
  (0x71d105131443de8bcab8af, 0x2308cf2a850a59e49c4f2be0f78c506f3ff),
  (0x550ae49a00f, 0x8c10c2090fe0b98a388ce8036a66a3ac188dba010454012928001bcffc779ff0a73fd),
  (0x230b8b5466c063815, 0x118227c8677f025552),
  (0x8c2e39c5ad744eb4d542b9304a88a21ef14a31d17a9e3f028c3609517655c2982102a2cc5780f, 0x1182e301ddad86db5c3d525c4ced782b20f8ef3fe),
  (0x230b8e5aeb5569a22400648949440d8314619571fa1f42982102a2cc0f8af, 0x23025d934f30058112259c1c0715403ab8c2f92541b23202b02403804601b6c0a86d7d0b28aa861c43ed0463d031c540de2885133515d84e9b81c39df93c50455276c896d74495321ec9a33fa19e8b396947d1d2d72d35390b10fcfb5539c4389b5a034578d5cb9d1b96e85871b170ffaade6f817171354d302dda528d34b0517c90a0dad3023066bc6049b8358c4ea117866a1791500c0358017d836a66af9c19c5282f89905e0813240f0cc8769161b74022928001bcffc779ff0a73fd),
  (0xe396ab8657a5146283c050a701080e, 0x1182ca0453b8082bff4fe2f48dd749875c7980b8c3152861b232040025038046002fb01bcffc779ff0a73fd),
]
private def learned59 : Array (Nat × Nat) := #[
  (0x38e884b55c3183544514c71e30d831410a9a, 0x8c1b56da45f22e99727e46e6d5a6e7734c8444dd9ef15746eba4ae428c0c0358017d80813241bcffc779ff0a73fd),
  (0x8c2e3a2138b5aaff1553865a6af4c92a228aa80638a30d83154e0bb2ae14c10815, 0x11811b93f8bd8889c16a5b468b396a2d9a52d73406ae5ce8dcb75aa69816ed29469a58606d8d4c0e51fae92319d183c09204643680a2280487f4036d88f0590972b2007563e099bb8a074f81806b002fb010b150204c90454012928001bcffc779ff0a73fd),
  (0x46171ce2d6ab8657a641481450dc3186283c0a608417823, 0x8c09fc61aba14c0e50744b43d1bb63c0b2c49536acf0aa46eba4068a41407681eeb8d301718038a744b5cc86f3ff),
  (0x46171ce2d6aaaa70caf4ff190520514370c60d8314ab85304205417823, 0x11807294c2610f02cb1254c8068af11672d02e2e25ae680605749407a5a36f3912ce0e0eed941e1990ed22c2928001bcffc779ff0a73fd),
  (0xe396a99028a1b86285a07a0840a82e, 0x2307901815d22f85508dbce407044896707002fb03b48b0779ff0a73fd),
  (0x230b8e5aa6489486c18a55c7e87d0a60840a81f, 0x4600a30e89fca60728415ff986ae91e05968dd7480d1481eeb8d301718038a741ddb386808a05b6cc62bb4c1018986cf1518b6c863c31a209a4abb2e57174162e1ff42c38da72d3a141b7c28be89c1978a8e7903fa1a0a0c1f94f340b8534d534a30e24d0550d8d0fe4817f490c3d11fd54242143b615aa624b44bb51084a9ff0771588e882964c582bf0c07770300d6005f604c82f0409922928001bcffc779ff0a73fd),
  (0x8c2e255ea3853862441811, 0x23027ea861c40e81462a0ab0415ff98a943002fb03a3f14dba01149400),
  (0x46171aff0620c3, 0x460cbd338910af4f34d337201806b002fb0afccdc204c91b74022928001bcffc779ff0a73fd),
  (0x1185c5abd4703114e18918620c9e811, 0x4601ca1e0376a612405415628ecdb1057fee1eda4c54a181806b002fb03a3f14204c91b74022928001bcffc779ff0a73fd),
  (0x46171ce2d1c1923e2514630c42ae14c0a811, 0x11812a92a4fd37ef1151dda67e2510c549e881b6b6da5e1174f291c65d99c48a5765caaf4d4dc5db5186ae82f5ba47a376d67855a586fb4590b4a812894d28c13a4822113a4fe92187a23f826b42180ffc2836c5b99702d72df3fe5b80601ac00bec1a30630813241bcffc779ff0a73fd),
  (0x1185c738b5aa648f898328a46c528c61880f0ab87d0a605412811, 0x1183d8c67473a0ca854b0c760e105c6526700c048058114dfc818833550569120d1478a847b86024694527543a13c82c2751672d2353255ae6808dedb1129da916bc3552348b54f855188481806b002fb039b77c204c91b74022928001bcffc779ff0a73fd),
  (0x230c276e2b5555a2646e648c1a2f1b60f01395706a2bc1780f, 0x8c327c33bd8c5c21e0141ac4b081250304dbf87d4350fc175748832a15292840cc7dc19499e4f2be0a293a8d106036e8041bcffc779ff0a73fd),
  (0x8c2e296bad55568911ba003247c4c194545e36c5103c04e55c1a82515e0bc0784f, 0x118137c89550a1ef7554656a5e0285290d6116bc04b0c76dab770252720141913624dadfc6462e8c90be69328a1bc896dba129aeb7137b6de6b308b6e9b66dc9e8db413d57e005f61088320d106036e8041bcffc779ff0a73fd),
  (0x8c2e296ba275a4d64c194545e5f06d83c2ae0941784f, 0x8c153a44937d0f7baa521ac4b0c76dfc29d5195a116bc06a9bb4050644d8936c5b3ad17cd2651437a218c80d106036e8041bcffc779ff0a73fd),
  (0x8c2e396a9923065148d8a518c3101e1570fa14c1a815, 0x230c9f0cef630283589618edbf853b54dda8b6716832a145c21e25250887e1ca32933ca080313caf828a4ea896dc16883d1ffb6f459cb4b5c27d6a9bb8ac0b2469baadcce1953836a2306c018090130bbcbd6d7356db346db624db6b416045056912140ffc1a28f06c6e00c048428e10caa4d05c4db68223f63dd71a038a741244386cf150300d6005f60da99a8e6ddf1a20c01026486f9159b74022928001bcffc779ff0a73fd),
  (0x230b8e556648c194521e31cab853, 0x2300c124a5076f9de24f2be1b899e22ce5a449d48b5c27d0e84f2d53771581648d3755118363733630985de5eb6b91b6d8936dad0102a8e1bb68503ff0d8dc0044c56a3c658602421470860300d6005f60da99aa9506508132437c8acdba010454012928001bcffc779ff0a73fd),
  (0x8c2e396a9923065148d8a51882301e1570fa14c1a815, 0x1180fe80602502486d101286233a315d972a9e681534a30e2eda87f240bfa4861e88fe301ff8c55ff98cc82141b628dcd016b992a3509e43a3dca83bf96a9dbb893415536e420aca01337710ce9e18b6e20601ac00bec0409922928001bcffc779ff0a73fd),
  (0x8c2e2d699452868bc5188c04c55c2980d, 0x8c13822211b8fd74927ec9b530394a79a05c29a68f02481fc902fe9218464368b87fd180ffc0601ac00bec0409922928001bcffc779ff0a73fd),
  (0x8c2e39c5ad5472514a190f18e310460262ae2d42980d, 0x11827bd058da0c048651ddb4fecd35c39b0b84dbe1436e8b2b458e966120683c534a303d125568976908a113fe0f08b39690e8f728307e5ae680a83bf9548d22d53e10300d6005f614a8328409922928001bcffc779ff0a73fd),
  (0x230b7355689887a2f14055c5780b, 0x8c1de2df06090e83c24a5073fd57e4f2be0379ff8a73fd),
  (0x8c2e396a99228a46c360c41180f0ab8b50fa14c1a815, 0x2306dc9ff07a6da718b44e4e2e72ead6e5c45b6ecdc4cf2219f4224ea45aa6ee27938c560592a706d4460d81282845b0bb3733630985de4db6b4bc52280815470ddb4281ff83451e0d8dc0044c570fbaad478cb0c048428e10caa4d05c4dba80a2280487f4503a7c8674f00c046189e2a0e23211b96e86cb8c469a58606dcc515ee058b880300d6005f60da99aa9506508132437c8acdba010454012928001bcffc779ff0a73fd),
  (0x1111ba440472aa1170a2, 0x8c1b727fc1e9b69c62d13938b9cbab5b970379ff8a73fd),
  (0x1185c738a3245148d83d07655c29815, 0x11836e4ff7b8b6d0d343e20adf86b1292841fca642795f08b6de1b899e2250de8867d04590604952880c04802830cdcce196a9bbaa327a87e1ca32933c2b4890ac0b201c546a9c1b511836144f521457b8130bbd1b6d8936dad058114339c242c38e0a07fe0d147836be986c6e00c048428e10caa4d040c0358017d836a66a392b806883009905e0813240f9a106f9159b74022928001bcffc779ff0a73fd),
  (0x230b8b6e6b5d6a99259ea90c120d28a261178a21882101e8d90d455c17804, 0x8c054e36be982c5ee0bc33428c9d828ec50821a4a82dbe20c348a847b9c286c21d0785024cc7faafcfe53209e4e412496e2f867c0a0c300e2ae09414262bcd8bc52298f22e002fb02641781f3420ed22c36e8041bcffc779ff0a73fd),
  (0x8c2e39c5b735aeb555eabb46e6495213728a261178a21880f46c91518455c0a804, 0x230276146fa6094134369c702c5ee0a3b14505b7ce143614093300e2ae3f94c862bde44925d11670c20cd5442127950851a1d09e3036f4b33e3cef38aa16b1d534a303d13681604520a9ef104e4a1a28f00c0358017d81d1f8a264178204c91b74022928001bcffc779ff0a73fd),
  (0x1185c738c716dcd6bad557a8dcc92a426e5144c22f1443101e8d922a55c0a804, 0x8c20fca0b6f95025138534d2113a4fe921860dbdab8dd82f5b5c0601ac00bec0409922928001bcffc779ff0a73fd),
  (0x1185c738b6e6b5d6aaaa4726495213728a2606322f1880f46c9152ae14c0a804, 0x1180728780caa984c202830c0b02240715405871b1254c828be88fe868280f4b50500ab44bb55025138534d534a305f3b04ff83b9089d27f490c3d11fd052468be475180ffc286df11a992b8b3a55ae680aed5680c0358017d87ce0ce264178204c903e6842928001bcffc779ff0a73fd),
  (0x1185c738b6e6b5d6aaaa44c840c92a44404dca289818c8bc6203d2ae14c0a804, 0x8c09fe3d14605605aa9a85a1346a8b5cb7d1bdbe912a9d2795f035ab3400bec0ef3fe),
  (0x1184c91292361b0ab8fd16a1f4298350420540f804, 0x2308632bb2e5540944e2eda8844e93fa486180ffc63bce4506d8a373405adcb48b6df9129daa1f2a5552348b54f85b89f1aa31097136f24d3cc062377096707070e0409ac7c1ddbb942ca21158ea30eda1078472d335771b6a00601ac00bec1b53351cdbbe8441904c82f042c540813243b48b06f9159b74022928001bcffc779ff0a73fd),
  (0x11c1923e0cf8a285a07a2540a8c1, 0x2300e38f019534c97b16cba00a0c302c0896ae192038aa4c779c9eaf2612ce0e1b2e2c00bec35b3381320bc0f9a10769161b74022928001bcffc779ff0a73fd),
  (0x1181c7389554648c194538a14c0a808, 0x1181198444e51a61c54fdd343c09204643680a22831a2c0ce9124121fd1e0b2101808c50400413b7e8c4f150711901b2e341ddc0092a6b57668aa04359c5996b852f43de154ae42894183eb3c4a38b268e40253d472491089d268890a2f91d42c38d8b87fd180ffc28be58506d8a37340279604b5cfd1679982cd2c358dcc20601ac00bec23b3361320bc102648dba010454012928001bcffc779ff0a73fd),
  (0x1c7a3832451436053, 0x460d343de35ab3cbad1c9e3ad134668890a671220603ff1a66e3141b62b5cb7cff96e01806b002fb08eccd8204c91b74022928001bcffc779ff0a73fd),
]
private def learned60 : Array (Nat × Nat) := #[
  (0x1181b72bc31c99cfc06c, 0x11845c9c06d61fac8c4c1a7022b215398af86f3ff),
  (0x1181b72bc472515050c73f028c3621835414c10815, 0x46004a101280030fe8c560102486d105650233a24453b498db834c9644099bb800bec045401),
  (0x46071eb5d5e23967c830a28c618a0f02989d, 0x23027d986aea4283909b37743a0518f02cb70616420b0080d148272b8e01c53a62bb0c1018506cf15002fb01bcffc779ff0a73fd),
  (0x4608bee3d6bb6e5788e59f1453f028c360c5078860d50530420545c89d, 0x460dac4c1a70e04715398dcb6e67b5a4cf4992c8904dc20266ee18b70a829e2c22a0086f3ff),
  (0x23038f6dcaf11c94518e7e05186c188860d50270a60840a8b9, 0x8c0cf4b4b33104dc220a894),
  (0x71eb555e23918c62460811, 0x11813e9010e08740a315055820b008c5761a0a69f002fb03a3f14dba01149400),
  (0x8c1115c7b8d472515171f81461b01e05304205457879, 0x8c180462bbac4115610c2971503763c07250a24620accc5a771061aba9366eeb830b24e571c038a74135a106cf1518b70e0921b44674518cc851158ea30ee19b69a645ce5d434cfecf128d0e5079a851442ca2cb54ced5d9a2b733448b268e2d90d87f24093a4822113a4fe92187a23fa2448368890a2f91d44d1770b87fd180ffc0601ac00bec2bf3371d1f8a39b77c204c91b74022928001bcffc779ff0a73fd),
  (0x8c1115c7b8d5b0e2d1caa8574648d918328a8b8fc06c07855c3e85304205457879, 0x8c2fb632a9c0124438141910180900b0228a28740c4eaf17cd3215a4483451e0d8dc08b271a301214a3843a34dd4881bb2d14d15a183722306c0985de5eb6b95d6d9136dad14371228af708b5e0058b880300d6005f60da99a8e6ddf1a20c01026486f9159b74022928001bcffc779ff0a73fd),
  (0xe355d19228a2881e815, 0x460f5228a1d0339c262c9c68c0485881bb2d14d15a183717adae575b644db6b40c0358017d836a66a344180204c91b74022928001bcffc779ff0a73fd),
  (0x1181c5b89368a50c912928a49c8da2e0d8714ab87d0a60840a808, 0x8c218463bced0e507a165165aa676aecd14844e90f447f448906d11214603ff0a1b8b12ce0e0eee295c8529b1101158166e2b9783b1782b0e592a05f710b970c46f89f6df25ae6808dee09c6dc098186e54e67d0fcd0954c192a50990300d6005f615f99b8e6ddf1320bc102648769161b74022928001bcffc779ff0a73fd),
  (0x8c0e28a2853, 0x11836b4503ff13706d180908a9ce1d549a081806b002fb06d4cd4204c91b74022928001bcffc779ff0a73fd),
  (0x8c0e3d6babd472d111ba9432451c9b98343e46c4c22f1442101e8c22ae0540982f, 0x460e5e5615a4e2e3286b2761784f228df4c1282686d38e058bdc145ee27fb6e0e70d4ad10d102830c7f29900715711653812497462e4a5658f81066a943e208005f604c82f03e68436e8041bcffc779ff0a73fd),
  (0x23038f882aa95ea396888911ba943244dcc1a1f28a46c4c22f2f82881e8c22ae05427804, 0x118140ce70d5014186279602b2c29007151ab0e5e572fb4161c705605938b37d6da6f636be986c6e03710df28e10b10cf9d1299dad5b8e289ea4040384160450ce709104e4a1a28f000bec0e8fc51a20c00f9a106f9159b74022928001bcffc779ff0a73fd),
  (0x71e87ca28c3, 0x460a0f42ca2cb54cec844e90f447f4489060601ac00bec0409922928001bcffc779ff0a73fd),
  (0x46071f105552bd472d11122375286489b98343e5148da2f2f82881e8c22ae05427804, 0x461b8f12ce0e3b48b0779ff0a73fd),
  (0x46071eb5dc4aaa57a8dc9c98343e46d1783c2ae1f41780f, 0x8c1cbcac2a2dc59a2a90f6b689eacbd0576278fd80815f8866b00d99556987c0ce8e741950a0e105c3678b82263919499c45af048954e945275219ddc419aa50f8822253b61cdbbe844190688301b74022928001bcffc779ff0a73fd),
  (0x8c0e3e20b895548e55429432460ca291b45e288361570fa05419804, 0x4601a939ca060506449e5808bf93f561cbc5149f1478512cb0a471614aae5f685605936d07b1b1b807fb6e0a3842ad137544a676b56e48060240569121457b8162e201ddc882c08a0d1478306e410e84f234dd36860dc88c1b09a6a004c2ef2f5b5caeb6c89b6d6894d1e002fb06d4cd46f9159b74022928001bcffc779ff0a73fd),
  (0x8c1115c7ad76dcaf11c9fe43c3185183c18614c9e8c1, 0x460c02315dd6208ab08614b8a81bb1e0392851231057622d3b8830d5d49b3775c1934a72b8e01c53a09ad083678a81806b002fb03a3f14204c91b74022928001bcffc779ff0a73fd),
  (0x8c0db95e18e4ce1b10c021, 0x11845c9c06d61fa76e4c1a7022b215398af86f3ff),
  (0x8c0e24da2943244a4a29272361b0e29570fa14c1a82102a0cc04004, 0x2300250809400187f462b00812436882b28119d14229da4c6dcaa64b2204cddc316e50fe3e583a5320201c02535344b79db6d34c0b0e36aecd14d458cc5d32a145f3ae2ccb50b28bc432ee31e1848d4278ff83c2b90a2434cfeb54cedb99a22d134643b720a392487f24093a4827f490c3d11fd12241b4448517c8ea301ff850dc9a37b8271b7026061b95399f43f34245b718aa60c95284cb89b8d0300d6005f611d99b09905e0813243b48b0dba010454012928001bcffc779ff0a73fd),
  (0x192, 0x46186e54e67d0fcd0954c1938931b54a12ea39248c08c18c09d528772ca4c245c39b345fb7f24da4e0c0458353db01c3890040067080c0aa0170fa02616403e1e80742800c83201703c01c04801803da11190932493366ccb34d096385e4540300d6005f60da99aa9506514a0be1026486f9159b74022928001bcffc779ff0a73fd),
  (0x118220b8b712aa94a1b20dc438630a30d8310b2108, 0x8c1ed633aea5483f32f43690746d833173c09d3203011603871a00eb480fc6ab8d894064762018064135ae114d880a10046cc2509283491906824e45aa9c1b4a29379431852e60de6048bc9b965991b970300d6005f611d99b1b533514a0be1026481f3421b74022928001bcffc779ff0a73fd),
  (0x71a8ec8c8d01b60f05d0b53a014483007, 0x11819dccd4ae8b617057a1e6020584cf5d80366531a20c01bcffc779ff0a73fd),
  (0x38d477144a18d10dc758be8cc21009428906, 0x8c0cea66c0885b0ba2f415d0102beaf2a081b32a99ef5d28a4de646e5cdba010a73fd),
  (0x1c7b8d476b348c8d01b60f05d0b518014483007, 0x11806a4e7dcc81418f),
  (0x46071ee35c4a3b574a50d11432321b8630a20783302901521030009906, 0x2300e78141a904d6ec73981ccc4198b3b9b57a1e667aec067dcd1d463a044c4a2c17b05c21d04e12489e106b2c1fc061af803ad22f5020f5201c0210228280400c032362030d984a1250692320d049c8b4a293794318526e596646e5c00bec23b33636a66a3441805282f9b74022928001bcffc779ff0a73fd),
  (0x1c6a3b344da48c8d01780f029908, 0x1182570e825499ac1c8ba7382e01315e879b730f001882e67aec01cb4723707332372e0601ac00bec0d10600813241bcffc779ff0a73fd),
  (0x46071ee35c4a3b574a50d11b26d21b8870c63164c45103c19842060106, 0x460f5d3a880e67a9f01244d87a01d00cc7a0301301b32a8b88e419f73a146e705d39b940f51024e0a45af000829810849c28a4de6bc1c8c8dcb81806b002fb08eccd8204c91b74022928001bcffc779ff0a73fd),
  (0x1181c7b8d476688d918b1880f466015, 0x11802c45d60e0ac50d335ee865ac410f26ea7adfd39c352b2c1fdc28400141865057bc038a942c38e0dafa957a1e644aa64cf53e0a34900f403a459c30031b602c08a0d147c3027488424e14318535e0e44dcb2cc8dcb81806b002fb08eccd8da99a8d106014a0be1026481f3421b74022928001bcffc779ff0a73fd),
  (0x8c0e3dc6b8b712aa95d294364da43710e18c288360c419842060106, 0x23008b03192803871a00eb480fc6a80600602773e0eee78976f09a108a59e6466237d11c9a7ad71e10581141a28f8d984a10849c24a0d24641a093916aa706d28a4de50c614d783918122f46e0e64dcb2cc8dcb81806b002fb08eccd8da99a9a306314a0be1026486f9159b74022928001bcffc779ff0a73fd),
  (0x1000a41083640a908, 0x23027604a09a28df4c038abc6d38e1f8f9c0b17ba3027488424e14318535e0e4646e5c0c0358017d847666c29417c204c91b74022928001bcffc779ff0a73fd),
  (0x460, 0x1183dac67473af440a07082e0301208b7b685691614774313c796149cfa90a8c1ad5a609221c41392c22dba3840601e8074090031ff07a00f598b44ea563730b8dba01437301ab4886164f8ca4ce17cd1a1b3c5c6274f43f3422c494c42b3a0821a31066a86ce3d0433b8d5c852a93091552edce24e1dc59d21b16b670e6cc0b02283451f0c09d23661284212715a8f391906824e45aa9c1b4a293794318535e0e45cc1bcc0917c0d0755760e88dc1cc9b965991b970300d6005f615f99ba3b33636a66a3a3f14736efa9506514a0be1026486f9159b74022928001bcffc779ff0a73fd),
]
private def learned61 : Array (Nat × Nat) := #[
  (0x16c8d121c3186607d, 0x118478dbf4613733504b2a0c8e43bccf53e024887311bece2c7a62fdd11af0725760e8646e5d5f99ba3b3361cdbbe68c18c688301b74022928001bcffc779ff0a73fd),
  (0x8e9c08d121c3186604d, 0x11818ed2ca8302262333d50035ab28d0a2ac5fba2),
  (0x16cb8b476968be90402a2e026809, 0x8c209cea8da94f622826b815715b65e19d0cd810b8b1e98bf7446bc1c8c8dcbabf33736e804525000379ff8a73fd),
  (0x681c0a5b21c9580a809, 0x1181f7c665ad83261304cdf40898ee2fdd114526f32372e6dd00822a008a73fd),
  (0x5b28d8a18d10dc438630a219805484106, 0x1184d05c4dd2aa8f544b374c67c3bd1cdd22544aa6fe1045ea03d8f40304a09b0a0c7a408de44f3fe00601d0f77462d85d0040af8366558bf7445149bcc8dcb81806b002fb0344180204c91b74022928001bcffc779ff0a73fd),
  (0x54a6c9c09194b40541c807, 0x1182dfc8a3f68261cf0643080506b12932dc5fba207cd081bcffc779ff0a73fd),
  (0x5b28d8d91432321b8870c61442f01e0cc02a42060106, 0x4606794a43582d85c00a0c78b2831331890a79a05c4959aa3ba84b0c763f9964040b082262306cca2408de42504db1e8060084080180744f4740508e60f51ce0e105c060260b895e4a8954dfc78ccd60d0d6aca1b1b8cdccd411c87799ebb019f74eaf4d4dc58f49a14558bf7446bc1c8c8dcb81806b002fb0afccdd1d99b0e6ddf3460c6344180204c91b74022928001bcffc779ff0a73fd),
  (0x16c83c, 0x460c3335a06e408de52c1b400601904d6b814200850dd48ba2b301c53a049c14a07a88ca4ce17cd1a1b3c5c6274f116bc020cd4e410d10867709624a446a13e6c43fc16045068a3e2109388c47788c83414526f28630a6bc1c8c09179372cb32372e0601ac00bec23b33636a66a29417c204c91b74022928001bcffc779ff0a73fd),
  (0x1c7a0f18c28c1e015, 0x8c003201ecc0283ff45fba21813a4421270a293794318535e0e4646e5c0c0358017d847666c29417c204c91b74022928001bcffc779ff0a73fd),
  (0x1115c7a2741e82cf08c61b60f06c815, 0x8c0bfc2c04f49f414998c521642e000834d6434180816438ccbc0d9944e51c084a09b0084080180744f4740508e60f51ce0e1070060260b66701712a850304c677a98ba73b3a9e18730d28e73561d04a85960fea0b6f850dd580e29d0d9e2ae14e895e9a9b8b1e98bf7445149bcd78392bb07432372e0601ac00bec2bf3371cdbbe68c18c204c91b74022928001bcffc779ff0a73fd),
  (0x3c, 0x4613415521c6e23bf96578610ce9e3a9d6c316eb06c6e00d6ac8411ebe04d055069389470853bd7a2894ced6688bad51fa71a72d10ce611c9a7ad7baa8bf74478440d508f321d1dd2320d05149bca18c29af07233a0e28dc1cc9b965991b9757e66e8eccd8da99a9a30631a20c029417c6f9159b74022928001bcffc779ff0a73fd),
  (0xe3d42acd27e1f40a813, 0x2306099409541741622e2564071528585411b5f4c66be38517c60ac50328e10a779c511299d9ce6ac3a094eb3445d6a8fd03bbad311becaf4d4dc58f4c5fba23c22068747748c8341af0725760e84dcb2cc8dcb81806b002fb0afccdd1d99b1b53353460c61026486f9159b74022928001bcffc779ff0a73fd),
  (0x15, 0x8c18342e82c4cd7bd8ac50f5449be9486b00a0c300e2a50b0e38dfc78ccb5858dafa86e66a07db7dd1c877ad107a33d4f87fee84652670a2f6d225532419a9cd887fad739671b75cb2c1fd416df0100e12795de35ab24504000020030f403a140064031b611670c104e4a0eeeb5c29d1188df657a6a6e2c7a4d0a2ac5fba20581141a28f8604e910849c2320d05149bca18c29af0725760e88dc1cc9b965991b970300d6005f615f99ba3b33636a66a3a3f14d18318d106014a0be1026481f3421b74022928001bcffc779ff0a73fd),
  (0x8e9553845487ec6e8a40b62ed2a1081800cc57906, 0x8c0c122c04cccc41880211c1647b645364c9f70e00a23b4dd26615908406025080b0e32ca1e01801809dd7abd3537163d317ee88d7839191b97002fb0afccdcd18319b74022928001bcffc779ff0a73fd),
  (0x374520ce17630003816, 0x8c0476159f58050c803218407cd081bcffc779ff0a73fd),
  (0x474e111b1b27027ec6e8a419c960840c00662bc83007, 0x230dd82a927a544bbe453618be494056421018094202c38cb287a521ac02b7622e256ccd60e8babe10b0e3404eebd5e9a9b8b1e98bf7445149bcd7839191b97002fb0afccdcd18319b74022928001bcffc779ff0a73fd),
  (0x71c8e9c2236364288620cc21030026906, 0x8c32122eb0740829c19b02022deda28eec8fc7f80305c85a20f43335b8021021fe8034acb502b13ac0e2c10503c16fe3c667aa006d7d40d6aca1b1b8cdccd4003003013baf07775aaf4d4dc58f49a14558bf7446bc1c8c8dcb8017d857e66e8eccd8d18319b74022928001bcffc779ff0a73fd),
  (0x2aa7088d9521a02306683605b0b042026906, 0x8c02702c18140108b178adb060b9eae3ddc666b413ee1c2f92509ba4cdc58f4c5fba228a4de6bc1c8c8dcbabf33736e804525000379ff8a73fd),
  (0x15538446c6808c19a2fa1b02d8cc21013407906, 0x2301d8914d98064fbeae3edc662e797ca7d060b5a15eed151884b8934100c00c04eebdc58f4c5fba22320d05149bcd78391372cb32372e005f615f99b9b533536e804525000379ff8a73fd),
  (0x2d9476e111b1a02302883605b198148840c003e13407906, 0x8c1250159084be6b40dafa6199ac251c21954dda998e2c4acb50dfc208bd407b1e8068bf7445149bcc8dcb8df22b36e8041bcffc779ff0a73fd),
  (0xe396cb8446c6c8680a20d83106607c0d042060106, 0x23035f95a98b19036cacb7455284c8281ad2b8e90e24d04020eb22efae55210c20b714be6e2146dc0240786360f0428ddb01c5640b0e3445905c060250a2f5b0711da2029f8cf877a39bb3094136279ff003003013baf3168a4e2c7a4d0a2ac5fba224e45a5149bcd78391372cb32372e005f615f99b9b53351a20c010b1506f9159b74022928001bcffc779ff0a73fd),
  (0x38e474e111b1b2342e046e8a41883641a10818013483007, 0x23083d2d0ff03fd22e7e6ec82b3eb0305c8199adc9596a05627581c58257a6a6e2c7a62fdd11af07232372eafccdcd18319b74022928001bcffc779ff0a73fd),
  (0x1a170231050834, 0x8c1adc959ec4663ec01e77f57a6a6e2c7a62fdd11af07232372eafccdcd18319b74022928001bcffc779ff0a73fd),
  (0x474e106607c0d042060106, 0x8c0238008380182e4010538199adc45bdb42c5eca565a81477700716082504d89fbb90083f00c8ec48a6c40a1bb70d5a4430b27c675d937f1e32159cee34f5cd887f99ea801b5f5035ab291a981b733505ae69e01801809dd783bbad57a6a6e2c7a4d0a2ac5fba22320d050c614d78391372cb32372e005f615f99ba3b33636a66a68c18c5282f9b74022928001bcffc779ff0a73fd),
  (0x142ace14a310e8004, 0x23029e0100e03bdf18162f641ddd68ef3fe),
  (0x89d670ce3a82843e1d0, 0x1183e8851801282da6281828770ee45d39b0a07fc064fb001801809dd7b853a27163d317ee88d78392bb07432372e005f615f99b9b74022928001bcffc779ff0a73fd),
  (0xb5113ace4e2374521d40b0740199ce, 0x8c0bfc2c04cc9f4148b89520042422c8f94a060a1dcda440dc682eaf840511d85871a00c00c04eebc00bec1b7402),
  (0x23b7086843e0c0, 0x4601213b979c00eeecef7c60a3bbd4dd26615908406025080af3278a060c172056275a82ac709413627eef06d7d30d6ac828e10a3335b06166222533b3a5a30730d28e73562cd1175aa3f4b4c3e5c69cb44339841a510b2c3c96b87783bbad70a744af4d4cc5a2938b1e98bf74482c618f0881a1d1dd2320d050c614d78392bb07446e0e64dcb2cc8dcb8017d857e66e8eccd8da99a9a30631a20c029417c6f9159b74022928001bcffc779ff0a73fd),
  (0xd1, 0x1184d05c46822a8bad2157540eeeb62fdd12a11e628a4de6bc1c8c8dcbabf33736e804525000379ff8a73fd),
  (0x5b06856687c, 0x23034d9ce6ac17f77ce34e591c9a7b830b44e6466a03d2c4b7970cfbbf70a744e2c7a62fdd11af07233a0e2aec1d11b839991b9757e66e3a3f14d18319b74022928001bcffc779ff0a73fd),
  (0x342b346607c, 0x1186ee8333588be68d4721de419a9c821a22d7bc07061689cc8cd407a5896f2e19f77ee14e89c58f4c5fba228630a6bc1c95d83a1372cb32372eafccdd1d99b1b53351d1f8a3441805282f9b74022928001bcffc779ff0a73fd),
  (0xa5, 0x1184d055421e3886aa170e5e418f345940a87bbc15961e432934c0602419ef5b0ad22850400867ddf80600602775e4bb784c46fb2bd3537163d317ee8816045068a3e210938a84798d78392bb07426e596646e5c0c0358017d857e66e8eccd8da99a8e4ae03460c6344180204c91b74022928001bcffc779ff0a73fd),
]
private def learned62 : Array (Nat × Nat) := #[
  (0x109, 0x8c0d58e34e58e73532d66a75960fea0be8851de13853a27163d317ee88d78392bb07446e0e6646e5d5f99ba3b33636e804525000379ff8a73fd),
  (0x5f8ef058, 0x2309cb38d1175ae13eb336911a49426e9330b0e3428ef09c185a273233501e9625bcb867ddf813baf70a744e2c7a62fdd11e110343a3ba4641a0d783918122f5760e88dc1cc9b965991b9757e66e8eccd8da99a8e8fc536e804525000379ff8a73fd),
  (0xce, 0x23084fa35bb75ae72c410d25c68fd3893415aa676aa421912842946fa61b484215ef10ee1dc9ce6ab4a4358dfc2098f7d2014184630e5c010758193ef97cd68141ad420b5a4356900c258f038ac80301281c476880a7e3624dc67ef043d1e68666b119499c2f9a3483de1acb07f505f44161c6851de13830b44e6466a03d2c4b7970cfbbf00c00c04eebc976f0b853a2311becaf4d4cc5a2938b1e98bf7440b02283451f10849c5423cc874774a293794318535e0e46741c4c0917abb07446e0e64dcb2cc8dcb81806b002fb0afccdd1d99b1b53351d1f8a68c18c5282f842c540813240f9a106f9159b74022928001bcffc779ff0a73fd),
  (0x0, 0x230dda97a80f331c58410d111a84fad7396551ac2e347e92b2d42d533b6fe10489357d8f48c9d210b0acb5a008458281e08305cf1b1a4a336f14356900c258f22c82e0715900602504a09b0711da2029f91c54009ea7f33f7821e8f34652670be68d20f786b2c1fd417d105871a147784e0c2d139919a80f4b12de5c33eefc03003013baf25dbc2e14e88c46fb2bd3533168a4e2c7a62fdd102c08a0d147c4212710e8ee94526f28630a6bc1c8ce83898122f5760e88dc1cc9b965991b970300d6005f615f99ba3b33636a66a3a3f14d18318a505f0858a81026486f9159b74022928001bcffc779ff0a73fd),
]

private def learned (j : Nat) : Array (Nat × Nat) :=
  (if j < 31 then (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then learned0 else (if j < 2 then learned1 else learned2)) else (if j < 5 then (if j < 4 then learned3 else learned4) else (if j < 6 then learned5 else learned6))) else (if j < 11 then (if j < 9 then (if j < 8 then learned7 else learned8) else (if j < 10 then learned9 else learned10)) else (if j < 13 then (if j < 12 then learned11 else learned12) else (if j < 14 then learned13 else learned14)))) else (if j < 23 then (if j < 19 then (if j < 17 then (if j < 16 then learned15 else learned16) else (if j < 18 then learned17 else learned18)) else (if j < 21 then (if j < 20 then learned19 else learned20) else (if j < 22 then learned21 else learned22))) else (if j < 27 then (if j < 25 then (if j < 24 then learned23 else learned24) else (if j < 26 then learned25 else learned26)) else (if j < 29 then (if j < 28 then learned27 else learned28) else (if j < 30 then learned29 else learned30))))) else (if j < 47 then (if j < 39 then (if j < 35 then (if j < 33 then (if j < 32 then learned31 else learned32) else (if j < 34 then learned33 else learned34)) else (if j < 37 then (if j < 36 then learned35 else learned36) else (if j < 38 then learned37 else learned38))) else (if j < 43 then (if j < 41 then (if j < 40 then learned39 else learned40) else (if j < 42 then learned41 else learned42)) else (if j < 45 then (if j < 44 then learned43 else learned44) else (if j < 46 then learned45 else learned46)))) else (if j < 55 then (if j < 51 then (if j < 49 then (if j < 48 then learned47 else learned48) else (if j < 50 then learned49 else learned50)) else (if j < 53 then (if j < 52 then learned51 else learned52) else (if j < 54 then learned53 else learned54))) else (if j < 59 then (if j < 57 then (if j < 56 then learned55 else learned56) else (if j < 58 then learned57 else learned58)) else (if j < 61 then (if j < 60 then learned59 else learned60) else (if j < 62 then learned61 else learned62))))))
-- The low bits of each word store the next entry in the corresponding list.
private def unpackLiterals : Nat → Nat → Clause
  | 0, _ => (0, 0)
  | fuel+1, w =>
    if w = 0 then (0, 0) else
    let c := w % 2048
    addLiteral ((c - 2)/2) (c % 2 == 1) (unpackLiterals fuel (w >>> 11))

private def unpackHints : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel+1, w =>
    if w = 0 then [] else
    (w % 8192 - 1, w / 8192 % 1024) :: unpackHints fuel (w >>> 23)

private def premiseWord (i : Nat) : Nat :=
  (premiseWords (i/32) >>> (32 * (i%32))) % 2^32

private def learnedWords (i : Nat) : Nat × Nat :=
  let k := i - premiseCount
  (learned (k/32))[k%32]!

private def database (i : Nat) : Clause :=
  if i < premiseCount then ofLiterals (premise (premiseWord i))
  else unpackLiterals 49 (learnedWords i).1

private def hints (i : Nat) : List (Nat × Nat) := unpackHints 90 (learnedWords i).2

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

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked0 : checkWindow 5122 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked1 : checkWindow 5146 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked2 : checkWindow 5170 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked3 : checkWindow 5194 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked4 : checkWindow 5218 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked5 : checkWindow 5242 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked6 : checkWindow 5266 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked7 : checkWindow 5290 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked8 : checkWindow 5314 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked9 : checkWindow 5338 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked10 : checkWindow 5362 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked11 : checkWindow 5386 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked12 : checkWindow 5410 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked13 : checkWindow 5434 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked14 : checkWindow 5458 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked15 : checkWindow 5482 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked16 : checkWindow 5506 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked17 : checkWindow 5530 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked18 : checkWindow 5554 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked19 : checkWindow 5578 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked20 : checkWindow 5602 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked21 : checkWindow 5626 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked22 : checkWindow 5650 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked23 : checkWindow 5674 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked24 : checkWindow 5698 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked25 : checkWindow 5722 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked26 : checkWindow 5746 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked27 : checkWindow 5770 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked28 : checkWindow 5794 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked29 : checkWindow 5818 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked30 : checkWindow 5842 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked31 : checkWindow 5866 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked32 : checkWindow 5890 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked33 : checkWindow 5914 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked34 : checkWindow 5938 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked35 : checkWindow 5962 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked36 : checkWindow 5986 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked37 : checkWindow 6010 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked38 : checkWindow 6034 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked39 : checkWindow 6058 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked40 : checkWindow 6082 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked41 : checkWindow 6106 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked42 : checkWindow 6130 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked43 : checkWindow 6154 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked44 : checkWindow 6178 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked45 : checkWindow 6202 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked46 : checkWindow 6226 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked47 : checkWindow 6250 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked48 : checkWindow 6274 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked49 : checkWindow 6298 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked50 : checkWindow 6322 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked51 : checkWindow 6346 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked52 : checkWindow 6370 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked53 : checkWindow 6394 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked54 : checkWindow 6418 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked55 : checkWindow 6442 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked56 : checkWindow 6466 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked57 : checkWindow 6490 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked58 : checkWindow 6514 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked59 : checkWindow 6538 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked60 : checkWindow 6562 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked61 : checkWindow 6586 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked62 : checkWindow 6610 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked63 : checkWindow 6634 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked64 : checkWindow 6658 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked65 : checkWindow 6682 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked66 : checkWindow 6706 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked67 : checkWindow 6730 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked68 : checkWindow 6754 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked69 : checkWindow 6778 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked70 : checkWindow 6802 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked71 : checkWindow 6826 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked72 : checkWindow 6850 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked73 : checkWindow 6874 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked74 : checkWindow 6898 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked75 : checkWindow 6922 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked76 : checkWindow 6946 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked77 : checkWindow 6970 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked78 : checkWindow 6994 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked79 : checkWindow 7018 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked80 : checkWindow 7042 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked81 : checkWindow 7066 24 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked82 : checkWindow 7090 20 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem allChecked : ∀ i, premiseCount ≤ i → i ≤ finalIndex → checkStep i = true := by
  intro i lo hi
  change 5122 ≤ i at lo
  change i ≤ 7109 at hi
  by_cases h41 : i < 6106
  · by_cases h20 : i < 5602
    · by_cases h10 : i < 5362
      · by_cases h5 : i < 5242
        · by_cases h2 : i < 5170
          · by_cases h1 : i < 5146
            · exact window_sound checked0 (by omega) (by omega)
            · exact window_sound checked1 (by omega) (by omega)
          · by_cases h3 : i < 5194
            · exact window_sound checked2 (by omega) (by omega)
            · by_cases h4 : i < 5218
              · exact window_sound checked3 (by omega) (by omega)
              · exact window_sound checked4 (by omega) (by omega)
        · by_cases h7 : i < 5290
          · by_cases h6 : i < 5266
            · exact window_sound checked5 (by omega) (by omega)
            · exact window_sound checked6 (by omega) (by omega)
          · by_cases h8 : i < 5314
            · exact window_sound checked7 (by omega) (by omega)
            · by_cases h9 : i < 5338
              · exact window_sound checked8 (by omega) (by omega)
              · exact window_sound checked9 (by omega) (by omega)
      · by_cases h15 : i < 5482
        · by_cases h12 : i < 5410
          · by_cases h11 : i < 5386
            · exact window_sound checked10 (by omega) (by omega)
            · exact window_sound checked11 (by omega) (by omega)
          · by_cases h13 : i < 5434
            · exact window_sound checked12 (by omega) (by omega)
            · by_cases h14 : i < 5458
              · exact window_sound checked13 (by omega) (by omega)
              · exact window_sound checked14 (by omega) (by omega)
        · by_cases h17 : i < 5530
          · by_cases h16 : i < 5506
            · exact window_sound checked15 (by omega) (by omega)
            · exact window_sound checked16 (by omega) (by omega)
          · by_cases h18 : i < 5554
            · exact window_sound checked17 (by omega) (by omega)
            · by_cases h19 : i < 5578
              · exact window_sound checked18 (by omega) (by omega)
              · exact window_sound checked19 (by omega) (by omega)
    · by_cases h30 : i < 5842
      · by_cases h25 : i < 5722
        · by_cases h22 : i < 5650
          · by_cases h21 : i < 5626
            · exact window_sound checked20 (by omega) (by omega)
            · exact window_sound checked21 (by omega) (by omega)
          · by_cases h23 : i < 5674
            · exact window_sound checked22 (by omega) (by omega)
            · by_cases h24 : i < 5698
              · exact window_sound checked23 (by omega) (by omega)
              · exact window_sound checked24 (by omega) (by omega)
        · by_cases h27 : i < 5770
          · by_cases h26 : i < 5746
            · exact window_sound checked25 (by omega) (by omega)
            · exact window_sound checked26 (by omega) (by omega)
          · by_cases h28 : i < 5794
            · exact window_sound checked27 (by omega) (by omega)
            · by_cases h29 : i < 5818
              · exact window_sound checked28 (by omega) (by omega)
              · exact window_sound checked29 (by omega) (by omega)
      · by_cases h35 : i < 5962
        · by_cases h32 : i < 5890
          · by_cases h31 : i < 5866
            · exact window_sound checked30 (by omega) (by omega)
            · exact window_sound checked31 (by omega) (by omega)
          · by_cases h33 : i < 5914
            · exact window_sound checked32 (by omega) (by omega)
            · by_cases h34 : i < 5938
              · exact window_sound checked33 (by omega) (by omega)
              · exact window_sound checked34 (by omega) (by omega)
        · by_cases h38 : i < 6034
          · by_cases h36 : i < 5986
            · exact window_sound checked35 (by omega) (by omega)
            · by_cases h37 : i < 6010
              · exact window_sound checked36 (by omega) (by omega)
              · exact window_sound checked37 (by omega) (by omega)
          · by_cases h39 : i < 6058
            · exact window_sound checked38 (by omega) (by omega)
            · by_cases h40 : i < 6082
              · exact window_sound checked39 (by omega) (by omega)
              · exact window_sound checked40 (by omega) (by omega)
  · by_cases h62 : i < 6610
    · by_cases h51 : i < 6346
      · by_cases h46 : i < 6226
        · by_cases h43 : i < 6154
          · by_cases h42 : i < 6130
            · exact window_sound checked41 (by omega) (by omega)
            · exact window_sound checked42 (by omega) (by omega)
          · by_cases h44 : i < 6178
            · exact window_sound checked43 (by omega) (by omega)
            · by_cases h45 : i < 6202
              · exact window_sound checked44 (by omega) (by omega)
              · exact window_sound checked45 (by omega) (by omega)
        · by_cases h48 : i < 6274
          · by_cases h47 : i < 6250
            · exact window_sound checked46 (by omega) (by omega)
            · exact window_sound checked47 (by omega) (by omega)
          · by_cases h49 : i < 6298
            · exact window_sound checked48 (by omega) (by omega)
            · by_cases h50 : i < 6322
              · exact window_sound checked49 (by omega) (by omega)
              · exact window_sound checked50 (by omega) (by omega)
      · by_cases h56 : i < 6466
        · by_cases h53 : i < 6394
          · by_cases h52 : i < 6370
            · exact window_sound checked51 (by omega) (by omega)
            · exact window_sound checked52 (by omega) (by omega)
          · by_cases h54 : i < 6418
            · exact window_sound checked53 (by omega) (by omega)
            · by_cases h55 : i < 6442
              · exact window_sound checked54 (by omega) (by omega)
              · exact window_sound checked55 (by omega) (by omega)
        · by_cases h59 : i < 6538
          · by_cases h57 : i < 6490
            · exact window_sound checked56 (by omega) (by omega)
            · by_cases h58 : i < 6514
              · exact window_sound checked57 (by omega) (by omega)
              · exact window_sound checked58 (by omega) (by omega)
          · by_cases h60 : i < 6562
            · exact window_sound checked59 (by omega) (by omega)
            · by_cases h61 : i < 6586
              · exact window_sound checked60 (by omega) (by omega)
              · exact window_sound checked61 (by omega) (by omega)
    · by_cases h72 : i < 6850
      · by_cases h67 : i < 6730
        · by_cases h64 : i < 6658
          · by_cases h63 : i < 6634
            · exact window_sound checked62 (by omega) (by omega)
            · exact window_sound checked63 (by omega) (by omega)
          · by_cases h65 : i < 6682
            · exact window_sound checked64 (by omega) (by omega)
            · by_cases h66 : i < 6706
              · exact window_sound checked65 (by omega) (by omega)
              · exact window_sound checked66 (by omega) (by omega)
        · by_cases h69 : i < 6778
          · by_cases h68 : i < 6754
            · exact window_sound checked67 (by omega) (by omega)
            · exact window_sound checked68 (by omega) (by omega)
          · by_cases h70 : i < 6802
            · exact window_sound checked69 (by omega) (by omega)
            · by_cases h71 : i < 6826
              · exact window_sound checked70 (by omega) (by omega)
              · exact window_sound checked71 (by omega) (by omega)
      · by_cases h77 : i < 6970
        · by_cases h74 : i < 6898
          · by_cases h73 : i < 6874
            · exact window_sound checked72 (by omega) (by omega)
            · exact window_sound checked73 (by omega) (by omega)
          · by_cases h75 : i < 6922
            · exact window_sound checked74 (by omega) (by omega)
            · by_cases h76 : i < 6946
              · exact window_sound checked75 (by omega) (by omega)
              · exact window_sound checked76 (by omega) (by omega)
        · by_cases h80 : i < 7042
          · by_cases h78 : i < 6994
            · exact window_sound checked77 (by omega) (by omega)
            · by_cases h79 : i < 7018
              · exact window_sound checked78 (by omega) (by omega)
              · exact window_sound checked79 (by omega) (by omega)
          · by_cases h81 : i < 7066
            · exact window_sound checked80 (by omega) (by omega)
            · by_cases h82 : i < 7090
              · exact window_sound checked81 (by omega) (by omega)
              · exact window_sound checked82 (by omega) (by omega)

private theorem finalEmpty : database finalIndex = (0, 0) := by decide +kernel

private theorem anchored {h : Coloring} (hp : Packet h) (ha : Anchors h) : CupCap h := by
  by_contra hn
  have contradictionClause := derived_sound hp ha hn allChecked finalIndex le_rfl
  exact not_holds_empty (value h) (by simpa only [finalEmpty] using contradictionClause)

private def reverseTable (h : Coloring) : Coloring :=
  fun a b c => h c.rev b.rev a.rev

private theorem reverse_lt {a b : Fin 16} (hab : a < b) : b.rev < a.rev := by
  exact Fin.rev_lt_rev.mpr hab

private theorem packet_reverse {h : Coloring} (hp : Packet h) : Packet (reverseTable h) := by
  intro a b c d hab hbc hcd
  rcases hp d.rev c.rev b.rev a.rev (reverse_lt hcd) (reverse_lt hbc) (reverse_lt hab) with
    ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact Or.inr (Or.inr ⟨h2.symm,h1.symm⟩)
  · exact Or.inr (Or.inl ⟨h2.symm,h1.symm⟩)
  · exact Or.inl ⟨h2.symm,h1.symm⟩

private theorem cupCap_reverse {h : Coloring} (hw : CupCap (reverseTable h)) : CupCap h := by
  rcases hw with
    ⟨a,b,c,d,e,hab,hbc,hcd,hde,m1,m2,m3⟩ |
    ⟨a,b,c,d,e,f,hab,hbc,hcd,hde,hef,m1,m2,m3,m4⟩ |
    ⟨a,b,x,y,u,v,hax,hxy,hyb,hau,huv,hvb,m1,m2,m3,m4⟩ |
    ⟨a,b,x,u,v,w,hax,hxb,hau,huv,hvw,hwb,m1,m2,m3,m4⟩
  · exact Or.inl ⟨e.rev,d.rev,c.rev,b.rev,a.rev,reverse_lt hde,reverse_lt hcd,
      reverse_lt hbc,reverse_lt hab,m3,m2,m1⟩
  · exact Or.inr (Or.inl ⟨f.rev,e.rev,d.rev,c.rev,b.rev,a.rev,reverse_lt hef,
      reverse_lt hde,reverse_lt hcd,reverse_lt hbc,reverse_lt hab,m4,m3,m2,m1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b.rev,a.rev,y.rev,x.rev,v.rev,u.rev,
      reverse_lt hyb,reverse_lt hxy,reverse_lt hax,reverse_lt hvb,reverse_lt huv,
      reverse_lt hau,m2,m1,m4,m3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨b.rev,a.rev,x.rev,w.rev,v.rev,u.rev,
      reverse_lt hxb,reverse_lt hax,reverse_lt hwb,reverse_lt hvw,reverse_lt huv,
      reverse_lt hau,m1,m4,m3,m2⟩))

theorem mainCase {h : Coloring} (hp : Packet h)
    (h1 : h 6 7 8 = false) (h2 : h 7 8 9 = false) (hd : h 5 6 7 ≠ h 8 9 10)
    (left : h 4 5 6 = true) (right : h 9 10 11 = true) : CupCap h := by
  by_cases leftSign : h 5 6 7 = false
  · have rightSign : h 8 9 10 = true := by
      cases hr : h 8 9 10
      · exact (hd (leftSign.trans hr.symm)).elim
      · rfl
    exact anchored hp ⟨h1,h2,leftSign,rightSign,left,right⟩
  · have leftTrue : h 5 6 7 = true := by
      cases hl : h 5 6 7
      · exact (leftSign hl).elim
      · rfl
    have rightFalse : h 8 9 10 = false := by
      cases hr : h 8 9 10
      · rfl
      · exact (hd (leftTrue.trans hr.symm)).elim
    apply cupCap_reverse
    exact anchored (packet_reverse hp)
      ⟨h2,h1,rightFalse,leftTrue,right,left⟩

end OMA.CupCapCertificate

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h hp h1 h2 hd hl hr
  exact OMA.CupCapCertificate.mainCase hp h1 h2 hd hl hr
