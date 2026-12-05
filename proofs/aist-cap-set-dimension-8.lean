import OMAStatements.S_aist_cap_set_dimension_8

namespace CapTrieEight

open OMA.S_aist_cap_set_dimension_8

private inductive Trit where
  | a | b | c
  deriving DecidableEq, BEq, Inhabited

private def tritNum : Trit → ℕ
  | .a => 0
  | .b => 1
  | .c => 2

private def value (d : Trit) : ZMod 3 := tritNum d

private def third : Trit → Trit → Trit
  | .a, .a => .a
  | .b, .b => .b
  | .c, .c => .c
  | .a, .b | .b, .a => .c
  | .a, .c | .c, .a => .b
  | .b, .c | .c, .b => .a

private theorem value_inj : Function.Injective value := by
  intro d e h
  cases d <;> cases e <;> revert h <;> decide

private theorem third_eq (d e f : Trit) (h : value d + value e + value f = 0) :
    f = third d e := by
  cases d <;> cases e <;> cases f <;> revert h <;> decide

private def peek (w : List Trit) (i : ℕ) : Trit := w[i]?.getD .a

private def decode (w : List Trit) (i : Fin 8) : ZMod 3 := value (peek w i.val)

private theorem decode_inj {p q : List Trit} (hp : p.length = 8) (hq : q.length = 8)
    (h : decode p = decode q) : p = q := by
  apply List.ext_getElem (hp.trans hq.symm)
  intro i hi hj
  have h8 : i < 8 := by omega
  have he : value (peek p i) = value (peek q i) := congrFun h ⟨i, h8⟩
  simpa [peek, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using value_inj he

private inductive Trie where
  | empty | leaf | branch (a b c : Trie)

private def Trie.child (u : Trie) (d : Trit) : Trie :=
  match u, d with
  | .branch a _ _, .a => a
  | .branch _ b _, .b => b
  | .branch _ _ c, .c => c
  | .empty, _ | .leaf, _ => .empty

private def Trie.done : Trie → Bool
  | .leaf => true
  | .empty | .branch .. => false

private def Trie.isEmpty : Trie → Bool
  | .empty => true
  | .leaf | .branch .. => false

private def stored (u : Trie) : List Trit → Bool
  | [] => u.done
  | d :: ds => stored (u.child d) ds

private theorem empty_not_stored (w : List Trit) : stored .empty w = false := by
  induction w with
  | nil => rfl
  | cons d ds ih => cases d <;> exact ih

private theorem not_empty_of_stored {u : Trie} {w : List Trit} (h : stored u w = true) :
    u.isEmpty = false := by
  cases u <;> try rfl
  rw [empty_not_stored] at h
  contradiction

private def reject : List Trit → Trie → Trie → Bool → Bool
  | [], u, v, off => !(u.done && v.done && off)
  | d :: ds, u, v, off =>
    if u.isEmpty || v.isEmpty then true else
      reject ds (u.child .a) (v.child (third d .a)) (off || !(d == .a)) &&
      reject ds (u.child .b) (v.child (third d .b)) (off || !(d == .b)) &&
      reject ds (u.child .c) (v.child (third d .c)) (off || !(d == .c))

private inductive ZeroSum : List Trit → List Trit → List Trit → Prop where
  | nil : ZeroSum [] [] []
  | cons (d e : Trit) {ps qs rs : List Trit} : ZeroSum ps qs rs →
    ZeroSum (d :: ps) (e :: qs) (third d e :: rs)

private theorem zero_of_coords (p q r : List Trit)
    (hq : q.length = p.length) (hr : r.length = p.length)
    (h : ∀ i, i < p.length → value (peek p i) + value (peek q i) + value (peek r i) = 0) :
    ZeroSum p q r := by
  induction p generalizing q r with
  | nil =>
    have hq' : q = [] := List.length_eq_zero_iff.mp hq
    have hr' : r = [] := List.length_eq_zero_iff.mp hr
    subst q r
    exact .nil
  | cons d ps ih =>
    cases q with
    | nil => simp at hq
    | cons e qs =>
      cases r with
      | nil => simp at hr
      | cons f rs =>
        have he := third_eq d e f (h 0 (by simp))
        subst f
        apply ZeroSum.cons
        apply ih qs rs (by simpa using hq) (by simpa using hr)
        intro i hi
        exact h (i + 1) (by simpa using hi)

private theorem reject_sound {p q r : List Trit} (h : ZeroSum p q r) (u v : Trie) (off : Bool)
    (hq : stored u q = true) (hr : stored v r = true) (hk : reject p u v off = true) :
    off = false ∧ p = q := by
  induction h generalizing u v off with
  | nil =>
    change u.done = true at hq
    change v.done = true at hr
    have : !off = true := by simpa [reject, hq, hr] using hk
    exact ⟨by simpa using this, rfl⟩
  | @cons d e ps qs rs hz ih =>
    have hu := not_empty_of_stored hq
    have hv := not_empty_of_stored hr
    change stored (u.child e) qs = true at hq
    change stored (v.child (third d e)) rs = true at hr
    simp only [reject, hu, hv, Bool.or_self, Bool.false_eq_true, if_false, Bool.and_eq_true] at hk
    have he : reject ps (u.child e) (v.child (third d e)) (off || !(d == e)) = true := by
      cases e
      · exact hk.1.1
      · exact hk.1.2
      · exact hk.2
    obtain ⟨hoff, hsame⟩ := ih _ _ _ hq hr he
    have htail : off = false ∧ d = e := by
      cases d <;> cases e <;> cases off <;> revert hoff <;> decide
    exact ⟨htail.1, congrArg₂ List.cons htail.2 hsame⟩

private def key : List Trit → ℕ
  | [] => 0
  | d :: ds => tritNum d + 3 * key ds

-- Witness digit vectors from Romera-Paredes et al., FunSearch (Nature, 2023),
-- cap_set/n8_size512.txt. The trie shares equal suffix subtrees.
private def node0 : Trie := .branch .empty .leaf .leaf
private def node1 : Trie := .branch .empty .empty node0
private def node2 : Trie := .branch .leaf .empty .empty
private def node3 : Trie := .branch node0 .empty node2
private def node4 : Trie := .branch node1 node3 node3
private def node5 : Trie := .branch .empty node4 node4
private def node6 : Trie := .branch .empty node1 node1
private def node7 : Trie := .branch node3 .empty .empty
private def node8 : Trie := .branch node6 node7 node7
private def node9 : Trie := .branch node5 node8 node8
private def node10 : Trie := .branch .empty node0 .empty
private def node11 : Trie := .branch node0 node2 .empty
private def node12 : Trie := .branch node10 node11 node11
private def node13 : Trie := .branch .empty node12 node12
private def node14 : Trie := .branch .empty node10 node10
private def node15 : Trie := .branch node11 .empty .empty
private def node16 : Trie := .branch node14 node15 node15
private def node17 : Trie := .branch node13 node16 node16
private def node18 : Trie := .branch .empty node9 node17
private def node19 : Trie := .branch .empty .empty .leaf
private def node20 : Trie := .branch .empty node19 node19
private def node21 : Trie := .branch node19 node2 node2
private def node22 : Trie := .branch node20 node21 node21
private def node23 : Trie := .branch .empty node22 node22
private def node24 : Trie := .branch .empty node20 node20
private def node25 : Trie := .branch node21 .empty .empty
private def node26 : Trie := .branch node24 node25 node25
private def node27 : Trie := .branch node23 node26 node26
private def node28 : Trie := .branch node19 .empty node2
private def node29 : Trie := .branch node28 .empty .empty
private def node30 : Trie := .branch .empty node29 node29
private def node31 : Trie := .branch .empty node28 node28
private def node32 : Trie := .branch node31 .empty .empty
private def node33 : Trie := .branch node30 node32 node32
private def node34 : Trie := .branch node19 node2 .empty
private def node35 : Trie := .branch node34 .empty .empty
private def node36 : Trie := .branch .empty node35 node35
private def node37 : Trie := .branch .empty node34 node34
private def node38 : Trie := .branch node37 .empty .empty
private def node39 : Trie := .branch node36 node38 node38
private def node40 : Trie := .branch node27 node33 node39
private def node41 : Trie := .branch .empty .leaf .empty
private def node42 : Trie := .branch .empty node41 node41
private def node43 : Trie := .branch node41 node2 node2
private def node44 : Trie := .branch node42 node43 node43
private def node45 : Trie := .branch .empty node44 node44
private def node46 : Trie := .branch .empty node42 node42
private def node47 : Trie := .branch node43 .empty .empty
private def node48 : Trie := .branch node46 node47 node47
private def node49 : Trie := .branch node45 node48 node48
private def node50 : Trie := .branch node41 .empty node2
private def node51 : Trie := .branch node50 .empty .empty
private def node52 : Trie := .branch .empty node51 node51
private def node53 : Trie := .branch .empty node50 node50
private def node54 : Trie := .branch node53 .empty .empty
private def node55 : Trie := .branch node52 node54 node54
private def node56 : Trie := .branch node41 node2 .empty
private def node57 : Trie := .branch node56 .empty .empty
private def node58 : Trie := .branch .empty node57 node57
private def node59 : Trie := .branch .empty node56 node56
private def node60 : Trie := .branch node59 .empty .empty
private def node61 : Trie := .branch node58 node60 node60
private def node62 : Trie := .branch node49 node55 node61
private def node63 : Trie := .branch node18 node40 node62
private def node64 : Trie := .branch .empty node0 node0
private def node65 : Trie := .branch .empty node64 node64
private def node66 : Trie := .branch node65 .empty .empty
private def node67 : Trie := .branch node64 .empty .empty
private def node68 : Trie := .branch node0 node2 node2
private def node69 : Trie := .branch .empty .empty node68
private def node70 : Trie := .branch node67 node69 node69
private def node71 : Trie := .branch .empty node68 .empty
private def node72 : Trie := .branch node67 node71 node71
private def node73 : Trie := .branch node66 node70 node72
private def node74 : Trie := .branch .empty .empty node2
private def node75 : Trie := .branch node1 node74 node74
private def node76 : Trie := .branch node75 .empty .empty
private def node77 : Trie := .branch node74 .empty .empty
private def node78 : Trie := .branch node2 .empty .empty
private def node79 : Trie := .branch .empty .empty node78
private def node80 : Trie := .branch node77 node79 node79
private def node81 : Trie := .branch .empty node78 .empty
private def node82 : Trie := .branch node77 node81 node81
private def node83 : Trie := .branch node76 node80 node82
private def node84 : Trie := .branch .empty node2 .empty
private def node85 : Trie := .branch node10 node84 node84
private def node86 : Trie := .branch node85 .empty .empty
private def node87 : Trie := .branch node84 .empty .empty
private def node88 : Trie := .branch node87 node79 node79
private def node89 : Trie := .branch node87 node81 node81
private def node90 : Trie := .branch node86 node88 node89
private def node91 : Trie := .branch node73 node83 node90
private def node92 : Trie := .branch node19 .empty .empty
private def node93 : Trie := .branch node20 node92 node92
private def node94 : Trie := .branch node93 .empty .empty
private def node95 : Trie := .branch node92 .empty .empty
private def node96 : Trie := .branch node95 node79 node79
private def node97 : Trie := .branch node95 node81 node81
private def node98 : Trie := .branch node94 node96 node97
private def node99 : Trie := .branch node28 node78 node78
private def node100 : Trie := .branch node99 .empty .empty
private def node101 : Trie := .branch node78 .empty .empty
private def node102 : Trie := .branch .empty node0 node41
private def node103 : Trie := .branch .empty node41 .empty
private def node104 : Trie := .branch .empty node102 node103
private def node105 : Trie := .branch node101 node104 node104
private def node106 : Trie := .branch .empty node103 node102
private def node107 : Trie := .branch node101 node106 node106
private def node108 : Trie := .branch node100 node105 node107
private def node109 : Trie := .branch node34 node78 node78
private def node110 : Trie := .branch node109 .empty .empty
private def node111 : Trie := .branch .empty node41 node0
private def node112 : Trie := .branch .empty .empty node41
private def node113 : Trie := .branch .empty node111 node112
private def node114 : Trie := .branch node101 node113 node113
private def node115 : Trie := .branch .empty node112 node111
private def node116 : Trie := .branch node101 node115 node115
private def node117 : Trie := .branch node110 node114 node116
private def node118 : Trie := .branch node98 node108 node117
private def node119 : Trie := .branch node41 .empty .empty
private def node120 : Trie := .branch node42 node119 node119
private def node121 : Trie := .branch node120 .empty .empty
private def node122 : Trie := .branch node119 .empty .empty
private def node123 : Trie := .branch node122 node79 node79
private def node124 : Trie := .branch node122 node81 node81
private def node125 : Trie := .branch node121 node123 node124
private def node126 : Trie := .branch node50 node78 node78
private def node127 : Trie := .branch node126 .empty .empty
private def node128 : Trie := .branch .empty node0 node19
private def node129 : Trie := .branch .empty node19 .empty
private def node130 : Trie := .branch .empty node128 node129
private def node131 : Trie := .branch node101 node130 node130
private def node132 : Trie := .branch .empty node129 node128
private def node133 : Trie := .branch node101 node132 node132
private def node134 : Trie := .branch node127 node131 node133
private def node135 : Trie := .branch node56 node78 node78
private def node136 : Trie := .branch node135 .empty .empty
private def node137 : Trie := .branch .empty node19 node0
private def node138 : Trie := .branch .empty .empty node19
private def node139 : Trie := .branch .empty node137 node138
private def node140 : Trie := .branch node101 node139 node139
private def node141 : Trie := .branch .empty node138 node137
private def node142 : Trie := .branch node101 node141 node141
private def node143 : Trie := .branch node136 node140 node142
private def node144 : Trie := .branch node125 node134 node143
private def node145 : Trie := .branch node91 node118 node144
private def node146 : Trie := .branch node63 node145 node145
private def root : Trie := node146

private def chunk0 : List (List Trit) := [[.b, .b, .b, .b, .a, .a, .a, .a], [.c, .b, .b, .b, .a, .a, .a, .a], [.b, .c, .b, .b, .a, .a, .a, .a], [.c, .c, .b, .b, .a, .a, .a, .a], [.b, .b, .c, .b, .a, .a, .a, .a], [.c, .b, .c, .b, .a, .a, .a, .a], [.b, .c, .c, .b, .a, .a, .a, .a], [.c, .c, .c, .b, .a, .a, .a, .a], [.b, .b, .b, .c, .a, .a, .a, .a], [.c, .b, .b, .c, .a, .a, .a, .a], [.b, .c, .b, .c, .a, .a, .a, .a], [.c, .c, .b, .c, .a, .a, .a, .a], [.b, .b, .c, .c, .a, .a, .a, .a], [.c, .b, .c, .c, .a, .a, .a, .a], [.b, .c, .c, .c, .a, .a, .a, .a], [.c, .c, .c, .c, .a, .a, .a, .a]]
private def chunk1 : List (List Trit) := [[.b, .b, .b, .a, .a, .b, .a, .a], [.c, .b, .b, .a, .a, .b, .a, .a], [.b, .c, .b, .a, .a, .b, .a, .a], [.c, .c, .b, .a, .a, .b, .a, .a], [.b, .b, .c, .a, .a, .b, .a, .a], [.c, .b, .c, .a, .a, .b, .a, .a], [.b, .c, .c, .a, .a, .b, .a, .a], [.c, .c, .c, .a, .a, .b, .a, .a], [.b, .b, .a, .c, .b, .b, .a, .a], [.c, .b, .a, .c, .b, .b, .a, .a], [.b, .c, .a, .c, .b, .b, .a, .a], [.c, .c, .a, .c, .b, .b, .a, .a], [.b, .a, .b, .c, .b, .b, .a, .a], [.c, .a, .b, .c, .b, .b, .a, .a], [.b, .a, .c, .c, .b, .b, .a, .a], [.c, .a, .c, .c, .b, .b, .a, .a]]
private def chunk2 : List (List Trit) := [[.b, .b, .a, .c, .c, .b, .a, .a], [.c, .b, .a, .c, .c, .b, .a, .a], [.b, .c, .a, .c, .c, .b, .a, .a], [.c, .c, .a, .c, .c, .b, .a, .a], [.b, .a, .b, .c, .c, .b, .a, .a], [.c, .a, .b, .c, .c, .b, .a, .a], [.b, .a, .c, .c, .c, .b, .a, .a], [.c, .a, .c, .c, .c, .b, .a, .a], [.b, .b, .b, .a, .a, .c, .a, .a], [.c, .b, .b, .a, .a, .c, .a, .a], [.b, .c, .b, .a, .a, .c, .a, .a], [.c, .c, .b, .a, .a, .c, .a, .a], [.b, .b, .c, .a, .a, .c, .a, .a], [.c, .b, .c, .a, .a, .c, .a, .a], [.b, .c, .c, .a, .a, .c, .a, .a], [.c, .c, .c, .a, .a, .c, .a, .a]]
private def chunk3 : List (List Trit) := [[.b, .b, .a, .b, .b, .c, .a, .a], [.c, .b, .a, .b, .b, .c, .a, .a], [.b, .c, .a, .b, .b, .c, .a, .a], [.c, .c, .a, .b, .b, .c, .a, .a], [.b, .a, .b, .b, .b, .c, .a, .a], [.c, .a, .b, .b, .b, .c, .a, .a], [.b, .a, .c, .b, .b, .c, .a, .a], [.c, .a, .c, .b, .b, .c, .a, .a], [.b, .b, .a, .b, .c, .c, .a, .a], [.c, .b, .a, .b, .c, .c, .a, .a], [.b, .c, .a, .b, .c, .c, .a, .a], [.c, .c, .a, .b, .c, .c, .a, .a], [.b, .a, .b, .b, .c, .c, .a, .a], [.c, .a, .b, .b, .c, .c, .a, .a], [.b, .a, .c, .b, .c, .c, .a, .a], [.c, .a, .c, .b, .c, .c, .a, .a]]
private def chunk4 : List (List Trit) := [[.b, .b, .c, .a, .a, .a, .b, .a], [.c, .b, .c, .a, .a, .a, .b, .a], [.b, .c, .c, .a, .a, .a, .b, .a], [.c, .c, .c, .a, .a, .a, .b, .a], [.b, .a, .c, .b, .a, .a, .b, .a], [.c, .a, .c, .b, .a, .a, .b, .a], [.b, .a, .c, .c, .a, .a, .b, .a], [.c, .a, .c, .c, .a, .a, .b, .a], [.a, .b, .c, .a, .b, .a, .b, .a], [.a, .c, .c, .a, .b, .a, .b, .a], [.a, .b, .a, .b, .b, .a, .b, .a], [.a, .c, .a, .b, .b, .a, .b, .a], [.a, .a, .c, .b, .b, .a, .b, .a], [.a, .b, .a, .c, .b, .a, .b, .a], [.a, .c, .a, .c, .b, .a, .b, .a], [.a, .a, .c, .c, .b, .a, .b, .a]]
private def chunk5 : List (List Trit) := [[.a, .b, .c, .a, .c, .a, .b, .a], [.a, .c, .c, .a, .c, .a, .b, .a], [.a, .b, .a, .b, .c, .a, .b, .a], [.a, .c, .a, .b, .c, .a, .b, .a], [.a, .a, .c, .b, .c, .a, .b, .a], [.a, .b, .a, .c, .c, .a, .b, .a], [.a, .c, .a, .c, .c, .a, .b, .a], [.a, .a, .c, .c, .c, .a, .b, .a], [.b, .a, .c, .a, .a, .b, .b, .a], [.c, .a, .c, .a, .a, .b, .b, .a], [.a, .b, .c, .b, .a, .b, .b, .a], [.a, .c, .c, .b, .a, .b, .b, .a], [.a, .b, .c, .c, .a, .b, .b, .a], [.a, .c, .c, .c, .a, .b, .b, .a], [.a, .b, .a, .a, .b, .b, .b, .a], [.a, .c, .a, .a, .b, .b, .b, .a]]
private def chunk6 : List (List Trit) := [[.a, .a, .c, .a, .b, .b, .b, .a], [.b, .a, .a, .c, .b, .b, .b, .a], [.c, .a, .a, .c, .b, .b, .b, .a], [.a, .b, .a, .a, .c, .b, .b, .a], [.a, .c, .a, .a, .c, .b, .b, .a], [.a, .a, .c, .a, .c, .b, .b, .a], [.b, .a, .a, .c, .c, .b, .b, .a], [.c, .a, .a, .c, .c, .b, .b, .a], [.b, .a, .c, .a, .a, .c, .b, .a], [.c, .a, .c, .a, .a, .c, .b, .a], [.a, .b, .c, .b, .a, .c, .b, .a], [.a, .c, .c, .b, .a, .c, .b, .a], [.a, .b, .c, .c, .a, .c, .b, .a], [.a, .c, .c, .c, .a, .c, .b, .a], [.a, .b, .a, .a, .b, .c, .b, .a], [.a, .c, .a, .a, .b, .c, .b, .a]]
private def chunk7 : List (List Trit) := [[.a, .a, .c, .a, .b, .c, .b, .a], [.b, .a, .a, .b, .b, .c, .b, .a], [.c, .a, .a, .b, .b, .c, .b, .a], [.a, .b, .a, .a, .c, .c, .b, .a], [.a, .c, .a, .a, .c, .c, .b, .a], [.a, .a, .c, .a, .c, .c, .b, .a], [.b, .a, .a, .b, .c, .c, .b, .a], [.c, .a, .a, .b, .c, .c, .b, .a], [.b, .b, .b, .a, .a, .a, .c, .a], [.c, .b, .b, .a, .a, .a, .c, .a], [.b, .c, .b, .a, .a, .a, .c, .a], [.c, .c, .b, .a, .a, .a, .c, .a], [.b, .a, .b, .b, .a, .a, .c, .a], [.c, .a, .b, .b, .a, .a, .c, .a], [.b, .a, .b, .c, .a, .a, .c, .a], [.c, .a, .b, .c, .a, .a, .c, .a]]
private def chunk8 : List (List Trit) := [[.a, .b, .b, .a, .b, .a, .c, .a], [.a, .c, .b, .a, .b, .a, .c, .a], [.a, .b, .a, .b, .b, .a, .c, .a], [.a, .c, .a, .b, .b, .a, .c, .a], [.a, .a, .b, .b, .b, .a, .c, .a], [.a, .b, .a, .c, .b, .a, .c, .a], [.a, .c, .a, .c, .b, .a, .c, .a], [.a, .a, .b, .c, .b, .a, .c, .a], [.a, .b, .b, .a, .c, .a, .c, .a], [.a, .c, .b, .a, .c, .a, .c, .a], [.a, .b, .a, .b, .c, .a, .c, .a], [.a, .c, .a, .b, .c, .a, .c, .a], [.a, .a, .b, .b, .c, .a, .c, .a], [.a, .b, .a, .c, .c, .a, .c, .a], [.a, .c, .a, .c, .c, .a, .c, .a], [.a, .a, .b, .c, .c, .a, .c, .a]]
private def chunk9 : List (List Trit) := [[.b, .a, .b, .a, .a, .b, .c, .a], [.c, .a, .b, .a, .a, .b, .c, .a], [.a, .b, .b, .b, .a, .b, .c, .a], [.a, .c, .b, .b, .a, .b, .c, .a], [.a, .b, .b, .c, .a, .b, .c, .a], [.a, .c, .b, .c, .a, .b, .c, .a], [.a, .b, .a, .a, .b, .b, .c, .a], [.a, .c, .a, .a, .b, .b, .c, .a], [.a, .a, .b, .a, .b, .b, .c, .a], [.b, .a, .a, .c, .b, .b, .c, .a], [.c, .a, .a, .c, .b, .b, .c, .a], [.a, .b, .a, .a, .c, .b, .c, .a], [.a, .c, .a, .a, .c, .b, .c, .a], [.a, .a, .b, .a, .c, .b, .c, .a], [.b, .a, .a, .c, .c, .b, .c, .a], [.c, .a, .a, .c, .c, .b, .c, .a]]
private def chunk10 : List (List Trit) := [[.b, .a, .b, .a, .a, .c, .c, .a], [.c, .a, .b, .a, .a, .c, .c, .a], [.a, .b, .b, .b, .a, .c, .c, .a], [.a, .c, .b, .b, .a, .c, .c, .a], [.a, .b, .b, .c, .a, .c, .c, .a], [.a, .c, .b, .c, .a, .c, .c, .a], [.a, .b, .a, .a, .b, .c, .c, .a], [.a, .c, .a, .a, .b, .c, .c, .a], [.a, .a, .b, .a, .b, .c, .c, .a], [.b, .a, .a, .b, .b, .c, .c, .a], [.c, .a, .a, .b, .b, .c, .c, .a], [.a, .b, .a, .a, .c, .c, .c, .a], [.a, .c, .a, .a, .c, .c, .c, .a], [.a, .a, .b, .a, .c, .c, .c, .a], [.b, .a, .a, .b, .c, .c, .c, .a], [.c, .a, .a, .b, .c, .c, .c, .a]]
private def chunk11 : List (List Trit) := [[.b, .c, .b, .a, .a, .a, .a, .b], [.c, .c, .b, .a, .a, .a, .a, .b], [.b, .c, .c, .a, .a, .a, .a, .b], [.c, .c, .c, .a, .a, .a, .a, .b], [.b, .c, .a, .b, .a, .a, .a, .b], [.c, .c, .a, .b, .a, .a, .a, .b], [.b, .c, .a, .c, .a, .a, .a, .b], [.c, .c, .a, .c, .a, .a, .a, .b], [.a, .c, .b, .a, .b, .a, .a, .b], [.a, .c, .c, .a, .b, .a, .a, .b], [.a, .c, .a, .b, .b, .a, .a, .b], [.a, .a, .b, .b, .b, .a, .a, .b], [.a, .a, .c, .b, .b, .a, .a, .b], [.a, .c, .a, .c, .b, .a, .a, .b], [.a, .a, .b, .c, .b, .a, .a, .b], [.a, .a, .c, .c, .b, .a, .a, .b]]
private def chunk12 : List (List Trit) := [[.a, .c, .b, .a, .c, .a, .a, .b], [.a, .c, .c, .a, .c, .a, .a, .b], [.a, .c, .a, .b, .c, .a, .a, .b], [.a, .a, .b, .b, .c, .a, .a, .b], [.a, .a, .c, .b, .c, .a, .a, .b], [.a, .c, .a, .c, .c, .a, .a, .b], [.a, .a, .b, .c, .c, .a, .a, .b], [.a, .a, .c, .c, .c, .a, .a, .b], [.b, .c, .a, .a, .a, .b, .a, .b], [.c, .c, .a, .a, .a, .b, .a, .b], [.a, .c, .b, .b, .a, .b, .a, .b], [.a, .c, .c, .b, .a, .b, .a, .b], [.a, .c, .b, .c, .a, .b, .a, .b], [.a, .c, .c, .c, .a, .b, .a, .b], [.a, .c, .a, .a, .b, .b, .a, .b], [.a, .a, .b, .a, .b, .b, .a, .b]]
private def chunk13 : List (List Trit) := [[.a, .a, .c, .a, .b, .b, .a, .b], [.b, .a, .a, .c, .b, .b, .a, .b], [.c, .a, .a, .c, .b, .b, .a, .b], [.a, .c, .a, .a, .c, .b, .a, .b], [.a, .a, .b, .a, .c, .b, .a, .b], [.a, .a, .c, .a, .c, .b, .a, .b], [.b, .a, .a, .c, .c, .b, .a, .b], [.c, .a, .a, .c, .c, .b, .a, .b], [.b, .c, .a, .a, .a, .c, .a, .b], [.c, .c, .a, .a, .a, .c, .a, .b], [.a, .c, .b, .b, .a, .c, .a, .b], [.a, .c, .c, .b, .a, .c, .a, .b], [.a, .c, .b, .c, .a, .c, .a, .b], [.a, .c, .c, .c, .a, .c, .a, .b], [.a, .c, .a, .a, .b, .c, .a, .b], [.a, .a, .b, .a, .b, .c, .a, .b]]
private def chunk14 : List (List Trit) := [[.a, .a, .c, .a, .b, .c, .a, .b], [.b, .a, .a, .b, .b, .c, .a, .b], [.c, .a, .a, .b, .b, .c, .a, .b], [.a, .c, .a, .a, .c, .c, .a, .b], [.a, .a, .b, .a, .c, .c, .a, .b], [.a, .a, .c, .a, .c, .c, .a, .b], [.b, .a, .a, .b, .c, .c, .a, .b], [.c, .a, .a, .b, .c, .c, .a, .b], [.b, .c, .a, .a, .a, .a, .b, .b], [.c, .c, .a, .a, .a, .a, .b, .b], [.b, .a, .c, .a, .a, .a, .b, .b], [.c, .a, .c, .a, .a, .a, .b, .b], [.b, .a, .a, .b, .a, .a, .b, .b], [.c, .a, .a, .b, .a, .a, .b, .b], [.b, .a, .a, .c, .a, .a, .b, .b], [.c, .a, .a, .c, .a, .a, .b, .b]]
private def chunk15 : List (List Trit) := [[.a, .c, .a, .a, .b, .a, .b, .b], [.a, .a, .c, .a, .b, .a, .b, .b], [.a, .c, .a, .a, .c, .a, .b, .b], [.a, .a, .c, .a, .c, .a, .b, .b], [.b, .a, .a, .a, .a, .b, .b, .b], [.c, .a, .a, .a, .a, .b, .b, .b], [.a, .c, .a, .b, .a, .b, .b, .b], [.a, .a, .c, .b, .a, .b, .b, .b], [.a, .c, .a, .c, .a, .b, .b, .b], [.a, .a, .c, .c, .a, .b, .b, .b], [.b, .b, .b, .b, .b, .b, .b, .b], [.c, .b, .b, .b, .b, .b, .b, .b], [.b, .c, .b, .b, .b, .b, .b, .b], [.c, .c, .b, .b, .b, .b, .b, .b], [.b, .b, .c, .b, .b, .b, .b, .b], [.c, .b, .c, .b, .b, .b, .b, .b]]
private def chunk16 : List (List Trit) := [[.b, .b, .b, .c, .b, .b, .b, .b], [.c, .b, .b, .c, .b, .b, .b, .b], [.b, .b, .b, .b, .c, .b, .b, .b], [.c, .b, .b, .b, .c, .b, .b, .b], [.b, .c, .b, .b, .c, .b, .b, .b], [.c, .c, .b, .b, .c, .b, .b, .b], [.b, .b, .c, .b, .c, .b, .b, .b], [.c, .b, .c, .b, .c, .b, .b, .b], [.b, .b, .b, .c, .c, .b, .b, .b], [.c, .b, .b, .c, .c, .b, .b, .b], [.b, .a, .a, .a, .a, .c, .b, .b], [.c, .a, .a, .a, .a, .c, .b, .b], [.a, .c, .a, .b, .a, .c, .b, .b], [.a, .a, .c, .b, .a, .c, .b, .b], [.a, .c, .a, .c, .a, .c, .b, .b], [.a, .a, .c, .c, .a, .c, .b, .b]]
private def chunk17 : List (List Trit) := [[.b, .b, .b, .b, .b, .c, .b, .b], [.c, .b, .b, .b, .b, .c, .b, .b], [.b, .b, .b, .c, .b, .c, .b, .b], [.c, .b, .b, .c, .b, .c, .b, .b], [.b, .c, .b, .c, .b, .c, .b, .b], [.c, .c, .b, .c, .b, .c, .b, .b], [.b, .b, .c, .c, .b, .c, .b, .b], [.c, .b, .c, .c, .b, .c, .b, .b], [.b, .b, .b, .b, .c, .c, .b, .b], [.c, .b, .b, .b, .c, .c, .b, .b], [.b, .b, .b, .c, .c, .c, .b, .b], [.c, .b, .b, .c, .c, .c, .b, .b], [.b, .c, .b, .c, .c, .c, .b, .b], [.c, .c, .b, .c, .c, .c, .b, .b], [.b, .b, .c, .c, .c, .c, .b, .b], [.c, .b, .c, .c, .c, .c, .b, .b]]
private def chunk18 : List (List Trit) := [[.b, .c, .a, .a, .a, .a, .c, .b], [.c, .c, .a, .a, .a, .a, .c, .b], [.b, .a, .b, .a, .a, .a, .c, .b], [.c, .a, .b, .a, .a, .a, .c, .b], [.b, .a, .a, .b, .a, .a, .c, .b], [.c, .a, .a, .b, .a, .a, .c, .b], [.b, .a, .a, .c, .a, .a, .c, .b], [.c, .a, .a, .c, .a, .a, .c, .b], [.a, .c, .a, .a, .b, .a, .c, .b], [.a, .a, .b, .a, .b, .a, .c, .b], [.a, .c, .a, .a, .c, .a, .c, .b], [.a, .a, .b, .a, .c, .a, .c, .b], [.b, .a, .a, .a, .a, .b, .c, .b], [.c, .a, .a, .a, .a, .b, .c, .b], [.a, .c, .a, .b, .a, .b, .c, .b], [.a, .a, .b, .b, .a, .b, .c, .b]]
private def chunk19 : List (List Trit) := [[.a, .c, .a, .c, .a, .b, .c, .b], [.a, .a, .b, .c, .a, .b, .c, .b], [.b, .b, .b, .b, .b, .b, .c, .b], [.c, .b, .b, .b, .b, .b, .c, .b], [.b, .b, .c, .b, .b, .b, .c, .b], [.c, .b, .c, .b, .b, .b, .c, .b], [.b, .c, .c, .b, .b, .b, .c, .b], [.c, .c, .c, .b, .b, .b, .c, .b], [.b, .b, .c, .c, .b, .b, .c, .b], [.c, .b, .c, .c, .b, .b, .c, .b], [.b, .b, .b, .b, .c, .b, .c, .b], [.c, .b, .b, .b, .c, .b, .c, .b], [.b, .b, .c, .b, .c, .b, .c, .b], [.c, .b, .c, .b, .c, .b, .c, .b], [.b, .c, .c, .b, .c, .b, .c, .b], [.c, .c, .c, .b, .c, .b, .c, .b]]
private def chunk20 : List (List Trit) := [[.b, .b, .c, .c, .c, .b, .c, .b], [.c, .b, .c, .c, .c, .b, .c, .b], [.b, .a, .a, .a, .a, .c, .c, .b], [.c, .a, .a, .a, .a, .c, .c, .b], [.a, .c, .a, .b, .a, .c, .c, .b], [.a, .a, .b, .b, .a, .c, .c, .b], [.a, .c, .a, .c, .a, .c, .c, .b], [.a, .a, .b, .c, .a, .c, .c, .b], [.b, .b, .c, .b, .b, .c, .c, .b], [.c, .b, .c, .b, .b, .c, .c, .b], [.b, .b, .b, .c, .b, .c, .c, .b], [.c, .b, .b, .c, .b, .c, .c, .b], [.b, .b, .c, .c, .b, .c, .c, .b], [.c, .b, .c, .c, .b, .c, .c, .b], [.b, .c, .c, .c, .b, .c, .c, .b], [.c, .c, .c, .c, .b, .c, .c, .b]]
private def chunk21 : List (List Trit) := [[.b, .b, .c, .b, .c, .c, .c, .b], [.c, .b, .c, .b, .c, .c, .c, .b], [.b, .b, .b, .c, .c, .c, .c, .b], [.c, .b, .b, .c, .c, .c, .c, .b], [.b, .b, .c, .c, .c, .c, .c, .b], [.c, .b, .c, .c, .c, .c, .c, .b], [.b, .c, .c, .c, .c, .c, .c, .b], [.c, .c, .c, .c, .c, .c, .c, .b], [.b, .b, .b, .a, .a, .a, .a, .c], [.c, .b, .b, .a, .a, .a, .a, .c], [.b, .b, .c, .a, .a, .a, .a, .c], [.c, .b, .c, .a, .a, .a, .a, .c], [.b, .b, .a, .b, .a, .a, .a, .c], [.c, .b, .a, .b, .a, .a, .a, .c], [.b, .b, .a, .c, .a, .a, .a, .c], [.c, .b, .a, .c, .a, .a, .a, .c]]
private def chunk22 : List (List Trit) := [[.a, .b, .b, .a, .b, .a, .a, .c], [.a, .b, .c, .a, .b, .a, .a, .c], [.a, .b, .a, .b, .b, .a, .a, .c], [.a, .a, .b, .b, .b, .a, .a, .c], [.a, .a, .c, .b, .b, .a, .a, .c], [.a, .b, .a, .c, .b, .a, .a, .c], [.a, .a, .b, .c, .b, .a, .a, .c], [.a, .a, .c, .c, .b, .a, .a, .c], [.a, .b, .b, .a, .c, .a, .a, .c], [.a, .b, .c, .a, .c, .a, .a, .c], [.a, .b, .a, .b, .c, .a, .a, .c], [.a, .a, .b, .b, .c, .a, .a, .c], [.a, .a, .c, .b, .c, .a, .a, .c], [.a, .b, .a, .c, .c, .a, .a, .c], [.a, .a, .b, .c, .c, .a, .a, .c], [.a, .a, .c, .c, .c, .a, .a, .c]]
private def chunk23 : List (List Trit) := [[.b, .b, .a, .a, .a, .b, .a, .c], [.c, .b, .a, .a, .a, .b, .a, .c], [.a, .b, .b, .b, .a, .b, .a, .c], [.a, .b, .c, .b, .a, .b, .a, .c], [.a, .b, .b, .c, .a, .b, .a, .c], [.a, .b, .c, .c, .a, .b, .a, .c], [.a, .b, .a, .a, .b, .b, .a, .c], [.a, .a, .b, .a, .b, .b, .a, .c], [.a, .a, .c, .a, .b, .b, .a, .c], [.b, .a, .a, .c, .b, .b, .a, .c], [.c, .a, .a, .c, .b, .b, .a, .c], [.a, .b, .a, .a, .c, .b, .a, .c], [.a, .a, .b, .a, .c, .b, .a, .c], [.a, .a, .c, .a, .c, .b, .a, .c], [.b, .a, .a, .c, .c, .b, .a, .c], [.c, .a, .a, .c, .c, .b, .a, .c]]
private def chunk24 : List (List Trit) := [[.b, .b, .a, .a, .a, .c, .a, .c], [.c, .b, .a, .a, .a, .c, .a, .c], [.a, .b, .b, .b, .a, .c, .a, .c], [.a, .b, .c, .b, .a, .c, .a, .c], [.a, .b, .b, .c, .a, .c, .a, .c], [.a, .b, .c, .c, .a, .c, .a, .c], [.a, .b, .a, .a, .b, .c, .a, .c], [.a, .a, .b, .a, .b, .c, .a, .c], [.a, .a, .c, .a, .b, .c, .a, .c], [.b, .a, .a, .b, .b, .c, .a, .c], [.c, .a, .a, .b, .b, .c, .a, .c], [.a, .b, .a, .a, .c, .c, .a, .c], [.a, .a, .b, .a, .c, .c, .a, .c], [.a, .a, .c, .a, .c, .c, .a, .c], [.b, .a, .a, .b, .c, .c, .a, .c], [.c, .a, .a, .b, .c, .c, .a, .c]]
private def chunk25 : List (List Trit) := [[.b, .b, .a, .a, .a, .a, .b, .c], [.c, .b, .a, .a, .a, .a, .b, .c], [.b, .a, .c, .a, .a, .a, .b, .c], [.c, .a, .c, .a, .a, .a, .b, .c], [.b, .a, .a, .b, .a, .a, .b, .c], [.c, .a, .a, .b, .a, .a, .b, .c], [.b, .a, .a, .c, .a, .a, .b, .c], [.c, .a, .a, .c, .a, .a, .b, .c], [.a, .b, .a, .a, .b, .a, .b, .c], [.a, .a, .c, .a, .b, .a, .b, .c], [.a, .b, .a, .a, .c, .a, .b, .c], [.a, .a, .c, .a, .c, .a, .b, .c], [.b, .a, .a, .a, .a, .b, .b, .c], [.c, .a, .a, .a, .a, .b, .b, .c], [.a, .b, .a, .b, .a, .b, .b, .c], [.a, .a, .c, .b, .a, .b, .b, .c]]
private def chunk26 : List (List Trit) := [[.a, .b, .a, .c, .a, .b, .b, .c], [.a, .a, .c, .c, .a, .b, .b, .c], [.b, .b, .b, .b, .b, .b, .b, .c], [.c, .b, .b, .b, .b, .b, .b, .c], [.b, .c, .b, .b, .b, .b, .b, .c], [.c, .c, .b, .b, .b, .b, .b, .c], [.b, .c, .c, .b, .b, .b, .b, .c], [.c, .c, .c, .b, .b, .b, .b, .c], [.b, .c, .b, .c, .b, .b, .b, .c], [.c, .c, .b, .c, .b, .b, .b, .c], [.b, .b, .b, .b, .c, .b, .b, .c], [.c, .b, .b, .b, .c, .b, .b, .c], [.b, .c, .b, .b, .c, .b, .b, .c], [.c, .c, .b, .b, .c, .b, .b, .c], [.b, .c, .c, .b, .c, .b, .b, .c], [.c, .c, .c, .b, .c, .b, .b, .c]]
private def chunk27 : List (List Trit) := [[.b, .c, .b, .c, .c, .b, .b, .c], [.c, .c, .b, .c, .c, .b, .b, .c], [.b, .a, .a, .a, .a, .c, .b, .c], [.c, .a, .a, .a, .a, .c, .b, .c], [.a, .b, .a, .b, .a, .c, .b, .c], [.a, .a, .c, .b, .a, .c, .b, .c], [.a, .b, .a, .c, .a, .c, .b, .c], [.a, .a, .c, .c, .a, .c, .b, .c], [.b, .c, .b, .b, .b, .c, .b, .c], [.c, .c, .b, .b, .b, .c, .b, .c], [.b, .b, .b, .c, .b, .c, .b, .c], [.c, .b, .b, .c, .b, .c, .b, .c], [.b, .c, .b, .c, .b, .c, .b, .c], [.c, .c, .b, .c, .b, .c, .b, .c], [.b, .c, .c, .c, .b, .c, .b, .c], [.c, .c, .c, .c, .b, .c, .b, .c]]
private def chunk28 : List (List Trit) := [[.b, .c, .b, .b, .c, .c, .b, .c], [.c, .c, .b, .b, .c, .c, .b, .c], [.b, .b, .b, .c, .c, .c, .b, .c], [.c, .b, .b, .c, .c, .c, .b, .c], [.b, .c, .b, .c, .c, .c, .b, .c], [.c, .c, .b, .c, .c, .c, .b, .c], [.b, .c, .c, .c, .c, .c, .b, .c], [.c, .c, .c, .c, .c, .c, .b, .c], [.b, .b, .a, .a, .a, .a, .c, .c], [.c, .b, .a, .a, .a, .a, .c, .c], [.b, .a, .b, .a, .a, .a, .c, .c], [.c, .a, .b, .a, .a, .a, .c, .c], [.b, .a, .a, .b, .a, .a, .c, .c], [.c, .a, .a, .b, .a, .a, .c, .c], [.b, .a, .a, .c, .a, .a, .c, .c], [.c, .a, .a, .c, .a, .a, .c, .c]]
private def chunk29 : List (List Trit) := [[.a, .b, .a, .a, .b, .a, .c, .c], [.a, .a, .b, .a, .b, .a, .c, .c], [.a, .b, .a, .a, .c, .a, .c, .c], [.a, .a, .b, .a, .c, .a, .c, .c], [.b, .a, .a, .a, .a, .b, .c, .c], [.c, .a, .a, .a, .a, .b, .c, .c], [.a, .b, .a, .b, .a, .b, .c, .c], [.a, .a, .b, .b, .a, .b, .c, .c], [.a, .b, .a, .c, .a, .b, .c, .c], [.a, .a, .b, .c, .a, .b, .c, .c], [.b, .c, .b, .b, .b, .b, .c, .c], [.c, .c, .b, .b, .b, .b, .c, .c], [.b, .b, .c, .b, .b, .b, .c, .c], [.c, .b, .c, .b, .b, .b, .c, .c], [.b, .c, .c, .b, .b, .b, .c, .c], [.c, .c, .c, .b, .b, .b, .c, .c]]
private def chunk30 : List (List Trit) := [[.b, .c, .c, .c, .b, .b, .c, .c], [.c, .c, .c, .c, .b, .b, .c, .c], [.b, .c, .b, .b, .c, .b, .c, .c], [.c, .c, .b, .b, .c, .b, .c, .c], [.b, .b, .c, .b, .c, .b, .c, .c], [.c, .b, .c, .b, .c, .b, .c, .c], [.b, .c, .c, .b, .c, .b, .c, .c], [.c, .c, .c, .b, .c, .b, .c, .c], [.b, .c, .c, .c, .c, .b, .c, .c], [.c, .c, .c, .c, .c, .b, .c, .c], [.b, .a, .a, .a, .a, .c, .c, .c], [.c, .a, .a, .a, .a, .c, .c, .c], [.a, .b, .a, .b, .a, .c, .c, .c], [.a, .a, .b, .b, .a, .c, .c, .c], [.a, .b, .a, .c, .a, .c, .c, .c], [.a, .a, .b, .c, .a, .c, .c, .c]]
private def chunk31 : List (List Trit) := [[.b, .c, .c, .b, .b, .c, .c, .c], [.c, .c, .c, .b, .b, .c, .c, .c], [.b, .c, .b, .c, .b, .c, .c, .c], [.c, .c, .b, .c, .b, .c, .c, .c], [.b, .b, .c, .c, .b, .c, .c, .c], [.c, .b, .c, .c, .b, .c, .c, .c], [.b, .c, .c, .c, .b, .c, .c, .c], [.c, .c, .c, .c, .b, .c, .c, .c], [.b, .c, .c, .b, .c, .c, .c, .c], [.c, .c, .c, .b, .c, .c, .c, .c], [.b, .c, .b, .c, .c, .c, .c, .c], [.c, .c, .b, .c, .c, .c, .c, .c], [.b, .b, .c, .c, .c, .c, .c, .c], [.c, .b, .c, .c, .c, .c, .c, .c], [.b, .c, .c, .c, .c, .c, .c, .c], [.c, .c, .c, .c, .c, .c, .c, .c]]

private def codes : List (List Trit) := chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 ++ chunk8 ++ chunk9 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++ chunk16 ++ chunk17 ++ chunk18 ++ chunk19 ++ chunk20 ++ chunk21 ++ chunk22 ++ chunk23 ++ chunk24 ++ chunk25 ++ chunk26 ++ chunk27 ++ chunk28 ++ chunk29 ++ chunk30 ++ chunk31

private def entryCheck (w : List Trit) : Bool := (w.length == 8) && stored root w && reject w root root false

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check0 : chunk0.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check1 : chunk1.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check2 : chunk2.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check3 : chunk3.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check4 : chunk4.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check5 : chunk5.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check6 : chunk6.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check7 : chunk7.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check8 : chunk8.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check9 : chunk9.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check10 : chunk10.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check11 : chunk11.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check12 : chunk12.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check13 : chunk13.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check14 : chunk14.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check15 : chunk15.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check16 : chunk16.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check17 : chunk17.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check18 : chunk18.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check19 : chunk19.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check20 : chunk20.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check21 : chunk21.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check22 : chunk22.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check23 : chunk23.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check24 : chunk24.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check25 : chunk25.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check26 : chunk26.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check27 : chunk27.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check28 : chunk28.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check29 : chunk29.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check30 : chunk30.all entryCheck = true := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem check31 : chunk31.all entryCheck = true := by rfl

private theorem mergeChecks {u v : List (List Trit)}
    (hu : u.all entryCheck = true) (hv : v.all entryCheck = true) :
    (u ++ v).all entryCheck = true := by
  rw [List.all_append, hu, hv]
  rfl

set_option maxHeartbeats 0 in
private theorem entry_ok (w : List Trit) (hw : w ∈ codes) :
    w.length = 8 ∧ stored root w = true ∧ reject w root root false = true := by
  have hh : codes.all entryCheck = true := (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks (mergeChecks check0 check1) check2) check3) check4) check5) check6) check7) check8) check9) check10) check11) check12) check13) check14) check15) check16) check17) check18) check19) check20) check21) check22) check23) check24) check25) check26) check27) check28) check29) check30) check31)

  have ht := List.all_eq_true.mp hh w hw
  simp only [entryCheck, Bool.and_eq_true, beq_iff_eq] at ht
  exact ⟨ht.1.1, ht.1.2, ht.2⟩

set_option maxRecDepth 3000 in
private theorem codes_len : codes.length = 512 := by rfl

private def strictKeys : List (List Trit) → Bool
  | [] => true
  | [_] => true
  | x :: y :: xs => decide (key x < key y) && strictKeys (y :: xs)

private theorem strict_pairwise (l : List (List Trit)) (h : strictKeys l = true) :
    l.Pairwise (fun x y => key x < key y) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [strictKeys, Bool.and_eq_true, decide_eq_true_eq] at h
      have htail := ih h.2
      apply List.pairwise_cons.mpr
      refine ⟨?_, htail⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact h.1
      · exact lt_trans h.1 ((List.pairwise_cons.mp htail).1 z hz)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem codes_strict : strictKeys codes = true := by rfl

private theorem codes_nodup : codes.Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  exact (strict_pairwise _ codes_strict).imp (fun h => fun he => (ne_of_lt h) (congrArg key he))

private theorem isCap_image : IsCap (codes.toFinset.image decode) := by
  intro x hx y hy z hz hxy _ _ hsum
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
  simp only [List.mem_toFinset] at hp hq hr
  have hpl := (entry_ok _ hp).1
  have hql := (entry_ok _ hq).1
  have hrl := (entry_ok _ hr).1
  have hs : ZeroSum p q r := by
    apply zero_of_coords p q r (hql.trans hpl.symm) (hrl.trans hpl.symm)
    intro i hi
    exact congrFun hsum ⟨i, by omega⟩
  exact hxy (congrArg decode (reject_sound hs root root false
    (entry_ok _ hq).2.1 (entry_ok _ hr).2.1 (entry_ok _ hp).2.2).2)

private theorem card_image : (codes.toFinset.image decode).card = 512 := by
  rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup codes_nodup, codes_len]
  intro p hp q hq he
  exact decode_inj (entry_ok _ (List.mem_toFinset.mp hp)).1
    (entry_ok _ (List.mem_toFinset.mp hq)).1 he

end CapTrieEight

open OMA.S_aist_cap_set_dimension_8

theorem OMA.solution : type_of% @OMA.S_aist_cap_set_dimension_8.main := by
  change 512 ≤ r₃ 8
  unfold r₃
  apply le_csSup
  · use Fintype.card (Fin 8 → ZMod 3)
    rintro k ⟨S, _, rfl⟩
    exact Finset.card_le_univ S
  · exact ⟨_, CapTrieEight.isCap_image, CapTrieEight.card_image⟩
