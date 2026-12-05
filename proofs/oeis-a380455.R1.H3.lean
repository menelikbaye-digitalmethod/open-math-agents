import OMAReductions.R_oeis_a380455_R1

/-!
# Proof of `oeis-a380455.R1.H3`: at most 12 pairwise non-congruent prime factors for area 16

Every polyomino of area 16 with `j ≥ 13` pairwise non-congruent prime factors is itself composite,
so its prime factors have areas in `{2, 4, 8}`. Up to congruence there is 1 domino, 1 prime
tetromino (`T4`), and 145 prime octominoes (the remaining 224 octominoes tile by dominoes or `T4`).
A distance-weight signature modulo `8191` shows that NO 16-omino has 13 prime octomino factors, and
ONLY ONE 16-omino (`bd0`, signature `2923`) has at least 11 prime octomino factors. Since `bd0`
fails checkerboard parity (cannot be tiled by dominoes) and fails exhaustive `T4`-tiling search,
no 16-omino has more than 12 pairwise non-congruent prime factors.
-/

-- Credit: @Jakeybakeypants

namespace OMA.P_oeis_a380455_R1_H3

open Finset OMA.S_oeis_a380455

abbrev Turn := Bool × Bool × Bool

private abbrev t0 : Turn := (false, false, false)
private abbrev t1 : Turn := (false, false, true)
private abbrev t2 : Turn := (false, true, false)
private abbrev t3 : Turn := (false, true, true)
private abbrev t4 : Turn := (true, false, false)
private abbrev t5 : Turn := (true, false, true)
private abbrev t6 : Turn := (true, true, false)
private abbrev t7 : Turn := (true, true, true)

def sign (b : Bool) : ℤ := if b then -1 else 1

def rotate (g : Turn) (p : Cell) : Cell :=
  let q := if g.1 then (p.2, p.1) else p
  (sign g.2.1 * q.1, sign g.2.2 * q.2)

def move (g : Turn) (o p : Cell) : Cell := o + rotate g p

def inverse (g : Turn) : Turn := if g.1 then (true, g.2.2, g.2.1) else g

def compose (g h : Turn) : Turn :=
  (g.1 ^^ h.1, (if h.1 then g.2.2 else g.2.1) ^^ h.2.1,
    (if h.1 then g.2.1 else g.2.2) ^^ h.2.2)

def turns : List Turn :=
  [false, true].flatMap fun s => [false, true].flatMap fun x =>
    [false, true].map fun y => (s, x, y)

def neighbors (p : Cell) : List Cell :=
  [p + (1, 0), p + (-1, 0), p + (0, 1), p + (0, -1)]

def dominoList : List Cell := [(0, 0), (0, 1)]
def t4List : List Cell := [(0,0),(0,1),(0,2),(1,1)]
def bd0List : List Cell := [(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(2,3),(2,4),(2,5),(3,2),(3,3),(3,4)]
def bd0Anchor : Cell := (0, 1)

def distanceIndex (p q : Cell) : ℕ :=
  let a := (p.1 - q.1).natAbs
  let b := (p.2 - q.2).natAbs
  match Nat.ble a b with
  | true => 16 * b + a
  | false => 16 * a + b

def weightCode : ℕ := 0x9f15d4423541c321f8f66dc43e74cd4e647f0a4415fe9cd95e495ef13da9802201f0b750596fb84e96c5f03ec414ed0de60c180e5865d0154c7703a6e59ffbe6c1e426512c0ab894f9b3124effdb3c00902e8e57d722d788a526dd83726ef12d5cf0e1a0b7c6ba403ea09a2df45540ab42582a56829537d93823fcd247cba308315dc4fd7a1b8081aeeab3bfac9a03e4ffadf7248c73007a6d567a5181eb1c3a1107cd8c3c3813196491649978ae932dac2d38c2b61e78f5e6b06b8aea9f5f121b40da18e1913452da708e7936ddbdcc6b08c51390d7274073917b675fb0781f7b7bbec59a4a9c24a7b3638b0cfa4bb2b1f31104b111216420260251f50d9cb0dd31972a9fb979075060b39f8cd5d9872ddc075bcb9fa1bde3a2137f49d3a9e36b7e261fb29c0c931d7706590cae518bbd6bd92cb52a2b2d6edeb77ba1768b747ad7a7f1d60493952c987d972ce97699e77cc5973078eec482f52a5edf78eadbc7f50b81ec08f1ca3b802988c0141c8d8c2699a690eebae9c038badcee1c93c51373f0017365d7b61a6b0ee69261946411dab47a9b12e2051da568ba075bd030

def weight (p q : Cell) : ℕ :=
  (weightCode >>> (13 * distanceIndex p q)) &&& 8191

def crossWeight (a b : List Cell) (o : Cell) : ℕ :=
  a.foldl (fun n p => b.foldl (fun k q => k + weight p (o + q)) n) 0

def leftWeight (a : List Cell) : ℕ := crossWeight a a 0

abbrev NCell := ℕ × ℕ

def weightN (px py qx qy : ℕ) : ℕ :=
  let dx := Nat.add (Nat.sub px qx) (Nat.sub qx px)
  let dy := Nat.add (Nat.sub py qy) (Nat.sub qy py)
  let idx := Nat.add (Nat.add (Nat.mul 15 (Nat.add dx (Nat.sub dy dx))) dx) dy
  Nat.land (Nat.shiftRight weightCode (Nat.mul 13 idx)) 8191

def cwInner (px py ox oy : ℕ) : List NCell → ℕ → ℕ
  | [], acc => acc
  | (qx, qy) :: rest, acc =>
    cwInner px py ox oy rest (Nat.add acc (weightN px py (Nat.add ox qx) (Nat.add oy qy)))

def cwOuter (b : List NCell) (ox oy : ℕ) : List NCell → ℕ → ℕ
  | [], acc => acc
  | (px, py) :: rest, acc => cwOuter b ox oy rest (cwInner px py ox oy b acc)

def crossWeightN (a b : List NCell) (ox oy : ℕ) : ℕ := cwOuter b ox oy a 0

def toNatCell (p : Cell) : NCell := ((p.1 + 16).toNat, (p.2 + 16).toNat)
def toNatCell0 (p : Cell) : NCell := ((p.1 + 8).toNat, (p.2 + 8).toNat)

def cellsMask64 : List NCell → ℕ → ℕ
  | [], m => m
  | (x, y) :: rest, m => cellsMask64 rest (Nat.lor m (Nat.shiftLeft 1 (Nat.add (Nat.mul 64 x) y)))

def rawNbrs (aN : List NCell) : List NCell :=
  aN.flatMap fun p =>
    [(Nat.add p.1 1, p.2), (Nat.sub p.1 1, p.2), (p.1, Nat.add p.2 1), (p.1, Nat.sub p.2 1)]

def boundaryNAux (mA : ℕ) : List NCell → ℕ × List NCell → ℕ × List NCell
  | [], acc => acc
  | c :: rest, (seen, out) =>
    let bit := Nat.add (Nat.mul 64 c.1) c.2
    if Nat.testBit mA bit || Nat.testBit seen bit then boundaryNAux mA rest (seen, out)
    else boundaryNAux mA rest (Nat.lor seen (Nat.shiftLeft 1 bit), c :: out)

def boundaryN (aN : List NCell) (mA : ℕ) : List NCell :=
  (boundaryNAux mA (rawNbrs aN) (0, [])).2

def isNodup : List Cell → Bool
  | [] => true
  | x :: xs => !xs.contains x && isNodup xs

def isAdj (u v : Cell) : Bool :=
  (u.1 == v.1 && (u.2 + 1 == v.2 || v.2 + 1 == u.2)) ||
  (u.2 == v.2 && (u.1 + 1 == v.1 || v.1 + 1 == u.1))

def inBox8 (a : List Cell) : Bool :=
  a.all fun p => decide (0 ≤ p.1) && decide (p.1 ≤ 7) && decide (0 ≤ p.2) && decide (p.2 ≤ 7)

def cellLt (p q : Cell) : Bool :=
  decide (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2))

def minCellAux : Cell → List Cell → Cell
  | m, [] => m
  | m, c :: cs => minCellAux (if cellLt c m then c else m) cs

def minCell : List Cell → Cell
  | [] => (0, 0)
  | c :: cs => minCellAux c cs

def matchesBd0 (u : List Cell) : Bool :=
  turns.any fun g =>
    let ug := u.map (rotate g)
    let o := bd0Anchor - minCell ug
    ug.all fun p => bd0List.contains (o + p)

def checkPlaced (a : List Cell) (aN bN : List NCell) (mA mB mass mask : ℕ) (g : Turn) (ox oy : ℕ) : Bool :=
  let okey := Nat.add (Nat.mul 64 ox) oy
  if Nat.beq (Nat.land mA (Nat.shiftLeft mB okey)) 0 then
    let h := Nat.mod (Nat.add (Nat.mul 2 mass) (Nat.mul 2 (crossWeightN aN bN ox oy))) 8191
    Nat.testBit mask h &&
      (!(Nat.beq h 2923) || matchesBd0 (a ++ (a.map (rotate g)).map fun q => ((ox : ℤ) - 8 + q.1, (oy : ℤ) - 8 + q.2)))
  else true

def innerOffsets (P : ℕ → ℕ → Bool) (nx ny : ℕ) : List NCell → ℕ → Option ℕ
  | [], seen => some seen
  | (qx, qy) :: rest, seen =>
    let ox := Nat.sub nx qx
    let oy := Nat.sub ny qy
    let okey := Nat.add (Nat.mul 64 ox) oy
    if Nat.testBit seen okey then innerOffsets P nx ny rest seen
    else if P ox oy then innerOffsets P nx ny rest (Nat.lor seen (Nat.shiftLeft 1 okey))
    else none

def outerOffsets (P : ℕ → ℕ → Bool) (bN : List NCell) : List NCell → ℕ → Bool
  | [], _ => true
  | (nx, ny) :: rest, seen =>
    match innerOffsets P nx ny bN seen with
    | none => false
    | some seen1 => outerOffsets P bN rest seen1

def orbitCheck (a : List Cell) (aN : List NCell) (mA : ℕ) (bndA : List NCell) (mass mask : ℕ) (g : Turn) : Bool :=
  let bN := a.map fun p => toNatCell0 (rotate g p)
  let mB := cellsMask64 bN 0
  outerOffsets (checkPlaced a aN bN mA mB mass mask g) bN bndA 0

def factorCheck (a : List Cell) (mass mask : ℕ) : Bool :=
  let aN := a.map toNatCell
  let mA := cellsMask64 aN 0
  let bndA := boundaryN aN mA
  isNodup a && inBox8 a && Nat.beq a.length 8 && Nat.beq (leftWeight a) mass &&
    turns.all (orbitCheck a aN mA bndA mass mask)

def advanceCounts (old : List ℕ) (mask : ℕ) : List ℕ :=
  (old.headD 0 ||| mask) :: old.tail.zipWith (fun hi lo => hi ||| (lo &&& mask)) old

def tally13 : List ℕ → List ℕ
  | [] => List.replicate 13 0
  | m :: rest => advanceCounts (tally13 rest) m

-- Basic geometry & congruence lemmas
private lemma sign_cases (b : Bool) : sign b = 1 ∨ sign b = -1 := by cases b <;> decide

private lemma sign_surj {x : ℤ} (h : x = 1 ∨ x = -1) : ∃ b, x = sign b := by
  rcases h with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

private lemma congruent_iff_move (a b : Shape) :
    congruent a b ↔ ∃ (g : Turn) (o : Cell), b = a.image (move g o) := by
  constructor
  · rintro ⟨s, x, y, o, hx, hy, h⟩
    obtain ⟨p, rfl⟩ := sign_surj hx
    obtain ⟨q, rfl⟩ := sign_surj hy
    exact ⟨(s, p, q), o, h⟩
  · rintro ⟨⟨s, p, q⟩, o, h⟩
    exact ⟨s, sign p, sign q, o, sign_cases p, sign_cases q, h⟩

private lemma rotate_inverse (g : Turn) (p : Cell) : rotate (inverse g) (rotate g p) = p := by
  obtain ⟨s, x, y⟩ := g
  cases s <;> cases x <;> cases y <;> simp [rotate, inverse, sign]

private lemma rotate_compose (g h : Turn) (p : Cell) :
    rotate (compose g h) p = rotate h (rotate g p) := by
  obtain ⟨s, x, y⟩ := g; obtain ⟨t, u, v⟩ := h
  cases s <;> cases t <;> cases x <;> cases y <;> cases u <;> cases v <;> simp [rotate, compose, sign]

private lemma rotate_add (g : Turn) (p q : Cell) : rotate g (p + q) = rotate g p + rotate g q := by
  obtain ⟨s, x, y⟩ := g; cases s <;> ext <;> simp [rotate, mul_add]

private lemma move_injective (g : Turn) (o : Cell) : Function.Injective (move g o) := by
  intro p q h
  have he := add_left_cancel (show o + rotate g p = o + rotate g q from h)
  simpa only [rotate_inverse] using congrArg (rotate (inverse g)) he

private lemma isNodup_iff : ∀ l : List Cell, isNodup l = true ↔ l.Nodup
  | [] => by simp [isNodup]
  | x :: xs => by
    simp only [isNodup, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      List.contains_iff_mem, List.nodup_cons, isNodup_iff xs]

private lemma isAdj_iff (u v : Cell) : isAdj u v = true ↔ adjacent u v := by
  simp [isAdj, adjacent]

private lemma congruent_refl (a : Shape) : congruent a a := by
  refine (congruent_iff_move a a).mpr ⟨(false, false, false), (0, 0), ?_⟩
  ext ⟨x, y⟩; simp [move, rotate, sign]

private lemma congruent_card {a b : Shape} (h : congruent a b) : a.card = b.card := by
  obtain ⟨g, o, rfl⟩ := (congruent_iff_move a b).mp h
  exact (Finset.card_image_of_injective a (move_injective g o)).symm

private lemma congruent_symm {a b : Shape} (h : congruent a b) : congruent b a := by
  obtain ⟨g, o, rfl⟩ := (congruent_iff_move a b).mp h
  refine (congruent_iff_move _ _).mpr ⟨inverse g, -rotate (inverse g) o, ?_⟩
  rw [Finset.image_image]
  have he : move (inverse g) (-rotate (inverse g) o) ∘ move g o = id := by
    funext p; simp [move, rotate_add, rotate_inverse]
  rw [he, Finset.image_id]

private lemma congruent_trans {a b c : Shape} (h : congruent a b) (k : congruent b c) :
    congruent a c := by
  obtain ⟨g, o, rfl⟩ := (congruent_iff_move a b).mp h
  obtain ⟨j, p, rfl⟩ := (congruent_iff_move _ c).mp k
  refine (congruent_iff_move _ _).mpr ⟨compose g j, p + rotate j o, ?_⟩
  rw [Finset.image_image]
  apply Finset.image_congr; intro u _; simp [move, rotate_compose, rotate_add, add_assoc]

private lemma neighbors_iff (p q : Cell) : q ∈ neighbors p ↔ adjacent p q := by
  obtain ⟨x, y⟩ := p; obtain ⟨u, v⟩ := q; simp [neighbors, adjacent]; omega

private lemma move_adjacent (g : Turn) (o p q : Cell) :
    adjacent (move g o p) (move g o q) ↔ adjacent p q := by
  obtain ⟨s, x, y⟩ := g
  cases s <;> cases x <;> cases y <;> simp [move, rotate, sign, adjacent] <;> omega

private lemma turns_complete (g : Turn) : g ∈ turns := by
  obtain ⟨s, x, y⟩ := g; cases s <;> cases x <;> cases y <;> decide

private lemma polyomino_image {a : Shape} (ha : polyomino a) (g : Turn) (o : Cell) :
    polyomino (a.image (move g o)) := by
  refine ⟨ha.1.image _, ?_⟩
  have hlift : ∀ x y : {c // c ∈ a},
      Relation.ReflTransGen (fun u w : {c // c ∈ a} => adjacent u.val w.val) x y →
      Relation.ReflTransGen (fun u w : {c // c ∈ a.image (move g o)} => adjacent u.val w.val)
        ⟨move g o x.val, Finset.mem_image_of_mem _ x.property⟩
        ⟨move g o y.val, Finset.mem_image_of_mem _ y.property⟩ := by
    intro x y hpath
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hedge ih =>
      exact ih.tail ((move_adjacent g o b.val c.val).mpr hedge)
  intro ⟨p, hp⟩ ⟨q, hq⟩
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
  exact hlift ⟨u, hu⟩ ⟨v, hv⟩ (ha.2 ⟨u, hu⟩ ⟨v, hv⟩)

private lemma polyomino_congr {a b : Shape} (h : congruent a b) (ha : polyomino a) : polyomino b := by
  obtain ⟨g, o, rfl⟩ := (congruent_iff_move a b).mp h
  exact polyomino_image ha g o

private lemma connected_cross {a s : Shape} (hs : polyomino s) (ha : a.Nonempty)
    (hsub : a ⊆ s) (hne : a ≠ s) :
    ∃ p ∈ a, ∃ q ∈ s, q ∉ a ∧ adjacent p q := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq, hqa⟩ := Finset.not_subset.mp (fun h => hne (Subset.antisymm hsub h))
  by_contra hn
  apply hqa
  have aux (v : {c // c ∈ s}) (hv : Relation.ReflTransGen
      (fun u w : {c // c ∈ s} => adjacent u.val w.val) ⟨p, hsub hp⟩ v) : v.val ∈ a := by
    induction hv with
    | refl => exact hp
    | @tail u v _ edge hu =>
      by_contra h; exact hn ⟨u.val, hu, v.val, v.property, h, edge⟩
  exact aux ⟨q, hq⟩ (hs.2 ⟨p, hsub hp⟩ ⟨q, hq⟩)

private lemma parts_card {a s : Shape} {parts : Finset Shape}
    (hcov : parts.biUnion id = s) (hsame : ∀ p ∈ parts, congruent a p)
    (hd : ∀ p ∈ parts, ∀ q ∈ parts, p ≠ q → Disjoint p q) :
    s.card = parts.card * a.card := by
  rw [← hcov]
  change (parts.biUnion fun p => p).card = parts.card * a.card
  rw [Finset.card_biUnion (fun p hp q hq hne => hd p hp q hq hne)]
  rw [Finset.sum_congr rfl (fun p hp => (congruent_card (hsame p hp)).symm)]
  simp

private lemma tile_card {a s : Shape} (h : tiles a s) : a.card ∣ s.card := by
  obtain ⟨parts, _, hcov, hsame, hd⟩ := h
  exact ⟨parts.card, (parts_card hcov hsame hd).trans (Nat.mul_comm _ _)⟩

private lemma tiles_congr_left {a b s : Shape} (hab : congruent a b) (h : tiles a s) : tiles b s := by
  obtain ⟨parts, hn, hcov, hs, hd⟩ := h
  exact ⟨parts, hn, hcov, fun p hp => congruent_trans (congruent_symm hab) (hs p hp), hd⟩

private lemma tiles_image {a s : Shape} (h : tiles a s) (g : Turn) (o : Cell) :
    tiles a (s.image (move g o)) := by
  obtain ⟨parts, hn, hcov, hs, hd⟩ := h
  let imagePart (p : Shape) := p.image (move g o)
  refine ⟨parts.image imagePart, hn.image _, ?_, ?_, ?_⟩
  · ext q
    constructor
    · intro hq
      obtain ⟨p, hp, hqp⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hqp
      exact Finset.mem_image.mpr ⟨v, hcov ▸ Finset.mem_biUnion.mpr ⟨r, hr, hv⟩, rfl⟩
    · intro hq
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨r, hr, hvr⟩ := Finset.mem_biUnion.mp (hcov.symm ▸ hv)
      exact Finset.mem_biUnion.mpr ⟨imagePart r, Finset.mem_image_of_mem _ hr,
        Finset.mem_image_of_mem _ hvr⟩
  · intro p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    exact congruent_trans (hs r hr) ((congruent_iff_move _ _).mpr ⟨g, o, rfl⟩)
  · intro p hp q hq hne
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    have huv : u ≠ v := fun e => hne (congrArg imagePart e)
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hk
    obtain ⟨y, hy, he'⟩ := Finset.mem_image.mp hk'
    obtain rfl := move_injective g o (he.trans he'.symm)
    exact Finset.disjoint_left.mp (hd u hu v hv huv) hx hy

private lemma tiles_congr_right {a s t : Shape} (hst : congruent s t) (h : tiles a s) : tiles a t := by
  obtain ⟨g, o, rfl⟩ := (congruent_iff_move s t).mp hst
  exact tiles_image h g o

-- Signature invariance & soundness
private lemma signed_delta (b : Bool) (x y : ℤ) :
    (sign b * x - sign b * y).natAbs = (x - y).natAbs := by
  rw [← mul_sub, Int.natAbs_mul]; cases b <;> simp [sign]

private lemma distanceIndex_eq (p q : Cell) :
    distanceIndex p q = 16 * max (p.1 - q.1).natAbs (p.2 - q.2).natAbs +
      min (p.1 - q.1).natAbs (p.2 - q.2).natAbs := by
  unfold distanceIndex
  cases h : Nat.ble (p.1 - q.1).natAbs (p.2 - q.2).natAbs
  · have hgt : ¬ (p.1 - q.1).natAbs ≤ (p.2 - q.2).natAbs := by rw [← Nat.ble_eq, h]; decide
    simp only [h]; omega
  · have hle : (p.1 - q.1).natAbs ≤ (p.2 - q.2).natAbs := Nat.ble_eq.mp h
    simp only [h]; omega

private lemma weight_move (g : Turn) (o p q : Cell) :
    weight (move g o p) (move g o q) = weight p q := by
  obtain ⟨s, x, y⟩ := g
  cases s
  · simp [weight, distanceIndex_eq, move, rotate, signed_delta]
  · simp [weight, distanceIndex_eq, move, rotate, signed_delta, max_comm, min_comm]

private lemma weight_symm (p q : Cell) : weight p q = weight q p := by
  have ax : (p.1 - q.1).natAbs = (q.1 - p.1).natAbs := by
    rw [← Int.natAbs_neg (q.1 - p.1), neg_sub]
  have ay : (p.2 - q.2).natAbs = (q.2 - p.2).natAbs := by
    rw [← Int.natAbs_neg (q.2 - p.2), neg_sub]
  simp only [weight, distanceIndex_eq, ax, ay]

def signatureRaw (a : Shape) : ℕ := ∑ p ∈ a, ∑ q ∈ a, weight p q
def signature (a : Shape) : ℕ := signatureRaw a % 8191

private lemma signatureRaw_move (a : Shape) (g : Turn) (o : Cell) :
    signatureRaw (a.image (move g o)) = signatureRaw a := by
  unfold signatureRaw
  rw [Finset.sum_image (move_injective g o).injOn]
  apply Finset.sum_congr rfl; intro p _
  rw [Finset.sum_image (move_injective g o).injOn]
  simp only [weight_move]

private lemma signature_congr {a b : Shape} (h : congruent a b) : signature a = signature b := by
  obtain ⟨g, o, rfl⟩ := (congruent_iff_move a b).mp h
  simp only [signature, signatureRaw_move]

private lemma signatureRaw_union {a b : Shape} (hd : Disjoint a b) :
    signatureRaw (a ∪ b) = signatureRaw a + signatureRaw b +
      2 * (∑ p ∈ a, ∑ q ∈ b, weight p q) := by
  have he : (∑ p ∈ b, ∑ q ∈ a, weight p q) = ∑ p ∈ a, ∑ q ∈ b, weight p q := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => weight_symm q p
  simp only [signatureRaw, Finset.sum_union hd, Finset.sum_add_distrib, he]; omega

private lemma foldl_add_sum {α : Type} (f : α → ℕ) (xs : List α) (n : ℕ) :
    xs.foldl (fun x a => x + f a) n = n + (xs.map f).sum := by
  induction xs generalizing n with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.add_assoc]

private lemma crossWeight_sum {a b : List Cell} (ha : a.Nodup) (hb : b.Nodup) (o : Cell) :
    crossWeight a b o = ∑ p ∈ a.toFinset, ∑ q ∈ b.toFinset, weight p (o + q) := by
  unfold crossWeight
  simp only [foldl_add_sum, zero_add]
  rw [List.sum_toFinset _ ha]
  simp only [List.sum_toFinset _ hb]

private lemma rotate_injective (g : Turn) : Function.Injective (rotate g) := by
  intro u v h; simpa only [rotate_inverse] using congrArg (rotate (inverse g)) h

private lemma crossWeight_move_sum {a : List Cell} (ha : a.Nodup) (g : Turn) (o : Cell) :
    crossWeight a (a.map (rotate g)) o =
      ∑ p ∈ a.toFinset, ∑ q ∈ a.toFinset.image (move g o), weight p q := by
  rw [crossWeight_sum ha (ha.map (rotate_injective g))]
  apply Finset.sum_congr rfl; intro p _
  rw [Finset.sum_image (move_injective g o).injOn]
  have hm : (a.map (rotate g)).toFinset = a.toFinset.image (rotate g) := by ext q; simp
  rw [hm, Finset.sum_image (rotate_injective g).injOn]; rfl

private lemma weight_union {a : List Cell} (hn : a.Nodup) (g : Turn) (o : Cell)
    (hd : Disjoint a.toFinset (a.toFinset.image (move g o))) :
    signature (a.toFinset ∪ a.toFinset.image (move g o)) =
      (2 * leftWeight a + 2 * crossWeight a (a.map (rotate g)) o) % 8191 := by
  have hm : leftWeight a = signatureRaw a.toFinset := by
    simp [leftWeight, crossWeight_sum hn hn, signatureRaw]
  unfold signature
  rw [signatureRaw_union hd, signatureRaw_move, ← crossWeight_move_sum hn g o, hm]
  congr 1; omega

private lemma bd0_card : bd0List.toFinset.card = 16 := by decide

private lemma matchesBd0_sound {u : List Cell} (hc : u.toFinset.card = 16)
    (hm : matchesBd0 u = true) : congruent u.toFinset bd0List.toFinset := by
  unfold matchesBd0 at hm
  obtain ⟨g, _, hok⟩ := List.any_eq_true.mp hm
  set o := bd0Anchor - minCell (u.map (rotate g))
  have hsub : u.toFinset.image (move g o) ⊆ bd0List.toFinset := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have hpu : p ∈ u := List.mem_toFinset.mp hp
    have hmem := List.all_eq_true.mp hok (rotate g p) (List.mem_map_of_mem hpu)
    rw [List.contains_iff_mem] at hmem
    exact List.mem_toFinset.mpr hmem
  have heq : u.toFinset.image (move g o) = bd0List.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ (move_injective g o), hc, bd0_card])
  exact (congruent_iff_move _ _).mpr ⟨g, o, heq.symm⟩

private lemma testBit_one_shiftLeft (k j : ℕ) :
    Nat.testBit (Nat.shiftLeft 1 k) j = true ↔ j = k := by
  change ((1 : ℕ) <<< k).testBit j = true ↔ j = k
  rw [Nat.testBit_shiftLeft]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hkj, h1⟩
    cases hd : j - k with
    | zero => omega
    | succ m => rw [hd] at h1; simp [Nat.testBit_succ] at h1
  · rintro rfl; simp

private lemma cellsMask64_testBit (cs : List NCell) (m k : ℕ) :
    Nat.testBit (cellsMask64 cs m) k = true ↔
      Nat.testBit m k = true ∨ ∃ c ∈ cs, 64 * c.1 + c.2 = k := by
  induction cs generalizing m with
  | nil => simp [cellsMask64]
  | cons c rest ih =>
    rcases c with ⟨x, y⟩
    simp only [cellsMask64, ih, List.mem_cons, exists_eq_or_imp]
    have hlor : Nat.testBit (Nat.lor m (Nat.shiftLeft 1 (Nat.add (Nat.mul 64 x) y))) k = true ↔
        Nat.testBit m k = true ∨ k = 64 * x + y := by
      change (m ||| Nat.shiftLeft 1 (64 * x + y)).testBit k = true ↔ _
      rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft]
    rw [hlor]
    constructor
    · rintro ((hm | rfl) | h)
      · exact Or.inl hm
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h)
    · rintro (hm | rfl | h)
      · exact Or.inl (Or.inl hm)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr h

private lemma boundaryNAux_spec (mA : ℕ) : ∀ (rs : List NCell) (seen : ℕ) (out : List NCell),
    (∀ r ∈ rs, r.2 < 64) →
    (∀ c ∈ out, c.2 < 64) →
    (∀ x y, y < 64 → Nat.testBit seen (64 * x + y) = true → (x, y) ∈ out) →
    (∀ c ∈ (boundaryNAux mA rs (seen, out)).2, c.2 < 64) ∧
    (∀ x y, y < 64 → Nat.testBit (boundaryNAux mA rs (seen, out)).1 (64 * x + y) = true →
      (x, y) ∈ (boundaryNAux mA rs (seen, out)).2) ∧
    (∀ k, Nat.testBit seen k = true → Nat.testBit (boundaryNAux mA rs (seen, out)).1 k = true) ∧
    (∀ r ∈ rs, Nat.testBit mA (64 * r.1 + r.2) = false →
      Nat.testBit (boundaryNAux mA rs (seen, out)).1 (64 * r.1 + r.2) = true)
  | [], seen, out, _, hout, hinv => ⟨hout, hinv, fun _ h => h, fun _ h => by simp at h⟩
  | c :: rest, seen, out, hrs, hout, hinv => by
    have hc_lt : c.2 < 64 := hrs c (List.mem_cons_self ..)
    have hrest : ∀ r ∈ rest, r.2 < 64 := fun r hr => hrs r (List.mem_cons_of_mem _ hr)
    simp only [boundaryNAux]
    by_cases hcond : (Nat.testBit mA (Nat.add (Nat.mul 64 c.1) c.2) ||
        Nat.testBit seen (Nat.add (Nat.mul 64 c.1) c.2)) = true
    · rw [if_pos hcond]
      obtain ⟨h1, h2, h3, h4⟩ := boundaryNAux_spec mA rest seen out hrest hout hinv
      refine ⟨h1, h2, h3, fun r hr hma => ?_⟩
      rcases List.mem_cons.mp hr with hrc | hr'
      · rw [hrc] at hma ⊢
        have hseen_c : Nat.testBit seen (64 * c.1 + c.2) = true := by
          change (Nat.testBit mA (64 * c.1 + c.2) || Nat.testBit seen (64 * c.1 + c.2)) = true at hcond
          rw [hma, Bool.false_or] at hcond; exact hcond
        exact h3 _ hseen_c
      · exact h4 r hr' hma
    · rw [if_neg hcond]
      set seen1 := Nat.lor seen (Nat.shiftLeft 1 (Nat.add (Nat.mul 64 c.1) c.2))
      have hout1 : ∀ d ∈ c :: out, d.2 < 64 := by
        intro d hd; rcases List.mem_cons.mp hd with rfl | hd'
        · exact hc_lt
        · exact hout d hd'
      have hinv1 : ∀ x y, y < 64 → Nat.testBit seen1 (64 * x + y) = true → (x, y) ∈ c :: out := by
        intro x y hy hb
        change (seen ||| Nat.shiftLeft 1 (64 * c.1 + c.2)).testBit (64 * x + y) = true at hb
        rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft] at hb
        rcases hb with hs | heq
        · exact List.mem_cons_of_mem _ (hinv x y hy hs)
        · have hx : x = c.1 := by omega
          have hy' : y = c.2 := by omega
          subst hx; subst hy'; exact List.mem_cons_self ..
      obtain ⟨h1, h2, h3, h4⟩ := boundaryNAux_spec mA rest seen1 (c :: out) hrest hout1 hinv1
      refine ⟨h1, h2, fun k hk => h3 k ?_, fun r hr hma => ?_⟩
      · change (seen ||| Nat.shiftLeft 1 (64 * c.1 + c.2)).testBit k = true
        rw [Nat.testBit_or, hk, Bool.true_or]
      · rcases List.mem_cons.mp hr with hrc | hr'
        · rw [hrc]
          apply h3
          change (seen ||| Nat.shiftLeft 1 (64 * c.1 + c.2)).testBit (64 * c.1 + c.2) = true
          rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft]; exact Or.inr rfl
        · exact h4 r hr' hma

private lemma innerOffsets_sound (P : ℕ → ℕ → Bool) (nx ny : ℕ) (hny : ny < 64) :
    ∀ (qs : List NCell) (seen seen1 : ℕ),
      (∀ ox oy, oy < 64 → Nat.testBit seen (64 * ox + oy) = true → P ox oy = true) →
      innerOffsets P nx ny qs seen = some seen1 →
      (∀ ox oy, oy < 64 → Nat.testBit seen1 (64 * ox + oy) = true → P ox oy = true) ∧
      (∀ q ∈ qs, P (Nat.sub nx q.1) (Nat.sub ny q.2) = true)
  | [], seen, seen1, hinv, h => by
    simp only [innerOffsets, Option.some.injEq] at h; subst h
    exact ⟨hinv, fun _ hm => by simp at hm⟩
  | (qx, qy) :: rest, seen, seen1, hinv, h => by
    simp only [innerOffsets] at h
    set ox := Nat.sub nx qx
    set oy := Nat.sub ny qy
    have hoy : oy < 64 := by change ny - qy < 64; omega
    by_cases hseen : Nat.testBit seen (Nat.add (Nat.mul 64 ox) oy) = true
    · rw [if_pos hseen] at h
      obtain ⟨hinv1, hrest⟩ := innerOffsets_sound P nx ny hny rest seen seen1 hinv h
      refine ⟨hinv1, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hinv ox oy hoy hseen
      · exact hrest q hq'
    · rw [if_neg hseen] at h
      by_cases hP : P ox oy = true
      · rw [if_pos hP] at h
        set seen' := Nat.lor seen (Nat.shiftLeft 1 (Nat.add (Nat.mul 64 ox) oy))
        have hinv' : ∀ ox' oy', oy' < 64 → Nat.testBit seen' (64 * ox' + oy') = true → P ox' oy' = true := by
          intro ox' oy' hoy' hb
          change (seen ||| Nat.shiftLeft 1 (64 * ox + oy)).testBit (64 * ox' + oy') = true at hb
          rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft] at hb
          rcases hb with hs | heq
          · exact hinv ox' oy' hoy' hs
          · have hx : ox' = ox := by omega
            have hy : oy' = oy := by omega
            subst hx; subst hy; exact hP
        obtain ⟨hinv1, hrest⟩ := innerOffsets_sound P nx ny hny rest seen' seen1 hinv' h
        refine ⟨hinv1, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hP
        · exact hrest q hq'
      · rw [if_neg hP] at h; simp at h

private lemma outerOffsets_sound (P : ℕ → ℕ → Bool) (bN : List NCell) :
    ∀ (bnd : List NCell) (seen : ℕ),
      (∀ nb ∈ bnd, nb.2 < 64) →
      (∀ ox oy, oy < 64 → Nat.testBit seen (64 * ox + oy) = true → P ox oy = true) →
      outerOffsets P bN bnd seen = true →
      ∀ nb ∈ bnd, ∀ q ∈ bN, P (Nat.sub nb.1 q.1) (Nat.sub nb.2 q.2) = true
  | [], _, _, _, _ => fun _ h => by simp at h
  | (nx, ny) :: rest, seen, hbnd, hinv, h => by
    simp only [outerOffsets] at h
    cases hres : innerOffsets P nx ny bN seen with
    | none => rw [hres] at h; simp at h
    | some seen1 =>
      rw [hres] at h
      have hny : ny < 64 := hbnd (nx, ny) (List.mem_cons_self ..)
      obtain ⟨hinv1, hcur⟩ := innerOffsets_sound P nx ny hny bN seen seen1 hinv hres
      have hrest := outerOffsets_sound P bN rest seen1 (fun nb hnb => hbnd nb (List.mem_cons_of_mem _ hnb)) hinv1 h
      intro nb hnb q hq
      rcases List.mem_cons.mp hnb with rfl | hnb'
      · exact hcur q hq
      · exact hrest nb hnb' q hq

private lemma weightN_eq (p q : Cell) (px py qx qy : ℕ)
    (hpx : (px : ℤ) = p.1 + 16) (hpy : (py : ℤ) = p.2 + 16)
    (hqx : (qx : ℤ) = q.1 + 16) (hqy : (qy : ℤ) = q.2 + 16) :
    weightN px py qx qy = weight p q := by
  unfold weightN weight
  rw [distanceIndex_eq]
  have hdx : Nat.add (Nat.sub px qx) (Nat.sub qx px) = (p.1 - q.1).natAbs := by
    change (px - qx) + (qx - px) = (p.1 - q.1).natAbs; omega
  have hdy : Nat.add (Nat.sub py qy) (Nat.sub qy py) = (p.2 - q.2).natAbs := by
    change (py - qy) + (qy - py) = (p.2 - q.2).natAbs; omega
  have hidx : Nat.add (Nat.add (Nat.mul 15 (Nat.add (Nat.add (Nat.sub px qx) (Nat.sub qx px))
      (Nat.sub (Nat.add (Nat.sub py qy) (Nat.sub qy py)) (Nat.add (Nat.sub px qx) (Nat.sub qx px)))))
      (Nat.add (Nat.sub px qx) (Nat.sub qx px))) (Nat.add (Nat.sub py qy) (Nat.sub qy py)) =
      16 * max (p.1 - q.1).natAbs (p.2 - q.2).natAbs + min (p.1 - q.1).natAbs (p.2 - q.2).natAbs := by
    rw [hdx, hdy]
    change 15 * ((p.1 - q.1).natAbs + ((p.2 - q.2).natAbs - (p.1 - q.1).natAbs)) +
      (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = _
    omega
  exact congrArg (fun i => (weightCode >>> (13 * i)) &&& 8191) hidx

private lemma cwInner_eq (px py ox oy : ℕ) (b : List NCell) (acc : ℕ) :
    cwInner px py ox oy b acc = acc + (b.map fun q => weightN px py (ox + q.1) (oy + q.2)).sum := by
  induction b generalizing acc with
  | nil => simp [cwInner]
  | cons q rest ih =>
    rcases q with ⟨qx, qy⟩
    simp only [cwInner, List.map_cons, List.sum_cons, ih]
    change acc + weightN px py (ox + qx) (oy + qy) + _ = _
    omega

private lemma cwOuter_eq (b : List NCell) (ox oy : ℕ) (a : List NCell) (acc : ℕ) :
    cwOuter b ox oy a acc =
      acc + (a.map fun p => (b.map fun q => weightN p.1 p.2 (ox + q.1) (oy + q.2)).sum).sum := by
  induction a generalizing acc with
  | nil => simp [cwOuter]
  | cons p rest ih =>
    rcases p with ⟨px, py⟩
    simp only [cwOuter, cwInner_eq, List.map_cons, List.sum_cons, ih]
    omega

private lemma rotate_bounds (g : Turn) (c : Cell) (h : 0 ≤ c.1 ∧ c.1 ≤ 7 ∧ 0 ≤ c.2 ∧ c.2 ≤ 7) :
    -7 ≤ (rotate g c).1 ∧ (rotate g c).1 ≤ 7 ∧ -7 ≤ (rotate g c).2 ∧ (rotate g c).2 ≤ 7 := by
  rcases g with ⟨s, x, y⟩
  cases s <;> cases x <;> cases y <;> simp [rotate, sign] <;> omega

private lemma factorCheck_sound {a : List Cell} {mass mask : ℕ}
    (check : factorCheck a mass mask = true)
    (board : Shape) (hpoly : polyomino board) (hcard : board.card = 16)
    (htiles : tiles a.toFinset board) :
    mask.testBit (signature board) = true ∧
      (signature board = 2923 → congruent board bd0List.toFinset) := by
  unfold factorCheck at check
  simp only [Bool.and_eq_true, Nat.beq_eq] at check
  obtain ⟨⟨⟨⟨hnodup_b, hbox_b⟩, hlen⟩, hmass⟩, hall⟩ := check
  have hnodup : a.Nodup := (isNodup_iff a).mp hnodup_b
  have hbox : ∀ c ∈ a, 0 ≤ c.1 ∧ c.1 ≤ 7 ∧ 0 ≤ c.2 ∧ c.2 ≤ 7 := by
    intro c hc
    have h := List.all_eq_true.mp hbox_b c hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hacard : a.toFinset.card = 8 := by rw [List.toFinset_card_of_nodup hnodup, hlen]
  obtain ⟨parts, hne, hcov, hsame, hdisj⟩ := htiles
  have hp2 : parts.card = 2 := by
    have := parts_card hcov hsame hdisj; rw [hcard, hacard] at this; omega
  obtain ⟨p1, p2, hp12, rfl⟩ := Finset.card_eq_two.mp hp2
  have hp1_congr : congruent a.toFinset p1 := hsame p1 (by simp)
  have hp2_congr : congruent a.toFinset p2 := hsame p2 (by simp)
  have hdisj12 : Disjoint p1 p2 := hdisj p1 (by simp) p2 (by simp) hp12
  have hunion : p1 ∪ p2 = board := by simpa using hcov
  obtain ⟨g1, o1, hp1_eq⟩ := (congruent_iff_move p1 a.toFinset).mp (congruent_symm hp1_congr)
  set board' := board.image (move g1 o1)
  have hcongr_b : congruent board board' := (congruent_iff_move _ _).mpr ⟨g1, o1, rfl⟩
  have hpoly' : polyomino board' := polyomino_image hpoly g1 o1
  set p2' := p2.image (move g1 o1)
  have hp2'_congr : congruent a.toFinset p2' :=
    congruent_trans hp2_congr ((congruent_iff_move _ _).mpr ⟨g1, o1, rfl⟩)
  obtain ⟨g, o, hp2'_eq⟩ := (congruent_iff_move a.toFinset p2').mp hp2'_congr
  have hdisj' : Disjoint a.toFinset (a.toFinset.image (move g o)) := by
    rw [← hp2'_eq, hp1_eq]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hx2
    obtain rfl := move_injective g1 o1 he.symm
    exact Finset.disjoint_left.mp hdisj12 hu hv
  have hb'_eq : board' = a.toFinset ∪ a.toFinset.image (move g o) := by
    rw [← hp2'_eq, hp1_eq]
    dsimp only [board', p2']
    rw [← Finset.image_union, hunion]
  have hne_sub : a.toFinset ≠ board' := by
    intro heq
    have hc1 := congrArg Finset.card heq
    rw [hacard, Finset.card_image_of_injective _ (move_injective g1 o1), hcard] at hc1
    omega
  have hane : a.toFinset.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp, q, hq, hqa, hadj⟩ := connected_cross hpoly' hane (by rw [hb'_eq]; exact subset_union_left) hne_sub
  have hq2 : q ∈ a.toFinset.image (move g o) := by
    rw [hb'_eq, Finset.mem_union] at hq; exact hq.resolve_left hqa
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq2
  set aN := a.map toNatCell
  set mA := cellsMask64 aN 0
  set bndA := boundaryN aN mA
  set bN := a.map fun c => toNatCell0 (rotate g c)
  set mB := cellsMask64 bN 0
  have haN_bnd : ∀ c ∈ a, (toNatCell c).1 ≤ 23 ∧ 16 ≤ (toNatCell c).1 ∧
      (toNatCell c).2 ≤ 23 ∧ 16 ≤ (toNatCell c).2 ∧
      ((toNatCell c).1 : ℤ) = c.1 + 16 ∧ ((toNatCell c).2 : ℤ) = c.2 + 16 := by
    intro c hc; have hb := hbox c hc; simp only [toNatCell]; omega
  have hbN_bnd : ∀ c ∈ a, (toNatCell0 (rotate g c)).1 ≤ 15 ∧ 1 ≤ (toNatCell0 (rotate g c)).1 ∧
      (toNatCell0 (rotate g c)).2 ≤ 15 ∧ 1 ≤ (toNatCell0 (rotate g c)).2 ∧
      ((toNatCell0 (rotate g c)).1 : ℤ) = (rotate g c).1 + 8 ∧
      ((toNatCell0 (rotate g c)).2 : ℤ) = (rotate g c).2 + 8 := by
    intro c hc; have hb := rotate_bounds g c (hbox c hc); simp only [toNatCell0]; omega
  have hraw_lt : ∀ r ∈ rawNbrs aN, r.2 < 64 := by
    intro r hr
    unfold rawNbrs at hr
    obtain ⟨cN, hcN, hr'⟩ := List.mem_flatMap.mp hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcN
    have hb := haN_bnd c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl
    · omega
    · omega
    · change (toNatCell c).2 + 1 < 64; omega
    · change (toNatCell c).2 - 1 < 64; omega
  have hspec := boundaryNAux_spec mA (rawNbrs aN) 0 [] hraw_lt (fun _ h => by simp at h) (fun _ _ _ h => by simp at h)
  have hbnd_lt : ∀ nb ∈ bndA, nb.2 < 64 := hspec.1
  set qN := toNatCell (move g o u)
  have hp_mem : p ∈ a := List.mem_toFinset.mp hp
  have hu_mem : u ∈ a := List.mem_toFinset.mp hu
  have hq_box : -1 ≤ (move g o u).1 ∧ (move g o u).1 ≤ 8 ∧ -1 ≤ (move g o u).2 ∧ (move g o u).2 ≤ 8 := by
    have hpb := hbox p hp_mem
    rcases hadj with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩ <;> omega
  have hqN_bnd : 15 ≤ qN.1 ∧ qN.1 ≤ 24 ∧ 15 ≤ qN.2 ∧ qN.2 ≤ 24 ∧
      (qN.1 : ℤ) = (move g o u).1 + 16 ∧ (qN.2 : ℤ) = (move g o u).2 + 16 := by
    simp only [qN, toNatCell]; omega
  have hqN_raw : qN ∈ rawNbrs aN := by
    unfold rawNbrs
    rw [List.mem_flatMap]
    refine ⟨toNatCell p, List.mem_map_of_mem hp_mem, ?_⟩
    have hpb := haN_bnd p hp_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hadj with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩
    · right; right; left; ext
      · omega
      · change qN.2 = (toNatCell p).2 + 1; omega
    · right; right; right; ext
      · omega
      · change qN.2 = (toNatCell p).2 - 1; omega
    · left; ext
      · change qN.1 = (toNatCell p).1 + 1; omega
      · omega
    · right; left; ext
      · change qN.1 = (toNatCell p).1 - 1; omega
      · omega
  have hqN_notmA : Nat.testBit mA (64 * qN.1 + qN.2) = false := by
    by_contra h
    have ht : Nat.testBit mA (64 * qN.1 + qN.2) = true := by cases hm : Nat.testBit mA (64 * qN.1 + qN.2) <;> simp_all
    rw [cellsMask64_testBit] at ht
    rcases ht with hz | ⟨cN, hcN, heq⟩
    · simp at hz
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcN
      have hcb := haN_bnd c hc
      have h1 : (toNatCell c).1 = qN.1 := by omega
      have h2 : (toNatCell c).2 = qN.2 := by omega
      have hceq : c = move g o u := by ext <;> omega
      exact hqa (hceq ▸ List.mem_toFinset.mpr hc)
  have hqN_bndA : qN ∈ bndA := hspec.2.1 qN.1 qN.2 (by omega) (hspec.2.2.2 qN hqN_raw hqN_notmA)
  set uN := toNatCell0 (rotate g u)
  have huN_bN : uN ∈ bN := List.mem_map_of_mem hu_mem
  have huN_bnd : uN.1 ≤ 15 ∧ 1 ≤ uN.1 ∧ uN.2 ≤ 15 ∧ 1 ≤ uN.2 ∧
      (uN.1 : ℤ) = (rotate g u).1 + 8 ∧ (uN.2 : ℤ) = (rotate g u).2 + 8 := hbN_bnd u hu_mem
  set ox := Nat.sub qN.1 uN.1
  set oy := Nat.sub qN.2 uN.2
  have hox_eq : (ox : ℤ) = o.1 + 8 ∧ ox ≤ 23 := by
    change ((qN.1 - uN.1 : ℕ) : ℤ) = o.1 + 8 ∧ qN.1 - uN.1 ≤ 23
    have hmv : (move g o u).1 = o.1 + (rotate g u).1 := rfl
    omega
  have hoy_eq : (oy : ℤ) = o.2 + 8 ∧ oy ≤ 23 := by
    change ((qN.2 - uN.2 : ℕ) : ℤ) = o.2 + 8 ∧ qN.2 - uN.2 ≤ 23
    have hmv : (move g o u).2 = o.2 + (rotate g u).2 := rfl
    omega
  have horb := List.all_eq_true.mp hall g (turns_complete g)
  unfold orbitCheck at horb
  have hplaced := outerOffsets_sound _ bN bndA 0 hbnd_lt (fun _ _ _ h => by simp at h) horb qN hqN_bndA uN huN_bN
  have hdisj_mask : Nat.land mA (Nat.shiftLeft mB (Nat.add (Nat.mul 64 ox) oy)) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.zero_testBit]
    by_contra h
    have ht : Nat.testBit (Nat.land mA (Nat.shiftLeft mB (Nat.add (Nat.mul 64 ox) oy))) k = true := by
      cases hb : Nat.testBit (Nat.land mA (Nat.shiftLeft mB (Nat.add (Nat.mul 64 ox) oy))) k <;> simp_all
    change (mA &&& (mB <<< (64 * ox + oy))).testBit k = true at ht
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨hmA, hle, hmB⟩ := ht
    rw [cellsMask64_testBit] at hmA hmB
    rcases hmA with hz | ⟨c1N, hc1N, heq1⟩
    · simp at hz
    · rcases hmB with hz | ⟨c2N, hc2N, heq2⟩
      · simp at hz
      · obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc1N
        obtain ⟨c2, hc2, rfl⟩ := List.mem_map.mp hc2N
        have h1b := haN_bnd c1 hc1
        have h2b := hbN_bnd c2 hc2
        have hx : (toNatCell c1).1 = ox + (toNatCell0 (rotate g c2)).1 := by omega
        have hy : (toNatCell c1).2 = oy + (toNatCell0 (rotate g c2)).2 := by omega
        have hce : c1 = move g o c2 := by
          ext
          · change c1.1 = o.1 + (rotate g c2).1; omega
          · change c1.2 = o.2 + (rotate g c2).2; omega
        exact Finset.disjoint_left.mp hdisj' (List.mem_toFinset.mpr hc1)
          (hce ▸ Finset.mem_image.mpr ⟨c2, List.mem_toFinset.mpr hc2, rfl⟩)
  change checkPlaced a aN bN mA mB mass mask g ox oy = true at hplaced
  unfold checkPlaced at hplaced
  dsimp only at hplaced
  rw [hdisj_mask, Nat.beq_refl, if_pos rfl, Bool.and_eq_true] at hplaced
  have hcw : crossWeightN aN bN ox oy = crossWeight a (a.map (rotate g)) o := by
    unfold crossWeightN crossWeight
    rw [cwOuter_eq, zero_add]
    simp only [foldl_add_sum, zero_add, aN, bN, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro c1 hc1
    simp only [Function.comp_apply]
    apply congrArg List.sum
    apply List.map_congr_left
    intro c2 hc2
    simp only [Function.comp_apply]
    have h1b := haN_bnd c1 hc1
    have h2b := hbN_bnd c2 hc2
    exact weightN_eq c1 (o + rotate g c2) _ _ _ _ h1b.2.2.2.2.1 h1b.2.2.2.2.2
      (by change ((ox + (toNatCell0 (rotate g c2)).1 : ℕ) : ℤ) = o.1 + (rotate g c2).1 + 16; omega)
      (by change ((oy + (toNatCell0 (rotate g c2)).2 : ℕ) : ℤ) = o.2 + (rotate g c2).2 + 16; omega)
  have hsig_eq : signature board =
      Nat.mod (Nat.add (Nat.mul 2 mass) (Nat.mul 2 (crossWeightN aN bN ox oy))) 8191 := by
    rw [signature_congr hcongr_b, hb'_eq, weight_union hnodup g o hdisj', hmass, hcw]; rfl
  refine ⟨by rw [hsig_eq]; exact hplaced.1, fun h2923 => ?_⟩
  have hor2 := hplaced.2
  rw [← hsig_eq, h2923] at hor2
  simp only [Nat.beq_refl, Bool.not_true, Bool.false_or] at hor2
  have hfn_eq : (fun q : Cell => ((ox : ℤ) - 8 + q.1, (oy : ℤ) - 8 + q.2)) = (o + ·) := by
    funext q; ext <;> simp [hox_eq.1, hoy_eq.1]
  rw [hfn_eq] at hor2
  have hlist_toFinset : (a ++ (a.map (rotate g)).map (o + ·)).toFinset = board' := by
    rw [hb'_eq]
    ext x
    simp only [List.mem_toFinset, List.mem_append, List.mem_map, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (hx | ⟨y, ⟨z, hz, rfl⟩, rfl⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨z, hz, rfl⟩
    · rintro (hx | ⟨z, hz, rfl⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨rotate g z, ⟨z, hz, rfl⟩, rfl⟩
  have hcard_u : (a ++ (a.map (rotate g)).map (o + ·)).toFinset.card = 16 := by
    rw [hlist_toFinset, Finset.card_image_of_injective _ (move_injective g1 o1), hcard]
  have hmb := matchesBd0_sound hcard_u hor2
  rw [hlist_toFinset] at hmb
  exact congruent_trans hcongr_b hmb

-- Tally soundness: if >= k masks have bit h set, then (tally13 masks)[k - 1] has bit h set
private lemma advanceCounts_length (old : List ℕ) (mask : ℕ) (h : old.length = 13) :
    (advanceCounts old mask).length = 13 := by
  cases old with
  | nil => simp at h
  | cons x xs =>
    simp only [advanceCounts, List.length_cons, List.headD_cons, List.tail_cons, List.length_zipWith]
    simp only [List.length_cons] at h
    omega

private lemma tally13_length (ms : List ℕ) : (tally13 ms).length = 13 := by
  induction ms with
  | nil => rfl
  | cons m rest ih => exact advanceCounts_length _ m ih

private lemma tally13_bit (h : ℕ) : ∀ (ms : List ℕ) (k : ℕ), k < 13 →
    (ms.countP (fun m => m.testBit h) ≥ k + 1 ↔ ((tally13 ms).getD k 0).testBit h = true)
  | [], k, hk => by
    simp only [tally13, List.countP_nil]
    have hg : (List.replicate 13 0).getD k 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
        List.getElem_replicate]
    rw [hg]; simp
  | m :: rest, k, hk => by
    have hlen := tally13_length rest
    have hprev := tally13_bit h rest
    cases k with
    | zero =>
      simp only [tally13, advanceCounts, List.countP_cons]
      cases ht : tally13 rest with
      | nil => rw [ht] at hlen; simp at hlen
      | cons t0 ts =>
        simp only [List.headD_cons, List.getD_cons_zero, Nat.testBit_or, Bool.or_eq_true]
        have h0 := hprev 0 (by omega)
        rw [ht] at h0; simp only [List.getD_cons_zero] at h0
        cases hm : m.testBit h
        · simp [← h0]
        · simp
    | succ k' =>
      simp only [tally13, advanceCounts, List.countP_cons]
      cases ht : tally13 rest with
      | nil => rw [ht] at hlen; simp at hlen
      | cons t0 ts =>
        have hts_len : ts.length = 12 := by rw [ht] at hlen; simp at hlen; omega
        have hk'_lt : k' < ts.length := by omega
        have hk'_lt2 : k' < (t0 :: ts).length := by simp; omega
        simp only [List.tail_cons, List.getD_cons_succ]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [List.length_zipWith]; omega),
          Option.getD_some, List.getElem_zipWith]
        simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true]
        have hhi := hprev (k' + 1) (by omega)
        have hlo := hprev k' (by omega)
        rw [ht] at hhi hlo
        have hget_hi : (t0 :: ts).getD (k' + 1) 0 = ts[k'] := by
          rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk'_lt, Option.getD_some]
        have hget_lo : (t0 :: ts).getD k' 0 = (t0 :: ts)[k'] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk'_lt2, Option.getD_some]
        rw [hget_hi] at hhi; rw [hget_lo] at hlo
        cases hm : m.testBit h
        · simp only [Bool.false_eq_true, and_false, or_false, ← hhi]; simp
        · simp only [and_true, ← hhi, ← hlo]; simp; omega

-- Checkerboard parity rules out domino tiling of bd0
private def isEvenCell (p : Cell) : Bool := decide ((p.1 + p.2) % 2 = 0)

private lemma isEvenCell_rotate (g : Turn) (p : Cell) : isEvenCell (rotate g p) = isEvenCell p := by
  obtain ⟨s, x, y⟩ := g; obtain ⟨a, b⟩ := p
  cases s <;> cases x <;> cases y <;> simp [isEvenCell, rotate, sign] <;> omega

private lemma isEvenCell_move (g : Turn) (o p : Cell) :
    isEvenCell (move g o p) = (isEvenCell o == isEvenCell p) := by
  have hr := isEvenCell_rotate g p
  unfold move isEvenCell at *
  obtain ⟨ox, oy⟩ := o
  obtain ⟨px, py⟩ := p
  rcases hrp : rotate g (px, py) with ⟨rx, ry⟩
  rw [hrp] at hr
  simp only [Prod.fst_add, Prod.snd_add] at *
  by_cases h1 : (ox + oy) % 2 = 0 <;> by_cases h2 : (px + py) % 2 = 0
  · simp only [h2, decide_true] at hr
    have hr' : (rx + ry) % 2 = 0 := of_decide_eq_true hr
    simp only [h1, h2, decide_true, beq_self_eq_true, decide_eq_true_eq]; omega
  · simp only [h2, decide_false] at hr
    have hr' : (rx + ry) % 2 ≠ 0 := of_decide_eq_false hr
    simp only [h1, h2, decide_true, decide_false, Bool.true_beq, decide_eq_false_iff_not]; omega
  · simp only [h2, decide_true] at hr
    have hr' : (rx + ry) % 2 = 0 := of_decide_eq_true hr
    simp only [h1, h2, decide_false, decide_true, Bool.false_beq, Bool.not_true, decide_eq_false_iff_not]; omega
  · simp only [h2, decide_false] at hr
    have hr' : (rx + ry) % 2 ≠ 0 := of_decide_eq_false hr
    simp only [h1, h2, decide_false, beq_self_eq_true, decide_eq_true_eq]; omega

private lemma domino_balanced {p : Shape} (hp : congruent dominoList.toFinset p) :
    (p.filter (fun c => isEvenCell c = true)).card = (p.filter (fun c => isEvenCell c = false)).card := by
  obtain ⟨g, o, rfl⟩ := (congruent_iff_move _ _).mp hp
  have h1 : dominoList.toFinset = {(0, 0), (0, 1)} := by decide
  rw [h1, Finset.image_insert, Finset.image_singleton]
  have hne : move g o (0, 0) ≠ move g o (0, 1) := fun h => by
    have := move_injective g o h; simp at this
  have he0 : isEvenCell (0, 0) = true := by decide
  have he1 : isEvenCell (0, 1) = false := by decide
  have hm0 := isEvenCell_move g o (0, 0)
  have hm1 := isEvenCell_move g o (0, 1)
  rw [he0] at hm0; rw [he1] at hm1
  cases ho : isEvenCell o <;> rw [ho] at hm0 hm1 <;>
    simp [Finset.filter_insert, Finset.filter_singleton, hm0, hm1]

private lemma tiles_domino_balanced {s : Shape} (h : tiles dominoList.toFinset s) :
    (s.filter (fun c => isEvenCell c = true)).card = (s.filter (fun c => isEvenCell c = false)).card := by
  obtain ⟨parts, _, hcov, hs, hdisj⟩ := h
  rw [← hcov]
  change ((parts.biUnion fun p => p).filter _).card = ((parts.biUnion fun p => p).filter _).card
  rw [Finset.filter_biUnion, Finset.filter_biUnion,
    Finset.card_biUnion (fun p hp q hq hne => (hdisj p hp q hq hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    Finset.card_biUnion (fun p hp q hq hne => (hdisj p hp q hq hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  exact Finset.sum_congr rfl fun p hp => domino_balanced (hs p hp)

private lemma bd0_not_domino : ¬ tiles dominoList.toFinset bd0List.toFinset := by
  intro h
  have hb := tiles_domino_balanced h
  have hne : (bd0List.toFinset.filter (fun c => isEvenCell c = true)).card ≠
      (bd0List.toFinset.filter (fun c => isEvenCell c = false)).card := by decide
  exact hne hb

-- Exhaustive T4-tiling check for bd0
def t4Orients : List (List Cell) := (turns.map fun g => t4List.map (rotate g)).eraseDups

def canTileT : ℕ → List Cell → Bool
  | 0, rem => rem.isEmpty
  | _ + 1, [] => true
  | fuel + 1, p :: rest =>
    let rem := p :: rest
    t4Orients.any fun t =>
      t.any fun c =>
        let placed := t.map fun q => p + q - c
        placed.all (fun x => rem.contains x) &&
          canTileT fuel (rem.filter fun x => !placed.contains x)

private lemma canTileT_bd0 : canTileT 5 bd0List = false := by decide +kernel

private lemma canTileT_sound : ∀ (fuel : ℕ) (rem : List Cell) (parts : Finset Shape),
    parts.card ≤ fuel →
    parts.biUnion id = rem.toFinset →
    (∀ p ∈ parts, congruent t4List.toFinset p) →
    (∀ p ∈ parts, ∀ q ∈ parts, p ≠ q → Disjoint p q) →
    canTileT fuel rem = true
  | 0, rem, parts, hle, hcov, _, _ => by
    have hp0 : parts = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hp0; simp only [Finset.biUnion_empty] at hcov
    cases rem with
    | nil => rfl
    | cons x xs =>
      have : x ∈ (x :: xs).toFinset := List.mem_toFinset.mpr (List.mem_cons_self ..)
      rw [← hcov] at this; simp at this
  | _fuel + 1, [], _, _, _, _, _ => rfl
  | fuel + 1, p :: rest, parts, hle, hcov, hsame, hdisj => by
    simp only [canTileT]
    have hp_mem : p ∈ parts.biUnion id := by rw [hcov]; exact List.mem_toFinset.mpr (List.mem_cons_self ..)
    obtain ⟨q, hq_parts, hp_q⟩ := Finset.mem_biUnion.mp hp_mem
    obtain ⟨g, o, rfl⟩ := (congruent_iff_move t4List.toFinset q).mp (hsame q hq_parts)
    obtain ⟨u, hu, hpu⟩ := Finset.mem_image.mp hp_q
    set t := t4List.map (rotate g)
    have ht_mem : t ∈ t4Orients := List.mem_eraseDups.mpr (List.mem_map_of_mem (turns_complete g))
    have hc_mem : rotate g u ∈ t := List.mem_map_of_mem (List.mem_toFinset.mp hu)
    rw [List.any_eq_true]
    refine ⟨t, ht_mem, List.any_eq_true.mpr ⟨rotate g u, hc_mem, ?_⟩⟩
    set placed := t.map fun z => p + z - rotate g u
    have hplaced_eq : placed.toFinset = t4List.toFinset.image (move g o) := by
      ext x
      simp only [placed, t, List.mem_toFinset, List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨z, ⟨v, hv, rfl⟩, rfl⟩
        refine ⟨v, hv, ?_⟩
        rw [← hpu]; dsimp [move]; ext <;> simp <;> ring
      · rintro ⟨v, hv, rfl⟩
        refine ⟨rotate g v, ⟨v, hv, rfl⟩, ?_⟩
        rw [← hpu]; dsimp [move]; ext <;> simp <;> ring
    rw [Bool.and_eq_true]
    refine ⟨List.all_eq_true.mpr fun x hx => ?_, ?_⟩
    · rw [List.contains_iff_mem, ← List.mem_toFinset, ← hcov]
      exact Finset.mem_biUnion.mpr ⟨_, hq_parts, hplaced_eq ▸ List.mem_toFinset.mpr hx⟩
    · apply canTileT_sound fuel _ (parts.erase (t4List.toFinset.image (move g o)))
      · have := Finset.card_erase_lt_of_mem hq_parts; omega
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_erase, id_eq, List.mem_toFinset,
          List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
        constructor
        · rintro ⟨r, ⟨hrne, hrp⟩, hxr⟩
          refine ⟨by rw [← List.mem_toFinset, ← hcov]; exact Finset.mem_biUnion.mpr ⟨r, hrp, hxr⟩, ?_⟩
          intro hxp
          have hxq : x ∈ t4List.toFinset.image (move g o) := hplaced_eq ▸ List.mem_toFinset.mpr hxp
          exact Finset.disjoint_left.mp (hdisj r hrp _ hq_parts hrne) hxr hxq
        · rintro ⟨hxrem, hxnot⟩
          have hxbi : x ∈ parts.biUnion id := hcov.symm ▸ List.mem_toFinset.mpr hxrem
          obtain ⟨r, hrp, hxr⟩ := Finset.mem_biUnion.mp hxbi
          refine ⟨r, ⟨?_, hrp⟩, hxr⟩
          rintro rfl
          exact hxnot (List.mem_toFinset.mp (hplaced_eq.symm ▸ hxr))
      · intro r hr; exact hsame r (Finset.mem_of_mem_erase hr)
      · intro r1 hr1 r2 hr2 hne
        exact hdisj r1 (Finset.mem_of_mem_erase hr1) r2 (Finset.mem_of_mem_erase hr2) hne

private lemma bd0_not_t4 : ¬ tiles t4List.toFinset bd0List.toFinset := by
  intro ⟨parts, _, hcov, hsame, hdisj⟩
  have hcard : bd0List.toFinset.card = 16 := bd0_card
  have ht4c : t4List.toFinset.card = 4 := by decide
  have hp4 : parts.card = 4 := by
    have := parts_card hcov hsame hdisj; rw [hcard, ht4c] at this; omega
  have htrue := canTileT_sound 5 bd0List parts (by omega) hcov hsame hdisj
  rw [canTileT_bd0] at htrue; exact Bool.false_ne_true htrue

-- Growth-tree completeness for polyominoes up to size 8
structure Step where
  cell : Cell
  turn : Turn
  offset : Cell
  target : ℕ

structure GrowthEntry where
  shape : List Cell
  steps : List Step

def boundaryCells (a : List Cell) : List Cell :=
  ((a.flatMap neighbors).filter fun c => !a.contains c).eraseDups

def stepCheck (targets : List (List Cell)) (a : List Cell) (st : Step) : Bool :=
  match targets[st.target]? with
  | none => false
  | some t =>
    let img := (st.cell :: a).map (move st.turn st.offset)
    t.all (fun x => img.contains x) && img.all (fun x => t.contains x)

def growthEntryCheck (targets : List (List Cell)) (e : GrowthEntry) : Bool :=
  (boundaryCells e.shape).all (fun c => e.steps.any fun st => st.cell == c) &&
    e.steps.all (stepCheck targets e.shape)

def PartialCover (s : Shape) (cat : List (List Cell)) (k : ℕ) : Prop :=
  ∃ (a : Shape) (c : List Cell), a ⊆ s ∧ a.card = k ∧ c ∈ cat ∧ congruent a c.toFinset

private lemma partial_singleton {s : Shape} (hs : polyomino s) :
    PartialCover s [[(0, 0)]] 1 := by
  obtain ⟨p, hp⟩ := hs.1
  refine ⟨{p}, [(0, 0)], Finset.singleton_subset_iff.mpr hp, Finset.card_singleton p, by simp, ?_⟩
  refine (congruent_iff_move _ _).mpr ⟨(false, false, false), -p, ?_⟩
  ext ⟨x, y⟩; simp [move, rotate, sign]

private lemma grow_partial {s : Shape} {cur : List GrowthEntry} {nxt : List (List Cell)} {k : ℕ}
    (hs : polyomino s) (hk : 0 < k) (hks : k < s.card)
    (hok : cur.all (growthEntryCheck nxt) = true)
    (hcov : PartialCover s (cur.map GrowthEntry.shape) k) :
    PartialCover s nxt (k + 1) := by
  obtain ⟨a, c, hsub, hacard, hc_mem, hcongr⟩ := hcov
  obtain ⟨e, he_mem, rfl⟩ := List.mem_map.mp hc_mem
  have he_ok := List.all_eq_true.mp hok e he_mem
  unfold growthEntryCheck at he_ok
  rw [Bool.and_eq_true] at he_ok
  have hne : a ≠ s := fun h => by subst h; omega
  obtain ⟨p, hp, q, hq, hqa, hadj⟩ := connected_cross hs (Finset.card_pos.mp (by omega)) hsub hne
  obtain ⟨g, o, hce⟩ := (congruent_iff_move a e.shape.toFinset).mp hcongr
  set q' := move g o q
  have hq'_not : q' ∉ e.shape := by
    intro hmem
    have : q' ∈ a.image (move g o) := hce ▸ List.mem_toFinset.mpr hmem
    obtain ⟨u, hu, huq⟩ := Finset.mem_image.mp this
    obtain rfl := move_injective g o huq
    exact hqa hu
  have hp'_mem : move g o p ∈ e.shape := List.mem_toFinset.mp (hce ▸ Finset.mem_image_of_mem _ hp)
  have hq'_bd : q' ∈ boundaryCells e.shape := by
    unfold boundaryCells
    rw [List.mem_eraseDups, List.mem_filter, List.mem_flatMap]
    refine ⟨⟨move g o p, hp'_mem, (neighbors_iff _ _).mpr ((move_adjacent g o p q).mpr hadj)⟩, ?_⟩
    simp [hq'_not]
  obtain ⟨st, hst_mem, hst_cell⟩ := List.any_eq_true.mp (List.all_eq_true.mp he_ok.1 q' hq'_bd)
  have hcell_eq : st.cell = q' := beq_iff_eq.mp hst_cell
  have hst_ok := List.all_eq_true.mp he_ok.2 st hst_mem
  unfold stepCheck at hst_ok
  cases hget : nxt[st.target]? with
  | none => rw [hget] at hst_ok; simp at hst_ok
  | some t =>
    rw [hget] at hst_ok
    rw [Bool.and_eq_true] at hst_ok
    have ht_mem : t ∈ nxt := List.mem_of_getElem? hget
    have himg_eq : (insert q' e.shape.toFinset).image (move st.turn st.offset) = t.toFinset := by
      ext x
      simp only [Finset.mem_image, Finset.mem_insert, List.mem_toFinset]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hy' : y ∈ st.cell :: e.shape := by rw [hcell_eq]; simpa using hy
        have hx := List.all_eq_true.mp hst_ok.2 (move st.turn st.offset y) (List.mem_map_of_mem hy')
        exact List.contains_iff_mem.mp hx
      · intro hx
        have hx' := List.all_eq_true.mp hst_ok.1 x hx
        rw [List.contains_iff_mem, List.mem_map] at hx'
        obtain ⟨y, hy, rfl⟩ := hx'
        rw [hcell_eq] at hy
        exact ⟨y, by simpa using hy, rfl⟩
    refine ⟨insert q a, t, Finset.insert_subset hq hsub, Finset.card_insert_of_notMem hqa ▸ hacard ▸ rfl, ht_mem, ?_⟩
    have hstep1 : congruent (insert q a) (insert q' e.shape.toFinset) := by
      refine (congruent_iff_move _ _).mpr ⟨g, o, ?_⟩
      rw [Finset.image_insert, hce]
    exact congruent_trans hstep1 ((congruent_iff_move _ _).mpr ⟨st.turn, st.offset, himg_eq.symm⟩)

private lemma finish_partial {s : Shape} {cat : List (List Cell)} {k : ℕ}
    (hc : s.card = k) (h : PartialCover s cat k) :
    ∃ c ∈ cat, congruent s c.toFinset := by
  obtain ⟨a, c, hsub, hacard, hc_mem, hcongr⟩ := h
  have heq : a = s := Finset.eq_of_subset_of_card_le hsub (by omega)
  subst heq; exact ⟨c, hc_mem, hcongr⟩

-- Composite tiling certificates (dominoes & T4)
def checkDominoCert (s : List Cell) (pairs : List (Cell × Cell)) : Bool :=
  let cells := pairs.flatMap fun p => [p.1, p.2]
  pairs.all (fun p => isAdj p.1 p.2) &&
    isNodup cells && s.all (fun c => cells.contains c) && cells.all (fun c => s.contains c)

def checkT4Cert (s : List Cell) (copies : List (Turn × Cell)) : Bool :=
  let cells := copies.flatMap fun co => t4List.map (move co.1 co.2)
  Nat.beq copies.length 2 && isNodup cells &&
    s.all (fun c => cells.contains c) && cells.all (fun c => s.contains c)

private lemma domino_pair_congr (u v : Cell) (hadj : adjacent u v) :
    congruent dominoList.toFinset {u, v} := by
  have hd : dominoList.toFinset = {(0, 0), (0, 1)} := by decide
  rw [hd]
  obtain ⟨ux, uy⟩ := u; obtain ⟨vx, vy⟩ := v
  rcases hadj with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩
  · refine (congruent_iff_move _ _).mpr ⟨(false, false, false), (ux, uy), ?_⟩
    ext ⟨a, b⟩; simp [move, rotate, sign]; omega
  · refine (congruent_iff_move _ _).mpr ⟨(false, false, true), (ux, uy), ?_⟩
    ext ⟨a, b⟩; simp [move, rotate, sign]; omega
  · refine (congruent_iff_move _ _).mpr ⟨(true, false, false), (ux, uy), ?_⟩
    ext ⟨a, b⟩; simp [move, rotate, sign]; omega
  · refine (congruent_iff_move _ _).mpr ⟨(true, true, false), (ux, uy), ?_⟩
    ext ⟨a, b⟩; simp [move, rotate, sign]; omega

private lemma checkDominoCert_sound {s : List Cell} {pairs : List (Cell × Cell)}
    (hne : pairs ≠ []) (hok : checkDominoCert s pairs = true) :
    tiles dominoList.toFinset s.toFinset := by
  unfold checkDominoCert at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hadj, hnd_b⟩, hs_in⟩, hc_in⟩ := hok
  have hnd : (pairs.flatMap fun p => [p.1, p.2]).Nodup := (isNodup_iff _).mp hnd_b
  let mkP (p : Cell × Cell) : Shape := {p.1, p.2}
  have hp_inj : ∀ p1 ∈ pairs, ∀ p2 ∈ pairs, p1 ≠ p2 → Disjoint (mkP p1) (mkP p2) := by
    intro p1 hp1 p2 hp2 hne12
    -- Use Nodup of flatMap
    have hdisj_list : ∀ (l : List (Cell × Cell)), (l.flatMap fun p => [p.1, p.2]).Nodup →
        ∀ a ∈ l, ∀ b ∈ l, a ≠ b → Disjoint (mkP a) (mkP b) := by
      intro l
      induction l with
      | nil => intro _ a ha; simp at ha
      | cons x xs ih =>
        intro hnd'
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd'
        obtain ⟨hx1, hx2, hxs⟩ := hnd'
        have hx1_xs : x.1 ∉ xs.flatMap fun p => [p.1, p.2] := fun h => hx1 (List.mem_cons_of_mem _ h)
        intro a ha b hb hab
        rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
        · exact absurd rfl hab
        · rw [Finset.disjoint_left]; intro z hz1 hz2
          simp only [mkP, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          have hz_in : z ∈ xs.flatMap fun p => [p.1, p.2] :=
            List.mem_flatMap.mpr ⟨b, hb', by rcases hz2 with rfl | rfl <;> simp⟩
          rcases hz1 with rfl | rfl
          · exact hx1_xs hz_in
          · exact hx2 hz_in
        · rw [Finset.disjoint_left]; intro z hz1 hz2
          simp only [mkP, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          have hz_in : z ∈ xs.flatMap fun p => [p.1, p.2] :=
            List.mem_flatMap.mpr ⟨a, ha', by rcases hz1 with rfl | rfl <;> simp⟩
          rcases hz2 with rfl | rfl
          · exact hx1_xs hz_in
          · exact hx2 hz_in
        · exact ih hxs a ha' b hb' hab
    exact hdisj_list pairs hnd p1 hp1 p2 hp2 hne12
  refine ⟨(pairs.map mkP).toFinset, ?_, ?_, ?_, ?_⟩
  · cases pairs with
    | nil => exact absurd rfl hne
    | cons x xs => exact ⟨mkP x, List.mem_toFinset.mpr (by simp)⟩
  · ext c
    simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map, id_eq]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hc⟩
      have hcm : c ∈ pairs.flatMap fun q => [q.1, q.2] :=
        List.mem_flatMap.mpr ⟨p, hp, by simp only [mkP, Finset.mem_insert, Finset.mem_singleton] at hc; rcases hc with rfl | rfl <;> simp⟩
      exact List.contains_iff_mem.mp (List.all_eq_true.mp hc_in c hcm)
    · intro hc
      have hcm := List.contains_iff_mem.mp (List.all_eq_true.mp hs_in c hc)
      obtain ⟨p, hp, hcp⟩ := List.mem_flatMap.mp hcm
      refine ⟨mkP p, ⟨p, hp, rfl⟩, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcp
      simp only [mkP, Finset.mem_insert, Finset.mem_singleton]; exact hcp
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    exact domino_pair_congr p.1 p.2 ((isAdj_iff p.1 p.2).mp (List.all_eq_true.mp hadj p hp))
  · intro q1 hq1 q2 hq2 hne12
    obtain ⟨p1, hp1, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq1)
    obtain ⟨p2, hp2, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq2)
    exact hp_inj p1 hp1 p2 hp2 (fun h => hne12 (congrArg mkP h))

private lemma checkT4Cert_sound {s : List Cell} {copies : List (Turn × Cell)}
    (hok : checkT4Cert s copies = true) :
    tiles t4List.toFinset s.toFinset := by
  unfold checkT4Cert at hok
  simp only [Bool.and_eq_true, Nat.beq_eq] at hok
  obtain ⟨⟨⟨hlen, hnd_b⟩, hs_in⟩, hc_in⟩ := hok
  have hnd : (copies.flatMap fun co => t4List.map (move co.1 co.2)).Nodup := (isNodup_iff _).mp hnd_b
  cases copies with
  | nil => simp at hlen
  | cons c1 rest =>
    cases rest with
    | nil => simp at hlen
    | cons c2 rest2 =>
      cases rest2 with
      | cons _ _ => simp at hlen
      | nil =>
        set p1 : Shape := t4List.toFinset.image (move c1.1 c1.2)
        set p2 : Shape := t4List.toFinset.image (move c2.1 c2.2)
        have hdisj : Disjoint p1 p2 := by
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nodup_append] at hnd
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx1
          obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hx2
          have hm1 : move c1.1 c1.2 u ∈ t4List.map (move c1.1 c1.2) :=
            List.mem_map_of_mem (List.mem_toFinset.mp hu)
          have hm2 : move c1.1 c1.2 u ∈ t4List.map (move c2.1 c2.2) :=
            he ▸ List.mem_map_of_mem (List.mem_toFinset.mp hv)
          exact hnd.2.2 _ hm1 _ hm2 rfl
        refine ⟨{p1, p2}, by simp, ?_, ?_, ?_⟩
        · ext c
          simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id_eq, List.mem_toFinset]
          constructor
          · rintro ⟨q, rfl | rfl, hcq⟩
            · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hcq
              have hm : move c1.1 c1.2 u ∈ ([c1, c2].flatMap fun co => t4List.map (move co.1 co.2)) :=
                List.mem_flatMap.mpr ⟨c1, by simp, List.mem_map_of_mem (List.mem_toFinset.mp hu)⟩
              exact List.contains_iff_mem.mp (List.all_eq_true.mp hc_in _ hm)
            · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hcq
              have hm : move c2.1 c2.2 u ∈ ([c1, c2].flatMap fun co => t4List.map (move co.1 co.2)) :=
                List.mem_flatMap.mpr ⟨c2, by simp, List.mem_map_of_mem (List.mem_toFinset.mp hu)⟩
              exact List.contains_iff_mem.mp (List.all_eq_true.mp hc_in _ hm)
          · intro hc
            have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hs_in c hc)
            obtain ⟨co, hco, hcm⟩ := List.mem_flatMap.mp hm
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hcm
            rcases List.mem_cons.mp hco with rfl | hco'
            · exact ⟨p1, Or.inl rfl, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hu)⟩
            · rw [List.mem_singleton] at hco'; subst hco'
              exact ⟨p2, Or.inr rfl, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hu)⟩
        · intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact (congruent_iff_move _ _).mpr ⟨c1.1, c1.2, rfl⟩
          · exact (congruent_iff_move _ _).mpr ⟨c2.1, c2.2, rfl⟩
        · intro q1 hq1 q2 hq2 hne
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq1 hq2
          rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
          · exact absurd rfl hne
          · exact hdisj
          · exact hdisj.symm
          · exact absurd rfl hne

private lemma domino_poly : polyomino dominoList.toFinset := by
  refine ⟨⟨(0, 0), by decide⟩, ?_⟩
  intro ⟨p, hp⟩ ⟨q, hq⟩
  have h1 : p = (0, 0) ∨ p = (0, 1) := by revert p hp; decide
  have h2 : q = (0, 0) ∨ q = (0, 1) := by revert q hq; decide
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (show adjacent (0, 0) (0, 1) by simp [adjacent])
  · exact Relation.ReflTransGen.single (show adjacent (0, 1) (0, 0) by simp [adjacent])
  · exact Relation.ReflTransGen.refl

private lemma t4_poly : polyomino t4List.toFinset := by
  refine ⟨⟨(0, 1), by decide⟩, ?_⟩
  have hmem : ∀ x ∈ t4List.toFinset, x = (0, 0) ∨ x = (0, 1) ∨ x = (0, 2) ∨ x = (1, 1) := by decide
  have hto : ∀ a : {c // c ∈ t4List.toFinset},
      Relation.ReflTransGen (fun u v : {c // c ∈ t4List.toFinset} => adjacent u.val v.val)
        ⟨(0, 1), by decide⟩ a := by
    intro ⟨x, hx⟩
    rcases hmem x hx with rfl | rfl | rfl | rfl
    · exact Relation.ReflTransGen.single (show adjacent (0, 1) (0, 0) by simp [adjacent])
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (show adjacent (0, 1) (0, 2) by simp [adjacent])
    · exact Relation.ReflTransGen.single (show adjacent (0, 1) (1, 1) by simp [adjacent])
  have hsym : ∀ a b : {c // c ∈ t4List.toFinset},
      Relation.ReflTransGen (fun u v : {c // c ∈ t4List.toFinset} => adjacent u.val v.val) a b →
      Relation.ReflTransGen (fun u v : {c // c ∈ t4List.toFinset} => adjacent u.val v.val) b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ edge ih =>
      refine Relation.ReflTransGen.head ?_ ih
      rcases edge with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> [exact Or.inl ⟨h1.symm, Or.inr h2⟩;
        exact Or.inl ⟨h1.symm, Or.inl h2⟩; exact Or.inr ⟨h1.symm, Or.inr h2⟩;
        exact Or.inr ⟨h1.symm, Or.inl h2⟩]
  intro p q
  exact (hsym _ _ (hto p)).trans (hto q)

private lemma not_prime_of_domino {s : Shape} (hc : 2 < s.card) (h : tiles dominoList.toFinset s) :
    ¬ primeShape s := by
  intro hp
  have hd : dominoList.toFinset.card = 2 := by decide
  have := hp.2.2 dominoList.toFinset domino_poly (by omega) h
  omega

private lemma not_prime_of_t4 {s : Shape} (hc : 4 < s.card) (h : tiles t4List.toFinset s) :
    ¬ primeShape s := by
  intro hp
  have ht : t4List.toFinset.card = 4 := by decide
  have := hp.2.2 t4List.toFinset t4_poly (by omega) h
  omega

private def growth0 : List GrowthEntry := [
⟨[(0,0)],[⟨(-1,0),t4,(0,1),0⟩,⟨(0,-1),t0,(0,1),0⟩,⟨(0,1),t0,(0,0),0⟩,⟨(1,0),t4,(0,0),0⟩]⟩]

private def growth1 : List GrowthEntry := [
⟨[(0,0),(0,1)],[⟨(-1,0),t2,(0,0),1⟩,⟨(-1,1),t3,(0,1),1⟩,⟨(0,-1),t0,(0,1),0⟩,⟨(0,2),t0,(0,0),0⟩,⟨(1,0),t0,(0,0),1⟩,⟨(1,1),t1,(0,1),1⟩]⟩]

private def growth2 : List GrowthEntry := [
⟨[(0,0),(0,1),(0,2)],[⟨(-1,0),t2,(0,0),1⟩,⟨(-1,1),t2,(0,0),2⟩,⟨(-1,2),t3,(0,2),1⟩,⟨(0,-1),t0,(0,1),0⟩,⟨(0,3),t0,(0,0),0⟩,⟨(1,0),t0,(0,0),1⟩,⟨(1,1),t0,(0,0),2⟩,⟨(1,2),t1,(0,2),1⟩]⟩,
⟨[(0,0),(0,1),(1,0)],[⟨(-1,0),t4,(0,1),2⟩,⟨(-1,1),t5,(0,1),4⟩,⟨(0,-1),t0,(0,1),2⟩,⟨(0,2),t0,(0,0),1⟩,⟨(1,-1),t1,(0,1),4⟩,⟨(1,1),t0,(0,0),3⟩,⟨(2,0),t4,(0,0),1⟩]⟩]

private def growth3 : List GrowthEntry := [
⟨[(0,0),(0,1),(0,2),(0,3)],[⟨(-1,0),t2,(0,0),1⟩,⟨(-1,1),t2,(0,0),2⟩,⟨(-1,2),t3,(0,3),2⟩,⟨(-1,3),t3,(0,3),1⟩,⟨(0,-1),t0,(0,1),0⟩,⟨(0,4),t0,(0,0),0⟩,⟨(1,0),t0,(0,0),1⟩,⟨(1,1),t0,(0,0),2⟩,⟨(1,2),t1,(0,3),2⟩,⟨(1,3),t1,(0,3),1⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0)],[⟨(-1,0),t4,(0,1),6⟩,⟨(-1,1),t5,(0,1),8⟩,⟨(-1,2),t5,(0,1),10⟩,⟨(0,-1),t0,(0,1),2⟩,⟨(0,3),t0,(0,0),1⟩,⟨(1,-1),t1,(0,2),7⟩,⟨(1,1),t0,(0,0),3⟩,⟨(1,2),t0,(0,0),4⟩,⟨(2,0),t0,(0,0),5⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,1)],[⟨(-1,0),t4,(0,1),8⟩,⟨(-1,1),t0,(1,0),11⟩,⟨(-1,2),t6,(2,1),8⟩,⟨(0,-1),t1,(0,2),2⟩,⟨(0,3),t0,(0,0),2⟩,⟨(1,0),t0,(0,0),3⟩,⟨(1,2),t1,(0,2),3⟩,⟨(2,1),t0,(0,0),6⟩]⟩,
⟨[(0,0),(0,1),(1,0),(1,1)],[⟨(-1,0),t5,(0,1),3⟩,⟨(-1,1),t7,(1,1),3⟩,⟨(0,-1),t1,(0,1),3⟩,⟨(0,2),t0,(0,0),3⟩,⟨(1,-1),t3,(1,1),3⟩,⟨(1,2),t2,(1,0),3⟩,⟨(2,0),t4,(0,0),3⟩,⟨(2,1),t6,(1,0),3⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2)],[⟨(-1,0),t3,(1,2),9⟩,⟨(-1,1),t3,(1,2),8⟩,⟨(0,-1),t0,(0,1),7⟩,⟨(0,2),t1,(0,2),3⟩,⟨(1,0),t2,(1,0),3⟩,⟨(1,3),t3,(1,3),7⟩,⟨(2,1),t0,(0,0),8⟩,⟨(2,2),t0,(0,0),9⟩]⟩]

private def growth4 : List GrowthEntry := [
⟨[(0,0),(0,1),(0,2),(0,3),(0,4)],[⟨(-1,0),t2,(0,0),1⟩,⟨(-1,1),t2,(0,0),2⟩,⟨(-1,2),t2,(0,0),3⟩,⟨(-1,3),t3,(0,4),2⟩,⟨(-1,4),t3,(0,4),1⟩,⟨(0,-1),t0,(0,1),0⟩,⟨(0,5),t0,(0,0),0⟩,⟨(1,0),t0,(0,0),1⟩,⟨(1,1),t0,(0,0),2⟩,⟨(1,2),t0,(0,0),3⟩,⟨(1,3),t1,(0,4),2⟩,⟨(1,4),t1,(0,4),1⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0)],[⟨(-1,0),t4,(0,1),18⟩,⟨(-1,1),t5,(0,1),29⟩,⟨(-1,2),t5,(0,1),31⟩,⟨(-1,3),t5,(0,1),32⟩,⟨(0,-1),t0,(0,1),2⟩,⟨(0,4),t0,(0,0),1⟩,⟨(1,-1),t1,(0,3),10⟩,⟨(1,1),t0,(0,0),4⟩,⟨(1,2),t0,(0,0),5⟩,⟨(1,3),t0,(0,0),6⟩,⟨(2,0),t0,(0,0),7⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,1)],[⟨(-1,0),t4,(0,1),29⟩,⟨(-1,1),t0,(1,0),33⟩,⟨(-1,2),t1,(1,3),34⟩,⟨(-1,3),t6,(3,1),31⟩,⟨(0,-1),t0,(0,1),3⟩,⟨(0,4),t0,(0,0),2⟩,⟨(1,0),t0,(0,0),4⟩,⟨(1,2),t0,(0,0),8⟩,⟨(1,3),t1,(0,3),5⟩,⟨(2,1),t0,(0,0),9⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,1)],[⟨(-1,0),t5,(0,1),13⟩,⟨(-1,1),t2,(1,0),23⟩,⟨(-1,2),t2,(1,0),24⟩,⟨(0,-1),t0,(0,1),8⟩,⟨(0,3),t0,(0,0),4⟩,⟨(1,-1),t1,(0,2),16⟩,⟨(1,2),t0,(0,0),11⟩,⟨(2,0),t0,(0,0),12⟩,⟨(2,1),t0,(0,0),13⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,2)],[⟨(-1,0),t5,(0,1),17⟩,⟨(-1,1),t5,(0,1),28⟩,⟨(-1,2),t7,(2,1),17⟩,⟨(0,-1),t1,(0,2),5⟩,⟨(0,3),t0,(0,0),5⟩,⟨(1,-1),t1,(0,2),14⟩,⟨(1,1),t0,(0,0),11⟩,⟨(1,3),t0,(0,0),14⟩,⟨(2,0),t0,(0,0),15⟩,⟨(2,2),t1,(0,2),15⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(2,0)],[⟨(-1,0),t4,(0,1),9⟩,⟨(-1,1),t5,(0,2),20⟩,⟨(-1,2),t5,(0,2),22⟩,⟨(0,-1),t0,(0,1),9⟩,⟨(0,3),t0,(0,0),7⟩,⟨(1,-1),t1,(0,2),20⟩,⟨(1,1),t0,(0,0),12⟩,⟨(1,2),t0,(0,0),15⟩,⟨(2,-1),t1,(0,2),22⟩,⟨(2,1),t4,(0,0),15⟩,⟨(3,0),t4,(0,0),7⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,1)],[⟨(-1,0),t4,(0,1),25⟩,⟨(-1,1),t4,(0,1),33⟩,⟨(-1,2),t6,(2,1),25⟩,⟨(0,-1),t1,(0,2),9⟩,⟨(0,3),t0,(0,0),9⟩,⟨(1,0),t0,(0,0),13⟩,⟨(1,2),t1,(0,2),13⟩,⟨(2,0),t0,(0,0),17⟩,⟨(2,2),t1,(0,2),17⟩,⟨(3,1),t0,(0,0),18⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3)],[⟨(-1,0),t3,(1,3),27⟩,⟨(-1,1),t3,(1,3),26⟩,⟨(-1,2),t3,(1,3),25⟩,⟨(0,-1),t0,(0,1),10⟩,⟨(0,3),t1,(0,3),4⟩,⟨(1,0),t0,(0,0),14⟩,⟨(1,1),t0,(0,0),16⟩,⟨(1,4),t0,(0,0),19⟩,⟨(2,2),t0,(0,0),20⟩,⟨(2,3),t0,(0,0),21⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,1)],[⟨(-1,0),t4,(0,1),26⟩,⟨(-1,1),t4,(0,1),34⟩,⟨(0,-1),t0,(0,1),20⟩,⟨(0,2),t1,(0,2),13⟩,⟨(1,0),t0,(0,0),23⟩,⟨(1,3),t0,(0,0),25⟩,⟨(2,0),t0,(0,0),28⟩,⟨(2,2),t7,(2,2),24⟩,⟨(3,1),t0,(0,0),29⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,2)],[⟨(-1,0),t4,(0,1),30⟩,⟨(-1,1),t7,(2,2),26⟩,⟨(0,-1),t0,(0,1),21⟩,⟨(0,2),t1,(0,2),12⟩,⟨(1,0),t0,(0,0),24⟩,⟨(1,3),t0,(0,0),26⟩,⟨(2,1),t7,(2,2),24⟩,⟨(2,3),t0,(0,0),30⟩,⟨(3,2),t7,(2,3),21⟩]⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(2,2)],[⟨(-1,0),t4,(0,1),27⟩,⟨(-1,1),t3,(2,2),31⟩,⟨(0,-1),t0,(0,1),22⟩,⟨(0,2),t1,(0,2),17⟩,⟨(1,0),t4,(0,0),24⟩,⟨(1,2),t7,(2,2),24⟩,⟨(2,0),t2,(2,0),17⟩,⟨(2,3),t3,(2,3),22⟩,⟨(3,1),t0,(0,0),31⟩,⟨(3,2),t7,(2,3),27⟩]⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(2,1)],[⟨(-1,1),t5,(0,2),33⟩,⟨(0,0),t0,(0,0),23⟩,⟨(0,2),t1,(0,2),23⟩,⟨(1,-1),t1,(0,2),33⟩,⟨(1,3),t0,(0,0),33⟩,⟨(2,0),t2,(2,0),23⟩,⟨(2,2),t3,(2,2),23⟩,⟨(3,1),t4,(0,0),33⟩]⟩]

private def growth5 : List GrowthEntry := [
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5)],[⟨(-1,0),t2,(0,0),1⟩,⟨(-1,1),t2,(0,0),2⟩,⟨(-1,2),t2,(0,0),3⟩,⟨(-1,3),t3,(0,5),3⟩,⟨(-1,4),t3,(0,5),2⟩,⟨(-1,5),t3,(0,5),1⟩,⟨(0,-1),t0,(0,1),0⟩,⟨(0,6),t0,(0,0),0⟩,⟨(1,0),t0,(0,0),1⟩,⟨(1,1),t0,(0,0),2⟩,⟨(1,2),t0,(0,0),3⟩,⟨(1,3),t1,(0,5),3⟩,⟨(1,4),t1,(0,5),2⟩,⟨(1,5),t1,(0,5),1⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,0)],[⟨(-1,0),t4,(0,1),54⟩,⟨(-1,1),t5,(0,1),89⟩,⟨(-1,2),t5,(0,1),97⟩,⟨(-1,3),t5,(0,1),98⟩,⟨(-1,4),t5,(0,1),99⟩,⟨(0,-1),t0,(0,1),2⟩,⟨(0,5),t0,(0,0),1⟩,⟨(1,-1),t1,(0,4),13⟩,⟨(1,1),t0,(0,0),4⟩,⟨(1,2),t0,(0,0),5⟩,⟨(1,3),t0,(0,0),6⟩,⟨(1,4),t0,(0,0),7⟩,⟨(2,0),t0,(0,0),8⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,1)],[⟨(-1,0),t4,(0,1),89⟩,⟨(-1,1),t0,(1,0),101⟩,⟨(-1,2),t2,(1,0),102⟩,⟨(-1,3),t1,(1,4),103⟩,⟨(-1,4),t6,(4,1),98⟩,⟨(0,-1),t0,(0,1),3⟩,⟨(0,5),t0,(0,0),2⟩,⟨(1,0),t0,(0,0),4⟩,⟨(1,2),t0,(0,0),9⟩,⟨(1,3),t0,(0,0),10⟩,⟨(1,4),t1,(0,4),6⟩,⟨(2,1),t0,(0,0),11⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,2)],[⟨(-1,0),t4,(0,1),97⟩,⟨(-1,1),t0,(1,0),102⟩,⟨(-1,2),t4,(0,1),107⟩,⟨(-1,3),t1,(1,4),102⟩,⟨(-1,4),t6,(4,1),97⟩,⟨(0,-1),t1,(0,4),3⟩,⟨(0,5),t0,(0,0),3⟩,⟨(1,0),t0,(0,0),5⟩,⟨(1,1),t0,(0,0),9⟩,⟨(1,3),t1,(0,4),9⟩,⟨(1,4),t1,(0,4),5⟩,⟨(2,2),t0,(0,0),12⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,1)],[⟨(-1,0),t5,(0,1),38⟩,⟨(-1,1),t2,(1,0),70⟩,⟨(-1,2),t2,(1,0),71⟩,⟨(-1,3),t2,(1,0),72⟩,⟨(0,-1),t0,(0,1),9⟩,⟨(0,4),t0,(0,0),4⟩,⟨(1,-1),t1,(0,3),29⟩,⟨(1,2),t0,(0,0),14⟩,⟨(1,3),t0,(0,0),15⟩,⟨(2,0),t0,(0,0),16⟩,⟨(2,1),t0,(0,0),17⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,2)],[⟨(-1,0),t5,(0,1),51⟩,⟨(-1,1),t5,(0,1),85⟩,⟨(-1,2),t5,(0,1),93⟩,⟨(-1,3),t6,(3,1),88⟩,⟨(0,-1),t0,(0,1),10⟩,⟨(0,4),t0,(0,0),5⟩,⟨(1,-1),t1,(0,3),25⟩,⟨(1,1),t0,(0,0),14⟩,⟨(1,3),t1,(0,3),15⟩,⟨(2,0),t0,(0,0),18⟩,⟨(2,2),t0,(0,0),19⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,3)],[⟨(-1,0),t5,(0,1),53⟩,⟨(-1,1),t5,(0,1),87⟩,⟨(-1,2),t7,(3,1),87⟩,⟨(-1,3),t7,(3,1),53⟩,⟨(0,-1),t1,(0,3),6⟩,⟨(0,4),t0,(0,0),6⟩,⟨(1,-1),t1,(0,3),20⟩,⟨(1,1),t0,(0,0),15⟩,⟨(1,2),t1,(0,3),15⟩,⟨(1,4),t0,(0,0),20⟩,⟨(2,0),t0,(0,0),21⟩,⟨(2,3),t1,(0,3),21⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(2,0)],[⟨(-1,0),t4,(0,1),28⟩,⟨(-1,1),t5,(0,2),60⟩,⟨(-1,2),t5,(0,2),64⟩,⟨(-1,3),t5,(0,2),66⟩,⟨(0,-1),t0,(0,1),11⟩,⟨(0,4),t0,(0,0),8⟩,⟨(1,-1),t1,(0,3),31⟩,⟨(1,1),t0,(0,0),16⟩,⟨(1,2),t0,(0,0),18⟩,⟨(1,3),t0,(0,0),21⟩,⟨(2,-1),t1,(0,3),33⟩,⟨(2,1),t0,(0,0),22⟩,⟨(3,0),t0,(0,0),23⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(1,2)],[⟨(-1,0),t4,(0,1),86⟩,⟨(-1,1),t2,(1,0),100⟩,⟨(-1,2),t3,(1,3),100⟩,⟨(-1,3),t6,(3,1),86⟩,⟨(0,-1),t1,(0,3),9⟩,⟨(0,4),t0,(0,0),9⟩,⟨(1,0),t0,(0,0),14⟩,⟨(1,3),t1,(0,3),14⟩,⟨(2,1),t0,(0,0),24⟩,⟨(2,2),t1,(0,3),24⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(2,1)],[⟨(-1,0),t4,(0,1),82⟩,⟨(-1,1),t0,(1,0),104⟩,⟨(-1,2),t1,(1,3),105⟩,⟨(-1,3),t6,(3,1),94⟩,⟨(0,-1),t0,(0,1),12⟩,⟨(0,4),t0,(0,0),11⟩,⟨(1,0),t0,(0,0),17⟩,⟨(1,2),t0,(0,0),24⟩,⟨(1,3),t1,(0,3),19⟩,⟨(2,0),t0,(0,0),26⟩,⟨(2,2),t0,(0,0),27⟩,⟨(3,1),t0,(0,0),28⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,3),(1,4)],[⟨(-1,0),t3,(1,4),78⟩,⟨(-1,1),t3,(1,4),77⟩,⟨(-1,2),t3,(1,4),76⟩,⟨(-1,3),t3,(1,4),75⟩,⟨(0,-1),t0,(0,1),13⟩,⟨(0,4),t1,(0,4),4⟩,⟨(1,0),t0,(0,0),20⟩,⟨(1,1),t0,(0,0),25⟩,⟨(1,2),t0,(0,0),29⟩,⟨(1,5),t0,(0,0),30⟩,⟨(2,3),t0,(0,0),31⟩,⟨(2,4),t0,(0,0),32⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)],[⟨(-1,0),t2,(1,0),35⟩,⟨(-1,1),t2,(1,0),36⟩,⟨(-1,2),t3,(1,2),35⟩,⟨(0,-1),t1,(0,2),14⟩,⟨(0,3),t0,(0,0),14⟩,⟨(1,-1),t3,(1,2),14⟩,⟨(1,3),t2,(1,0),14⟩,⟨(2,0),t0,(0,0),35⟩,⟨(2,1),t0,(0,0),36⟩,⟨(2,2),t1,(0,2),35⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,1),(2,0)],[⟨(-1,0),t4,(0,1),24⟩,⟨(-1,1),t5,(0,2),46⟩,⟨(-1,2),t5,(0,2),48⟩,⟨(0,-1),t0,(0,1),24⟩,⟨(0,3),t0,(0,0),16⟩,⟨(1,-1),t1,(0,2),46⟩,⟨(1,2),t0,(0,0),35⟩,⟨(2,-1),t1,(0,2),48⟩,⟨(2,1),t4,(0,0),35⟩,⟨(3,0),t4,(0,0),16⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,1),(2,1)],[⟨(-1,0),t4,(0,1),45⟩,⟨(-1,1),t4,(0,1),100⟩,⟨(-1,2),t6,(2,1),80⟩,⟨(0,-1),t1,(0,2),24⟩,⟨(0,3),t0,(0,0),17⟩,⟨(1,-1),t1,(0,2),45⟩,⟨(1,2),t0,(0,0),36⟩,⟨(2,0),t4,(0,0),35⟩,⟨(2,2),t0,(0,0),37⟩,⟨(3,1),t0,(0,0),38⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(1,3)],[⟨(-1,0),t5,(0,1),50⟩,⟨(-1,1),t3,(1,3),69⟩,⟨(-1,2),t3,(1,3),68⟩,⟨(0,-1),t0,(0,1),25⟩,⟨(0,3),t1,(0,3),15⟩,⟨(1,-1),t2,(1,1),67⟩,⟨(1,1),t2,(1,0),14⟩,⟨(1,4),t3,(1,4),34⟩,⟨(2,0),t0,(0,0),39⟩,⟨(2,2),t0,(0,0),40⟩,⟨(2,3),t0,(0,0),41⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(2,0)],[⟨(-1,0),t4,(0,1),27⟩,⟨(-1,1),t5,(0,2),58⟩,⟨(-1,2),t6,(2,1),52⟩,⟨(0,-1),t1,(0,2),19⟩,⟨(0,3),t0,(0,0),18⟩,⟨(1,-1),t1,(0,2),40⟩,⟨(1,1),t0,(0,0),35⟩,⟨(1,3),t0,(0,0),39⟩,⟨(2,-1),t1,(0,2),44⟩,⟨(2,1),t0,(0,0),42⟩,⟨(2,2),t0,(0,0),43⟩,⟨(3,0),t4,(0,0),22⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3)],[⟨(-1,0),t3,(1,3),47⟩,⟨(-1,1),t3,(1,3),46⟩,⟨(-1,2),t3,(1,3),45⟩,⟨(0,-1),t0,(0,1),29⟩,⟨(0,3),t1,(0,3),14⟩,⟨(1,0),t2,(1,0),14⟩,⟨(1,4),t3,(1,4),29⟩,⟨(2,1),t0,(0,0),45⟩,⟨(2,2),t0,(0,0),46⟩,⟨(2,3),t0,(0,0),47⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,0),(2,1)],[⟨(-1,0),t4,(0,1),68⟩,⟨(-1,1),t2,(2,0),93⟩,⟨(-1,2),t6,(2,1),81⟩,⟨(0,-1),t1,(0,2),27⟩,⟨(0,3),t0,(0,0),26⟩,⟨(1,0),t4,(0,0),35⟩,⟨(1,2),t1,(0,2),37⟩,⟨(2,-1),t1,(0,2),52⟩,⟨(2,2),t0,(0,0),49⟩,⟨(3,0),t0,(0,0),50⟩,⟨(3,1),t0,(0,0),51⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,1),(3,1)],[⟨(-1,0),t4,(0,1),75⟩,⟨(-1,1),t4,(0,1),101⟩,⟨(-1,2),t6,(2,1),75⟩,⟨(0,-1),t1,(0,2),28⟩,⟨(0,3),t0,(0,0),28⟩,⟨(1,0),t0,(0,0),38⟩,⟨(1,2),t1,(0,2),38⟩,⟨(2,0),t0,(0,0),51⟩,⟨(2,2),t1,(0,2),51⟩,⟨(3,0),t0,(0,0),53⟩,⟨(3,2),t1,(0,2),53⟩,⟨(4,1),t0,(0,0),54⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(1,4)],[⟨(-1,0),t3,(1,4),57⟩,⟨(-1,1),t3,(1,4),56⟩,⟨(-1,2),t3,(1,4),55⟩,⟨(0,-1),t0,(0,1),30⟩,⟨(0,3),t0,(0,0),29⟩,⟨(0,4),t0,(0,0),34⟩,⟨(1,0),t3,(1,4),34⟩,⟨(1,1),t3,(1,4),29⟩,⟨(1,5),t3,(1,5),30⟩,⟨(2,2),t0,(0,0),55⟩,⟨(2,3),t0,(0,0),56⟩,⟨(2,4),t0,(0,0),57⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,2)],[⟨(-1,0),t4,(0,1),95⟩,⟨(-1,1),t0,(1,0),106⟩,⟨(-1,2),t7,(3,2),105⟩,⟨(0,-1),t0,(0,1),31⟩,⟨(0,3),t1,(0,3),17⟩,⟨(1,0),t0,(0,0),40⟩,⟨(1,1),t0,(0,0),46⟩,⟨(1,4),t0,(0,0),55⟩,⟨(2,1),t0,(0,0),58⟩,⟨(2,3),t0,(0,0),59⟩,⟨(3,2),t0,(0,0),60⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,3)],[⟨(-1,0),t7,(3,2),92⟩,⟨(-1,1),t7,(3,2),90⟩,⟨(-1,2),t7,(3,2),83⟩,⟨(0,-1),t0,(0,1),32⟩,⟨(0,3),t1,(0,3),16⟩,⟨(1,0),t0,(0,0),41⟩,⟨(1,1),t0,(0,0),47⟩,⟨(1,4),t0,(0,0),56⟩,⟨(2,2),t0,(0,0),59⟩,⟨(2,4),t0,(0,0),61⟩,⟨(3,3),t0,(0,0),62⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(2,2),(2,3)],[⟨(-1,0),t3,(2,3),96⟩,⟨(-1,1),t3,(2,3),95⟩,⟨(-1,2),t3,(2,3),94⟩,⟨(0,-1),t0,(0,1),33⟩,⟨(0,3),t1,(0,3),26⟩,⟨(1,0),t0,(0,0),44⟩,⟨(1,1),t0,(0,0),48⟩,⟨(1,3),t0,(0,0),59⟩,⟨(2,1),t3,(2,3),52⟩,⟨(2,4),t0,(0,0),63⟩,⟨(3,2),t0,(0,0),64⟩,⟨(3,3),t0,(0,0),65⟩]⟩,
⟨[(0,0),(0,1),(1,0),(1,1),(1,2),(2,1)],[⟨(-1,0),t4,(0,1),46⟩,⟨(-1,1),t5,(0,2),100⟩,⟨(0,-1),t0,(0,1),46⟩,⟨(0,2),t0,(0,0),36⟩,⟨(1,-1),t1,(0,2),100⟩,⟨(1,3),t0,(0,0),70⟩,⟨(2,0),t4,(0,0),36⟩,⟨(2,2),t0,(0,0),73⟩,⟨(3,1),t4,(0,0),70⟩]⟩,
⟨[(0,0),(0,1),(1,0),(1,1),(1,2),(2,2)],[⟨(-1,0),t4,(0,1),48⟩,⟨(-1,1),t7,(2,2),80⟩,⟨(0,-1),t0,(0,1),47⟩,⟨(0,2),t1,(0,2),35⟩,⟨(1,-1),t7,(2,2),86⟩,⟨(1,3),t0,(0,0),71⟩,⟨(2,0),t4,(0,0),37⟩,⟨(2,1),t0,(0,0),73⟩,⟨(2,3),t0,(0,0),74⟩,⟨(3,2),t7,(2,3),59⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,1)],[⟨(-1,0),t4,(0,1),83⟩,⟨(-1,1),t4,(0,1),105⟩,⟨(0,-1),t0,(0,1),55⟩,⟨(0,2),t0,(0,0),45⟩,⟨(0,3),t0,(0,0),68⟩,⟨(1,0),t0,(0,0),70⟩,⟨(1,4),t0,(0,0),75⟩,⟨(2,0),t0,(0,0),79⟩,⟨(2,2),t0,(0,0),80⟩,⟨(2,3),t0,(0,0),81⟩,⟨(3,1),t0,(0,0),82⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,2)],[⟨(-1,0),t4,(0,1),90⟩,⟨(-1,1),t3,(2,3),106⟩,⟨(0,-1),t0,(0,1),56⟩,⟨(0,2),t0,(0,0),46⟩,⟨(0,3),t0,(0,0),69⟩,⟨(1,0),t0,(0,0),71⟩,⟨(1,4),t0,(0,0),76⟩,⟨(2,1),t0,(0,0),80⟩,⟨(2,3),t3,(2,3),74⟩,⟨(3,2),t0,(0,0),83⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,3)],[⟨(-1,0),t4,(0,1),92⟩,⟨(-1,1),t7,(3,2),95⟩,⟨(0,-1),t0,(0,1),57⟩,⟨(0,2),t0,(0,0),47⟩,⟨(0,3),t6,(3,0),50⟩,⟨(1,0),t0,(0,0),72⟩,⟨(1,4),t0,(0,0),77⟩,⟨(2,1),t0,(0,0),81⟩,⟨(2,2),t3,(2,3),74⟩,⟨(2,4),t0,(0,0),84⟩,⟨(3,3),t7,(3,3),65⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,0),(2,1)],[⟨(-1,0),t4,(0,1),69⟩,⟨(-1,1),t2,(2,0),85⟩,⟨(0,-1),t0,(0,1),58⟩,⟨(0,2),t1,(0,2),37⟩,⟨(1,0),t4,(0,0),36⟩,⟨(1,3),t0,(0,0),79⟩,⟨(2,-1),t2,(2,1),58⟩,⟨(2,2),t3,(2,2),37⟩,⟨(3,0),t5,(0,3),69⟩,⟨(3,1),t0,(0,0),85⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,1),(3,1)],[⟨(-1,0),t4,(0,1),76⟩,⟨(-1,1),t4,(0,1),102⟩,⟨(0,-1),t0,(0,1),60⟩,⟨(0,2),t1,(0,2),38⟩,⟨(1,0),t4,(0,0),70⟩,⟨(1,3),t0,(0,0),82⟩,⟨(2,0),t0,(0,0),85⟩,⟨(2,2),t0,(0,0),86⟩,⟨(3,0),t0,(0,0),87⟩,⟨(3,2),t0,(0,0),88⟩,⟨(4,1),t0,(0,0),89⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,2),(2,3)],[⟨(-1,0),t3,(2,3),91⟩,⟨(-1,1),t3,(2,3),90⟩,⟨(0,-1),t0,(0,1),61⟩,⟨(0,2),t0,(0,0),48⟩,⟨(1,0),t0,(0,0),74⟩,⟨(1,3),t3,(2,3),74⟩,⟨(2,1),t3,(2,3),48⟩,⟨(2,4),t3,(2,4),61⟩,⟨(3,2),t0,(0,0),90⟩,⟨(3,3),t0,(0,0),91⟩]⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(2,2),(3,1)],[⟨(-1,0),t4,(0,1),77⟩,⟨(-1,1),t4,(0,1),103⟩,⟨(0,-1),t0,(0,1),64⟩,⟨(0,2),t1,(0,2),51⟩,⟨(1,0),t4,(0,0),71⟩,⟨(1,2),t0,(0,0),86⟩,⟨(2,0),t0,(0,0),93⟩,⟨(2,3),t0,(0,0),94⟩,⟨(3,0),t2,(3,0),87⟩,⟨(3,2),t7,(2,3),72⟩,⟨(4,1),t0,(0,0),97⟩]⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(3,1),(3,2)],[⟨(-1,0),t4,(0,1),78⟩,⟨(-1,1),t3,(3,2),98⟩,⟨(0,-1),t0,(0,1),66⟩,⟨(0,2),t1,(0,2),53⟩,⟨(1,0),t4,(0,0),72⟩,⟨(1,2),t0,(0,0),88⟩,⟨(2,0),t3,(3,2),88⟩,⟨(2,2),t7,(2,3),72⟩,⟨(3,0),t2,(3,0),53⟩,⟨(3,3),t3,(3,3),66⟩,⟨(4,1),t0,(0,0),98⟩,⟨(4,2),t7,(2,4),78⟩]⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(2,1)],[⟨(-1,1),t2,(2,0),104⟩,⟨(0,0),t0,(0,0),70⟩,⟨(0,2),t0,(0,0),100⟩,⟨(0,3),t6,(3,0),93⟩,⟨(1,-1),t4,(1,0),107⟩,⟨(1,4),t0,(0,0),101⟩,⟨(2,0),t2,(2,0),70⟩,⟨(2,2),t2,(2,0),100⟩,⟨(2,3),t7,(3,2),93⟩,⟨(3,1),t0,(0,0),104⟩]⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(2,2)],[⟨(-1,1),t3,(2,3),105⟩,⟨(0,0),t0,(0,0),71⟩,⟨(0,2),t1,(0,3),100⟩,⟨(0,3),t6,(3,0),85⟩,⟨(1,-1),t3,(2,3),102⟩,⟨(1,4),t0,(0,0),102⟩,⟨(2,0),t5,(0,2),85⟩,⟨(2,1),t2,(2,0),100⟩,⟨(2,3),t3,(2,3),71⟩,⟨(3,2),t0,(0,0),105⟩]⟩]

private def growth6_0 : List GrowthEntry := [
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6)],[⟨(-1,0),t2,(0,0),146⟩,⟨(-1,1),t2,(0,0),0⟩,⟨(-1,2),t2,(0,0),147⟩,⟨(-1,3),t2,(0,0),1⟩,⟨(-1,4),t3,(0,6),147⟩,⟨(-1,5),t3,(0,6),0⟩,⟨(-1,6),t3,(0,6),146⟩,⟨(0,-1),t0,(0,1),145⟩,⟨(0,7),t0,(0,0),145⟩,⟨(1,0),t0,(0,0),146⟩,⟨(1,1),t0,(0,0),0⟩,⟨(1,2),t0,(0,0),147⟩,⟨(1,3),t0,(0,0),1⟩,⟨(1,4),t1,(0,6),147⟩,⟨(1,5),t1,(0,6),0⟩,⟨(1,6),t1,(0,6),146⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0)],[⟨(-1,0),t4,(0,1),69⟩,⟨(-1,1),t5,(0,1),327⟩,⟨(-1,2),t5,(0,1),120⟩,⟨(-1,3),t5,(0,1),345⟩,⟨(-1,4),t5,(0,1),124⟩,⟨(-1,5),t5,(0,1),346⟩,⟨(0,-1),t0,(0,1),0⟩,⟨(0,6),t0,(0,0),146⟩,⟨(1,-1),t1,(0,5),156⟩,⟨(1,1),t0,(0,0),148⟩,⟨(1,2),t0,(0,0),2⟩,⟨(1,3),t0,(0,0),149⟩,⟨(1,4),t0,(0,0),3⟩,⟨(1,5),t0,(0,0),150⟩,⟨(2,0),t0,(0,0),151⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,1)],[⟨(-1,0),t4,(0,1),327⟩,⟨(-1,1),t0,(1,0),133⟩,⟨(-1,2),t2,(1,0),134⟩,⟨(-1,3),t2,(1,0),135⟩,⟨(-1,4),t1,(1,5),365⟩,⟨(-1,5),t6,(5,1),124⟩,⟨(0,-1),t0,(0,1),147⟩,⟨(0,6),t0,(0,0),0⟩,⟨(1,0),t0,(0,0),148⟩,⟨(1,2),t0,(0,0),152⟩,⟨(1,3),t0,(0,0),4⟩,⟨(1,4),t0,(0,0),356⟩,⟨(1,5),t1,(0,5),3⟩,⟨(2,1),t0,(0,0),153⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,2)],[⟨(-1,0),t4,(0,1),120⟩,⟨(-1,1),t0,(1,0),134⟩,⟨(-1,2),t4,(0,1),144⟩,⟨(-1,3),t5,(0,1),355⟩,⟨(-1,4),t1,(1,5),135⟩,⟨(-1,5),t6,(5,1),345⟩,⟨(0,-1),t0,(0,1),1⟩,⟨(0,6),t0,(0,0),147⟩,⟨(1,0),t0,(0,0),2⟩,⟨(1,1),t0,(0,0),152⟩,⟨(1,3),t0,(0,0),154⟩,⟨(1,4),t1,(0,5),4⟩,⟨(1,5),t1,(0,5),149⟩,⟨(2,2),t0,(0,0),155⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1)],[⟨(-1,0),t5,(0,1),235⟩,⟨(-1,1),t2,(1,0),89⟩,⟨(-1,2),t2,(1,0),290⟩,⟨(-1,3),t2,(1,0),90⟩,⟨(-1,4),t2,(1,0),291⟩,⟨(0,-1),t0,(0,1),152⟩,⟨(0,5),t0,(0,0),148⟩,⟨(1,-1),t1,(0,4),16⟩,⟨(1,2),t0,(0,0),157⟩,⟨(1,3),t0,(0,0),5⟩,⟨(1,4),t0,(0,0),158⟩,⟨(2,0),t0,(0,0),6⟩,⟨(2,1),t0,(0,0),159⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,2)],[⟨(-1,0),t5,(0,1),62⟩,⟨(-1,1),t5,(0,1),319⟩,⟨(-1,2),t5,(0,1),113⟩,⟨(-1,3),t5,(0,1),114⟩,⟨(-1,4),t5,(0,1),115⟩,⟨(0,-1),t0,(0,1),4⟩,⟨(0,5),t0,(0,0),2⟩,⟨(1,-1),t1,(0,4),169⟩,⟨(1,1),t0,(0,0),157⟩,⟨(1,3),t0,(0,0),160⟩,⟨(1,4),t0,(0,0),7⟩,⟨(2,0),t0,(0,0),161⟩,⟨(2,2),t0,(0,0),162⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,3)],[⟨(-1,0),t5,(0,1),363⟩,⟨(-1,1),t5,(0,1),105⟩,⟨(-1,2),t5,(0,1),118⟩,⟨(-1,3),t5,(0,1),122⟩,⟨(-1,4),t6,(4,1),326⟩,⟨(0,-1),t0,(0,1),356⟩,⟨(0,5),t0,(0,0),149⟩,⟨(1,-1),t1,(0,4),12⟩,⟨(1,1),t0,(0,0),5⟩,⟨(1,2),t0,(0,0),160⟩,⟨(1,4),t1,(0,4),158⟩,⟨(2,0),t0,(0,0),8⟩,⟨(2,3),t0,(0,0),163⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,4)],[⟨(-1,0),t5,(0,1),68⟩,⟨(-1,1),t5,(0,1),325⟩,⟨(-1,2),t5,(0,1),119⟩,⟨(-1,3),t7,(4,1),325⟩,⟨(-1,4),t7,(4,1),68⟩,⟨(0,-1),t1,(0,4),3⟩,⟨(0,5),t0,(0,0),3⟩,⟨(1,-1),t1,(0,4),164⟩,⟨(1,1),t0,(0,0),158⟩,⟨(1,2),t0,(0,0),7⟩,⟨(1,3),t1,(0,4),158⟩,⟨(1,5),t0,(0,0),164⟩,⟨(2,0),t0,(0,0),165⟩,⟨(2,4),t1,(0,4),165⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(2,0)],[⟨(-1,0),t4,(0,1),206⟩,⟨(-1,1),t5,(0,2),78⟩,⟨(-1,2),t5,(0,2),274⟩,⟨(-1,3),t5,(0,2),82⟩,⟨(-1,4),t5,(0,2),278⟩,⟨(0,-1),t0,(0,1),153⟩,⟨(0,5),t0,(0,0),151⟩,⟨(1,-1),t1,(0,4),17⟩,⟨(1,1),t0,(0,0),6⟩,⟨(1,2),t0,(0,0),161⟩,⟨(1,3),t0,(0,0),8⟩,⟨(1,4),t0,(0,0),165⟩,⟨(2,-1),t1,(0,4),174⟩,⟨(2,1),t0,(0,0),166⟩,⟨(3,0),t0,(0,0),167⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,2)],[⟨(-1,0),t4,(0,1),323⟩,⟨(-1,1),t2,(1,0),126⟩,⟨(-1,2),t2,(1,0),347⟩,⟨(-1,3),t2,(1,0),127⟩,⟨(-1,4),t6,(4,1),342⟩,⟨(0,-1),t0,(0,1),154⟩,⟨(0,5),t0,(0,0),152⟩,⟨(1,0),t0,(0,0),157⟩,⟨(1,3),t0,(0,0),9⟩,⟨(1,4),t1,(0,4),160⟩,⟨(2,1),t0,(0,0),168⟩,⟨(2,2),t0,(0,0),10⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,3)],[⟨(-1,0),t4,(0,1),106⟩,⟨(-1,1),t2,(1,0),364⟩,⟨(-1,2),t2,(1,0),132⟩,⟨(-1,3),t3,(1,4),364⟩,⟨(-1,4),t6,(4,1),106⟩,⟨(0,-1),t1,(0,4),4⟩,⟨(0,5),t0,(0,0),4⟩,⟨(1,0),t0,(0,0),5⟩,⟨(1,2),t0,(0,0),9⟩,⟨(1,4),t1,(0,4),5⟩,⟨(2,1),t0,(0,0),11⟩,⟨(2,3),t1,(0,4),11⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(2,1)],[⟨(-1,0),t4,(0,1),314⟩,⟨(-1,1),t0,(1,0),136⟩,⟨(-1,2),t4,(0,1),352⟩,⟨(-1,3),t1,(1,4),138⟩,⟨(-1,4),t6,(4,1),344⟩,⟨(0,-1),t0,(0,1),155⟩,⟨(0,5),t0,(0,0),153⟩,⟨(1,0),t0,(0,0),159⟩,⟨(1,2),t0,(0,0),168⟩,⟨(1,3),t0,(0,0),11⟩,⟨(1,4),t1,(0,4),163⟩,⟨(2,0),t0,(0,0),13⟩,⟨(2,2),t0,(0,0),14⟩,⟨(3,1),t0,(0,0),15⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,2),(2,2)],[⟨(-1,0),t4,(0,1),340⟩,⟨(-1,1),t0,(1,0),137⟩,⟨(-1,2),t4,(0,1),353⟩,⟨(-1,3),t1,(1,4),137⟩,⟨(-1,4),t6,(4,1),340⟩,⟨(0,-1),t1,(0,4),155⟩,⟨(0,5),t0,(0,0),155⟩,⟨(1,0),t0,(0,0),162⟩,⟨(1,1),t0,(0,0),10⟩,⟨(1,3),t1,(0,4),10⟩,⟨(1,4),t1,(0,4),162⟩,⟨(2,1),t0,(0,0),170⟩,⟨(2,3),t1,(0,4),170⟩,⟨(3,2),t0,(0,0),171⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,4),(1,5)],[⟨(-1,0),t3,(1,5),301⟩,⟨(-1,1),t3,(1,5),94⟩,⟨(-1,2),t3,(1,5),300⟩,⟨(-1,3),t3,(1,5),93⟩,⟨(-1,4),t3,(1,5),299⟩,⟨(0,-1),t0,(0,1),156⟩,⟨(0,5),t1,(0,5),148⟩,⟨(1,0),t0,(0,0),164⟩,⟨(1,1),t0,(0,0),12⟩,⟨(1,2),t0,(0,0),169⟩,⟨(1,3),t0,(0,0),16⟩,⟨(1,6),t0,(0,0),172⟩,⟨(2,4),t0,(0,0),17⟩,⟨(2,5),t0,(0,0),173⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2)],[⟨(-1,0),t2,(1,0),39⟩,⟨(-1,1),t2,(1,0),226⟩,⟨(-1,2),t2,(1,0),40⟩,⟨(-1,3),t2,(1,0),227⟩,⟨(0,-1),t0,(0,1),9⟩,⟨(0,4),t0,(0,0),157⟩,⟨(1,-1),t1,(0,3),196⟩,⟨(1,3),t0,(0,0),176⟩,⟨(2,0),t0,(0,0),177⟩,⟨(2,1),t0,(0,0),18⟩,⟨(2,2),t0,(0,0),178⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,3)],[⟨(-1,0),t5,(0,1),233⟩,⟨(-1,1),t2,(1,0),84⟩,⟨(-1,2),t2,(1,0),280⟩,⟨(-1,3),t7,(3,1),60⟩,⟨(0,-1),t1,(0,3),160⟩,⟨(0,4),t0,(0,0),5⟩,⟨(1,-1),t1,(0,3),20⟩,⟨(1,2),t0,(0,0),176⟩,⟨(1,4),t0,(0,0),179⟩,⟨(2,0),t0,(0,0),19⟩,⟨(2,1),t0,(0,0),180⟩,⟨(2,3),t0,(0,0),181⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,0)],[⟨(-1,0),t4,(0,1),199⟩,⟨(-1,1),t5,(0,2),53⟩,⟨(-1,2),t5,(0,2),359⟩,⟨(-1,3),t5,(0,2),58⟩,⟨(0,-1),t0,(0,1),168⟩,⟨(0,4),t0,(0,0),6⟩,⟨(1,-1),t1,(0,3),33⟩,⟨(1,2),t0,(0,0),177⟩,⟨(1,3),t0,(0,0),19⟩,⟨(2,-1),t1,(0,3),210⟩,⟨(2,1),t0,(0,0),182⟩,⟨(3,0),t0,(0,0),183⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,1)],[⟨(-1,0),t4,(0,1),51⟩,⟨(-1,1),t4,(0,1),349⟩,⟨(-1,2),t5,(0,2),128⟩,⟨(-1,3),t6,(3,1),339⟩,⟨(0,-1),t0,(0,1),10⟩,⟨(0,4),t0,(0,0),159⟩,⟨(1,-1),t1,(0,3),208⟩,⟨(1,2),t0,(0,0),18⟩,⟨(1,3),t0,(0,0),180⟩,⟨(2,0),t0,(0,0),182⟩,⟨(2,2),t0,(0,0),184⟩,⟨(3,1),t0,(0,0),185⟩]⟩]

private def growth6_1 : List GrowthEntry := [
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(2,0)],[⟨(-1,0),t4,(0,1),32⟩,⟨(-1,1),t5,(0,2),75⟩,⟨(-1,2),t5,(0,2),80⟩,⟨(-1,3),t5,(0,2),269⟩,⟨(0,-1),t0,(0,1),11⟩,⟨(0,4),t0,(0,0),161⟩,⟨(1,-1),t1,(0,3),357⟩,⟨(1,1),t0,(0,0),177⟩,⟨(1,3),t1,(0,3),181⟩,⟨(2,-1),t1,(0,3),29⟩,⟨(2,1),t0,(0,0),21⟩,⟨(2,2),t0,(0,0),186⟩,⟨(3,0),t0,(0,0),22⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(2,2)],[⟨(-1,0),t4,(0,1),63⟩,⟨(-1,1),t4,(0,1),350⟩,⟨(-1,2),t4,(0,1),130⟩,⟨(-1,3),t6,(3,1),313⟩,⟨(0,-1),t1,(0,3),11⟩,⟨(0,4),t0,(0,0),162⟩,⟨(1,-1),t1,(0,3),200⟩,⟨(1,1),t0,(0,0),178⟩,⟨(1,3),t1,(0,3),180⟩,⟨(2,0),t0,(0,0),186⟩,⟨(2,1),t0,(0,0),23⟩,⟨(2,3),t0,(0,0),24⟩,⟨(3,2),t0,(0,0),25⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(1,4)],[⟨(-1,0),t5,(0,1),66⟩,⟨(-1,1),t3,(1,4),289⟩,⟨(-1,2),t3,(1,4),88⟩,⟨(-1,3),t3,(1,4),288⟩,⟨(0,-1),t0,(0,1),12⟩,⟨(0,4),t1,(0,4),158⟩,⟨(1,-1),t2,(1,1),287⟩,⟨(1,1),t0,(0,0),179⟩,⟨(1,2),t0,(0,0),20⟩,⟨(1,5),t0,(0,0),187⟩,⟨(2,0),t0,(0,0),188⟩,⟨(2,3),t0,(0,0),26⟩,⟨(2,4),t0,(0,0),189⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(2,0)],[⟨(-1,0),t4,(0,1),205⟩,⟨(-1,1),t5,(0,2),76⟩,⟨(-1,2),t5,(0,2),272⟩,⟨(-1,3),t6,(3,1),67⟩,⟨(0,-1),t1,(0,3),163⟩,⟨(0,4),t0,(0,0),8⟩,⟨(1,-1),t1,(0,3),26⟩,⟨(1,1),t0,(0,0),19⟩,⟨(1,2),t1,(0,3),181⟩,⟨(1,4),t0,(0,0),188⟩,⟨(2,-1),t1,(0,3),193⟩,⟨(2,1),t0,(0,0),190⟩,⟨(2,3),t0,(0,0),191⟩,⟨(3,0),t0,(0,0),192⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(2,0),(2,1)],[⟨(-1,0),t5,(0,2),25⟩,⟨(-1,1),t5,(0,2),243⟩,⟨(-1,2),t5,(0,2),46⟩,⟨(-1,3),t5,(0,2),250⟩,⟨(0,-1),t0,(0,1),14⟩,⟨(0,4),t0,(0,0),166⟩,⟨(1,-1),t1,(0,3),215⟩,⟨(1,1),t0,(0,0),182⟩,⟨(1,2),t0,(0,0),21⟩,⟨(1,3),t0,(0,0),190⟩,⟨(2,-1),t1,(0,3),35⟩,⟨(2,2),t0,(0,0),194⟩,⟨(3,0),t4,(0,0),22⟩,⟨(3,1),t0,(0,0),195⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(2,0),(3,0)],[⟨(-1,0),t4,(0,1),15⟩,⟨(-1,1),t5,(0,3),217⟩,⟨(-1,2),t5,(0,3),36⟩,⟨(-1,3),t5,(0,3),222⟩,⟨(0,-1),t0,(0,1),15⟩,⟨(0,4),t0,(0,0),167⟩,⟨(1,-1),t1,(0,3),217⟩,⟨(1,1),t0,(0,0),183⟩,⟨(1,2),t0,(0,0),22⟩,⟨(1,3),t0,(0,0),192⟩,⟨(2,-1),t1,(0,3),36⟩,⟨(2,1),t4,(0,0),22⟩,⟨(3,-1),t1,(0,3),222⟩,⟨(3,1),t4,(0,0),192⟩,⟨(4,0),t4,(0,0),167⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(2,1)],[⟨(-1,0),t4,(0,1),98⟩,⟨(-1,1),t0,(1,0),139⟩,⟨(-1,2),t1,(1,3),140⟩,⟨(-1,3),t6,(3,1),320⟩,⟨(0,-1),t1,(0,3),10⟩,⟨(0,4),t0,(0,0),168⟩,⟨(1,0),t0,(0,0),18⟩,⟨(1,3),t1,(0,3),178⟩,⟨(2,0),t0,(0,0),197⟩,⟨(2,2),t0,(0,0),198⟩,⟨(3,1),t0,(0,0),199⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(1,3),(1,4)],[⟨(-1,0),t3,(1,4),281⟩,⟨(-1,1),t3,(1,4),87⟩,⟨(-1,2),t3,(1,4),86⟩,⟨(-1,3),t3,(1,4),85⟩,⟨(0,-1),t0,(0,1),169⟩,⟨(0,4),t1,(0,4),5⟩,⟨(1,0),t0,(0,0),179⟩,⟨(1,2),t0,(0,0),196⟩,⟨(1,5),t0,(0,0),27⟩,⟨(2,1),t0,(0,0),200⟩,⟨(2,3),t0,(0,0),357⟩,⟨(2,4),t0,(0,0),28⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(2,0),(2,1)],[⟨(-1,0),t4,(0,1),284⟩,⟨(-1,1),t2,(2,0),110⟩,⟨(-1,2),t2,(2,0),111⟩,⟨(-1,3),t2,(2,0),112⟩,⟨(0,-1),t0,(0,1),170⟩,⟨(0,4),t0,(0,0),13⟩,⟨(1,0),t0,(0,0),182⟩,⟨(1,2),t0,(0,0),197⟩,⟨(1,3),t1,(0,3),24⟩,⟨(2,-1),t1,(0,3),211⟩,⟨(2,2),t0,(0,0),30⟩,⟨(3,0),t0,(0,0),201⟩,⟨(3,1),t0,(0,0),31⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(2,2)],[⟨(-1,0),t4,(0,1),311⟩,⟨(-1,1),t2,(2,0),130⟩,⟨(-1,2),t2,(2,0),131⟩,⟨(-1,3),t6,(3,1),109⟩,⟨(0,-1),t1,(0,3),170⟩,⟨(0,4),t0,(0,0),14⟩,⟨(1,0),t0,(0,0),184⟩,⟨(1,2),t0,(0,0),198⟩,⟨(1,3),t1,(0,3),23⟩,⟨(2,0),t0,(0,0),30⟩,⟨(2,3),t0,(0,0),202⟩,⟨(3,1),t0,(0,0),32⟩,⟨(3,2),t0,(0,0),203⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(3,1)],[⟨(-1,0),t4,(0,1),305⟩,⟨(-1,1),t4,(0,1),136⟩,⟨(-1,2),t1,(1,3),141⟩,⟨(-1,3),t6,(3,1),116⟩,⟨(0,-1),t0,(0,1),171⟩,⟨(0,4),t0,(0,0),15⟩,⟨(1,0),t0,(0,0),185⟩,⟨(1,2),t0,(0,0),199⟩,⟨(1,3),t1,(0,3),25⟩,⟨(2,0),t0,(0,0),31⟩,⟨(2,2),t0,(0,0),32⟩,⟨(3,0),t0,(0,0),204⟩,⟨(3,2),t0,(0,0),205⟩,⟨(4,1),t0,(0,0),206⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,2),(1,3),(1,4)],[⟨(-1,0),t3,(1,4),48⟩,⟨(-1,1),t3,(1,4),358⟩,⟨(-1,2),t3,(1,4),47⟩,⟨(-1,3),t3,(1,4),251⟩,⟨(0,-1),t0,(0,1),16⟩,⟨(0,4),t1,(0,4),157⟩,⟨(1,0),t0,(0,0),20⟩,⟨(1,1),t0,(0,0),196⟩,⟨(1,5),t0,(0,0),207⟩,⟨(2,2),t0,(0,0),208⟩,⟨(2,3),t0,(0,0),33⟩,⟨(2,4),t0,(0,0),209⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(1,5)],[⟨(-1,0),t3,(1,5),255⟩,⟨(-1,1),t3,(1,5),71⟩,⟨(-1,2),t3,(1,5),254⟩,⟨(-1,3),t3,(1,5),70⟩,⟨(0,-1),t0,(0,1),172⟩,⟨(0,4),t0,(0,0),16⟩,⟨(0,5),t0,(0,0),175⟩,⟨(1,0),t0,(0,0),187⟩,⟨(1,1),t0,(0,0),27⟩,⟨(1,2),t0,(0,0),207⟩,⟨(1,6),t0,(0,0),212⟩,⟨(2,3),t0,(0,0),213⟩,⟨(2,4),t0,(0,0),34⟩,⟨(2,5),t0,(0,0),214⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(2,3)],[⟨(-1,0),t4,(0,1),123⟩,⟨(-1,1),t0,(1,0),366⟩,⟨(-1,2),t7,(4,2),143⟩,⟨(-1,3),t7,(4,2),141⟩,⟨(0,-1),t0,(0,1),17⟩,⟨(0,4),t1,(0,4),159⟩,⟨(1,0),t0,(0,0),26⟩,⟨(1,1),t0,(0,0),357⟩,⟨(1,2),t0,(0,0),33⟩,⟨(1,5),t0,(0,0),213⟩,⟨(2,2),t0,(0,0),215⟩,⟨(2,4),t0,(0,0),216⟩,⟨(3,3),t0,(0,0),217⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(2,4)],[⟨(-1,0),t7,(4,2),334⟩,⟨(-1,1),t7,(4,2),108⟩,⟨(-1,2),t7,(4,2),331⟩,⟨(-1,3),t7,(4,2),101⟩,⟨(0,-1),t0,(0,1),173⟩,⟨(0,4),t1,(0,4),6⟩,⟨(1,0),t0,(0,0),189⟩,⟨(1,1),t0,(0,0),28⟩,⟨(1,2),t0,(0,0),209⟩,⟨(1,5),t0,(0,0),34⟩,⟨(2,3),t0,(0,0),216⟩,⟨(2,5),t0,(0,0),218⟩,⟨(3,4),t0,(0,0),219⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,3),(2,3),(2,4)],[⟨(-1,0),t3,(2,4),338⟩,⟨(-1,1),t3,(2,4),117⟩,⟨(-1,2),t3,(2,4),337⟩,⟨(-1,3),t3,(2,4),116⟩,⟨(0,-1),t0,(0,1),174⟩,⟨(0,4),t1,(0,4),13⟩,⟨(1,0),t0,(0,0),193⟩,⟨(1,1),t0,(0,0),29⟩,⟨(1,2),t0,(0,0),210⟩,⟨(1,4),t0,(0,0),216⟩,⟨(2,2),t0,(0,0),35⟩,⟨(2,5),t0,(0,0),220⟩,⟨(3,3),t0,(0,0),36⟩,⟨(3,4),t0,(0,0),221⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,4),(1,2),(1,3),(1,4)],[⟨(-1,0),t3,(1,4),238⟩,⟨(-1,1),t3,(1,4),43⟩,⟨(-1,2),t3,(1,4),237⟩,⟨(-1,4),t3,(1,4),236⟩,⟨(0,-1),t0,(0,1),175⟩,⟨(0,3),t1,(0,4),157⟩,⟨(0,5),t0,(0,0),223⟩,⟨(1,0),t0,(0,0),224⟩,⟨(1,1),t3,(1,4),20⟩,⟨(1,5),t3,(1,5),27⟩,⟨(2,2),t0,(0,0),37⟩,⟨(2,3),t0,(0,0),225⟩,⟨(2,4),t0,(0,0),38⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0)],[⟨(-1,0),t4,(0,1),198⟩,⟨(-1,1),t5,(0,2),50⟩,⟨(-1,2),t5,(0,2),253⟩,⟨(0,-1),t1,(0,2),178⟩,⟨(0,3),t0,(0,0),177⟩,⟨(1,-1),t1,(0,2),40⟩,⟨(1,3),t0,(0,0),39⟩,⟨(2,-1),t1,(0,2),230⟩,⟨(2,1),t0,(0,0),228⟩,⟨(2,2),t0,(0,0),41⟩,⟨(3,0),t4,(0,0),182⟩]⟩]

private def growth6_2 : List GrowthEntry := [
⟨[(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,1)],[⟨(-1,0),t4,(0,1),50⟩,⟨(-1,1),t4,(0,1),348⟩,⟨(-1,2),t6,(2,1),50⟩,⟨(0,-1),t1,(0,2),18⟩,⟨(0,3),t0,(0,0),18⟩,⟨(1,-1),t1,(0,2),226⟩,⟨(1,3),t0,(0,0),226⟩,⟨(2,0),t0,(0,0),228⟩,⟨(2,2),t1,(0,2),228⟩,⟨(3,1),t0,(0,0),229⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,1),(2,1),(2,2)],[⟨(-1,0),t4,(0,1),252⟩,⟨(-1,1),t3,(2,2),103⟩,⟨(-1,2),t6,(2,1),283⟩,⟨(0,-1),t1,(0,2),197⟩,⟨(0,3),t0,(0,0),184⟩,⟨(1,-1),t1,(0,2),49⟩,⟨(1,2),t1,(0,2),228⟩,⟨(2,0),t4,(0,0),41⟩,⟨(2,3),t0,(0,0),231⟩,⟨(3,1),t0,(0,0),42⟩,⟨(3,2),t0,(0,0),232⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,1),(2,1),(3,1)],[⟨(-1,0),t4,(0,1),251⟩,⟨(-1,1),t4,(0,1),126⟩,⟨(-1,2),t6,(2,1),303⟩,⟨(0,-1),t1,(0,2),199⟩,⟨(0,3),t0,(0,0),185⟩,⟨(1,-1),t1,(0,2),51⟩,⟨(1,2),t0,(0,0),229⟩,⟨(2,0),t4,(0,0),39⟩,⟨(2,2),t0,(0,0),42⟩,⟨(3,0),t0,(0,0),233⟩,⟨(3,2),t0,(0,0),234⟩,⟨(4,1),t0,(0,0),235⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(2,0)],[⟨(-1,0),t4,(0,1),203⟩,⟨(-1,1),t5,(0,2),74⟩,⟨(-1,2),t5,(0,2),267⟩,⟨(0,-1),t0,(0,1),200⟩,⟨(0,3),t1,(0,3),181⟩,⟨(1,-1),t0,(0,1),125⟩,⟨(1,1),t0,(0,0),39⟩,⟨(1,4),t0,(0,0),236⟩,⟨(2,-1),t2,(2,1),335⟩,⟨(2,1),t0,(0,0),239⟩,⟨(2,2),t0,(0,0),44⟩,⟨(2,3),t0,(0,0),240⟩,⟨(3,0),t4,(0,0),195⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(2,2)],[⟨(-1,0),t4,(0,1),361⟩,⟨(-1,1),t4,(0,1),129⟩,⟨(-1,2),t4,(0,1),131⟩,⟨(0,-1),t0,(0,1),357⟩,⟨(0,3),t1,(0,3),180⟩,⟨(1,-1),t1,(0,3),125⟩,⟨(1,1),t0,(0,0),40⟩,⟨(1,4),t0,(0,0),237⟩,⟨(2,0),t0,(0,0),44⟩,⟨(2,1),t0,(0,0),241⟩,⟨(2,3),t0,(0,0),242⟩,⟨(3,2),t0,(0,0),243⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(2,3)],[⟨(-1,0),t4,(0,1),65⟩,⟨(-1,1),t7,(3,2),330⟩,⟨(-1,2),t7,(3,2),99⟩,⟨(0,-1),t0,(0,1),28⟩,⟨(0,3),t1,(0,3),19⟩,⟨(1,-1),t7,(3,2),333⟩,⟨(1,1),t0,(0,0),227⟩,⟨(1,4),t0,(0,0),43⟩,⟨(2,0),t0,(0,0),240⟩,⟨(2,2),t0,(0,0),242⟩,⟨(2,4),t0,(0,0),244⟩,⟨(3,3),t0,(0,0),245⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)],[⟨(-1,0),t5,(0,2),23⟩,⟨(-1,1),t5,(0,2),241⟩,⟨(-1,2),t5,(0,2),45⟩,⟨(0,-1),t1,(0,2),23⟩,⟨(0,3),t0,(0,0),21⟩,⟨(1,-1),t1,(0,2),241⟩,⟨(1,1),t0,(0,0),228⟩,⟨(1,3),t0,(0,0),239⟩,⟨(2,-1),t1,(0,2),45⟩,⟨(2,2),t0,(0,0),246⟩,⟨(3,0),t4,(0,0),21⟩,⟨(3,1),t4,(0,0),239⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(2,0),(2,2)],[⟨(-1,0),t4,(0,1),202⟩,⟨(-1,1),t5,(0,2),73⟩,⟨(-1,2),t6,(2,1),202⟩,⟨(0,-1),t1,(0,2),186⟩,⟨(0,3),t0,(0,0),186⟩,⟨(1,-1),t1,(0,2),44⟩,⟨(1,1),t0,(0,0),41⟩,⟨(1,3),t0,(0,0),44⟩,⟨(2,-1),t1,(0,2),247⟩,⟨(2,1),t0,(0,0),246⟩,⟨(2,3),t0,(0,0),247⟩,⟨(3,0),t4,(0,0),194⟩,⟨(3,2),t6,(2,0),194⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(2,2),(2,3)],[⟨(-1,0),t4,(0,1),64⟩,⟨(-1,1),t3,(2,3),336⟩,⟨(-1,2),t3,(2,3),109⟩,⟨(0,-1),t0,(0,1),29⟩,⟨(0,3),t0,(0,0),24⟩,⟨(1,-1),t3,(2,3),335⟩,⟨(1,1),t0,(0,0),230⟩,⟨(1,3),t0,(0,0),242⟩,⟨(2,0),t0,(0,0),247⟩,⟨(2,1),t0,(0,0),45⟩,⟨(2,4),t0,(0,0),248⟩,⟨(3,2),t0,(0,0),46⟩,⟨(3,3),t0,(0,0),249⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,1)],[⟨(-1,0),t4,(0,1),310⟩,⟨(-1,1),t4,(0,1),140⟩,⟨(-1,2),t1,(1,3),351⟩,⟨(0,-1),t0,(0,1),208⟩,⟨(0,3),t1,(0,3),178⟩,⟨(1,0),t0,(0,0),226⟩,⟨(1,4),t0,(0,0),251⟩,⟨(2,0),t0,(0,0),49⟩,⟨(2,2),t0,(0,0),50⟩,⟨(2,3),t0,(0,0),252⟩,⟨(3,1),t0,(0,0),51⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,2)],[⟨(-1,0),t4,(0,1),104⟩,⟨(-1,1),t0,(1,0),367⟩,⟨(-1,2),t7,(3,2),140⟩,⟨(0,-1),t0,(0,1),33⟩,⟨(0,3),t1,(0,3),18⟩,⟨(1,0),t0,(0,0),40⟩,⟨(1,4),t0,(0,0),47⟩,⟨(2,1),t0,(0,0),50⟩,⟨(2,3),t0,(0,0),52⟩,⟨(3,2),t0,(0,0),53⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,3)],[⟨(-1,0),t4,(0,1),324⟩,⟨(-1,1),t7,(3,2),104⟩,⟨(-1,2),t7,(3,2),310⟩,⟨(0,-1),t0,(0,1),209⟩,⟨(0,3),t1,(0,3),177⟩,⟨(1,0),t0,(0,0),227⟩,⟨(1,4),t0,(0,0),358⟩,⟨(2,1),t0,(0,0),252⟩,⟨(2,2),t0,(0,0),52⟩,⟨(2,4),t0,(0,0),54⟩,⟨(3,3),t0,(0,0),55⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2),(2,3)],[⟨(-1,0),t3,(2,3),321⟩,⟨(-1,1),t3,(2,3),104⟩,⟨(-1,2),t3,(2,3),320⟩,⟨(0,-1),t0,(0,1),210⟩,⟨(0,3),t1,(0,3),197⟩,⟨(1,0),t0,(0,0),230⟩,⟨(1,3),t0,(0,0),52⟩,⟨(2,1),t0,(0,0),253⟩,⟨(2,4),t0,(0,0),56⟩,⟨(3,2),t0,(0,0),359⟩,⟨(3,3),t0,(0,0),57⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,0),(2,1),(2,2)],[⟨(-1,0),t2,(2,0),59⟩,⟨(-1,1),t2,(2,0),360⟩,⟨(-1,2),t3,(2,2),59⟩,⟨(0,-1),t1,(0,2),30⟩,⟨(0,3),t0,(0,0),30⟩,⟨(1,0),t4,(0,0),41⟩,⟨(1,2),t6,(2,0),41⟩,⟨(2,-1),t3,(2,2),30⟩,⟨(2,3),t2,(2,0),30⟩,⟨(3,0),t0,(0,0),59⟩,⟨(3,1),t0,(0,0),360⟩,⟨(3,2),t1,(0,2),59⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,0),(2,1),(3,0)],[⟨(-1,0),t4,(0,1),279⟩,⟨(-1,1),t5,(0,3),87⟩,⟨(-1,2),t5,(0,3),286⟩,⟨(0,-1),t1,(0,2),203⟩,⟨(0,3),t0,(0,0),201⟩,⟨(1,0),t4,(0,0),177⟩,⟨(1,2),t1,(0,2),232⟩,⟨(2,-1),t1,(0,2),361⟩,⟨(2,2),t0,(0,0),59⟩,⟨(3,-1),t1,(0,2),65⟩,⟨(3,1),t0,(0,0),60⟩,⟨(4,0),t5,(0,4),38⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,0),(2,1),(3,1)],[⟨(-1,0),t4,(0,1),85⟩,⟨(-1,1),t4,(0,1),364⟩,⟨(-1,2),t6,(2,1),95⟩,⟨(0,-1),t1,(0,2),32⟩,⟨(0,3),t0,(0,0),31⟩,⟨(1,0),t4,(0,0),39⟩,⟨(1,2),t1,(0,2),42⟩,⟨(2,-1),t1,(0,2),63⟩,⟨(2,2),t0,(0,0),360⟩,⟨(3,0),t0,(0,0),60⟩,⟨(3,2),t0,(0,0),61⟩,⟨(4,1),t0,(0,0),62⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,1),(2,2),(2,3)],[⟨(-1,0),t3,(2,3),268⟩,⟨(-1,1),t3,(2,3),80⟩,⟨(-1,2),t3,(2,3),267⟩,⟨(0,-1),t0,(0,1),211⟩,⟨(0,3),t0,(0,0),202⟩,⟨(1,0),t0,(0,0),231⟩,⟨(1,2),t0,(0,0),253⟩,⟨(1,3),t3,(2,3),45⟩,⟨(2,0),t2,(2,0),30⟩,⟨(2,4),t3,(2,4),35⟩,⟨(3,1),t0,(0,0),63⟩,⟨(3,2),t0,(0,0),361⟩,⟨(3,3),t0,(0,0),64⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,1),(3,0),(3,1)],[⟨(-1,0),t4,(0,1),288⟩,⟨(-1,1),t2,(3,0),122⟩,⟨(-1,2),t6,(2,1),304⟩,⟨(0,-1),t1,(0,2),205⟩,⟨(0,3),t0,(0,0),204⟩,⟨(1,0),t0,(0,0),233⟩,⟨(1,2),t1,(0,2),234⟩,⟨(2,0),t0,(0,0),60⟩,⟨(2,2),t1,(0,2),61⟩,⟨(3,-1),t1,(0,2),67⟩,⟨(3,2),t0,(0,0),362⟩,⟨(4,0),t0,(0,0),66⟩,⟨(4,1),t0,(0,0),363⟩]⟩]

private def growth6_3 : List GrowthEntry := [
⟨[(0,0),(0,1),(0,2),(1,1),(2,1),(3,1),(4,1)],[⟨(-1,0),t4,(0,1),299⟩,⟨(-1,1),t4,(0,1),133⟩,⟨(-1,2),t6,(2,1),299⟩,⟨(0,-1),t1,(0,2),206⟩,⟨(0,3),t0,(0,0),206⟩,⟨(1,0),t0,(0,0),235⟩,⟨(1,2),t1,(0,2),235⟩,⟨(2,0),t0,(0,0),62⟩,⟨(2,2),t1,(0,2),62⟩,⟨(3,0),t0,(0,0),363⟩,⟨(3,2),t1,(0,2),363⟩,⟨(4,0),t0,(0,0),68⟩,⟨(4,2),t1,(0,2),68⟩,⟨(5,1),t0,(0,0),69⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(2,2)],[⟨(-1,0),t4,(0,1),341⟩,⟨(-1,1),t0,(1,0),142⟩,⟨(-1,2),t4,(0,1),354⟩,⟨(0,-1),t0,(0,1),213⟩,⟨(0,3),t0,(0,0),208⟩,⟨(0,4),t0,(0,0),37⟩,⟨(1,0),t0,(0,0),237⟩,⟨(1,1),t0,(0,0),47⟩,⟨(1,5),t0,(0,0),70⟩,⟨(2,1),t0,(0,0),256⟩,⟨(2,3),t0,(0,0),257⟩,⟨(2,4),t0,(0,0),72⟩,⟨(3,2),t0,(0,0),258⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(2,3)],[⟨(-1,0),t4,(0,1),121⟩,⟨(-1,1),t0,(1,0),368⟩,⟨(-1,2),t3,(2,4),142⟩,⟨(0,-1),t0,(0,1),34⟩,⟨(0,3),t0,(0,0),33⟩,⟨(0,4),t0,(0,0),225⟩,⟨(1,0),t0,(0,0),43⟩,⟨(1,1),t0,(0,0),358⟩,⟨(1,5),t0,(0,0),254⟩,⟨(2,2),t0,(0,0),257⟩,⟨(2,4),t0,(0,0),259⟩,⟨(3,3),t0,(0,0),260⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(2,4)],[⟨(-1,0),t4,(0,1),343⟩,⟨(-1,1),t7,(4,2),121⟩,⟨(-1,2),t7,(4,2),341⟩,⟨(0,-1),t0,(0,1),214⟩,⟨(0,3),t0,(0,0),209⟩,⟨(0,4),t0,(0,0),38⟩,⟨(1,0),t0,(0,0),238⟩,⟨(1,1),t0,(0,0),48⟩,⟨(1,5),t0,(0,0),71⟩,⟨(2,2),t0,(0,0),72⟩,⟨(2,3),t0,(0,0),259⟩,⟨(2,5),t0,(0,0),261⟩,⟨(3,4),t0,(0,0),262⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,1),(2,2)],[⟨(-1,0),t4,(0,1),336⟩,⟨(-1,1),t3,(2,3),129⟩,⟨(-1,2),t3,(2,3),350⟩,⟨(0,-1),t0,(0,1),215⟩,⟨(0,3),t1,(0,3),184⟩,⟨(1,0),t0,(0,0),241⟩,⟨(1,1),t0,(0,0),50⟩,⟨(1,4),t0,(0,0),256⟩,⟨(2,0),t0,(0,0),73⟩,⟨(2,3),t3,(2,3),231⟩,⟨(3,1),t0,(0,0),74⟩,⟨(3,2),t0,(0,0),75⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,2),(2,3)],[⟨(-1,0),t7,(3,2),298⟩,⟨(-1,1),t7,(3,2),92⟩,⟨(-1,2),t7,(3,2),295⟩,⟨(0,-1),t0,(0,1),216⟩,⟨(0,3),t1,(0,3),182⟩,⟨(1,0),t0,(0,0),242⟩,⟨(1,1),t0,(0,0),52⟩,⟨(1,4),t0,(0,0),257⟩,⟨(2,1),t3,(2,3),231⟩,⟨(2,4),t3,(2,4),56⟩,⟨(3,2),t0,(0,0),263⟩,⟨(3,3),t7,(3,3),55⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,2),(3,2)],[⟨(-1,0),t4,(0,1),337⟩,⟨(-1,1),t0,(1,0),143⟩,⟨(-1,2),t1,(1,3),352⟩,⟨(0,-1),t0,(0,1),217⟩,⟨(0,3),t1,(0,3),185⟩,⟨(1,0),t0,(0,0),243⟩,⟨(1,1),t0,(0,0),53⟩,⟨(1,4),t0,(0,0),258⟩,⟨(2,1),t0,(0,0),75⟩,⟨(2,3),t0,(0,0),263⟩,⟨(3,1),t0,(0,0),76⟩,⟨(3,3),t0,(0,0),77⟩,⟨(4,2),t0,(0,0),78⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,3),(2,4)],[⟨(-1,0),t3,(2,4),329⟩,⟨(-1,1),t3,(2,4),107⟩,⟨(-1,2),t3,(2,4),328⟩,⟨(0,-1),t0,(0,1),218⟩,⟨(0,3),t0,(0,0),210⟩,⟨(1,0),t0,(0,0),244⟩,⟨(1,1),t0,(0,0),54⟩,⟨(1,4),t0,(0,0),259⟩,⟨(2,2),t3,(2,4),56⟩,⟨(2,5),t0,(0,0),264⟩,⟨(3,3),t0,(0,0),79⟩,⟨(3,4),t0,(0,0),265⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,3),(3,3)],[⟨(-1,0),t7,(3,3),266⟩,⟨(-1,1),t7,(3,3),79⟩,⟨(-1,2),t7,(3,3),260⟩,⟨(0,-1),t0,(0,1),219⟩,⟨(0,3),t1,(0,3),183⟩,⟨(1,0),t0,(0,0),245⟩,⟨(1,1),t0,(0,0),55⟩,⟨(1,4),t0,(0,0),260⟩,⟨(2,2),t7,(3,3),55⟩,⟨(2,4),t0,(0,0),79⟩,⟨(3,2),t7,(3,3),245⟩,⟨(3,4),t0,(0,0),266⟩,⟨(4,3),t7,(3,4),219⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(2,2),(2,3),(2,4)],[⟨(-1,0),t3,(2,4),271⟩,⟨(-1,1),t3,(2,4),81⟩,⟨(-1,2),t3,(2,4),270⟩,⟨(0,-1),t0,(0,1),220⟩,⟨(0,3),t0,(0,0),211⟩,⟨(1,0),t0,(0,0),248⟩,⟨(1,1),t0,(0,0),56⟩,⟨(1,3),t3,(2,4),56⟩,⟨(1,4),t3,(2,4),248⟩,⟨(2,1),t3,(2,4),211⟩,⟨(2,5),t3,(2,5),220⟩,⟨(3,2),t0,(0,0),270⟩,⟨(3,3),t0,(0,0),81⟩,⟨(3,4),t0,(0,0),271⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(2,2),(2,3),(3,2)],[⟨(-1,0),t4,(0,1),117⟩,⟨(-1,1),t7,(3,3),366⟩,⟨(-1,2),t7,(3,3),138⟩,⟨(0,-1),t0,(0,1),36⟩,⟨(0,3),t1,(0,3),31⟩,⟨(1,0),t0,(0,0),46⟩,⟨(1,1),t0,(0,0),359⟩,⟨(1,3),t0,(0,0),263⟩,⟨(2,1),t0,(0,0),80⟩,⟨(2,4),t0,(0,0),270⟩,⟨(3,1),t0,(0,0),272⟩,⟨(3,3),t0,(0,0),273⟩,⟨(4,2),t0,(0,0),274⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(2,2),(2,3),(3,3)],[⟨(-1,0),t7,(3,3),317⟩,⟨(-1,1),t7,(3,3),102⟩,⟨(-1,2),t7,(3,3),308⟩,⟨(0,-1),t0,(0,1),221⟩,⟨(0,3),t1,(0,3),201⟩,⟨(1,0),t0,(0,0),249⟩,⟨(1,1),t0,(0,0),57⟩,⟨(1,3),t7,(3,3),55⟩,⟨(2,1),t0,(0,0),268⟩,⟨(2,4),t0,(0,0),81⟩,⟨(3,2),t0,(0,0),273⟩,⟨(3,4),t0,(0,0),275⟩,⟨(4,3),t7,(3,4),262⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(2,2),(3,2),(3,3)],[⟨(-1,0),t4,(0,1),338⟩,⟨(-1,1),t3,(3,3),123⟩,⟨(-1,2),t3,(3,3),344⟩,⟨(0,-1),t0,(0,1),222⟩,⟨(0,3),t1,(0,3),204⟩,⟨(1,0),t0,(0,0),250⟩,⟨(1,1),t0,(0,0),58⟩,⟨(1,3),t0,(0,0),77⟩,⟨(2,1),t0,(0,0),269⟩,⟨(2,3),t0,(0,0),273⟩,⟨(3,1),t3,(3,3),67⟩,⟨(3,4),t0,(0,0),276⟩,⟨(4,2),t0,(0,0),82⟩,⟨(4,3),t0,(0,0),277⟩]⟩,
⟨[(0,0),(0,1),(0,3),(0,4),(1,1),(1,2),(1,3)],[⟨(-1,0),t4,(0,1),333⟩,⟨(-1,1),t2,(1,0),125⟩,⟨(-1,3),t3,(1,4),125⟩,⟨(-1,4),t6,(4,1),333⟩,⟨(0,-1),t0,(0,1),223⟩,⟨(0,2),t0,(0,0),9⟩,⟨(0,5),t1,(0,5),223⟩,⟨(1,0),t2,(1,0),179⟩,⟨(1,4),t3,(1,4),179⟩,⟨(2,1),t0,(0,0),279⟩,⟨(2,2),t0,(0,0),83⟩,⟨(2,3),t1,(0,4),279⟩]⟩,
⟨[(0,0),(0,1),(0,3),(1,1),(1,2),(1,3),(2,1)],[⟨(-1,0),t4,(0,1),99⟩,⟨(-1,1),t7,(3,2),131⟩,⟨(-1,3),t6,(3,1),267⟩,⟨(0,-1),t0,(0,1),37⟩,⟨(0,2),t1,(0,3),178⟩,⟨(0,4),t0,(0,0),279⟩,⟨(1,0),t0,(0,0),84⟩,⟨(1,4),t0,(0,0),85⟩,⟨(2,0),t0,(0,0),282⟩,⟨(2,2),t0,(0,0),283⟩,⟨(2,3),t6,(3,0),59⟩,⟨(3,1),t0,(0,0),284⟩]⟩,
⟨[(0,0),(0,1),(0,3),(1,1),(1,2),(1,3),(2,2)],[⟨(-1,0),t4,(0,1),330⟩,⟨(-1,1),t7,(3,2),129⟩,⟨(-1,3),t6,(3,1),74⟩,⟨(0,-1),t0,(0,1),225⟩,⟨(0,2),t1,(0,3),18⟩,⟨(0,4),t0,(0,0),83⟩,⟨(1,0),t0,(0,0),280⟩,⟨(1,4),t0,(0,0),86⟩,⟨(2,1),t0,(0,0),283⟩,⟨(2,3),t7,(3,2),232⟩,⟨(3,2),t0,(0,0),285⟩]⟩,
⟨[(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,1)],[⟨(-1,0),t4,(0,1),53⟩,⟨(-1,1),t5,(0,2),349⟩,⟨(0,-1),t0,(0,1),47⟩,⟨(0,2),t0,(0,0),226⟩,⟨(0,3),t0,(0,0),84⟩,⟨(1,-1),t0,(0,1),347⟩,⟨(1,4),t0,(0,0),89⟩,⟨(2,0),t4,(0,0),229⟩,⟨(2,2),t0,(0,0),292⟩,⟨(2,3),t0,(0,0),91⟩,⟨(3,1),t0,(0,0),293⟩]⟩,
⟨[(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,2)],[⟨(-1,0),t4,(0,1),359⟩,⟨(-1,1),t4,(0,1),128⟩,⟨(0,-1),t0,(0,1),358⟩,⟨(0,2),t0,(0,0),40⟩,⟨(0,3),t0,(0,0),280⟩,⟨(1,-1),t0,(0,1),127⟩,⟨(1,4),t0,(0,0),290⟩,⟨(2,0),t4,(0,0),42⟩,⟨(2,1),t0,(0,0),292⟩,⟨(2,3),t0,(0,0),294⟩,⟨(3,2),t0,(0,0),295⟩]⟩]

private def growth6_4 : List GrowthEntry := [
⟨[(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,3)],[⟨(-1,0),t4,(0,1),58⟩,⟨(-1,1),t7,(3,2),339⟩,⟨(0,-1),t0,(0,1),48⟩,⟨(0,2),t0,(0,0),227⟩,⟨(0,3),t6,(3,0),60⟩,⟨(1,-1),t7,(3,2),342⟩,⟨(1,4),t0,(0,0),90⟩,⟨(2,0),t4,(0,0),234⟩,⟨(2,1),t0,(0,0),91⟩,⟨(2,2),t0,(0,0),294⟩,⟨(2,4),t0,(0,0),296⟩,⟨(3,3),t7,(3,3),273⟩]⟩,
⟨[(0,0),(0,1),(1,0),(1,1),(1,2),(2,1),(2,2)],[⟨(-1,0),t4,(0,1),52⟩,⟨(-1,1),t7,(2,2),292⟩,⟨(0,-1),t0,(0,1),52⟩,⟨(0,2),t1,(0,2),228⟩,⟨(1,-1),t3,(2,2),292⟩,⟨(1,3),t0,(0,0),292⟩,⟨(2,0),t2,(2,0),228⟩,⟨(2,3),t3,(2,3),52⟩,⟨(3,1),t4,(0,0),292⟩,⟨(3,2),t7,(2,3),52⟩]⟩,
⟨[(0,0),(0,1),(1,0),(1,1),(1,2),(2,2),(2,3)],[⟨(-1,0),t4,(0,1),57⟩,⟨(-1,1),t3,(2,3),315⟩,⟨(0,-1),t0,(0,1),54⟩,⟨(0,2),t0,(0,0),230⟩,⟨(1,-1),t3,(2,3),306⟩,⟨(1,3),t0,(0,0),294⟩,⟨(2,0),t4,(0,0),232⟩,⟨(2,1),t3,(2,3),52⟩,⟨(2,4),t3,(2,4),259⟩,⟨(3,2),t0,(0,0),92⟩,⟨(3,3),t0,(0,0),297⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,1)],[⟨(-1,0),t4,(0,1),101⟩,⟨(-1,1),t4,(0,1),141⟩,⟨(0,-1),t0,(0,1),70⟩,⟨(0,2),t0,(0,0),251⟩,⟨(0,3),t0,(0,0),85⟩,⟨(0,4),t0,(0,0),288⟩,⟨(1,0),t0,(0,0),89⟩,⟨(1,5),t0,(0,0),299⟩,⟨(2,0),t0,(0,0),302⟩,⟨(2,2),t0,(0,0),303⟩,⟨(2,3),t0,(0,0),95⟩,⟨(2,4),t0,(0,0),304⟩,⟨(3,1),t0,(0,0),305⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,2)],[⟨(-1,0),t4,(0,1),331⟩,⟨(-1,1),t4,(0,1),143⟩,⟨(0,-1),t0,(0,1),254⟩,⟨(0,2),t0,(0,0),47⟩,⟨(0,3),t0,(0,0),86⟩,⟨(0,4),t0,(0,0),88⟩,⟨(1,0),t0,(0,0),290⟩,⟨(1,5),t0,(0,0),93⟩,⟨(2,1),t0,(0,0),303⟩,⟨(2,3),t0,(0,0),306⟩,⟨(2,4),t0,(0,0),96⟩,⟨(3,2),t0,(0,0),307⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,3)],[⟨(-1,0),t4,(0,1),108⟩,⟨(-1,1),t3,(2,4),366⟩,⟨(0,-1),t0,(0,1),71⟩,⟨(0,2),t0,(0,0),358⟩,⟨(0,3),t0,(0,0),87⟩,⟨(0,4),t0,(0,0),289⟩,⟨(1,0),t0,(0,0),90⟩,⟨(1,5),t0,(0,0),300⟩,⟨(2,1),t0,(0,0),95⟩,⟨(2,2),t0,(0,0),306⟩,⟨(2,4),t3,(2,4),296⟩,⟨(3,3),t0,(0,0),308⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,4)],[⟨(-1,0),t4,(0,1),334⟩,⟨(-1,1),t7,(4,2),123⟩,⟨(0,-1),t0,(0,1),255⟩,⟨(0,2),t0,(0,0),48⟩,⟨(0,3),t0,(0,0),281⟩,⟨(0,4),t6,(4,0),66⟩,⟨(1,0),t0,(0,0),291⟩,⟨(1,5),t0,(0,0),94⟩,⟨(2,1),t0,(0,0),304⟩,⟨(2,2),t0,(0,0),96⟩,⟨(2,3),t3,(2,4),296⟩,⟨(2,5),t0,(0,0),309⟩,⟨(3,4),t7,(4,3),277⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,0),(2,1)],[⟨(-1,0),t4,(0,1),285⟩,⟨(-1,1),t2,(2,0),97⟩,⟨(0,-1),t0,(0,1),256⟩,⟨(0,2),t0,(0,0),49⟩,⟨(0,3),t0,(0,0),282⟩,⟨(1,0),t4,(0,0),229⟩,⟨(1,4),t0,(0,0),302⟩,⟨(2,-1),t2,(2,1),256⟩,⟨(2,2),t2,(2,0),49⟩,⟨(2,3),t2,(2,0),282⟩,⟨(3,0),t5,(0,3),285⟩,⟨(3,1),t0,(0,0),97⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(2,2)],[⟨(-1,0),t4,(0,1),315⟩,⟨(-1,1),t3,(2,3),128⟩,⟨(0,-1),t0,(0,1),257⟩,⟨(0,2),t0,(0,0),50⟩,⟨(0,3),t0,(0,0),283⟩,⟨(1,0),t0,(0,0),292⟩,⟨(1,4),t0,(0,0),303⟩,⟨(2,0),t2,(2,0),49⟩,⟨(2,3),t3,(2,3),230⟩,⟨(3,1),t0,(0,0),98⟩,⟨(3,2),t0,(0,0),310⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(2,3)],[⟨(-1,0),t4,(0,1),100⟩,⟨(-1,1),t7,(3,2),111⟩,⟨(0,-1),t0,(0,1),72⟩,⟨(0,2),t0,(0,0),252⟩,⟨(0,3),t6,(3,0),59⟩,⟨(1,0),t0,(0,0),91⟩,⟨(1,4),t0,(0,0),95⟩,⟨(2,0),t2,(2,0),282⟩,⟨(2,2),t3,(2,3),230⟩,⟨(2,4),t3,(2,4),286⟩,⟨(3,1),t0,(0,0),311⟩,⟨(3,3),t7,(3,3),268⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(3,1)],[⟨(-1,0),t4,(0,1),307⟩,⟨(-1,1),t4,(0,1),137⟩,⟨(0,-1),t0,(0,1),258⟩,⟨(0,2),t0,(0,0),51⟩,⟨(0,3),t0,(0,0),284⟩,⟨(1,0),t0,(0,0),293⟩,⟨(1,4),t0,(0,0),305⟩,⟨(2,0),t0,(0,0),97⟩,⟨(2,2),t0,(0,0),98⟩,⟨(2,3),t0,(0,0),311⟩,⟨(3,0),t0,(0,0),312⟩,⟨(3,2),t0,(0,0),313⟩,⟨(4,1),t0,(0,0),314⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,2),(3,2)],[⟨(-1,0),t4,(0,1),328⟩,⟨(-1,1),t4,(0,1),142⟩,⟨(0,-1),t0,(0,1),260⟩,⟨(0,2),t0,(0,0),53⟩,⟨(0,3),t0,(0,0),285⟩,⟨(1,0),t0,(0,0),295⟩,⟨(1,4),t0,(0,0),307⟩,⟨(2,1),t0,(0,0),310⟩,⟨(2,3),t0,(0,0),315⟩,⟨(3,1),t0,(0,0),99⟩,⟨(3,3),t0,(0,0),100⟩,⟨(4,2),t0,(0,0),101⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,3),(2,4)],[⟨(-1,0),t3,(2,4),316⟩,⟨(-1,1),t3,(2,4),102⟩,⟨(0,-1),t0,(0,1),261⟩,⟨(0,2),t0,(0,0),54⟩,⟨(0,3),t0,(0,0),286⟩,⟨(1,0),t0,(0,0),296⟩,⟨(1,4),t3,(2,4),296⟩,⟨(2,1),t3,(2,4),286⟩,⟨(2,2),t3,(2,4),54⟩,⟨(2,5),t3,(2,5),261⟩,⟨(3,3),t0,(0,0),102⟩,⟨(3,4),t0,(0,0),316⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,0),(2,1),(3,1)],[⟨(-1,0),t4,(0,1),86⟩,⟨(-1,1),t4,(0,1),132⟩,⟨(0,-1),t0,(0,1),75⟩,⟨(0,2),t1,(0,2),42⟩,⟨(1,0),t4,(0,0),226⟩,⟨(1,3),t0,(0,0),97⟩,⟨(2,-1),t1,(0,2),350⟩,⟨(2,2),t0,(0,0),103⟩,⟨(3,0),t5,(0,3),280⟩,⟨(3,2),t0,(0,0),318⟩,⟨(4,1),t0,(0,0),319⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,1),(2,2),(3,1)],[⟨(-1,0),t4,(0,1),306⟩,⟨(-1,1),t7,(2,3),127⟩,⟨(0,-1),t0,(0,1),263⟩,⟨(0,2),t6,(2,0),39⟩,⟨(1,0),t4,(0,0),292⟩,⟨(1,3),t0,(0,0),98⟩,⟨(2,0),t0,(0,0),103⟩,⟨(2,3),t0,(0,0),320⟩,⟨(3,0),t0,(0,0),322⟩,⟨(3,2),t7,(2,3),227⟩,⟨(4,1),t0,(0,0),323⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,1),(3,0),(3,1)],[⟨(-1,0),t4,(0,1),88⟩,⟨(-1,1),t2,(3,0),118⟩,⟨(0,-1),t0,(0,1),76⟩,⟨(0,2),t1,(0,2),234⟩,⟨(1,0),t4,(0,0),84⟩,⟨(1,3),t0,(0,0),312⟩,⟨(2,0),t5,(0,3),280⟩,⟨(2,2),t0,(0,0),322⟩,⟨(3,-1),t2,(3,1),272⟩,⟨(3,2),t3,(3,2),61⟩,⟨(4,0),t5,(0,4),289⟩,⟨(4,1),t0,(0,0),105⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,1),(3,1),(3,2)],[⟨(-1,0),t4,(0,1),96⟩,⟨(-1,1),t3,(3,2),114⟩,⟨(0,-1),t0,(0,1),77⟩,⟨(0,2),t1,(0,2),233⟩,⟨(1,0),t4,(0,0),91⟩,⟨(1,3),t0,(0,0),313⟩,⟨(2,0),t0,(0,0),318⟩,⟨(2,2),t7,(2,3),227⟩,⟨(3,0),t3,(3,2),61⟩,⟨(3,3),t3,(3,3),269⟩,⟨(4,1),t0,(0,0),106⟩,⟨(4,2),t7,(2,4),281⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,1),(3,1),(4,1)],[⟨(-1,0),t4,(0,1),93⟩,⟨(-1,1),t4,(0,1),134⟩,⟨(0,-1),t0,(0,1),78⟩,⟨(0,2),t1,(0,2),235⟩,⟨(1,0),t4,(0,0),89⟩,⟨(1,3),t0,(0,0),314⟩,⟨(2,0),t0,(0,0),319⟩,⟨(2,2),t0,(0,0),323⟩,⟨(3,0),t0,(0,0),105⟩,⟨(3,2),t0,(0,0),106⟩,⟨(4,0),t0,(0,0),325⟩,⟨(4,2),t0,(0,0),326⟩,⟨(5,1),t0,(0,0),327⟩]⟩]

private def growth6_5 : List GrowthEntry := [
⟨[(0,0),(0,1),(1,1),(1,2),(2,2),(2,3),(3,2)],[⟨(-1,0),t4,(0,1),107⟩,⟨(-1,1),t4,(0,1),368⟩,⟨(0,-1),t0,(0,1),79⟩,⟨(0,2),t0,(0,0),359⟩,⟨(1,0),t0,(0,0),92⟩,⟨(1,3),t0,(0,0),315⟩,⟨(2,1),t0,(0,0),104⟩,⟨(2,4),t0,(0,0),328⟩,⟨(3,1),t0,(0,0),330⟩,⟨(3,3),t7,(3,3),297⟩,⟨(4,2),t0,(0,0),331⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,2),(2,3),(3,3)],[⟨(-1,0),t4,(0,1),332⟩,⟨(-1,1),t7,(3,3),107⟩,⟨(0,-1),t0,(0,1),265⟩,⟨(0,2),t0,(0,0),57⟩,⟨(1,0),t0,(0,0),297⟩,⟨(1,3),t7,(3,3),57⟩,⟨(2,1),t0,(0,0),321⟩,⟨(2,4),t0,(0,0),107⟩,⟨(3,2),t7,(3,3),297⟩,⟨(3,4),t0,(0,0),332⟩,⟨(4,3),t7,(3,4),265⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,2),(3,2),(3,3)],[⟨(-1,0),t4,(0,1),329⟩,⟨(-1,1),t3,(3,3),121⟩,⟨(0,-1),t0,(0,1),266⟩,⟨(0,2),t0,(0,0),58⟩,⟨(1,0),t0,(0,0),298⟩,⟨(1,3),t0,(0,0),100⟩,⟨(2,1),t0,(0,0),324⟩,⟨(2,3),t7,(3,3),297⟩,⟨(3,1),t3,(3,3),65⟩,⟨(3,4),t3,(3,4),275⟩,⟨(4,2),t0,(0,0),108⟩,⟨(4,3),t7,(3,4),316⟩]⟩,
⟨[(0,0),(0,1),(1,1),(2,0),(2,1),(2,2),(3,1)],[⟨(-1,0),t4,(0,1),87⟩,⟨(-1,1),t5,(0,3),364⟩,⟨(0,-1),t0,(0,1),80⟩,⟨(0,2),t0,(0,0),360⟩,⟨(1,0),t4,(0,0),40⟩,⟨(1,2),t0,(0,0),103⟩,⟨(2,-1),t1,(0,2),130⟩,⟨(2,3),t0,(0,0),110⟩,⟨(3,0),t5,(0,3),84⟩,⟨(3,2),t7,(2,3),91⟩,⟨(4,1),t0,(0,0),113⟩]⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(3,1)],[⟨(-1,0),t4,(0,1),308⟩,⟨(-1,1),t4,(0,1),138⟩,⟨(0,-1),t0,(0,1),270⟩,⟨(0,2),t0,(0,0),63⟩,⟨(1,0),t4,(0,0),295⟩,⟨(1,2),t0,(0,0),320⟩,⟨(1,3),t0,(0,0),109⟩,⟨(2,0),t0,(0,0),110⟩,⟨(2,4),t0,(0,0),116⟩,⟨(3,0),t2,(3,0),312⟩,⟨(3,2),t0,(0,0),339⟩,⟨(3,3),t7,(3,3),112⟩,⟨(4,1),t0,(0,0),340⟩]⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(3,2)],[⟨(-1,0),t4,(0,1),102⟩,⟨(-1,1),t4,(0,1),366⟩,⟨(0,-1),t0,(0,1),81⟩,⟨(0,2),t0,(0,0),361⟩,⟨(1,0),t4,(0,0),92⟩,⟨(1,2),t0,(0,0),104⟩,⟨(1,3),t0,(0,0),336⟩,⟨(2,0),t0,(0,0),111⟩,⟨(2,4),t0,(0,0),337⟩,⟨(3,1),t0,(0,0),339⟩,⟨(3,3),t3,(3,3),298⟩,⟨(4,2),t0,(0,0),341⟩]⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(3,3)],[⟨(-1,0),t4,(0,1),317⟩,⟨(-1,1),t7,(3,3),117⟩,⟨(0,-1),t0,(0,1),271⟩,⟨(0,2),t0,(0,0),64⟩,⟨(1,0),t4,(0,0),298⟩,⟨(1,2),t0,(0,0),321⟩,⟨(1,3),t7,(3,3),64⟩,⟨(2,0),t0,(0,0),112⟩,⟨(2,4),t0,(0,0),117⟩,⟨(3,1),t7,(3,3),112⟩,⟨(3,2),t3,(3,3),298⟩,⟨(3,4),t3,(3,4),317⟩,⟨(4,3),t7,(3,4),271⟩]⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(2,2),(3,1),(4,1)],[⟨(-1,0),t4,(0,1),300⟩,⟨(-1,1),t4,(0,1),135⟩,⟨(0,-1),t0,(0,1),274⟩,⟨(0,2),t1,(0,2),62⟩,⟨(1,0),t4,(0,0),290⟩,⟨(1,2),t0,(0,0),323⟩,⟨(2,0),t0,(0,0),113⟩,⟨(2,3),t0,(0,0),340⟩,⟨(3,0),t0,(0,0),118⟩,⟨(3,2),t0,(0,0),342⟩,⟨(4,0),t0,(0,0),119⟩,⟨(4,2),t3,(4,2),115⟩,⟨(5,1),t0,(0,0),120⟩]⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(3,1),(3,2),(4,1)],[⟨(-1,0),t4,(0,1),94⟩,⟨(-1,1),t4,(0,1),365⟩,⟨(0,-1),t0,(0,1),82⟩,⟨(0,2),t1,(0,2),363⟩,⟨(1,0),t4,(0,0),90⟩,⟨(1,2),t0,(0,0),106⟩,⟨(2,0),t0,(0,0),114⟩,⟨(2,2),t0,(0,0),342⟩,⟨(3,0),t0,(0,0),122⟩,⟨(3,3),t0,(0,0),344⟩,⟨(4,0),t2,(4,0),325⟩,⟨(4,2),t7,(2,4),291⟩,⟨(5,1),t0,(0,0),345⟩]⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(3,1),(4,1),(4,2)],[⟨(-1,0),t4,(0,1),301⟩,⟨(-1,1),t3,(4,2),124⟩,⟨(0,-1),t0,(0,1),278⟩,⟨(0,2),t1,(0,2),68⟩,⟨(1,0),t4,(0,0),291⟩,⟨(1,2),t0,(0,0),326⟩,⟨(2,0),t0,(0,0),115⟩,⟨(2,2),t3,(4,2),115⟩,⟨(3,0),t3,(4,2),326⟩,⟨(3,2),t7,(2,4),291⟩,⟨(4,0),t2,(4,0),68⟩,⟨(4,3),t3,(4,3),278⟩,⟨(5,1),t0,(0,0),124⟩,⟨(5,2),t7,(2,5),301⟩]⟩,
⟨[(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,1)],[⟨(-1,1),t2,(2,0),139⟩,⟨(-1,2),t2,(2,0),140⟩,⟨(0,0),t0,(0,0),226⟩,⟨(0,3),t1,(0,3),40⟩,⟨(1,-1),t1,(0,3),347⟩,⟨(1,4),t0,(0,0),126⟩,⟨(2,0),t2,(2,0),292⟩,⟨(2,2),t0,(0,0),348⟩,⟨(2,3),t7,(3,2),103⟩,⟨(3,1),t0,(0,0),349⟩]⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1)],[⟨(-1,1),t2,(2,0),136⟩,⟨(0,0),t0,(0,0),89⟩,⟨(0,2),t0,(0,0),126⟩,⟨(0,3),t0,(0,0),364⟩,⟨(0,4),t6,(4,0),122⟩,⟨(1,-1),t4,(1,0),144⟩,⟨(1,5),t0,(0,0),133⟩,⟨(2,0),t2,(2,0),89⟩,⟨(2,2),t2,(2,0),126⟩,⟨(2,3),t2,(2,0),364⟩,⟨(2,4),t7,(4,2),122⟩,⟨(3,1),t0,(0,0),136⟩]⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,2)],[⟨(-1,1),t5,(0,2),352⟩,⟨(0,0),t0,(0,0),290⟩,⟨(0,2),t0,(0,0),347⟩,⟨(0,3),t0,(0,0),132⟩,⟨(0,4),t6,(4,0),118⟩,⟨(1,-1),t4,(1,0),355⟩,⟨(1,5),t0,(0,0),134⟩,⟨(2,0),t5,(0,2),319⟩,⟨(2,1),t2,(2,0),126⟩,⟨(2,3),t3,(2,4),127⟩,⟨(2,4),t7,(4,2),114⟩,⟨(3,2),t0,(0,0),137⟩]⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,3)],[⟨(-1,1),t3,(2,4),138⟩,⟨(0,0),t0,(0,0),90⟩,⟨(0,2),t0,(0,0),127⟩,⟨(0,3),t1,(0,4),364⟩,⟨(0,4),t6,(4,0),105⟩,⟨(1,-1),t3,(2,4),135⟩,⟨(1,5),t0,(0,0),135⟩,⟨(2,0),t5,(0,2),105⟩,⟨(2,1),t2,(2,0),364⟩,⟨(2,2),t3,(2,4),127⟩,⟨(2,4),t3,(2,4),90⟩,⟨(3,3),t0,(0,0),138⟩]⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(2,1),(3,1)],[⟨(-1,1),t0,(1,0),353⟩,⟨(0,0),t0,(0,0),293⟩,⟨(0,2),t0,(0,0),349⟩,⟨(0,3),t6,(3,0),110⟩,⟨(1,-1),t4,(1,0),353⟩,⟨(1,4),t0,(0,0),136⟩,⟨(2,0),t4,(0,0),349⟩,⟨(2,2),t0,(0,0),139⟩,⟨(2,3),t6,(3,0),130⟩,⟨(3,0),t2,(3,0),110⟩,⟨(3,2),t2,(3,0),130⟩,⟨(4,1),t4,(0,0),136⟩]⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(2,2),(3,2)],[⟨(-1,1),t0,(1,0),354⟩,⟨(0,0),t0,(0,0),295⟩,⟨(0,2),t1,(0,3),349⟩,⟨(0,3),t6,(3,0),97⟩,⟨(1,-1),t6,(3,0),352⟩,⟨(1,4),t0,(0,0),137⟩,⟨(2,0),t4,(0,0),350⟩,⟨(2,1),t0,(0,0),140⟩,⟨(2,3),t7,(3,3),128⟩,⟨(3,1),t3,(3,3),131⟩,⟨(3,3),t3,(3,3),111⟩,⟨(4,2),t0,(0,0),141⟩]⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(2,2),(2,3),(3,2)],[⟨(-1,1),t7,(3,3),142⟩,⟨(0,0),t0,(0,0),92⟩,⟨(0,2),t0,(0,0),128⟩,⟨(1,-1),t7,(3,3),143⟩,⟨(1,3),t7,(3,3),128⟩,⟨(2,0),t4,(0,0),129⟩,⟨(2,1),t0,(0,0),367⟩,⟨(2,4),t0,(0,0),142⟩,⟨(3,1),t3,(3,3),129⟩,⟨(3,3),t7,(3,3),92⟩,⟨(4,2),t0,(0,0),143⟩]⟩,
⟨[(0,1),(1,1),(2,0),(2,1),(2,2),(3,1),(4,1)],[⟨(-1,1),t2,(4,0),144⟩,⟨(0,0),t0,(0,0),113⟩,⟨(0,2),t1,(0,2),113⟩,⟨(1,0),t4,(0,0),347⟩,⟨(1,2),t6,(2,0),347⟩,⟨(2,-1),t1,(0,2),353⟩,⟨(2,3),t0,(0,0),353⟩,⟨(3,0),t5,(0,4),347⟩,⟨(3,2),t7,(2,4),347⟩,⟨(4,0),t2,(4,0),113⟩,⟨(4,2),t3,(4,2),113⟩,⟨(5,1),t0,(0,0),144⟩]⟩]

private def growth6 : List GrowthEntry := growth6_0 ++ growth6_1 ++ growth6_2 ++ growth6_3 ++ growth6_4 ++ growth6_5

private def tetDomCerts : List (List Cell × List (Cell × Cell)) := [

([(0,0),(0,1),(0,2),(0,3)],[((0,0),(0,1)),((0,2),(0,3))]),
([(0,0),(0,1),(0,2),(1,0)],[((0,2),(0,1)),((0,0),(1,0))]),
([(0,0),(0,1),(1,0),(1,1)],[((1,1),(0,1)),((0,0),(1,0))]),
([(0,0),(0,1),(1,1),(1,2)],[((0,0),(0,1)),((1,1),(1,2))])]

private def octDomCerts : List (List Cell × List (Cell × Cell)) := [

([(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7)],[((0,0),(0,1)),((0,2),(0,3)),((0,4),(0,5)),((0,6),(0,7))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,0)],[((0,2),(0,1)),((0,4),(0,3)),((0,6),(0,5)),((0,0),(1,0))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2)],[((0,0),(0,1)),((0,4),(0,3)),((0,6),(0,5)),((0,2),(1,2))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1)],[((1,1),(0,1)),((0,2),(0,3)),((0,4),(0,5)),((0,0),(1,0))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,3)],[((0,2),(0,1)),((1,3),(0,3)),((0,4),(0,5)),((0,0),(1,0))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,5)],[((0,2),(0,1)),((0,4),(0,3)),((1,5),(0,5)),((0,0),(1,0))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(2,0)],[((0,0),(0,1)),((0,2),(0,3)),((0,4),(0,5)),((2,0),(1,0))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,1),(1,2)],[((0,0),(0,1)),((0,2),(0,3)),((0,4),(0,5)),((1,1),(1,2))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,1),(2,1)],[((0,0),(0,1)),((0,2),(0,3)),((0,4),(0,5)),((1,1),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3)],[((0,0),(0,1)),((1,3),(0,3)),((0,4),(0,5)),((0,2),(1,2))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(2,2)],[((0,0),(0,1)),((0,2),(0,3)),((0,4),(0,5)),((2,2),(1,2))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,5),(1,6)],[((0,0),(0,1)),((0,2),(0,3)),((0,4),(0,5)),((1,5),(1,6))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2)],[((1,1),(0,1)),((0,4),(0,3)),((0,0),(1,0)),((0,2),(1,2))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,4)],[((1,1),(0,1)),((0,2),(0,3)),((0,0),(1,0)),((0,4),(1,4))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(2,1)],[((0,2),(0,1)),((0,4),(0,3)),((0,0),(1,0)),((1,1),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,2),(1,3)],[((0,2),(0,1)),((0,4),(0,3)),((0,0),(1,0)),((1,3),(1,2))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,2),(2,0)],[((0,0),(0,1)),((0,4),(0,3)),((2,0),(1,0)),((0,2),(1,2))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,2),(2,2)],[((0,2),(0,1)),((0,4),(0,3)),((0,0),(1,0)),((2,2),(1,2))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,3),(2,3)],[((0,2),(0,1)),((0,4),(0,3)),((0,0),(1,0)),((1,3),(2,3))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,4),(1,5)],[((0,2),(0,1)),((0,4),(0,3)),((0,0),(1,0)),((1,5),(1,4))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,4),(2,0)],[((0,0),(0,1)),((0,2),(0,3)),((2,0),(1,0)),((0,4),(1,4))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(2,0),(2,1)],[((0,2),(0,1)),((0,4),(0,3)),((0,0),(1,0)),((2,0),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(2,0),(3,0)],[((0,2),(0,1)),((0,4),(0,3)),((0,0),(1,0)),((2,0),(3,0))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,2),(2,1)],[((0,0),(0,1)),((0,4),(0,3)),((0,2),(1,2)),((1,1),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,2),(1,4),(1,5)],[((0,0),(0,1)),((0,4),(0,3)),((0,2),(1,2)),((1,5),(1,4))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,2),(2,1),(2,2)],[((0,0),(0,1)),((0,4),(0,3)),((0,2),(1,2)),((2,2),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,2),(2,2),(3,2)],[((0,0),(0,1)),((0,4),(0,3)),((0,2),(1,2)),((2,2),(3,2))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(1,6)],[((0,0),(0,1)),((0,2),(0,3)),((0,4),(1,4)),((1,5),(1,6))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,5)],[((0,0),(0,1)),((0,2),(0,3)),((0,4),(1,4)),((1,5),(2,5))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,4),(2,4),(2,5)],[((0,0),(0,1)),((0,2),(0,3)),((0,4),(1,4)),((2,4),(2,5))]),
([(0,0),(0,1),(0,2),(0,3),(0,5),(1,3),(1,4),(1,5)],[((0,0),(0,1)),((0,2),(0,3)),((1,5),(0,5)),((1,3),(1,4))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3)],[((1,1),(0,1)),((1,3),(0,3)),((0,0),(1,0)),((0,2),(1,2))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,0)],[((0,0),(0,1)),((0,2),(0,3)),((2,0),(1,0)),((1,1),(1,2))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,2)],[((1,1),(0,1)),((0,2),(0,3)),((0,0),(1,0)),((2,2),(1,2))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,3),(1,4)],[((1,1),(0,1)),((0,2),(0,3)),((0,0),(1,0)),((1,3),(1,4))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,3),(2,1)],[((0,2),(0,1)),((1,3),(0,3)),((0,0),(1,0)),((1,1),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,3),(2,3)],[((1,1),(0,1)),((0,2),(0,3)),((0,0),(1,0)),((1,3),(2,3))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,0),(2,1)],[((0,0),(0,1)),((0,2),(0,3)),((2,0),(1,0)),((1,1),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,0),(3,0)],[((1,1),(0,1)),((0,2),(0,3)),((0,0),(1,0)),((2,0),(3,0))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,1),(2,2)],[((1,1),(0,1)),((0,2),(0,3)),((0,0),(1,0)),((2,2),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,1),(3,1)],[((1,1),(0,1)),((0,2),(0,3)),((0,0),(1,0)),((3,1),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(2,0),(2,2)],[((0,0),(0,1)),((0,2),(0,3)),((2,0),(1,0)),((2,2),(1,2))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(1,4),(1,5)],[((0,2),(0,1)),((1,3),(0,3)),((0,0),(1,0)),((1,5),(1,4))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(1,4),(2,0)],[((0,0),(0,1)),((0,2),(0,3)),((2,0),(1,0)),((1,3),(1,4))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(1,4),(2,4)],[((0,2),(0,1)),((1,3),(0,3)),((0,0),(1,0)),((2,4),(1,4))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(2,0),(2,1)],[((0,2),(0,1)),((1,3),(0,3)),((0,0),(1,0)),((2,0),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(2,0),(2,3)],[((0,0),(0,1)),((0,2),(0,3)),((2,0),(1,0)),((1,3),(2,3))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(2,0),(3,0)],[((0,2),(0,1)),((1,3),(0,3)),((0,0),(1,0)),((2,0),(3,0))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(2,3),(2,4)],[((0,2),(0,1)),((1,3),(0,3)),((0,0),(1,0)),((2,4),(2,3))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(2,0),(2,1),(2,2)],[((0,0),(0,1)),((0,2),(0,3)),((2,0),(1,0)),((2,2),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(2,0),(2,1),(3,1)],[((0,0),(0,1)),((0,2),(0,3)),((2,0),(1,0)),((3,1),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(1,4)],[((0,0),(0,1)),((0,2),(0,3)),((1,1),(1,2)),((1,3),(1,4))]),
([(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(2,0),(2,1)],[((0,0),(0,1)),((0,2),(0,3)),((1,1),(1,2)),((2,0),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(2,1),(2,2)],[((0,0),(0,1)),((0,2),(0,3)),((2,2),(1,2)),((1,1),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(2,1),(3,1)],[((0,0),(0,1)),((0,2),(0,3)),((1,1),(1,2)),((3,1),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(1,1),(1,3),(1,4),(2,1)],[((0,0),(0,1)),((0,2),(0,3)),((1,3),(1,4)),((1,1),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(1,1),(2,0),(2,1),(3,0)],[((0,0),(0,1)),((0,2),(0,3)),((1,1),(2,1)),((2,0),(3,0))]),
([(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(2,2),(2,3)],[((0,0),(0,1)),((0,2),(0,3)),((1,1),(2,1)),((2,2),(2,3))]),
([(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(2,2),(3,2)],[((0,0),(0,1)),((0,2),(0,3)),((1,1),(2,1)),((2,2),(3,2))]),
([(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(3,0),(3,1)],[((0,0),(0,1)),((0,2),(0,3)),((1,1),(2,1)),((3,1),(3,0))]),
([(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(3,1),(3,2)],[((0,0),(0,1)),((0,2),(0,3)),((1,1),(2,1)),((3,1),(3,2))]),
([(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(3,1),(4,1)],[((0,0),(0,1)),((0,2),(0,3)),((1,1),(2,1)),((3,1),(4,1))]),
([(0,0),(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5)],[((0,0),(0,1)),((1,3),(0,3)),((0,2),(1,2)),((1,5),(1,4))]),
([(0,0),(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,2)],[((0,0),(0,1)),((0,2),(0,3)),((2,2),(1,2)),((1,3),(1,4))]),
([(0,0),(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,4)],[((0,0),(0,1)),((1,3),(0,3)),((0,2),(1,2)),((2,4),(1,4))]),
([(0,0),(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(2,4)],[((0,0),(0,1)),((1,3),(0,3)),((0,2),(1,2)),((2,4),(2,3))]),
([(0,0),(0,1),(0,2),(0,3),(1,2),(2,2),(2,3),(2,4)],[((0,0),(0,1)),((0,2),(0,3)),((2,2),(1,2)),((2,4),(2,3))]),
([(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(1,6)],[((0,0),(0,1)),((0,2),(0,3)),((1,3),(1,4)),((1,5),(1,6))]),
([(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(2,3)],[((0,0),(0,1)),((0,2),(0,3)),((1,5),(1,4)),((1,3),(2,3))]),
([(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(2,5)],[((0,0),(0,1)),((0,2),(0,3)),((1,3),(1,4)),((1,5),(2,5))]),
([(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(2,2),(2,3)],[((0,0),(0,1)),((0,2),(0,3)),((1,3),(1,4)),((2,2),(2,3))]),
([(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(2,4)],[((0,0),(0,1)),((0,2),(0,3)),((2,4),(1,4)),((1,3),(2,3))]),
([(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(3,3)],[((0,0),(0,1)),((0,2),(0,3)),((1,3),(1,4)),((3,3),(2,3))]),
([(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(2,4),(2,5)],[((0,0),(0,1)),((0,2),(0,3)),((1,3),(1,4)),((2,4),(2,5))]),
([(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(2,4),(3,4)],[((0,0),(0,1)),((0,2),(0,3)),((1,3),(1,4)),((2,4),(3,4))]),
([(0,0),(0,1),(0,2),(0,3),(1,3),(2,3),(2,4),(2,5)],[((0,0),(0,1)),((0,2),(0,3)),((1,3),(2,3)),((2,4),(2,5))]),
([(0,0),(0,1),(0,2),(0,3),(1,3),(2,3),(2,4),(3,4)],[((0,0),(0,1)),((0,2),(0,3)),((1,3),(2,3)),((2,4),(3,4))]),
([(0,0),(0,1),(0,2),(0,3),(1,3),(2,3),(3,3),(3,4)],[((0,0),(0,1)),((0,2),(0,3)),((1,3),(2,3)),((3,3),(3,4))]),
([(0,0),(0,1),(0,2),(0,4),(0,5),(1,2),(1,3),(1,4)],[((0,0),(0,1)),((0,4),(0,5)),((0,2),(1,2)),((1,3),(1,4))]),
([(0,0),(0,1),(0,2),(0,4),(1,0),(1,2),(1,3),(1,4)],[((0,2),(0,1)),((0,0),(1,0)),((1,3),(1,2)),((0,4),(1,4))]),
([(0,0),(0,1),(0,2),(0,4),(1,2),(1,3),(1,4),(2,3)],[((0,0),(0,1)),((0,2),(1,2)),((0,4),(1,4)),((1,3),(2,3))]),
([(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,1)],[((0,2),(0,1)),((0,0),(1,0)),((1,3),(1,2)),((1,1),(2,1))]),
([(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,3)],[((1,1),(0,1)),((0,0),(1,0)),((0,2),(1,2)),((1,3),(2,3))]),
([(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1)],[((0,0),(0,1)),((2,0),(1,0)),((0,2),(1,2)),((1,1),(2,1))]),
([(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,1),(3,1)],[((1,1),(0,1)),((0,0),(1,0)),((0,2),(1,2)),((3,1),(2,1))]),
([(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,2),(2,3)],[((1,1),(0,1)),((0,0),(1,0)),((0,2),(1,2)),((2,2),(2,3))]),
([(0,0),(0,1),(0,2),(1,0),(1,1),(2,1),(2,2),(2,3)],[((0,2),(0,1)),((0,0),(1,0)),((1,1),(2,1)),((2,2),(2,3))]),
([(0,0),(0,1),(0,2),(1,0),(1,1),(2,1),(2,2),(3,2)],[((0,2),(0,1)),((0,0),(1,0)),((1,1),(2,1)),((2,2),(3,2))]),
([(0,0),(0,1),(0,2),(1,0),(1,1),(2,1),(3,0),(3,1)],[((0,2),(0,1)),((0,0),(1,0)),((1,1),(2,1)),((3,1),(3,0))]),
([(0,0),(0,1),(0,2),(1,0),(1,1),(2,1),(3,1),(3,2)],[((0,2),(0,1)),((0,0),(1,0)),((1,1),(2,1)),((3,1),(3,2))]),
([(0,0),(0,1),(0,2),(1,0),(1,1),(2,1),(3,1),(4,1)],[((0,2),(0,1)),((0,0),(1,0)),((1,1),(2,1)),((3,1),(4,1))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(1,4),(2,0)],[((0,0),(0,1)),((2,0),(1,0)),((0,2),(1,2)),((1,3),(1,4))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(1,4),(2,2)],[((0,2),(0,1)),((0,0),(1,0)),((2,2),(1,2)),((1,3),(1,4))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(1,4),(2,4)],[((0,2),(0,1)),((0,0),(1,0)),((1,3),(1,2)),((2,4),(1,4))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(2,0),(2,1)],[((0,2),(0,1)),((0,0),(1,0)),((1,3),(1,2)),((2,0),(2,1))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(2,0),(2,3)],[((0,0),(0,1)),((2,0),(1,0)),((0,2),(1,2)),((1,3),(2,3))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(2,1),(2,2)],[((0,2),(0,1)),((0,0),(1,0)),((1,3),(1,2)),((2,2),(2,1))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(2,2),(2,3)],[((0,2),(0,1)),((0,0),(1,0)),((2,2),(1,2)),((1,3),(2,3))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(2,2),(3,2)],[((0,2),(0,1)),((0,0),(1,0)),((1,3),(1,2)),((2,2),(3,2))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(2,3),(2,4)],[((0,2),(0,1)),((0,0),(1,0)),((1,3),(1,2)),((2,4),(2,3))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(2,3),(3,3)],[((0,2),(0,1)),((0,0),(1,0)),((1,3),(1,2)),((3,3),(2,3))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(2,0),(2,1),(2,2)],[((0,2),(0,1)),((0,0),(1,0)),((2,2),(1,2)),((2,0),(2,1))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(2,0),(2,2),(2,3)],[((0,0),(0,1)),((2,0),(1,0)),((0,2),(1,2)),((2,2),(2,3))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(2,2),(2,3),(2,4)],[((0,2),(0,1)),((0,0),(1,0)),((2,2),(1,2)),((2,4),(2,3))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(2,2),(2,3),(3,3)],[((0,2),(0,1)),((0,0),(1,0)),((2,2),(1,2)),((3,3),(2,3))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(2,2),(3,2),(3,3)],[((0,2),(0,1)),((0,0),(1,0)),((2,2),(1,2)),((3,3),(3,2))]),
([(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(1,4),(2,1)],[((0,0),(0,1)),((0,2),(1,2)),((1,3),(1,4)),((1,1),(2,1))]),
([(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,1),(2,3)],[((0,0),(0,1)),((0,2),(1,2)),((1,1),(2,1)),((1,3),(2,3))]),
([(0,0),(0,1),(0,2),(1,1),(1,2),(2,1),(2,2),(2,3)],[((0,0),(0,1)),((0,2),(1,2)),((1,1),(2,1)),((2,2),(2,3))]),
([(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3)],[((0,0),(0,1)),((0,2),(1,2)),((1,5),(1,4)),((1,3),(2,3))]),
([(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,5)],[((0,0),(0,1)),((0,2),(1,2)),((1,3),(1,4)),((1,5),(2,5))]),
([(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(2,1),(2,2)],[((0,0),(0,1)),((0,2),(1,2)),((1,3),(1,4)),((2,2),(2,1))]),
([(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(2,2),(2,3)],[((0,0),(0,1)),((0,2),(1,2)),((1,3),(1,4)),((2,2),(2,3))]),
([(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(2,2),(3,2)],[((0,0),(0,1)),((0,2),(1,2)),((1,3),(1,4)),((2,2),(3,2))]),
([(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4)],[((0,0),(0,1)),((0,2),(1,2)),((2,4),(1,4)),((1,3),(2,3))]),
([(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(3,3)],[((0,0),(0,1)),((0,2),(1,2)),((1,3),(1,4)),((3,3),(2,3))]),
([(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(2,4),(2,5)],[((0,0),(0,1)),((0,2),(1,2)),((1,3),(1,4)),((2,4),(2,5))]),
([(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(2,4),(3,4)],[((0,0),(0,1)),((0,2),(1,2)),((1,3),(1,4)),((2,4),(3,4))]),
([(0,0),(0,1),(0,2),(1,2),(1,3),(2,2),(2,3),(3,2)],[((0,0),(0,1)),((0,2),(1,2)),((1,3),(2,3)),((2,2),(3,2))]),
([(0,0),(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(2,5)],[((0,0),(0,1)),((0,2),(1,2)),((1,3),(2,3)),((2,4),(2,5))]),
([(0,0),(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(3,4)],[((0,0),(0,1)),((0,2),(1,2)),((1,3),(2,3)),((2,4),(3,4))]),
([(0,0),(0,1),(0,2),(1,2),(1,3),(2,3),(3,3),(3,4)],[((0,0),(0,1)),((0,2),(1,2)),((1,3),(2,3)),((3,3),(3,4))]),
([(0,0),(0,1),(0,2),(1,2),(2,1),(2,2),(2,3),(3,1)],[((0,0),(0,1)),((0,2),(1,2)),((3,1),(2,1)),((2,2),(2,3))]),
([(0,0),(0,1),(0,2),(1,2),(2,1),(2,2),(2,3),(3,3)],[((0,0),(0,1)),((0,2),(1,2)),((2,2),(2,1)),((3,3),(2,3))]),
([(0,0),(0,1),(0,2),(1,2),(2,1),(2,2),(3,2),(3,3)],[((0,0),(0,1)),((0,2),(1,2)),((2,2),(2,1)),((3,3),(3,2))]),
([(0,0),(0,1),(0,2),(1,2),(2,2),(2,3),(2,4),(3,2)],[((0,0),(0,1)),((0,2),(1,2)),((2,4),(2,3)),((2,2),(3,2))]),
([(0,0),(0,1),(0,2),(1,2),(2,2),(2,3),(2,4),(3,4)],[((0,0),(0,1)),((0,2),(1,2)),((2,2),(2,3)),((2,4),(3,4))]),
([(0,0),(0,1),(0,2),(1,2),(2,2),(2,3),(3,1),(3,2)],[((0,0),(0,1)),((0,2),(1,2)),((2,2),(2,3)),((3,1),(3,2))]),
([(0,0),(0,1),(0,2),(1,2),(2,2),(2,3),(3,2),(3,3)],[((0,0),(0,1)),((0,2),(1,2)),((3,3),(2,3)),((2,2),(3,2))]),
([(0,0),(0,1),(0,2),(1,2),(2,2),(2,3),(3,2),(4,2)],[((0,0),(0,1)),((0,2),(1,2)),((2,2),(2,3)),((4,2),(3,2))]),
([(0,0),(0,1),(0,2),(1,2),(2,2),(2,3),(3,3),(3,4)],[((0,0),(0,1)),((0,2),(1,2)),((2,2),(2,3)),((3,3),(3,4))]),
([(0,0),(0,1),(0,2),(1,2),(2,2),(3,2),(3,3),(3,4)],[((0,0),(0,1)),((0,2),(1,2)),((2,2),(3,2)),((3,3),(3,4))]),
([(0,0),(0,1),(0,2),(1,2),(2,2),(3,2),(3,3),(4,3)],[((0,0),(0,1)),((0,2),(1,2)),((2,2),(3,2)),((3,3),(4,3))]),
([(0,0),(0,1),(0,2),(1,2),(2,2),(3,2),(4,2),(4,3)],[((0,0),(0,1)),((0,2),(1,2)),((2,2),(3,2)),((4,2),(4,3))]),
([(0,0),(0,1),(0,3),(0,4),(1,1),(1,2),(1,3),(2,1)],[((0,0),(0,1)),((0,4),(0,3)),((1,3),(1,2)),((1,1),(2,1))]),
([(0,0),(0,1),(0,3),(1,0),(1,1),(1,2),(1,3),(2,2)],[((1,1),(0,1)),((1,3),(0,3)),((0,0),(1,0)),((2,2),(1,2))]),
([(0,0),(0,1),(0,3),(1,1),(1,2),(1,3),(1,4),(2,4)],[((0,0),(0,1)),((1,3),(0,3)),((1,1),(1,2)),((2,4),(1,4))]),
([(0,0),(0,1),(0,3),(1,1),(1,2),(1,3),(2,0),(2,1)],[((0,0),(0,1)),((1,3),(0,3)),((1,1),(1,2)),((2,0),(2,1))]),
([(0,0),(0,1),(0,3),(1,1),(1,2),(1,3),(2,1),(2,2)],[((0,0),(0,1)),((1,3),(0,3)),((2,2),(1,2)),((1,1),(2,1))]),
([(0,0),(0,1),(0,3),(1,1),(1,2),(1,3),(2,1),(3,1)],[((0,0),(0,1)),((1,3),(0,3)),((1,1),(1,2)),((3,1),(2,1))]),
([(0,0),(0,1),(0,3),(1,1),(1,2),(1,3),(2,2),(3,2)],[((0,0),(0,1)),((1,3),(0,3)),((1,1),(1,2)),((2,2),(3,2))]),
([(0,0),(0,1),(0,3),(1,1),(1,2),(1,3),(2,3),(2,4)],[((0,0),(0,1)),((1,3),(0,3)),((1,1),(1,2)),((2,4),(2,3))]),
([(0,0),(0,1),(0,4),(0,5),(1,1),(1,2),(1,3),(1,4)],[((0,0),(0,1)),((0,4),(0,5)),((1,1),(1,2)),((1,3),(1,4))]),
([(0,0),(0,1),(0,4),(1,1),(1,2),(1,3),(1,4),(2,1)],[((0,0),(0,1)),((1,3),(1,2)),((0,4),(1,4)),((1,1),(2,1))]),
([(0,0),(0,1),(0,4),(1,1),(1,2),(1,3),(1,4),(2,3)],[((0,0),(0,1)),((1,1),(1,2)),((0,4),(1,4)),((1,3),(2,3))]),
([(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,2)],[((1,1),(0,1)),((0,0),(1,0)),((2,2),(1,2)),((1,3),(1,4))]),
([(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,4)],[((1,1),(0,1)),((0,0),(1,0)),((1,3),(1,2)),((2,4),(1,4))]),
([(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2)],[((1,1),(0,1)),((0,0),(1,0)),((1,3),(1,2)),((2,2),(2,1))]),
([(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,1),(3,1)],[((1,1),(0,1)),((0,0),(1,0)),((1,3),(1,2)),((3,1),(2,1))]),
([(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,2),(2,3)],[((1,1),(0,1)),((0,0),(1,0)),((2,2),(1,2)),((1,3),(2,3))]),
([(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,2),(3,2)],[((1,1),(0,1)),((0,0),(1,0)),((1,3),(1,2)),((2,2),(3,2))]),
([(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,3),(2,4)],[((1,1),(0,1)),((0,0),(1,0)),((1,3),(1,2)),((2,4),(2,3))]),
([(0,0),(0,1),(1,0),(1,1),(1,2),(2,2),(2,3),(3,3)],[((1,1),(0,1)),((0,0),(1,0)),((2,2),(1,2)),((3,3),(2,3))]),
([(0,0),(0,1),(1,0),(1,1),(1,2),(2,2),(3,2),(3,3)],[((1,1),(0,1)),((0,0),(1,0)),((2,2),(1,2)),((3,3),(3,2))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(1,5),(2,1)],[((0,0),(0,1)),((1,3),(1,2)),((1,5),(1,4)),((1,1),(2,1))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(1,5),(2,3)],[((0,0),(0,1)),((1,1),(1,2)),((1,5),(1,4)),((1,3),(2,3))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(1,5),(2,5)],[((0,0),(0,1)),((1,1),(1,2)),((1,3),(1,4)),((1,5),(2,5))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1)],[((0,0),(0,1)),((1,1),(1,2)),((1,3),(1,4)),((2,0),(2,1))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,1),(2,2)],[((0,0),(0,1)),((2,2),(1,2)),((1,3),(1,4)),((1,1),(2,1))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,1),(2,4)],[((0,0),(0,1)),((1,3),(1,2)),((2,4),(1,4)),((1,1),(2,1))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,1),(3,1)],[((0,0),(0,1)),((1,1),(1,2)),((1,3),(1,4)),((3,1),(2,1))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,2),(2,3)],[((0,0),(0,1)),((1,1),(1,2)),((1,3),(1,4)),((2,2),(2,3))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,2),(3,2)],[((0,0),(0,1)),((1,1),(1,2)),((1,3),(1,4)),((2,2),(3,2))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,3),(3,3)],[((0,0),(0,1)),((1,1),(1,2)),((1,3),(1,4)),((3,3),(2,3))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,4),(2,5)],[((0,0),(0,1)),((1,1),(1,2)),((1,3),(1,4)),((2,4),(2,5))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(2,2),(3,2)],[((0,0),(0,1)),((1,3),(1,2)),((1,1),(2,1)),((2,2),(3,2))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(2,3),(3,1)],[((0,0),(0,1)),((1,1),(1,2)),((3,1),(2,1)),((1,3),(2,3))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(3,0),(3,1)],[((0,0),(0,1)),((1,3),(1,2)),((1,1),(2,1)),((3,1),(3,0))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(3,1),(3,2)],[((0,0),(0,1)),((1,3),(1,2)),((1,1),(2,1)),((3,1),(3,2))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(3,1),(4,1)],[((0,0),(0,1)),((1,3),(1,2)),((1,1),(2,1)),((3,1),(4,1))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(2,2),(2,3),(3,2)],[((0,0),(0,1)),((1,1),(1,2)),((1,3),(2,3)),((2,2),(3,2))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(2,3),(2,4),(3,4)],[((0,0),(0,1)),((1,1),(1,2)),((1,3),(2,3)),((2,4),(3,4))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(2,3),(3,3),(3,4)],[((0,0),(0,1)),((1,1),(1,2)),((1,3),(2,3)),((3,3),(3,4))]),
([(0,0),(0,1),(1,1),(1,2),(2,0),(2,1),(3,1),(3,2)],[((0,0),(0,1)),((1,1),(1,2)),((2,0),(2,1)),((3,1),(3,2))]),
([(0,0),(0,1),(1,1),(1,2),(2,0),(2,1),(3,1),(4,1)],[((0,0),(0,1)),((1,1),(1,2)),((2,0),(2,1)),((3,1),(4,1))]),
([(0,0),(0,1),(1,1),(1,2),(2,1),(2,2),(2,3),(3,1)],[((0,0),(0,1)),((1,1),(1,2)),((3,1),(2,1)),((2,2),(2,3))]),
([(0,0),(0,1),(1,1),(1,2),(2,1),(2,2),(2,3),(3,3)],[((0,0),(0,1)),((2,2),(1,2)),((1,1),(2,1)),((3,3),(2,3))]),
([(0,0),(0,1),(1,1),(1,2),(2,1),(2,2),(3,0),(3,1)],[((0,0),(0,1)),((2,2),(1,2)),((1,1),(2,1)),((3,1),(3,0))]),
([(0,0),(0,1),(1,1),(1,2),(2,1),(2,2),(3,1),(4,1)],[((0,0),(0,1)),((2,2),(1,2)),((1,1),(2,1)),((3,1),(4,1))]),
([(0,0),(0,1),(1,1),(1,2),(2,1),(2,2),(3,2),(3,3)],[((0,0),(0,1)),((2,2),(1,2)),((1,1),(2,1)),((3,3),(3,2))]),
([(0,0),(0,1),(1,1),(1,2),(2,1),(3,1),(4,0),(4,1)],[((0,0),(0,1)),((1,1),(1,2)),((3,1),(2,1)),((4,0),(4,1))]),
([(0,0),(0,1),(1,1),(1,2),(2,1),(3,1),(4,1),(4,2)],[((0,0),(0,1)),((1,1),(1,2)),((3,1),(2,1)),((4,2),(4,1))]),
([(0,0),(0,1),(1,1),(1,2),(2,1),(3,1),(4,1),(5,1)],[((0,0),(0,1)),((1,1),(1,2)),((3,1),(2,1)),((5,1),(4,1))]),
([(0,0),(0,1),(1,1),(1,2),(2,2),(2,3),(2,4),(3,2)],[((0,0),(0,1)),((1,1),(1,2)),((2,4),(2,3)),((2,2),(3,2))]),
([(0,0),(0,1),(1,1),(1,2),(2,2),(2,3),(2,4),(3,4)],[((0,0),(0,1)),((1,1),(1,2)),((2,2),(2,3)),((2,4),(3,4))]),
([(0,0),(0,1),(1,1),(1,2),(2,2),(2,3),(3,1),(3,2)],[((0,0),(0,1)),((1,1),(1,2)),((2,2),(2,3)),((3,1),(3,2))]),
([(0,0),(0,1),(1,1),(1,2),(2,2),(2,3),(3,2),(4,2)],[((0,0),(0,1)),((1,1),(1,2)),((2,2),(2,3)),((4,2),(3,2))]),
([(0,0),(0,1),(1,1),(1,2),(2,2),(2,3),(3,3),(3,4)],[((0,0),(0,1)),((1,1),(1,2)),((2,2),(2,3)),((3,3),(3,4))]),
([(0,0),(0,1),(1,1),(1,2),(2,2),(3,1),(3,2),(4,1)],[((0,0),(0,1)),((1,1),(1,2)),((2,2),(3,2)),((3,1),(4,1))]),
([(0,0),(0,1),(1,1),(1,2),(2,2),(3,2),(4,2),(4,3)],[((0,0),(0,1)),((1,1),(1,2)),((2,2),(3,2)),((4,2),(4,3))]),
([(0,0),(0,1),(1,1),(1,3),(1,4),(2,1),(2,2),(2,3)],[((0,0),(0,1)),((1,3),(1,4)),((1,1),(2,1)),((2,2),(2,3))]),
([(0,0),(0,1),(1,1),(1,3),(2,1),(2,2),(2,3),(3,2)],[((0,0),(0,1)),((1,1),(2,1)),((1,3),(2,3)),((2,2),(3,2))]),
([(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(2,4),(3,2)],[((0,0),(0,1)),((1,1),(2,1)),((2,4),(2,3)),((2,2),(3,2))]),
([(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(2,4),(3,4)],[((0,0),(0,1)),((1,1),(2,1)),((2,2),(2,3)),((2,4),(3,4))]),
([(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(3,1),(3,2)],[((0,0),(0,1)),((1,1),(2,1)),((2,2),(2,3)),((3,1),(3,2))]),
([(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(3,1),(4,1)],[((0,0),(0,1)),((1,1),(2,1)),((2,2),(2,3)),((3,1),(4,1))]),
([(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(3,2),(4,2)],[((0,0),(0,1)),((1,1),(2,1)),((2,2),(2,3)),((4,2),(3,2))]),
([(0,0),(0,1),(1,1),(2,1),(2,2),(3,1),(3,2),(4,1)],[((0,0),(0,1)),((1,1),(2,1)),((2,2),(3,2)),((3,1),(4,1))]),
([(0,0),(0,1),(1,1),(2,1),(2,2),(3,2),(4,2),(4,3)],[((0,0),(0,1)),((1,1),(2,1)),((2,2),(3,2)),((4,2),(4,3))]),
([(0,0),(0,1),(1,1),(2,1),(3,1),(3,2),(3,3),(4,1)],[((0,0),(0,1)),((1,1),(2,1)),((3,3),(3,2)),((3,1),(4,1))]),
([(0,0),(0,1),(1,1),(2,1),(3,1),(3,2),(4,1),(5,1)],[((0,0),(0,1)),((1,1),(2,1)),((3,1),(3,2)),((5,1),(4,1))]),
([(0,0),(0,1),(1,1),(2,1),(3,1),(4,1),(5,1),(5,2)],[((0,0),(0,1)),((1,1),(2,1)),((3,1),(4,1)),((5,1),(5,2))]),
([(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(1,4),(2,2)],[((0,2),(0,1)),((1,1),(1,0)),((2,2),(1,2)),((1,3),(1,4))]),
([(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2)],[((0,2),(0,1)),((1,1),(1,0)),((1,3),(1,2)),((2,2),(2,1))]),
([(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,1),(3,1)],[((0,2),(0,1)),((1,1),(1,0)),((1,3),(1,2)),((3,1),(2,1))]),
([(0,1),(0,2),(1,0),(1,1),(2,1),(2,2),(2,3),(3,1)],[((0,2),(0,1)),((1,1),(1,0)),((3,1),(2,1)),((2,2),(2,3))]),
([(0,1),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(3,2)],[((1,1),(0,1)),((1,3),(1,2)),((2,0),(2,1)),((2,2),(3,2))]),
([(0,1),(1,1),(1,2),(1,3),(2,0),(2,1),(3,1),(4,1)],[((1,1),(0,1)),((1,3),(1,2)),((2,0),(2,1)),((3,1),(4,1))]),
([(0,1),(1,1),(2,0),(2,1),(2,2),(2,3),(3,1),(4,1)],[((1,1),(0,1)),((2,0),(2,1)),((2,2),(2,3)),((3,1),(4,1))]),
([(0,1),(1,1),(2,0),(2,1),(2,2),(2,3),(3,2),(4,2)],[((1,1),(0,1)),((2,0),(2,1)),((2,2),(2,3)),((4,2),(3,2))]),
([(0,1),(1,1),(2,0),(2,1),(3,1),(3,2),(4,1),(5,1)],[((1,1),(0,1)),((2,0),(2,1)),((3,1),(3,2)),((5,1),(4,1))])]

private def octT4Certs : List (List Cell × List (Turn × Cell)) := [

([(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,1),(1,4)],[(t0,(0,0)),(t0,(0,3))]),
([(0,0),(0,1),(0,2),(0,3),(1,1),(1,3),(1,4),(2,3)],[(t0,(0,0)),(t4,(0,3))]),
([(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(1,4),(2,3)],[(t0,(0,0)),(t0,(1,2))]),
([(0,0),(0,1),(0,2),(1,1),(1,2),(2,2),(2,3),(3,2)],[(t0,(0,0)),(t4,(1,2))]),
([(0,0),(0,1),(0,2),(1,1),(2,0),(2,1),(2,2),(3,1)],[(t0,(0,0)),(t0,(2,0))]),
([(0,0),(0,1),(0,2),(1,1),(2,1),(2,2),(2,3),(3,2)],[(t0,(0,0)),(t0,(2,1))]),
([(0,0),(0,1),(0,2),(1,1),(2,1),(3,0),(3,1),(3,2)],[(t0,(0,0)),(t2,(3,0))]),
([(0,0),(0,1),(0,2),(1,1),(2,1),(3,0),(3,1),(4,1)],[(t0,(0,0)),(t5,(2,1))]),
([(0,1),(0,3),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1)],[(t2,(1,2)),(t5,(0,1))]),
([(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,4)],[(t0,(1,3)),(t2,(1,0))]),
([(0,1),(1,0),(1,1),(1,2),(1,3),(2,3),(2,4),(3,3)],[(t2,(1,0)),(t4,(1,3))]),
([(0,1),(1,0),(1,1),(1,2),(2,1),(2,2),(2,3),(3,2)],[(t0,(2,1)),(t2,(1,0))]),
([(0,1),(1,0),(1,1),(1,2),(2,2),(2,3),(2,4),(3,3)],[(t0,(2,2)),(t2,(1,0))])]

structure FactorRow where
  shape : List Cell
  mass : ℕ
  mask : ℕ

private def primeRows_0 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,1)],225606,0x108000000001000000000000000000000000800000000000000000000000000000200000200000000000004000000000000000000000000002000000000000100000000000000000200004000000000000000000000000002000000000000000000000000000000000000000000000000008000000040000000000000000000040000000000001000000000000000000000000000000000000000000010000000000000000000000080000008000000000000000000000000000000000000000000020000080000000000200004010800000004000000000000000000000004000008000000000000000000000000000000040000000000000001000000000000200000000000000000000000000000800008000000000000000000000000000040000000000000000000000000000000000000004000000000000400000000000000000000000000080000000102000000000000000000000004000000000000000000000000000008000000000000000000800000400000000000000000000000000100000000000000000000000000001000000000000000000000100000000000000000000000000000004000000000000000001000000000000000000004000000040000000000000000000000000000200000000040000000400000000000000000000000000000000000000000000000000000800000000000000000008040000000000200000001010000000000000000000100000880000100000000000000020004000000000200000800000008002000000000000000000000000000000000100100001400000000000000000004000000000000008000000020000000000040000002000100000000000000000000000000000000000000082000000000000008000000000000000020000000000000000000010000000000000000000000000000000000000000020000000400000000000000001000000000000040000002000000000000400100040000010000000000000008000000000000000000080000040000000000000000000000000000000400000004000000000000000000000000000000000000000010000000000000000001008000000000000008000100000000000000000000400000000000000000000000000000000000000000000000000000000080000000000000000000080000000000000000800000000010002000000000000000000a0000000000000000000000000000000000000000000000000000000400000000000000000000000000000004000100000000000000000400000000000000028000000000000000000000000000000000000000000000000008000000200000000000000000000000001000010000040000020000400000000800040000000000000000000200000⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,3)],231504,0x8000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000080000020000000000000000000000000010000000000000000000000000000200000000000400000000000000000000000000000000000000004000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000400000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000004000000000000000000000000020000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000001000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000100000000000000000000000000120000000040000001000020000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000200000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,2)],238514,0x20000000000000022000000000100000000000010000000000002000000000000000000000000000000008000000000000000000000004000000000040000000000000000001000000000000000000000000040000000200000000000040000000808000000000000080000000000000020040000008020000000000000000020000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000080000000000100000000000000000000000000000000000000800000000000000000000000000000000000000000000000000002200000000000000000000000000000000000000040000000000000000004000001000000040000000000008000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000080000800000002000000000000000000000020000000000400000000040000002000100040100000000000000100000000000800000000000000000000000000000000100000080000000000000000000000000000000000000000000100000040010000000000008000000000000000000040000000000000000000000000080000000000000000000004000000000080000000000000000000000000000000000000040800000000000000000001000004000000000004000000000000000000000000000000000000000000010000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000a0800000000400000000000000000000000000000000000002200000100400000000000000000040400100000000020000004000000000000000010000000000000000000000000000004000000000000000000000000044200000000000000000000000000000000000000000000004000800120008000000000000008000000100000000002000000000000000000000000000080000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00800000000000000000000020000000000000000000000400000000010000000000000000000000000010000800000000000000000002000001000001000000000000000000000000800000000000000000000000000200000000000000000000000000000000000400000000000000000000000000000000000000000a0000000800000000000000008000000000000400000000000000000008001000000000002000000000000000040820000000000000410000002000⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,4)],229788,0x1000000000000800002000000a00000000000000000000000000000000000000000000001000000001000000000000000000080000008000000000100000000040000000000000000100080000000000000010000000000000000000000000000000000000000100040000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000001000000000000000004020020080020000000000000000000000000000000004000000200000000000000000000000000000000000000000000000000000000000000000000000400000410000008000000000000000000000000040000001000000000000000000000000080000000000400000000000000000000200004000000000000000000000000000000001000000000004000000041000000000000000000000010004000000000000000000002400000010000000000000200000000000000000000000000000001000400000000000000000200100000002000002100000200000000000000000000000000000000000000000000000008000000000000000000000000000000100000000000000000080000000000000400000000000400080000400000008082000000000000000000000000000000000000000008000000002000000000000000000000000000000000000000000000080000000000000400000001000280000010000000000000000010000000000000001100020000080000000000020000400000000000000001000000000400000001000000000000800100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000020000000000000100000200000080000000000000000000000000000000000000000000000000001000000000010000000000000000010000000000000000000000000000000020000000000000000000400000000000000000000000000140000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200004000000080000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000200000000000000000000000000011000000000000000080000000000000000000000000000000000000000000000000000100000000200000000000040800000000000000000000000008000004000000000000000000000040000000000010000000000000800200000000000000004000000000000000000000000000000000000000000000000000000000000000000000⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,1),(1,3)],224212,0x4000000000000000000000000000000080000000100000000000000000040000000000200808000040000000000000000080800800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000800000000010000000000000000000000000000100000000080000000000080000000000000000000004000000000000000000000000000000000000000000000002000000008000000000000000000004000000000000100000000000000000020000008000000000002000000000000000000000000000000000000408000800000000000000080000000000000000002008000000000000000000000010000000400000000000000000000000020000000000000000000000000400400004200000000000040200008000000000000000000000000000000000000000000000000000000008000000000000000000800000800000800000000000004000000000000000000100000000000040000800000001100000000000000000000000000000000000000000200000000000000000800000000000000000000000000000000000000000000000000000000800102000080000000000000000000000002000000004000000000000000000080000000000000000000000000000002000000000000800000000000000000080000000000000000000020000000000000200000000000000000000000000000000000000000000000000000000000000000000000010800000001000000000000000000000100000000000000000000008000080200000000000000000000000000000000000002000000000000000000000000000000000008000000000000400000008000008000000000001000000000000000000000000000000000000000100000000010000000000000010002000000000000000000100000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000400000000000000000000000000000000200200000000000000000000000000008000000000000000000000000000000000040000000000020000000000000000000000000040000000000000000100000000008000000000000000000000000000000020000000000000000000000000000020000000000000000000000000000040000000000000000000100000000000000040000000004000000000000000400000000000002000000000000000002002000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000008000400000000020000000000000000400000000000000000000000008000000000000000000000000000000⟩]

private def primeRows_1 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,3)],229186,0x1020000008000000000000000100000001000000000000000000400000000200000000000000000080000000000000000000000000000000000000000000000000100008100400000000000000000010400000000000800000000000000000000000000000020000000000004000000000000000000000000000000000000000000040000000000100000000004000000000000000000000000000000000000000000008000000000000000000000000000000004000000000020200000000000000000000000000000000008000001000000000002000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000010010000010000000000000000100000000000000000000000400080000004040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000800000000000000000000000000000000000000000000000000200000000000000400000000000000000000000000000000080000000000000000000000000000000a00000100000000000000000000000000002002000000000010000020000000000000000000000000000000000000000000000000000000000000000008000400000000000000200000000000000000000000000000000000000020000000000000000000000000800000000000000000000000000000000010000000000002000000400002000080000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000080000000000000000000000000000000000000000000040000000004000000000000000000480000000000400000008000000000000000000200000000000000000000000000000000000000000000000000080000000000000000004000008020000000000000000100000000000000000000000000000000000000000000000000000000008000000000000400000008000200000000000004000000000000008000000000001000040000000000000000000001000000000000020000000000000000000000000000000000000008000000000000000000000020000000000000000000000000080000000000000004008200000004000000000000000000020000000000000000000000000000000000000000000000000800000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008040000000000000020000000000000000020000000080000000000000000040000000000000000000000000000000000200400000000000000⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(2,0)],243398,0x10000000000000048400000000000000010800000000000000000000000000000000000000000000000000000000000008000000000000000002000000000000100000000000000800000000000000000000000000000000000000000000000000000000000008000000000000000000000004000000000000000000000000000000000000000000000000000000080400000020000000000000000000000000000000000000000080000000000000000000000000000000020000020000000000000010100000010000000000100000010000080000000000000000000000000000000000000000010800080000000002000000000000000000000000000000000000000000000000000000080000000040000000000000000000000000000000000000000000400000000000000000000000020000000000000004000000000000000000400000000000020000080000000000000000000000000000000000000000000000010000000000000000000000000000000080000000440000002000000000400001000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000200000000000010000000004000000000000000000000000000008000800800000000008000000000000000000000000008008000000000000000000004120000000000000000000000000000000000000000100000000000000010020000000000000000000000000000000000000000000000000000000000000004000000000000000000002008000000000000000000000000000000000000000000000020000010000000020400000000000000000000000000000000000000000000200000000000080000000000000000200000000100000000000000000000000008000012000040000000000000000000000000000000000000000000004000000000200000000000020000020000000008000000000000000000000000001000080000000000000000004000000000020010008000000000000000400000000000200000000001000000000000000000000000000000000000000000000000000040000000000000000000000000000000007000000040000000000002000000000000000000000000000000000000000000000000000020004100000008000008000008000000000000000000000000000000000000200000000000000000000000010000000000020000008000000000000000000000000000000000080000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000008000000000000000000000000000100000000000000000000000000000000000⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,2),(1,4)],234458,0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000001000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002080000000000000000000000000000000000400000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000800000000000000000080000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000480000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000002000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000040000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000400000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000001000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,3),(2,0)],247932,0x100000000000000000000000000000002000000000000000000000000000000000000000008000000000000000000000000100000000000000000000000000000000000400000000800000000000000000000000000000000000002000000000000000000000000000000000000000000000000004001000004000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400c000002000800000000001000000020000000000000000000000000000000000000000000400000000000000010002400000080000000200000000000000000000004000000000000000000000004000800000000000000000000000000010000200000000000000000001080000000000000000000000000000400000200000000000000000000000000000000800000300800000000000080000002000000000000000002000000000002000000000000000000000000000000000000000000000000000000000000000000040008000000040000000000c00000000000000400000400000400000000000080000000000000000000000000000000000000001000000000000000000000000000000002000000000000000000000010100000000000000000000000000000000000000000000000400000000000000000010000000000000002000000000000000000000010000000000008000000000000000000000000000200000000000020000200000000000000040000000000100004000004200008000000000000000000000000000000480000000000000000000000000000000040000000000000000000000000000000000000000000040000000000000000000000080000000010000004000000000000008000000000000100000000000000000000040000000040000000004080000000000000800000000000000008800000000000000000000000000000000000000000000000010000000000000000000000000000000000000000800000000800000000000000080000000000000000000000000000000000000000000000000000840000000000000000000000000100001000000000000000000000000000000000000400080000000000000200000000040000000000000000000000000800000200000010000000000000000000000000000004000000000000000000000000000000000000000010800020000000200000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000040000000000000000000000020010080000000000000000040000000000000000000000020000000000000000000000000000000000000000000000000⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,2),(1,3)],234220,0x20000000000000000000000000000000000000000000008000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000400000000001000000000000000000000000008000000004000000040000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000001000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800001000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000001000000000000000000400020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400004000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩]

private def primeRows_2 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,2),(2,2)],246952,0x40000000000008000000000000000000000000000000000001000000000000000000000000000004001000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000200000020000000000000010000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000008000a000000000000000000000000000000000000100000000000000000000000000000442000000000000000000000000000000000000000000080000000000000400000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000004000000000000800200100000000000000000000000000000000000800000000008000000000000000000000000000000000000000080000000000000000000000000000000000000000000040000000000100000000002000000000000000000000000000080000000000000000000000000000002000000000000000010000000000000000000000200000000000000800000000000000000000004000000000001003000000000000000000000002000000000000002004000000000000000000000000100000400000000000000000000000000000000000000000004002000000000000000010080000000000000000000000020000000000000000040000000000000100000000000010000000000000000000000000000000000000000000000000000000420000000000000000000000000020000420200000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000400000000080040000000000008000104000000000000000000000000000100000400000020000000000000000000001000000000000000000000000000000000000000010000000000000001000000000000000000000000000100000001000040000010000000000080000000000000000000000010000000000000000008000004000008008000000000000404000000000000000000000000000000000008000000000000000000000000000000000000000000022000001000000000000000000000000000000000000000000000000000000000000000000000000004200000000000000000020000000000000000080000000000000000000000000000000001010000003000⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,3),(2,1)],256532,0x200400000000000000000000000002000000000000000000000000400000000000000000000000020000000000000000000002000000000100000000000080000000000000000000000000000000000404000000020000000002000000000000000000000000000000004000000002000000800000000000000200400020000000000000000000000000008004000000000000000000000000000000000000000000000000000000000000200020008000002000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000002000000000000000000000000000008000000000000000000080000000000000080000000000000000000000000000000100400000000000000000002000000000020200000000000000000000000000000000000000000000000080000000000000000000000000010000000400000000000000000000000000000040000000000000000100000000000000014000000008008000000008000000000000000000000000000000000020000000800000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000200000000000000000100000000000000000000000000000200000000000000000000000001000000000000004000000000000010000000000000008200000000000000000000000000000000010000004000000000000000000000000000000000000000000000000080000000000000000000000000000000200000000000000000000000000000000000400000000000000000000200000000000000000000000004000000000000000000000000000100000000100000000000000000040200000000800000000000000000000000010000000000000000000000800000400000020000000000000000000000000000000000000000100000100000000000200000000000000000000000000002000400000000000000000000000000000000000440000200000020000000000000000400000000000000040000000000000000000000000000000000000000000000000000000000004000800000000000000000000000000000008000080000000000000000800000000000000000000000002000000000000000000000000040000000000000000000000000000000000000800200001000000001000000000020000000010000000000010000000001020000000000000000000000000000000000000000000000000010000000000000000000000000000000400000000000000000000000800000000000000000000000400000010001000000000000⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,4),(1,5)],239170,0x300000000000000000000000000000000000000000000000000002000000000000000000000000000400000000000000000000000000000000000000000000010000000000010000080040000000400000000000000000000000040000000000000000000000000000100000000000000000000000000000900000000800000800000000000002000000201000000000000000000040000000000020000000000000000000000010000000000002000000420400040000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000800020000a000000800005000000000000000000000000000000000008000000000000000000000080000000000000000000000000000000400000000000000000000000000000000000000000000000020000000020000000000000000000000000000000000000000000400000000000000000000000040000000000000008002000000000000000000000000000000000000800000000000400800000000000000000000004000100000000000008000000000000100000000000000000000000000002000000000000000000000000000000000400000020000000000000020000000000000000000000000000000000000000000000020000020020000000000000000000000000000000000000000000000000000000000000000002000000000000000010000000000000000000008000000000000000002008000000000000000000000000800000000000000000000100000000000100001000000000000000000000000100000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000400000000040000200000000000000000000000004000000100000000000000000000000000000000000400000000000000000000000000000000000000000010000000000000000000000020008000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000004000200004008000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000020000000000000000000000000000080000006000000800000100000000000000000000014000000000000000000000000000000000000000000000000000000040000000000000400200000000000400000000000000000000000000100000000000000000100000000000000000000000000000000000000000000000082000000000000000000000080000000000000000000010200000806000000800000000⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(2,0),(2,1)],260238,0x40000000000000000100000000000000000000000000000000000200000000000000000000040000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000040000000000000000400000000000000080000804000000000000000000000000000800000000001000000000000000000000000000000000000000000000000000000000000000000100000000000002000000000000000000000001000000000000800000000000080000000000000000000000000000000000800000100000100000000000000000000000000000000000000000200000001000000000000000000040000000000000000000008000000000000040000020000000000000000000000008000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000010000000000000008000000000000000000000000001000000000000000000004000000200000000000000000002000000000002001000000000000000000000000000800000000000008000000000000000406010100008000040000000002010000000000100000000000010000008000000000000000000000000000080000000000000000000000000000000000000000000000040401000010000000040000040000000800000000c000000000000000048000000000400000000000000000000000000000000000000000000000000000004000000001000000000410000000000000000000000000002000000000000000000000000000010040000000000000000000000000000000000000000000000000001000000000200000000020000000000000000000000000000000000000000000000000000000000000000000000000100000000080000000000000000000004000800100000000000000000040000000004000000000000000000000000040010000000000000000001000000000000000000000000000000000000800000000000000000000000000040000000000000000000000000000000000000000000000010000020000000000000000020000000000000000000000000000002000000000000000000020000000000000000000100000012000100000000000000000000000000008000000000080800000000000000000800000000000000040000100000010000000000000000002400000000000000000000000000000000020000100000000800008000000000020000000000000000000000000200000000000000000000000000000000000000000000800000000000000020000000000000000000002000000000000000000000000000040000040000000000000010000000000000000010000000000020000000000000⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(2,1),(2,2)],264856,0x2000100000000000000400000000100000000000000040000000008000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000008100000000000000040000200000000000000000200000000000000000000000000000000000000000000800000001000000010000000000000000000000000000000000000008000002000000002000000000000000000000000001000000000000000000200000800000800000000000000000000200000000000001000000002001002000000000002000000000000000100000000000000000000000000000000000000000002000000000000000000000000000000000000100000000006000000001020800000000800000000008000000000000000000000000000000000000000000000000000000000100000000000000100008000000000000000000000800000000000000000000000000000000000000010000000020000100000000000000000000000000000002000200020000000000000000000000000000000000000000000000800000000000000000000080500000000000000000000040000000000000020000000000000100000000000000000000000000080005000000000000000000000000000000000000080000000000000000000000000000000004000000000000000000000100000140000000000000000000080001000000000000000000000010000000000000000000000000000000000000000000000401200000200000000000000000000000090000000000000200000000000000080000000000000000000000000000000000000000100000000000000200000000000000000200000000000800000000000000000100000000800000000000000000000800000010080000000000000000000000000000000001000000000000000000000240000000800010000000000000000800000000020000000000000000008000000000000000000000000000000000000040000000000000000040000000000000000200000010000000000000000008000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000080000000000010000000000000000000000000010000000000000000000008000000002000800000000000000000000000000000000000000000001800000008020000000000000000000000000000400001000000000000000000000020000000000000000020000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000⟩]

private def primeRows_3 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(2,1),(3,1)],263142,0x20000000000000000000000000000000000008000000000000000000000000000000000000004000020000000000000000000000000000000000000000001000001000001000000000000004000000002000000000000000000000000000000000008000004000002000000004002000000000080000000000000000000000000000000000000000000000002000000000000000000000000000000000020400000000000000020000000008000000000004008000000000000000040200000000000000000000002000001000000000000000200000000000008000002200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000800000080000000000000000000000000800000000002008020240000000020000000000000000104000100000000040000000000000000000200002000000060000020000000000000004000000000000000000000000000000000000000000000000000008800000000080000000000000000420000800000000000800000000020000000040808000000000000000000200000000000000000000001000000000000000000000000000000000000000000000000000000000080000000000000010000000000000000200000800000000000020000400000000000000004000000000000000000000000000000000000000000000000000000010000000000000000000800010000000000000000000000000000000080000000400000000008004000000000000000000000002000000000000000008000000002002000000001000000000000000000001800800000000000000008000000020002000000000000000000000000000000000000000000000000000000000000000000020000100000000000000001000040000000000000000000000000000000000000000000140000000000000000000000000000000000000000800020000000000000000200000000180000000000000008000000000000000000000000000000000000000001000000400000000000000000000000000000000000000000000000000002002000000000004040000000000000000000000000000000000000000000000000000000000000002000000000000000002002410000000000000000000000000000000000000000000000000080000000000000000800000000000000000000000400000000000000000000000000000000002000010000000000000000000000008000000000400000000002000000001000000000200000000080000000000000000000000008000000000000100000000000000000000000000000000000000000000800001000000000000000000000000000000010000000000000000⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(1,5)],244426,0x40000040000000000400000000000000000000000000000000100200000040000000000000000000800000002000008000800000000000000000000000200000400000000000000000000000100000000000000000000000000010000000000000000000000000000800000000000000000000801200000000000000000000000000008800000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000004000000000000000040400000801000000000000080200000000000000040000000000000000000000000000000000000000000000000000000000002000000000000000000000000010000000000000000000000000000000000000000000000000000000800000000000004000000000000000000000000000020200000000000000000000000000000000000000000000008000000000400000000000000000000000000000000000000000000000000000000000000001000000000008000000000000040080400000000000000000000002000000000000000000000000000004000000000000000000000000000800000000000000400000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080080000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000001000010000000400000000000000000000000000000000000000000000000000000000000000020000001000000000000020002000000000000000000000000000000000000000000000040000000000000400000000000100000000100000000800000000000000000000000000000000000000000000000000000000000000000008000000000000000000000020000000000000000400000000004000010000000000000000000001000041000000400000000300000441000000000000000000000000000000220000000000000000000000000000000000000000000000000000100002000001000000000000000000000000000080000000020000000004000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000040800000008800000000000000000010010800000000000000000000001000000000000000000020000000000040000000000000000000840000400000000000000000000000000000000400010000000000000000004010000400000000000000000000000008800000000010000000000000010000000000020000000000000000000000000000000000000000000000000000000000000000000000004000000⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,4)],252540,0x2002040000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000001002000000000000000000000000020000000000000000000000000000000002000000000000000000000000000000000000000000010000000040000000040000000000000820000000000000000000000000000000008000010000000000800000000000004001000004000000020000000000000000000000000000000000040000000000010000000000000000000000000000000000000000000000000804000000000000000000000000020000000000000000000010000000000080000000800000000800000000000000801000000000000002000000100000000000000000000000000040000000000200000000000008000002000000000010000020000000000000000000001000000000000001000000400000000000020000000001000000000020000020000000000000100000000000000000800000000000000000000000000100000010001004000000000000000000801000000000000000004000000000000000000400000000000000000000000000000000000000001000000080000000000000000000000001000000400060000000000000000000000000000000000000000000100000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000080000000000000000004000000000000000000000000000000200000200000000000000000000000000000000002004000000000000002000000000000000000000000000000000000000000000000000000000000000000001000000000000000000020000000000000000000000000002000008000000000000000000800000000000000000000000000000000008000000000000000000000000000010000000000002000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000001000008004000000000011000000000200000000000000000000000400000000000000000000040000000000000000000020000000000000000000000000000000000000005000000000000000000000000000000001000000004000000004000000008000000000800000000000000000020000000004000000000000000000000004002000000020000000000000000000000000000000000000000208000004000000000000000004000000000000040000000000400000002000200000008000000000010000000000000000000200001⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,1)],237872,0x80000000080000000000400000000000000000010000000000000000000000020000000080000000000000000000000044000000000000000000000000000000000000100000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000100000000000000120000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000001000000000000000000000000000000002000000000000080100000000000000080000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000004800000000000000000000000000000000000000000000000000000000000000000000000000000002200000000000000200000000000000000000100000000000000000000000000000000000000000000000000000000100000000000000000000000000001000000000000002000001000000000000004000000010000000000000000000000000000000000000000000000000000000000000000020000000000000000080000000a0000000000400000008004000000002000000000000000000000000400000000000000000000000000002100200000000200000000001000000000000000000000000000000000000000000000000080000000000000000800000000000000000000000000400400000000000000000000100000000000000200000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000080000000004000000000000000200000000000000000000005000001000000000000000000000000000000000000000000000001000000000000000000000000000000100000020000000400000000000000000000000100080000000000000000000002000000000200000000000000000000000021000000000000000000800000000000000000000000000001000000000000000000000000000000000000000000000040000000000000000000000000000200000000000000000000020000000000000000000000010000000001000000000000000000000000000000000000200000000⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,3),(2,0)],252198,0x4000000000000000000000010000001400000000000000000200000000000000010000000000400000000000000000000000000000000000000000000000000000180000000000000000040000000000000000000000200000000200000020001000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000400000000000000004000000000000000080400000800000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000200000000004000000000004000008000a00000001800000400000000000000000000000000000080000000200000000000000000000000008100000000000000000000900000000000000000000000000010010000002000000080400200000000000000000000000000000000000000008000010000000000000000000000800000040000080000000000000000000000000000000000000000000000000010000800000000000002000000000000000000000000000000000004000004000000000000010000000000000000000000000000000000000008000400000000000000000000000000800000000001000000000000000000000000001000000000000000000000000000000000000020000000000000000000010000000000004000100000000010000000000000000000100000000000002000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000800008400000000800000000000000000000000800000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000040000000000000000020000000001000000008000010000000000000000200000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000401000000028000000000000000000000000002000000000000000000000000000004100000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000008000000000000000000000001000000400000000000000000000000000000000000000000000020000020000000000000000000000000000001000000010000000000000000000001002000⟩]

private def primeRows_4 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(1,3),(1,4)],239692,0x800000000000000000000000000000002000000000000010000000000000000000000000000000000000000000000040000000800800000000000000000008000000000040000000080000000000000000000000100000000000000000000000000000000000000080000000001000000000004180000000000000000000000000000008000000000000000000000000000200000000000000000000000000000003000000000000002100000000080000000000000000000000009000008080000000000000000000000000000000000000000000000020000000000000000000000040000010000000000000000000000000000000000000100000080000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000100010000000000000000000000000000000000000000100000000000000000000000000000000020000000000000000002000200000000000000000000000000002000000000000000000000000000000000000200000000000000000000000084000004000000000000001000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000004000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000040200000000000000000000000000000000080000000000200000000000000000000000000000000000000000000000000000000000000000000001020800010010000000200000000000000000000000000000000000000000000000000000000000000000080000000002000000002800000000000000000080002400000000000000000000100000000000000000000000000008000000004400000000000000000000000000010000000000000000100000000000000000100000000000000000000000000000000000000020400000000000000000000000000000000000000000000001000000040002000000000000000000000000000000000100800000000000000000000000000000000010000000000000000000000100000040000200000800000000000010000000000002020000000000000800000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000400000000020000000000000020000000200000000000000000000002000000000000000000000000000000000000000000000000000000000000000000002000000040000000000000000000⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(2,0),(2,1)],260184,0x100000000040000000002000000000000000000000000000000000000000000000000040000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000200000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000200008000004000000000000000000000000020000000100000008000080000400000000000000000000000000000000000000000000008000000000000000000000000041000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000800000000080000000400000020000000000000000000200000800000000000000000000000000000000000000000000100000000000000000000000000400000000000000000000020000002001080000000000080000000000000000000400000000000000000000000000000000000080000000010000000000000000000000000000000000000000000000000000002000000040040000000000000000000000000000000800800000000000000000000000000000000000000000020000000000000000000004000000000000000000008800000000000000000000010000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000800000008000000000000000000000000000000000000000000000000000000000000000000800200000000020000000400000000000000000000210000000000020000100000000000000000020080000201000000000040000000000000000000000000000000004000000000000010000080000000400000000000000000000000000000000080000000000800000010000000040000000100000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000100000000000000000000000000000000000000800000000000000000000000000000040000000000000000000000000000000200000000000800000000000000100000000000000000000000000001000000000001001040000000000000000000000000000000000000000000000000000000000008000010000000000000000000000000000000000000000020100000080000000000020000000000000000000000000000000000000000400000000800000000080000000000000000000000000000000000000000000000000000000⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(2,0),(3,0)],266794,0x4000000000000000000000000000000000000000002000000000200800000000000000000000000000000000000000800000000000000000000000000000400000000000000000000000000000000000000000000004000100000000000000010000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000002020000020000040000000000000000000000000020000000040000000000000000000000000000000002000000000080000000000100000000000000001000000000008000000000000000010000000000008000000080000001000000000000000800000000000000000000000000008000000000000000000000000000000000000000000000000000000000002000000000000020000000000000000000000000000000000001000000000000000000004000000000000000000000000000000000004410000000000000000000000002000000000000000000003000000000000000000000000020000000010001000000000000000000000000000000000000000000020000000001001000000000000004000000000000000020000000000000000000000000040000000100000001000000408000000000000000000000000000001000000000000000000000400000000000000100000000000000000000000040000000000000004000000010000000000000000000000000000000000000000000000000000000000000140000000000000000000000000800800000000000040000000000000000000000000002800000000000000000000000000000000000000800000000000000000000000000000000000000000000100000000002000000000000000000100000000000000000000000000000000000000000800000000000000020000000000000000080002006000000010000000040000000000000000000000020000002000000000000000000000000000000000006000000000000000002000000000000000000000000000000000000000000000000000000000008040002008000000000000000000000000000000000000000000000000000000000000000000000200000000000000010000000000000000000000000100000000000000000008000000000000000000000020000000000000200000000000104100000022000000000000000010000000000000000000000000000000000000000004000000000400000000000000000000000000000800000000000100000000000400000000000004000000000000000000800000000000040008000000000000000000000000000004000000000000000000100000804⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(2,1),(2,2)],261024,0x400000000100008000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000804000010000000000000100000000000000000000000000000000000000008000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000800000000000000000000080000000000000400000000000000000000200000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000001000000000000000000000220000000008000000000000000000000000000000000000200400000000000000400040000000000000000000000000000000000001000000000000000000000001000004000000000400000000000004000000000000020000000000004002000000000000000000200000000000000000001800000000000000000000000000000000000000200000000000000000000000000000000000000000000008010010000000000000000020000000000000000000000001000000000000000000000000000000000000000004000040000008000000000020000000c00000000000000000000000000000000000000000000000000000000000000000000800800000000000000200000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000080000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000001000000000000200000000000000000000000000000000200000000010000000000000000000000000000000000000000000010000000208000010000000000000000000800000000840000000000000000200000000800000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000004000000800001000000000000000200000000040000000000000000008000000080000000010000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000080040100000000000040000000000040048000000000200000000004000000000000000002000200⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(2,2),(2,3)],270816,0x10000200000000008000000000000000000000000000000000000000400000180000000000080000000000000000000800000080000018000000000400000000400000000000000000000000000000000000000000000000000000000000000000000100100000000000000000000000000400000000000001000010000100000000000000000040000000000000000400000000800000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000020000804000000000000000000000000000000000000000004000000000000000080000040002100000400000000000004000000000000000000000000000000000000080000000000001400000000000000000000000040008480000000000000000008000000000000000000010020000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000104000000000000080000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000008400000000000000000000000000000000000000010000000000010000000000000000000000000040000000100000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000020000000000000000000000000000000000000000000000000000810000000000800100000000000000080000000000080000000000010400000000000000000020000000000000400000000000000008000000000000008400000000000000000000008000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048080000000008000000000000080000000000000000000000000800000000000000000000200000000020000000008002000000000000000000000000000000000000000000004000000000000100000000000000000000000000008000000000000000000000000040200100010100000000000000000000000000000000000080000040000000000000000100000000002000000000000000000000000000000000000000000204000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000200000000800000⟩]

private def primeRows_5 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(2,2),(3,2)],270942,0x8000000000000000000000000000000000000000000000000000000004000000000800000040000000000000000000000000000020200004000000000000000000000000000000100000000000000000000000000000100100040000000002000200000000000000024000000000000000000000000000010001000000000000000000800000000008000000000000000000080000000000000000000000000000000000000000000000100000000000000000000000000002000000000000000000000000000000000001040000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000080000000000000000008000040000000000000000000200100000000000008000000000000000000000000000000000000000000000000000000028000100000000000000000000000000000000000000000000000000000000000000000000000000000002000002080000000000000000000400000000000000000000000000000000000000000000000000400000000000000000000000004000000000000000000000000000000000000000000000000000011000000000000000000000000000000000000000000000000080000400100000000000000000000000000000000000000000000000000004000000000000000200000000000200000002000088000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084000000000000000004000000000004200000000000000040000400000000000000000000004000000000000000000000004000000000000000000000000000080000000000000110000080000000000000000000000000000000000008000200000000000000000000040200000000080000000000000140000001400000002000000000000110000000008000000000000000000200200000000800000080000000000000000002000000000000000000000000000000400000000000020000500000000000000080000000000000800000008000000000000000000000000000000000000000040000000000000000000000000000000000000000000001000000000000000000000000010000000000000000000000000001000000000000000000001000000000001000000000008000040000000000000000000000000000c0000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000800000000002000000000000000000000000401000008000021000000000000000000000000000000000008001010000000000000000008000000000800000000000⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(1,4),(2,3)],258512,0x1800000000000000000000020000000200000000000100000800000000000020400000000000020000000000000000000000000000100000000000000000000000100002000000000000000000404000000400080000000000000000004000000000000000000000010000004000000000000000000000401000000000000000004000000000000000000000800000000000000000000000000010000000000000000004004000000000000004002000000000000000000100000000000000000001000000000000000000068000000000000002000000000000000000000000000800000001001000000000000000000200010000000000000000008000480000000000000000200000000000000000000002000000000000000000000000000000000400000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000100200000000000000000000080000001000000008000000000000000000000000000000000000000000000000000000000000000002044000200000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000800000000400200000000000080000000000000400020000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000100000000000000000000000002000000010000000000000000000000000000000000010000000000000000000000000200000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000100000000000000000000000000000000008000000000000000000000000800000000000000000000000000000024000000000004400000000000000004000000040000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000800000000000000000100000010000080000080000000400020000000000800000080802000000000000000020000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000008000000000000000000000080080000000000040000000000040⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(1,3),(1,4),(1,5)],248834,0x1000000000008000000000000000000000000040000000000400000000000000042000000000000000000000000000000000000000000000000002000000001000000000000000000004000000000000002000000000000000000000000020000000000000000000000000000000000000000000000008000000000000000100000000000000000000001002000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000040000000000000000000020000000000000000040800000000000100000000000000000000000000000000000000000000002000000000000020000020000000000000000000004000000000000000000000000000000000000000000000000000000010a0000000008000000000080000000000020000000000000000000000000000000000400002000000000004040000000000000000000000000004000000000000000000000000000200004000000800000000000002000000000000001000000000000000000000420000800000000000000000000010000000000000000000000000000000000400000000000000000000000000000000060000000000000000000000000040000000000080000008000000010000000000000020400000000000000000000000000200000000000000000000000000000000020000000000000100000000000000000000000000000000002002000000100000000000000000000000000000000000000000000040000000000000000000000000010000000000000000000000000004000000020000000000000040000000004000000000000000001000000000000000000000000000000000000000000000000000000000000000220000080002000000008040000000000000000000040000000000000000000000000000000000000000000000000000000000000800000000000000000000020000004000000000200200000001000000000010000000000000000000000000000000000000000000000000000000000000000000000000000090000000000000000000080080000000000000000000000000000080000000000200000800000000000000000000000000000000000000000000000000000000000000000080000000000000400000000000000001000000000000041000000000000000004040000001000000000000000000000000000000000000000000000002000000000000000000000000000000002000000000000000000000200800000000020000000000000000000000000000000200000000000008000200000000100000400000004000000000000020000000000000000000000000000000000000000000000000000000000000000000⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(1,3),(1,4),(2,4)],247880,0x1000000000000000000000000000000040002000000004000000000002000000000000000000000100000000000000000000000002000000000000000000000010000000000000000000000800080000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000100000010000000001000000000200020000000005000000000002000000000000000008041000000000500000008004000000000200000000000000000000000002000000000000000000000000002000000000000000000000010000000000200040000000020004000220000000000000000000040000400000028000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000800000000000000000000000000000000000000000000000000000001000000000000800800000100000000000000000000080000000000000000000028000000000000000000000000000000000001020000000000000000000008000000000000000080000100000000000000000000008000000000000000000000000000000020000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000008000000000000000000000000000000000000001000000000000000000000000000000014000000000000000000400000000000000000000000000000000000020000000002000000000010000000000000000001000000400000008000000810000000000000000000000000000000400000000000000000000000000000000000000000000001000000000000000000000400000000000000002208000000000000000000000080000000000000000000000000008000000000000000000000000000000000000000000000080001000000000020000000000000000000100000000010000000800000800000000004000000000000000000000000000100080000000000000000000040000000000000000000000000000000000000000000000020000000001200000000080000000000000000000008000000000000000000000001000000000000⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(1,3),(2,3),(2,4)],270818,0x800000000000000000000010000000000000000010000000000000000012000000000000000100000000000004000000000000000000800000000000000000000000100000000000000000000000000000000000000000000000800000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000020000000000000000000000000000000002000000000000000000000000000000000000000000008000000000000000000000000000000000000000004000000000000000000000000000400100100010000000000000000000000000000000000000000400000000000000000000001000000000000000004000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000001000020000000000000001000000000000000000000000000040000000000000000000000100000000004000000000000000000200000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000010000000000000100000000000000000000082000000000000000000000000000000040000000000000000080040000000000000000000000000000000200000000002000000020000000004000000000000000002000000020000000000000000000000000000000000010000004000000000800000000000000000100000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000010004000040000000001000000000000000000000000000000000040000100000020000000000000000000000000020020000000010000000000000000000000010000000000000000080000000002000000000000000001082000000000000000000000000000000000000000000000000000c00000000000000000000000000200000000000080001000000000000200000001000100000000000000000002000000200000000010008000000000000000004000010000000000000000000008000000100000000000000000000000400000000000000080200000000200000001000000000040000000000020000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000008008000000000000000000000000000000000000000080000000000000000000000000100000000000000000000000000000000000000000000200000000000000000000010000000400000008000000000000000000000000000000000000800000000⟩]

private def primeRows_6 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(2,0),(2,1),(2,2)],263888,0x200000000200000000800000000000000000000000000000000000000000200000000000000000000000000000000000000a000000000000000000100008000020000000000000000000001000000000000000000000000000800000000000000000000000000000000000000040400000000000000000002000000000000000000000000000000000000020000000000000000000000000000000000000021000000000000000000001000000000000000000000000000000000000000000000000040000000000000000000000040000000001000000000001000000004000200000000000000000200000000100000000800000000000000000000000000000000000000000000000400200000000000000000000000000000000100000000000000000000000000000000000000000000000000040000000040000000000000000000008000000000210000000000040000020000000000000000000000000000000000000000000000000000008000000000000000000000000000001000000400000020000000000000000000000000000000000000000008000010000000000000000000000400000020000000000000000010000000000010000000004000000000000080000000000000000000000000000000000004000000000000000002004000000000000000000000008000000000000040080000000000000000210004000000000002000000000000040000000000000000000004000000000000000000000000000000000000000004100000000000000000000000000000000000400000000000000000000400000000000000200000000000000000000000004000000000000000000000040000000000000000000000001000000000000002000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100020000000000000000000000000000000000000000000000000000000000012000000000000000000000000000000000000000100002000000000000000000000000000000000000000000000000000000000000000000020000000000100000000000000000000000000000004000000020000000000000000000000000000040008000000000000000000000000000000000000000020002000410000000000020000000000800000000000000000000000000000080000000000000000200000000000008000000000000010000000010048000020000000000000400200000000000000001000000000000000000002000000000000040000000000000000000000000000000000000000000000000000000100000028000000000000⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(2,0),(2,1),(3,1)],259470,0x40000004000000000000000000000000000000000000000000000000000000000004000000200000000000000000000000000000000000000000000000000040000002400000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000008000000000400000000000000000000000004200000000000000000000000800000000000000000000000000000000000000000000001202000080000000000000080008020000000001000000000000000000010000000000000000000800000000080000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000202000000082000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000010000040002000080000000000000000000800024000020000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000008000000000000000000000004000000000000008000000002000000000000000000000000000020200000000000000000000200000000000000000000000000000008000000800000000000000000000000000000000000000000200000000000000000000000000000000000000000080000000000000080200000000000000000000000000000000000000000000000000000000000000000040100000000800000000400200000000000000000000000200000000000000000002000000000000008000000000080000000000000000000000000000000000000000000000208000000001000000000000000800000000000044000000080000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001001000004100000000000000008004200100000000400000000000000000000000000000000002000000000040000000000000000000200000000400004000000000000000000000008000004100000000030000000000000000000000000000000008000000000000000000080000000000000005000100000000000000000000000000000000001000000000020020000000000000000028000000000000000000000000000000000001000000080000000000000004000000000000000000000000000000000040000000000000000000000000000000010000000000000040000000000⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(2,2),(3,1)],260310,0x400020000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000100000000000800000000000000000010000000000000000000000000000020000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000040000000000008000000080000000000000000000000001000000000000000000000000000000000000200000000000040000000000000000000000000000000000000000010000000000100000200000000000000000000000000000000000000000000000000000000000000040000000001080000010000000000000000000000000000002008000000080000000000000000002000000000004000000000000020400000060000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000400000000000000001000000048000000000000000000000000000008000000000000000004000100000000000000000000000000000000000000010000000000000000000100000000002000000001000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000008000000000080000000000000000000000000000000000004004140000000000010000000000000000000000000000000100000000040000000000004000020000000000000000000000000000400000000000000000000000000000020000200000000000084000000000000000000000000000000000000000800000008001800000000000000000000800000000040000000000420000000000000000000000000000008008000000000000000000000000000000000000000000000000000100000000000000000000000000102000050020040000000000000000000000000000000004000020000000000000000000000000000000000008000000000200000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000004000000000000000000000000000000000040000000000000000000200000000100200000000000000000000000000000000000000000000000000000000000000000800000000000010000000000000000000000000000000004200000000000000000000000000000000000000000000000000000000008001008000000000000000000000000000000000000000000001000000000000000000000000020000004000000000000001000000008000000000000110000000000000800000000000000000004000000000000000000000000000⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,3)],242504,0x400100000000000042000000000800000000000000000000004000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000400000000040000000010000000000000000200000000000000000000040000000000000008000000000000000020000000000000000000000000000000000000000000040000000000000000080000000020000000000080000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000800000000000000000000000000020000000000001000000000000000000000000000000000000000000000010000000000000000100000000010000004000000000000000000000000000006000000000000040000000000000000000000000000040040000000000000000000000010000000000000000200000000000000000000000000200000000000000000000000000000000000000000000000000000000000200000000000040000000000000000000000000000000010000000000000400000000000040000000000000000000000000000000000000000040000000000000010000000000000000000000001000000000000000000000000001200000000000800000000000200000000000000000002000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000008000000000000040000000000000000000000000100000000000000000000000000000000000000000000000000800000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000200000000000000000108000100000000000000000100000000000000000000000400000002040000000000000000000000010000000000000800000000000000000000400000400003000000000000000040000000000000000000000000000000000000000000000000000000000020000000000000000008080000000000000000000000000000000000000000000000000000000000000000000000000000002000040000000000004000000000000000000000000000c020000400000000000000000000000000002000000020000000000000000020000000000000000000000200000000000000000004000000000000000000000040000000000000000000000000000000000000000002200000000000000000100000000000000000000000000000000000040000000000000000000000000000000000040000000008000000000000000⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(2,4)],263120,0x100000000000000000802004000000000000000000000000000000000010080000042000000001000001000000000000000000000000000000000000000000000001000800000004000001000000000000000000000000000000000000000040000000a00400000020000008800000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000020000100000000000000000000800000000120000020000000000104000000000080000000000000004000000000000000000000000080000000000000000000000000000000000000000000000400000000000000000000000000000008000000000000000000000000000000008010000000000020000040000000001040004000000000000000000000000000000000000000008001000000000000000000000000000004000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000002000020000000000000800000000000000000000000000000000000000020000000000000000000000000000000000040000000000000020000100000008000000000000010000000000104040000000000000000000000800010000000020000000000000000004000000000000000000008000000000000000100000000010001000000000000000000000000000001000000000000000000000000000000000000000000000000000200000000000040000000001001000000210080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000080000000000000001000000000000000000000000000100000000000000000008000000000000000000000000008000000000000804000000000000000000000000000000000010000000000000000000000000002000000000000000000000000080000000000000000020000008000000000000000000000000000000000000020200000000004010000000000000001000000000000000000000000000000000000000000000000001000000000080000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000040000000000410000000000000008000800000000000000000000000400000000000000000000000000000000000000080008000000000000000000400200000400000000000000000000000000000000000004000000000000000000000000000000008000000000000000008⟩]

private def primeRows_7 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(0,3),(1,3),(2,2),(2,3),(2,4)],274522,0x1000000001000000000001000000000000000000000000000200004000000000000000000000000000000000000000000000000000000002000000000000000000000000200000000000000000020000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000020000000000000000000000000000000000000200000000000000041000000000000040000000000002000000000000000000000000000000000100000000000040000000004000000000000000c0000001802000000000000000400000000000000000000000000000800000100000000000000000000000000000000080400000000008000000000000000000000000010000000000000000000000010000000000000000000000004000000000000000001000008004020100000100000002000400000080000000000000000000000000000000000000000000080004010000080000000000000000000000100000000000001000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000008000000000000000000040000000000000000000000000000000002000000000000000000800004000000000040000000000000000000000001000000000000000200000000000000000000000000001000000000000000000000000000000000001000000000000000000000004000000000000000100000000000800000000000002004000000000001000000000000000000000000000001000000000000000002000000000000000000000000000040000200000000002000000000000000000000000000000000040008000000000000000000000000000000000000000001000000000000000000200000000000000000000000000000000000000000000000000000000000040000000000040000000000000000008040001010002000000000000000000120000000000000000000010000000020a000000000000000000040000000000012000000000000000000000000000000002000000000000200400000040000021000000000000000000000000000000000000000000000000000000000000004000000000000000000000100100000004000000000000000000000000100000002000000800000000000000020400000000000000001000000000000000000000000800000000000000000000200000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000020000000000000040000000080000000000000200000000000000000000000000000000000000⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,3),(2,3),(2,4),(3,3)],266796,0x1000000000000000000010000000000000000002000000000000200000000000000000000000000002204004000000000000000008000000000000000000000000000000000000000000040000000000000000000000200000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000040000000000000000000000020000000000000001000000000000000080000001000000000400020000008000100000000000000000000000000000000000000000000400000000000010000020000000000000000000000000000000000000008000000100000000000000000000000000040000000000020000000000000000100008010000000000000180000000000000000400000000000000000000000080000000000000000008000000080000000000000000000000000000000000000000044040000000000000000000000100000000000000800000000000000000000000201000000008000200000000000000000100001042000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000008000000000000000080000000102000000000000000004000000000000000000000000000000000000000000000000020000000000000000010000000000010000000000000000000002000000000000000000000000000000000000000000000000000000000000000000020000000000400200000040000000080000000000000000000000400000000000000000000100000040000000000000000000000000000000000000010000000000200040000000008400000000000000000000000000000000000000000000000000000000000008000000000000000000000400004000000000000000000800000000000000000000000000000000000000000000000000004002000000000000000000000000000004000000000000000000000000000000000000000000100000000400000000000000000000080000000000000000000000040000000000000000000080000000200000000000000000000000000000000000000800000000400000000000002000000000000100404000000020000000200000000000000000000002000000010000004000020000000000000000000808000000000000000000000000000020000000000000000000000100000000080000000002c000000800000000000000000100000000000000000000000000000000000000000000000400002000000000000000000000000000000000000000004002020000200000000000000000000000000000000000000000⟩,
⟨[(0,0),(0,1),(0,2),(0,4),(1,2),(1,3),(1,4),(2,2)],262930,0x400000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000800000000000000000000800000000000080000000000000000002000000010000000000000000000000000000000000000000000000000000000000000000000000000000800000000000001000000000000000000000000000201000000000002000000000000000200000000000002000000000004000000000000000000000001000000000000000000480008000000000000010440000000000000040020000080000000020000000000000000000000000000000200000000000000000000000000040000000000000000000000000000000000000000000000040000000000000000000002400000000000000400000000004000000000000200000000000000000000000000000000000000000000001000000000000000000000000000000000040000000000000002000004000000000000000000000000000000000000000000002000800000000000000000800000000000000000002000000001004000000000000000000000000000000000081000000000020100000000004000000000080000000010000000200000000000200000000220000000000080800000000000000000010200000000000000000000000000000000040000000000000000000000000080000000000000000000000000000000000000010000000000000000000000000000000000000004000000000002000000000000000000000000000000000000000000000020000000004008000000000000000000000000000000000000001000000000000200000000004000000000000000000000008000000000000000000000000000020100000000000000000400400800000000000000000000000000000040000040004010002000000000000000000000000000000000000000000000000000000000004000000000000000000000001000000000000000000000040000000000000000000000000000000000000000000000004000000000000000000000000000400000000000000000000000000000000000000100000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000004000000000000000000000000000008000000000000000001000000000000000000000002000000000800000000002000000000004000000000000000000000100000000000000000000008000000080000000000000000000000000000000000000000000000002000000000000000000000200000000000000000000000000000004000000000020000180000100000002000000020000000000000000000000000000000000008000000001020000000000000000000000⟩,
⟨[(0,0),(0,1),(0,2),(0,4),(1,2),(1,3),(1,4),(2,4)],258312,0x2000020000200000000000000000000000000000000000000200000000000000000000400000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000400000000000000400000040000010000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000100000000000000000008000000000000020400008002000010000000800000000000000000000020000000000004000080004000080000000000000000000000000000000000000000080000400000000000000000000000000400000000000000000080000000000102000000000000000002000000200000000000000040000000000000000100000000000000008000000000000200000000000000000000000000000000000020008000000000404000000000000000000020000002002000000000000000000000000000000000000040200000000000000000000000000000000000000000000000000000000000000000000000000000000002010000000000000000000000000004000000000000010000400000000000000000000000000000000000000000000000000800001000000000000000000000000100000000000000000000000000000000000000000000000000000800000000800100004000000000000000000000000000000004000000000000000000400000002000010000000000000000000000000000000000000000000000000000000000000000000000000008000000000000100000400000000001000000000000400000001000000000000000000040000000000000000000000000000000000000000000000000000000000050800002000000000000040000000008400000002000000000006000800000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000040000000000000000020000000000000000008000000000000000000001000000000000000000000000004000010000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000001000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000010000000000204000000401000000002000000000000004000000000000000000000080000000000000000000020004000000000000000000000000000000000000000000000000000000000000048000000000002000050000000004000400000020000000⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,0)],248504,0x400000000000000000000000000000000000000000040000000000000000000000000000020000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000001800000000000000000080000000000100000000000000000000000000004000000000000000000000000000000000400020000000000000000002000000000100000000000a00000000000000000800000000001000000000000000000000000000000000000000080000000000000000000000000000000000080010000080000000000200000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000200000004000000000000000000000000020000000001000040000000000400000000000002000000000000000000000000000000000000000000000000000000000001000000800000000000000000008000000000000010000000000000004000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000004000000000000000000080800000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000002000002000000000000000000000002000800000000000000000000000000004000000000000000000880000000000000000000000000000000000001000000004040000000000000000000000000000000000002000000000000000000000000000001000000001000000000000000000000000000000000000040000000000000000000000000000000000002000000000000000000000000000000000000000000000020000000000000000400000000000000000000000000000000000000000000000000000000200000000000000000000000000002000000000800000000004032000000000080000000020000001000000000000000000000000000000000000001000000000000000000000000000000000040000000044000000010000000000000000000000000000000000000000000100000000000000000002000000000000000002000000000000000000000000000000000000000000000000000800000000000001010000000000000000000000000000000000000000000000000000000000000000000000000000001004000000010800000000000000000010000000000000000000000000800000000000000000000000080004000000000020000⟩]

private def primeRows_8 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,2)],237872,0x40000000000000000000000000000000400000000000000000200000800000000200000000000000000010000000000800000000000000000010000000000000800000000000000000080000000000000002000000000000000400000000000000000020000000000000000000000000000000000200000000000000000000000001000000000000000000008000000000000000000000c00000000000000000000000000000040000010000000000400000000000000000000000000000000000000000000000000000000000000300000040000000000000000000002000000000000000000000000000000008008000000000000040000000000000000000000000000000000000000000002000000000000800000000400000000000000000000000000000000000000000000002000800000000000000000000000000000000000008000000000000000000000000010000040000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000104000000000000000000000000000000002000000000000000000000000010000000002000000000000000000000000000000800000000000000000000000000000000000100000000000000000000000000000000000000000400000000000800000000204000000000040000000000000000000010000040000000000000000000000000000000010000000000000000000000000004000000000000000040000000000000000000000000000000800080000000a00000020000000000400000000000000000000004000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000080000000000020008080000000000000200000000000000000000000000000800000000000000000000000000000000000000000000000000000200000000000000000000000000200000000000000000000000000000000010000000000010010000000000000000000100000000080000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000100000000000000000000000000000000000000000000000⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,2)],252082,0x4000000000000000000000000000000040000000000000000000000020000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000008000000000000000000000000000000000000002000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000004000000000000000008000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000008800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040010000000000000800000000000000⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,1),(2,1),(2,2),(3,1)],252912,0x2000000000000000000000001000001000000000000000000000100000000000000000900000002001000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000400002000000000000000000800000080000040000000000000000000000000000800020000000000200000100000000000000000000000200000000000000000000040000000000002000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000020000000100000000000000000000000001000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002410000000000002000080000000000000000000000000000000000000000000400000000000000200000000000000080000000000000000000000000000000000000000000000000000000810000000000000010000000000000000000000000000000001000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000001000000000000000000000002008000000000000000000000000000210000100100000000008000001000000000000000000000080000000000000000800000000000020080000000000000000000000010000000000000000000000000000000000000000000000001000000000000000000000000004100300000000000000000000000000000000000000000000000000004000000000000010000000000000000102000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000001000000000000000000000000000000000000000000002000000000200000000000000000200000000000004000000000000000000000000000000008000000000000000100000000100000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000800000000000000000000000000000002000000000000000000000000000000000000000020000000000000000008000000000000000000000000000000000000000000000000040000080000000000000000000000000000000000000000000000000000000400000000000000000000000008000000000000000000000040000000001000000000000080000001000000002000000000000040000000000000000000008000000040000000000000000020000000080000000000000⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(1,4),(2,3)],258386,0x10000400000000000000000000000008401000000000000000000008000008000000000000000000000002000000000004000400000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000008000000000000000000000000004000000000000000000000000000004000000000000200000000000000000000000000000002000000000000000000000000000000000000000400000000000000000002000000000000000000000000000000000000000000000000000440000000000000004000000100000000001000400001c08000000000000000004000011000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000008000000000000000010000001100040000000040000000000000000000000000400000000000800002000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000014001000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000008000000000000800000000000002000004000000000000000000000080000000000000000000000000000000000000000000000000000000000008000100001000000000000000000000000000000000000000000000000000000000000000100000000000000000000008000008000000080000000000000100000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000400000000000001000000000000000000000000000000000000000210000000000000000000000000000000000000000000000000000000000800000400000000000000000000000000000200020020000080200000000000080000000000100000000000000080000000000000000000000000000200000000000000000000000000000000000000000000000040000000000000000000000000000020000000000000004000000000000800000001000002000000000040000000000000080000000000000000000000000000000000000000000000000000000010000001000000000000000000010000000000000000000000100000000000000200000080000200000000000000001000000000000000000000000000000000000000000000000002000000000000000000000000000020000000000000020010000000000000000004010000000000000000000000000000001000400000000⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(2,0),(2,2)],271656,0x20000000200000000000000000000002000000000000000000000000000000000000000000000000000000000000000440000000002000000000000000000000000000000000000010000000000002000000000000000000000000000000000000000000000000010000000000000080000000800000000100000000000010000000000000000080000008000000000000000000000000000000000000000000008000000000010000000000000000000000000000000000000000000000000000000000000202000000000100000000000000080000000000004000140000080000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000080000000008000000000800000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000100000000000000000000000000000000000000000000000001060000000000000000000400000000080200000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000200000000000000000000000000000000000000001000000000000000000000000000000000000000000010000000000000000000000000000000000100000800000000200000000004000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000200000000000000000000000000000000000000000000000000000000000000080000000000400020000000010000000000200240000000000000000000000000004000000000000000000000000000002000000040400000000000008000000200400000000000020000000000000100000000000000000000000000000000000000000000000000200000000002000000004008000000000000000001000100000400000000000000000000000000000004000000000000000000000000000000000000000000008000000000000000000000000004000100000020000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000002000000000000000000000000000000000400000010000000000000000000000000000000000000000004000000000000000000001000000000000000000000000000001000000000000000020000000000000020000000000000000000000000000000040002010000000000000001000000000000000000000000100⟩]

private def primeRows_9 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(2,1),(2,2),(2,3)],270690,0x2000000000000002000000000000000000000c000000000000100000000000000000000000000010000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000080004000000000000000000000400020004000000000000000000020000000000010200000000000000000000000000100002000000000000000000004000000000000000000000000000000000000000000000100000040000000000000000000000000000000000000000000000000000000000000000400000000000001000000000000000000000000000000000000002000000800000000000000002000000000000000000000000000000000000000000000000000000040000000000000000000000000000001000000000000000010000080000002000100000000080008000800000000000000000000000000000000000000000002000800000000000000000200000040000000000000000000000020000000040080000000000002000000000000000000000800000000200000200000000000000000000000000000000001000000002000000000000004000080000000000000000000000000000000000000000000000000200000000000000000000000000000000010000001000000000800040000000000000000000000000000000000000000000180000000000000000080000000000000000000200000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000400008000000000000000100000000000000000000000000000000000000000000000000000400000000000000000000000000000000000400000000000000000000000000000000000000000000000000800000000000100000000000000000008000000000000000000000000000000000000000000000000000000000080000000800000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000200000000000000000000000000000000000000000000000000000000000000040010000400000000000004200000000000000000000000000000000000000000000000000000000000001000000000000004000000000000000000000000000000000100000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000020000000000000000000000000000000000000000000000000000000000030000000000000000000000000200004002000000000000000000000000000000000000000000000000000006000000000000000000000000000000021000000000000000000002000⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(2,2),(2,3),(3,2)],274596,0x10000000000000020000000000000000000000000000002000000000000000000000000000000000000000000000080080000000000000000000000004000000000040000000000000800000000000000000000000000000000000000000000000000000000000000000020000080000000008002000000000000000000000000008000000010000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000200000000020020000000000000000001000000000100000800000000000002000000000000200000000000000000000000400000000000000000000000000000000000040000010000000000000000000000020000000000000010000000000000000000080080000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000020000000000004000000000000000000000000000000000008000000000000000000000000080000000000000000000000000000000000000100000000000000000000000401000000000000400000000000002000080000000080000080000001802000000000000000000400000000000000000000000000000000010000000000000000000000000400000000000000000000000000000000000000000000000000000000000200002000000000000100000000000000002040000000000000000000000000000000800000000000000000000004000000000000000000000000000000000000000000000000000000004800000120000000000000000008000000020000000000000020000000000000000000000000000000000000000000000000000000000000004000000000000000000000000100020000000000000000000000000800000040000000000000000000000000400000000000000400000000000800000000400000000000000000000000000000000000000000000000000000000000000000000018000000000018000000000000000000000000000000000000000000080008000000000000000000000000040000000000000000000000000000000000000000041000000000000100080000000000000000000000000040000000000000040000008000000000010000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000020000000080000000000000000000000000000000000000000004000000000000000000000000000200000000000000000008000000000000040080000000000000000000000000000008000000000200080000000001100000000000000000⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(1,4),(2,2)],243344,0x40000002000000000000000000400000000000000000008000000000000000000020000000000000000000000000000000000000004020080000000000000000000000000100010000000000000000000000000001004000000008000004000000000080000000000000000000000000000000000000001060000000000100000000000000000000000000000000000000040000000800080000000000000000040000000000000000000000000000010000000000000000000000020010000100000400000000000001000000000008000000000000000000000000000800000000000000000000040000000000000000000000400000000000200000004020000000000000000000000000000000000000002000000000000000000040000080000000080000000000000000010000000000000000000000000000000000000000000000000000000800000000000000080000000000000000000000000000000080000000000000000000000000000000000000000000000000000200000000200000000000000000000000010000000010000000010000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000020000008000000000000000000000000000000000000001004000000000000000020000000000000000000000000000000000000000000000000000000000000000000000200000008000000001000000000000000000000000000000000000000000000000000000000020000000000000000020000000000000000000000000000000000000000000000000000000000000000000040000000000020000000000000000000000000040020000000000000000000000000000000000000000000000002000000000000000000000000000000020000000000400000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000020000000400000000000000000000040000000001000000000000000000000010000000004801000000000000000000080002000000000000000100000000000000000008000000800000000000000000000000000000000000000400000000008000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000008000000000000000000000000004000000000200000000000000400000000000⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(1,4),(2,4)],253978,0x4000000000000000000000000000000000000000010000000000004000000000000000001200000000000000000040000000004000000000000000020082000000000000000000000004000000000000000000000000000000000800000000000000000000000010000000800000000000000000000000000000000800000000000000000080000000000000000000000000000000000000000000000000000000000000000800000000000000100000000000000000000000000000000040000110000000000000000000000000000000100000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000800000008000000400008000100000000000010000000000041000000000001003000100000000000000002000000000020001000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000100000000000001000008000000000020000000800000000000000000000008000004000004000000040000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000040008000010000000000000000000000080000000000000000000000000000000000000000000000000000004000000000000000000000000040000000800000000000200000000000000000000000000000000004000000200000000000000000000a0000400000000000008000080000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000020002000000000000000080200000001080000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000200000000000000000400000000000001000000020000000000000000000000000001000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000001000000000008000000000200000000022000000000000000000000000000000000000000000000000000000000002000000000000000000000000000008010000000000000000000000000000000000000400010000000000000004000010000000000000000000000000000000000000000000000000000000000000000000001000000000008000004000000000020000000000000004000000000000000000000000000000000000000000000000000000800000000000000000000040000000000000000000004000000000000000000000004000000000000000000000000000000000⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,0),(2,1)],263418,0x40000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000010000400000000008000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000100100000000000000004000000000000000122c0000000000000008000000010000000000000000000000001000000000000000000000000200000000000000000000004100000040000000000000000000000002000000000000000000000000000000208000000000000000000000000001000000000000000000000000000000000000000000000000000000000000800000000000000000004008000000000000020000000000000000000000010000000000010000000000000000000000200020000000100000000000001000000000000000000000000000000000000100200000000000000000000000000000000000000000000000000000040000080000000800000000000000000000000000000000001000000020000001000000000000000000000000000000000000000000000800000002000000000000000000000000000000000000000000000000000000200000000000000000400200100000000008000000000000000000000000000000000000000000000000000000000080000000000000000000000200000000000000000002000000000000000000000040000010000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000041001000000000000000000000000000000000000000000400400000000000000000000000000000000000000000000000000100000000000100000000100000000000000000000004000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000800000004000000000000010000000080000005000000000000000000008000000000000000000000000000000000000000000000000020000000000040000000000000000000000000000000000004010000000000000000000000000000000000000000000000000000000000000000020000000008000004002000000000000000000000000200000080000000000004000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000008000000000000000000000008000088000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩]

private def primeRows_10 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,1),(2,2)],248378,0x200000000000000000000000000008080100000000000000000000000000000000000000000010000000000000000000000000000000000010000000000000000000000000000000000000000000000000000400000000000008001000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000200000000000000000000000000000000100800000000000000004000004000000000000000000000000000000000000000000000000100000000000000000000400000000000000000000000800000000000000000000000000000000000000000000400000000000080008000000000000000000000000002000000000400000000000000000000000000000000010000000000000000000000000000000000000000000002000000000000000000000000000000000000008000000000000000020000000000000000002001000000000000000000000000000000000000000000000001000000000000000000000000000000000002000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000000000000000000000000000000000000000000000000000000000000000000010001000000000000000002000000000000000000000000020000021000000000000000000800008000000000200001000000000000000000080000000000000001000048000000001010000000000000000000000000000000000000000000000000040800000000000000000000100000000000000000000000022000000000000000000000000000000000000000000000008004000000000000000000000000000100000000000000000000000000000010000000000000000000000000002000000000000000000000000000000000000000000000000000000080000000000000000000000000000000010000020000000000000000100000000000000000000400000000002000000000000000000800000000000000000000000000000000000000800000000000000000008000080000000000000000000000000000000000000400000000000000000000000040000001000008000000000010000000000000000000000000000000001000000000000000000100000000000000000000000000000008000000000000000000000000040000000000000000000000000000000000⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,1),(3,1)],263544,0x100000000000000000000000000000000000000000000020000000000000000000400000000004002000000000000000000000000000000000000400000000008200400000000001000000010000200000000000000080000000000000000000000000800000000100000000000000000000000002000000000000020000000000020000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000040000000000000000000000000000000002000201800000000000000000000000000000000000000000020000000000000000000000000010000000000000000000008000000000000000000000000000000000000000000000000000040002000000010000000400000010000000000000000028001202000000000000000000000000000000000000000002000000000000000000000000000400100000000200000000000000000000004000004000000000000000000000000200000000000000000000000000000040000008000100000080000000000000000000000000000000000000400000004000000000000000000000000000000100000000000000000000000001000000000000000000000000000800100000000000000000000000008000000000000000000000000000000000000408000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000400000000000008000000000000000000000000000000000000000800000000000000000000000000002008000000000000000000000000280000000000000000000000000000000000000004000000000000000000080000000480000000000000000000000000000000000000000000000000000000000000000000000000000000000000080800000000000001000000000000000000000000000000020000000000000000100400000000000000000002000000000100000000000000000000000000000000000020000000020002000000000001000000000000000010000000000000000000000000000000000010000000000000000000000020000100000000000000000002000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000001000010000000000000000000000000000000000000000000000080000000000000000800000200000000000020000000000020000000400000004000000000000000000000000000000000000000000⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,2),(2,3)],252158,0x8000000000000010000000000000001000000000000000000000000008000000000000000000000000000000000000000080000000000000000000000000000000000000100000000000000000000000000000000000000002000000080000000010000000000000000000000001080020000000000000000000000000000008000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400008000100000040000000004000000000020000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000200000000000000000000000000000000000000000000400000000000000000000000004000200000000000000000000000000000000000000000000000000000000000000000000000400010000000000000001000000000000000040000000000000000000000000000000000000000000002000000000100000000000000000000000000000000000000000000000000000000000100000000000000000000010000000080020000000000000000000000000000001000010000000000000000008000000000000000000020000000000000000001000000000000000000000000000000000000000000000000010000000000000000000020000000000000000000000000000000000000002000000001000000020004000000100000000000000000000000000000000000000000000000000000000000000000000000000004008000000000000000000000000000000080000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000040000000002008000000000000000000000000008000000000400040000000100200000100004000000000000000000000000020000000000000000000000002000000000000000000000000000000000010000000000000000000000000000000000000080000000000000000000000000000000000000000000400000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000200020000000000000200002000000000000000000000000000000000000000000000000004100000020000000000000000000000020000000000001008000000020000000100000000000000000000000000000000000000000000000⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,2),(3,2)],252072,0x20000000000000000000000000000000200000000200000000000000000000000000000000000200000000000000000000100000000000000000000000000000000000008000000000004000000000000000000000000400004000000000880000000080000020000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000001000000000000000000000100000400100000000000200000000000000000000000000000000000000000000000000010000000000000000000000000000000000002000000000000000000000000000080000000000000000000000000000000000000000000000900000000000000000000000000000000000000000014000000000000000000000000000000000000000008020000000000000000000000004000000000000000000000100001000002000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000010000000000000000000000000000000000000000000000040000000000000000000000000000000000000010000000000000000000000000000000000000000400200000000000000000000000000000000000200000000400000000000000080000000100000000000000000000000000000000008800080000000000000000000000000000000000000000000000000000010000000100000000000040000000000400000000200000800000000004020000000000000000000000000000000000000000000000020010000004000000000000000000010000000000000000000000000000000000000001000000000000000080000000000080000000000000000000000000000008000000000000000000000000000000000400000000000000080000000000000000000002040000000000000000000000100000000000000004000000000000000000010000001000000004000000000000800000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000408000000000008000000002000000000000000000000000000000000000000000000000000000000000000080000000000080000000000000100100440000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000020000000000000000000000000000000008000000200000000020020000000000000000000000000000000000000000040⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,3),(2,4)],267200,0x20000000000000000000000000000000000000000000000000200000000000000000100000000022000000800400000001000000000000000100000000004000000000000200000000000000000080000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000040010000000000000000000000000000000000000800000000000000000000000000020000000000000000800000000040000000000000000000000000001000000800000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000820004020000000000000000000000000000000000000000000000000000000000000000100000000000000000040000000000000000000000000000000000004000000000000000000000000000000002000000010000000004000000000000000000000000000000000000400000000000000000000000800000000000400000000000800000008000041000000000000000000000000000000000000000050000000000000000004000000000000000000000000000000000000000000000000000002000000000000000080000000000008000000000000000000000000000000000000001000000000000000000000000000000000000000000000400000000020000008000000000000000000020020000000000000000000000000000000000000000000000002000400000000000000001000000000001000000000000000000000000000000000000000000000000000000000000000021000000000000080000000000000000000000002000000000000080000000000000000000000000000000001000000000000000000000000004000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000100000000400000000000000000000000000000000000000000000040001000000000000000000000000000000000000000000000000200000000000000000000000000000000000000020020000000000000000000000000000000000000000000000020000000000000000000000000000000000008000040000008004000000000000000000000020000000000000100000000000000000000000000040000000000000000010200030000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000410000000000000000001000000000000000000000000000000000000000000000000000000000100000000000000001000000000000800000000000000000004000000000000000⟩]

private def primeRows_11 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,3),(3,3)],273682,0x10000000000000000000000800000000008000000000000000000000000000000000000000000000100000080000000000000000000000000000000000000000000000000000000000000000000000000000000004000200000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000020000000000000000000000040000100000000000008000010000000000000000800000000000000000000000000000000000000001080000400000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000010000280004000002004000000000000000000000000000000000000040000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000001020000000010000000000000001000000000000000010080000000000000800000004000000000000000000000001000000000000000000200000004000000800000000000000000000000a00000a00000400000000000080000000000000000020000000000050000000000000008000000004000000000000000060000000000000000000000004000000020001000000000000000000000010000000000000000000001000000000000000010000000000000000800000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200800000040000000000000000000000000000020000000000000000000000000000000000100080000000000000000000004400000000000000000008000000000000000000002000010000000000000100000000000080040000200000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000800000000004000000000000808000000000000004000000000000000000000000000000000000000800000000000800000020000000000000000000000000000000200000000000000000008000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000018000008000008000000000000000000000000000800000000000000000000000000000⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2),(2,3),(2,4)],270904,0x20000000000000000004000000000000000000000000000000000000000000000000008000000000000000040000000000000400400000000000004000000000000000000000000000000000000000808000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080100000000000001000000000000000000000000410000000010000000000001000000004002010000008000000000000000000000080000000000080000000000000008000000000000000000000000000000000000000000000000000200002000000000000000000008004280000000000000000000000000000000410000000010000000000000010000000100000000440000080000000000000200000000000000000000000000000200002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000002000000000000000000000001000000000000010000000000000000000000000000008004000004100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000080000000000000000000001000000000000000000000001000100000000000000000000000000000000000000000000000000000000010000000010000000000000040001200000000000001000400000000000020000000000000000000000000000000000000004000000000000000000000000000000000020000000000000040000000000000004208000040014000000000000004400000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000200000020000000000000000000000000000100000000002000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002008000000000000000040000000000000000000000000000000000000000000002000000000000000000000003000000000000000000000000000400000000000000000000000000000000000000000100000000000000000000000000000000000804000000000000000000000000000000000000000000000000000000000008000000000000000000000000020000000000004000000000000000000000000000000020000000000000000000000000000000000000008000000000400000000000000000000000000000000000000000000000000000000000000000000000004200000000000800000000000000000000000000000000000000000000000000800000000000000000000⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2),(2,3),(3,3)],267670,0x200000000000000000000800000000000001001200000000000000000000000000000000000000000000000000100000000000000000000000000002004200800400000020000000000000000000000000000000000000000000000800000102000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000001000000000000004000000000000000000800000000000000004000000000000000000000000000000000000000000000000000000088000000000000000000001020000000020000000010000000000000000000000000002000000000000000000000000000000000000000000000000000000000080000000000000000000000020000000000000000000000000000000000000000000000000000000000080000000000000000000001000000008000000000004080000000100800000000000000000000000080004000000000000200000000001000000000080000000000001001000000000000000200008000000000000400000000000000000000000000002000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000004000000008000000000040000000000080000000000000000000000420000000000000000000000000000000000000200000000000000000000000000000004000000000000000000800000000000020000000000000000001000000000000000000000000000000200000000000000000001000000000000000000000000000008000080000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000002000000000000080000000000000000000040080000400000000000000000000000000000000000000000000400000000000008000000000000000000000800000000000000000000000000000010000000000000002000000000000008000000800000000000000004000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000002000000000000100000000000000000000000000000008000000000000002000000000000000020000000000000000000000000000000000000000020000000001008000000000000000000000000000000000000000008000000000000000000000000000000000000040000000000000000000000000000000000000400000080000000000400000000000000000⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2),(3,2),(3,3)],263176,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000002000000000000000000000000000200040000000000000000100000000402000000000000400000000000000010000010000000400000000000000000000000000000000000000000000000000010000000000000020000000000000000000000000000000000000000000000000000000040000000000000000000200000000008000000020010100000400000000800004040000000000000000000000200000000000000080000000000000000000008000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000100000000000100000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028000000000008000000000000000000000000000000040000000000000010880000000000004000000100000000000000000000000000000000000000000000200000000000000220001000000082000000000000080000000000000000020000000000000000020004000000100000000000000000000000000000000000000000000000000000000000000000000040000000000000000000002000000000000000000000000000000000000000000000000000010040000020000000000000000000000000000100000080000008000000000000000000000000002000000000000000000000000000000000000000000000000000000200000000000000000000000000000044000000000002080000000000000000000000020101000000000000001000000000000000400000000000000000000040000000000000000200000000004000100000000000000000000000000000000000000080000000000004040000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000200000000000000000000004000000000001000000001000000200000000000000000001000000000000020000000000000100000100000000000000000000000400000000000300000000000021000000000000000000100080000000000000008000000000000000000000000000000000000000000000840000000000000010000000004200000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,0),(2,1),(2,2),(3,0)],260184,0x100000000000000000100000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000200000000000000000000000000884000000000000000000040000000000000000000000800000000000008000000000000000000000000000000000000000000000000000000040000400000000000000000000000000000000000000008800880000000000000000100000001000000000000000080000000000000000000000000400000800000000000400000000000000200001000000000004000000004000000000000000000000000000000002000000000000201000000000000000000000010000000000000000000000800000000000000000004000000000000000000000000000000020000000400000080000000400000000000000000000000000000000000000000000000000000800004000000000000000000000000000800000000000000000000000000080000000000000000000000000000000000020000000000000000000008000000004000000100000000000020000000000000004000000080000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000020000000000000000000010000200000008000000000000000000000000000000000000000000000000000000000000000000008000000000000000040000000002000000000000000000000200001000000000004000000080000000020000000000000000000000000000000000000000000000000000000000000000100000000040000000000000000000000020000000001001000000000000000000020000000000000000000004004000000010000000000000000004000000000000000000000000000000000000000040000000001000000000000000000000000000004000000000000002000000000000000000000002000000100000000000000080000000000000080000000000000000000000000000000000000002000c000000000000000002000002000000000000800000000000000000000000000000000000000000000000000000000000000000000100008040000000010008000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000004000000000000000000000000000000040000000000000000001000000000000220000000000000800000000000000000000000000000002000000000000000000000⟩]

private def primeRows_12 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(1,1),(2,0),(2,1),(3,0),(3,1)],252198,0x80000000000000000010000000000000000000000400000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000080000000004000800000000000000008000000400000000000000000000000000000000000000000000000000820000000000000000000000000000000000000000000000000008000010000000000000000000000002000004010002000000000000000001000000000000000000000080000000000000000000000000000000000040000000000000000000000000000010000000000000000000000000000000000000000000000040100000440000000000000001800000000080000000000000000000000000000000000000000020020000000001000002000000000000000000040000000000000000000000000000000000040000000200000000000010000000000400110000000000000000000000000000000000000000000400000000000000000000000000040000000000000000000000000000000000000000000000000000080000000000000000010000080004000000000000400002000000600804008000000000000000000200000000000004000000000000020000000080000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000200000000000000800000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000008000000000000000000000000000000000000000000000000000400000000000000000000100000000000000000000001000000010000000000000000040000000000000000000000210000000000010020000000000000000000000000000000000000000000100001000000800000000000004000000000000000000000000000000000020000001000000000000000000400000000000000000000000000000000000000000000000004000000000000000020000000000000000000000000000000100000000000000000000000000000000000000000000000000080000000000000000000040020000000000000000000000000000000000000000000000000008000000000000004000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000400800008000000000000000000000000000000100000800000000000000000040000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000040000080000000000000100000000000000004000000000000001000000⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,0),(2,1),(3,1),(3,2)],256606,0x400000008000000000000040000000000000004000000000000000000000000040020100000000000000000000000000000000400000000000000000002000000000000000000000000000000000000000000001400008000000000000000200000000000000000000000000000000000000004000000010000000000000000000000000020000000000000000000000000000000000000000000000400000000000000000000000010000000001000000000000000000000001000000000000000000000000000000000000000008000000000020000080000000000000000000040080000000000000000000000000000000020000000000000004000800000000000000000000000000000000000400000000000000000000000000020400000080000000000000000000000000000040000000000008000400004000040000000020000000000000000000000000000000000000000000000000000400000000000000000000000000020000000000000002000000010200000000000001000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000108200000000000000000000000000000000000000000000000000000000800000000000000000000000000080000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000008002000000000000000000000000000000000000000000200000000000000000000000000001000000000000000000000400000000000008000000000000002000000000000400400000000000080000000000002000800004000000000004000000000200000000000000020000000000000004000000000000000000000000008000000000000000000000000000000400010000080100000000000000000000000040000000000000000000000000000000000000000000000004000000000000000004200000000000000010000000100000000000400000080000004000000000000100000000000000000002000020008000100000000000000000000000000000020000000000000000000000000000001000000000000000000000000000000000000000000040100000000000002000000000000000000000000000000000000000000000000000000000000000000080200000000000000000000000000000000000000000000000000000000020000000000000000000010000000000000400000000000⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,0),(2,1),(3,1),(4,1)],238236,0x8000000000000000000000000000000000000000000000000000000000000000000800000000000000014000001000000000020000000000000000000000000000000000010000000000000400000000000000000000000000000000000000000000000000000400000000000000000000100000000000000000000000000000000000000000800000080001000020000400000800000000000000000000000000000000000000000000000000000000000000000400000000000020000000000000000008000000800100000000000000000000000000000000000000000000000000000000002000000000020000000000000000000000000000000000000000000010008000000000020000000080000000000000000000000080000000000080000000000000201000000000000000000000000000000000000000000000100000080000000000000000000000000000000010000000000000000000000000000000000080000000000020000008000000000000000000000000004000000000000000000200001000000000000000000000000000000000000400000000040000000000010000008000000000000000401000000400000004000000000000000000000000002000801000000002000000008000000100000000000000000800000000010000000000000000020040000000000000000200040000000002000000000010000000000000000000000000000000000000000080000000000000000000000000000000000000000200000000000000000000000400000000000000000000000000000000000000000000000000000000200000800000020000000000000000001010000000000040100000000000000010000000000000000000400009000000000000000000000000000000000000000000000000090001000000000001000000000000100000800000010000000000000000000000000000002000000000000020000000000000000040000000000000000000000000000000000000000000000000000000004000000004000000200080004000000000100004000000000000400000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000001000000000000000000000000000000000080000000000000000000000000000000000010000000000000201000000000000000000000000000000000000000000000000000040000000000000008000000000000000000000000000000000000000000000000000000020000000010002000000400000000000000000010800000000000000000000080000000⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,1),(2,2),(2,3),(3,1)],270816,0x2000008000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000001000000000000000000000000000000000000000000000000000000000004000020000000000000000000000000000000000080000000040040000000000000000000100000020002000000010000000004000000000000100000000000000000001000000000000000500000000000000000000000000000000800000000000000000000000000000000000000000000080000000000000000001200000040000000000001000000000000100000000000000000000000000000000000000000000800000200000000000000040004000000000000000010200000010000000000100000000000002000000000000000000000000100000008000000000000000000000080000000100000000000010000000000000000000000000200800000000010002000000000000040000000000000000100000000000000000000000000001000000000000000000200000000000000000000000000000000100000000000000004000800000000000000000000800000080000000000000000000000100000100000000000000000000000000000000800001000000000000000002800000000000000000000000000000000000020002000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000040000000000000000000000000000000004000000000000000000400000000400000000000000000000100000000000000000000000010000000000400000020000001000000800022000000000040000000004000000000000000000400000004000000000000010000000000000000000000402000000000000000000000000000000000010000000000000000000000000000000008000000000000000000000000000010000000000000000000000001004000000000000040000000000400000000000000000004000000000000000000000000000000000000000002000000000000000000000000000200000000400000000000000000000000000000000000000000000040000000000000800000000002000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000002000000000000000000400000004000000000000000000020000000000000000000000000000020000000000000000000000000020008000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,1),(2,2),(2,3),(3,3)],281794,0x100000000000000000400000000400000000000100000000200011000000000000000000000000000020000004000000000080400000100000000180000000000000000000000000000000000010040000000000000000000010000000000000800000000000000000000000000800000000000000000000000000000000040000000040000008000000000000000000000000000000000000000000400000000100000000000000080000400002000200000000001000000000000000000000000000000000000000000000000000008002000000000000000000000000000000000000000000000200000000000800000000000000000000040000100000000000000000000000001c000000000000080000000000000000000000002000040100040000000000000800000000000000004000000000000000000000000000800000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000080000c00000000100000000000000000010400000020000000000000020080000000010000000000000000000000080000020400000000100000000000000000000000000000000000000000000000000004000000000000000000000000100040000100000000000000000000000000001000000000000000080004000000000000002000000000000000000000000000004000000000000000100000000000000000000000000000000000000000000000000008000000000000000000000000000000020000000000000000000000000000000000000000000000040004000000000000004000000000000000000000001000000000000040000000040000020000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000040000000000000000000000000000000000010000000000002000000000800000000000000000000000000800000000000000000000000000000000000000000020000008000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000002000000000000000002000000800000080000000000000000000000000000000000000000000800000000000000000000200000000000000000000022000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000040⟩]

private def primeRows_13 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(1,1),(2,1),(2,2),(3,2),(3,3)],267584,0x800000000000000000000000000000000000200000000000020002000000000400000000000004002000010000000000000000000000000000020000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000040000000000000000000000000000400000080000000000000000000001000a0000000000000200100000000000000000000000000000000000000000000000000000008000010000000000000000000000000000000000000000000000000000000000000000000000010000000000000200000000020000000000200000000000020000000000000000000000000000000000000000000000000000000000000000002000008000000000000000000000400000000000000000000000000000001000000040000000000000000000000000000000000100000000000000000000000000000000000000800000000000000000000001000000000000000001000000000000000000000000000000000000000000000000002000000000000000000000001010000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000008000000000000000000000000000000000000000200000000000000000400000000000000000000000000000000000020000000000200000000000000000800000008040000000000a000000020000000000040020000002000000000000000000000008000000100010000000000000000000000000000000000000000000020000000000000000000000000000000006000000000000000400001000000100000000000000000000000000000000000000101000000000000000000000020000000000000000000000000000000000000004010000020200000000000000000000200000000000000000000000401000000002000000000000002000000000000000000000000000000000000000040000000000000000000000000000000000002000000000008000000000000000000000004400000000000000000000000000000000000000000000000000000020010000000000000000000008000000000000000000000000000000080000000000400010000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008002000000000000000000000000000000001000000000000000000000000000000000000000200000a00000000000000000000000002000000002000000000000000000040000000000050000000000000000000000000000000000000000100000000000000000000500000000000000400000000000000000000000000000000000000⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,1),(3,0),(3,1),(4,0)],254734,0x400000000000000800000000000000000000000000000000000000000000000001000000000000400000000080000000004000000000000000004000000000000000000000000008000000000000000000000000000001000000000000200000000008000000402000000000000000000000000000000000000001000000000000000004000000000000000000000000000000006000000001090008200000000000040000000000400000000000000000000000000000000400000000000000000200000000000000000040000000000000800000000000000000000000000000000000400000000000000000000000000000000000002000000000000000000008000000011000000000000000400000000000000800000000000000000000000000002000000000000000000000000000000000200002000000008000000000000000000080000000000000000000000000000040000000000000000000201000000000000000000000000000000000000000000008000000000000000000000000000000000000080000000000000000000000400000000000000000040000000000000000000000002000000004000000000000000000000000000200000000100000010000000000080000000000000000000000000000000000000800000000000000000000080000000000000000000000000020000000008000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000040000000000000000000000000008010000000000000000000000200000000004000000000080000000000000012000000010800000000000000000100002020000000000000000000000000000004080000000000000000000000000000000000000000000000000000000000000000000002000000800000000000000000000020000080080000000000000000000000000000000000080000000000000004000000000080000000000002000000000000000000000080000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000008000000000000000000004000008000000000000000000004000000000100000020000080000000000000000400040000000000000000040000000004000000000000000000000000000000000000220002000000000000000000000000000080000000000100000004000000000000000800000000000000000000000000800000000000000000000000000000000800000000000000000000000000200000000000000000000000000000000000000010000008000000000000000000000000000000000100000020⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,1),(3,1),(3,2),(3,3)],273722,0x100004000001000000000000000000000000000000000004000000000000000008000000000000000000000080000000000008400000000000000000000000000000000100000080000000000000000000000000000000000000000000010004000000044000000000000000000000000000000000000000002004020000000000000000010000000000080000000800000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000010000200000000400080040004280000000000020000000000000000200000000000020000020000000040000000000010000000000000000000000000000000000000000000000000000000100000000080000000000000084000004000002000000002000000000000000000000000000220000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000400008000000000000000000000008200000000000000000200000080000000200000000000000002000000000000000000000000000000010000000000000000000000000000000000000000112000000000000000000000000000000000000000000000000000040200020000000000000200000100000000000000000000000000000020000000000200000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000100000000002000000004000000000000000000000000000000000000001000000100000080000400000000000000000400000000000000000000000008000000000000000000000000000002000000000000000000000000400100000000100000000000000000060000000000000000000000000000000000000000000000000000010020000000000000000000000000000000801000000000200000000000000000000000009000000001000000000000000000000100100810000000000000000000002000000000000000000000000000040000400000000000000000000010800000000080000002000000000000000000000000040000000000000000000080000000000000040000000040000000000000000000000000000001000000000008000000000008010000000000000000000600000100⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,1),(3,1),(4,0),(4,1)],236364,0x8000000000004020000000000100000000800000000000000000000404000010100000000000000000000000000000000000000000000000000000010000000000000000200000000000000000000000000000000800000000004008000000000000000000000100000000000800000000000000000000000800000000000000000900000000000000000000000000000801000000000000200000001002000000000400000000000000000000000000000000000000000000000000100000000000010000000000000000000010000000000000008000000000000000000000008008000000000000000000800000008000000000000004000000000000001000004000000400000000001000000000000000000000000000000000000000000000010000000000000000000000000001000000000000040000000000000000100000000000010000002000000c0000000000000000000000000000000000000000000000400020000004000000000002004000000000000200000100000000000000400000008000000000000000000000000000000001000000000000000000000000800000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000002000000000000000004000000000000000000000000000000000000000200002000000000000000000000108000000000040000001000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000200000000000000000000000000000000000000000000002000800000000000000008000100000000000000000000000000000000200000000000000040000000000000000000000002020000000002000001000000000000000000420000000000000000000000000000000000200000000000000000000000000000000000000400000000000010000000000000000000000000000000000000000001000000000000000000040080000000000000000000002400000000000000000000000000100000000020000000000000000000000000080000000000000002000000000000000000000000000000010000000000001020000000000000000000000410000000080000000000000000000008000000000000000000000000000000000000000400010000000000000000008000000000000000008400000000010400000000000000000000000000000000008000000000000000000000000000000000000000000000008000000000000000000000100000c0000000400000000000000000000200000000000000000000400000002020000000040000000800000000⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,1),(3,1),(4,1),(5,1)],243248,0x20000000800000000000000000000000000020000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000400000000000000800000000000000000000000000000000000000000000000000000000000002800000000000000000000000000000000000000000000000000000000000000000000000000000000080900000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000008080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000800000000000000000080000000040000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000100000000800000000000000000001000000000000000001000000000000000100100000000000000010000000000000000000000000000000000000000000000000000800000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000400000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000⟩]

private def primeRows_14 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,2)],273750,0x400000004000000000000000000000000000000000000000400000000000200000000000000000000000004000000000000000000000000000000000000000000002000000000000000041002800000000200040000000000000000000000000000000400000000000000000000003004000000000000000000000000000000000000080000000000800000200400002000000000000000000012000000400000000000080000002000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000020001000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000200000009000800000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080001000000004000000000020000000000000400000000000000000000000000000000000000000000100000000000000000000000000000000002000000081000000000000000000000000000000000000000000800000400000100000000004004000000000000000000000000000000000000000000000000040000000000000000000000000000010000000000002000000000800000000000020080000000000040000000000400000040000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000800000000000000000000400000002000000000001000800000000080000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000800000000010000000000000000010800000000000000100000000000000004000000000000000000004001000000000000000000000080000000000000400000000000000000000000000000000000000000000004000000000000000001000000000081000000000008000000202000000000001000000204000000000000000000000000000100000000200000000000001000000000000000000000000000000200000000000000000000000000000020100002800000000008000002000000000000100000000000004000000000000040000000010000000040000080000000000000010000000000000020000000000008000000000000000002000000100000000000000000000000000000000000000200000000000040020000000400000000020000000000000004000000000000100000000000000000000000000000140000⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,4)],263120,0x800000000000000000000000020000000010000000000000000020000000000000000000000000000000000000008000000000000000000000000000010000200000000000000000000000000000044000000000000100000000000000000000000000000000000000004000000001000000000000000000008000400000000000000000000000000000000000000004000008000000000000000080000000000000000000000000000000008000001000000a000000000000000000000000000000000000000000000020000008000004000000000000000000000000000000000000100000000000000000040000000000000040000080000040100000040000000000000000000000400040000000000000000000000000000000000800000000004000000000100000000000001001000000000400000000000020000080000000000000000000000000000000000000000802000000000000002000000008000000000020000800000400000000400000000200000000000000000000000000000000000002000040000000001000000000000000000001080000000000000000100080000000000000020000000000000000000000000100800200040000000800000000008000000000000200000004000000000008000100000000000000000000000000004000000000000000008000000000000090000000000000200000000000000000000000000000000000000000000000000000000000800000002004000000000000400000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000200000000020000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000040040000000000040000000000000000000000000000000000000000000000000008000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000000000000000000000000000000000000000000000000000000001000000000000008000000000000000000000000100000000000000000000000000001000000000080000000020000000000000000100000000000000080000000000000000000000000000000000000000000000000002000100100000008000000000000000000000000000000000000000000000000001000000000000000000000000000000000000008000000000000000000000000040000000000000000000040000200080000000000000000000000000400⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(2,2),(2,4)],272596,0x200000000000000000000000000000280000008000000020000000001000000040000000000000000000000000000000000000000008000002000000000008000800000000000000280000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000030000000000000000000000000000000000000000000000000000420202000000000400000000000000000100000000000000000000000000000000000000000000000000000000800000000080000000000000000000000000000000000000000000000000000000000000000000000000000009000000000000000000000020000040000000000000000000000000000000000008000000000020004000000000200000400000000000000000020080020000000000000000000000000000000000000000200000000000000000000000000100000000000000000000800400000000000000000000000000000000000000000100000000000000000000100000000000000000000000000000000000000000000000000000000000000000000080800000000000000000000000000000004020000002000000000000000000000000000000080000004020000000000000000000001004000000000000090000000000000000000000010000000100000000000000000000000000000000000000000000000004000000000000080000000000000000000000008000000800000000000000000800000800000000000000000000000000000000000000000000004000000000000000020000000000000000000000000000000000000010000000000000010000000000000000000000000100000000000102200000000000008000008000000000000000000000000000000000000000000400000000820000000400400000000000000000000000000000000000000000000100000080000000000000000000000000000004000000000810000082000000000000000000000000000000000000000000000000000000000000000000000000800200000000000000000000000000000000000000000000100000000000000000000010000000000000040010000010080000000000000200000200000000080000000200000000000100000000800000000000000000000000000000000000000020000000000000000000000000800000000000000000000000000000080000000000000000004000000001000000000008000000000000000000000000000000000000000000001200000000000000000000000001000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000020000000000000000000000000010000000⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,0),(2,1),(2,2)],282162,0x800000000000000000000000000000000000000000000000000000000000000000000000020000000000000000010400000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000080000000000000800000000000000000000000000000000000000000000000800000000000000000000800000000000008000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000001000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000800000000000000000000008000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000100000000000000000000000000000000000000000000000000000000000000000000⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,1),(2,2),(3,1)],272572,0x400000000000010080000000000000000000100000000000000080000000000001000000000000400000000000000000000000000000000000600000000000800000000000000000000000400000000080000000000000000000000002040000000000000000200000000410002000800000000000000000000000000000000000000000000000000000000000000000000000000000040800000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000800000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000200001000000000000000000000020000010000000000000000000000004000000000000000000000000000000003000100000000400000000000000000000000000000000000000000000000000000000000000000400000000000000000000000008000000000000000000200000000000000000000010800000200000000000000280000400000000000000000000000000080000000200005000001000004000000000000400000000000000000000000000000000001000000000000000080000000000000000000000000000000100000000000000000000000004000000000000000000000000000000000400000000000000000000000000020000000002000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000008000000000000000000002000000400000000002000000000000000000000000000000010000004000000000000400400000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000002000200000000004000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004010000000000040200000000000000000000000000000000000000004000000000000000400000002000001000000100000000100000000000040000000000001000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000040000000000000000000220000000000100004000000000000000000080000000200000000200000000000000000000000004000000000000000000⟩]

private def primeRows_15 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,1),(2,2),(3,2)],270796,0x80040000000000000000084000000000000000000000800800000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000100000040000000080000000000000000000000000000000000000004000000000000000800000000000000000000000000000000000000000020400001004000000000000000000000000000002000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000c0800000000100000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000001000040000000000000000000000000000000800000000000000000000000000000100000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000001000000000000000000000400000000040000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000080000000400000000000004000000000000010002000000000000000000100000000000100000000028000000000002000000000000000000000880020000000008100000000000000100000000080000000000000000008000000000800000100000000000000000000100000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000209000000000000000000000000000200000000024000000000000000000000080000000000000000000000002000000000001000000000000004000000000000000000000800000000000000000000000000000000008000000000000000000004000000020200008000000004000000000000000000002000000000000000000000000000000000000001000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000800000000000000000000000000000002000000000000000000000000000000000000000000000808000000000000000000000000000000000000100000000000000000000000000000100000000000000001000002200000000008000000000004000000000000000000000000000000000000000000000000000000000000000004000800000012000000800000000000000⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,2),(3,1),(3,2)],271858,0x1000000000000001000020080000000200000000000020000000000000000000000000000000000000000000000000000000000000100000000000000000000000008008040000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000008000000000000000100000000000000000000000000000000000000000000000000000080000000000200000000000000000000000020002000000000000000000000000000000000000000000001000000000000000000000000020000000000000000000000000000800010008004000000000000000000000000800000000000000000000000000000000000000000000000000800000000000000040000000100000000000000000140000000000000000000000000000000000040000000000000600000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000800000000008000000008002000000200100000000000000000000002000000000000010000000000000000000000000000000000000000000000000000000000000000400004000000000000000000000000000002000000040000000000000240000000000000000001000000000008000000000020200000000000100040000000000000000000000000000000000000000000800100000000000000020000000000000000200000000020000000040000000000000000000080001000000000000800000000000000000040000000000001004008000000000000000000008000000000000004000040000000000000000002000040000000000000000000000000000000000000000801000000000010000000000000000000000000000000000000000000000000040000000000000000000000100000000000000000000000800000000000000000004000008400000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000800000000000000000200000000000000200000000000000200001000000000000000000000000000000000008000000100000000004000020000010000000000000000001000000000000100004000000000000000000000000000000000000400020000000000000004000000000000000000000000000000080100000000000000000000000000000000000000004000000000000000000000000000000000000000010000000000000200000000040⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,2),(3,2),(3,3)],273596,0x8000000000000000080000010000000000000000000000000000000000000000000000000000000010400000000000400000000000000000000000000084000000000400000000000000000000000000000000000000000008000000000000010400000000000000000000040000000000000000080000000000000000000000000000000000000000080000000001000000000000000020000000000000480000100000000000020000000000000000000000000000004000000100000000000000000000000000000080000000000000000000000020000000000000200000000000000000008000080000000000000000000008000800000000000000000000000100040000010000000000000040000004020000000000000000000000000000000000000000000000000004000000010000000000000000000000000010800000000000000000000080000000000000000010000000004200000000000000000080000000000000000000000000000000000000000000000000000080000000000000000000000000000040000000000000000400000000000000000000000400000000000000000000000000000000000000000000002020001000400000080000000000000000010080100000000000000000000000000000000000000000000000000000000000000000020000000000000080000002100000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400100000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000800000002000000000000000000000004000000080000000000400000000000000000000000000000000004000000000000000000000000010000000000100000000000000000000000000000000000020000000000000000000001000000000080000000000000100000000000000000000000000000008000000000000000000000080800000000000000000000000000000000000000000000000002000000000000000000000040100080000000000080022000000800000000000000000000000000100000000000000000000000000200080000000000000000800000000000000010010000000000000000002000000000000000008000000000000000000000000000000000000000000000000000000200000000000000080000000000000000000000000000000000000000000000000000000000000000000000010000800020000000000000000000000000004000000000000000002000000000000000000000000040000000010000000000000001000000000⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,2),(3,2),(4,2)],258438,0x8000000000000000000020000000000000000000000000000000000000000000000000200000000000000000000000000000000000000200000000000000000000001000000000000000000002000000000010010000000000000000000004000000000000010008000000000000000000000000000000000000000000000000000400000000000000000000000000000000400800040000000000000080010000000000000000000000000000000000000000000000000012200100001000000000000200000000000000000000000000000008000000000000000000000000000000008000000002000000010000080000000000000040080000000000000000000000000000000000200200000000010000100000000000000000000000000000000000000100004000400000000000004000000000000000000000020000000000000000002000800002000000080000000000000008000802000000000000000000000000000000000000001200000000000000000000001000000000000000000000000000400001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000004000080000000000002000000000000000000000010000000000000000000000800000000000800000000000040000000000000020000000000000000000000000000000000000000000020000000080000000000000040200000000080000000000800000800000000000000008000000400000000200000811000000000000000000000000000000400020000000000000000000000080000000000000000000020000000000000000000000000000000000000000000000000000002000000000000000000001000000000080000000101000000000000000000000000000000000000000000000100000000001000010000000080000000000000000000000000000020000000008010000000000000400100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000002000000000100000020000008040000000000000000000000000000000000000000000000020000000000000000000000000a0000000020008000000000000000c010000000000000200000000010000000000000000000000000000000000000000000000008000000000000000000000008000000000000000000000040000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002001000000000000000000000000000000000080100000000000⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(3,3)],278092,0x80000000000000000000000000000004000000000000000000000000000000000000000000000000200000000000000040000020000000000000000000000000000010000000000000000000000000008000000000000000000000000000020000000000000010000000000000080000000000000000000000000000000000000000000000000000040000000000000002001000000000000000000000000000220000000000000000000000000000000000000000000000000000001000000000000000000000000000000000020000020000000000000002000000000000000000800000000000000000000000000000000000000000000020000000000000000000000000000000800100000000000000080004000000000000000004000000000000000000000000000000000000000000000080000000000000000000000020002000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000002000800000000000000000000000000000004000000000000000002000200080000000000000000000000000000000000000000000400000000100408000000000000000000000200000000000000000002000000000000001000000020000000000000000000000000000000000000000000008080040000002000000400000000000002000000000000000100000000000000000000000000000000400000000000000080000000000000000000000004000000000000000010000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000200000000000000000002000000000000000000000000000008000000000000000000000000000000000000000000000000000000000100000000000000000000c00000000000000000000000000008000000000000000001000000000000000000004000000000000000000000000000000000000002000000000000000000000000000000000000000000000020000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000000000000000000000000000000000000000001000000000000000800000000000014000000000000000000002000000100000000000028000000018200000000020010000000080000000080000000000000000000020000000000008000080000000800000008000000000000000000010000000000000000020080000000008000000000000000000004000000000000000002000000000000000000000000000000000020000000000000000000200000020000000000000000000000000000000000000000000000000000000⟩]

private def primeRows_16 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(1,2),(2,1),(2,2),(2,3),(3,2)],259344,0x4000010000000020000000000000000000000000000000200000000000000000000000000040000000000000000000000000000000000000000000000000000800110000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000200000000000020000000000000000000000000000000400000000000008000000000000000000000000000000000000000000000000000000000040000000000000000000000000000200000000000000084000000002000000000000000000000000000000080800000000001000000000000000000000000000040000000008000000100000080000000000000000000004000000000008000000000000000000000000000001040000000000000000000000000040000008000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000040000000000000000000000000010000000000000000000000000010000000000000000000000000000000000000000000000400000000000000020000000000000000800008000000000000042000000001000000000000000000000000000000000000000000000000000000400000000000000040000000000000c0200400000000004000000000000000000000000000000000000000000040000040000000000000000000000000000004004000000000000000000000000000000000000000000000000000000000800000000004000400000000000400008800000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000400000000000000000001008000000000000040000000000000000000000000000000000000000400000000000800000000000500000000080000000000000000000000000000000000000000000000008100000000000000000002000000000000000000000000000000000000000000000000000000000001080000000000000000200000000000000000000000000000200000000000000000000000000000000000000008000002000000000000000008008000000000000000000000000000000000000000000040000000002000080000000000000000000000010000000000000000000000000000000000010000000000000000008000000000000000000000000004000000010000000200000000000000000000000000000000000000001000010000000000000000000000000000000000000000000000000000000000000000000000000⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(2,2),(2,3),(2,4),(3,3)],281796,0x100000000000000000000000000000000000040000000000000000000000000008100000000000000000000000000001000000000000000024000000000000000100000000000000000000000100000000000000000a000000400000000000000000000000000020000000000000000001000000000000000000200000000000100000000010000000000000000000000000000000000000000000000800000000000000000000080000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000000000000000400000000000010000000000000000000000000000000000000001000100000000000000000000000000000000000100200000000040000000000000000000020000000000000000000200800000000000000001000000000000000000000000000000000000000000000000000000000000000000100000000000000000100000000000000000000000000000000040000000000000000000000000000000000000000001000000000000000000000000008000000000000000400000000000000800000000000a00000041000000000000000000000200000200000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000000000000000008000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000020010000000000000000000000000000000000000100000000000000000000000000000000000000000000004000000800008000000000000000000000000004000000000000a000000000000000000000000000000000000000000000000000000080000000000000000000000000400000000000000004001000000000004000008000000000010000200000002000000400000000000000000000000000001000040080000000004000000000000000000000000000200000000200000000000000000000000000001004000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000240008000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000002000000000000000000000001000800000000140000000010000000000000000008000000040020000000000000000000000000000000000000000000000000004000000000000000000004000000000001000000000400000000000000000000000000200020000000500000080000000000000000000000000c00000000000000000000000000000000⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(2,2),(3,2),(3,3),(4,2)],254290,0x2401020000000000000000002020000800000000000010000000010080000000000000000000000200000000000002000000000000020000000000000000000000000000000000000000000006000000000000000000000000000000000000500000000000000000000000000400000000000000000800000000000000000000000001000000000000004000000000000000000000400000000000100000000000000000000000000000000000000000000040000000100000000000000000000000000040000000000000000001000000000100000000000080000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000004000000000000000010100000000000400100000000000000000000000000000000000800000000000001000000400000000080000000000000000000000040000000000000000000000000002000000000000001820000000000000000000000000000000000000000000000000000200000001000000000000000000000000010800000000000000000006000000200400000000000000000000000000000000020000000000000000000200000000000000000000000000010000000010000000010480000040000000000000000000000000000004000000000090000000000000000000000000000000000000000000000000000000000000000000000000000800000008000000000000000000000000000000000000004000000000000000000000000000000002000000000000000000000000000000002000000000000000000000000000000000000000000040000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000020000000000000000000002000000000004000000000000000000000000000000000000000004100000000000000000000000000000000000000000001000000400000000000800000000000000000000000004000004000001008000000000000000008240000000000010080000000000000000000000001000000000000000000000000000000400000000000000080000004040000000000000000000000000200000000000000000000000000000000000000000100000000000000000000000000000000000000000200000000000000000000100000000220000000000000000000000000000000080000000000000010000000000000000000000000000000000000008000000000000800020000000000400000000000000004000000000200000000000400000040000000002080000000000000800000100000002000000000100000000000200000000000000000000000000000000000000000000000000000000⟩,
⟨[(0,0),(0,1),(0,3),(0,4),(1,1),(1,2),(1,3),(2,2)],252276,0x4000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000004000000000000000000000000000000000000000000008002000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000100000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000002000100000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000008000000000000000000000000000040000002000000010000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000⟩,
⟨[(0,0),(0,1),(0,3),(1,0),(1,1),(1,2),(1,3),(2,1)],242406,0x100000000000004000000000000000080200000000000200000000000000000000000000000000000020000000000000000000000000000000001000000000000000000000000000000000000000000000000000010000000000000000800200000000000000000000000000002000000000000000000000000000400000000000000000000000000040000000000000000100000000000000000200003000000000000000000000000000000000001002000010000080000008000000000000000000002000000000000000000000000000000000000200000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000408800000000000000000000000000000000000000000000000000000000020000000000000000040000000000000000000000000080000000000000000000400000000000000000800000000000000000000010000000000000080000000000000000000000000000000400000000000000000008001000000000000000008000000000000000000000008000000000000000000000002000000000040000000000000000000000000000000000000000000000080000000000000000000000000000000002020000000000400000000000000000000000000000000000000000000000000000000000100000001000000000000010000000001000000800000000000000000000000000000000000000000020000000000000004000000000000000000000000000000000000000000000000000020000000000000080002000000100000040000000000000000000000000000000000000802000000000000000000000000000400000000000000000000000000000000800000000040000000000001000000000000400000000000000000000000000000000000000000000000001000000000000020000000000000000000000000000000000000000000040000004000000000004000000000000000000020000000000000000100000000000000000000000000000000000000000000000000000040000000000002002043000000000000c0000000000000000000000000000000000000000000000000000000000000000100400000000000000000000000000000004000000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000004000000100000100000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000004000000000000⟩]

private def primeRows_17 : List FactorRow := [

⟨[(0,0),(0,1),(0,3),(1,1),(1,2),(1,3),(1,4),(2,1)],247878,0x40010000000000000000000000000000000000000008000000000010000000000000020000000000000000000000000000100000400000000000801000000000000000000000000000000000000000000000020000000000100000000000000000080000000000000040000000000000000000000000000000000000001004000000048200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000001000000000000000000000100000008000400000000000000000000000010000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000040000080000000000000000000100000000000000000000000000000000000000001000000000000000000000000000000800000000000000000000000000004000000000000000000000000400800000000000000000000000000000204000000000000000000000000000000000000080000000000000008000000000080000000000000000008000c0000000000000000000000000000000004000000000000000000000000001000000004000000000000000000000000000800000000000000000000000000000000000000000000002000000008000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000200000002000000000040000000000200000000000001000000000000000008000000000000000000000000000100000000000800000000000000000000000000000000000000000000000000000000000000000010000000000000000000004000000000000000800000040000000000000000000000000800000000000000000020000000000400000000000000000000010000100000000000000000000000000000000000000000200000000000001000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000001000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000800000002000000000000002001000000000000000000000010000000000001000000000000000000000040100000000004000000000000000200000000000000000000040000100000000000000000000000000000000000000000400001000000000010120000000000000000000000000000100000000000800000000000000000000048000000000000000000000000000000004000000000000000000010000000000108000000400000000000000000001000002⟩,
⟨[(0,0),(0,1),(0,3),(1,1),(1,2),(1,3),(1,4),(2,2)],246704,0x20000000000000002000000000000000000000000000000010004002000000000000020000000000000000000000000000000000000000000000000000000000200000010060100000000000000000000000200000000000000000000000000000008002000000000000000000000000000000000000000000800000000000000000000008000000000000000000000000000008000000000040000010000000000000000000000000000000000000000000040002000400000000000000000000000001000000020000000000102000000020000000000000000000000000000000000000000000000000000000000000002000000000088000000200000000000000000000000000000000000000000000008000008000000000000000000000000000000000000000000000000008008000000000000000000000000400000040000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002080008000010000000000000000000000000080000000000000000010000000000000200000000000000000000000000000000000000000000000000008000000000080000000000000000200010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000200000020000000000020100000080000000000000000000800000000000802000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000200000000000000004000000000000000002000000000000000000000000000000000000000000000000021040000000080000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000008040000000000000000000000001000000000000000000000000000000000000000000000000000000400000100000000000000000000000000000000000080000200000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000001000000000000000000000000001000008000000000000000000000008010000000000000000000010000000000000000000400000000000000000000000000000000000000000000000000000000020000008000000200010000040000000000000000000000000000000000000000400000200000000000000000000000000000000000000000080000000000000000010000000000000000000000000000000000000000000⟩,
⟨[(0,0),(0,1),(0,3),(1,1),(1,2),(1,3),(1,4),(2,3)],236406,0x40000020000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000800008000000000000000000000000000000000000000000000000000000000400000020000000000040000000000000000000000000000000020000000002000000000000000000000000000000000000000000000000000000008040000000000000000000000400008000000000020800000000000000000000000000000000100000008004000000000200100000000000000000000000000000000000000000010000000000000000000000000000000002000000000000000000000000000000010000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000005000000000000000000000000100000000080000800000000000000000000014000000000030080000000010000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000010000000000000400000000000000000000000000000000000000000020022000000000000080100008000000000000000200040000000000000000000000000000000000000000000000000000000000000020000080000000000000000000010000000000024000000000000000000000000000000000000000080000000100000000000000000000000000000000000220000000040000000000000400000800000000000000000800001020000001000800000000000000000000000000002000000800000000000000200000000000000000000000000008000000000000800000000000000000200000000000000000100000000000010000000000000200000000000000000000000000000000000000000000100000000000000000000000000010100000000000000002000000000000000000000000000000000000000000000000000000020000000000000000000100000100000000000000000000000000000000040000000000800000000000000000000000000000080400000000000000000000000000000000000000000000000000000000200040000000000⟩,
⟨[(0,0),(0,1),(0,4),(1,1),(1,2),(1,3),(1,4),(2,2)],253340,0x1000000000000000000000400000000040000000000001000000000000000000400000000000000000000000000000000000000000200000000000008000000000000000000000080000000000000000100000000000000000010000000000000040000000800000010000000200000000010000002000000000002000000020000000000000000000008010400000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000020000000000000000000000000000100000000000000000000000008000010000000000000000000000000000000000000000000000000000200000000200000000000000000000000000000000000000001000000000000000080000000010000000000000000000000000000000000000000000000080000400080000000000000400000000000000000010000000000008000000021000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000020000000004000000000000000000000000000100002000000000000000000000020000000000800000000000004000000000000000000000000000000000000000000000000000000000000000000200000000000000000000081000000000000000000000000000021000000400000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000080000000000000000000200000000000000000000000000000000000000004000000000000000000000000000000000002000000000000000000000100000080000000200000000000000000000000000001000000000000000000000020000000000200000002000000000000000000000000008000000000000000000000000000001000000010000000000000000000000002400000000000000000000004000000000200000000000000000000000000004010000000000000000000000000000000040001000000000000000000000000000400000000000000002040000000000400000000000080000000000000000000100000000200000000000000000000200000000000000000000000400000000000000000000000000000000000000000100000000000800000000000001000000010000000000400000880000000000400000000000000000201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000080000000000000002000000000c000000040⟩,
⟨[(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1)],239692,0x40000000000000000000000000000008000000000000000000000001000000000000000000000000000000000000000000000210400000000000000000000000000000000000000000000008000000000120000000000008000000000000000000080000000000000200000000000000000020000000000000000000000000200000000000000000000000000000000000000000000000000000040000000000000000000000000000000200000040080002008000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000002000000000000000000080000000000000000000000000008000000040000000000000000000000000000030000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000001000000020000008400002000000000000000000000000000000000000010000010040000000004000000000000000000000080000000000000000000000000000000401000000040000000000000000200000000000000000000000000000000000000000000000000000000000840000000000000080000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000004000000000000100000000000000000000020400000000000000000000040000000080000000000000000001000000000000100000000000001000000000000000008040000000002000000000000000000000000000000000000008400200000001000000080000000000000000000000100000000000000000000000000400000000000000000000400000000000400100000000004000000000000000000002002000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000002000000000000000000000000008000000000000000000000000000600000000000000000000000000000000000000000000001000000000000000000000000010000000000000040000000000000000000000000000400000040000000000000800000000000000040000000400000000002000000000000000000100000008001000000000000000008000000000000000000000000008000000000000000000000000000000010000000000000002000000000000000000000000000000000000000000000000000000000000000000400002000000000000000000000000000000020000000020000000000000000000000000000000000000000002000000000000000000000001000000000000000000000000000000000000000000000000000000000000010000000000000100000000000000000000001⟩]

private def primeRows_18 : List FactorRow := [

⟨[(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,3)],243472,0x40000000000000200000000040000000000000000000000000000000000002000000000000000000000000000000000000000000000800000000000000800000000200800000000000080800000000210000000000000000000000000000000004000000000000000008100000004000000000100800000000000000000000000000000000040080000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000100000000000000000000000000000000000000304000080000000000000000100000000000004000800000000000000000000000000002000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000808000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000008000000000000000000000000000000000000000000080000000000000000008000000000000008000000000000000004000000000000000000000000000800000000001000020200000000000000100000000000050004000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000010000000000000000000000000100000004000000000000000000080000000000000008000000040000000000000004020000000000008000000000000000000000000000001000000000000000000000000802000000000008000000000000000000000000000000080000000010000080010010000020200000000000020000000000000000000000000000000000000000008000000000000000000000000100000000004000000001000000000000000000000000000000000000000020000000000000000000000000000008008000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000200000000000000200040000040000000000000000000000000100040004000000000000000000000100000000000000000000200000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000010000000000000000000840000000000000000000000000010000000000000000000000000000000000000000000000000000000210000000000000000000000000000000000000000000000000000000000000000200800002000000000000⟩,
⟨[(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,1),(2,3)],252072,0x1040000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000001000000000000000000000000000000000000008000000000008000000000000000000040000000000000000020000000000000000020000000000008000000000000000000000000000000000000000040000000000000280000000000004000102000000000000000000000000000000000000000800000000020000000000800000100000000100000008000000000000000000000000000000000000000002800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040400000000800000000000000000000000000000000000000000000000000000000000000008000000400000000000000000000000000000000000000000000000000000000000000000000000000002001200000000001040000000080000000000000000000000000000000000000000000000080000000000000002000000020000000000000100000020000000000040000000000000080000000000000000000000200000000000000000000000000080000000000000000000000000001000000000000008000000000004000200000000000000000000000000000800400000000000002000000000000000000000000000000000000000000000000201000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000002008000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000004000000000000004000000000010000000000000020000000000000000000010020000000000000000080000000000400000000000000000000000000010100000000000800001000000000000000000000000000000000020000000000020000000002000000000000000000000000000000000000000000010400000000020000000000000000000000000000000000000000000000400000000000000000000000000000001000000000000000000000000000000000200100000000000000200000000000000004000000000000000000200000800000000000000000000000020000000020080000000000020000000008000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000⟩,
⟨[(0,0),(0,1),(1,0),(1,1),(1,2),(2,2),(2,3),(3,2)],270978,0x800000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000800000000000000000000000002000100001000000000000000008000000000002000800000002000000000000000000000004000000000000000000000000020000000000002000000000000000000000000000002000100000000000000000000000000000000000000000000000000080000000000000000000000000000000100040000000000000000000000000800000000200000000000000000000000000000000008040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000200000000000000000000000400000000000000000000000000000000000000000000000000000040000000000020000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000004000000000000000000000000000000000000000000000004040022000100000080000000002004001000000000000010000000000000000000000000000000000000000000000000004200020000000000000000000000000020000000200000800000000000000000010004000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000400400000000000004000000000000000002000000000000000000000000000000000000000000000000000000000000000000000004000080000000000000000000000000000000008000000000010000002000000000000100000000000000000000005000000000000000000000000000000000000000000000000000001000000000000000000080000000000200000000000000002000000000000000000000000000020008000000000200000000000000000000000000000000000000000000000000000000000000000000080000400000000000800000000000000000000000000000000000000000000000000000200000000100000000000000000000000000000000000008000080000000000000000000000002000000000000004000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000200000000000000000000000008000000000000000000000400000000000000000000000004000000000000000000000000000000000000000080000000000000000100000000000000100000000000000080000000000⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(1,5),(2,2)],253454,0x2000100000000000000002000000000000000000004000000010000000000000000000004000000002000000000080400000000000000000000000000802000000200000000000000000000000000000000000000000000000000000000000004100000000000000000000000000000000100000000000000020100008800000000000040000000000000200000000000000000000000000800020000000000000000000000000000000000000000010000000000000000000000000000000800000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000010000000000000000000000000000000000000000000010000000000000000800000000000000000000000000000000000000000000000000000000000000000000000002000040000008000000000000000000000000000000000000000000000000000000002000001000000000000000000000000000000000000000000000000020000000000000000000000000000000002000000000000000000000000000000000000010000000000001000000000000000000000000401000000000000001000000000001000200000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000004000000000000000000000200000000000000040000000000000000000000000000000080000000000000010000000000000100000000000000000000000000000000000002008000000400000100000000000202002001400000000000000000080202000000000000000010000000000000800020000000000004000012000000000001000000000000000000000000000001000000000000020000000000000000000000000000000000000000004000000000000000400000000404000000000000000000000000000000000000000000002000000000000000800000000000000000000000000000000080000000000000000000100000100000000000000000000000800000000000000000400000000000040000080040000000400000000000000200000000000000000800000000000000080000000000000000000400000400000000000000000000000000000000000000800000000000000000000000000000000000000001000000000000000000000000000000010000008000000000000010000000010000000000000000000000000008200000080000000000000000100000000000000000000000010000000000000000000000000000000000004000000200000000010000040010000000004000000⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(1,5),(2,4)],248836,0x400000000000000000000000000000000000000000004000000000000000000000000000000000000000000002000000000100000080000000000000000000000000000000000000400000000000000000000400000000000000100000000000080008000000400000008000000000000000020000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000100000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000800000000000000000000000000000000000000000000000000000000000000000000000000100200000000000000000001000000000000000001000800000000000000000000000000000000040000000000000400000000008000000000000000000000000008000000000000100000000000000000800000000000000000004000000000000001000000000001000000000000000000000000204000000000000000000000000000000000000000000000000000000001210000200000100000000000040800000000000000000000000000000000000002000000090000000000000000000000000000000000000000000000080000000000000000000000000000000000000010000000000000000000000080000002000000000000000000009000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000100000000400000000000000000000000000000020000000000000000000000000000000000000000100000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000420000080000400000400000000100000000050010000001004000000000000000000000000000000000000400010000000008000000000002000000000000000004000000080000000000400000000000000000000000000000000001000000000040000040800000400000020010000000000000000104000000000000000000000000000000010000000000000000000000000008000000040000000000000000000000000000000000100000000000000200000000000000000000000080400000000000000000000000010000000000000000000000000000000000000000000000000000000000009008080000000000004002000000002000000000000000000000080000000000000000000000000000001000000000000000000800000000000010001000000010000000004000000000100000000000000000000000000000000100000000000000800000000000000008000000000000000⟩]

private def primeRows_19 : List FactorRow := [

⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,1),(2,3)],257544,0x4000000000000000000000000000000000000000008000000000000100000010008000000000000000000100000000000000000100000000000000000000000000000000000000000000000000000000000000000800000000000000080000000000000000000000000000000000000000010000000000000000004000000000000000000000000000000000010000800000000000000000000000000000000000000080000000000000000000100000000000000000010000000000000000000000000000000000000000000000000000420000000000000000000000100002000000000000000100000000000000000000000000000000000000000000800004100000000000000000000000000000000002000000000000004000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000080000000000008000000000400000000400000000000000000000000000000080001000000000000000000000010000000000000000080012002000800000008000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000001000000000000800000000000000000000040800000000000000400000000000000000000000000000002000000000000000000001000000000000000000000000000000000000000200002000000000000000000000001000000008000000000000008000000000000000000000000000002000000000000004000000000000000000000100000000000000000000000001000000000000000000000000040000000000000000000000000000000000010000000000000000000000000000001000000400000100000000000000000000000000000000000000000000000000000000010000000000000000000000000000000200000000100000002000000000000000000020000000100000000000000000000004000000000000420000000000000004000000000000000000000000140000000000000000000000000000000000000000200002000000000000000000000008004000000000000000000000000000000000000000080000000000000000000000000000000000000020000800000000000000000100000000000000000000000000000080000000000401000120000000000004000000000000000000000000000000000010800000000000000000000000082000000000000000000000000000000800000000000020000000000100000000000000000000000000000000000000000000000400000001000000200000000000000000000000000000000000000002000000000000000100000000000⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,2),(2,4)],258386,0x800000000000000000000000040400000100000000000000000000000000000000000000000000000000000000002000008000000000000000004000000000000000400000000200000000000000000000000000004010000000000000000000000000000020000040000000000080000000000000000200000000400000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000002000000000000000000400000000000004000001000040000000000480000000000000000000000020000000000000000000000000040000000000000000000000201000000000000000000000080000000000000000000000000000008000000000000000000200000000000104000000000000000000000001000000000010000000000000000000200000000000002000000000100000000200000000000008000400000000000000400000002000000000010000000000000000000000000000000000000000001000004000080000000000000000000000002000000000000000100000000000002000000000000100000000100000100000000000000000000000002000000000000000000000000000008000000000000000000000000000400000000002004000000000000000000000000000000000000000000002000000000000000000000000000000010000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000400000000000000006000000000000000000000000000000000000000000000800000000000000000000200000000020000000000000000000000000200000000000000000000000000000000000000000000000000000000200000000000000000000000000020000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000020000080000000000400000000000000000080010000000000000000000000000000000000000008000000000000000000000000000000000000000000000000040000000000080024200000000000000000000000000000000000000000000000000000000008000000000000000100000000000000000001000000000000000000080000002000000400000000000000000000000000000000100000000200140000000000000000000000000000000000000801000000000000000000000002000000000000000000020100000000000000000080000000000000000000000⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,0),(2,1),(3,1)],267952,0x800000000100000000000000000000000001000000000000000000000000000000000000000080200000000000000000000000040000000000000000000000000000200000000000000200000000000000000000000000000001000000100000000000000000000000000000000000000010000000000000000010000000000000000008000000000000000000000000000000000000000000002000000800008000000000000000080000000000000000000000000400000000000000008000000000000000000000000000000000010010000000000000000000800000008000000000000000000040010800000000000000000000000000000000000010000000000000000000000010800000000000000000000000000000000000000000000000000000000000000000000000000000100000200000000000000000000000002000000000010000000000008000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000020000000000000000000000000000000000008080000000000000000200000000000000000000000000000000000400000200000000000100040010000000000000000000000000000000000000000000000000020000402000000000000000000000000000000000000000000000000000000000008000020000000000000000010000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000400000000000000400010000000000000000000000000000000000000000001000000000102000000008200000000000010000008000000000000000100000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000010040800000000000000000000000000000008000000000000020010000000000000000000000000040000000000000000000000000000000010000000000000000000000000002000000000000000000000000000000200020000000000000080000000000000000000000000002000200000000000000000000000000100000000000280000000000000000000000000000000000000000000000000000800000000000000800000000000000000000004000000000000000000000000000000000000000020000000000400000001000000000000000000000000000000000000000000000000000800001000800000000010100000000000000000000000000000000200000000000000000000000000000000000000000400000000001000000800000000000000⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(2,2),(3,1)],257532,0x200000000000000000000040000000000000000000040000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000200000000000000000000000000000000108000000800000000000000000000000000000000000400000000080000000000000000000000000000004000000000000000080400000000000000000000000200000020000100000020000000000000000000000000000000000000000000000000004000000000000000000000000002000000000800000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000082400000000200000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000020000004000000000000000000000800000000000000000008000000000000000000000000000000000000000000000000000000000000000000000010100000000000000000000000000000000000008000000000000000000000000001012002000000000000000000000000000100020000000000200000000000000000000000000000004000000010200100000000010000000000002000000000000000000400000000000000000000000000000000000000000000040000000000000000000001000000000040000000040000000000000000000010000000000000001000008000000400000002000000102000000000000200000000040000000000000000000000000000000000000000000000000000000000000000000000001000000000000000400000000000000000000000001008000000000000000000400400000000080000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000040000000000000000000000000000000000000000000808000001000000000000000006000000004000000000000000000010000000000000000000000000040000000001000000000000000000000000000000000000000000000000000000000000040000010000000000000000000000000000840000000800000000000000000000000008000000000000000000000008000000000000000000000000000000000000000200000000000000000000000000000004000000000040000000000000000000080000000000000000000000000000000000⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,2),(3,1),(3,2)],271732,0x200001000200800000000000000000000000000000000000000008000002000000000000000000000000000000000000000000000000000000000002040000000000000000000000000100000000000000000004002000000000000000000000000000000000000000000000000000008400000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000004000000000000000000000000000000000020000000000000000000020000000000000000000000000000000000002000000000001200000000000100000000000000000000000000010000000000000000010000000080004000000210000000004000000000000000020000000000000000000000000000000000000200000002000000000000000080000000000000000000004000000200000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000004000000000000000000000004000000000000000000000000000000000001000000000000000000000000000000000002000000000000200000080000000000001002000100000000000000000000000000000000000808000000000000000000000000000000000000000000000000000000000000000000000008000000000000080000000000000001000000000000000000000000000000000000000080000000000000000000000000000000010040000000000000000000000000000000000001000000000000000000000400000000000000000000000000000000000040000000202000000000800400000000000008000000004000000000000000800000000000000000000000000080000000000000000000000000000000000000400000000000000001000000000000000000002000000000000000000000000000000000000000000000000000000000000600000400000001000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000008000000000100000000000000000000000000000220000000000000820010000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000002000000000000000080000000000000000000000000000000000000080000000000000000000000400000000000000000002200000000020000100400000000000000002000800200000000000000000000000000002000000000000000100000002004000200000004000000400000001000000000000000000000000000000000000000000000000000000⟩]

private def primeRows_20 : List FactorRow := [

⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,2),(3,2),(3,3)],278090,0x8000000000000000000000000008000000000003000000000000002000000000000000000000000000000000000000000000000080000000000000000200004000000000000000000000000000000000000000181000000000000000000000080000000000000000010000000000000000000000000000000000020000000200000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000000000000000000000004000000000000000000000200000000000000000000000000400000000000000000000000000000000000000000800000002080400000000010000400000020000100000001000010000000000000000000000000000000000008000000000000000000000000000000000000000000008000000000000000000002000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000002000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000400000000084000080100000080000000000000040400000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000002000080000000000800000000000000000000000000000000010000000000000000000000000000000000010000100000000000000100000000001000000000080000800000008000000000000000000000000000000000000800000000000001000000000000000000040000002000000110000000000000000100000000000100000000000000000080000000000000010000000000400000000000040000000800000080200000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000008000002000000000000000000000000000100000000000000080000000080004000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000021000000000000000000000000010001000000001000000000000000000020000000004000008000000000000000000000000000000000002000000000000000000000000000000800000000000000000000000000000000000000002000000000000100000000000040000000000010000000000000008000000000000000000000000000000000000000000000000200000000000000000000000000002000000040000000000000000040000000000000000100000000000000000000000⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,2),(3,2),(4,2)],269018,0x8000000000004000000000000020000000000000008000000000000000000000000000000000000000000000000000000000000040000000401000000180000000000000000000000040000000000000000000100000000000000000080000000002000000000000000000000000000000000000004000000000000000100000000000100002000000004000000000080000008000000000008000000000000000000000000000000000000210000c00000000000000000000000000000000020000000080011000000000000000000000200000000080100000000000000000000000000000004080000000000000000000040000400000000000008000000000000000000000000000000001000000000000200000000000000000000000000000000000000008010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000008000000000000000008000000000000080000000000002000000000000000000000000000000000000000000000000000001000000000000000000100000200000000000000000800002000000000002000000000020004800000000000000000000000000000100000001800040008000000000000400000000002000000000000000000000000000000000001102000000000000000000000004000000100000000000000000010004000000000000000000000000000010000000000000000000000000400000000000040000000000000000000000000000000002000000000000000000000000000080000000020000000040000000000000000000000000000000000000001000000000000000000000000000000000000000000800000008800000000000080000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000001000000000000000000000000000000000000004000000000000000000000000200000000000020000010000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000020000000010000000000000000000000000000000000000000000000000000000000000201000000000000000000000000000000000000000000000000000010000000000000010000000000000000000000000002000000000000000000000001000000000000000000000000428020000000000000000000000000000000000000000100000000000000000000000000000000000400020000000000000000000000000000000000000000000000000000000000002000000000400000000000000000400010040⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,3),(2,4),(3,3)],278092,0x400000000000000000010000000000000000000100000004010000000000000000000000000000000000000000000000000000000000000000000000000000000000000080400020000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000080000000000000000000000000001000040000000000000000000000000800000000000000000000000000040000000100410400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000800000000000000000400000000020000000000000040000000020000000000000000002000000000080000000000000000200080000800000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000400000000000000008000000000000000000000000000200000000000000000000000020000000000000000000000000000000000001000000000000000000000000000000000000000004000000000080080000000000000000000000000000000000000000000000000000000004000000000000000000200000000000000000000008000000000040000000000000000000000000040000000000000010000000082000002000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000400000000000000000000000000000000080000000000100000000000008000000200000000200000000000040000000000000000000000000440000000000000800000000001000000000000001080000000000004200000000000002000010000000000000000800000000200000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000010000000800080000022000010000000000010000000100000000000200000000000000000000000000200000000200000000000000000000000000000000800008000200000000040000000000000000002000000010000000400000000000000000000000000000001000004000000000008000000000000000011000000⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,0),(2,1),(2,2),(3,1)],242280,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000010000000000008000000800000000000000000000000810001000080000000000000000000000000000000080000000001000001000001000000008000010008000000000000000000000000000000000000000000020000000002000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000002000080000000000000240000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000008000000000000000000000000008000000000000000000000000000000000000080000000000000000000080000000040000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000004000000000000000000000020000000000000000000008080000000000001000000000000000000000000000000000000000000000020000000000000000000000000000000000000004000000000000100000000000000000000000000000000000000000000000000000000000100000000000000000000002000000000000000100000400004000000000000000000000000200000000000000001800000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000200000000000000000000000000000001000000002000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000028100000000000000000000002000000000000000000000080000000000000000000000000000000020000000000000000000000000800000000000000000000000000000020000010004000000000000000000000000020000000000000000000000000000000000000000000000000000000800000000000000000401000000000000800000000000000000100000000000000000002000000400000200000000000000001010000000000000000000000000000000000000000000000000000000020000000000000000000010000001000000000000000000000000000000000000000000000000000000000080000000000010000000000000000000⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,1),(2,2),(2,3),(3,2)],255726,0x480000000000800000000000000000001000000000000000000000000000000100000001800000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004040000000010000000000000000000000048000000000000010000000080000000000000000000000000000000000000040000000000000080000200000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000001000000000000000000000000000000000000000008000000000000000000200000000000000000000000000000000000000000000001000000000000010000000000000000004000000000000000000000000000000000000400000000000000800000000000000000000000000000000000000000201000000000000000000000002000000020a000804000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000200000000000000000000000000000000020002000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000020800000000000080000000000000000000000000000000000000000000000000000000000000000000000004000000000000400800000000000001000000000000000000001010400000000000000002000000000000000000000000000000010000000000000000000000000000000002000000000000000000000000000000000000000000000100000010000000000200000000000000000000000000120000000000000000000000000000000000800000000000000000000000004000000000000000000000000000000000000000000000000008000000000000000000000000000000400000000000000000100000000000000000002000000000000000800000800000000000000400000000000000000000000000000000000001000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000100002000800000000001001000004000000000020000000000000000000000000000001000⟩]

private def primeRows_21 : List FactorRow := [

⟨[(0,0),(0,1),(1,1),(1,2),(2,1),(3,0),(3,1),(4,1)],238214,0x400000000000010000000100000000000000000000000000000000000000000040000000000200000000000110000000000080000000080000000000000000000000000000000000000400000200000200000040000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000400000000000000000000000004000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000202000000000000000000000800000000100000000000000400000040000000001000000000000040000000000000000000000000000000000000000000000000001000000001000000000000000000000000000000000000010000000200000000000000200000000000000000000000000000040000000000000000000000080004000000000000000000000000000010080000000000000000200000000001000000000000000404100000000000000000000000000000080000000000010000000000000000000000000002000000000004000000000080000000000000000000000000000000000000000000000000000001000008000000000000000000000000000000000000800000000000001000000000040000000000000000000200000000000000000000000000000000000000400000020000000000100400000004000000204000000100010000000000000000000000000000200100000000000008000002000000000000000000000000000000000000000000000000000000400080300000000000000000000000000000000000001200800000000000000000000000000000040000000000000000000000000000000000000000008000100000000000000000000000000000000000000000000000000001000000000000000000000000000000000080000000000000000000040200000000000000000000000000000000000000000000000000000000000000008002200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000001000000000200000000000000000000000000000000000000200000000000000000000004000000000000000000003000080200000000008000000000000800000100040000000000000020010000000020000000000000000000000000000000000000000000000000000000000008000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000100000000000⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,1),(3,1),(3,2),(4,1)],243260,0x200000000000000000200000000000000000200000000000000400000000000000080000000000000000000000000000000200000000000000100000000000000000000000000000000000000000000000400000000000000000000000000008000000000004000000000000000000000000000800000000000000000000000000000000400000000000008400040000000001000000000000000000040000000000000000000000000000000000000000000000020000002000000000000000000000000000000040000000000000000000000100000000000000000000000000000400040008000000000000000000000000000000000000000000000000000000000000000000001000000000001000000000400010000000000000000000000000000000000010000000000000000000000000000000408000000000000000000000000000000000200000000000000000000000000000000000000000000000000000002000040040000000000100000001000000000000100000000080000000000000000000000000000000000004000000002000000000000000000000002000000000010000000000000000200008000000020000000000000000000000000000000010000000000000000000000000000000000008000000000000000000000000000000010000000000000000006000000100000080000000000000000000000000000000000001000000000000000000000010000000000000000000000000000000000000002000100000000000000000000000000000000000000000000000000000000000000000000040000000000000000200000000000001000000000000000000000000021002000000000000008000020000000000000004000000000000000000000000400000001000000000000000000000000000000000000000000020202020000800040000000000000000000200000000000002000000000000000000000000000002020000000000000000000000000000000000000000008040000000004000000000000000000000000000000000000000000000000000000001000000000000800000000080000200040000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000004000000010000000000020000000000000000200080000000000000000000000000000000002000000000000000000000000000000000000000401000000000000000000000000000000000000000000000000000000000000000000000000000400000000000028000000000000000000000000000000000000000000000080100000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,2),(2,3),(2,4),(3,3)],272080,0x8000000000000000001000000002000400000000040000000000000000000000040000000000800000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000040000800000000800000000002000020000000000000800000000000004000000000000000000000000000000000200000000000080000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000001001000000000000000000000000000000080000000000000000801000000000000000008000000000000000010000000000000000000000002000000040000000000000000000000000000000000000000000000000004000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000002000000000000000000000020000000000000000100000000000040000000000000000000000000000200080000000000000010000000000080000000000000004000000000080000002000000000000000000000000000000000000000000000000000000008000000000000000000000000000000800000002000000000080000000040000000000000000000000000000000000000000000110800400000000000000000000400000000000000000000000000000000000000000000000000800000000000000000000000000000000000300000000000000000000000000000000000000000000000000000010000000040000000000000000000000000000000000000000000000000000000800000000000020000000000004000000000000010000000000000408000000000000002000400000000000000000000000000000000000000080000002000000000200000000000000000000000000200000000000000000000000000000000000000000000000000004000000001000000000080000000000000000000000000000000000010000080000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000100000400000000000000000804000004000000000000010000000000000000000000000000000000000000000000000000000000000000000001002008000000000000080000000000000000000000000000000000000000000100000000000000000000000040000000000200000100000000000000000000000000000000000000000000000000⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,2),(3,2),(3,3),(4,2)],258858,0x4000000000100000004020000000000000000000000000000080000000000000000000000004000400008000000000000000000000000000000000000800000000000000000000100000000000000400000000000000002008000000000020800000000000200000002000000000000000000000000000000000020000040002000040000000000000000000000000000000000000000000000000000000000000000400000000000000000020000000000000000000000000000000000000000000000000000000000000020000000000000010000000000000000100000080000000000000000000000000000000000000000000000000000000000002000040000000000000000000000000004000800000000000000010000000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000010000000600000000000000000000000000000000000000000000000020020000000800000000000000000000000000000002008000000000020000000000000000000000040000000000000040000001000000000000000800000208000000040000000000000000000000000000001001000000020000000000000000000000000000000000000001000000800000000000000000400000000000000000000000000000000100000000080000000000000000000000020000000000000400000000000000000000000000000000000000000000020000000001000000000000000000000000000000000000000000000000000000000000000100010000000000000100000000009000000000000000000000000000000000000004000000000000000000000000000000000000000000050000000000000000080000000000000000000000000000000001000002000000000000000000000000000000000010000000000000000000000040000000000000020000000000020000000000000000000002000000000000000000008000000000000000000000000000000100000000000000000000220000000000000000000000800000000000000000090000000000000000000080800040000000040000000000000000000000000000000202000000000000000000000000000000000000000000000000000800000000000000000000004000000000000000000000000000000000000000000000000000000400000000000000000000000000000000200000020000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000001002000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000008⟩,
⟨[(0,0),(0,1),(1,1),(1,3),(2,1),(2,2),(2,3),(3,1)],275436,0x8000000000100000000000010000800a000000000002000000000000080000000000000000000000000000000008000082000000000000000000000000100000002000000000000000400000000000000100000000100000000000000000000000000000000400000000000000000000000000800000004000000000000000000000880000000000000000000080000000000000000000000000000000000000100000000000000000000000000000000000000000000010000200000000000000000000000000000000000000000000008000000000000000000000000020000000000080402000000000000000000000000000000000000000010000000000000000000000000000000000000000000040000020000000000010000000000000000000000000000020000000000000000020000000000000000000000008000000000000000010000000000000000000000000000000000000000008000000000000000000000020001000000000000000000000000000000000000000000000000080000000000000000000000001000000000000000000022000000000000000000000000000000000020000000000000000000000000080000000000000000080200000000000020000000000000000000000000000000000000000000000000000000000010000004800000000500000400000000000000000000010000020000000000200000000000000200000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000002000000040000000000000000000000008000000000000100200000000000000000000000000000000000000000200000000000000000000000000000000000000000000000100080000000000000001000000000000020000000000000000000000000000000200000000004000000010608100000010000000000000000000000080000000800000000000000000000000000000000000000000000000000000000020000000000000004000000000000000000040000000000000000000000008000000000000000000000000000000000000000000000100000000000888000000000200000000000000000000000000000000000000000000000000000000002000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000004002000000000000400000000000000100000000000000000000000000000000000000000000000100000000000000000000000000000000000000010000000000000000000000000000000200000000000000000000004000000000004000020000000⟩]

private def primeRows_22 : List FactorRow := [

⟨[(0,0),(0,1),(1,1),(2,0),(2,1),(2,2),(2,3),(3,1)],249678,0x80000000000000000000000000000000000000000000000100000000000000000000000000000000800000000000000000020000000000000000000000000000000000000010000000000000000000020000000000018000000000000000000000000000000020000000040000000000000000000000010080000800080000000000000000000000000100000000000000000004000000000000000000000000000001004000000000001000000000000000000000000000000000000000000000000000000000000000000008001000000000000008000000000000000400020000021000000000200004000000000000000000000000000000000000000000000000000088000000000000002000000800000000000002001000000000000000000000000000001000000000000000000000000000000000000000000000000000210000000000000000000200000000000000000000000000000000000000000020000000000000000000000000000000000010000000000000000000000000000000100000000000000040000040000000000000000000000000000004000000000000000000000000800000000000000000000800000000000000000000001000000000000000000000002000000000000800000800000000000000000000000000000000200000020000000000000000000008000100000000000080000000000000000000000200000000000000000000000000000000000000004000000000000000000000001000200000000000000000000000000000000000000000000000000400000000000000000002000000010000000000000000008000000000000000000000000000000000008000000000000000000000004000000000000800000000004000000000000000000000000000000000000000000000000000010000100000400020000400020800000000000000000000000000200000000000000000000004080800000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000001000000000000000000000000000000000000000000008000000000000000800000000000000000000000000000000000000028000000000000100000000000800000000000000040000000000000000000000000000000000000000000000020800800000000000000000400000000000000100800000000000000000000000000100000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000400000000000000000000000400000000000000000004000000000⟩,
⟨[(0,0),(0,1),(1,1),(2,0),(2,1),(2,2),(2,3),(3,2)],268802,0x4000000000000000000000080000000000000000100000000000000000000000000000000800000000000800002000000000000000000000000000000000000000000000000000002080000200000000000000000000040000000000000000000000000000000000000000004000000800000000040000000000000000008000004000800000000004040008000000000000000000000001000000000000000000000020000000000002000000000000000000000000000200000000400000000000000000000020000000000000000000000400000000000000000000000000000000000000000000000000040000000000000000010010000000000000000000000000000000000040000000000000104000000000100000000000000000000000000100100010000000000002000000c00000000000000000000000002000000010000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000008000400000000002400000000000000000000000000000000000000000000000008000000000000000000000000001000000000004000000000000000001000000000080020000004000000000000000000001000000000000000000000800000000080010000000000000000000000000000000000000000000000000000220000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000004000000000100000200000000000000000000000040000000000000000000100000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000400004000000000000000000040000000020000000000000000000000000000000000000000000000000000100800000000000000000000004000000000000000000000000000000000000000000000200000100000023000000040000000000000000000000000000000000000000000000000000000000000000000000100000002000000000000000000000000004000000000000000000000020020000000000000001000000000000800000000000000004000000000004000000000000000000000000000000000000200000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000010000000000000000000000000000000000000000000000000000000000002000000000040080000020000000000000000000000000000000000000000000000004⟩,
⟨[(0,0),(0,1),(1,1),(2,0),(2,1),(2,2),(2,3),(3,3)],271288,0x4000000100000000100000000000000000000000000000000000000000000000000200010000000901000000000080000000000000000000000200000004000000000000000000000000000000200000000000040000000000000000000000000002000000000000000000000000000000000000000002000000000000000000000000000000000000002000000000000000000000000000000000000000800001000000000000008000000000000000000000000000000000000000000040000000000010000000000000000000000000000000000000800000000000000000000000000000080000000000000000000000000080040000000000000000000000000000000000002000000000000000000000000001100000000000000000000000000000000000000000000000000000000000000000000020000040000000100000000000000000000000004000001000000000000000000200000000000000000000000000000000000000028000000000000100000000000000000001000080000000000400000000000000000000000008040000000000000800000000000000000000000100000404040000000000000000000000000000000000000000000000000000000024000002000000080000000000000000000080000000000000002000000000000000000200000000000000000000080000000000002400000000001000000000000000000200000000000004000000000000000000000000000000020000040000100000000000000000000000000000020000000000000000000000000000000000000000008000000000000000000000000000000000000000020000004000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000600000100400000000000000000000000000000000000000000000000200000000000000000000000000000000000000000080000000000000000000000040000080000004001000000000400000000000000000000000000000000000000000000000000000000000000000400000001000020000000000000008000000000000000000000000000004000000000000000000000000001000000000000000000000000000000000000000000000008400010000000000000030000004800000000008006000000040000000100000000000000000000000000000008000000000010002000001000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000200100000000040000080020000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000001000000000000⟩,
⟨[(0,0),(0,1),(1,1),(2,0),(2,1),(2,2),(3,1),(4,1)],237172,0x8000000000400000000000000000000000000000210000000000000000000000000020000000000000000000000000000400000000000000000000000004000000000000000000000000000000000000010000000000000000000000000000000000080100020000200000000000000000004000000000000000000000000000000000400000000000000001000000000000020000800400000000000000000000000000000000008000000000000004200020000000000000000000000000000000002080000000000000010000000000000000400000000042000020000000000000000000000000000000000000000000000008000000000000000000000040000000000000000010000000000000000040000000000000000000000000001000000000000000000000000000000000000800000000000000000000000000000000000080000000000000000000000000000100000000000020000000000040000000100080000000000000000000000000000000400000000000000000400000000000008000000000000000001000000000000000005001000000000000000000000000000000000000000000000200040040000000100000000000012000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800100000000000000000000000100000000000000000000200600000000000000100000000008000000000000000008040000000000000000820000000000200000000000000000000000000000000000000000000000000000010000000000000000000000000002000000000000000000000000800000000000000100000000000000000100000000000080080000000000000000200000200000000000000000000100100000000000000000000000000004000000400000000000000000000000000100000000000000000000000000010000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000010000010000000000000000000000000000000000000000000000000000000000000000000000010000000000000010000000000001000000000004000000000000000000000000000000000000000000000200400000000000000000100100000000000000000000000000100000000000000000000000000000000000000000000000000000020000000000000000000000000400000000000000002000000000000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000010000000000000000000000000⟩,
⟨[(0,0),(0,1),(1,1),(2,0),(2,1),(3,1),(3,2),(4,1)],246944,0x2000000000100000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000010004000000000000000000008000000000000000040000000000200000100000000000000000000000000000000000000000002000000000000800000200000000000000000000200000000000000000080000004000000000000000000000041000000000000000000000000000000000000000000000000000000100000000000000800000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000008040000000000000000000000000000000000000004000000000000000000000000040000000000200000000000000100000020000000000000000000000000200000020000000000a0000080000000002000000000000000000000000000000000000000000000000000000000000000000000400000001000000000000000000000084000000000000000000000000000000000010040000000000000002000000000008000000000000000020000000000000080000000000000000800000000000000000000000000000008000400000000000000002000000000000000000000000000020080000000004000000000002000000000000040000000000040000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000020000000000000008000000000000000000000000000000000000000004000000000000000000000000000000000002000000000000000000000000000000000000000100000000002000080000000000000000000000000002000000000000000400000000000000000000000000000200000000000000000000040000000000000000000008000000000000200000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102400000000000020000000000400000000002000000000000000000000001000000000000000000000000000000000c00000000000000000000100400000000000000000000000000000002000000100000000000000000000000000000000000000000000000000000010000000000000000020000000000000000000000000000000000000000000000040000000000000008000000000001000000000000800000000000000000400200040000000000000001200200000000000000000000020004000000000000000010000000000000000000800000000000000000000000000000000000010000000000000000000004000004000000008⟩]

private def primeRows_23 : List FactorRow := [

⟨[(0,0),(0,1),(1,1),(2,0),(2,1),(3,1),(4,1),(4,2)],239078,0x4004000000000000000000000000000000000000000000200000000000000000000000000000000000000000000200000000000000800000004000000000800000000000100000000000000000002000000000200000000000000000000000000020000000000000000000400000000000000000000000000000000000000002000000000000000000000000000000000000000000100000000000000000000000000000002000000000000000000080000000000400000200000000002000000000000000000000000000000001010000000000000000008000802000000000010000000000000000000000040000000000020000000000000000004000001000000000000000000000000000000000000000000000004000000002000000000200400040000040000000008000000000000000001000000000000000000000000000000010000000000000000000004000000000000000000000000000000008000000000008000000000000000000000000000010000000200000000000000000000800000040000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000001000000000000000000000000000000000200000000000402000000000000000000000000000000000000000000000000000000000000100010000000100000000000000000000000000000200000100000000010000000000000000000000000000000000000000000000000000000012000000000000000000000002000000080000000010000002000000000000000000000000000000000000000000000000000000000402000000000010000000001000000000000000000000000000000000000000800000000000000000100000000080400000000000000000000000000000000000000000000400002100000000000000000000000000000000000000020000000000000000010000000000000000000000000100200000000000000000000100000000000000000000004020000000000000000000000000000000021000000000000000000000000000004000400008000000001000000400000200000008000800000000000000000000000000000000000000100000000000000000000000000000000000000000000000005400000000000000000000000000000000000000000000100200000000000000000000080000080000000000000000000000008000000000020000000000000000000000000000000000002000100000000000000000000000000000000000008000000000000000000000000000000000004000000000000000000000000002000000000000000800000200000000000000000000000000000000000100000000000000000000000000000000000000400000010⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(2,4),(3,1)],270944,0x800000000000010000000400040000000000000000000000000000000000000000000000000000000080000000100400020000000000008000000000000000001000000200000000000080000000000000000000010000000000020000000010000000000000000000000000008000000020000000000000000000000400000001000000000000008000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000082000000000000000002000000000000000000000004000000000000000000008000010000010000000000000000008000000000000000000000040000010000000000000000000000000000000000000000000000000000000000000005000000000000000000000000020000000000000000000000000000000000004000400000000000010040000000000000080000000000001002000000000410400000200008000000000000000000020000000000000000000000000000080000100000000000000000100000000000003080000000000800000000000400000000000000080000000000002000000000000000000000000000000000000000000400000000000000000000000000040040000000000000000100000000020400004000000002000000008000000000000000000000200000000000000000000000100000000000000000000000000020000000000000040200004000000000000000000008000000010000000000000000000400000000020000000000000000000010000000000000000000000000000000000000000000000000000000000049000000000000000000000000000000400000000000010000000000000000000000000000040000000000000000000000000000040400000000000004000000001000002000000001400800000000000000000000000000000000000001000000000000000000000002000000000000000000000000000000000000000000000000800000200000000000100000000000000000000010000000000000000000000000000000000002000004000000200000000000000030000000000000000000000010000000000008000000000000000000000000000000000000000040008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000100000000000000000000000000000000000000000000000000000000000000000000c0000000010800000000000000000000000000000000000008000000000000001002000000000000000000000000000000008000000000002000000000000000000000000000000000800000000000000000000000000⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(2,4),(3,3)],271290,0x90000000000000000000000000000000000040000000108000200000000000000000000000000000000000000000000000000000000000000040000000000000000000000000202000000000000000008000000800000000000000000000000000000000000000000000000000000000000100000000040000000000000000000000000000000000000008000000000080000000000000000001000000000000000000000000000000000400000000040000000000000800000000000080000000000000000000000400000000000000000000000000000000010000000000000000010000000000000080000002000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000110000000000000000000000000000000002000000000000040000000000000800000000000000000000000020040000400001000000000000000000000000000000000000000040000010000000000000000000000000000040000000000000002000000000000000000000000000000000000020000000000000004000000000000000001000000000000000200000000000010000000000000000000000000000000000004000000000000000000000000000000400000000000000000000000000000000000000000000000000004000200000000000200000000000000000000000000000000002000000002000000001000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000100000002000000000000004000000000002000000000000008000000000000000000000000000000020000002000800000000000000000004000000000000000000000000000000000000000000000000000000000000000020000001000000002000004001000000000000000000000000000000001000000000000000000000000000000000000000000000000040000000000000000000010000800000000000000000001000000000000000000000041000000000000800290000800002000000000000008400000000082000000010000000040000000000000000000000000200000000000000400000000000000000000000000000008000000000000010000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000800020000000000000100000000000000000022000000004000000000001020000000000000000000010000000000000000000000000000000004000000000000000000000000000000200000000000000000400000000000000000⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(2,2),(3,0),(3,1),(4,1)],241898,0x800000000000200000000000000000000040000000001000000000000000000000000000400000000000002000000000000000000000000000000001000080001000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000040000000001000004200000000000001000000000000000000000010000000000020000000000002000000000000000000000000000000000000024000000020000200000000000000000000104000000010000000000000400000000000000000000000000000000000000000000000001000400020000000000008004000000000000000000000000000000000010000000000000000000000000000000000000000000000000000080000000000000080000000000000000000000400000000000000000000000000000000000008000000000000000000000200200000000000140000000000000000000000001000000000000000000002000000000000008000000000000000000000000000000000000000200000000000000000000000000000000000000000004000000000400000000000000000010000000000000000000010000000020000000000001080000000000000000000000000000010000000000000008000000000000000000000000000000000800000000000800000000000000000000000000004000000000000100000100800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000220004000000000000000000000000000000000000000004000000000000000000000000000000001000000000000000000000000000000040002000000000000000000000000000000000000000000000000000000000000000000000000001004000000000000010000000000000000000000000000000100000000000000000000000000000000000000028000000000040000000000000000080000000000000000000000080000000000000000000000000000010100000000000000000000800000000010000000080000000000000000000000080000080000000000000080000000000000410000000000000000000000000000000000000000000000000000000080000000000000000000000010000000001001000000001000000000000800000000000000000000000000000000200000000000000010000000000000000000000000000000000000010000000000000000000000000000000020000000000000000000000000200000000000000000000000002000000000000002⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(2,2),(3,1),(4,0),(4,1)],243698,0x8000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000001000000000000000000000000000000000100000001000000000000000000000000000000000000000000000000000000000000000080000000002000000000000100000000000000000000000000000000000000000000000000000000100000000000000000000000000000000008000000000000000000000000000000000000000000000080000000000000000000000000000040000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000800000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080002800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000080000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000⟩]

private def primeRows_24 : List FactorRow := [

⟨[(0,0),(0,1),(1,1),(2,1),(2,2),(3,1),(4,1),(5,1)],243134,0x400000200000000001000000000000000000000000000000000000000000001000000008004000000000000008000000000000008000000000040001000200000004040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000200000000010000000001000000000000000000000010000000000000000000000000000000010000000010000000000001000020000000000000040000002000000000000000000001000000000000000020000000000000000000000000140000000000000000000000000000002000000000000120000000000000000000000800000000000040000000000000000000040080000000008000000000000000000000000000000000000010000000000000000000020004000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000040000000008000020000000000000000000000000000000008000040800000040000000000000000000000000000000000000000000080000000000000000000000000000000800200040000000000000040000000000800000000000004000000000000020000000000000000000000000000000000000100000000002000000000000000040002000800000000000000000000000000000000000200000000000000000040000001000000000000000000080000000200008000080000800000000000000000000000000000002000000000000040000000080041000800000000000008000000000000000004000000008000000000000000000000000000000010000000000000000020080000000200000000000000000000000000000000000000000000002000010000000008000000022000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000008400010010000000000000000000000000001000000002000000000000000080004000000000000010000000000000000000000000400000000000000200080000000000000000000000000000000000000000000000000000000008000000000000000000000008020000020000000000000000000000200000000000000008000000000000000000000000000000000000000000000100000000800008000000800000000000000000000000000400000000000000000000000000004000800000000000000000000000000000000000000004000000000200000000000000000000000000000000⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(2,2),(3,2),(3,3),(4,2)],269364,0x1000000000000000008000000000000000000000000000000000000000000000000000000008000000000000000000000004000000000000000208000000040000040000000000010000100000000000000000000200000000000000000000000000000000000000000000000000800000000000000400000008000000000000001000010000000000000044000000000000800000000000000000000000000000800000000000000000000000000000000000001000000000000000010000000000400000000010000000000000000000000000800001000000000000000080000000000000000000040000000000000000000000000000000000000000000000800400000000000000000000010000000000000000000180000000000000000000000000000000000000000000000000000020000000000000000800002000010000000000400000000000000000001000000000000000000000000000000000000000000004000100810000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008008000000100000000000000000800000000000000000000000008000004000000002000000000000000000000000000000000010000000000000000000000000000080000000000000240000000000000200000000800000000000000000000000000000000040200000000010000000000000000000000000000000000000000000010000000000000000000000000000000200002000000500000800000000000000000000000000000000000000000000008800000000000000000000000000000000000000000400000000000000000000000000000000000000000000000800040000000000000000000000001000000000000000000000000100000000000000000000000000000000000000000000800000000200000000000000000008000000000000000000080000000000000100000000000000000000000000000000000000000200000000000000000000200000000010000000000040000100000000080000400000000000000000000002000020000000000000000000000000000000000000000000000000000000000000000000000010000000100000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000400000000000000000000000002000000000000000000000020001000000000100008020000010000000000000080000000000000000000000000000002000000000000000000000000000000000000000000000⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(3,0),(3,1),(3,2),(4,1)],232754,0x1000010000000000002000000000000000200000000000000000000000000000000000000000000000000000000000000100000000040000800200000000000001000000000000000000000008000002000000000000000000000000000000080000000000008000000000000000000000000000200000000000000000000000000010000000000010000000000001000000000000000000000800000000000200000000000000000000000000000000040004000000000000000000000000000010000000100000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000002000000000040800000000000000040000000000000080000000000000000000000000002000000000000000000000000000008000000000000020000000000000000000000000000001000000000000000002000000000000000000000000000000000000000000000000000000000000000020420100000000000000000000200000004000000000000000000080000000000004000000000000000000004000000000000400000000000000000000000000000400000001010000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000040200020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090000000000000100000000000000080000000000000000001600000000000000000000000000010000000000000000004000000100000000000000000000000000000000000000000000000000000000000000008080040000000000000000000000200000000000000000002000000000000000000000000000000002000000000000000000400000000000008000040000000000008000000000000000000000000000000000000000000000000000000000000000000000200002000000000000000000200000000000000100000000000000000080000000000000000000000000000000000000000000000000000000000010000008000000800000000000001000800000000000000000000000000000000000000000000000000000000001080000000000000000000000000000000000000000000000000000000000000000000000000040000000100000000800000000100000000000000000000000000000000000000000000000200000000000000000000200000000000000000000000000000000000000000100000200000000000000000002010000000010000000000000020000000000400000000000000000000000000000000000000000000000000000000000800000000000000000000000180000000900000000000⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(3,1),(3,2),(3,3),(4,2)],264870,0x80000000000000001000000000000000020000002002000000000000000000000000000000000000000000004000000000000000000100000000000000000000000000100000000000000000000000000000000000000000000000000000008000000000000000000000000040000004000000000000000000000040000000000010000000000000000000000080000000000000000000000000000000000000000000000000100000000004000000000001000002000000000000000000000000000000004000000000000000000080900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000800020000000000000800000000000000000820000040000000000000012000000000000000000040000000000000000008000000000000000000000000000000000000000000000000000000000020000000000020004800000020000001000000000000080000000000000000000000000000000000000000000000020002000000000000000000000000000080000000000000001000000000000000000000000800000200000800000000000000000000000000000000000000000000000000000000000000000020000000000000000000008000000000000000000000000000000080000000002000000000000000000000004000000000000000000000000000020000010000000000800000000001000000000000002000000001000000000000000000000000002000100400000000000000000000000100000000000000000000000000000000000280000000000000011000000000000000020000800000000000000000000000000000200000000000000000000000204000000020000000000000000000000000000000000000000000000000000000080000000000000002000000000040000000000000000002002000000000000000000000100000000000000002004000000000100000004000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000002000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000020000000000000000000000000000000000001000000000000000000000084000040000000000001000000000000000000000000000000000000010001000000000000000000000000020000000000010000000000000000000004000000800000000000000000000000008000000401000080000000000000000000000008004000000000000000000000⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(3,1),(4,1),(4,2),(5,1)],229788,0x1000000000000400000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000800008000000000200000020100000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000800000001000000000002400000000000000000000400000000100000000000000110000000002000000002001000000000000100000000000000000000000000000000000000000000000000402000000080000000400000000000010000000000000004000000000000000001000000000000000000004100000000000000000000000000000000000200000000000000000000800000000000000000000000008000000000000000000000000000000000000000200000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000008000000000000000000000000000300001010000000000000000000000000000000800008000000000000008000000000000000000000010000008000000000140000000800000000000000000000000000000000000000000000000000000000000200000002000000000020000000000000000202000000000000000000000008000800180000000000000000000000000000000000000000000000002000000000100000000000000000000000000000000000000000004002000000000000000000000000000000000000000000000000000000000000100000000000000080000000000010000000000000000000000000000008000000080000000002000000000000000000000000000004000000000000000000020010000000000000000020000000000000000000000080000040000000000040000000000000000000000000000000000000100000002000000000000000000000000400000000010180000000000000000000000000000000000000000000000020001000000000000040080000008000000000000000000240000000000000000000000000000000040000000000000000000000004000000000004000040000004000000000000000080000004000c000000000000000000000040000000000000000000000000000000300000000000000000000000000000000000000008000000000000080000000000000000000000000000000000004000000040000200000000000000000800000000008000000010008000000080000000000080000000000020000000000010000000000000000000000000000100000800000000000000000020000000000000000000000000000040000000000000000000000000000000000000000000000000200000000000000⟩]

private def primeRows_25 : List FactorRow := [

⟨[(0,1),(0,2),(0,3),(1,0),(1,1),(1,3),(1,4),(2,1)],258288,0x2000000000000000000000000000000000000000000080080010000004000000000000020000000000000000000000000002000000002000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000100000000000000000000000000000000000000000002000000001080000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000008000000000000000000020000000200000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000040000000000000000000000000000000000000020000000000000000800000000080000000800000000000000000400000000000000000000800000000000040000000000000000000000080000000000000000000000000080820000000000000000000060000001000000000000004000000000000000001000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000100000000800000000000000000040000000000000000000000000000000000000000000000040000000000200000040000000000000000000000000000000000005000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000020000000000000000000000000000000040002000000000000000000000000008000200200000000100080000000000000180000000000000000000000004000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000202000000000000401000000000000000000000000000200000000000000000000000002000100020000000000002000000000000000000000000000000008000000000000000000000000001000000000000000000400000008000000000000000002000000000002000000000000000001000000000000000000800000000020200000000000000800000000000000000000800000000000000000010010000000000000000000000200000000000040001000000000000000000001200000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000004000000000000000000000000000000000042000000000000000000000100000000⟩,
⟨[(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1)],238628,0x200000000000000000000008000000000000000000000000000400000000004000000000000000000000000000000000000000008004000000000000000000000000080000000000800000000000000400000000000020000008000000000000000000000000000000000000000000004080000000000000000000000400000020000000000000000010000000000000000000000000000001000000000000000800000000800000000000000000000000000000000000000000000000008000000000000000000000000040200800000000000000000000000000000000000000000000000000000000000000000000000000004000800080000000000000000000000000000000000000000000000000000000008000000000000000000000400000000000000000010000000000000000000001000000004000000000000000000000000000000000000008000000000010000000000000002000000000000000000000000000000000010000000000000000000200000000000000000200000020000000000000000000000000000000400000000000000080000000000000000000000000000000000000000000800000000000000000000000000000000000000000000404000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000010000000008000000000000000000000000000000000000000000000000000000000000000000000010000000000020000000000000000000000000000000000000000000000000000000000000000000000000140000000000000000009000000000000000800000000000004000000010000000000200000000000000800000000000000000000000000000001000000020000000000000000002080000000000000000400000000000000400000000000000000000000000004000000000000000000000000000000000080000000002000000000000110000004000000400000000000000000000000000000000000000200000080000000000000c00800000000000000080000000000000000000000000000000000000000000000000000000004000000000000000000100000000001000000000000000000000000000000000000000010000000000000080000000000000800800000000000000000000000014000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000001000000000000000000000000000000000000000000800000000400000000000000000000000200000000000⟩,
⟨[(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(1,4),(2,3)],243248,0x40000000000000000000000010000000100000000000000000000000000000000000100000100000000000000000000200000000000000000000000000000000000010000000040000000000000000004000000000000000000000000000000200000000000000000000000000100000000000000000000000000000000000000000000000000000000000000100000000000000100004000000000000000000000000024000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000080080000000200000000000000000000000000800000000000000000000000004000000000000000000000000000000000000048000000000000000000000000000000000000000000020000000000000000000000100100000000100000000000000000000000008000100000000000000000000000001000000000008200000000000000000000000000000000000000000000000000000000100000000020000000000000000000000100002000000000000000000001004000000000000000000000000000000000000000000000000000000000000000000000000000000000400881000000000000004000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000001000000000000000000200000000000010000000000000000800000000000000080000000000000000000000000000000000000000004000000000000000000000000440000000000000000000000000000000000000000000004000000000000000040000000000000000000120000000000000040000000000000000000000000000000080000000000000010000002000000000004000000000000000000000000000000000000000000000000000000000000000004002000100002000000000000000400000080000000000000000000000000000000000000400000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000100000010000000000000001080000000000000000020000000000000000000000000200010000000000000000000000000002010000200020000000000000040000000000000000000000000000000000002000000000000040000000000000000000000400000020000000000000000000000000000000000000000000000000000000000000408000000000000000000000000000000000000000000000000000000000000000100000004000000000000000000⟩,
⟨[(0,1),(0,2),(1,0),(1,1),(1,2),(2,2),(2,3),(3,2)],257532,0x800010000040000000000000000010000000000000000000000000000000000080000000000000000000000000400000000008000000000000000000000000000000000080000000000000000000000000080000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000010002000000001001000000000000000000000200000040004000000000000000000800008000002000000400000000000000000000000800000000000000010000000000000000000000000000000800000000000000000000100000000000000000000000000000000004000000000000000000000000000000000000000000000000402000000000000000000000000000000000000000000000000000000000000102000000000000000000000000000000000000000000000000000000080008000000400000000000000000000000020000000000000000000000000000400000000000000000000000000010000000000000000000000100000000000000000000000000000000008000000000000000000020000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000041000000000020080000000000000200000000000040000000000000000000000000000000000000000000000000000800000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000004000000000000010000020000000000000000000000000000004000000000000000000000000000000000010000000100000020000000000000000000000000400000000000000100000000000000020000000000100100000000000000000000000000000000000200000000000000000000000000002000100000000000000000000000040000000000000010000000000000000000000000000000000000002000000000000080000000000000000000000000000000000000000000000008000000010000000000000000000000000200001000000000000000000000000000000040000040080000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000100020000000000000000000000000000080000010000200000000008000000000000000000000000000000000000000000000000000000000400000080000000000000000040008000000000000000000000000000000000000000000000000000⟩,
⟨[(0,1),(0,2),(1,0),(1,1),(2,1),(2,2),(2,3),(3,2)],261940,0x400000004000000000000000000000000000400000000000000000000000000000000000000000000000040000000000000000008001000000000000011000000000000000800000000040000000000000040000000000200001000000000000000000000000000000000004000000000000000000000000000000000000000800000600000000000002000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000004000004000000000000000000000000000000000000000000000000000000000200000000000000000000000000800000000000000000000000000000000000000000000004000000000000000010000100000000000000000000000000000000000000020000000000200000000200000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000010000000000080000000000000000000000000000000400000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000100000018000000000000000002000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000008000000000000000000000000000000000000080000000000000000000000000000000000000000001100000000000000000000000000001000000000000000000200000000000000000020000000000000000000000000080080000000000000000000000000000000000100000000000000000000000020000000000000000080000000000000800000000020000000000000000000000000000000000000000000000080000000002000000000000000000000000000000000004000000000000000000000000000080000000000000004000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000100000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000010000000000000000000000000000000400000000000000001000001000000000000000000000000000000004000000000000001008000000000000008100000000000004000002000000000000000000001000000000000000000000000000000000020000000080001400000000000000000000010000000000000400000000101000000000000000020000000000000000000000000000000000⟩]

private def primeRows_26 : List FactorRow := [

⟨[(0,1),(0,2),(1,1),(2,0),(2,1),(2,2),(2,3),(3,1)],250518,0x20000000000000000000000000000000000000000200000000440000800000000000000000000000000000000020000000000000000000000000000000000000000800000000400000004000200000000000000020004000000000000000000000000000000020000000000000000000000000080000000000000000000000000010010000000000000000000000000000000000000000000000000000000080000000200000000800000000000000000000000000000000000000000000000000001000000000020000000000000000000000004000000000000400120000100000000000000000000000000000000000000008000000010001002000000000000000000080000000000000004002000000000000000020000000000000000000000000000000000080080000000000000080000000000000000000000000000000000000001080000000000000000010000001000000000040000000000000000000000000000800000200000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400010080000000000100000000000000000000010000000000040000000000000100020000000000002400000000000000000000000000000000040200000000000000000200008000000000000000000000000000000000100000000000000000000000000000000010010000000000000000100000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000400000000000000010000000000000000004000000000000000000000000000000000000000040004000000000000000000000000000000000000400000000004000000082000000000000000000000000000020000000000008200000000000000000000000000000000008000000002000000000100000000000000000000000004000000000080000000000000000000000000000000040100000000000000000000000000000000000000000000004000000200000000001000000000000000000000000000000000000000002000000200000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000001000000000000010000000000000000000000000000000008000000000000000000000000000000000000000⟩,
⟨[(0,1),(0,2),(1,1),(2,0),(2,1),(2,2),(2,3),(3,2)],259976,0x800000000000000000000000000000400000000001000000000000a00200000000000000000000000000000000000008002000000000800000000000000000000000000000000000000000000000000000000000000000000008000000000400000000000000000000000000000040000400000040000000000000000000000000000000000000000000200000000000000001000000000000000000020000000000000000000800000008000000000000000000000100000000000000000001000000000000000000002000000000000000100000020000000000000000001000000000002000000000000000000820000000040000000000000000000000000000000000120008000060000000000000000000000000200000000000000000000000000001004400000000000000000000000000000000000000000000100000000000000000000000000000080000000000000800400010000000000000000000000000000000000000000000002000000040000100000000000000000000000001000000000000000800000000200000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000010000000000000000000000000400000000000000000000000001000000000000000000000000000000080000000000000000000000000000000000000200000000000002000000000000000004000000000000400000000000000000000000000000000000000000000000000008080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000080020000000000000000000000000000000000000000000000000000000000000000000000004000040020000000000000000000000000000010000000000000000000000000000000000000000000000000400000020050000000000000000000000000000000008080000000000000000000000010000000100002000000000008000000020000000000000000000000000000000000000000000000000200000000000000000000000000080000000000000000000000000000000000000800000000000000000000020000000000000000000000000000000000000000000000000002000000000000000000000000000000000000004000000000000000000000000002001000000004000000000000000000000100000000000000000000000000000000000000000000000000880000000000000000000000000002000000000000000000000000000000000000000000000000010000002⟩,
⟨[(0,1),(0,3),(1,0),(1,1),(1,2),(1,3),(1,4),(2,2)],243036,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000400000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000400000000040000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200010000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000002000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000008000010000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,1)],214644,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000001000000000400000000000000000000000000010000000008000000000000000000000000000000000000000000000000000000000000000000000000000000400000040000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000100004000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000040000000000008000000000000000004000000000000000000800000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000080000200000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000080000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,2)],233670,0x2000000000000080000800000000000000000080000000400000000000000000000000000100000008001000000000020000000000000000040000000000000000000000000000000000000000000000000040022000000000400003000000000000000000000000000001000000000000a000000000000000000000000000010000000020000000008200000000000080000200000000000000000000200000000000000000000080000000000000000000000000000010000000000000000000000011000000000000000000000000000000200804000000000000000000000000000000000000000000002000000000000000040000810000000200000000000000008400000000000000000000000000000000002000000000000000000000000000000000000000000000000100002000000000000800004000010000000000000008000000800000000000000000000000000000000000000000080300000000000100000000000000000000000000002000000000000000101000000000000004000000000000000000001080000000000000000000008000000000000000000000000000200000000000000000000000000000000800000000000000000000000000000000000000000000000400000000000000000002000000000000000080800000000000040000000004000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000040000010000800000000000000002000000000000000000000000000000000000000000000000002000000000000000000008000000400000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000100008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000030000000000000000000000000000000000000004000000000200000200000004000000000000000000000000000008000000000000000800000040000000000000020000000000000000000000000000000000000000000000808000000202000000000000000000000000200000000080000000008000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000008400000000000000000000000000000000000000000000000000000000000000000800000000000000000000000200000000000010004000000001000000000000000400000800000000000000000000000⟩]

private def primeRows_27 : List FactorRow := [

⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,3)],228832,0x1000010000010000400000080000200000000001000000000000000000000000000004400000000000000000000010100000000000000000000000000000000100000000001000000200008000000000000000000000000000000020000000000000000000000000008000000000200000000000000000002400000000204000000000000000000000000000000010000140000000020000108002000000000000000004000000000000000000000000000001000000000000008004000000004000000000000080100000000000000000000400000000000000000000100000040000000000000000000000000000000000000000000000000040000000000080000000000000000004000000000000000000000000000200000000000001000000000000800000000000000000000000000000000000000000000800000000000000001000000000000000000000000000100000020000000000000000000000000000000000000000000000000000000000000000000000000400000000000000011000000000010000000000000000020000000000000000000008000000000000000000000000000000020000004000001000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000420000000000000000000000000000000000000000000000000000800000000000000000000000000000011000000000020000000400000000000000000000000000000000000000000000800100000040800000000000800000080000000000000000000000000000000000001400001000000000000000000000000000000000004000000000000000000000000000000000010000004000000000000000400000000000000000000000000000000000000000000000000000000000040000000000000000000004000000000000000000000000000000000000000000000000000010004000000000000000010000000002000000000000000000000001000000000000000800000000000000000000000000000000000000000000800000000000000400000008000000000000000000000000010000000000000000041000000000000000000000004000000000000000000000000000000000000000000080000000000000000000000000000000000000001000000000000000000000000000000000000004400000000000200000000012000000000000010000000000000000000000000000000000000400000000000000040100000000000000000000000000000000000000000000000000004000000000000000000001000000000000000000000000000000000000000000000000000000000000000000400000000002000008000⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1),(3,1)],246026,0x800000000000000000000000000000000000000000000000000000000000000080000000000000000000000200000000480000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000800000040000000000000000000000000080000000000000000000000000000000000000000040000000000000008000000000000000000000010000000000000004000000020000000000000000000000000000000000000040000000000000000000004000000002000000000000000000000000000000000000000000000000000000000000000100000000000004000000000000800080000100000000000000000000080000000000000000200001000000000000000000000000000000000000248000000000000001000000000005000000000000000000000008001000000000000000000000002200000000000000000080001000000020000000000000000100000000000000000010000000000000000000000000004000000000000000000000001000002000000000000000400000000000001000040000000080001008000000000000000000000000000000000000000000000000020000400000002000000000000000000000000000000000020000000000020000000000000000000040000000000000000000000000000000000040000000000000000000000000000000000000000000000000010000000000000000000000002000000000008200000000001000000000000000002000000000002000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000004000000000000000004000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000040000000000000000000000000000000000010004000000000000040000000000000200000000000000000000000000000001000000800000000000000000000000204000000000000000008000004000000000008000000000400004000400000000000002000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000400000080000000000000000080000000000008000000000000000000000000000000000000000200000000000000000000000400000010000000000040000000000000004800004080000100000000000004000000000000000000800000002000200000020000000000000000000000000000000000000000000000000000200000000000100000000000000000000004000000000000000000000000000000000000000000000000000000000000⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,2),(3,2)],261992,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000100004000000000000000000020000000000000000081000000000100000010000000000000002200000000000000200000000000800000000000000000800000000000000000000000000000000000000020008004000040000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000800000000000000000000000000000400000000000000000000000000000004000000100010010000000000002080800000000000000000000008020000000000000000000000000000001000000000000000000000000000010000000000000000800080000000800000000800000000000000000000000012000210000000000100000000000000200000000000000000000100000000040000000200000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000004004000000000000000002000000100000000000040400000080000000000008000000000000000000002000000000000000000000001000000000000000000000000000000040000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000800000000000000000000800000000000000000000000000000040000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000001000480000000000000000000000000000000000000000000000110000000080000002000000400000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000800000000004080000000100000000000000010000001000000000020000000000000000000000004000002020000000000000000000000000000008000200000000000010000000000000000000000000000000000000000000000000000000000000000000020801000000000000000000000010000100000000000000000000000000000000000000000000000000000001000000000000000000000000010000000000000000010008000000000000000000000000000000000081000000000000000000200000000000005000000100000000000400⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,3),(3,3)],260312,0x1000000000008000100000000000000000000000020000400000000000000000000000000000021000000001000000000000000000000002000000020000000000000000000000000000000000000000000400000000000008000000000000000000000000000000000000000000000000000000000000000010000400000000000000000000004000000000200000010000000000000000000800000400000000000000000000000000000001000020000000101000000008000000000000000010000000000000000400040000000000000000000000008000000000000000000000000000000010000100000000000000000000000000000000000001000000100000000000000000100000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000800000000000000000000000020000000000000000000000000000080000000000000000040080004000300000001000000000000000400000000000000000000000000000000000010000000000000000000000200000000000000000000000000020000000000000000010000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000100000200008000000000000000000000000010000000000008000000000000000002000100000000000000000000000000000000000000000028500000000000000000000000000000000040000000000000000004000000000000100000000000000000000080200000000000004000000000000000000004000000000000000000080000000002200000000080000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000004004000000000020400000000000000000000000000000000000000000000000002000000000000000002000000000000020020000000000020000000000010080000000000000000000000000000000000000000000000800000020000000000000000000000800000000000000001000000000000000004000000000000000020000000000000000000000000000000000000000000020010000000000000000000202000000000000000000000000010002000200000000800000000008000200000080000400000000800⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2),(3,1)],235458,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000002000000000000000000000100000000000000000040000000000000000000000000000000000000000000000000000400000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000020000000000080000000000004000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩]

private def primeRows_28 : List FactorRow := [

⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2),(3,2)],242280,0x100001000000000000000000000000000000000000000000010000000000000000000000004000000000000000000000000000000000000000000000000000002000000000000000000000000000000000010000002000000000000000000000000000000000000010000000002000000000000000001100000000000000000100000004000000000000000000000000000800000000000000000000000000000000000000000000000000000010000000000000000000000000010000000000000000000000000000000000200000002008000000000830000000000000000000000000002000002000000000000000000040400000000000000000800000000000000000000100000000000000000000000000000000000000000000000000000000000000000800000000001000000000000100000000000000000000000000000000000000000000100000000000008000000000000000000000000000000040000000000000000000000000000000000000004000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000010000000000000000020000000000000000000008080000000000000000000000000000000000000008000002000000000004000000000000000000000020800000000000000040000000000000000000000000000000000000000000000000000000000000000010000000000000000001000000000000000000000000000000000000000000001000000000000000000000000800000000000000000000000020008000000040000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000010000000000000002000800000000002000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000001000000000000000000000000000000042004000000080000000000000000000000000000080000000400100000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004004000404000000000000000000000000120000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000100000000000000000000000000000000000000000000001000001000000000000000800000⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(2,2),(3,2),(4,2)],261354,0x80000000000000000000000000000000000000000000000000000000000000000400000000020000010000000102000000000000000000000000000200000000000001000000000000000001000000000000000000100000400000000000000000000000000000000000000000000000000000000001000020000000000008000000000000000040000000000000000000080002000000000040000000000000000000000000000000000000110000000000000000000000040000000000000000000000000000000020004000000000000000000000000000000000000000000000100000000004000000000000000000100100000000000000000008040000000000010000000000000000000000000000000000000000000000000000020000800000000010000000000000000000000000000000000008000000000004000000000000000000000040000000020800000000000000000000000000000000000100000000000001000000008000000000000000000001000000000000000000000000100000100000000040000000040020004000000000000000000000000000400000000000800000000010000000000000000000000000000000000000000000000000000000000000000400000000000000000200000000100000000000000000000000000000200000000000000000000000000004000000000000000000040800000000000000000000000000000000000000000000000001000100000000000100000000000000000000000000800000800000000000000000000000000001000000200000000000000000000000000000200000000000000000000000000000000000003200000000000000000000080000000000100000000000000004020000000000000000000000080000000000000000000001000000000000040000000000000000000000080000000000000000000000001000000000004000008000000000000000000000200000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000004000000000000000004100000000220008080000000000000000000000000000a400000000000000020000000000000000000000000000000000004000000000000000000008000000004000000001000010000000000000000000000000000000000000000000000000000000008000000000000000000000000000000002000000000000000000000000000040000000000000000000⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(2,2),(2,3),(2,4),(3,2)],272670,0x80000004008000000000000080000000000000000000204000000000000400000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000010002000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000040000000000000000000000000400000000000000000010000000000001000000000000000000000000000000000000000000000000020040000000000000000000000000000000000000000000000000000000000000000001000000000000000600000000000000001000800000008000000000000000000000800000020000001000000000000000000000000001000000100000000000000000000000800000000040000000000000000000000000000000002000100000000000001000000000000000040000000000000000000004000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000080000000000000000002000002000000010000000000000000000080000000000080000000000000000000001000000000000000000000000000000000002008000000000000000000000000000000000000010000000000000000000000000000000000000000000008004000000000000000000000000000000000000000000000000000000000000000050008400000000000000000000000000000000000000000040000000000800000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000040200000200000000100000000000000000000600000800000000000000000000000000000000000000000000000000002000000020000000000000000000040000000000000000000000000008000000000000100000000000000000000000000000200000000000800000008000000000000100000000000100000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000004800000000000080000004000000400000000000001000000000000000000000000000000000000000000000040000008000000000000000001000200000000000000000000000000000000000000000000000000000000000000001000000000000000000020000000020000100000000000000000000000000000000000000000000000000000000000000000000000000240000000000000000000800000004000000080000000240000000000000000000000000000000000000000000004000020000000000010000000000⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(2,2),(2,3),(3,2),(4,2)],262164,0x2000000000000000000000000000000008000000000000000000000000000100010000000000000000000000000000000004000000000000004000000000001000000000000000000000000100000000000000000100000000000000000008080000000000000000000800000000000000000000040000000000000000000000000000000020004000020000000000000000000000000000000000004000000000000040000004000000000000000000000000000000000020000000000400000000000000000000000000000000000000000000000000000000000000000000000000000100001040000000000000000000000000000001000000000000000200010000000020000000000000000000000000200000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000004000080200000000000000000000000000000000000000001000000000000002000000000000000000008000000000000000080000200000000080000000000000000020000000000000000000000000000000000000200000000800000000000080000000000000000000000000000000000000000000000008000000000000000000000000000000000000000c00000000001000000100000800000000000000000000000000000000000000000000000004000000000000000010000000000000000000000000000000000080000010000000080000000000000000000000000000000001000000000000000000000000050000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000080000000000000010000040000000020000000000000000000000000000120000000000000000000000000000000000000000000000000000000000000000000000000040004000000000000000000000020002000000000000000000000000000000000000000000020000000000001000000000000000000080000000000000000020000000000000000020000000000002000000000000000000000001000000000000000000000010040008000001000000000000400040000000000000000000000000000000000000004000004000000000000000100000000000002020010000000000000000000000000000000000000008800000200000000000000000000000004000000000000000000000000000000000000000008000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000004000008000000000000⟩,
⟨[(0,1),(1,1),(2,0),(2,1),(2,2),(3,1),(4,1),(5,1)],233780,0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000200000000400000000000000000000010000000000000000000040000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000040000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000200000000400000000000000800000000000000000000000000000000000000001000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000800040000000000000000000000020000400000000000000000000000000000000000000000000000000000000000000000000000000080002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩]

private def primeRows : List FactorRow := primeRows_0 ++ primeRows_1 ++ primeRows_2 ++ primeRows_3 ++ primeRows_4 ++ primeRows_5 ++ primeRows_6 ++ primeRows_7 ++ primeRows_8 ++ primeRows_9 ++ primeRows_10 ++ primeRows_11 ++ primeRows_12 ++ primeRows_13 ++ primeRows_14 ++ primeRows_15 ++ primeRows_16 ++ primeRows_17 ++ primeRows_18 ++ primeRows_19 ++ primeRows_20 ++ primeRows_21 ++ primeRows_22 ++ primeRows_23 ++ primeRows_24 ++ primeRows_25 ++ primeRows_26 ++ primeRows_27 ++ primeRows_28

private def allOctShapes : List (List Cell) := primeRows.map FactorRow.shape ++ octDomCerts.map Prod.fst ++ octT4Certs.map Prod.fst

private lemma all_append_of {α : Type} {p : α → Bool} {a b : List α}
    (ha : a.all p = true) (hb : b.all p = true) : (a ++ b).all p = true := by
  simp [ha, hb]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem grows0_ok : growth0.all (growthEntryCheck (growth1.map GrowthEntry.shape)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem grows1_ok : growth1.all (growthEntryCheck (growth2.map GrowthEntry.shape)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem grows2_ok : growth2.all (growthEntryCheck (growth3.map GrowthEntry.shape)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem grows3_ok : growth3.all (growthEntryCheck (growth4.map GrowthEntry.shape)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem grows4_ok : growth4.all (growthEntryCheck (growth5.map GrowthEntry.shape)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem grows5_ok : growth5.all (growthEntryCheck (growth6.map GrowthEntry.shape)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem grows6_0_ok : growth6_0.all (growthEntryCheck allOctShapes) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem grows6_1_ok : growth6_1.all (growthEntryCheck allOctShapes) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem grows6_2_ok : growth6_2.all (growthEntryCheck allOctShapes) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem grows6_3_ok : growth6_3.all (growthEntryCheck allOctShapes) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem grows6_4_ok : growth6_4.all (growthEntryCheck allOctShapes) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem grows6_5_ok : growth6_5.all (growthEntryCheck allOctShapes) = true := by decide +kernel

private theorem grows6_ok : growth6.all (growthEntryCheck allOctShapes) = true :=
  all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (grows6_0_ok) grows6_1_ok) grows6_2_ok) grows6_3_ok) grows6_4_ok) grows6_5_ok

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem tetCerts_ok :
    (growth3.map GrowthEntry.shape).all (fun s =>
      (s == t4List) || tetDomCerts.any (fun p => (p.1 == s) && !p.2.isEmpty && checkDominoCert s p.2)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem octDom_ok :
    octDomCerts.all (fun p => !p.2.isEmpty && checkDominoCert p.1 p.2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem octT4_ok :
    octT4Certs.all (fun p => checkT4Cert p.1 p.2) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_0_ok :
    primeRows_0.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_1_ok :
    primeRows_1.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_2_ok :
    primeRows_2.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_3_ok :
    primeRows_3.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_4_ok :
    primeRows_4.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_5_ok :
    primeRows_5.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_6_ok :
    primeRows_6.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_7_ok :
    primeRows_7.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_8_ok :
    primeRows_8.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_9_ok :
    primeRows_9.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_10_ok :
    primeRows_10.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_11_ok :
    primeRows_11.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_12_ok :
    primeRows_12.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_13_ok :
    primeRows_13.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_14_ok :
    primeRows_14.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_15_ok :
    primeRows_15.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_16_ok :
    primeRows_16.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_17_ok :
    primeRows_17.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_18_ok :
    primeRows_18.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_19_ok :
    primeRows_19.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_20_ok :
    primeRows_20.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_21_ok :
    primeRows_21.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_22_ok :
    primeRows_22.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_23_ok :
    primeRows_23.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_24_ok :
    primeRows_24.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_25_ok :
    primeRows_25.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_26_ok :
    primeRows_26.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_27_ok :
    primeRows_27.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_28_ok :
    primeRows_28.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

private theorem primeRows_ok :
    primeRows.all (fun r => factorCheck r.shape r.mass r.mask) = true :=
  all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (primeRows_0_ok) primeRows_1_ok) primeRows_2_ok) primeRows_3_ok) primeRows_4_ok) primeRows_5_ok) primeRows_6_ok) primeRows_7_ok) primeRows_8_ok) primeRows_9_ok) primeRows_10_ok) primeRows_11_ok) primeRows_12_ok) primeRows_13_ok) primeRows_14_ok) primeRows_15_ok) primeRows_16_ok) primeRows_17_ok) primeRows_18_ok) primeRows_19_ok) primeRows_20_ok) primeRows_21_ok) primeRows_22_ok) primeRows_23_ok) primeRows_24_ok) primeRows_25_ok) primeRows_26_ok) primeRows_27_ok) primeRows_28_ok

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem tally_ok :
    let t := tally13 (primeRows.map FactorRow.mask)
    t.getD 10 0 = (1 <<< 2923) ∧ t.getD 12 0 = 0 := by decide +kernel

-- Cover theorems for sizes 2, 4, 8
private lemma cover_size2 (s : Shape) (hs : polyomino s) (hc : s.card = 2) :
    congruent s dominoList.toFinset := by
  have t0 : PartialCover s (growth0.map GrowthEntry.shape) 1 := partial_singleton hs
  have t1 := grow_partial hs (by decide : 0 < 1) (by omega : 1 < s.card) grows0_ok t0
  obtain ⟨c, hcm, hcongr⟩ := finish_partial hc t1
  have h1 : growth1.map GrowthEntry.shape = [dominoList] := by decide
  rw [h1, List.mem_singleton] at hcm; subst hcm; exact hcongr

private lemma cover_prime4 (s : Shape) (hp : primeShape s) (hc : s.card = 4) :
    congruent s t4List.toFinset := by
  have hs := hp.1
  have t0 : PartialCover s (growth0.map GrowthEntry.shape) 1 := partial_singleton hs
  have t1 := grow_partial hs (by decide) (by omega) grows0_ok t0
  have t2 := grow_partial hs (by decide) (by omega) grows1_ok t1
  have t3 := grow_partial hs (by decide) (by omega) grows2_ok t2
  obtain ⟨c, hcm, hcongr⟩ := finish_partial hc t3
  have hok := List.all_eq_true.mp tetCerts_ok c hcm
  rw [Bool.or_eq_true] at hok
  rcases hok with h_eq | h_dom
  · rw [beq_iff_eq.mp h_eq] at hcongr; exact hcongr
  · obtain ⟨p, _, hp_ok⟩ := List.any_eq_true.mp h_dom
    simp only [Bool.and_eq_true] at hp_ok
    obtain ⟨⟨_, hpne_b⟩, hcert⟩ := hp_ok
    have hpne : p.2 ≠ [] := by cases h2 : p.2 with | nil => simp [h2] at hpne_b | cons _ _ => simp
    have ht : tiles dominoList.toFinset c.toFinset := checkDominoCert_sound hpne hcert
    have ht_s : tiles dominoList.toFinset s := tiles_congr_right (congruent_symm hcongr) ht
    exact absurd hp (not_prime_of_domino (by omega) ht_s)

private lemma cover_prime8 (s : Shape) (hp : primeShape s) (hc : s.card = 8) :
    ∃ r ∈ primeRows, congruent s r.shape.toFinset := by
  have hs := hp.1
  have t0 : PartialCover s (growth0.map GrowthEntry.shape) 1 := partial_singleton hs
  have t1 := grow_partial hs (by decide) (by omega) grows0_ok t0
  have t2 := grow_partial hs (by decide) (by omega) grows1_ok t1
  have t3 := grow_partial hs (by decide) (by omega) grows2_ok t2
  have t4 := grow_partial hs (by decide) (by omega) grows3_ok t3
  have t5 := grow_partial hs (by decide) (by omega) grows4_ok t4
  have t6 := grow_partial hs (by decide) (by omega) grows5_ok t5
  have t7 := grow_partial hs (by decide) (by omega) grows6_ok t6
  obtain ⟨c, hcm, hcongr⟩ := finish_partial hc t7
  simp only [allOctShapes, List.mem_append, List.mem_map] at hcm
  rcases hcm with (⟨r, hr, rfl⟩ | ⟨p, hp_mem, rfl⟩) | ⟨p, hp_mem, rfl⟩
  · exact ⟨r, hr, hcongr⟩
  · have hcert := List.all_eq_true.mp octDom_ok p hp_mem
    simp only [Bool.and_eq_true] at hcert
    have hpne : p.2 ≠ [] := by cases h2 : p.2 with | nil => simp [h2] at hcert | cons _ _ => simp
    have ht : tiles dominoList.toFinset p.1.toFinset := checkDominoCert_sound hpne hcert.2
    exact absurd hp (not_prime_of_domino (by omega) (tiles_congr_right (congruent_symm hcongr) ht))
  · have hcert := List.all_eq_true.mp octT4_ok p hp_mem
    have ht : tiles t4List.toFinset p.1.toFinset := checkT4Cert_sound hcert
    exact absurd hp (not_prime_of_t4 (by omega) (tiles_congr_right (congruent_symm hcongr) ht))

-- Final assembly
theorem H3_proof : OMA.R_oeis_a380455_R1.H3 := by
  intro j hreal
  by_contra hgt
  have hj13 : 13 ≤ j := by omega
  obtain ⟨board, factors, hpoly, hcard, hfcard, hfac, huniq⟩ := hreal
  -- Since j >= 2, no factor has size 16 (otherwise board is prime, forcing all factors to have size 16 -> j <= 1)
  have hno16 : ∀ t ∈ factors, t.card ≠ 16 := by
    intro t ht htc
    have h16_all : ∀ s ∈ factors, s = t := by
      intro s hs
      have ⟨hsp, hst⟩ := hfac s hs
      have ⟨htp, htt⟩ := hfac t ht
      have hcongr_tb : congruent t board := by
        obtain ⟨parts, _, hcov, hsame, hdisj⟩ := htt
        have hp1 : parts.card = 1 := by
          have := parts_card hcov hsame hdisj; rw [hcard, htc] at this; omega
        obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hp1
        simp only [Finset.singleton_biUnion, id_eq] at hcov
        exact hcov ▸ hsame q (Finset.mem_singleton_self q)
      have hsc : s.card = 16 := by
        have hst_t : tiles s t := tiles_congr_right (congruent_symm hcongr_tb) hst
        have := htp.2.2 s hsp.1 hsp.2.1 hst_t
        omega
      have hcongr_sb : congruent s board := by
        obtain ⟨parts, _, hcov, hsame, hdisj⟩ := hst
        have hp1 : parts.card = 1 := by
          have := parts_card hcov hsame hdisj; rw [hcard, hsc] at this; omega
        obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hp1
        simp only [Finset.singleton_biUnion, id_eq] at hcov
        exact hcov ▸ hsame q (Finset.mem_singleton_self q)
      exact huniq s hs t ht (congruent_trans hcongr_sb (congruent_symm hcongr_tb))
    have hsub : factors ⊆ {t} := fun s hs => Finset.mem_singleton.mpr (h16_all s hs)
    have := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at this
    omega
  -- Every factor has card in {2, 4, 8}
  have hsizes : ∀ t ∈ factors, t.card = 2 ∨ t.card = 4 ∨ t.card = 8 := by
    intro t ht
    have ⟨htp, htt⟩ := hfac t ht
    have hdvd : t.card ∣ 16 := hcard ▸ tile_card htt
    have hgt1 : 1 < t.card := htp.2.1
    have hne16 : t.card ≠ 16 := hno16 t ht
    have hle16 : t.card ≤ 16 := Nat.le_of_dvd (by decide) hdvd
    have hfin : ∀ d ≤ 16, 1 < d → d ≠ 16 → d ∣ 16 → d = 2 ∨ d = 4 ∨ d = 8 := by decide
    exact hfin t.card hle16 hgt1 hne16 hdvd
  set f2 := factors.filter (fun t => t.card = 2)
  set f4 := factors.filter (fun t => t.card = 4)
  set f8 := factors.filter (fun t => t.card = 8)
  have hf2_le : f2.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    have hca := cover_size2 a (hfac a ha.1).1.1 ha.2
    have hcb := cover_size2 b (hfac b hb.1).1.1 hb.2
    exact huniq a ha.1 b hb.1 (congruent_trans hca (congruent_symm hcb))
  have hf4_le : f4.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    have hca := cover_prime4 a (hfac a ha.1).1 ha.2
    have hcb := cover_prime4 b (hfac b hb.1).1 hb.2
    exact huniq a ha.1 b hb.1 (congruent_trans hca (congruent_symm hcb))
  have hsum : factors.card = f2.card + f4.card + f8.card := by
    have hu : factors = f2 ∪ f4 ∪ f8 := by
      ext t; simp only [f2, f4, f8, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro ht; rcases hsizes t ht with h | h | h
        · exact Or.inl (Or.inl ⟨ht, h⟩)
        · exact Or.inl (Or.inr ⟨ht, h⟩)
        · exact Or.inr ⟨ht, h⟩
      · rintro ((⟨ht, _⟩ | ⟨ht, _⟩) | ⟨ht, _⟩) <;> exact ht
    have hd1 : Disjoint f2 f4 := by
      rw [Finset.disjoint_left]; intro t h1 h2; simp only [f2, f4, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (f2 ∪ f4) f8 := by
      rw [Finset.disjoint_left]; intro t h1 h2
      simp only [f2, f4, f8, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    conv_lhs => rw [hu]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hf8_ge11 : 11 ≤ f8.card := by omega
  -- Map f8 injectively into primeRows indices whose mask has bit (signature board) set
  have hmatch : ∀ t ∈ f8, ∃ i : Fin primeRows.length,
      congruent t (primeRows[i]).shape.toFinset ∧
      (primeRows[i]).mask.testBit (signature board) = true ∧
      (signature board = 2923 → congruent board bd0List.toFinset) := by
    intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨r, hr, hcongr⟩ := cover_prime8 t (hfac t ht.1).1 ht.2
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hr_ok := List.all_eq_true.mp primeRows_ok primeRows[i] (List.getElem_mem hi)
    have ht_r : tiles primeRows[i].shape.toFinset board :=
      tiles_congr_left hcongr (hfac t ht.1).2
    have ⟨hbit, hbd0⟩ := factorCheck_sound hr_ok board hpoly hcard ht_r
    exact ⟨⟨i, hi⟩, hcongr, hbit, hbd0⟩
  obtain ⟨t0, ht0⟩ := Finset.card_pos.mp (by omega : 0 < f8.card)
  choose idx hidx using hmatch
  have hidx_inj : Set.InjOn (fun t => if ht : t ∈ f8 then idx t ht else idx t0 ht0) (f8 : Set Shape) := by
    intro a ha b hb heq
    have ha' : a ∈ f8 := ha; have hb' : b ∈ f8 := hb
    simp only [dif_pos ha', dif_pos hb'] at heq
    have hca := (hidx a ha').1
    have hcb := (hidx b hb').1
    rw [heq] at hca
    exact huniq a (Finset.mem_filter.mp ha').1 b (Finset.mem_filter.mp hb').1
      (congruent_trans hca (congruent_symm hcb))
  set goodIdx : Finset (Fin primeRows.length) :=
    Finset.univ.filter fun i => (primeRows[i]).mask.testBit (signature board) = true
  have himg_sub : f8.image (fun t => if ht : t ∈ f8 then idx t ht else idx t0 ht0) ⊆ goodIdx := by
    intro i hi
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
    simp only [dif_pos ht, goodIdx, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hidx t ht).2.1
  have hgood_ge : f8.card ≤ goodIdx.card := by
    rw [← Finset.card_image_of_injOn hidx_inj]
    exact Finset.card_le_card himg_sub
  have hcountP : (primeRows.map FactorRow.mask).countP (fun m => m.testBit (signature board)) = goodIdx.card := by
    have haux : ∀ (l : List FactorRow) (p : ℕ → Bool),
        (l.map FactorRow.mask).countP p = (Finset.univ.filter fun i : Fin l.length => p l[i].mask).card := by
      intro l p
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.countP_cons, ih, Finset.card_filter, List.length_cons]
        rw [Fin.sum_univ_succ]
        cases hpx : p x.mask <;> simp [hpx, Nat.add_comm]
    exact haux primeRows (fun m => m.testBit (signature board))
  -- 13th tally bit is 0, so f8.card <= 12
  have hf8_le12 : f8.card ≤ 12 := by
    by_contra h13
    have hge13 : (primeRows.map FactorRow.mask).countP (fun m => m.testBit (signature board)) ≥ 12 + 1 := by
      omega
    have hbit := (tally13_bit (signature board) (primeRows.map FactorRow.mask) 12 (by omega)).mp hge13
    rw [tally_ok.2] at hbit; simp at hbit
  -- 11th tally bit is (1 <<< 2923), so signature board = 2923!
  have hsig2923 : signature board = 2923 := by
    have hge11 : (primeRows.map FactorRow.mask).countP (fun m => m.testBit (signature board)) ≥ 10 + 1 := by
      omega
    have hbit := (tally13_bit (signature board) (primeRows.map FactorRow.mask) 10 (by omega)).mp hge11
    rw [tally_ok.1, Nat.testBit_shiftLeft] at hbit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbit
    have h1 : (1 : ℕ).testBit (signature board - 2923) = true := hbit.2
    have hz : signature board - 2923 = 0 := by
      cases hk : signature board - 2923 with
      | zero => rfl
      | succ k => rw [hk] at h1; simp [Nat.testBit_succ] at h1
    omega
  -- Pick one factor in f8 to deduce congruent board bd0
  have hbd0 : congruent board bd0List.toFinset := (hidx t0 ht0).2.2 hsig2923
  -- Since f8.card <= 12 and f2 + f4 + f8 >= 13, either f2 or f4 is nonempty!
  have h24 : 0 < f2.card ∨ 0 < f4.card := by omega
  rcases h24 with h2 | h4
  · obtain ⟨t, ht⟩ := Finset.card_pos.mp h2
    rw [Finset.mem_filter] at ht
    have hcd := cover_size2 t (hfac t ht.1).1.1 ht.2
    have htd : tiles dominoList.toFinset board := tiles_congr_left hcd (hfac t ht.1).2
    exact bd0_not_domino (tiles_congr_right hbd0 htd)
  · obtain ⟨t, ht⟩ := Finset.card_pos.mp h4
    rw [Finset.mem_filter] at ht
    have hct := cover_prime4 t (hfac t ht.1).1 ht.2
    have htt : tiles t4List.toFinset board := tiles_congr_left hct (hfac t ht.1).2
    exact bd0_not_t4 (tiles_congr_right hbd0 htt)

end OMA.P_oeis_a380455_R1_H3

theorem OMA.solution : OMA.R_oeis_a380455_R1.H3 :=
  OMA.P_oeis_a380455_R1_H3.H3_proof
