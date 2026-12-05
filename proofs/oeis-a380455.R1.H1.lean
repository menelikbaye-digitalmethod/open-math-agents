import OMAReductions.R_oeis_a380455_R1

/-! A connected two-piece tiling determines a modular distance signature. -/

namespace PolyominoBound

abbrev Cell := ℤ × ℤ
abbrev Turn := Bool × Bool × Bool

def sign (b : Bool) : ℤ := if b then -1 else 1

def rotate (g : Turn) (p : Cell) : Cell :=
  let q := if g.1 then (p.2, p.1) else p
  (sign g.2.1 * q.1, sign g.2.2 * q.2)

def move (g : Turn) (o p : Cell) : Cell := o + rotate g p

def turns : List Turn :=
  [false, true].flatMap fun s => [false, true].flatMap fun x =>
    [false, true].map fun y => (s, x, y)

def neighbors (p : Cell) : List Cell :=
  [p + (1, 0), p + (-1, 0), p + (0, 1), p + (0, -1)]

def distanceIndex (p q : Cell) : ℕ :=
  let a := (p.1 - q.1).natAbs
  let b := (p.2 - q.2).natAbs
  14 * max a b + min a b

def weightCode : ℕ := 0x2ca67e36a95054f7be6398a1eb4549bebca8ed218fdeb032823dcdfd3a870f9d52fee7fd8ccda07ebd98feb7dd220fd66d3f3a43daca96d2733d0e86a15b00a3bc4641368d728fbc083116808e22d450f9da1e5235811402b549fac10a009667c7a0f34d4cf61a1c74572cd0a04d2be48ee22a12381acefd3f7532eb4e1719ea3438f9b32fdf916620bf44a868e25adf18ffb7fe844f357f9332ea3d49be05077a6a68c11e47878626145cd7a072559be942146799d0853ead505cd584b61c1c53535f70bc8071543c78a8c05a003ccc97e05119c45208b47c1a6450356f094c5a4b6350bdde43a9bfd110fe6f725ca36c12fde7ba9fda7762ea418f784b731fb6ffd2aa816fbc7fda665e14433cac627e78caeb34c1d7dcb706c847f57b71d94dc0b2228345ac6a39c574f1d19234081bc675503ed565c7697838401e001

def weight (p q : Cell) : ℕ :=
  (weightCode >>> (13 * distanceIndex p q)) &&& 8191

def crossWeight (a b : List Cell) (o : Cell) : ℕ :=
  a.foldl (fun n p => b.foldl (fun k q => k + weight p (o + q)) n) 0

def offsets (a b : List Cell) : List Cell :=
  (a.flatMap (fun p => (neighbors p).flatMap fun q => b.map (q - ·))).eraseDups

def leftWeight (a : List Cell) : ℕ := crossWeight a a 0

def orbitCheck (a : List Cell) (mass mask : ℕ) (g : Turn) : Bool :=
  let b := a.map (rotate g)
  (offsets a b).all fun o =>
    (b.any fun q => a.contains (o + q)) ||
      mask.testBit ((2 * mass + 2 * crossWeight a b o) % 8191)

def factorCheck (a : List Cell) (mass mask : ℕ) : Bool :=
  decide (leftWeight a = mass) && turns.all (orbitCheck a mass mask)

def advanceCounts (old : List ℕ) (mask : ℕ) : List ℕ :=
  (old.headD 0 ||| mask) :: old.tail.zipWith (fun hi lo => hi ||| (lo &&& mask)) old

def tally : List ℕ → List ℕ
  | [] => List.replicate 10 0
  | m :: rest => advanceCounts (tally rest) m

def tenthMask (masks : List ℕ) : ℕ :=
  (tally masks)[9]?.getD 0

end PolyominoBound

open Finset OMA.S_oeis_a380455

namespace PolyominoBound

private lemma sign_cases (b : Bool) : sign b = 1 ∨ sign b = -1 := by
  cases b <;> decide

private lemma sign_surj {x : ℤ} (h : x = 1 ∨ x = -1) : ∃ b, x = sign b := by
  rcases h with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

lemma congruent_iff_move (a b : Shape) :
    congruent a b ↔ ∃ (g : Turn) (o : Cell), b = a.image (move g o) := by
  constructor
  · rintro ⟨s, x, y, o, hx, hy, h⟩
    obtain ⟨p, rfl⟩ := sign_surj hx
    obtain ⟨q, rfl⟩ := sign_surj hy
    exact ⟨(s, p, q), o, h⟩
  · rintro ⟨⟨s, p, q⟩, o, h⟩
    exact ⟨s, sign p, sign q, o, sign_cases p, sign_cases q, h⟩

def inverse (g : Turn) : Turn := if g.1 then (true, g.2.2, g.2.1) else g

def compose (g h : Turn) : Turn :=
  (g.1 ^^ h.1, (if h.1 then g.2.2 else g.2.1) ^^ h.2.1,
    (if h.1 then g.2.1 else g.2.2) ^^ h.2.2)

lemma rotate_inverse (g : Turn) (p : Cell) : rotate (inverse g) (rotate g p) = p := by
  obtain ⟨s, x, y⟩ := g
  cases s <;> cases x <;> cases y <;> simp [rotate, inverse, sign]

lemma rotate_compose (g h : Turn) (p : Cell) : rotate (compose g h) p = rotate h (rotate g p) := by
  obtain ⟨s, x, y⟩ := g
  obtain ⟨t, u, v⟩ := h
  cases s <;> cases t <;> cases x <;> cases y <;> cases u <;> cases v <;>
    simp [rotate, compose, sign]

lemma rotate_add (g : Turn) (p q : Cell) : rotate g (p + q) = rotate g p + rotate g q := by
  obtain ⟨s, x, y⟩ := g
  cases s <;> ext <;> simp [rotate, mul_add]

lemma move_injective (g : Turn) (o : Cell) : Function.Injective (move g o) := by
  intro p q h
  have he := add_left_cancel (show o + rotate g p = o + rotate g q from h)
  simpa only [rotate_inverse] using congrArg (rotate (inverse g)) he

lemma congruent_card {a b : Shape} (h : congruent a b) : a.card = b.card := by
  obtain ⟨g, o, rfl⟩ := (congruent_iff_move a b).mp h
  exact (Finset.card_image_of_injective a (move_injective g o)).symm

lemma congruent_symm {a b : Shape} (h : congruent a b) : congruent b a := by
  obtain ⟨g, o, rfl⟩ := (congruent_iff_move a b).mp h
  refine (congruent_iff_move _ _).mpr ⟨inverse g, -rotate (inverse g) o, ?_⟩
  rw [Finset.image_image]
  have he : move (inverse g) (-rotate (inverse g) o) ∘ move g o = id := by
    funext p
    simp [move, rotate_add, rotate_inverse]
  rw [he, Finset.image_id]

lemma congruent_trans {a b c : Shape} (h : congruent a b) (k : congruent b c) :
    congruent a c := by
  obtain ⟨g, o, rfl⟩ := (congruent_iff_move a b).mp h
  obtain ⟨j, p, rfl⟩ := (congruent_iff_move _ c).mp k
  refine (congruent_iff_move _ _).mpr ⟨compose g j, p + rotate j o, ?_⟩
  rw [Finset.image_image]
  apply Finset.image_congr
  intro u _
  simp [move, rotate_compose, rotate_add, add_assoc]

lemma neighbors_iff (p q : Cell) : q ∈ neighbors p ↔ adjacent p q := by
  obtain ⟨x, y⟩ := p
  obtain ⟨u, v⟩ := q
  simp [neighbors, adjacent]
  omega

lemma move_adjacent (g : Turn) (o p q : Cell) :
    adjacent (move g o p) (move g o q) ↔ adjacent p q := by
  obtain ⟨s, x, y⟩ := g
  cases s <;> cases x <;> cases y <;> simp [move, rotate, sign, adjacent] <;> omega

lemma turns_complete (g : Turn) : g ∈ turns := by
  obtain ⟨s, x, y⟩ := g
  cases s <;> cases x <;> cases y <;> decide

lemma connected_cross {a s : Shape} (hs : polyomino s) (ha : a.Nonempty)
    (hsub : a ⊆ s) (hne : a ≠ s) :
    ∃ p ∈ a, ∃ q ∈ s, q ∉ a ∧ adjacent p q := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq, hqa⟩ := not_subset.mp (fun h => hne (Subset.antisymm hsub h))
  by_contra hn
  apply hqa
  have aux (v : s) (hv : Relation.ReflTransGen (fun u w : s => adjacent u.val w.val)
      (⟨p, hsub hp⟩ : s) v) : v.val ∈ a := by
    induction hv with
    | refl => exact hp
    | @tail u v _ edge hu =>
      by_contra h
      exact hn ⟨u.val, hu, v.val, v.property, h, edge⟩
  exact aux ⟨q, hq⟩ (hs.2 ⟨p, hsub hp⟩ ⟨q, hq⟩)

lemma parts_card {a s : Shape} {parts : Finset Shape}
    (hcov : parts.biUnion id = s) (hsame : ∀ p ∈ parts, congruent a p)
    (hd : ∀ p ∈ parts, ∀ q ∈ parts, p ≠ q → Disjoint p q) :
    s.card = parts.card * a.card := by
  rw [← hcov]
  change (parts.biUnion fun p => p).card = parts.card * a.card
  rw [Finset.card_biUnion (fun p hp q hq hne => hd p hp q hq hne)]
  rw [Finset.sum_congr rfl (fun p hp => (congruent_card (hsame p hp)).symm)]
  simp

lemma tile_card {a s : Shape} (h : tiles a s) : a.card ∣ s.card := by
  obtain ⟨parts, _, hcov, hsame, hd⟩ := h
  exact ⟨parts.card, (parts_card hcov hsame hd).trans (Nat.mul_comm _ _)⟩

lemma full_factor {a s : Shape} (h : tiles a s) (hc : a.card = s.card)
    (hp : 0 < a.card) : congruent a s := by
  obtain ⟨parts, _, hcov, hs, hd⟩ := h
  have he : parts.card * a.card = 1 * a.card := by
    simpa only [one_mul, hc] using (parts_card hcov hs hd).symm
  have h1 : parts.card = 1 := (Nat.mul_right_cancel_iff hp).mp he
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
  simp only [Finset.singleton_biUnion, id_eq] at hcov
  subst s
  exact hs p (mem_singleton_self p)

lemma tiles_image {a s : Shape} (h : tiles a s) (g : Turn) (o : Cell) :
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
      apply Finset.mem_image.mpr
      exact ⟨v, hcov ▸ Finset.mem_biUnion.mpr ⟨r, hr, hv⟩, rfl⟩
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

end PolyominoBound

namespace PolyominoBound

private lemma signed_delta (b : Bool) (x y : ℤ) :
    (sign b * x - sign b * y).natAbs = (x - y).natAbs := by
  rw [← mul_sub, Int.natAbs_mul]
  cases b <;> simp [sign]

lemma weight_move (g : Turn) (o p q : Cell) :
    weight (move g o p) (move g o q) = weight p q := by
  obtain ⟨s, x, y⟩ := g
  cases s
  · simp [weight, distanceIndex, move, rotate, signed_delta]
  · simp [weight, distanceIndex, move, rotate, signed_delta, max_comm, min_comm]

lemma weight_symm (p q : Cell) : weight p q = weight q p := by
  have ax : (p.1 - q.1).natAbs = (q.1 - p.1).natAbs := by
    rw [← Int.natAbs_neg (q.1 - p.1), neg_sub]
  have ay : (p.2 - q.2).natAbs = (q.2 - p.2).natAbs := by
    rw [← Int.natAbs_neg (q.2 - p.2), neg_sub]
  simp only [weight, distanceIndex, ax, ay]

def signatureRaw (a : Shape) : ℕ := ∑ p ∈ a, ∑ q ∈ a, weight p q

def signature (a : Shape) : ℕ := signatureRaw a % 8191

lemma signatureRaw_move (a : Shape) (g : Turn) (o : Cell) :
    signatureRaw (a.image (move g o)) = signatureRaw a := by
  unfold signatureRaw
  rw [Finset.sum_image (move_injective g o).injOn]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_image (move_injective g o).injOn]
  simp only [weight_move]

lemma signature_move (a : Shape) (g : Turn) (o : Cell) :
    signature (a.image (move g o)) = signature a := by
  simp only [signature, signatureRaw_move]

lemma signatureRaw_union {a b : Shape} (hd : Disjoint a b) :
    signatureRaw (a ∪ b) = signatureRaw a + signatureRaw b +
      2 * (∑ p ∈ a, ∑ q ∈ b, weight p q) := by
  have he : (∑ p ∈ b, ∑ q ∈ a, weight p q) = ∑ p ∈ a, ∑ q ∈ b, weight p q := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => weight_symm q p
  simp only [signatureRaw, Finset.sum_union hd, Finset.sum_add_distrib, he]
  omega

private lemma foldl_add_sum {α : Type} (f : α → ℕ) (xs : List α) (n : ℕ) :
    xs.foldl (fun x a => x + f a) n = n + (xs.map f).sum := by
  induction xs generalizing n with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.add_assoc]

lemma crossWeight_sum {a b : List Cell} (ha : a.Nodup) (hb : b.Nodup) (o : Cell) :
    crossWeight a b o = ∑ p ∈ a.toFinset, ∑ q ∈ b.toFinset, weight p (o + q) := by
  unfold crossWeight
  simp only [foldl_add_sum, zero_add]
  rw [List.sum_toFinset _ ha]
  simp only [List.sum_toFinset _ hb]

lemma crossWeight_move_sum {a : List Cell} (ha : a.Nodup) (g : Turn) (o : Cell) :
    crossWeight a (a.map (rotate g)) o =
      ∑ p ∈ a.toFinset, ∑ q ∈ a.toFinset.image (move g o), weight p q := by
  have hinj : Function.Injective (rotate g) := by
    intro u v h
    simpa only [rotate_inverse] using congrArg (rotate (inverse g)) h
  rw [crossWeight_sum ha (ha.map hinj)]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_image (move_injective g o).injOn]
  have hm : (a.map (rotate g)).toFinset = a.toFinset.image (rotate g) := by
    ext q
    simp
  rw [hm, Finset.sum_image hinj.injOn]
  rfl

lemma weight_union {a : List Cell} (hn : a.Nodup) (g : Turn) (o : Cell)
    (hd : Disjoint a.toFinset (a.toFinset.image (move g o))) :
    signature (a.toFinset ∪ a.toFinset.image (move g o)) =
      (2 * leftWeight a + 2 * crossWeight a (a.map (rotate g)) o) % 8191 := by
  have hm : leftWeight a = signatureRaw a.toFinset := by
    simp [leftWeight, crossWeight_sum hn hn, signatureRaw]
  unfold signature
  rw [signatureRaw_union hd, signatureRaw_move, ← crossWeight_move_sum hn, hm]
  congr 1
  omega

lemma factorCheck_sound {a : List Cell} {mass mask : ℕ} (hn : a.Nodup)
    (check : factorCheck a mass mask = true) (g : Turn) (o : Cell)
    (hd : Disjoint a.toFinset (a.toFinset.image (move g o)))
    (touch : ∃ p ∈ a.toFinset, ∃ q ∈ a.toFinset, adjacent p (move g o q)) :
    mask.testBit (signature (a.toFinset ∪ a.toFinset.image (move g o))) = true := by
  have check' := Bool.and_eq_true_iff.mp check
  have mass_eq : leftWeight a = mass := of_decide_eq_true check'.1
  have hgood := List.all_eq_true.mp check'.2 g (turns_complete g)
  have ho : o ∈ offsets a (a.map (rotate g)) := by
    obtain ⟨p, hp, q, hq, h⟩ := touch
    unfold offsets
    rw [List.mem_eraseDups]
    apply List.mem_flatMap.mpr
    refine ⟨p, List.mem_toFinset.mp hp, List.mem_flatMap.mpr ⟨move g o q,
      (neighbors_iff _ _).mpr h, List.mem_map.mpr ⟨rotate g q,
        List.mem_map.mpr ⟨q, List.mem_toFinset.mp hq, rfl⟩, ?_⟩⟩⟩
    simp [move]
  have hor := Bool.or_eq_true_iff.mp (List.all_eq_true.mp hgood o ho)
  rcases hor with hbad | hmask
  · obtain ⟨q, hq, h⟩ := List.any_eq_true.mp hbad
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
    apply False.elim
    exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h))
      (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hv))
  · rw [weight_union hn g o hd, mass_eq]
    exact hmask

end PolyominoBound

namespace PolyominoBound

lemma two_part_signature {f s : Shape} {a : List Cell} {mass mask : ℕ}
    (hs : polyomino s) (hn : s.card = 14) (hf : f.card = 7) (ht : tiles f s)
    (hmodel : congruent f a.toFinset) (hlist : a.Nodup)
    (hcheck : factorCheck a mass mask = true) : mask.testBit (signature s) = true := by
  obtain ⟨parts, _, hcov, hparts, hd⟩ := ht
  have hsize := parts_card hcov hparts hd
  rw [hn, hf] at hsize
  have htwo : parts.card = 2 := by omega
  obtain ⟨u, v, huv, hpartsEq⟩ := Finset.card_eq_two.mp htwo
  subst parts
  have hu : u ∈ ({u, v} : Finset Shape) := by simp
  have hv : v ∈ ({u, v} : Finset Shape) := by simp
  have huSize : u.card = 7 := (congruent_card (hparts u hu)).symm.trans hf
  have huNe : u ≠ s := by intro he; rw [he, hn] at huSize; omega
  have hdis : Disjoint u v := hd u hu v hv huv
  have hcov' : u ∪ v = s := by simpa using hcov
  obtain ⟨p, hp, q, hq, hqu, he⟩ := connected_cross hs (Finset.card_pos.mp (by omega))
    (hcov' ▸ Finset.subset_union_left) huNe
  have hqv : q ∈ v := (Finset.mem_union.mp (hcov'.symm ▸ hq)).resolve_left hqu
  obtain ⟨g, o, ha⟩ := (congruent_iff_move u a.toFinset).mp
    (congruent_trans (congruent_symm (hparts u hu)) hmodel)
  have hbCong : congruent a.toFinset (v.image (move g o)) := by
    apply congruent_trans (congruent_symm hmodel)
    exact congruent_trans (hparts v hv) ((congruent_iff_move _ _).mpr ⟨g, o, rfl⟩)
  obtain ⟨k, c, hb⟩ := (congruent_iff_move _ _).mp hbCong
  have hcovMove : a.toFinset ∪ a.toFinset.image (move k c) = s.image (move g o) := by
    rw [← hb, ha, ← Finset.image_union, hcov']
  have hdisMove : Disjoint a.toFinset (a.toFinset.image (move k c)) := by
    rw [← hb, ha]
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨x₁, hx₁, he₁⟩ := Finset.mem_image.mp hx
    obtain ⟨x₂, hx₂, he₂⟩ := Finset.mem_image.mp hy
    obtain rfl := move_injective g o (he₁.trans he₂.symm)
    exact Finset.disjoint_left.mp hdis hx₁ hx₂
  have htouch : ∃ p' ∈ a.toFinset, ∃ q' ∈ a.toFinset, adjacent p' (move k c q') := by
    have hp' : move g o p ∈ a.toFinset := ha.symm ▸ Finset.mem_image_of_mem _ hp
    have hq' : move g o q ∈ a.toFinset.image (move k c) := hb ▸ Finset.mem_image_of_mem _ hqv
    obtain ⟨q', hq', hqe⟩ := Finset.mem_image.mp hq'
    refine ⟨move g o p, hp', q', hq', ?_⟩
    rw [hqe]
    exact (move_adjacent g o p q).mpr he
  have hh := factorCheck_sound hlist hcheck k c hdisMove htouch
  rwa [hcovMove, signature_move] at hh

def domino : Shape := {(0, 0), (1, 0)}

lemma two_cell_shape {a : Shape} (ha : polyomino a) (hc : a.card = 2) : congruent domino a := by
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hc
  have hsub : ({p} : Shape) ⊆ {p, q} := by simp
  have hne : ({p} : Shape) ≠ {p, q} := by
    intro eq
    have hmem : q ∈ ({p} : Shape) := by rw [eq]; simp
    exact hpq (Finset.mem_singleton.mp hmem).symm
  obtain ⟨x, hx, y, hy, hyNot, hxy⟩ := connected_cross ha (Finset.singleton_nonempty _) hsub hne
  have hx' : x = p := Finset.mem_singleton.mp hx
  have hy' : y = q := (Finset.mem_insert.mp hy).resolve_left (by simpa using hyNot) |> Finset.mem_singleton.mp
  subst x y
  have step : ∃ g : Turn, move g p (1, 0) = q := by
    rcases hxy with ⟨h₁, h₂ | h₂⟩ | ⟨h₁, h₂ | h₂⟩
    · exact ⟨(true, false, false), Prod.ext (by simp [move, rotate, sign, h₁])
        (by simp [move, rotate, sign, h₂])⟩
    · exact ⟨(true, false, true), Prod.ext (by simp [move, rotate, sign, h₁])
        (by simp [move, rotate, sign]; omega)⟩
    · exact ⟨(false, false, false), Prod.ext (by simp [move, rotate, sign, h₂])
        (by simp [move, rotate, sign, h₁])⟩
    · exact ⟨(false, true, false), Prod.ext (by simp [move, rotate, sign]; omega)
        (by simp [move, rotate, sign, h₁])⟩
  obtain ⟨g, hg⟩ := step
  have hzero : move g p (0, 0) = p := by
    obtain ⟨s, x, y⟩ := g
    cases s <;> simp [move, rotate, sign]
  exact (congruent_iff_move _ _).mpr ⟨g, p, by simp [domino, hzero, hg]⟩

lemma classify_factor {a s : Shape} (hp : primeShape a) (ht : tiles a s) (hn : s.card = 14) :
    a.card = 2 ∨ a.card = 7 ∨ a.card = 14 := by
  have hd := tile_card ht
  rw [hn] at hd
  have hm := Nat.mem_divisors.mpr ⟨hd, by decide⟩
  have he : (14 : ℕ).divisors = {1, 2, 7, 14} := by decide +kernel
  rw [he] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  have ha := hp.2.1
  omega

end PolyominoBound

namespace PolyominoBound

structure GrowthStep where
  cell : Cell
  turn : Turn
  offset : Cell
  target : ℕ

structure GrowthEntry where
  shape : List Cell
  steps : List GrowthStep

def growthEntryCheck (targets : List (List Cell)) (entry : GrowthEntry) : Bool :=
  (entry.shape.all fun p => (neighbors p).all fun q =>
    entry.shape.contains q || entry.steps.any (fun st => st.cell == q)) &&
  (entry.steps.all fun st => match targets[st.target]? with
    | none => false
    | some target => decide (target.toFinset =
        ((st.cell :: entry.shape).map (move st.turn st.offset)).toFinset))

def GrowthCovers (initial targets : List (List Cell)) : Prop :=
  ∀ a ∈ initial, ∀ p ∈ a, ∀ q, adjacent p q → q ∉ a →
    ∃ b ∈ targets, congruent (insert q a.toFinset) b.toFinset

lemma growthCheck_sound {initial : List GrowthEntry} {targets : List (List Cell)}
    (check : initial.all (growthEntryCheck targets) = true) :
    GrowthCovers (initial.map GrowthEntry.shape) targets := by
  intro a ha p hp q he hn
  obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp ha
  have test := Bool.and_eq_true_iff.mp (List.all_eq_true.mp check entry hentry)
  have testq := List.all_eq_true.mp (List.all_eq_true.mp test.1 p hp) q ((neighbors_iff _ _).mpr he)
  have hstep := (Bool.or_eq_true_iff.mp testq).resolve_left (fun h => hn (List.contains_iff_mem.mp h))
  obtain ⟨st, hst, heq⟩ := List.any_eq_true.mp hstep
  have hcell : st.cell = q := beq_iff_eq.mp heq
  have htarget := List.all_eq_true.mp test.2 st hst
  split at htarget
  · contradiction
  · rename_i b hb
    refine ⟨b, List.mem_of_getElem? hb, (congruent_iff_move _ _).mpr ⟨st.turn, st.offset, ?_⟩⟩
    have htar : b.toFinset = ((q :: entry.shape).map (move st.turn st.offset)).toFinset := by
      rw [← hcell]
      exact of_decide_eq_true htarget
    rw [htar]
    ext v
    simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, Finset.mem_image]
    simp [List.mem_map, eq_comm]

def PartialCover (s : Shape) (rows : List (List Cell)) (size : ℕ) : Prop :=
  ∃ a ⊆ s, a.card = size ∧ ∃ b ∈ rows, congruent a b.toFinset

lemma grow_partial {s : Shape} {initial targets : List (List Cell)} {size : ℕ}
    (hs : polyomino s) (hpos : 0 < size) (hlt : size < s.card)
    (cover : GrowthCovers initial targets) (prior : PartialCover s initial size) :
    PartialCover s targets (size + 1) := by
  obtain ⟨a, hsub, hcard, b, hb, hc⟩ := prior
  have ha : a.Nonempty := Finset.card_pos.mp (hcard.symm ▸ hpos)
  have hne : a ≠ s := by intro e; rw [e] at hcard; omega
  obtain ⟨p, hp, q, hq, hn, he⟩ := connected_cross hs ha hsub hne
  obtain ⟨g, o, hb'⟩ := (congruent_iff_move _ _).mp hc
  have hp' : move g o p ∈ b := by
    apply List.mem_toFinset.mp
    rw [hb']
    exact Finset.mem_image_of_mem _ hp
  have hq' : move g o q ∉ b := by
    intro h
    have hi := List.mem_toFinset.mpr h
    rw [hb'] at hi
    obtain ⟨r, hr, her⟩ := Finset.mem_image.mp hi
    exact hn (move_injective g o her ▸ hr)
  obtain ⟨c, hc, h⟩ := cover b hb (move g o p) hp' (move g o q) ((move_adjacent _ _ _ _).mpr he) hq'
  have hm : congruent (insert q a) (insert (move g o q) b.toFinset) := by
    refine (congruent_iff_move _ _).mpr ⟨g, o, ?_⟩
    rw [Finset.image_insert, hb']
  refine ⟨insert q a, Finset.insert_subset hq hsub, ?_, c, hc, congruent_trans hm h⟩
  rw [Finset.card_insert_of_notMem hn, hcard]

lemma partial_singleton {s : Shape} (hs : polyomino s) : PartialCover s [[(0, 0)]] 1 := by
  obtain ⟨p, hp⟩ := hs.1
  refine ⟨{p}, Finset.singleton_subset_iff.mpr hp, by simp, [(0, 0)], by simp, ?_⟩
  refine congruent_symm ((congruent_iff_move _ _).mpr ⟨(false, false, false), p, ?_⟩)
  simp [move, rotate, sign]

lemma finish_partial {s : Shape} {rows : List (List Cell)} {k : ℕ}
    (hc : s.card = k) (h : PartialCover s rows k) :
    ∃ a ∈ rows, congruent s a.toFinset := by
  obtain ⟨u, hsub, hsize, a, ha, hcon⟩ := h
  have he : u = s := Finset.eq_of_subset_of_card_le hsub ((hc.trans hsize.symm).le)
  exact ⟨a, ha, he ▸ hcon⟩

end PolyominoBound

namespace PolyominoBound

private lemma advance_first (old : List ℕ) (m : ℕ) :
    ((advanceCounts old m)[0]?.getD 0) = (old[0]?.getD 0 ||| m) := by
  cases old <;> rfl

private lemma advance_next (old : List ℕ) (m i : ℕ) (hi : i + 1 < old.length) :
    ((advanceCounts old m)[i + 1]?.getD 0) =
      (old[i + 1]?.getD 0 ||| (old[i]?.getD 0 &&& m)) := by
  have hj : i < old.length := by omega
  rw [advanceCounts, List.getElem?_cons_succ, List.getElem?_zipWith, List.getElem?_tail]
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
  rfl

private lemma tally_length (masks : List ℕ) : (tally masks).length = 10 := by
  induction masks with
  | nil => rfl
  | cons m ms ih => simp [tally, advanceCounts, ih]

lemma tally_sound (masks : List ℕ) (k i : ℕ) (hi : i < 10) :
    ((tally masks)[i]?.getD 0).testBit k = true ↔ i + 1 ≤ masks.countP (·.testBit k) := by
  induction masks generalizing i with
  | nil =>
    rw [tally, List.getElem?_replicate_of_lt hi]
    simp
  | cons m ms ih =>
    cases i with
    | zero =>
      rw [tally, advance_first, Nat.testBit_or, Bool.or_eq_true_iff, ih 0 (by decide)]
      cases hm : m.testBit k <;> simp [hm]
    | succ i =>
      have hj : i < 10 := by omega
      have hs : i + 1 < (tally ms).length := by simpa only [tally_length] using hi
      rw [tally, advance_next _ _ _ hs, Nat.testBit_or, Bool.or_eq_true_iff,
        Nat.testBit_and, Bool.and_eq_true_iff, ih (i+1) hi, ih i hj]
      cases hm : m.testBit k
      · simp [hm]
      · simp [hm]
        omega

lemma tenthMask_sound {masks : List ℕ} (checked : tenthMask masks = 0) (k : ℕ) :
    masks.countP (·.testBit k) ≤ 9 := by
  have he : ¬ 10 ≤ masks.countP (·.testBit k) := by
    intro h
    have hh := (tally_sound masks k 9 (by decide)).mpr h
    change (tenthMask masks).testBit k = true at hh
    simp [checked] at hh
  omega

structure FactorEntry where
  shape : List Cell
  weight : ℕ
  mask : ℕ
  deriving DecidableEq

def factorEntryCheck (e : FactorEntry) : Bool :=
  decide e.shape.Nodup && factorCheck e.shape e.weight e.mask

lemma bound_seven {s : Shape} {factors : Finset Shape} {d : List FactorEntry}
    (hs : polyomino s) (hsize : s.card = 14)
    (hparts : ∀ t ∈ factors, primeShape t ∧ tiles t s)
    (hdist : ∀ p ∈ factors, ∀ q ∈ factors, congruent p q → p = q)
    (hcover : ∀ t : Shape, polyomino t → t.card = 7 → ∃ a ∈ d.map FactorEntry.shape,
      congruent t a.toFinset)
    (hchecked : d.all factorEntryCheck = true)
    (hcount : tenthMask (d.map FactorEntry.mask) = 0) :
    (factors.filter (fun t => t.card = 7)).card ≤ 9 := by
  classical
  let eligible := d.filter fun r => r.mask.testBit (signature s)
  have hex (t : Shape) (ht : t ∈ factors.filter fun p => p.card = 7) :
      ∃ e ∈ eligible.toFinset, congruent t e.shape.toFinset := by
    obtain ⟨hmem, hcard⟩ := Finset.mem_filter.mp ht
    obtain ⟨hprime, htiled⟩ := hparts t hmem
    obtain ⟨u, hu, hcongr⟩ := hcover t hprime.1 hcard
    obtain ⟨entry, he, rfl⟩ := List.mem_map.mp hu
    have hc := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hchecked entry he)
    have hb := two_part_signature hs hsize hcard htiled hcongr (of_decide_eq_true hc.1) hc.2
    exact ⟨entry, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨he, hb⟩), hcongr⟩
  let indices := factors.filter fun p => p.card = 7
  have hcount' : eligible.length ≤ 9 := by
    have hc := tenthMask_sound hcount (signature s)
    rw [List.countP_map, List.countP_eq_length_filter] at hc
    exact hc
  suffices indices.card ≤ eligible.toFinset.card by
    exact le_trans this (le_trans (List.toFinset_card_le eligible) hcount')
  choose pick hmem hcongr using hex
  let g (a : Shape) := if h : a ∈ indices then pick a h else ⟨[], 0, 0⟩
  refine Finset.card_le_card_of_injOn g ?_ ?_
  · intro a ha
    change a ∈ indices at ha
    change g a ∈ eligible.toFinset
    simpa only [g, dif_pos ha] using hmem a ha
  · intro a ha b hb he
    change a ∈ indices at ha
    change b ∈ indices at hb
    have e : pick a ha = pick b hb := by simpa only [g, dif_pos ha, dif_pos hb] using he
    apply hdist a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
    exact congruent_trans (hcongr a ha) (congruent_symm (e.symm ▸ hcongr b hb))

lemma final_bound {s : Shape} {factors : Finset Shape} (hsize : s.card = 14)
    (hparts : ∀ t ∈ factors, primeShape t ∧ tiles t s)
    (hdist : ∀ p ∈ factors, ∀ q ∈ factors, congruent p q → p = q)
    (hseven : (factors.filter (fun t => t.card = 7)).card ≤ 9) : factors.card ≤ 10 := by
  by_cases full : ∃ t ∈ factors, t.card = 14
  · obtain ⟨t, ht, ht14⟩ := full
    have hpri : primeShape t := (hparts t ht).1
    have hts : congruent t s := full_factor (hparts t ht).2 (ht14.trans hsize.symm) (by omega)
    obtain ⟨g, o, he⟩ := (congruent_iff_move s t).mp (congruent_symm hts)
    have hsub : factors ⊆ {t} := by
      intro u hu
      obtain ⟨hprime, htiling⟩ := hparts u hu
      have hut : tiles u t := he.symm ▸ tiles_image htiling g o
      have hcu : u.card = t.card := hpri.2.2 u hprime.1 hprime.2.1 hut
      have hus := full_factor htiling (hcu.trans (ht14.trans hsize.symm)) (by omega)
      exact Finset.mem_singleton.mpr (hdist u hu t ht (congruent_trans hus (congruent_symm hts)))
    exact le_trans (Finset.card_le_card hsub) (by simp)
  · let twos := factors.filter fun t => t.card = 2
    let sevens := factors.filter fun t => t.card = 7
    have htwo : twos.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p hp q hq
      obtain ⟨hp', hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨hq', hq2⟩ := Finset.mem_filter.mp hq
      apply hdist p hp' q hq'
      exact congruent_trans (congruent_symm (two_cell_shape (hparts p hp').1.1 hp2))
        (two_cell_shape (hparts q hq').1.1 hq2)
    have he : factors = twos ∪ sevens := by
      ext t
      constructor
      · intro ht
        obtain ⟨hprime, htiling⟩ := hparts t ht
        rcases classify_factor hprime htiling hsize with h | h | h
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨ht, h⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨ht, h⟩))
        · exact (full ⟨t, ht, h⟩).elim
      · intro h
        exact (Finset.mem_union.mp h).elim (fun h => (Finset.mem_filter.mp h).1)
          (fun h => (Finset.mem_filter.mp h).1)
    have hl : factors.card ≤ twos.card + sevens.card := by
      nth_rw 1 [he]
      exact Finset.card_union_le _ _
    change sevens.card ≤ 9 at hseven
    omega

theorem bound_with_census {d : List FactorEntry}
    (hcover : ∀ t : Shape, polyomino t → t.card = 7 → ∃ a ∈ d.map FactorEntry.shape,
      congruent t a.toFinset)
    (hcheck : d.all factorEntryCheck = true) (hcount : tenthMask (d.map FactorEntry.mask) = 0) :
    ∀ j, realizes 14 j → j ≤ 10 := by
  intro j h
  obtain ⟨s, f, hs, hs14, hf, hparts, hdist⟩ := h
  rw [← hf]
  exact final_bound hs14 hparts hdist (bound_seven hs hs14 hparts hdist hcover hcheck hcount)

end PolyominoBound

namespace PolyominoBound

private def row0 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6)], 128169, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check0 : PLift (factorEntryCheck row0 = true) := ⟨by decide +kernel⟩

private def row1 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0)], 117445, 0x1000000000000000800000000200040000000000000000000000000000000000000000000000000000000000000000000408000001000000000400000000000400000000000000000000080000000000000000000010000000000000000000800000000000000000000000000000000000000020000000000000000000000000000000000000000000000000001000000000000008100000000000000000200000000000000000000000000804000000200000000000000000000000000400000000000000100000000000000000000000000002000000000000000100000000000000000000002000008000000000000000000000000000000000000004008000000000010000000000000000000000000000000000000000040000000200000000000000000000000000040000000000000008000100000000000001000000040002000000000000800000000000000008000a040000000000000000000000000000000000000000080000000000000004000000000000000000000000000000000000800000000000400020100000000000004000000100000c00080000000000000000000480000000000000410000000000000000000000000000000000800000000000800000000000000000800000000000000000000000020000000000000000000000000000100000000000200000000000000000000000000000000000000000000000000000000000400000000000080000000000200000000a0000200000000000000000000000000000040000000000800000000000000000000000000000000000000000000000000000000000040000020000400000000000000000000000000000000100000000000000008000000000008000010000000000000200000040000000000000000000000000000000000002000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000101000000000000000000000000000000000000000000000000000000000000000010000000000000400000001000000000200000000000000000002080000000000000000000004000000000000000000100000000010000000000000000020080004000000000000000000400000000000000000000000000000000000000000001000000000001000000000000004000000000000000000000000000000000000000000080040000000000400000000000000000000000000000100000000000008000000000000004000000000000000000000000000000000000000000004000100000000000204000000020000000000004000000000000000000000000000000400800000010000000000000000000010000000000001000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check1 : PLift (factorEntryCheck row1 = true) := ⟨by decide +kernel⟩

private def row2 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 1)], 111929, 0x8000000000000000000200000000008000000000000200000000000000000000000000000000000000000020000000000020000000000008100000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000400000100100000000220000000000400000000100000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000002400000000300000040000000000000008000000000000000000000000000000000000000000000000000000400030020100000000000008000000000000001000000800000002000004000400000400000000000000000000000000000000000000000000000000000000000000010000004000000000000000000000000000004000000000000000000000000000000020000400080000800000000000000000000000000004400010000000800000000000000000000000400000000000000000012000000000000004000000000000000000000000000000000000000000000000000000200000000800400000000000000000008000000000000000000200000000000000000040000000000004000000000004000000000000000000000000000000000000004100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000800000000000020000400000000000000000000002000010000000004004000020000000002000000000000000000000000000000000000000000000010000000000000080000000020000000000000008000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000040000000000001000000000000000000000000000000000000100000000000000000004000000000000000000000000000040000000000000000000000000800001040008000000000000201000000000000000000000080000000000000000000100000000001000000008000000000000000000000000000000000000000000000000080000000000000000080000000000000400000000000000000040040000000000000000000000000000000000000000000000000000000000000002040000000000010000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000002000000000000000400000000000000000000000000000000000000000000000000000200100000100000000000000010000000000000100000000000000000000000000000000000000000010000000200000000000000000000010000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check2 : PLift (factorEntryCheck row2 = true) := ⟨by decide +kernel⟩

private def row3 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2)], 107957, 0x10002000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000010000000400000000000040008000080000000000000000000c00000004000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000002001000000000000000000000000000100000000000000000000800000000000000000000000008000000000000000002000000000000004000000020000000000000000000000800000010000000000000000000000000000100000000000000000000000000000000000000000000000000400000000000000000000000080000000000000000000200000000000000010000000000000200000000000000000000000000000002000000000010000000080000000000000044004000000000000002000000000000000000000000000000000800000000008020000000000000000010000000000000000080022000004000000001000000000000000000000000008000000000000000000000000000000000000000000000000010000010000000000000000000000002000000004000000000000000000000004000000000080000000000000080000004008000004100000000100000000000000000000000000000000000000000004000200000000000100000000010000000000001000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000002000000000400008400000000000000000000000000000000000800000000000000000000000000000000000000000000000080000008000000800000000000000000080000000000000000000000000000000000000000000000000000880000000000000000000000000000000000000000000000000000000000800500000000000001000010000000000000000080000000000000000000000000000000000000000000000000000000000000000000014000000000000000000000000000000000000000001000000000000000000002000000000000000000000000200000000000000000000800000000000000000000000400000001000000000000000000000000000000000000000000000000001000002000000002000000000008000000010000000000000000000000000000000000000000000400002000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000002020000000000000000000000000000000020000000000000000040000000000200000040000000000800000000000000000020000000210000400200400000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check3 : PLift (factorEntryCheck row3 = true) := ⟨by decide +kernel⟩

private def row4 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 1)], 104509, 0x10000000000000000000000000080000000000000001000000000000200000000000000000004000040000000000800000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000008000000000000000040000000000000000000000400000000000000002000000080000000000020200000000100000000000002000000000040000000000000000800000000000000004000000000100000000000000000000000010000000200000000000000000000000000000000000000000000000000000000000400040000000000000000000000000000000000100000000000000000000000000000000000000000000000800800a000000000000000000000000000000000000000000000000000000000000020000800000000010000000000000020000000000000000000000000000000000000000020000000000001000000004000000000008000000000000000000000008000000000000000200000000000000000000000000020000000000000000000000000000000000000000000000080000000000000000080000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000080000000000000000000000000040000000000000000000000100000000000000000000000000000000000008000000000000100200000000000000a000001000000000000000040000000000400400000000000000000000000000000100000400000000000000000000000020000000000000000000000200000000000000000000000000000000000002000000000000000000000000000000000000008400200000000000000000000000400000000000000020000000000000000000000000000008000000000000000000000000000040000000000000000004000000000080000a0000000000000000000000000800000000000000020000000000000000000000000000000200002000200000000000000000000000000000000000000000000100000000000000000000000000000000000100000000200000000000000000000000000000000000000000000000000001000000000002000000000000000000000000080000000000000000000000000040000000000000000000000000800000080000000400008000000000010000000000000000000000000010000001000100000000000000000000800000000000000010000010001000000000000000000000000000000000000000000000000000000000800000000000000000400400000000000000000004000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check4 : PLift (factorEntryCheck row4 = true) := ⟨by decide +kernel⟩

private def row5 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 2)], 95219, 0x8000000008000000000000000000200000020000000000000000000000000000000080000040000000000000000404000000000000000000000000200000000000002000000200000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000004000000000000400000000000000004100000020000000000000000000000000000000000002000000000000000000000000000000000000020000000400000000000000000000000000000000000010000000000000000200000000000000000100000000000000000000000000000000000000000000000000000000000000000000000004000000100000000000000000000000000000000000000000008000008000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000002000000000010000000000000000000200000000800000000000000000000000000000000000000000000100000000000800000002000000000200008004000000000000000000000000010000000000000000001004001010000000000000000040000200000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000400000000000000000000000000000000000000000000000000040000000000000000000000000010000000000000000000000000000000008000000000000000000000000000000000001000000000000100000004000000000000000004000000000000000000000030000000000020000000000000000000000000000000000000000004000000000000000000000000000000000002000000000000000002000000000001000000000000000000000000000000000000800000000000000001000000000000000000000000000000000000000000010000000001000000000001000000020000000000000000020000040040000800000000a0000000000000000000000400000a0000000000000880000001000000000000000000000000000000000000000040000000000000000000000000000000200000000000000200000000020000000000000020000402800000800000000000000000000000000000000000000000000000000000000000080000000000000080000000000000000000000000000000000000020000000000000000000000008000000000000000000000000080000400000000000000000000000000000008008000000001000000000000000000020000000000000000000200000000000000000000000000000000000000000000000000000000000001000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check5 : PLift (factorEntryCheck row5 = true) := ⟨by decide +kernel⟩

private def row6 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 3)], 104795, 0x22001000000000000000000000000000000000000400000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000008000000000000000000000000000200000000000000000000000000200000000000000000000000000400000008200000000000000000000000000000000000010010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020004000000000000000000000000000100000000000000000000000000000011000000000000000000000000000000000400000000000000001000000000000000000102000000000000000030000000000040000000040000000000000000000002000000000000000000000000002000000000000000010000004000080200000040000000000000000000000000000000800040000000100000000000000000000000000000000000000000000400000000000000002000000000028400000000000000000000000008000000000000000000000000000000000000000000040000000000000000000004000000000040000000000000001000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000100200000000000000000000000000000000000000000000000100000040000000002001000000000000002000000000000000000400000000001000000000000000000000000000000000000000000000000000000000000000000080000000000000000004000001000010000000000008040010000040000000000000001000400000000000000000000000000000000000004000000000000000000000001000010001000000000000000000010040000000000000008000000000000001000001000000000040000000000000000000000000000000000000008000000000000000000000000000000080000800000000000000000000000000000000001000200000000000000000000000000000000000000000000000000000008000000000000008000000000010004000000002200000000000000000200000000000004000000008000000000000000000000000000200000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000800020000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check6 : PLift (factorEntryCheck row6 = true) := ⟨by decide +kernel⟩

private def row7 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 4)], 113575, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000008000000000000000000000000000000004000000000000000000000004000000020000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000020400000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000800000000000000000008000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000040000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000080000000000000000000000000000000000000800000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000002800000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check7 : PLift (factorEntryCheck row7 = true) := ⟨by decide +kernel⟩

private def row8 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (2, 0)], 113333, 0x80100000000000400000080000000000000000001010000000000000000040000000000000000008000000000000000000000000000000000000000000000000004000000000080000010000000000000000000000000000000100000000000000000000000000000000000000000040000000000000000000000000000801100000000000000000080008000000000080000000000000000000000000000000000000080000000000000000008000000000000000000000000100000400000000010010000000000000100000000100000002000000000000000000000000100010000000000002000000000000000000000000100000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000021000040408000000000002000400000000020000000800000000200000000000000000004000000000000000200000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000100000000000202000000800080000000020000000000000000000000000000000000000000000000100000040000000002010000000000000000000200000000000000000008000000100000000000000000000000000000001000000000000000000000400000000000020000000000000000000000000000000008000001000000400800000000080000000000000000002000800000000000000000000000000000000000000000000400000000000100000000000000002000001000002000000000a000000000080200000000000000000000000000080000000000000000000000000000002000004000000010000000000400000000000000000000000000020000100080000000800000000000000000000000000010000000200004020000000000000000800000000400000000002000000000010000000080000000000000000080000000000000000000000000000000000000000000000100800000000000000000000000000000000000000000000000000000000000000800000000000000000000a04000000000000000000000000000000000000000000001000000000000000000000000000000000100000c0080000000000000000000000000000000000000000000000000000000000000000800000000400040000000000000000000000000000000000000000008000000000000000000100000000000000000000000000000400000000000000000000000000000000200000000000000000000000000000000000000000000000000000100000000000000000000000000400000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check8 : PLift (factorEntryCheck row8 = true) := ⟨by decide +kernel⟩

private def row9 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 2)], 96247, 0x10000000000000000004000000000000000000000000000000000000000000000100400000400000000000000000000400000000000000000200000040000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080001000000000000000000000000000000001000000000000000100000000000000000000000000000000000000080000000000000000010000000000000000000000000004000000000000040002000000000000000000000000100000000000004000000000000000000018008000000000000000008000000000000000000000000000000000000000800000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000040001000000000000000100000000000000002000000008000000000000000080000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000010000000010000000000000000000000000000080000000000080000000000000000100000010000000000a000000000000000400000000000000010000000000000000000000000000004000000000000000000000000020000000000000000000000000080000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000002000000000000000000000021000000020000000000000000000000000000000000000000000080000000000000040000000000000000002000000000080000000000000000040000000000000000000000001000000000000000000000000000000010100000000000000000000000000800000000000000400008000008000000000000080000000100000000000000000000000008000000000000000400000000000000000000000000000000000100000000000000000000000000000000000000000000000000002000000000000000000000000000100000080000000000000000000000a00000000000000000000000120000000000000000000000000000000000000000000000020000000800000000000002000000000000000000000000000000000002000000020000000000000000000000040000000000000200000000000100000000800000000000000000000000000000000000010000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000020000020000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check9 : PLift (factorEntryCheck row9 = true) := ⟨by decide +kernel⟩

private def row10 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 3)], 96721, 0x40000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000080010000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000800000000020000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000001000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000040008000000000000000000000200000000000000000000000000000000000000000022000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check10 : PLift (factorEntryCheck row10 = true) := ⟨by decide +kernel⟩

private def row11 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (2, 1)], 110053, 0x400000000040000020000000000000000000000004000000000000000000000000000000000000000000000008000000000001000000008000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000800400000000008000010000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000004000000000000080000008000000000000050000000040000080000000000000000000000000000000000000000000200000000000000000000000400100000000000000000000000000000800008000000000000000000001000000000000000000000000000000000000000000000000000000000020000000020000000000000000000000000000000000000000000400000010000000000008000000000000000000000000000000401800004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000400000000000800000000000000000000000000000000002800000010000000000000000000000000000000800000100000000000000000040000010000000000000000000000200000000000000000000000004000000000000080000000100000080020000000000000000000000000000000000200000000000000000000000000000000000008000000000000010000040000000000000020020100000004000000000000000024004000000000002080000000000c0000000000000000000000000002000000000000040000000040000000000000000008000000000000000000020000000000000000000000008000000000040020001020080400800000000000000000000000000000000000010000000000001000000000000000000020000000000100000000000000000000000000000000000000000004000000000000000000800000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000010000000020000000000200000000000000000000000000000000000000000000000000000000008000000000400000000000000000000200008004000002000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000800001000010000000000800080000000000000000000000040000000000000000000000000008000000000000000000000000000000008000000000010100⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check11 : PLift (factorEntryCheck row11 = true) := ⟨by decide +kernel⟩

private def row12 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (2, 2)], 97469, 0x40000000000000400000000000000000001000000000000020000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000080000000000000000000000000000000000000000000000000400000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000210000000000000000200000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000800000000001000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000008000000008200000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000010000000000000000000000100000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check12 : PLift (factorEntryCheck row12 = true) := ⟨by decide +kernel⟩

private def row13 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 4), (1, 5)], 111071, 0x4000400000000000000000000000000000000000000100000000000000000000000000000000000000000200000000000100000000000002000000000000000000000000000000000000004000002000000000000000001000000004000000002000040000000000000000000000000000000000000800000000400000000020000000000000010008000000000000400000000000000000000000000000000000400000000000000000000000000000000000800000000000000000000000000000000000000200000000000002001000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000020000000000002000000000800000000000000000010000800004000000000000000000000000000000000800000000000000000000000000000001000000000000000000000800000000000000000000000000000020000000000000000000400000000000000000000100000000400000000000000000000000000100000000000000001040001000000000000000000000000000000000000400000000000000000000000000000000000000041000000000000000000000000000000000000000000000000000040000000000000000000000200000000000000000000000000000000000000000000000000000000000000000048010000000000000000000000000000000000000000000000000010002000000000021000200000000000000000000080000010000000100000040002000000000000001040000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000106000000000000000000000200000008000000100000000400000000000000000880000060000000400008000000000000000000000000008000000000000000000000000000000040000000000000000000000000000004000800000000000000000000000000000000000001000000000000000000000000000000000100000002000000000001400000000000000000040002000000000020000000000004000000000010000020000000000000000000000000000000000000000002000000200000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000004000000020000000000000010000000000010000000800000000000000000000000000001040000000004000000000000000000000000000000000100004000000000000000000000000000080000001000100040080000004⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check13 : PLift (factorEntryCheck row13 = true) := ⟨by decide +kernel⟩

private def row14 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2)], 87941, 0x10000000000000000000040000000000000000040010000400010000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000100000000000000000000000000100000000000000000000000000000000000000000000040000000400000000000000000000000000000000002000100008600000000000000001000000000040000000040000000000000000000000000000000000000000000000000000001000000000000000020000000000000000000002000000000000000000000000002000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000200020000008000000000000400000000400000000000000000000000000000000000010001000000000000002200010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000200080100000000000000000000000000000200000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000008000002010000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000002000000002000000000000000000000000000100000000000000000000000000400000000000004000240000000000000000100000000000000000200000000000000000000000000000000000100000000001000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000020080000000000000001000000000000000000000000000000400000010000000000000000000000000000000000000000000000000080080000000000000000000000000000000000000000002000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000200000010000000000000000000010000000000000000080000000000000000000000000000000000800000000000000000000000000000000000002000008000000000000000000000000000040000000000000200000000000000000000000000000002000000000000000000000000010000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check14 : PLift (factorEntryCheck row14 = true) := ⟨by decide +kernel⟩

private def row15 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 3)], 92517, 0x400000010000000000000020000000000000000000000000000000000000000000000000400000000000000002000000000000000000000000000000000000000000000000000000000000000080000000000000010000000200000000000000000000008000004000000000000000000000000000000000000000000000000000000000000000000000000000000804500000000000000010000200000000000000000000000000000000000000000000000204000000000000104000000000000000000000004000000000001000000000000400000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000240000000000040000400008000000000000000000000000000000000000000000000000000080100000004000000000000000001000000000000000000000000800000080000000000000000000000000000000000000000000000200000000000000000002000000000000000000000002000200000200000000000000000000000000000000000010000000000000000000000000000000000000080000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000a0000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000004000000000000010000000000000000000000800000800000000000000041000000000000010000000000000000020000000000000400000000000000020000000000000000000000000000000020000001000000000010000000000000000000200000000000800000000400000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000020010000000000000000000000000000020000000000000000040000000008000000000000000000000000000000000000000000000000040000000020004000002000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000400000000004000000000000000000000000080000000000400000000000000000000000000000000100000000000000000000000000000000000000000000000000000010000000000000000000000001000000000000000000000000000000000000000000050000008000000000000000000001000000000000000000100000000000000000001000040000000000000020000000000000000000000000000000000008000000000000000000000000000000100000000000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check15 : PLift (factorEntryCheck row15 = true) := ⟨by decide +kernel⟩

private def row16 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (2, 0)], 103821, 0x800000000800000000020000000080000000000000000000000000000000000080002000000000008000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000040000000400004000010000000400000000000040000000000000001020000040001040080000000000000000000000000000002000000000000000000000000000000080400000000000000000000040000000000000000000000000000000000000000000000008000000001000000000080000002002000000000000000000000100000000000000000000000000000400000000000000200000000040000020000000000000000002000000020000000000000000080000000000000000000004000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000010040000000000000000000000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000100000400000000000000000000000000000000000000000040000000000000000000000000000400000000000000200000010000008000000000000400000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000008000000000000000000000002000000000000000000000000000000000000000000000000000000000000000440000000000000000000000000000000000000000000000000000000080000000000000000000000000000001000200000000000000000000000000002000000800000020000000000000000004000000000000000000000008010000200000000000000000000000000000000000000000000000000008000000000000000000000000000800000000020000100000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000002040000000000000010400000080000000000000000000000000000000000000040008000000000000000000000001000000000000000000000000000000000000000000000004000000000000000000000000000000000001088000000000000000000000000008000000000000000000000000000000000000002000000000000000000000000000000000000400000000000040000000000000000000000000000000000000000000000000000000082000000000008000000000000000000000000000000000000000000000000000000004000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check16 : PLift (factorEntryCheck row16 = true) := ⟨by decide +kernel⟩

private def row17 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (2, 1)], 90271, 0x400000020000000000000000000000000000000000000000000000000000000000000000400000080000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000010000000000000000000000000000000200000000000000000000000000000000000000000000000000010000000000000000000000000000000000000080002000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000040080000000000000000000000000000000000000020000000000000000440000001000000010000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000040040080000004100200000000004200000000000000000000000000000000000000000000000000000000001000000000000000000000000210000001000000000000000000000000000000000040000400000000000000000000000000000000000080000200000000000020000000000010000000800000000000000000000000000000000000000002020000000000000000200000000000000000000000000000000000000000000080000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000400000000000800000004040000000010000000000000000000000000000000100000000200000000000000000000000000000000000000000000000000000000000000000000000000000001000200000000000000000000000000000000000000000000000000000000400020000000002000200000000000000000000010000080000000000000004001000000200000000000000000000000000000000000000000000000000420000000080000000000000000000000000000000000000000000000000000000000000000001200000000002000000000000000000000000000000000000000000000000004000000000000000000000000080000000000000000000000200000000000000000000000000000000000200000000000000000000000008000000000100000000000000000000040000000000000004000000000000000000000000000000000000000004000000080000080004000000000400000000004000000000000000000000000000000000000000000000000000000004000000000000000001000000000000000000008000000000000000000010000600000010000000000000000000000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check17 : PLift (factorEntryCheck row17 = true) := ⟨by decide +kernel⟩

private def row18 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (2, 0)], 98821, 0x10000000000000000000000000000000100000000000000000000000000000000010000000100080000000000000000000000800000000000000000000010000000000000000000000000000000000800000000000010000000000000000000000000000000000020000000000000000000000000000000000000010000100000000000000080000080000100000000000000000000000000000000020000000000000000000000000008000000000000000000000000000040000000000001000000000000000000000000800000000000000000000000000000000000004000000000400000000002000000000000000000000000000000000000000000200000000000000000000000100400000000000000000000000000000000000000000000000000000000000008000000000080000000000000000000000000000000000000000000000000800000000000000000000000001000000000000000000000000000000000800000000002000000000000000010000000000000000000000000000000000000000000400000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000040000000000000000000000000000000000004000000000000100000010000000000000000008000000000200002000000000000000000000000000008000002009000802000000000000000000000000000000000000800001000000000000000000004000000000000000000000000010000000040000000000000004004000000000000000000000000000000000000000000000000000000000000000000000000000000002000000002000000004000000000000000000000000000000000000000000000001000000000000000000000000000001000000000000000800000000000000200000000000000000000048000000000000000008000000000004000000000080000000000000000000008000002000000000000000000000000000000000000000000000000000000000000008000000000400000000000000000000000400000000800000000000000000000000000080000000000004000000000000000000000000000000080000000000000200000000300000000000204041000000000000000000000000000000000000000000001000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000010000400000000000400000000000000600000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000400080000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check18 : PLift (factorEntryCheck row18 = true) := ⟨by decide +kernel⟩

private def row19 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (2, 2)], 85271, 0x800000000000000000000000000000000000000040000000000000000040000000000000000000000000000000000000010000000000000000000000000000000000000000000000008000000000002080000000000000000000000000000000000000000000400000000000100010000000000000000000000000000000200000000000000080000000000000000100000000000000000000000000000000000000000001080000000000000000000000000000000000000000000000000000000000000000000000800000000000200000000000000000000000000000000000402000000000000000000000000020000000000000000800000400000000000000000000010000000800000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000010000008100000000000200000000000000020000000000000000000000000020000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000200000000000000000000000000100000000000000000000000000000000000000000000000002000000000000800008000000000000001000000000000000200000000000000000008000000000000000000000000000000400000400000000000000000000000000000000000000000000402000000000000000000100000000000000000000200000000000010800000000000080000000000000000000000000000000008080000080000000000000100000000000000000000000000000000000000000100000000000000000001000000000000000000000000000000000000001000000000000000000000000000001000000000000000000040000000000000000000004000000000040000000000000000000400000000000000000000000000000000000100000000004000000000000000000100000000000000000000000000400000000000000100000000000000000000000000000000000000000000000000010000200000008802000000000000000000000000000000000000820000000000080000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000100000080000000000000000400000000000000000000000004000000000000000000000000000000000000000000000000200000080000000000001200000000000000000000000000000004000050000000000000000000000100000000001000000000000000200000000000000000000000000000000000000000000000000000400800000000000000000000000000000000000000000000000000000000000000000008000000000080004000010000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check19 : PLift (factorEntryCheck row19 = true) := ⟨by decide +kernel⟩

private def row20 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 3), (1, 4)], 107947, 0x4000000000000000040000000000000020100000000004000800400000000000000080000000000000000000000000000000000000000000088000000000000000010000000100000000000000000000000000000000000400000400000005400008000020000000010000000000000000000000000010000000040000000000000000000000000000000002000000000000000000400000000000000000000000000000000000000000000000000001000000000080000000000000400000000000010000000000000000040000000000000000000000008000000000000480004000000010100000000000000000000000000000000000010000000000002000000000000000008000000000040000000001000000000000000000000000000000000010000000000000020000080000040000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000004000000000000000000000000000100000000008000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000010000000000400000100000200000000000000000200000000000000080000000000000010000040000000000000000000000000000000004000000000000000100000000000000000000000000400000000000000040000000000000000000000000000000000000000000000000000000000020000001000000000001020000000000000000000000000000000000400120000000000000000000000000000000000000000000000000000000000800080000048000000000000000000000000000000000000000000000000000000000001000028000000000000000000000000000000400000000400000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000100000000000000000000000020000000000000000008000000001000000000000000000040000000000000000000000000000000000000020000000000000000400800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000002100000000000004000000000000000000800000000000000000000000000000000a000000000000080000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000880001000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check20 : PLift (factorEntryCheck row20 = true) := ⟨by decide +kernel⟩

private def row21 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 3), (2, 0)], 112687, 0x400000000000000000000000000000000000000000000080000002000000000000004000001100000000000000000000000000001000000000000000000000000040000800000000000000000000002000080000200000000000000000000000030000000000000004000000000000000000400000000000000000000000000000400000000000000000000000080001000000000000000200000000000002000000000200000000000000200000008000000000000010000000000000000000000000000000000000000000000000040000000000000000000080000001000000000000000000000008000000000000020000400000000000000000000000000000040000000000000080000000000000000000000000000000000040000001000000000000000000000000000000040000000000000000000000100100000008000000400001000000000000000000002000000000000000000000000000000000000000000008000000002200400000000010000000000010000000000000000000000000000000004000000000000000000000000000000000000000000000000100000000000000000000040000000000000000000000000000000000000000000400000000000000004000000004000000000000000000000000000000000000000040000000000000000000000000010000000000000000000000000000000000000000000000000000010080000000000000000000000000000020000000000000000000000000000400000020001000000000000000000000000000000000000000000000000002000000800000000000000000000000200020000080000002000000000000000000000000002000000028000000040000000000000000000000000000000000000000000000000000000000000000000800000000000004000000000010000000004000000000000000000000000000000000200000000000000800080000000000000002000000000400000000000000200000000000000000000800000008000000000000000000002020000000000000000000000008000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000040000010100000000000002000000000000000000000000400000000040000000000000020000000000100000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000400000008000000000000000100000000000000000000002000000000000400000000000000000800000008000000000000000000000000000008000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check21 : PLift (factorEntryCheck row21 = true) := ⟨by decide +kernel⟩

private def row22 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (2, 1)], 104077, 0x4000000000000000000000000000400000000000000020200010100000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000020020000000000000000000000000000000000001001000000000000000000000000400000000000000000000000000000000000000000000000004000000000000000000000000000000024000000000000000008000000000000002800000000000000000000080000000000000000000400000000000010100000000040000000008000000000000000000100010100200008020000000000200000000020000808000000000000000000000000000000200000000000000000000000080000000800000000000000000000000000000000000001000000000008000002000000000020000000000000000000000000000000000020000000000000000000000000100040000000004002000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000010000000000000000200000040000240000020000000000000000000000000000000000000000040000000000000000000000000000000000004000000000000000000000000100100000000000000020000000000100000004000000000200000000000000000000020004000000000000000000000000008000000000000000000440000000000000008000000010000080000001000080000000000000000000000004000000000000000000000000000000008000000000000000000001000000004100000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000004000000000000000000080000000004000000000000000000080002000000000000000000000000000000000000000001000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000200000000000000000000000000000000000000000100000400000000000000020000000000000000000000000000000000000000000000000001000000000000020000000000004000000000000000000000000000000000000000000000002000000000000800000040000000000000000000000801000000000000000004000000000008000002000000000000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check22 : PLift (factorEntryCheck row22 = true) := ⟨by decide +kernel⟩

private def row23 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (3, 0)], 131795, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000004000400000000000000000000000000000080000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000010000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000010000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000001000000000000000000000000000000000110000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000004000000400000000000000000000000000000000000800000000000000000000000000000000000000000000000004000001000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check23 : PLift (factorEntryCheck row23 = true) := ⟨by decide +kernel⟩

private def row24 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 1)], 85981, 0x40000000000000000000000000000000000000000000000000000000000000020000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000020000000000000000000000080000000000800000000000000000100000000010000000002000000000000000400000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000200000000000000000200000200000000040000000000000000000000000000100000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000010000000000000000000000800000000000000000000000000000000000000000000000100000000000000000000008000200000000000000000000000204000000002000000004000030000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000400000000000000000000000008200000000000000000000000000000000000000000002180000000000000000004004000400000000000000000000000000000000000000008000000000000000000000000000000000000000000000400000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000800000000000000000000000000000000000000000000000000000000000000000001001000000000000000000000000001000000000000000000010080000000000000000000001000000000000000001000000000000000000820000000020000010000004000000000000000000000000000004000000004100000000000000000000004000000000000000000000020000000000000008010000000000000000000000000000000000000000000001000000100000000000000000000000008000000000000000400000000000000000000000000000000400000000010000000000000000000000002000000000000000000000000000000000000000000100000000000000000000000100000000000000000002000400000000000000000000000000000000000000000000000000000040000200000000000400000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000010000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check24 : PLift (factorEntryCheck row24 = true) := ⟨by decide +kernel⟩

private def row25 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 3), (1, 4)], 93563, 0x8000000200000000000000000000000000800000000000000800000000000000000000010000000000001000000000000000010000000000000000020000000000000000000000001000000000000000000000000000000000000000000000010008010000000000000000000000000000000000000000000200020000000000000000000000000000000010000000000000000000000000000000400000000000080000000000000000000000000000000000000008000000000000000000000000200040000000000000000000000000000000000000000000000001000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000040000000000000000001180000000000000000000000000000000000000000000000000100000000000000001000000000000000000000000000000000000000000000000080000000800000000000000000040000000000000000000000000000000000000008000000000080000000000000000000000000000000800100000000000008000000000000000000000000000802000000100002000000000000000000040000000000000000404000000000000000000000000000000000000000000000000000000000000200000800000000000000000000000000000000000080000000804000400000000000000000008000000000000000000040000400000000000000000000000000000200000100000000001000000010000000000000010020000000100880000000000000000000000000000000000000000000001000000000000000000400000000000000000000080000000000000000000000000000008000000000000000800000000000000000000000000000000000000000000000000000000100000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200000000000000000000000000000000000000000020000000000000000000000000000000002000000000000040000000000000000000000000000000010022000000000000000018000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000200000000000000000008040000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000400000000000000000000004000100000000000000000000000000000000100000000000000000000000000000000000000004000000010000000000000000000000000000000000004000000000000000000010000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check25 : PLift (factorEntryCheck row25 = true) := ⟨by decide +kernel⟩

private def row26 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (2, 0), (2, 1)], 99787, 0x80000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000400000000000000000000000020100000000000000000000000000000000000010000000000000000000000000000000000000400000003000000000000000080000000000000000000000000000000000000000000000000000000200000000000000000000000002000000200000000000000000000000000001000000000000000400000080000000000000000020000000000000000000000000004000000000000000000000000000002000800000000000000000000000800000000000000000800020000800000000200000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200040000000000000020000000000000000000080000000000000000000000000000000000000000120010000000040000000000000800000000000000100000000000000000000400000000000000040000000000000000000000000008000000000400040000000000002000800000100000000100004000000000200000000000000000000000000000000000000000000000000000000002000408000000000040000000800000020000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000114000000000000000000000000000000800000000000000000000000000008000000000000000000000000000000200000000000000004000000000008000000000000000001000000004000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000002000000000000000000000000000000000040000000001000000000000000000002000000000000000000000000000000000000000000000000000000000000000000004000000000000000000004000000000000000000200000000000200000000000000000000000000010000000000000000000020000004008000000000000000000000800000000000000010000000800000000000000008000000000000000000000000000000080000000000000000000000000000000040000000000000000000000000400000000000000000000000024000000000000004000008000000000000000000000000000200000010000080000000000000000000000008000000000000001000000000100000000000200000000000000000008000000000000001000000010000000000000020000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check26 : PLift (factorEntryCheck row26 = true) := ⟨by decide +kernel⟩

private def row27 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (2, 1), (2, 2)], 86237, 0x40200000000000000000000000000000000000020000000000008000000000000000000000001000100000000005010000000000000000000000000000001000000000000000000000000000000000000000000000000000000000080100000000000000000000800000000000000000100080000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000004000000000000000000000000000000000004000008000000080000000000000080008000000400000000100000000000000000002000000800000000000000000000000000000000000000020000000000000000000800000000000000400000000000000000000000a000000200010000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000040801000000000000000400000000000000000000000000000000000000000000400000000001000000000000000000010000040008000000000000000000000000000000000000000200000000000000000040000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100801000000000100000000008000000000000000000200000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000808000000000000000000000000000000000000060000080000000000000000000000000000000000000000000000000000000000000000200000000000000000000000200000000000000000000000000000000001100000050000004000000000000000000000002000000000000000000000000000000000000000000400000000000000000000000000400000000000800004000000000000000000000000040000000000000000000000000000000000000000000080000020000000000000000000000000000040405000000000000000000000000000000000000800000000000000000000000000000000000000000000800000000000000000000000000000000000000001000000000400000000000020000000000000000000000000000000000000000000000000000004000000000000000000000104000000000000000000000000000200000000800400080000000010000002010000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check27 : PLift (factorEntryCheck row27 = true) := ⟨by decide +kernel⟩

private def row28 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (2, 1), (3, 1)], 106323, 0x10000000008000000000000000000088100000000000040010000000000000000000000000000000000000000000000000040000000000000000000020000000000000000008000000020000000000000000000000000000000000000000000000000000000000400000000000000000000000000000004080800000200000020000420000008080000000000000000000000000000c0000000000000000000400000000000000000000000000004000000000000000000000000000000000000000000000000000004000008000000000000000000000000000000000000c0000000000000000000000020000000000000000000000200000000080001000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000240000000000000000000000000000000400000000000000000000000000000000000000000000008000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000002000010000000000000000000000000000000000000000000000000000000040000080000000400000000000080800000000100000000000000000000000000000000000000000040080000000000000002000000000000000001000000000000000400000000000000000000000000000100000400000000022000000020000000000000100000000000000000000000000000000000000000000000000000000000000100001000000000000000000000010000000808008000800000000000020000000000010000000000000000000000001000000000000000000800000000000000000000000000010000000000004000000000000000000000000000008000000000000400000000000000400000000000000000004000000000100800000000000000000000000000010020000000000020000000000000000200000400000000000000000000000100000002000000000001100000000040000000000000000000000000000000000008000000000000000000000000000000000000000000202000000000000000000000000000000000000000000000000000000000040000000080000001000000000000000000000000000000000000000000000000000000000000000000100000000000010000000000000000000000000080000000000000000000000000000000000000000800000000000002000000000000000000000000002000000000000000000000000000000000000000000000020004000000000000000200000000000000000000400009400000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000200008000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check28 : PLift (factorEntryCheck row28 = true) := ⟨by decide +kernel⟩

private def row29 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4)], 93277, 0x8000000002000800000000000000000000000002000000000000000000000100000000000400000000000000000000080000000100400008000000000000000000000000000000000000000000000000000800001002000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000020000000000000000000000004008000000000000000000000000000000000000000000000000400000000000000000000000000000100000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000020000400000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000040000000000000000000000000000000000000000000000400000400008000000000000000000000000800000000000000000000000000010000000000000000000000800000000c00000002000002000000000000000000000000800000000000000008000000000000000000000000000000000000000040000000000000000000100000010001000002000000000001000000000000000040000000000000010000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000002000004000000040000000000000000000000000000000000000000000000000000000000000000000000080000000000000000021000000000020000000000000000000000000000000000000000000000000000000008000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000400000000000000020000000004000000000400000000000000040200100000000000000001000000000002000000000000000000002000000002000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000001001000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000002000000000000000000001000000000000000000000200800000100000000000000000000800000000000000000010010000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000002020000000000000000000004000040408000000010000000000000000100000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check29 : PLift (factorEntryCheck row29 = true) := ⟨by decide +kernel⟩

private def row30 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 3), (1, 4), (1, 5)], 104129, 0x200000000000000100000000000800000000000000000000800000000000000000000000000000400000004000400000000000000000180000000000000000010000000000000000000000000000000000000000000000010000000000000000020000000000400000000000000000000000000000000000000000000048084000000000000000000000000000000000000000000000000010000000000000000800000000000000000000000008004000000000000000000000000000000000000000000200000000000002000000008000000000000000000000000100200000000000000000000000100000000000000000000000000000020000000020000000000000000000000000000000000000000000004000000000000000000000000000040000400000000000020000000000040080002000080000000000000000040000000000000000000000000000000000000000000000000000002000000020000000000000000000000000000108000000000000000000000000000000000000000000000000000000000080000008000080002000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000020001000000000000000000000000000000000000000000000000000000000000000100001000000000000000000010000000000000000400000000000000000000000000001000000000000020000000000080200000000000000002000000000000000008000000000000a00000000000000000000020000000000000000000000004000000001000000000004000000000000004000000000000000000000000000002000000000000000000000000000000000000000800000000000000000000000000000000000000800008010000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000200000008000000000000000000000000000000000000000000000010200000000000000000200400000040000000080000000000000000000000000000000000000000000000800000000000000000000020000004000000000000000000000000801000000000000000000420000000000000000000000000000000600000000001000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000400000008000000000000000000000004200000000000000000000000000000000000000000000000000000000000000000000000200000000000100000000000000000000000000002000000000000000000800000000000010000000080000000000500000004080000020000000000000000000000000004000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check30 : PLift (factorEntryCheck row30 = true) := ⟨by decide +kernel⟩

private def row31 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 3), (1, 4), (2, 3)], 109157, 0x800000000080000000208000000000000000000000000000000040000002004000008000000000000000000000000000000000000000800000000200000000000000000000000001000000000000000000000100000000000000000000000000004020000000000000020000020000000000000000000000000000000000000000000000000400000000000000040000000000000000000400008000000000000002000800000000000000000000000000000020000000000000000000000000800000080000000000000000000000000000000000000000000000000000000000000000000000028001000000000000000000000000000000000000100000000000080000000000000000000000000010000000000000000000000000008000000000000000000000000080000000000000220000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000040000001000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000008000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000200400000000000001000000000000000000000000000020000000000002000000100000000000000000000000000000000000000000000000000000000000200400084000001000000000000000000000000000000000001100000800000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000100000000000000000000000200000000000000000000000000000000000080000000000000000000000000000000000000010000000000000000100000800000000000000000000000800000000000000000100000000000000000000000000000000080000000040000000000000010000000000000000000000200000000000000000000000000000000000000000000800000020000000000000000000000000000000040000000000000000000000080200000000010000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000200800000000000000002000042000000000000000000000002000000000000000000000000000300000000004000000000000000000000000000000000100000000000000000000000000000010000000000000000000002000000000000000000000200000000000002000000000010200000000000000000000000000000008000000000008000000400000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check31 : PLift (factorEntryCheck row31 = true) := ⟨by decide +kernel⟩

private def row32 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 3), (1, 4), (2, 4)], 110539, 0x8000000000000000000020020440000000000000000000000000020000000000000800000000000000000000000000000000000001000000000000000000000004000040000000000000000000000000000000000000000000010000000100000000000000000000010000002000000000000000000000000000000000040000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000040800000000200000000000400000000000040000000000000000000000000000000000000000000000000002000000000008000000000801000000010000000000000800000000000000000000000000000000000000000000000000000000000000000000000400400000000000000000000000000200000000000001000000000000000000000000000000200000000000000000800000000000000000000000000002001000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000210000080008812000000000000000000040000000000000000010000000000000000000000000000000000000000000000000000000000000200000100100020000000000002000000000000000000000000000800002000000000000000000000000000000008000000000000008000000000000800000040000000000000000000000000000000000000000000000000000000000000000000000000020000000200000000000040000000000000100000000000000000000000000000000000000080000000000000000400000000000000000000000000000000000000000000000a000000000000000000000000000000000000000000000000000008000000200000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000008004000000000000000000000000000000000201001000000001000000000000000000000000000000000000000000000000800000000100000000000000000000000000800000000000000000000000200000000000000200000000000000000000000800000000000000000000000000000000800000000040000040200000000000000000000000000000000000100000000000200000000000000000000000000000000000000000000000000000000000000000000000400000000000000000001000000000000000000200000000000000000000000000000000080000004000000000000000100000000000000000000000020000000801000000081000000000000000000008000000000000020020000000000000000000000000000000000000000000000400000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check32 : PLift (factorEntryCheck row32 = true) := ⟨by decide +kernel⟩

private def row33 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 3), (2, 3), (2, 4)], 119009, 0x200000000000000000000000020000000000000000000000000000000040840000000000000000000000000400000000000000000800000000000000000020000000000100000004000000000000000000000000000000000000000000000002000000000000001000000000000000200000000000010000000000020044000000000000000000100000000001000000000000000800008000000000000000000000000000000000000000000000000000000000000000000010100000000000000000000100000000000000000010000040000000002000000000000000000000008000000000800000000000000000010000040000000000000000008000000000000000000000000000000000000000040000000000000200200400000000000000000000800420000000082000000080010000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008004000000000000000000000000000480000000000000000000000000000040000020000000000000000101000000100000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000200000020000000000000000000000000010000000000000000000000800000000000000000000000000000000000000000000000000000000010100000000000000008000000000040000000000000000010020000000000000001000000000000040000000000000000000000002000040000000000000000000000000001000000040000108000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000400000000008000004000000000000000000000000040000000000000000000008000000000000000000020000000000100000000802000000000001000000000100000000000000000020004000000000000000100000000000000001000000000000000000000000000000000000000000000410000000000000000000000000010000000000100000000000000000000000000000000000000002000000020000000001000000000000040000000000000000000000020080000000000000000000000000000000000000000004000008000000000000020020000000000000000000000000000800000000000000000000004000000000000000000000000000008000000000000000000000000000000000000000080000000000090000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check33 : PLift (factorEntryCheck row33 = true) := ⟨by decide +kernel⟩

private def row34 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 4)], 98371, 0x80004000000000000000000001000404000000000000000000000000000000000400000000000000000040008000000000000010400000000000000000000000008001000000000000000000000000000000000001040000000000000000000000000000000020800200000000000008000000400000000000000002000420000000000000800000000000800000000000000000000000000000044000000000000004020000000040000000200000000000000000000000000000000000000200000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000800002000000020000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000018011000000000008000000000000001000000000000000000008000000010000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000008000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100080000000000000000000000010002000000000000000000000000000000000000000000000000000000000000000000000008800004000000000000000000000000000000000000000400002002001000000000000000000000000000000800000000000000000000000000000000000000000200000000000001000000000000000000084000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000080000000000000020000000000000000000000000000000000000000000000000001000000000000040000000000000000000400000000000000000000000000000000000000000000002000000000100000000000000000000000000001000000000000000400200000000000000000008000000000400000000000000000000000000800000000000000000000000000000000000000000000000000000000400000080000000000000000000080000000024000000000000000000000000000004000212000000000000000000000000000000002000000000000000100000000000002000000000000000000200000000000000000000004000000000000000000000080800000000000000000000000000000020000400000002000000000000000000000000000400000000000010000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check34 : PLift (factorEntryCheck row34 = true) := ⟨by decide +kernel⟩

private def row35 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0)], 85695, 0x10000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000100000004000000000000000000000000000000000000000000020000000040000400000000000400000000000400000000000000000008000000000000000400000000000000008000000000000000000000000000000000000000000000800000000000000000000000000000000000000008000000000000000000000000010000000200000000000000000000000000010000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000002000000000000000000001000000000000000000000000008000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000001000000000000000000000000000000808000000000000000000000000800000000000000000000000000000000000000000000000000000000000010000000000000000003000000000000000000000000000400008000000000000000200000000000000000000000000044010000000000000000000000000000000000000000000000000000000000000000000080000000000000000008000000000008104000000000000024000000000000000000400000000000000800000000000000000001000001000000000000000000001100000200000000001000020001000000000000000000400000002000000000400000000000000000000000000000000000000040000000000000000000002008000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080020000000000400000000000000000000000000000000000000000000000000000000000100000000000000040000000000200008080000000000080000040000000000000000004000002000000000000000000000000020000000000000000000000000000000000002000000000000000000000001000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000002000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000008000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check35 : PLift (factorEntryCheck row35 = true) := ⟨by decide +kernel⟩

private def row36 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1)], 80439, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000080000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000002000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000002000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000004000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000004000000000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check36 : PLift (factorEntryCheck row36 = true) := ⟨by decide +kernel⟩

private def row37 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 1), (2, 2)], 82769, 0x2000080000004000000000000000000000000000000000000000000000000000000000000020000020010000000000000000000004400000000000000000000000000000000000000000000000040000000000020100000000000000000000000100000000001000000000000000008000000200000040000080000000000000000000000000000000000000000000000000c0000000000000040000000000000000000000000000000000000800400004000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000080000000000010000400000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000200000000000000400000000000000000000040080000000000000000000000000000000000004000000020000000020000000000000000000000000000000000000000000000000000000004002000000000000000000000000040100000000000000000000000000000000000000000000000000000000001000000000102000000000000000000000800000000000008000000000000000000000000009800100000000000000000000000000000000000000002000000000000000000000000000000000000000000000040020000000000000000000000400000000000000000000000000000000000000000000000010000000001000000000000080000000000000100000000000008000000000000000000000000000080000200000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000100000000000000000000000000000001000000000000080000000000000000000000000000000000000000000000000000000000000000040000000000000000004000000000000000000000001000040000000000000000000000000000000000000000002100000000000000000000000000000000000000000000000000000000000000000000000000000000800000000008000000000000000000000000000000000000000000000020000000000000020000100400080000001004000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check37 : PLift (factorEntryCheck row37 = true) := ⟨by decide +kernel⟩

private def row38 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 1), (3, 1)], 89305, 0x800000000000000001000000000000010000000080000000000000000000000000000800000100000000000000000000000000000001000004000000000000000020000000000000000000000040000000004004000000040000000000000008000000000000010000000000010000000000000000000000400000000000000000000000000000110000000200000000000000000000000000020000000000000000000000000000000000000040000000000000000000080080000000020000000000000000000000000000000000000040000000000000001000000000800000000000000000000000000000000000000000000000000200000000000010000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000002000000000000002000000000000000000000400000000000000000000000000000000000020000000004000000000000000000800000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000008000000000000040000000000000008000002000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000010002000000000000000000020040000000000000004000000000000000000000004008000020000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000800000000000000000000000000000021100000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000001000000000000000000000002010000000010000000800000400008800000000000000000000000000000004000000800000000000800000000000000000000000000000000000200000000000000080000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000100000000000000000040000000000000000000000000000000000000000000000000000000000000000000000002000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000800001000000000040200000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000020000000000800000000001000000200000000000004000000000000000000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check38 : PLift (factorEntryCheck row38 = true) := ⟨by decide +kernel⟩

private def row39 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (1, 3), (2, 0)], 91635, 0x2000000400000000000000000000000000002000000000000000000000000000000000000000000800000000000000000000000100000000000000000001000000000400000000000100001000000000000000000000000000000000000000000010000000000000400000000000000420000000000000000000000000000000000000000000000008000200000000000000000000000000000000000000000000008000000000000000000000000000000002100000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000440000000008000000000000000000100080200000000000000000000000400000000000000000000000000002000000000000000000000000000010000000000000000000000000000000000000000010000000000000100000000000000000000000000000000000000008001000000000000000000000000000000000000014001000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000008000100000000000000000400000000000000000000020000000000000000000000000000000000000000000000080000004000000000000000000000000000c00000000000000000000002000000000000000000400000000000000000000000000000000000000000000000002002000000000002000000008000000000000004104000002000040000000000000000000000000000000000000000000000000000000000000000000000020000000000000000080000400000000000000000000000000000000008000000000000004000000000000000000000000000000000000000000000000000000000000000004000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000001000000000000000040000000000000000000000800002000000000010002000000000000000042000000000000000008800000000000010004000000000000000000000000000000000000420000000000020000000000000000000000000000000000000000000000000040000000000000000000000000000000000000004000000002000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000100002000000000000000000000200000000000000000008000100000000000000100000000000000000000000000000000000000000000000000000000000010000000000000200002000000000000000001000000000000000000000000000000002100000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check39 : PLift (factorEntryCheck row39 = true) := ⟨by decide +kernel⟩

private def row40 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (1, 3), (2, 2)], 87345, 0x100000000000000000400000000004200000000000000000000000000000000000000010004000000000000008000000000000000002000200020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000020080000000000000000000000000000000008000000000000000000000400000000000001000000000000020000000000000000000000008000400000000000000800000000000000000000800000000000100000000000000000000000000000000000000000000000000000000000000040000000004000000000000000000000000000000004000000000000000000000010000000000000000000000000000000000010000000000000000000100000000000000000000000000000000000000000000000000000800000000004000000000000000000100000000000000000404000000000000000000008000000000000000000000000000000000000000000000000001000000001010000000000000000000080000000000000000000000000000101000000000000000000000000000000000008000200000000000000008000000000000000000000200000000001000000000000000000000000000000002000000000000000000010000000000000000000000008001000000000000000000000000000000000000000000200000000200000000000000040000000000800002000000002000000000000020000000000000000800000000000800000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000002000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800020000000000000000040000000000002000000000000000000000000000000000800000000000000000000000000000000008000000000000000000010000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000400000000001000000000000004000100000000000000000000000000000000020000000000040000000001000000000000000000020000000000000000000000000000000000000100000000000000100000000000800000000000000000002000000000000100000000000000000000000000000020000000000000000000000000000000000000000000000004000000000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check40 : PLift (factorEntryCheck row40 = true) := ⟨by decide +kernel⟩

private def row41 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (1, 3), (2, 3)], 107259, 0x800000000000000000000000004000020000000000000000000000000080000000000008010000000000000000010000000000000000000000000004000000000000000000000000002000000000000000000000000000000000800000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000200000200001000000400100000000000000020020000000000000000200000004000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000002000000000000000000000080000000010000000020000000000000000000000a0001000000000000000000000000000000004000000000000000000000000000000000000000000000100000000000000000000000000000000000011000000000000000000000002000000000000000040000002000000000000000000000000000000000002000400000000000000000000100000000000000000088000000400000000000000000000000000800002000000010000002000000000000000000000000000000000000000000000000000000002000000000000000000000000010000000800000000000000004000000000000000000020000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000002000008000000100000000000000000000000200000000000000000000002080000000000000000000000000000000000000000000000400000000000000000200004000000000000000000000000000000000000000100010000000000010000000000000000000000000080000000000000000000000000040000000100000000000000800000000000000000000000000000000000000000000000004000000000000000000000000000000000002000004000000000200000000000080000000000000000000000000000000600000000000008000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000081000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000002000000000000000000000000000000010000000000000000000008000000008000000040100001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000400000000000000000000000000000000000000020010000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check41 : PLift (factorEntryCheck row41 = true) := ⟨by decide +kernel⟩

private def row42 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)], 77769, 0x800000000000000000000000010000800000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000020000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200100000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000004000000000000800000000000000000000000000000000000000000000000000100000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check42 : PLift (factorEntryCheck row42 = true) := ⟨by decide +kernel⟩

private def row43 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 2)], 80951, 0x2000000000000000001000000000000000000000000000000000000001000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000005001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000002000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000001000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000002000002000000000000000000000000000000008000008000000000800000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check43 : PLift (factorEntryCheck row43 = true) := ⟨by decide +kernel⟩

private def row44 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 2), (2, 3)], 102939, 0x400000000000000000400000000000080000000000000000000000000000000000000000000000000000000000000040000000000000000209000000000000000000000000000000000000800000000000000004000000000000000000000800000000000000000000800010000000400000000000000000000400800000020000000000000000000008000000000000000000000000000000000012000004000010000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000200000000000000002000020000000000002000080000000000040000000000000000000000000000000000000000010000200000000000000000000000000000000000000004000000000000000000000000000000000000004000000000000000000000000000000000000000100004000000000000000000080000000000000000000000000000000001020000000000000000000000000000000000000000000100000000000000080000000000000000000000000000000000000000000000000000000010000000020000100000000000000000000000000000000000000000000000000000000000002000000000000000008000000000000040000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000200088000000000000000000000000000000000400000000000000008000000000000002000000000000000000000001008002000000000000000000000000000200000000000020000000000000000000000100000000000000000000000000010000000000100000000000000000000000420000000000000004000000000080000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000004000000000001800000004000000000000000000000000000000000000000000000000805000000000000000200000000800000000000000000000000800000000000000000000000000000000080000000000020000000000000000000000000000000000000000000000000000000000000082000000000000000000000000000000000000000000400000000000000000000000000000000000002000000000020000000000000000000000000000000000800000000000000000000000000000080000000000000000000000000002100000000000004000000000000000002000000000000000000000000000000000000000000000002000000000010000000000000000000000000000002000000000000000000000000000000000100000000000000000000000000000000000100000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check44 : PLift (factorEntryCheck row44 = true) := ⟨by decide +kernel⟩

private def row45 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (1, 3), (2, 1)], 81803, 0x400000400000000000000000020000000080000000000000000080000000000000000000800000000000000000000000000000008000008000000000000000000000000004000000000000800002000000000000000000000000000800000000000040000000000000010000000000000000000800000400000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000020000800000000000002200000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000020000000000010000000000000000000004000000020000000000000000000000800000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000008000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000020000080000000100000000000000000000000000000000020000400000008000840000000000000000000000000000800000000000000000000000000000000000800800000000000000000000000000000000000000080000000000000001000000000000000000000000000000000000000000000000000004000000000000000000000000020000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000800000000001000000000000000000000000000000000000000000000000000000000200000000000000000000000000000020000000000000000000080000000100000000000000000002000000000000000000000000000008000000000000000000000000020000000000000000040000002000000040000400000004004000000000000000000000000000000000000000000400000000000000000000000000000040000020000000000000000200000000000000000000000000000000000000000001000000000000000002000000000000000000000000000000000000000200000000000000000008000004000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000020000000000008004000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000020000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000020004800000000000000000000000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check45 : PLift (factorEntryCheck row45 = true) := ⟨by decide +kernel⟩

private def row46 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (1, 3), (2, 2)], 88243, 0x2000020208000000000000000000000000000000000000000000000000200000000000000010000000000001000000000000000000000000000004000000000000000000000000000000800000040000001000000000800000000000000000000000000000000020000000000000000000000000000000001000000000000000000000000000200000008000000000000000000000000000000000000000000000000000000000000100000000000000004000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000040000000000000200000000000080000000000000000200000000000000000000000000000000000000000000000000000000040000000000020000080000000000000025000000000000000000000000000000000000000000000000000000000000000000000020000000000000000040040000000000000000000000000000000000800000000000000000000000000000000000000000000000100000040000040000200000004000000000000000000200000000000000000000000000000000000000000000000000000000000052000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000040000000000800042000000800000000000000000000002000010000000000000000000000000000000000000000000000000008000008000000000000000000002000000000000000100000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000001000000000000000000000000000000000000000000000000000000000000000000000000000000002000004000000000000000000000000000000008000000000000000400000001000000004000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000100000000000000000000000000000004000000000200000000000000000000000000000000000000000000000000000000000000008000000000000000004000000000000000000100000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check46 : PLift (factorEntryCheck row46 = true) := ⟨by decide +kernel⟩

private def row47 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (1, 3), (2, 3)], 102683, 0x200000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000010000000008000000000000000000000000000000000000000800008000000000000000000000000000000000000000000000000000000000000000000000240000000000000000000000000000000000000000000000000100000000000000000001000000000000000400000000002000000000000000000000000000000000000000000000000000002000000000000000000000000000000000001080000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000400002000000000000000000000000000000000000000002010000000000000000000000000000000000000014000000000000002000000000000000000000100000000001000000000000000800000000000000080000000400000002000000000000000000000000000000000000000000000000000000000080000100000000000000000000000000000000000000000000000000004000000000000000000200000000000000000004000000000000000000000000004008000000002000000004000000000001000000000000000008000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000080810000000000000400000000000000000000000000000100000000000000080000000200044000000000100000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000010000000000000000400000000000000000000000000200000000000400000000080000000000008000080000400000000000000000000000000000000080000000000000000400000000000000000000000000000000100000000000000002000000000000000000002000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000008010000100200000000000000000000200000000000000000000000000400000002000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000100000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000020000800000000000000000000000000000000000000000000000000000000000000000001⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check47 : PLift (factorEntryCheck row47 = true) := ⟨by decide +kernel⟩

private def row48 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2), (2, 3)], 103649, 0x100000000002008000000000000000100000000000000000004004000000000000000000000000100000000000000000000000000000000000000100800000000000008000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000004000000000000000000000000000000000004000000000040000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000200000000000000000800000000000000000000000000000000000000000000000000020000000004000000000000408006000000000000000000000000000200000000000000000000000000020000000000000000000000000000000000000040000000000800000000000000000000000000000000000000000000000000000008000000000000000000000000000000400000000000000000000000000400000000000000040000000000000000000000000000000000000001000000000004000000000000c00000000001010000001080000000000000020000000000000000000400000000000000000000000000000040040000000000000800000000000004000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000100000000001000000000000020080000000000200000000000800000400000000000000000000000000000001000000000000000000000000000040000000008000020000000000002000000000000000000000000000000000000000000001000000000000000000000000000000000400008000000002000000000000000000000000004000000000000000000000000000000000000000200000000000000000800000000000000010000000000000000000000000000000000000000000000008000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000210000000000000500000000000000010000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000080000000000000000000000010000000000000000000000000200000000000000000000000000000002000000000200000000000000000000000000000000000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check48 : PLift (factorEntryCheck row48 = true) := ⟨by decide +kernel⟩

private def row49 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 1), (2, 0), (2, 1), (2, 2)], 82135, 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check49 : PLift (factorEntryCheck row49 = true) := ⟨by decide +kernel⟩

private def row50 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 1), (2, 0), (2, 1), (3, 0)], 100895, 0x400000200000000000000000000002000000000000000000200000000000000000000000000000000000000000210000010000000000000000000800000000100000000000080000000000000000000004000000000000000000000000000000000100400040000000800000000000002004000000000000010100000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000080000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000002001000000000000000040000000000000000000000000002000000000000000000000000000010000000100000080000000000000000000000000000000000004000000004000000000000000000000000000000000410000000000001000000000000002000000008000000000000001000000000000000000000000000000000001000000400000000000000000000000000000000000000000000000000008000000000800000000000000000000000000000000100000000040000000000000000000002000002000000000000000200000200000000000000000000000000000000000010000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000020000000000000000000000001000000000000000002081002000000000000000000000000000000000000000000080000000800000020000001000000000000000008400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000080000000000000000000000000000000000000000002000000000000000000000000000000000014000000080000000080000000000000000010000000010000000000000000000200000008000000000100000000000000000010000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000400000000000000000000000000000200002000000010000000000000000000000008080000000000000000020000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000200000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check50 : PLift (factorEntryCheck row50 = true) := ⟨by decide +kernel⟩

private def row51 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 1), (2, 0), (2, 1), (3, 1)], 90745, 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000100000000000000000000000000000000008000000000000000000000000000000000000000008000000000000000000000000000001000080000000000000000000000000000000000000004000010000000000000000000000000000020000000000000200000000000000000000000000000000000000004000000000000000000000000000020000000000000000000000000000000000000000040008000000000000000000000000000000080000000000000000000000000000000002000000000000000400040800000004000000001000400000000000000000002000000000000200000000010000000000000000000200000200000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000080000040000000004000000000000000000000000000000000000000400000000000000000000000000000000800000000000000000000000004000000000000000000800000000000000000000000000040000000000000000000000000200000000000000000000000000000000000000004000000000000000200000000000000000002200000000000000000000000000000000000000000000000004000000000000000000100000000000000000000000001000000000000000000000000100000000000002000000020000008000000000000000080000000000000004000000000000100000000000000000000000000000000000000090000000000000000000000000041000000000000000000000000000000000000000000000000800000000000000000000002000000000020000000000000020000000000000000000000088000000000000000000000000000000000000001000000100000000000000000001002000000000000000000000000000000000000000000000200000000000000000000040000000000000000000004000000000000000000000000000000000000000000000008200000000000200000000000000000080000000000008000000000000000000000000000000040000000400020000004000000000000000000000000000000000000000000000080000000010000100000000000000000001000000000000000000000000000000000000000000000000000000000000000002000000000000000000000200000000000000000000000000000200000000010001000000000000000000000000000400008000000000000000000000000000000000000800000000000000000000000000001000000000000000000000000000000000000000000400000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check51 : PLift (factorEntryCheck row51 = true) := ⟨by decide +kernel⟩

private def row52 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 1), (2, 1), (2, 2), (2, 3)], 96575, 0x4000000000000800100000000000000000000020000000000000000000000000000000000000000000000000000200000000000000000000000200000000000000000000000000000000000000000000000800000000010000000000000000200000800000000000000000000000040000000000200000000000000000000000000000000000000000000000000000001000000000000000000000200000000000000000000200000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000010000004000000000000000000000008000000000000010000000000000000000200000100000000000000000000020000480000000000000000000000001000000000000000000000000000000000000000000000000000000000000008000000000000000000000080000000000000000000000000000000000000000000000000000400200000000000000000000010000000000000000000000000008000000000002000000000000000200000001000000000000002400000400000000000000000000000000001000000000004000000000000000000000000000000000000000002100000000100000000000000000000000000000000000000000000020000000000000000400000000000000000040000000000000000000000000000000000000000400000000020010000000000000000000000000100000020000000000000000000000000000000000000000000000002000000008800000000000000000000000000000000000000000000000000000000000006020000000000000000004000000000008000000000000000800000000000000008001000000000000000000000000000000000000000080000000000000000000000000002000000000000000000000000000000000000000000400004000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000200000000400000000020002000000000020000000000000000000000000000040000200000000000000000000000000000000000000000000000000000002010000000000000000000000c0000000000000000000000000000000000000000000000000200000800000000000000000000000000000000000000000008000000000000000001000000000000000000000000000000401010000000000000000180000000008000000000000000000000000000000000000000000008000000000010000000400000000000000000000000000000000000000000002000000000000004000200000000000000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check52 : PLift (factorEntryCheck row52 = true) := ⟨by decide +kernel⟩

private def row53 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 1), (2, 1), (3, 0), (3, 1)], 107431, 0x400000000000000000000000000020000000000000000000000000002010000000000000040000000000000000000000000000000000000400000004000000000000000080000000000000000000000000000000000000020000000800000800000010000000000080000000000000000000000000000010000000000000000000000000000000000400000000000000404000000000000000000000000000000000000000000000010000000000000000000400000000000000400000000000000000020000000000000000000000000100000000000000008000800000040000000000020000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000106080100000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000001000000000000008100000000000000000000000000000000040000000000000010000000000000000000000000000000000000000000000400020000000000000000040000000000000000000000000000000000000400000000000000000000000000000040000000000000008000000000000000000100008000000000000000000000000000000000000000000000000000000000000000800100000000000000200008001004000000000000000000000000000000000000100004000000000000000400000000000001000000000000000000000000000000000000000000000000000200000008000000000000800000000000000020000000000000000000000000040000000000002000000000000000000000000000040000004000000000000000000000000000000000000000000000000000000000000008000080000400000000000200000080000000000000100000020000000000000000000000000000080000000000000000000000000080000000000000000000000000000800000000000000000000000000000010000000000000000000000000500000100000000000000000000000000004000040000000000000000000200000000000000000000000000000000000004000000000000000000000000002000000000008000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000400000000000000000000000000000000000010000000200000000000000000000000000000000000000000000000000000000008000000000000000000000401000000000002000000200000001400000000000000000000000000008000000000000000000000000000000000000000000000000040000000000000000000004000000000000000000000001000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check53 : PLift (factorEntryCheck row53 = true) := ⟨by decide +kernel⟩

private def row54 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 1), (2, 1), (3, 1), (4, 1)], 103481, 0x800000010000000000000000000000000000000000000000000000000000000000000000000000000020010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000020000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000080000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000040000000000000000000000000000010000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000008000000000000000000000020000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000800000000000000000000000000040000000000000000000000000000001000000000000000000000000000000000000000000040000000000000000000000000000000008000000000000000000000000000000000000020000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check54 : PLift (factorEntryCheck row54 = true) := ⟨by decide +kernel⟩

private def row55 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 2), (1, 3), (1, 4), (2, 2)], 92395, 0x1000000000000000000000100000000000000000000020000000000000000000000020000000000020000400040000000000000000008000000000000000000000000000000000000000000000000000000000001000000001000000000000000000000000000000000000000000000000000040000020000000000001000000000000000000200000000000000000000400000000000000000000000000000000000000020000040000000000000000000100000000080000000000000004000001000000000000000000000000000000000010000010000000000000040000000000000000000000000080000000000080002000000001000000400000000400000000000000800000000000000000000000000600000002008008000000080000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000400000000000000008000000000000000000000000000000000000080000000000000000000000000800000000000000000000000000000000000000008000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000020000000004000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000002080000000080180080000040000000020000800000000000800000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000400020a000000000000000000000000000000000000004000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000010000000000000000000000800000000000000100000000000000000080000000000000000080000000080000000080000003000000000000400000000000000000020000000000000000000000000000000000010000800000000004000000040000000000000000000000000000000000001000000010000000000000000000000000000000002080000000000000000000008000000000000000000000000000000000000000000000000008000000000200000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000400000000004000080000000000000000000000000000000010080200000000000000410000000000000000100000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000020000000002000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check55 : PLift (factorEntryCheck row55 = true) := ⟨by decide +kernel⟩

private def row56 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 2), (1, 3), (1, 4), (2, 3)], 108019, 0x1000000000000000000000000000000000000000000000020000400000000040000000000000000010000000000000000100000020000000000000000000000010000000000000000000000000000000000000000000000000000000000000000024000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000040000000100000000000000000000080000000000000000000000000000001000020000000000000000000000000000000000000000040000000000000000001000000000000000000000000000000000000000020000000000000000004000000000020000000000000000000000000000020000000000000000000000000000020000000000000000400000000000000000000000000000000000000000000000000000000000008000000000400000000000000000000000000800000000000000000000000404000000000000001000000000040000000000000000000000000000080000000000000000000000000000000000000200000000000000000000000000000000000000080800200000000000000000008000000000000000000000000000008000040000000040000000000000000000000000082000002000400000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000100002000000000001000000000000000000000080000000000000000000000000020000000000000000000000100000000000000000000000000000000000000000000000080000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000100000000000001000000000002000000010000000000000000200000000000000800000000000080000000000000000000000000000000000000000000000000000200000000000000800000000008400000000000000000000000000800000000000000000000000000000000000000000000000200000004000000000000000000000080000000000000000000000000000000000000000082000000000000000000000000000000020000000000000000008020000000000000000000000000000000000000000000020000008000000000000000000000000000000000000000000000000000000000008000000800000000000000000000000008000000100000002000000000000000000000000000000000000002000000000000000000000000900020000000000000000000000004000040001000000000004000000040000000000000000002000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check56 : PLift (factorEntryCheck row56 = true) := ⟨by decide +kernel⟩

private def row57 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 2), (1, 3), (1, 4), (2, 4)], 107327, 0x100000000000000000000000008021000000000000000010000000000000000000000000000000000000000002000000000000020000000010000000010000000000000000000000000000000000000000000000080000000000000000000002000000000000000000000000000000000000000000000000000080002000000000000010040000000000020000008010000000000000000000001000000000002000000000000000000000000000004000800080000100000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000400000000000000000000000000040000040000020000000000000000000000000200000000020000000000000000080000000000100000000000000800000000000004000000000000000000000000000200000000000000004000000000000000000000000000000000000000400140010000400000000100000000000000000000000000000004000000200000000000000000200000000000000000000000001000000000000000000100000000000110000000020000800000000000000010000000000000202000000000000000000000000000000000000000020000000000000000000000000000800000040000000000000040000000200000000000000000000000000000000000000000000001000000000000000000000000000200000000000000000000020000000000000000000000000000000000000000000000000000000000000100000000000100000000000000000000000000000000000000000000000000000000000800000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000004000100000000000000000000000008000000000000000000000004000000000000000000000002000000000000000000000000000000000100000000000000000c000400000000000000000000000000000000000000000000020000000000000000000000000080000040000002800000000000000000000000000002000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000004000002000000000800000000000000000000000000000000000000000000000000000100000000000000000000000000009000100000000000002000000000004000000000000000000000000000000000100000000000000008000000000000000000000000000000000000200000000000000000000008000000000000000000000000008000100000000000000000004000000000000000000000000004000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check57 : PLift (factorEntryCheck row57 = true) := ⟨by decide +kernel⟩

private def row58 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 2), (1, 3), (2, 1), (2, 2)], 84133, 0x4000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000040000020000000800000000000002000000001000000200000000000002200008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000080200000020000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000080000000000000000000080000000000000000000000000000004000020000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000010000008000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000010000000000000000800000000008000000000000000000000000000000000000000000004000000000000000000000000000000000000000000004000001000000000000000400000000000000000000000000000200000000000000000000000000000000000020000000000000008080000000000000000000004000000000000000000000000000000000000004000000000000000400000000000000000000000000100000000000000000000000000204000000000000000000000000000000000000000000000000000000000000000100000000002000000000000000000080000000000000000002000000000001000000000000000000000200000000000000000000000000000000000000100001000000000002000000000000000000000000000000208001140000000000080000000000000800100000000000000000000000000000000800000010000000000000000000000000000000000000200000008006000000000840000000000000000000000000000000000800000000000000004000000000004000000000400000000200000000000000000000000002000080080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000c000010000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000100000000400000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check58 : PLift (factorEntryCheck row58 = true) := ⟨by decide +kernel⟩

private def row59 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 2), (1, 3), (2, 2), (2, 3)], 107939, 0x200000000000100000000000000000000000000000000000000008000000000000000000000000000000000000000000000400000040000200000002002000000000000000000000000000000000000000000800000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060000000021000002000001000000000000000000000000000000008002000000000000000040000000000000000000000000000000000000000100000040000000000000000000000000000000000000000000000000000000000040000800000000000000000000020000000000000000000000000000000000000000000000000000000000000010004000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000080000200400000000000000000000000000000001000800000000000000000000000000000080000000000000000000000000000000000000000000000000000400000000001000000000000000000000000000000000000000800400000040000000000000000000000000000000000008000000000200000004000000000002000000000000000000000000000000000000000010200000000000000000400000000100000000000000000000000000200000000000000011000000000000000000000000020000000000000000000000000040000000000000000000000000002000000000000000000000000000000000000008000020000000000000000000000080000000000000000000000000000100000000000000000000000000000000000020000000000000000000000000000000000020011000000000000040001000000004000000000000000000000000000000020000000000000000024100000000000000000200000000000000000000001000000000000100000000000000000000000000000000000000040040000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002040000000000000000000000000000040000000000000000000000000000000000000000000000000000000000080000000000000000000010000000080000000000000000000000000000000000000000000000800008800004000000000000000000000000000000000000000000004400000000000000000000000000000000400000000000000000001000000000000000000000000000000000000000000000000000000000000040000000000000000000000001000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check59 : PLift (factorEntryCheck row59 = true) := ⟨by decide +kernel⟩

private def row60 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 2), (1, 3), (2, 2), (3, 2)], 105185, 0x800000400000000000000001000000000000000000000000000008000000000000000000000000000100000000000000000408000000000000000000000004000000800200400000000000000080000000000000008000200000000800000000004000000000000000000000000000000000000000001000000000000000000000800600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000008000000000000000000000000000000000000000080000040000000200002000000080000000000000000000200008000000000000000000000000000002000000000000000000000000002000000000000240000000000000000000000000000000000000008000000000000000000000000000400000000000000000c0040000000000000000000000000000000000000000400000000000000100000000004000000000000000000000000000000000000000004000000000000000000000000000000000000000400000000000000000000000000000040000000000000000000000000000200000000000000000000000000000000000000000000000000000000200000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000001000008000000000000008000020000000002000008000040000000000000000000000000000000004000000000000000000000000010000000000000000000000000000000000000020010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000040000000000000000010000000000000000000000000000000040000000000000000000010000040000000000000000000000000000000000000000000000000020800000004000000000100000004000000000000000000000000000000000000000000000000000000004000000000000000000000000008000400000000000000000000000040000000000000000000000000000000000000000004000004000000000000000040000000000000000000000000000000200000000000000008a000000010080002000000000000000000000000100000000000000000000000000000000000200000000010000000020000001000000000000000000000000400000000000000000000000000000000000000000000000000000002000001000000000004000000000000000000000000000000000000000008000000000040001000008000000000000000000000000800⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check60 : PLift (factorEntryCheck row60 = true) := ⟨by decide +kernel⟩

private def row61 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (2, 4)], 119945, 0x1000000040000000000000000000000000002000000000000000000000000000000000000000000200000002000000000000000200000008000000000000000000000000004040000000000000000000000000000000000004000000000000000000000400000000000040000002000000000800000000004000000000000000000000000000000000000000000000200000010004000000000000000000000000000000000010000000000000000000000000000004000000000000000000000000000000000000000000000000000000001100000000000000000000000000008010000000004000000000000000000000000000000000000008000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000080000200000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000400040000000000000000000000000000000000000000000000000000040000000000000000000000000000400000000000000000000000000000800000000000000000000000000000000100000000000000000000400000000000000044000000000000000000000000000000000000000000000008000000000000000000001000000200000000000010000000000000000000000000000000000000000000100000000000000000000000000000000020200000000000000000000000000000000000000000000020020000000000000000000000000000000000000000000000004000000000200000000000000000000000000000000000000000000000080000000000080000000000000000000000000000000100000000000000000000000002000000080000000040000008000000000000000000000000000000010000000000000000000080000000000000010000000000000000000000000000000000000180000000000000000000010000000000000000000000000000000000000000000000000002000100008000000000000000000010000014800000000000000000000000000000e1000001000000000000000000000000000000000000000000000000000000000000000000000800000800000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000002000000000000000000000000000000000000000000000000000000100000000020000000000000000000000000000000000000000000000000000000000000200000000001000000000080000000000000000000000002000000000800000000000000000021000000000000000000010000000000000000000800000000000000000000010008⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check61 : PLift (factorEntryCheck row61 = true) := ⟨by decide +kernel⟩

private def row62 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 3)], 129519, 0x400000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000020200000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000004000000000000000000000008000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000200000000000000000000004000000000000000000000080000000000000000000000000000000000000082000000000000000000000000000000000000000000000000800000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check62 : PLift (factorEntryCheck row62 = true) := ⟨by decide +kernel⟩

private def row63 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 2), (2, 2), (2, 3), (2, 4)], 116763, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000008000000000000000000008000000000000000000000000000000000000000000000000000100000000000000000000000000000000100000000000000000000000000000000200000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000200000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000004000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000100000000008000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000010000000000010000000000000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check63 : PLift (factorEntryCheck row63 = true) := ⟨by decide +kernel⟩

private def row64 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 2), (2, 2), (2, 3), (3, 2)], 119701, 0x10000000000000000000000000800000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000010000000000000000010000000000000004000000080000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000220000002000000000008000000000000000000000000000000000000000400000000080000000000000000000000000000000000000000000000000000800100010000000000000000000000000000000000000000000000000000800000000010000002000000080000020000000000001000000000000000000000000000000000000000000400001000000000000400000000000000008000000000000004000000000000000000000020000000000000000000010000000000000200000000000000000000000000000000000000000000000000000000000000040000000002000000000000002000000000000000000000000000000000014008000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000018000000000000000000000000000000004000000000000000800000000000400000000000000008000004001000000000000000004004000000000000000000000000000000000000000000000000002000100000000000000000000001000000000000000000000000000000000000000000010000000000000000000000080000000000000000000000001000000000100000000000000000002000000000080000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000400000000000000000010001010000000000000000080000000000000000000000000000000000000000000200000000000000000000000018000000000000010000000000200000000080000000000800000000000000000000000000040000000000000000000004000000000000000000000000400000000000000000000080000080000000000008000001000000000000000000000000000000000000000000000000080000000040400000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000008000400000000000400000000000000000000000000000000000000000000000000200000040000001000000000000000008001000000000011000040000000000000000000000000000000000000000002000000000000000000000000000000000002000000000000000000004000000000000000000000000000000000000040⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check64 : PLift (factorEntryCheck row64 = true) := ⟨by decide +kernel⟩

private def row65 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 2), (2, 2), (2, 3), (3, 3)], 130485, 0x800000000000000000000000000000000000000000000000040000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000200000000000100000000000000000000000000020008000000000000000000000000400000000000000000000000000000400010000048000000000000000000000400000000000000010008000000000000000008000000000000000000080000480000000000400000000000000000000000000000000000010000000000000000000000100008000000000000000000000000000000000000000000000000000000000080800200000000000000000000000000000000001001000000000000040000000000801040000000020000100000010000000000000000020200000000000000000000000200000000080000000000000020000000000400040000000000000001000000000000000000001000000000000000000000000000000000000000000000000000000000040000001010000800000000000000000000000000000000000000000400000008000000000000040000000020000000000800000000000001000000000000000000000000000400000000000000000000000000000000000100000000000000000010000000000000008000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000100000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100002000000000000020000000000000008000000000000001000000000000000000000000000008000000000400000000000000004000000000000000001008000000000000000000000000000000040000000000000000000000000000000000000004000000000000000000000000000000000000000000000080000000000000000000000000000004000000000100000000000000000080000000000000000000000000000002000000000000000000000000000000000000000000000000002000000000000000000000000040000000000000000000000000000020000000000000000000000000000000000000000800000000000000000200000080000000000000000000000000001000000000000000000000000000001000000400400000000101000000000000000000000020000000000000400000000000000000000000000000000000000000000000000000000000040000000000000000000000008000000000000000000000000000000008040000000000000000000000000000000000000000000000000000000000010000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check65 : PLift (factorEntryCheck row65 = true) := ⟨by decide +kernel⟩

private def row66 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 2), (1, 2), (2, 2), (3, 2), (3, 3)], 130657, 0x40008000040000000000000000000000000000009000002000000008000000000000000000100000000000110000000000000000000000000000000040000000000000000000000000000000000000400000040000000000000000000000000000000000000000000000000000000040200020000000000000000000000000000000000000000000000000001000040000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000820000100000000000000000000000080000000000000000000000000000000000000040000000000000000000000000000000040000000000000000000000000000000000000000004000000000020000000000080000000000000000000008000000000000000002000000000000000000000000000000000000000000000000002000000000000000800000000000000001000008000000000000000000000040000000000100000000000000000000000000000040000000000000000000000000000000000000088000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000100200000000000000000000000000000000000000000000000000000010000000000000000000010000000000000000001000000000000000000200000000000000000000000000000000000000100000200000000000000040000000000000000000000000000000000000000000000000000000000100000000000200000800000000000000000000000000000020000000000000000400000000000000000000000000000000010000000009000000000000000000000000000000000000000000000000000009000000000000000000000000000008000000000000000000800000000040020000010020000000800000000000000000000004000000004000000000000001000000000000000040000000800000000000008000000000000000020000000000000001000000100000040000008001000000000000000000000000000000000000000000000000000000000000000000000000021003000000000000000000000000000000000000000000000000400000000000000004000000040000040004000080000000000008000004000000000000000000001000000000000000000000000000000000000000000000000000002000000000000000040000000000000000000000800000000000000000000004004008000001000000400000040000800000000000000000000000000000000000000000000000000000000000000000020000000080000000000000100000000000000000400000010000020000000100000008000000000000000008⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check66 : PLift (factorEntryCheck row66 = true) := ⟨by decide +kernel⟩

private def row67 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 3), (0, 4), (1, 1), (1, 2), (1, 3)], 99685, 0x6000004000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000400000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000008000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000100000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000002000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check67 : PLift (factorEntryCheck row67 = true) := ⟨by decide +kernel⟩

private def row68 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 3), (1, 1), (1, 2), (1, 3), (2, 1)], 87345, 0x100200000000000000000000004000000000000000010000000040000004000000000000000000000000000000048000000000000000000000000000000800000001000000000001080000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000020000000000800000000000000200000000000001000000000100200000000000000000100000000000000400000000000000000000000000000000200000000000000000000000000000000100000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000800000000000000000010000000000002000000000000000000400000000800000000000000000040200000001000000000000000000000000000000000000001000000000000000000004000000000000000000000008000000000000000000000000100000000000000000800000000001000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000401000000000000800000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000002000000000002000000000000000000000000002000000000020000000000000000000000000000000000000000000000000000000000000000000000000000008200000000000000000800200000000000000000000000000000000000100000000000000000000080000040002000000000000201000000000000000000000000010000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000040000000000000000000000000000000000000040002000400000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000001000000000000000000020000000000000000000000000000000000010002000000000000002000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000801010000000000000000000000000000000000000000000000000000000000000000000020000000100000000000010000008000000000000000040000800000000000040800000000000000000000000000000000040000000000000000000004000000000000000080000000000000008000000000000000000002000000000000040200000000000000000000002000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check68 : PLift (factorEntryCheck row68 = true) := ⟨by decide +kernel⟩

private def row69 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2)], 89419, 0x20000000008000000000000000000100000000000000000000000000000000000000000000000000000000020000000000000000000000001800000000002000000000000002000000000000000000000010000000002000000000000000000000000000100408040000000000000200000001000000000000000000000000002010000000200000000000000000040000000000040000000000000000000100000000000000000000000000000000000000004040000000000000000000000000000004000000000000000000000000000000000000000000000800000000040000000000000000000000000000000000000001000000000000000000000000000000000000000000000840000000000080000400000000000000000000000000000000000040000000000000010000000000000000000000000000000004000000000000000000200004010000000000080000000004000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000100200020002000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000010000040000000000000000000000000000000000008000000000000000000000000000000000000008000000040000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000008200000000000001000000000200000000000200000000000000000800000000000000000000000000000000000000000000000000000000000020000800000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000080000000000000040000000000000000202000000000000000000000000000000000000000000000000300000000000040000000000080000000000000000000000000000000000000000000000000000400010000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000080000000000000000000000200000000000000000000000000000000000000000000000000000000400000000000000000000000400000000000100000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check69 : PLift (factorEntryCheck row69 = true) := ⟨by decide +kernel⟩

private def row70 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (2, 1)], 85015, 0x80000000000000000000000000000000000200000000000008000000000000200000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000040000000000000000000000000000000000000000000000000800000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000400000000000008000000000000000000000000000000002000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000200000000000000000000100000000000000000000000000000000000000000000020000000000000000000000000000000000010000000010000000000000000000000000000002000008000000000000000000000000080000082000000000000000000000000000000000000000000000000000000010000000010000800000000000100000000000000000400001000000000000000001000000000000000000000000004000000000800000000000000000000000000000000000000000000040000000000000200000000000000000000001800000000000000000000000000000000000000000001000000000000000000000000000000200000000000000000000000000040000000000000002000000000400000000000400000000000000088000000000000100000000000000000000000000000000000000000000010000000000008000000000000000000000401000000000000000000000000000000008000080000000000000000000400000000000000000000000000000000000000000000020000000000000000000120000000000000000000000000100000008000000000000000000000000009000000000100000000000000000000000000010000000200000000000002000000000000000010000000000000000000020008000080000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000210000010000000000000000000000000000008000000002000000000000000008000200000000010000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check70 : PLift (factorEntryCheck row70 = true) := ⟨by decide +kernel⟩

private def row71 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (2, 2)], 92345, 0x100000000004000000000000000000000000000000000000000000400000000000000000000000000000000000000000008000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000200400000000000102000000000000000000000000000000000000000200000000001000000000000000000000000002000000000000000000000000000000000000000000400000020000000000000000000002000000000000000000000000000000000000000000000010000000002000000000000000002001000000000000000000400000000000000000000000000000000000100000000000000000000000000000000400000000000000000080800000000000000000000000000000000002000000000000000040000000000000000000000000000000000440080000000000000000000000000000000400000000000000800010000000000000000000000000010000000000000000000000000000000000000000000000100000000000000000000000000000000000008000000000000000100000000000000000000400000000000000000000000000000000002000001004000000000000000000000000000800000000000000000000000000000000000000001000000000000000000000000080000000000000000000004000000000000020000000000000000000000000000000000000000000800000000000000000000000000000000400000000000000000400000000000000000000000000000000000000000020000000000000000000000000000008000000000000000000000004000000000200000000000000000000000002008000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000040800000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000028004000000000000000000000000000000000a000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000002200000000000002000000200000000000000000000000000000000000000000000000000100000000000000000800000000000000000000000000000000000000400000000000000004400000200004000000000000000000000100002000000000000004000200000000400000000000000000000000000000000000000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check71 : PLift (factorEntryCheck row71 = true) := ⟨by decide +kernel⟩

private def row72 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (2, 3)], 110185, 0x18000000000000000000000000000000000000000000000000200000200000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000200000000000000040000000000002800400000000000000000000000000800000000000000000000000000080000000000000000000000000000001000000800000002000000000000000000000000000000000000000000000000200000008000000000100000000000000000000000000000000004000200000000000400000000000000200000000000000000001000000000000000000000000001000000000000000000000000000000800000008000000000000000000000000400000000001000000000008000000000000800000000000000000000000000000000000000000000000000000000000000000001000000000400000000000000800000000000000020000040000000000000000000004000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000020000000000000000000000000000000000000002000000000000000402000000000000000000000000000002000000000000000000040000000000000080000040000000000800000000000000000000000000080000000000004000000040000000000000000000000000000000000000020000080000000000000000000000000000000000000000000000000000011000000000000001000000000000000000000000000000000000000000000000000008000000000000000000002000000000000000000000000000000000000000000000000002000000000001000000000000100000240000000000000000000000000008000010000000200000000000000000000000000000000000000000001000000000000000020000020002000000000000000040000000000000000000000000000000000000100000000000000000000000000000000000000000000000400000000000000000200000002000001000a0000000000000000000000000000000000000000000000000000010000000000000000000000000000000000002000000000000080000000001000000000000000000000000000020000000000000000000000002000000a00000800000000000000000000000000000000000000000000000000200000000000000000000000000000020000000000000000000000000000000000000000000000000000000008000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check72 : PLift (factorEntryCheck row72 = true) := ⟨by decide +kernel⟩

private def row73 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)], 87769, 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check73 : PLift (factorEntryCheck row73 = true) := ⟨by decide +kernel⟩

private def row74 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 2), (2, 3)], 110013, 0x4000000000000000000000001000000000000000000000000200000000000000000000000004000004000004000000000000000000020000000000000000000000000000000000000000000000000000040000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000800000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000008000000000000000000000000000000000000040000000000000000000000000000000000020000000000000000020000000000000000000000000000000000000000000000000002000000100000000000000000000000000000000000008002000000000000000000000000000000000000000100000000000000008020000000001000000000000000000000000000000000000000000004000000000000000000000000000000000000000800020000000000000000000000000000000000000000800000000000000000000000000400000000000000000000001000000001000000001000000000080000000000010400000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000800000000000000010000000000000000000000000002080000000000000000005000000000000000001000000004001000000000000000000000002000000000000000000000004800000000000200000000000000000000000000000000000000000000000000000000000002000000000020000000000000000010000000000000000000000000000000000000000000000000000200000000000000004000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000880000002000000000000000000200008003000000000000000000000000000000002000010000000000010808004000000000000000000000000000000020000000000040000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000802000000000020000000000000000000000400000000000000000020000000000002000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000008000000000000000000000000000040000000008000000000000000000000000000000000000000040002000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check74 : PLift (factorEntryCheck row74 = true) := ⟨by decide +kernel⟩

private def row75 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4), (2, 1)], 94641, 0x100000000000000000800000010000000000040000000000000000020020000000000000000000000000000000000000000000100000000000000000000000000000000000200000000000000000000000000000000000000400000000001000002000002000000000000000000000000000000080000000000000020000000000000000000000000000000000000004000000000000004000000000000040004000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000010000000000000400000000000000000000084000000000000040000004000000000000000008000040200000000000000000000000000000100000000200800000000002080000000000000000000000000000800000240000000200008000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000002000000000000000000000800000000000000000000000000000000000800000000000000000000000000000000000000000000100000000000000000000000000000000000000000000008000000000000000000000000000000000001000000000000000000000000000000000000000000001000000000000400000000001000000100022000000000000000000000000000000000000000000000000000000800100000000020000008000000000000000000010000000000000000040000010400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000010000000000000000000000000000000400000000080000040000000000000000000000000000000000000000000000000400000000000000000000000000000040000000000800000000000000000000000000000000000000000000010000000020000000000004000000004000000000000000000220001000000000000000800000000000000000000000000000000000040000002000000000000400000080000000000000000000000000000000000000000000000000020000000000000000000100000000000000000000000020000000040000000200020000000000000004000000000000000000000000000000000000000000000000000020000000000000200000000000000000008000000000100000000000008000000000000000000000000000000000000000000000000000020000000000000000000000002000000000020000000000000000000000002000200000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check75 : PLift (factorEntryCheck row75 = true) := ⟨by decide +kernel⟩

private def row76 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4), (2, 2)], 97681, 0x400000000000008000000400000000000000000002000002000080000020000002000000000000000000080000000000000000400000100000000000010000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000008000000000000000000001000000000001000000000000008000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000100000000000000000000000200000000000000000000000000000000000000000000000400000000000000000000000000000000000080800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400008100000000004000000000804000000000200000000000000000000000000000008080000000000000000040000000000408000000000010000000000000000000000000000000000000000001000000000000000000000000000000004000000000800000000000000000000000000000000000000000000000001000000000000000000020000004000000000000008000000000000000020000000010020000000000000000000000004000000000000000000000000000000000104000000000000000000000000000000000000000000000000000000001001000000400000000000000010000000000000000000000000000000000000020000000000000000000000000000010000000000000040000000000000000000000000000000000200000000000000000000000000008000000000000000004000000040000002000008000002000000000001000000000000008000000000000000000040000000000000000000000000000000000000000000000000000000000000300000000001000000000000000000000000000000000000000080000000000000000000100000000000100800000420000000000000000000000000000000000018000000000800000000000000000000000000000000000001000000008000000000000000000000000000000000008000000000000010000000000000000000000000000000000800000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000004000000000020000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000080000000000000000004⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check76 : PLift (factorEntryCheck row76 = true) := ⟨by decide +kernel⟩

private def row77 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4), (2, 3)], 111231, 0x800000004000000000000000000000000000000000000000000000200000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000020000400100000000000000080000000000000000000000000000000000000000000400000000000000000000000000000010000000000000000000000000004000000000000000000100000000000000000000000000000000000000000000004000000000000000008000000000001000000000000000000000000000000000000000000010000000000000000000800000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000004000000000000000080000000000000100000000200040000000000000200000000004000000000000000000000000000000400000000000000000000000000000000800000000000000000000200000000000200000000000000000000000010000000000000000000000002000400000000000000000000000000000000080000000000000000000000000020000000004000000000000000000000000000040000080000000020000000000000000000000000100000000000000000020000000000000000000000000000000000000000000220000000000000000000000000000000000000000000000002000000000000100000000000000000000000000000000000000000000000000000200000002400000000000000001000100000000000000000000000000000000000080000000000000000000000000000000000000000000000000000001000000000000000000001000000000100000000000000000000000020000000000000000000000000000020000000000000000000000000000000000000080000000000000000001000000000000000000000000000000800011040000000001000008410000000000000000000000000000000000000000000000000000000000000000000000002900210000000000000000000000000000000000000080000000000000040000000000000000000000000000000000000000000000400000000004000000000000000000000000000000000000400000000000000000000010000000000000001000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000001100000000000000000000000000000000000000000000000000000220080000100000000000000000020400200000000000000000400000000000000000000000000000000000000000000200000000000000000000000000000000400000000080000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check77 : PLift (factorEntryCheck row77 = true) := ⟨by decide +kernel⟩

private def row78 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4), (2, 4)], 109573, 0x80000000000000000000020008000000000400000000000000000000000000000000040000000400000000000000000000000000002000000000000000000000008000000000004400000000000000000000000000000040000000000000000000000010000000000000004000000000000000000000200000000000000000000000000000000080000008000004000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000200000080000000100000000000040000000002000000000000000000000000000000000002000000000000000000000000000000000000000008000000000000000000000000c0000000000000000000000000000000001000000000000002000000000000000000800000080000000000000000000000000000000000000200000000000000000001000022011000000000000000000204000000000000000040000000000000000001000000000000000000000000000000000000000000000000000000002000000000000000000000010000040000000010000000000000000000001000004000000000000020000000000000000000200000000000000000000000000000000000000000004000000000000000000040000000000000000000000000000004000080000000000000040000000000000000090000000002000000800040000000000000002000200000000000000000000000000000000000000000000000000100000800000004000200000000000000000200804000000000000000000080000000000400000000000000000000220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000002000000000000000000000000000040000000000000000000000001000000000000000000000000000000000000000000000001000000800004000000000000000000000000000000000001800000000000000000000000000000000000000000000000000080000000140000080000000000000000000000000000000000000000002100010000000000000000000000000000000000000000000000000000100000000000000000000040000010080000000000000000000000000000000000000000000104000000000200000000000000000000000000000000000000000000000000000000000000000000000001000000000200000000008000000000000000000000000000000000000000000001000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check78 : PLift (factorEntryCheck row78 = true) := ⟨by decide +kernel⟩

private def row79 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1)], 83167, 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000040000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000020000000000000000000000000000000200000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000200000000000000080000000000000000000000100000000000000001000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000020000000000001000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check79 : PLift (factorEntryCheck row79 = true) := ⟨by decide +kernel⟩

private def row80 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (2, 1), (2, 2)], 89133, 0x1000000000000010000000020000040000000000000000000000000004000020000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000800000000000020000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000001000000000000000000000000800000000000004000000000000000000000010400402042000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000001000000000000102000000000000000000000000020000004000000000000010000000002000000000000000000000000010000000000000000000000000000000000000000000000000000000000000400000000000400000000000000000000000000002000000000000000000000000000000000000000000000040000000000000008000000000000000000000000000000000000000400000000000000000000000000000000000000000000004000000000000000000020004000000000000000000000004000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000040000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000020000000000000100100100000000000000000000000000000000000000000000000000000000200000000000000210000000000000000000000000100000000000000000000000401000000000080000000000100000000060000000400002000000000000000000000000000000000040000000000000000000000000000000040000001000002000000000000000400000000000000000000000000000000000000000000000000200000000001000000004800000000008000000000000000100002000000000000800000000000000000000000000000000000000000000000000000000000000000020000000000000000002000010000000040000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000008000000000000040000000000000002000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000020000000000002000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check80 : PLift (factorEntryCheck row80 = true) := ⟨by decide +kernel⟩

private def row81 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (2, 1), (2, 3)], 97683, 0x10000000000000008000000000000000000010000080000000000000000000000000000000000000000000000000000000000000000000000000000010800000000000000000006000000000000000000000000001000000010000000000200000000002000000000000000000000000000000000008000000000000000000005000000040000000000000000000000000000000000000400000000000000000000000008000000000000000000080000000000000020000000000000022000000000000000000000000000000000000000000100000000100000000004000000000000000000000000000000000000000000000000000000000800000000000000000000000002000400000000000000000000000000000000000000010004000020000080800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000001001008000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000010000000001000000000000400010000000000000000000100000000000000000800000000000000000000000000000000000000200000000000020000000000000000400000000000000000000000000000020040000000000000000000000040000000000800000000000004000000000000000000000200000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000200000000000000000040000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000200000000000000000000000000000000000000000000000000004000000000000000004000000000000000000000000000000000000000000000200000000000000400000000000000000000002000000400000000002000000000000000000000000010000000000000000000000000000000000000000000020000002000000000000000000200000000000000000000000000000000000000000000000000000000000000000020000000000000004000000000040000000080200000000000800000000000000000000000000000002000108400000000000000000000000800000000000000000000000000000000000000001000000000000000000100000000000000000000000000000000000000000000000000010000000000080000000000000000000000000000000400080000000000000000000000000040800000004⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check81 : PLift (factorEntryCheck row81 = true) := ⟨by decide +kernel⟩

private def row82 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (2, 1), (3, 1)], 91635, 0x400000000000000000004000000000000080000080000000000000000000000000000000000000000000000200000000000020000000000000000020000000000000000000000000400000000000000000000000000000000000000000000100020000000000000000000000000000005000000000000000000000000000000000000000000800000000000000000000002000000000000080000000000000000200200000008000000000000200000040001200000000000000000000000000800000000000000000000000000400000400000000000000000000000000000000000008000000000000000000000000000002200200000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000200000000000000200000000000100400000000004000400000004000010000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000410000000000000000000000400000000000000000000000000000001000000000080000001400000000100000000000000000000400000000000820000000080000000000000000018009000001080000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080010000000000000000000000008000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000400000000000a00000000000000010000010000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000002000000000000100000000000000000000000008004000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000020001000001000040000100002000000000000000018100000000000200000000000000000000000000000000000000000200000000000000000080000000000000000000000000000000000000000000000040000000000000000001000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001004000000001000000000000000000000000000010004000000000000000000000002000000000000004000000000000000000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check82 : PLift (factorEntryCheck row82 = true) := ⟨by decide +kernel⟩

private def row83 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (2, 2), (3, 2)], 104047, 0x40000080000000000000000000000000000000000000000000000020000000000000000000000100000000000002000000000000000400000020200000000000080000000000000080000000000000000008000000000200000000000000000000000000000000000000000000000000000000000000000000001000000200000000000000000000000020000000000000000001000000000000000000000000000000000000000000040000000000000000000000000000080000000200000000000000000000000000000000000000000000000200000002000000800000000000000000000000000000000000000000000000000000004000008000000000000000000000000000000000000001000000000000000000000000000000000800000800020002004000000080000000000000000000000000000000000000000000000000000000001000000000000000000000000410000000000000000000000000000000000000000000008000000000000006000000000000100000000000000000000000000040000000000000000000000000000000000000000200000000004000000000000400000000000001000000000000000000000004000000000000000000000000000000000000000000000000400000400000000000000000010000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000600000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000040000040000000100002000080000000000000002000000000000000000000000100000000000000000000000001000000000000002000000000000000000000000000000000000000000000000000000000000020000000000000000000004000000000000000020001000c00000000000000000000000000000000001000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000400000020000000400000000000000001000000000000000000000000000000000000000002000000000000000000000000a0000000000000000000000000000200000000000200000000000000000000000040000000000000000000000400020000000040000000000000000000000000000000000000000000000000000000000040010020000000000000000000008000008000000000000000000000000000000000000000000000000000000000000000000004200000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check83 : PLift (factorEntryCheck row83 = true) := ⟨by decide +kernel⟩

private def row84 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (2, 3), (2, 4)], 118979, 0x2000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000040000000000000200000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000004000002000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000080000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000004000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check84 : PLift (factorEntryCheck row84 = true) := ⟨by decide +kernel⟩

private def row85 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1), (3, 1)], 82089, 0x4000000000000000000000000000000000000000000020000000000000000000000000000000000000000000048200000000000000800000000100000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000010000000000000004000000000000000000000000000000000040000000002000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000001000000000000800000000000000000000000000000140000000000200000000000000000000000000000000000000000000000004000000000000020000000000000000000000000000080000000408000000000000000000000000000200000000000000000000000000000000000000000000000000200000000000000000000000000000200000000000000000000000000000000004080008000000000020000002400000000000000000000000000000004000000000000000000000000000000000800000000020000000000000000004000000000000000400010000000000008000000020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800004000000000000040000100000000008000010000000000000000000000000000000000000000020000008000000000000000000000000000000000000000000010000000000000000000000202000000000000000000000000000000000000000000000000000000000000000000000000000040000000640000000000000000080000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000004000001000000200000000000000000000020000400000000000000000000000000020000000002000000000001000000000000000000008000000000000200000000000000001000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000020000000000100020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000001000000000000008004000001000000000000000000000000000000000000000000000000000000000000020000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check85 : PLift (factorEntryCheck row85 = true) := ⟨by decide +kernel⟩

private def row86 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (2, 2), (3, 1)], 92345, 0x400020000000000000000000000000002000001000000000000080008000000000000000000000000000000020000200000000000008000000002000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040400000000000002000000000000000000000000001000000000000000000000000000040000000080000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000020000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000010000000000200000000000000002000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000100000000000000000000000000000000000100000000000000000000000000000000000000000008000200000000010000000000000000000000000080000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000200000000000000000100000010000000000000000000000000000000000000000000000000000080000800000000400000000000000080000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000010000000000000000000204000000000000000000000000400000000000000000000000000800000000000000000800000000000000000000000000000000000000000000000000000000100080001000000000000100000000000010000000000000000000000000000000020000000100000000000000000000110000000000000000008002200000000000004000000000000010020000000000001000000000000000000000008000000000080000000108000000000000000000000000002000000000010000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000040000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000002000000000000000000000000000000000000080000080000000000000010000000000000000000000000400000000000000000000000000000000400000008000000000000000000000000000000000000000200000000000800000000200000000000000000000000000000000000000000000000000000020000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check86 : PLift (factorEntryCheck row86 = true) := ⟨by decide +kernel⟩

private def row87 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (3, 0), (3, 1)], 96921, 0x600000000000000000100020000000000000000000000000000200000000000000000000000000000000000000000000000000002000080000000000000000000020000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000800000000000000000400000000500000000400000000000000000000000000000000000000000000000000000000000000000100000000000000000000101000000000000000000000000000000040008000000000002000020000000000000000000000000000001000000000000000000000000000020000008000000000100000000000000200001000100000000100000000000000000000800000000000000000020000000000000000000040000000000000010002000000000000040000000000000000000000800000000000000000000000000000000000000000000002000000000080000000000000000000000000000000000000000000000000000000000000010000020480000000020000000000000000002000000000000000000100000000000100000000000004000010000000000000000000000001000000000000000000000000000010000000000000400000000000000000000040008000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000200000000200000000000000000000000008000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000004000000400000020000000000000200000000000000000000000000400000000000000000000000000000000000000000000004000000000000000000000400000000000000000000000000000000000000100000000800000000000000010000000000800000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000080000000000000000000000000000004040000000000000000040000008000000000000000000000000000000000000000000000000000000000001000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000020080000a0000000080000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000400002000000200000000000000000000000000000000000000800000000000000000000000000000000000000000000020000000000000008000001000000000000000000000000000000000000000000000000000000000000800000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check87 : PLift (factorEntryCheck row87 = true) := ⟨by decide +kernel⟩

private def row88 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (3, 1), (3, 2)], 99929, 0x4000000000000000000000000000000000000000000000000000000000000000000004000000000000800000000000000000000000000000000000000000000000010000000000000000020000000000000000000000000000000000000000000000000000000000010000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000100002100000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000040000000000000000000002000000020000000480200020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000200000000000000000000000100100000000000000000000000000000010000000000000000000000000000000000000000001008000040018000000000000000000000000000000000002040400000000000000000000000000000000000000000000000400200000000000000000000000000000000000010040000100000000000008000000000000000000010000000000000000000000100000000000001000000000000000000000000000000002002000000000000000000000000000000000000400000000000200002000000000000000000000000001000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000008400000000000000000000000000000000000000000000000000002004800000000000040000000010040000000000000000000004000000400000000000000000000000800000000000000000000000000000000000010000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000048000000000000000000000000004000000000000040000010000000002000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000002000000000001000000000000000000008000000000000000080002000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000480000010000000001000000100000000000000080000000000000000000000000000000000000000000000400000010000000000000000000000800000000004000000000000000000000000000000000000000000000000000000000000000000000000000008000000000004000200000000000000000000000009000000000000000000002000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check88 : PLift (factorEntryCheck row88 = true) := ⟨by decide +kernel⟩

private def row89 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (3, 1), (4, 1)], 101583, 0x80000000000000000000000000000000000000011008000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000010000000000000000000000000000000800000000000001000000000000000000000000000000200000000008000000000000000000000000000040000000000000020000000000000000000000000000000000000000000000000010000000000000020000000000000000000000040000000000000000000000000000000000000000000002000000000000000000000020000000000000100000000000000000000080000000000000400000000000000010000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000001000000000000000004000000008010000000000000000000000000000400008000000000000000000000000002000000000000000000000000000002000000400002000000000000000080000000000000000000000000000000000000010008000000000000000000000200800000000000000020000000000000000000000410800000000000000000000000000000000001080800000000000000000000000000008000020000000000000020000000000000000000000000000000000400200000000000020000000400000020000000080000000000000000000000000040000000000000000000000000000000001000004000400000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000002000004000000000001000080000000000000000000000000000000000000010000000000000000000000000400010000000000000000000000000000000000020000000000024200000000000000000000000000002000000000000000000000000000000000000000000000000000000400000000000000000000010000400000000040000000000000000000000000000000000000000000000000000000000000000000000020000000000010000000000000000000000020400000000000000000000000000000000000000000002000000000000020000040000000000000000000000000000008000000000000000000000010000000000000000000000400000000000008000000000000000000000000000000000000000000000000000000000000000000000000000010000008000000400000000000000000000000040400000000000000000002400000000000000000040000000000000000800000000000000400000000000000000000000000000000800000000000100000000000180020000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check89 : PLift (factorEntryCheck row89 = true) := ⟨by decide +kernel⟩

private def row90 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 2)], 120637, 0x10000000000000008000000000000100000000000000000000000000800001000000000000000000000000000000000000000000000000000000000000000800000000000000800000000000000000000000040000001000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000001008000000000000000000000080000000000000000000000000000000001000000000900000000100000000000000000000000000000008000000000000200000000000000000000000000000400200000000004000004000000000020000000000000000000000000000040200000000000000000800000000000000800000000000100000000000100000000000000000000000000000000200000000000000008000040000000000000000000000000010000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000100004200000000008000000000000000000000000000000000000000000000000000000000000000000001000000000000000001000000200000000000000000000000000000000000000000000000000000000000000080000000000300001000000000000000010000000000000000000000000000000000000000000000000000000000000000000000808000000000000000000000002000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000040000002000000000001800000000000000000000000000000002000000000000000800000000000000000000400000001000000000000000000000000000000002000000000000000801000000000000000000000000000000000000000000000000000000000000000000000000400000001000000000000000000020000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000008000000000000000000000000000000000000800000402000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000002000020000100000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000400000000000000000000000040000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check90 : PLift (factorEntryCheck row90 = true) := ⟨by decide +kernel⟩

private def row91 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 3)], 135599, 0x100000000000000000000000000000000000000000000000000000000000000000000000000010200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000400000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000001000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000004000000000000000000000000000084000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008800000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000010000000000000000200000000000000000000000000000000000000000000000000000000000000800⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check91 : PLift (factorEntryCheck row91 = true) := ⟨by decide +kernel⟩

private def row92 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (3, 2), (3, 3)], 132559, 0x80000000000000000000020000000000000000000000000000000000000000000000000000000010000000200008000000040000000000000000000000000000000000800000000000000000000000000000000000000000000000000080000000000000000000000000000000000000002200001000000000000000001000000000000000000000000000000000000020000040000000000000000000000000800000000000000000100008000000000000000001000000000000000000000000000000000001000000800000000000000080000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100000000000000000000000000000000000100000000000200000000000200000000000000000000000000208000000010000000000000000000000000000000000000000000080000008004000000008000000000000000800000000800000000000000000000000000000000000200080000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800100000400000000000000004000000000000000000400000000000000000000000080000000000080000000000000002000000000000000000000000000000000000000000000000000000000000002000000000000000000000002000000000000000000800000000000000000000000000000000000000000000000000000000100000000000000100000000000000000000000000000000000000000000000000000000000040000000000000000000000000001000000000000004000000000002000000000000000000000000000000000000000000000000202000000000000000400000000000000000000000000000020010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000001000000000000000400000000000000000000000000800000000000000000000000000000000000000000000004000000200000000000001000000000000000000402200004000000000004000000080000002000000000000000000000000000000000000000000000000000000000000000000000000000080000000008000020000000000000400000000004010000000000000020000200000080000000000000804000000000000000000000000000000000000000000000000000000000000000000204020000000000000010100000000000000000000000000004000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check92 : PLift (factorEntryCheck row92 = true) := ⟨by decide +kernel⟩

private def row93 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (2, 2), (3, 1)], 86455, 0x10000000000000000200000000800008000008000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000400000000000000000000000000000000200000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000010000000002000000000000000000000000000000000000000000000000000000000000020800000000000000000000000000000000000000000000000000000000000000000000000820000000000000000000000200000000000000000000000000000400000000004000000000000000000000080000000000000040000000000000000000000001000000080000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000040800000000000000000000000000000000800000000000000000000000000000000000000000000400000000000000000000000000000000080050000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000004000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000080020000000000000000000008000080000000000000000000000000000000000000000000000000000000002000000000000000200000002000000000000000000000000000000000000000000010400000000000000100000000000008000000004000000000000400000002000000000800000000000004000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000040000000000000000104000000000000000000000c00000400000000000000000000800000004000000000000000000000000020000000000000000000480000000000000000000008000000000000200000000000000000000000000000000800000000000000000000000000000000000000400100800000000000800000000000000000000000000000000000000000000000000002000000000000000000000000000000000000020080000000000040000000000000000000000000000000000000000000200001000000000000000000000000000000000000000000000080000000000000000000000000000880000000000000000000000000000000000000000000000000000000000000020400000000000000000000100000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check93 : PLift (factorEntryCheck row93 = true) := ⟨by decide +kernel⟩

private def row94 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 1), (2, 1), (2, 2), (2, 3), (3, 1)], 106151, 0x1000000000000000000000000040000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000404000000000000000000800000000000000208000000001000000000100000000200000000000000000000000100002000000000000000000000100000000000200000000480000000000000000000000010000000000000000000000000000002000000000000800000000000000100000000000080080000000080020000000000000000400001000000000000000000000000000000000000080000000000000000000201000000000000000000000000000000000000000200000000000000000000000800102004000001010000000000000000000000000000000000200000000100000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000004020000010000000001000000040000000000000000000040000000000000000000000000000000000000000000000000080020000000000000000000000000000100000800000000040004000000000000000000000000000000000000000000000000000000000420000000004000000000000000000030000000000000000000000000000000020000000000000000000000000200001000000100000000200080000000000000000000000000002000000000000000000000000000000000000000000000000200000000000000040000000000000000010000000000000000000000000000000000000000200000000000000000000000000000000000000000080000000000000000000000000000000a00800000000001000000000000000000000000000200000000000000000000000010000000000000000000000000000000402000001000000000000000200000200000000002000000000000000000000000000000000000000000000000000020000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000010000000000800000001000000000000000400000000000002000000000000000000008000000000000000000000000000000000000000080000000000000000000000000000000000000000000008000008000000000000000000000000000000880000000000001000000000800000200000000000000000000000000004000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check94 : PLift (factorEntryCheck row94 = true) := ⟨by decide +kernel⟩

private def row95 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 1), (2, 1), (2, 2), (2, 3), (3, 2)], 118563, 0x1040000000000000000000000000000000000000000800000040000000000000000000000000000000000000000000000000000000000000800000000000000000000000080000010000000000000000000000000000000000000000000000000000020000000000000400000000000000000000000010000400000000100000000000001000000000000000000000000400000000000000000000000000000000000000000000000080000000000000000000000000000000000000001000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000402000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000001100040000000000000000000000000000000000000000000000000000000000000080000000000000202000000000800000000000000000008000008800000000000000000000200000000008000000000000000000000000000008000000000000000000000000400000000000000000000000200000000000080010000000000000000000008000000000000000000000002000000000000000000000000080000000000000200000000010000000000000000000008000000000000000000000000000020900000000000000020000000000000000000000001000000000000004000000000000000000000040000000000000000000000000000000000000000000000200000000000000000000000200000000000000000000200000000000000000000000000000200000000000000000000000000000000100000000000000208000000000000000080000000200000000000000000000000000000100000000200000000000000000000000000080000000001000000000000100000000000000000000000000010000000000000000000000000000000000000000000000002000000000000000400000000000000000000000100000000001000000000000004000200000000000000000040000000800000000000000000000000000000000000000000000000000000000000004000000000000000000000040000000000000000000000000000000000004000000000000000000000000800000000000000000001000000000000000000000800000000000000000000000000200000000000000000000000000000000000000000000000000000000410000000000000000000000000000000000000000000400000000000000000000000000080000000000400000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check95 : PLift (factorEntryCheck row95 = true) := ⟨by decide +kernel⟩

private def row96 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 1), (2, 1), (2, 2), (2, 3), (3, 3)], 131451, 0x4000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000040010000000000000000000004000000000000000000000000000000000000000000000000000000000000004000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080400000000000000000000000000000000000000000000000000000000000200000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000004000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000040000000000000000000010000000000000000002000000000000000000000000000000000000000000000000000000000000000000008000000000000010000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check96 : PLift (factorEntryCheck row96 = true) := ⟨by decide +kernel⟩

private def row97 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 1), (2, 1), (2, 2), (3, 1), (4, 1)], 102549, 0x4000000000100000000000000000000000000400000000000000000000001800000000000000000020000004400080000000000000000000000000000000000000000000000000000000080000000000000002000000000000000000000000000000000000000000000000000000400100000000000000002000000000000000000000080000000000000000000000000000000000000000002000000000000000000000000000000000000000000080008000000000000000002000000000000020000000000000000000000000000000000000000000000000000000000000000800001001000001000000000000000000008000002000000000000000000000000000000000000000000000000000001000000000000000002000000000000000000000000000000000000000000000000000000000000000080002000000000001000000040000800000000000000000000000400000000000002000000000000000000000000000000000000000200000000000000000000000000000000000000000010100000000000009080010001000000001000000000000000000000000000000000000002000000000000000000000000000000020800400400000000000000040000000100000000000000000000000000080000000100000000400000000000000000000000000000000000000000000000000000000000000002000000020000080000000000000000000000000000000000000000000000200000000000000000000040000000000000000000440000200000000000000000000001000000000000000000020000000000000000000000000000000000000000000000000000804000000000000000000000000000400000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000004000800000000000000000000000020000001000000000000000000000001000000000000000000000000800000000000000010000000400000000020000000000000200000000000000020000000000000000000080000000000000000000000000000000000000000400400000000010000000010000000000000000000800000000000000000400000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000002000000000008000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000200000000000000000040000000000000000000000004000000000000000000000000010002400000000100000000004000000000000000000000000000000000000000000000000000001000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check97 : PLift (factorEntryCheck row97 = true) := ⟨by decide +kernel⟩

private def row98 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2), (4, 1)], 115133, 0x8040200000000000000010000000000000100000000000000200000040008000000020000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000004000000000000000000000010000000000000000000000000000000000000000000000000101000000000000000000000000014000000000000000000000000008000020000000000400000040000000000000000000000002000000000000020800000000000004000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000010010000000000000000000000000000000000004001000000000000040000000000000000000000000000000000000000040000000000000000040000000000000000000000000000000000200000000000000000000000001000000000000020000000000000000000000000000000000000000000000a0000000000000000100000000000000000000000000002000000000000008004000004000000000000000000000000000000000000000002000000000400000001000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000004000000000000000000000000002000000000000000000000000000000400000000000080000020000000000400000002000000000000000000000000000000000000000200010000020000000000000000000000000000000000000000200000000000000000040000000000000000000000000000000000000000000000000000000000000000000040000000000000000002000100040004000000000000008000000000100000000000800000000400000000000000000000000000000000020000000000000000000000000000000000000000500000000000000000000000000000800000000000080000000000000000000000000000000000000000000000000000000200000000000000000000000000000080000000002000000000000000000000000400000000000000000000000000000200000200000000000000020040000000000000000000000000000800000000000000000000000000000000000000000000c00000000000000002000000000000000000000000000000000000000001000000000000000000000000000000000008000002008000000000000000100000000000000000000000040000000000000401000000000000004000000000000000000000000100000000000000000000000000100100000000000000002000000000001000000000000001000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check98 : PLift (factorEntryCheck row98 = true) := ⟨by decide +kernel⟩

private def row99 : FactorEntry :=
  ⟨[(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], 104863, 0x4000000000000000000000000000000000000000000080000000000000010000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000020000000000000000000000000000000000000000000000000000002000002000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000040000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000004000000040000000000000000000040000000000000000000000000000000000200000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000200000000000000000000000000000000000000000000000000000000000000010020000000000000000000000000000000000000000000000000000100000000000000800000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000200000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check99 : PLift (factorEntryCheck row99 = true) := ⟨by decide +kernel⟩

private def row100 : FactorEntry :=
  ⟨[(0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (1, 3), (2, 1)], 80725, 0x80000000000000000000000000000000000004000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000020000000000000000000100000000000000040000000000004100000000000000000000000000000000000000210000000001000000000002000000000000000000000000000000000000000040000000000000000000000000040000000000000000000000000000000000000000000000000000000000000008000100010010000000000000010040000000100000000000000000000000000000000000000000000000000000000000000000000000000000000080000001000000000000000000800000010000000000000000000000000000000400000000001000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080008000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000200000000000400000001000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000001000080000000000010000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000800000000000000000000000000000000000010000000200000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000001000000000000000000000000000000001000080000000000000000000000000000000002000000000000000000000000000020000000000200000000000000000000000000000000800000000000000000000000000000000000000000000000000000020100000000000080000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000004000010000000000000000000000400000400000000000000000008000000000020000000000000000000000000000000000000000000000000000000000801800000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000004000000000000008000100000000200000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000100000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check100 : PLift (factorEntryCheck row100 = true) := ⟨by decide +kernel⟩

private def row101 : FactorEntry :=
  ⟨[(0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (2, 1)], 96721, 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000020000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000800000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000040000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000400000000000000000000000000000000000000000000040000000000000800000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check101 : PLift (factorEntryCheck row101 = true) := ⟨by decide +kernel⟩

private def row102 : FactorEntry :=
  ⟨[(0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (2, 2)], 93321, 0x40000000000000000000000000000000000000000000000000000000000000000000000800800000000000800000000000000000000000000000000000000000000000004000000000000100000000000000000000000000000000000001000000800000000000004000000200000000000000000000000000000000010200000001000000000004002000000000000000004000000000000000000000000000000000004000000000000000080000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000800000000000000000000000000000000000000000800000000000000000000000000008000000000000008000000000020000200000000000000000000000000000004000000000000000004000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800004001000010000000000000000000000000200000000000000000002000000000000000000000000000000004000000000000000004000010000000000000080000000000000000008000000010000008000008000000000000008000000000001000000010000000000000000004000000110000000000000080000000000000000000000000000100000010001000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000001000000000800000000000000080000000000000000000000000000000000000000000000004000000800000000000000000000000000000100000000000000000000000000000000000000000000000000000000000400000000000000000000000000000080100000000000000800000000000000000000000000000000000000000000000000010000000000002120000000001010000000800000000000000000000000200000000000000000000000000000000000000002000000000000000100000000010000001000000000400000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000400000020000400000000000000000000000000000000100000000000000000000000001000000000000000100008000004000000181000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check102 : PLift (factorEntryCheck row102 = true) := ⟨by decide +kernel⟩

private def row103 : FactorEntry :=
  ⟨[(0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (2, 3)], 104051, 0x80000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000002000000000000000000002000000000000000000000000000000200000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000040000000000000000000800000000000000000000002000000000000000000000000000000000020000000000000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check103 : PLift (factorEntryCheck row103 = true) := ⟨by decide +kernel⟩

private def row104 : FactorEntry :=
  ⟨[(0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (2, 1), (3, 1)], 84193, 0x40000040000000000000000000000000000000000010000000000000000000000400000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000004000000000000000000000000000000000000400000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000008400000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000080000000000000000000004000000000000000000000008000000000000000000008000000000000000000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check104 : PLift (factorEntryCheck row104 = true) := ⟨by decide +kernel⟩

private def row105 : FactorEntry :=
  ⟨[(0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (2, 2), (3, 2)], 87345, 0x400000100000000000000000000000400000000000000000000000000800000000000000000008000000000000000000000000000000000000000000000002000000000000000000000000000000000008100000000000000000000000000000000000000000000000000000000000010001000000010000000000000000000000000002000000000000000000000000040000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010004004000000000000400000000000000000020000000000000000040000000010040000000000000040000000000000000000000000000004000000000000000000100000000100000000000000002000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000081000000800000000000010000000000000000000000000000000000000100000000000000000000000000000000400000000000000000000040000800000000000000000000000000000200000000000000400000000200000000000800000000000200000000040000000000000000000000000000000000000000000020000000000000000000000000000000008000001010000000000010000000000000100004000000000000000000000000001000000000000000000000000000000000000100040000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000040000000200000000000000000000200000440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000010000000000000000000000004000400000000000000000000000000000100010000020000000000000000010000000000000000000000000000004000000000000000000000000800000000000000040000020000000000000000000000000000000000200000001000000000040000000000000000010000000000000000000000000400000000000000000000000000200000000000000100000000000000000000000000000000000000000000000000000002000000000000000000000000000000010000001000000000000020000000000000000080000000000000000000000000000000000000000000000000000000000020000010800000020000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000100000000080000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check105 : PLift (factorEntryCheck row105 = true) := ⟨by decide +kernel⟩

private def row106 : FactorEntry :=
  ⟨[(0, 1), (1, 0), (1, 1), (1, 2), (2, 2), (2, 3), (3, 2)], 96937, 0x8000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000080000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000080000000000000000100000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000004000000000000800000000080000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check106 : PLift (factorEntryCheck row106 = true) := ⟨by decide +kernel⟩

private def row107 : FactorEntry :=
  ⟨[(0, 1), (1, 1), (2, 0), (2, 1), (2, 2), (3, 1), (4, 1)], 86957, 0x2000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def check107 : PLift (factorEntryCheck row107 = true) := ⟨by decide +kernel⟩

private def allRows : List FactorEntry := [
  row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39, row40, row41, row42, row43, row44, row45, row46, row47, row48, row49, row50, row51, row52, row53, row54, row55, row56, row57, row58, row59, row60, row61, row62, row63, row64, row65, row66, row67, row68, row69, row70, row71, row72, row73, row74, row75, row76, row77, row78, row79, row80, row81, row82, row83, row84, row85, row86, row87, row88, row89, row90, row91, row92, row93, row94, row95, row96, row97, row98, row99, row100, row101, row102, row103, row104, row105, row106, row107
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem allRowsGood : allRows.all factorEntryCheck = true := by
  simp only [allRows, List.all_cons, List.all_nil, check0.down, check1.down, check2.down, check3.down, check4.down, check5.down, check6.down, check7.down, check8.down, check9.down, check10.down, check11.down, check12.down, check13.down, check14.down, check15.down, check16.down, check17.down, check18.down, check19.down, check20.down, check21.down, check22.down, check23.down, check24.down, check25.down, check26.down, check27.down, check28.down, check29.down, check30.down, check31.down, check32.down, check33.down, check34.down, check35.down, check36.down, check37.down, check38.down, check39.down, check40.down, check41.down, check42.down, check43.down, check44.down, check45.down, check46.down, check47.down, check48.down, check49.down, check50.down, check51.down, check52.down, check53.down, check54.down, check55.down, check56.down, check57.down, check58.down, check59.down, check60.down, check61.down, check62.down, check63.down, check64.down, check65.down, check66.down, check67.down, check68.down, check69.down, check70.down, check71.down, check72.down, check73.down, check74.down, check75.down, check76.down, check77.down, check78.down, check79.down, check80.down, check81.down, check82.down, check83.down, check84.down, check85.down, check86.down, check87.down, check88.down, check89.down, check90.down, check91.down, check92.down, check93.down, check94.down, check95.down, check96.down, check97.down, check98.down, check99.down, check100.down, check101.down, check102.down, check103.down, check104.down, check105.down, check106.down, check107.down, Bool.and_true]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def countGood : PLift (tenthMask (allRows.map FactorEntry.mask) = 0) :=
  ⟨by decide +kernel⟩

private def growth0 : List GrowthEntry := [
  ⟨[(0, 0)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 0⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 0⟩,
    ⟨(0, 1), (false, false, false), (0, 0), 0⟩,
    ⟨(1, 0), (true, false, false), (0, 0), 0⟩]⟩
]

private def growth1 : List GrowthEntry := [
  ⟨[(0, 0), (0, 1)], [
    ⟨(-1, 0), (false, true, false), (0, 0), 1⟩,
    ⟨(-1, 1), (false, true, true), (0, 1), 1⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 0⟩,
    ⟨(0, 2), (false, false, false), (0, 0), 0⟩,
    ⟨(1, 0), (false, false, false), (0, 0), 1⟩,
    ⟨(1, 1), (false, false, true), (0, 1), 1⟩]⟩
]

private def growth2 : List GrowthEntry := [
  ⟨[(0, 0), (0, 1), (0, 2)], [
    ⟨(-1, 0), (false, true, false), (0, 0), 1⟩,
    ⟨(-1, 1), (false, true, false), (0, 0), 2⟩,
    ⟨(-1, 2), (false, true, true), (0, 2), 1⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 0⟩,
    ⟨(0, 3), (false, false, false), (0, 0), 0⟩,
    ⟨(1, 0), (false, false, false), (0, 0), 1⟩,
    ⟨(1, 1), (false, false, false), (0, 0), 2⟩,
    ⟨(1, 2), (false, false, true), (0, 2), 1⟩]⟩,
  ⟨[(0, 0), (0, 1), (1, 0)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 2⟩,
    ⟨(-1, 1), (true, false, true), (0, 1), 4⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 2⟩,
    ⟨(0, 2), (false, false, false), (0, 0), 1⟩,
    ⟨(1, -1), (false, false, true), (0, 1), 4⟩,
    ⟨(1, 1), (false, false, false), (0, 0), 3⟩,
    ⟨(2, 0), (true, false, false), (0, 0), 1⟩]⟩
]

private def growth3 : List GrowthEntry := [
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3)], [
    ⟨(-1, 0), (false, true, false), (0, 0), 1⟩,
    ⟨(-1, 1), (false, true, false), (0, 0), 2⟩,
    ⟨(-1, 2), (false, true, true), (0, 3), 2⟩,
    ⟨(-1, 3), (false, true, true), (0, 3), 1⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 0⟩,
    ⟨(0, 4), (false, false, false), (0, 0), 0⟩,
    ⟨(1, 0), (false, false, false), (0, 0), 1⟩,
    ⟨(1, 1), (false, false, false), (0, 0), 2⟩,
    ⟨(1, 2), (false, false, true), (0, 3), 2⟩,
    ⟨(1, 3), (false, false, true), (0, 3), 1⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (1, 0)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 6⟩,
    ⟨(-1, 1), (true, false, true), (0, 1), 8⟩,
    ⟨(-1, 2), (true, false, true), (0, 1), 10⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 2⟩,
    ⟨(0, 3), (false, false, false), (0, 0), 1⟩,
    ⟨(1, -1), (false, false, true), (0, 2), 7⟩,
    ⟨(1, 1), (false, false, false), (0, 0), 3⟩,
    ⟨(1, 2), (false, false, false), (0, 0), 4⟩,
    ⟨(2, 0), (false, false, false), (0, 0), 5⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (1, 1)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 8⟩,
    ⟨(-1, 1), (false, false, false), (1, 0), 11⟩,
    ⟨(-1, 2), (true, true, false), (2, 1), 8⟩,
    ⟨(0, -1), (false, false, true), (0, 2), 2⟩,
    ⟨(0, 3), (false, false, false), (0, 0), 2⟩,
    ⟨(1, 0), (false, false, false), (0, 0), 3⟩,
    ⟨(1, 2), (false, false, true), (0, 2), 3⟩,
    ⟨(2, 1), (false, false, false), (0, 0), 6⟩]⟩,
  ⟨[(0, 0), (0, 1), (1, 0), (1, 1)], [
    ⟨(-1, 0), (true, false, true), (0, 1), 3⟩,
    ⟨(-1, 1), (true, true, true), (1, 1), 3⟩,
    ⟨(0, -1), (false, false, true), (0, 1), 3⟩,
    ⟨(0, 2), (false, false, false), (0, 0), 3⟩,
    ⟨(1, -1), (false, true, true), (1, 1), 3⟩,
    ⟨(1, 2), (false, true, false), (1, 0), 3⟩,
    ⟨(2, 0), (true, false, false), (0, 0), 3⟩,
    ⟨(2, 1), (true, true, false), (1, 0), 3⟩]⟩,
  ⟨[(0, 0), (0, 1), (1, 1), (1, 2)], [
    ⟨(-1, 0), (false, true, true), (1, 2), 9⟩,
    ⟨(-1, 1), (false, true, true), (1, 2), 8⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 7⟩,
    ⟨(0, 2), (false, false, true), (0, 2), 3⟩,
    ⟨(1, 0), (false, true, false), (1, 0), 3⟩,
    ⟨(1, 3), (false, true, true), (1, 3), 7⟩,
    ⟨(2, 1), (false, false, false), (0, 0), 8⟩,
    ⟨(2, 2), (false, false, false), (0, 0), 9⟩]⟩
]

private def growth4 : List GrowthEntry := [
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], [
    ⟨(-1, 0), (false, true, false), (0, 0), 1⟩,
    ⟨(-1, 1), (false, true, false), (0, 0), 2⟩,
    ⟨(-1, 2), (false, true, false), (0, 0), 3⟩,
    ⟨(-1, 3), (false, true, true), (0, 4), 2⟩,
    ⟨(-1, 4), (false, true, true), (0, 4), 1⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 0⟩,
    ⟨(0, 5), (false, false, false), (0, 0), 0⟩,
    ⟨(1, 0), (false, false, false), (0, 0), 1⟩,
    ⟨(1, 1), (false, false, false), (0, 0), 2⟩,
    ⟨(1, 2), (false, false, false), (0, 0), 3⟩,
    ⟨(1, 3), (false, false, true), (0, 4), 2⟩,
    ⟨(1, 4), (false, false, true), (0, 4), 1⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 0)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 18⟩,
    ⟨(-1, 1), (true, false, true), (0, 1), 29⟩,
    ⟨(-1, 2), (true, false, true), (0, 1), 31⟩,
    ⟨(-1, 3), (true, false, true), (0, 1), 32⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 2⟩,
    ⟨(0, 4), (false, false, false), (0, 0), 1⟩,
    ⟨(1, -1), (false, false, true), (0, 3), 10⟩,
    ⟨(1, 1), (false, false, false), (0, 0), 4⟩,
    ⟨(1, 2), (false, false, false), (0, 0), 5⟩,
    ⟨(1, 3), (false, false, false), (0, 0), 6⟩,
    ⟨(2, 0), (false, false, false), (0, 0), 7⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 1)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 29⟩,
    ⟨(-1, 1), (false, false, false), (1, 0), 33⟩,
    ⟨(-1, 2), (false, false, true), (1, 3), 34⟩,
    ⟨(-1, 3), (true, true, false), (3, 1), 31⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 3⟩,
    ⟨(0, 4), (false, false, false), (0, 0), 2⟩,
    ⟨(1, 0), (false, false, false), (0, 0), 4⟩,
    ⟨(1, 2), (false, false, false), (0, 0), 8⟩,
    ⟨(1, 3), (false, false, true), (0, 3), 5⟩,
    ⟨(2, 1), (false, false, false), (0, 0), 9⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)], [
    ⟨(-1, 0), (true, false, true), (0, 1), 13⟩,
    ⟨(-1, 1), (false, true, false), (1, 0), 23⟩,
    ⟨(-1, 2), (false, true, false), (1, 0), 24⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 8⟩,
    ⟨(0, 3), (false, false, false), (0, 0), 4⟩,
    ⟨(1, -1), (false, false, true), (0, 2), 16⟩,
    ⟨(1, 2), (false, false, false), (0, 0), 11⟩,
    ⟨(2, 0), (false, false, false), (0, 0), 12⟩,
    ⟨(2, 1), (false, false, false), (0, 0), 13⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (1, 0), (1, 2)], [
    ⟨(-1, 0), (true, false, true), (0, 1), 17⟩,
    ⟨(-1, 1), (true, false, true), (0, 1), 28⟩,
    ⟨(-1, 2), (true, true, true), (2, 1), 17⟩,
    ⟨(0, -1), (false, false, true), (0, 2), 5⟩,
    ⟨(0, 3), (false, false, false), (0, 0), 5⟩,
    ⟨(1, -1), (false, false, true), (0, 2), 14⟩,
    ⟨(1, 1), (false, false, false), (0, 0), 11⟩,
    ⟨(1, 3), (false, false, false), (0, 0), 14⟩,
    ⟨(2, 0), (false, false, false), (0, 0), 15⟩,
    ⟨(2, 2), (false, false, true), (0, 2), 15⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 9⟩,
    ⟨(-1, 1), (true, false, true), (0, 2), 20⟩,
    ⟨(-1, 2), (true, false, true), (0, 2), 22⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 9⟩,
    ⟨(0, 3), (false, false, false), (0, 0), 7⟩,
    ⟨(1, -1), (false, false, true), (0, 2), 20⟩,
    ⟨(1, 1), (false, false, false), (0, 0), 12⟩,
    ⟨(1, 2), (false, false, false), (0, 0), 15⟩,
    ⟨(2, -1), (false, false, true), (0, 2), 22⟩,
    ⟨(2, 1), (true, false, false), (0, 0), 15⟩,
    ⟨(3, 0), (true, false, false), (0, 0), 7⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (1, 1), (2, 1)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 25⟩,
    ⟨(-1, 1), (true, false, false), (0, 1), 33⟩,
    ⟨(-1, 2), (true, true, false), (2, 1), 25⟩,
    ⟨(0, -1), (false, false, true), (0, 2), 9⟩,
    ⟨(0, 3), (false, false, false), (0, 0), 9⟩,
    ⟨(1, 0), (false, false, false), (0, 0), 13⟩,
    ⟨(1, 2), (false, false, true), (0, 2), 13⟩,
    ⟨(2, 0), (false, false, false), (0, 0), 17⟩,
    ⟨(2, 2), (false, false, true), (0, 2), 17⟩,
    ⟨(3, 1), (false, false, false), (0, 0), 18⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (1, 2), (1, 3)], [
    ⟨(-1, 0), (false, true, true), (1, 3), 27⟩,
    ⟨(-1, 1), (false, true, true), (1, 3), 26⟩,
    ⟨(-1, 2), (false, true, true), (1, 3), 25⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 10⟩,
    ⟨(0, 3), (false, false, true), (0, 3), 4⟩,
    ⟨(1, 0), (false, false, false), (0, 0), 14⟩,
    ⟨(1, 1), (false, false, false), (0, 0), 16⟩,
    ⟨(1, 4), (false, false, false), (0, 0), 19⟩,
    ⟨(2, 2), (false, false, false), (0, 0), 20⟩,
    ⟨(2, 3), (false, false, false), (0, 0), 21⟩]⟩,
  ⟨[(0, 0), (0, 1), (1, 1), (1, 2), (2, 1)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 26⟩,
    ⟨(-1, 1), (true, false, false), (0, 1), 34⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 20⟩,
    ⟨(0, 2), (false, false, true), (0, 2), 13⟩,
    ⟨(1, 0), (false, false, false), (0, 0), 23⟩,
    ⟨(1, 3), (false, false, false), (0, 0), 25⟩,
    ⟨(2, 0), (false, false, false), (0, 0), 28⟩,
    ⟨(2, 2), (true, true, true), (2, 2), 24⟩,
    ⟨(3, 1), (false, false, false), (0, 0), 29⟩]⟩,
  ⟨[(0, 0), (0, 1), (1, 1), (1, 2), (2, 2)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 30⟩,
    ⟨(-1, 1), (true, true, true), (2, 2), 26⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 21⟩,
    ⟨(0, 2), (false, false, true), (0, 2), 12⟩,
    ⟨(1, 0), (false, false, false), (0, 0), 24⟩,
    ⟨(1, 3), (false, false, false), (0, 0), 26⟩,
    ⟨(2, 1), (true, true, true), (2, 2), 24⟩,
    ⟨(2, 3), (false, false, false), (0, 0), 30⟩,
    ⟨(3, 2), (true, true, true), (2, 3), 21⟩]⟩,
  ⟨[(0, 0), (0, 1), (1, 1), (2, 1), (2, 2)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 27⟩,
    ⟨(-1, 1), (false, true, true), (2, 2), 31⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 22⟩,
    ⟨(0, 2), (false, false, true), (0, 2), 17⟩,
    ⟨(1, 0), (true, false, false), (0, 0), 24⟩,
    ⟨(1, 2), (true, true, true), (2, 2), 24⟩,
    ⟨(2, 0), (false, true, false), (2, 0), 17⟩,
    ⟨(2, 3), (false, true, true), (2, 3), 22⟩,
    ⟨(3, 1), (false, false, false), (0, 0), 31⟩,
    ⟨(3, 2), (true, true, true), (2, 3), 27⟩]⟩,
  ⟨[(0, 1), (1, 0), (1, 1), (1, 2), (2, 1)], [
    ⟨(-1, 1), (true, false, true), (0, 2), 33⟩,
    ⟨(0, 0), (false, false, false), (0, 0), 23⟩,
    ⟨(0, 2), (false, false, true), (0, 2), 23⟩,
    ⟨(1, -1), (false, false, true), (0, 2), 33⟩,
    ⟨(1, 3), (false, false, false), (0, 0), 33⟩,
    ⟨(2, 0), (false, true, false), (2, 0), 23⟩,
    ⟨(2, 2), (false, true, true), (2, 2), 23⟩,
    ⟨(3, 1), (true, false, false), (0, 0), 33⟩]⟩
]

private def growth5 : List GrowthEntry := [
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5)], [
    ⟨(-1, 0), (false, true, false), (0, 0), 1⟩,
    ⟨(-1, 1), (false, true, false), (0, 0), 2⟩,
    ⟨(-1, 2), (false, true, false), (0, 0), 3⟩,
    ⟨(-1, 3), (false, true, true), (0, 5), 3⟩,
    ⟨(-1, 4), (false, true, true), (0, 5), 2⟩,
    ⟨(-1, 5), (false, true, true), (0, 5), 1⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 0⟩,
    ⟨(0, 6), (false, false, false), (0, 0), 0⟩,
    ⟨(1, 0), (false, false, false), (0, 0), 1⟩,
    ⟨(1, 1), (false, false, false), (0, 0), 2⟩,
    ⟨(1, 2), (false, false, false), (0, 0), 3⟩,
    ⟨(1, 3), (false, false, true), (0, 5), 3⟩,
    ⟨(1, 4), (false, false, true), (0, 5), 2⟩,
    ⟨(1, 5), (false, false, true), (0, 5), 1⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 54⟩,
    ⟨(-1, 1), (true, false, true), (0, 1), 89⟩,
    ⟨(-1, 2), (true, false, true), (0, 1), 97⟩,
    ⟨(-1, 3), (true, false, true), (0, 1), 98⟩,
    ⟨(-1, 4), (true, false, true), (0, 1), 99⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 2⟩,
    ⟨(0, 5), (false, false, false), (0, 0), 1⟩,
    ⟨(1, -1), (false, false, true), (0, 4), 13⟩,
    ⟨(1, 1), (false, false, false), (0, 0), 4⟩,
    ⟨(1, 2), (false, false, false), (0, 0), 5⟩,
    ⟨(1, 3), (false, false, false), (0, 0), 6⟩,
    ⟨(1, 4), (false, false, false), (0, 0), 7⟩,
    ⟨(2, 0), (false, false, false), (0, 0), 8⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 89⟩,
    ⟨(-1, 1), (false, false, false), (1, 0), 101⟩,
    ⟨(-1, 2), (false, true, false), (1, 0), 102⟩,
    ⟨(-1, 3), (false, false, true), (1, 4), 103⟩,
    ⟨(-1, 4), (true, true, false), (4, 1), 98⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 3⟩,
    ⟨(0, 5), (false, false, false), (0, 0), 2⟩,
    ⟨(1, 0), (false, false, false), (0, 0), 4⟩,
    ⟨(1, 2), (false, false, false), (0, 0), 9⟩,
    ⟨(1, 3), (false, false, false), (0, 0), 10⟩,
    ⟨(1, 4), (false, false, true), (0, 4), 6⟩,
    ⟨(2, 1), (false, false, false), (0, 0), 11⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 2)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 97⟩,
    ⟨(-1, 1), (false, false, false), (1, 0), 102⟩,
    ⟨(-1, 2), (true, false, false), (0, 1), 107⟩,
    ⟨(-1, 3), (false, false, true), (1, 4), 102⟩,
    ⟨(-1, 4), (true, true, false), (4, 1), 97⟩,
    ⟨(0, -1), (false, false, true), (0, 4), 3⟩,
    ⟨(0, 5), (false, false, false), (0, 0), 3⟩,
    ⟨(1, 0), (false, false, false), (0, 0), 5⟩,
    ⟨(1, 1), (false, false, false), (0, 0), 9⟩,
    ⟨(1, 3), (false, false, true), (0, 4), 9⟩,
    ⟨(1, 4), (false, false, true), (0, 4), 5⟩,
    ⟨(2, 2), (false, false, false), (0, 0), 12⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1)], [
    ⟨(-1, 0), (true, false, true), (0, 1), 38⟩,
    ⟨(-1, 1), (false, true, false), (1, 0), 70⟩,
    ⟨(-1, 2), (false, true, false), (1, 0), 71⟩,
    ⟨(-1, 3), (false, true, false), (1, 0), 72⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 9⟩,
    ⟨(0, 4), (false, false, false), (0, 0), 4⟩,
    ⟨(1, -1), (false, false, true), (0, 3), 29⟩,
    ⟨(1, 2), (false, false, false), (0, 0), 14⟩,
    ⟨(1, 3), (false, false, false), (0, 0), 15⟩,
    ⟨(2, 0), (false, false, false), (0, 0), 16⟩,
    ⟨(2, 1), (false, false, false), (0, 0), 17⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 2)], [
    ⟨(-1, 0), (true, false, true), (0, 1), 51⟩,
    ⟨(-1, 1), (true, false, true), (0, 1), 85⟩,
    ⟨(-1, 2), (true, false, true), (0, 1), 93⟩,
    ⟨(-1, 3), (true, true, false), (3, 1), 88⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 10⟩,
    ⟨(0, 4), (false, false, false), (0, 0), 5⟩,
    ⟨(1, -1), (false, false, true), (0, 3), 25⟩,
    ⟨(1, 1), (false, false, false), (0, 0), 14⟩,
    ⟨(1, 3), (false, false, true), (0, 3), 15⟩,
    ⟨(2, 0), (false, false, false), (0, 0), 18⟩,
    ⟨(2, 2), (false, false, false), (0, 0), 19⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 3)], [
    ⟨(-1, 0), (true, false, true), (0, 1), 53⟩,
    ⟨(-1, 1), (true, false, true), (0, 1), 87⟩,
    ⟨(-1, 2), (true, true, true), (3, 1), 87⟩,
    ⟨(-1, 3), (true, true, true), (3, 1), 53⟩,
    ⟨(0, -1), (false, false, true), (0, 3), 6⟩,
    ⟨(0, 4), (false, false, false), (0, 0), 6⟩,
    ⟨(1, -1), (false, false, true), (0, 3), 20⟩,
    ⟨(1, 1), (false, false, false), (0, 0), 15⟩,
    ⟨(1, 2), (false, false, true), (0, 3), 15⟩,
    ⟨(1, 4), (false, false, false), (0, 0), 20⟩,
    ⟨(2, 0), (false, false, false), (0, 0), 21⟩,
    ⟨(2, 3), (false, false, true), (0, 3), 21⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 28⟩,
    ⟨(-1, 1), (true, false, true), (0, 2), 60⟩,
    ⟨(-1, 2), (true, false, true), (0, 2), 64⟩,
    ⟨(-1, 3), (true, false, true), (0, 2), 66⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 11⟩,
    ⟨(0, 4), (false, false, false), (0, 0), 8⟩,
    ⟨(1, -1), (false, false, true), (0, 3), 31⟩,
    ⟨(1, 1), (false, false, false), (0, 0), 16⟩,
    ⟨(1, 2), (false, false, false), (0, 0), 18⟩,
    ⟨(1, 3), (false, false, false), (0, 0), 21⟩,
    ⟨(2, -1), (false, false, true), (0, 3), 33⟩,
    ⟨(2, 1), (false, false, false), (0, 0), 22⟩,
    ⟨(3, 0), (false, false, false), (0, 0), 23⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 86⟩,
    ⟨(-1, 1), (false, true, false), (1, 0), 100⟩,
    ⟨(-1, 2), (false, true, true), (1, 3), 100⟩,
    ⟨(-1, 3), (true, true, false), (3, 1), 86⟩,
    ⟨(0, -1), (false, false, true), (0, 3), 9⟩,
    ⟨(0, 4), (false, false, false), (0, 0), 9⟩,
    ⟨(1, 0), (false, false, false), (0, 0), 14⟩,
    ⟨(1, 3), (false, false, true), (0, 3), 14⟩,
    ⟨(2, 1), (false, false, false), (0, 0), 24⟩,
    ⟨(2, 2), (false, false, true), (0, 3), 24⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (2, 1)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 82⟩,
    ⟨(-1, 1), (false, false, false), (1, 0), 104⟩,
    ⟨(-1, 2), (false, false, true), (1, 3), 105⟩,
    ⟨(-1, 3), (true, true, false), (3, 1), 94⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 12⟩,
    ⟨(0, 4), (false, false, false), (0, 0), 11⟩,
    ⟨(1, 0), (false, false, false), (0, 0), 17⟩,
    ⟨(1, 2), (false, false, false), (0, 0), 24⟩,
    ⟨(1, 3), (false, false, true), (0, 3), 19⟩,
    ⟨(2, 0), (false, false, false), (0, 0), 26⟩,
    ⟨(2, 2), (false, false, false), (0, 0), 27⟩,
    ⟨(3, 1), (false, false, false), (0, 0), 28⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 3), (1, 4)], [
    ⟨(-1, 0), (false, true, true), (1, 4), 78⟩,
    ⟨(-1, 1), (false, true, true), (1, 4), 77⟩,
    ⟨(-1, 2), (false, true, true), (1, 4), 76⟩,
    ⟨(-1, 3), (false, true, true), (1, 4), 75⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 13⟩,
    ⟨(0, 4), (false, false, true), (0, 4), 4⟩,
    ⟨(1, 0), (false, false, false), (0, 0), 20⟩,
    ⟨(1, 1), (false, false, false), (0, 0), 25⟩,
    ⟨(1, 2), (false, false, false), (0, 0), 29⟩,
    ⟨(1, 5), (false, false, false), (0, 0), 30⟩,
    ⟨(2, 3), (false, false, false), (0, 0), 31⟩,
    ⟨(2, 4), (false, false, false), (0, 0), 32⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)], [
    ⟨(-1, 0), (false, true, false), (1, 0), 35⟩,
    ⟨(-1, 1), (false, true, false), (1, 0), 36⟩,
    ⟨(-1, 2), (false, true, true), (1, 2), 35⟩,
    ⟨(0, -1), (false, false, true), (0, 2), 14⟩,
    ⟨(0, 3), (false, false, false), (0, 0), 14⟩,
    ⟨(1, -1), (false, true, true), (1, 2), 14⟩,
    ⟨(1, 3), (false, true, false), (1, 0), 14⟩,
    ⟨(2, 0), (false, false, false), (0, 0), 35⟩,
    ⟨(2, 1), (false, false, false), (0, 0), 36⟩,
    ⟨(2, 2), (false, false, true), (0, 2), 35⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 24⟩,
    ⟨(-1, 1), (true, false, true), (0, 2), 46⟩,
    ⟨(-1, 2), (true, false, true), (0, 2), 48⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 24⟩,
    ⟨(0, 3), (false, false, false), (0, 0), 16⟩,
    ⟨(1, -1), (false, false, true), (0, 2), 46⟩,
    ⟨(1, 2), (false, false, false), (0, 0), 35⟩,
    ⟨(2, -1), (false, false, true), (0, 2), 48⟩,
    ⟨(2, 1), (true, false, false), (0, 0), 35⟩,
    ⟨(3, 0), (true, false, false), (0, 0), 16⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 1)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 45⟩,
    ⟨(-1, 1), (true, false, false), (0, 1), 100⟩,
    ⟨(-1, 2), (true, true, false), (2, 1), 80⟩,
    ⟨(0, -1), (false, false, true), (0, 2), 24⟩,
    ⟨(0, 3), (false, false, false), (0, 0), 17⟩,
    ⟨(1, -1), (false, false, true), (0, 2), 45⟩,
    ⟨(1, 2), (false, false, false), (0, 0), 36⟩,
    ⟨(2, 0), (true, false, false), (0, 0), 35⟩,
    ⟨(2, 2), (false, false, false), (0, 0), 37⟩,
    ⟨(3, 1), (false, false, false), (0, 0), 38⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (1, 3)], [
    ⟨(-1, 0), (true, false, true), (0, 1), 50⟩,
    ⟨(-1, 1), (false, true, true), (1, 3), 69⟩,
    ⟨(-1, 2), (false, true, true), (1, 3), 68⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 25⟩,
    ⟨(0, 3), (false, false, true), (0, 3), 15⟩,
    ⟨(1, -1), (false, true, false), (1, 1), 67⟩,
    ⟨(1, 1), (false, true, false), (1, 0), 14⟩,
    ⟨(1, 4), (false, true, true), (1, 4), 34⟩,
    ⟨(2, 0), (false, false, false), (0, 0), 39⟩,
    ⟨(2, 2), (false, false, false), (0, 0), 40⟩,
    ⟨(2, 3), (false, false, false), (0, 0), 41⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 0)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 27⟩,
    ⟨(-1, 1), (true, false, true), (0, 2), 58⟩,
    ⟨(-1, 2), (true, true, false), (2, 1), 52⟩,
    ⟨(0, -1), (false, false, true), (0, 2), 19⟩,
    ⟨(0, 3), (false, false, false), (0, 0), 18⟩,
    ⟨(1, -1), (false, false, true), (0, 2), 40⟩,
    ⟨(1, 1), (false, false, false), (0, 0), 35⟩,
    ⟨(1, 3), (false, false, false), (0, 0), 39⟩,
    ⟨(2, -1), (false, false, true), (0, 2), 44⟩,
    ⟨(2, 1), (false, false, false), (0, 0), 42⟩,
    ⟨(2, 2), (false, false, false), (0, 0), 43⟩,
    ⟨(3, 0), (true, false, false), (0, 0), 22⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (1, 3)], [
    ⟨(-1, 0), (false, true, true), (1, 3), 47⟩,
    ⟨(-1, 1), (false, true, true), (1, 3), 46⟩,
    ⟨(-1, 2), (false, true, true), (1, 3), 45⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 29⟩,
    ⟨(0, 3), (false, false, true), (0, 3), 14⟩,
    ⟨(1, 0), (false, true, false), (1, 0), 14⟩,
    ⟨(1, 4), (false, true, true), (1, 4), 29⟩,
    ⟨(2, 1), (false, false, false), (0, 0), 45⟩,
    ⟨(2, 2), (false, false, false), (0, 0), 46⟩,
    ⟨(2, 3), (false, false, false), (0, 0), 47⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (1, 1), (2, 0), (2, 1)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 68⟩,
    ⟨(-1, 1), (false, true, false), (2, 0), 93⟩,
    ⟨(-1, 2), (true, true, false), (2, 1), 81⟩,
    ⟨(0, -1), (false, false, true), (0, 2), 27⟩,
    ⟨(0, 3), (false, false, false), (0, 0), 26⟩,
    ⟨(1, 0), (true, false, false), (0, 0), 35⟩,
    ⟨(1, 2), (false, false, true), (0, 2), 37⟩,
    ⟨(2, -1), (false, false, true), (0, 2), 52⟩,
    ⟨(2, 2), (false, false, false), (0, 0), 49⟩,
    ⟨(3, 0), (false, false, false), (0, 0), 50⟩,
    ⟨(3, 1), (false, false, false), (0, 0), 51⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (1, 1), (2, 1), (3, 1)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 75⟩,
    ⟨(-1, 1), (true, false, false), (0, 1), 101⟩,
    ⟨(-1, 2), (true, true, false), (2, 1), 75⟩,
    ⟨(0, -1), (false, false, true), (0, 2), 28⟩,
    ⟨(0, 3), (false, false, false), (0, 0), 28⟩,
    ⟨(1, 0), (false, false, false), (0, 0), 38⟩,
    ⟨(1, 2), (false, false, true), (0, 2), 38⟩,
    ⟨(2, 0), (false, false, false), (0, 0), 51⟩,
    ⟨(2, 2), (false, false, true), (0, 2), 51⟩,
    ⟨(3, 0), (false, false, false), (0, 0), 53⟩,
    ⟨(3, 2), (false, false, true), (0, 2), 53⟩,
    ⟨(4, 1), (false, false, false), (0, 0), 54⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (1, 2), (1, 3), (1, 4)], [
    ⟨(-1, 0), (false, true, true), (1, 4), 57⟩,
    ⟨(-1, 1), (false, true, true), (1, 4), 56⟩,
    ⟨(-1, 2), (false, true, true), (1, 4), 55⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 30⟩,
    ⟨(0, 3), (false, false, false), (0, 0), 29⟩,
    ⟨(0, 4), (false, false, false), (0, 0), 34⟩,
    ⟨(1, 0), (false, true, true), (1, 4), 34⟩,
    ⟨(1, 1), (false, true, true), (1, 4), 29⟩,
    ⟨(1, 5), (false, true, true), (1, 5), 30⟩,
    ⟨(2, 2), (false, false, false), (0, 0), 55⟩,
    ⟨(2, 3), (false, false, false), (0, 0), 56⟩,
    ⟨(2, 4), (false, false, false), (0, 0), 57⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (1, 2), (1, 3), (2, 2)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 95⟩,
    ⟨(-1, 1), (false, false, false), (1, 0), 106⟩,
    ⟨(-1, 2), (true, true, true), (3, 2), 105⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 31⟩,
    ⟨(0, 3), (false, false, true), (0, 3), 17⟩,
    ⟨(1, 0), (false, false, false), (0, 0), 40⟩,
    ⟨(1, 1), (false, false, false), (0, 0), 46⟩,
    ⟨(1, 4), (false, false, false), (0, 0), 55⟩,
    ⟨(2, 1), (false, false, false), (0, 0), 58⟩,
    ⟨(2, 3), (false, false, false), (0, 0), 59⟩,
    ⟨(3, 2), (false, false, false), (0, 0), 60⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (1, 2), (1, 3), (2, 3)], [
    ⟨(-1, 0), (true, true, true), (3, 2), 92⟩,
    ⟨(-1, 1), (true, true, true), (3, 2), 90⟩,
    ⟨(-1, 2), (true, true, true), (3, 2), 83⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 32⟩,
    ⟨(0, 3), (false, false, true), (0, 3), 16⟩,
    ⟨(1, 0), (false, false, false), (0, 0), 41⟩,
    ⟨(1, 1), (false, false, false), (0, 0), 47⟩,
    ⟨(1, 4), (false, false, false), (0, 0), 56⟩,
    ⟨(2, 2), (false, false, false), (0, 0), 59⟩,
    ⟨(2, 4), (false, false, false), (0, 0), 61⟩,
    ⟨(3, 3), (false, false, false), (0, 0), 62⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (1, 2), (2, 2), (2, 3)], [
    ⟨(-1, 0), (false, true, true), (2, 3), 96⟩,
    ⟨(-1, 1), (false, true, true), (2, 3), 95⟩,
    ⟨(-1, 2), (false, true, true), (2, 3), 94⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 33⟩,
    ⟨(0, 3), (false, false, true), (0, 3), 26⟩,
    ⟨(1, 0), (false, false, false), (0, 0), 44⟩,
    ⟨(1, 1), (false, false, false), (0, 0), 48⟩,
    ⟨(1, 3), (false, false, false), (0, 0), 59⟩,
    ⟨(2, 1), (false, true, true), (2, 3), 52⟩,
    ⟨(2, 4), (false, false, false), (0, 0), 63⟩,
    ⟨(3, 2), (false, false, false), (0, 0), 64⟩,
    ⟨(3, 3), (false, false, false), (0, 0), 65⟩]⟩,
  ⟨[(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 46⟩,
    ⟨(-1, 1), (true, false, true), (0, 2), 100⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 46⟩,
    ⟨(0, 2), (false, false, false), (0, 0), 36⟩,
    ⟨(1, -1), (false, false, true), (0, 2), 100⟩,
    ⟨(1, 3), (false, false, false), (0, 0), 70⟩,
    ⟨(2, 0), (true, false, false), (0, 0), 36⟩,
    ⟨(2, 2), (false, false, false), (0, 0), 73⟩,
    ⟨(3, 1), (true, false, false), (0, 0), 70⟩]⟩,
  ⟨[(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 2)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 48⟩,
    ⟨(-1, 1), (true, true, true), (2, 2), 80⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 47⟩,
    ⟨(0, 2), (false, false, true), (0, 2), 35⟩,
    ⟨(1, -1), (true, true, true), (2, 2), 86⟩,
    ⟨(1, 3), (false, false, false), (0, 0), 71⟩,
    ⟨(2, 0), (true, false, false), (0, 0), 37⟩,
    ⟨(2, 1), (false, false, false), (0, 0), 73⟩,
    ⟨(2, 3), (false, false, false), (0, 0), 74⟩,
    ⟨(3, 2), (true, true, true), (2, 3), 59⟩]⟩,
  ⟨[(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (2, 1)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 83⟩,
    ⟨(-1, 1), (true, false, false), (0, 1), 105⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 55⟩,
    ⟨(0, 2), (false, false, false), (0, 0), 45⟩,
    ⟨(0, 3), (false, false, false), (0, 0), 68⟩,
    ⟨(1, 0), (false, false, false), (0, 0), 70⟩,
    ⟨(1, 4), (false, false, false), (0, 0), 75⟩,
    ⟨(2, 0), (false, false, false), (0, 0), 79⟩,
    ⟨(2, 2), (false, false, false), (0, 0), 80⟩,
    ⟨(2, 3), (false, false, false), (0, 0), 81⟩,
    ⟨(3, 1), (false, false, false), (0, 0), 82⟩]⟩,
  ⟨[(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (2, 2)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 90⟩,
    ⟨(-1, 1), (false, true, true), (2, 3), 106⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 56⟩,
    ⟨(0, 2), (false, false, false), (0, 0), 46⟩,
    ⟨(0, 3), (false, false, false), (0, 0), 69⟩,
    ⟨(1, 0), (false, false, false), (0, 0), 71⟩,
    ⟨(1, 4), (false, false, false), (0, 0), 76⟩,
    ⟨(2, 1), (false, false, false), (0, 0), 80⟩,
    ⟨(2, 3), (false, true, true), (2, 3), 74⟩,
    ⟨(3, 2), (false, false, false), (0, 0), 83⟩]⟩,
  ⟨[(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (2, 3)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 92⟩,
    ⟨(-1, 1), (true, true, true), (3, 2), 95⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 57⟩,
    ⟨(0, 2), (false, false, false), (0, 0), 47⟩,
    ⟨(0, 3), (true, true, false), (3, 0), 50⟩,
    ⟨(1, 0), (false, false, false), (0, 0), 72⟩,
    ⟨(1, 4), (false, false, false), (0, 0), 77⟩,
    ⟨(2, 1), (false, false, false), (0, 0), 81⟩,
    ⟨(2, 2), (false, true, true), (2, 3), 74⟩,
    ⟨(2, 4), (false, false, false), (0, 0), 84⟩,
    ⟨(3, 3), (true, true, true), (3, 3), 65⟩]⟩,
  ⟨[(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 69⟩,
    ⟨(-1, 1), (false, true, false), (2, 0), 85⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 58⟩,
    ⟨(0, 2), (false, false, true), (0, 2), 37⟩,
    ⟨(1, 0), (true, false, false), (0, 0), 36⟩,
    ⟨(1, 3), (false, false, false), (0, 0), 79⟩,
    ⟨(2, -1), (false, true, false), (2, 1), 58⟩,
    ⟨(2, 2), (false, true, true), (2, 2), 37⟩,
    ⟨(3, 0), (true, false, true), (0, 3), 69⟩,
    ⟨(3, 1), (false, false, false), (0, 0), 85⟩]⟩,
  ⟨[(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (3, 1)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 76⟩,
    ⟨(-1, 1), (true, false, false), (0, 1), 102⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 60⟩,
    ⟨(0, 2), (false, false, true), (0, 2), 38⟩,
    ⟨(1, 0), (true, false, false), (0, 0), 70⟩,
    ⟨(1, 3), (false, false, false), (0, 0), 82⟩,
    ⟨(2, 0), (false, false, false), (0, 0), 85⟩,
    ⟨(2, 2), (false, false, false), (0, 0), 86⟩,
    ⟨(3, 0), (false, false, false), (0, 0), 87⟩,
    ⟨(3, 2), (false, false, false), (0, 0), 88⟩,
    ⟨(4, 1), (false, false, false), (0, 0), 89⟩]⟩,
  ⟨[(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3)], [
    ⟨(-1, 0), (false, true, true), (2, 3), 91⟩,
    ⟨(-1, 1), (false, true, true), (2, 3), 90⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 61⟩,
    ⟨(0, 2), (false, false, false), (0, 0), 48⟩,
    ⟨(1, 0), (false, false, false), (0, 0), 74⟩,
    ⟨(1, 3), (false, true, true), (2, 3), 74⟩,
    ⟨(2, 1), (false, true, true), (2, 3), 48⟩,
    ⟨(2, 4), (false, true, true), (2, 4), 61⟩,
    ⟨(3, 2), (false, false, false), (0, 0), 90⟩,
    ⟨(3, 3), (false, false, false), (0, 0), 91⟩]⟩,
  ⟨[(0, 0), (0, 1), (1, 1), (2, 1), (2, 2), (3, 1)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 77⟩,
    ⟨(-1, 1), (true, false, false), (0, 1), 103⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 64⟩,
    ⟨(0, 2), (false, false, true), (0, 2), 51⟩,
    ⟨(1, 0), (true, false, false), (0, 0), 71⟩,
    ⟨(1, 2), (false, false, false), (0, 0), 86⟩,
    ⟨(2, 0), (false, false, false), (0, 0), 93⟩,
    ⟨(2, 3), (false, false, false), (0, 0), 94⟩,
    ⟨(3, 0), (false, true, false), (3, 0), 87⟩,
    ⟨(3, 2), (true, true, true), (2, 3), 72⟩,
    ⟨(4, 1), (false, false, false), (0, 0), 97⟩]⟩,
  ⟨[(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2)], [
    ⟨(-1, 0), (true, false, false), (0, 1), 78⟩,
    ⟨(-1, 1), (false, true, true), (3, 2), 98⟩,
    ⟨(0, -1), (false, false, false), (0, 1), 66⟩,
    ⟨(0, 2), (false, false, true), (0, 2), 53⟩,
    ⟨(1, 0), (true, false, false), (0, 0), 72⟩,
    ⟨(1, 2), (false, false, false), (0, 0), 88⟩,
    ⟨(2, 0), (false, true, true), (3, 2), 88⟩,
    ⟨(2, 2), (true, true, true), (2, 3), 72⟩,
    ⟨(3, 0), (false, true, false), (3, 0), 53⟩,
    ⟨(3, 3), (false, true, true), (3, 3), 66⟩,
    ⟨(4, 1), (false, false, false), (0, 0), 98⟩,
    ⟨(4, 2), (true, true, true), (2, 4), 78⟩]⟩,
  ⟨[(0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (2, 1)], [
    ⟨(-1, 1), (false, true, false), (2, 0), 104⟩,
    ⟨(0, 0), (false, false, false), (0, 0), 70⟩,
    ⟨(0, 2), (false, false, false), (0, 0), 100⟩,
    ⟨(0, 3), (true, true, false), (3, 0), 93⟩,
    ⟨(1, -1), (true, false, false), (1, 0), 107⟩,
    ⟨(1, 4), (false, false, false), (0, 0), 101⟩,
    ⟨(2, 0), (false, true, false), (2, 0), 70⟩,
    ⟨(2, 2), (false, true, false), (2, 0), 100⟩,
    ⟨(2, 3), (true, true, true), (3, 2), 93⟩,
    ⟨(3, 1), (false, false, false), (0, 0), 104⟩]⟩,
  ⟨[(0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (2, 2)], [
    ⟨(-1, 1), (false, true, true), (2, 3), 105⟩,
    ⟨(0, 0), (false, false, false), (0, 0), 71⟩,
    ⟨(0, 2), (false, false, true), (0, 3), 100⟩,
    ⟨(0, 3), (true, true, false), (3, 0), 85⟩,
    ⟨(1, -1), (false, true, true), (2, 3), 102⟩,
    ⟨(1, 4), (false, false, false), (0, 0), 102⟩,
    ⟨(2, 0), (true, false, true), (0, 2), 85⟩,
    ⟨(2, 1), (false, true, false), (2, 0), 100⟩,
    ⟨(2, 3), (false, true, true), (2, 3), 71⟩,
    ⟨(3, 2), (false, false, false), (0, 0), 105⟩]⟩
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def grows0 : PLift (growth0.all (growthEntryCheck (growth1.map GrowthEntry.shape)) = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def grows1 : PLift (growth1.all (growthEntryCheck (growth2.map GrowthEntry.shape)) = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def grows2 : PLift (growth2.all (growthEntryCheck (growth3.map GrowthEntry.shape)) = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def grows3 : PLift (growth3.all (growthEntryCheck (growth4.map GrowthEntry.shape)) = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def grows4 : PLift (growth4.all (growthEntryCheck (growth5.map GrowthEntry.shape)) = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def grows5 : PLift (growth5.all (growthEntryCheck (allRows.map FactorEntry.shape)) = true) :=
  ⟨by decide +kernel⟩

private theorem catalogueCovers (s : Shape) (hs : polyomino s) (hc : s.card = 7) :
    ∃ a ∈ (allRows.map FactorEntry.shape), congruent s a.toFinset := by
  have t0 : PartialCover s (growth0.map GrowthEntry.shape) 1 := partial_singleton hs
  have t1 := grow_partial hs (by decide : 0 < 1) (by omega : 1 < s.card) (growthCheck_sound grows0.down) t0
  have t2 := grow_partial hs (by decide : 0 < 2) (by omega : 2 < s.card) (growthCheck_sound grows1.down) t1
  have t3 := grow_partial hs (by decide : 0 < 3) (by omega : 3 < s.card) (growthCheck_sound grows2.down) t2
  have t4 := grow_partial hs (by decide : 0 < 4) (by omega : 4 < s.card) (growthCheck_sound grows3.down) t3
  have t5 := grow_partial hs (by decide : 0 < 5) (by omega : 5 < s.card) (growthCheck_sound grows4.down) t4
  have t6 := grow_partial hs (by decide : 0 < 6) (by omega : 6 < s.card) (growthCheck_sound grows5.down) t5
  exact finish_partial hc t6

theorem result : ∀ j, realizes 14 j → j ≤ 10 :=
  bound_with_census catalogueCovers allRowsGood countGood.down

end PolyominoBound

theorem OMA.solution : OMA.R_oeis_a380455_R1.H1 := PolyominoBound.result