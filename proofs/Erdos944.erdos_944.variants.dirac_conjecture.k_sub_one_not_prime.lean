import FormalConjectures.ErdosProblems.«944»

/-!
Composite case of Dirac's conjecture. Write `k - 1 = a * b` with `a, b ≥ 2`. Vertices are residues
modulo `4ab + 1` (lifted to `Type u`); `x, y` are nonadjacent iff `x - y` is a king move
`i + 2a j` with `|i|, |j| ≤ 1`. Deleting a vertex leaves `ab` two-by-two tiles (cliques of the
complement), so `ab` colours suffice; after deleting one edge every independent set still has at
most four vertices (three parity colourings of a 3x3 patch, one separating the deleted edge),
so pigeonhole forces `ab + 1` colours.

Reused from the incumbent (credit: @desenyon): the whole construction (king-move circulant with
row width `2a`, tiles, the three `paint` colourings proved by `decide`, the no-wrap-around
argument via `Int.eq_zero_of_abs_lt_dvd`, the pigeonhole lower bound, the topIso step).
New here: the graph is defined directly by the king-move relation (no circulant), coordinates come
from that definition, and the witness is assembled in one place on the lifted type.
-/

universe u

namespace Q
open SimpleGraph Finset
open scoped Fin.CommRing

variable {a b : ℕ}

abbrev P := Fin 3 × Fin 3

def paint (m : Fin 3) (p : P) : Fin 2 × Fin 2 :=
  ((p.1.1 + m.1 % 2 * (p.2.1 / 2) : ℕ), (p.2.1 + m.1 / 2 * (p.1.1 / 2) : ℕ))

set_option maxRecDepth 4096 in
lemma pp : (∀ m (p q : P), p.1.1 ≤ q.1.1 + 1 ∧ q.1.1 ≤ p.1.1 + 1 ∧ p.2.1 ≤ q.2.1 + 1 ∧
    q.2.1 ≤ p.2.1 + 1 → paint m p = paint m q → p = q) ∧
    ∀ p q : P, ∃ m, paint m p = paint m q → p = q := by decide

def pos (a b : ℕ) (p : P) : Fin (2*a*(2*b)+1) := ((p.1.1 - 1 + 2*a*(p.2.1 - 1) : ℤ) : Fin _)

abbrev V (a b : ℕ) := ULift.{u} (Fin (2*a*(2*b)+1))

def G (a b : ℕ) : SimpleGraph (V a b) where
  Adj x y := ∀ p, x.1 ≠ y.1 + pos a b p
  symm := ⟨fun x y h p e => h (p.1.rev, p.2.rev) (by
    rw [e]; simp only [pos, Fin.val_rev]; push_cast [Nat.cast_sub (Nat.le_of_lt_succ p.1.2), Nat.cast_sub (Nat.le_of_lt_succ p.2.2)]; ring)⟩
  loopless := ⟨fun x h => h 1 (by simp [pos])⟩

lemma K (ha : 2 ≤ a) (hb : 2 ≤ b) {x y v : Fin (2*a*(2*b)+1)} {p q d : P}
    (h : x = y + pos a b d) (hx : x = v + pos a b p) (hy : y = v + pos a b q) :
    p.1.1 ≤ q.1.1 + 1 ∧ q.1.1 ≤ p.1.1 + 1 ∧ p.2.1 ≤ q.2.1 + 1 ∧ q.2.1 ≤ p.2.1 + 1 := by
  have := p.1.2; have := p.2.2; have := q.1.2; have := q.2.2; have := d.1.2; have := d.2.2
  have h0 := Int.eq_zero_of_abs_lt_dvd ((CharP.intCast_eq_zero_iff (Fin (2*a*(2*b)+1)) _
    ((p.1.1 - q.1.1 - d.1.1 + 1) + 2*a*(p.2.1 - q.2.1 - d.2.1 + 1) : ℤ)).1
    (by simp only [pos] at *; push_cast at *; linear_combination h + hy - hx))
    (by rw [abs_lt]; push_cast; constructor <;> nlinarith)
  have : (p.2.1 - q.2.1 - d.2.1 + 1 : ℤ) = 0 := by nlinarith
  rw [this, mul_zero, add_zero] at h0
  omega

lemma ind (ha : 2 ≤ a) (hb : 2 ≤ b) (e : Sym2 (V.{u} a b)) (S : Finset (V a b))
    (h : ((G a b).deleteEdges {e}).IsIndepSet ↑S) : S.card ≤ 4 := by
  induction e using Sym2.inductionOn with | _ l r => ?_
  by_contra! hS
  obtain ⟨v, hv, hn⟩ := exists_mem_notMem_of_card_lt_card (card_le_two.trans_lt (by omega) :
    ({l, r} : Finset _).card < S.card)
  have E : ∀ x ∈ S, ∀ y ∈ S, (G a b).Adj x y → s(x, y) = s(l, r) :=
    fun x hx y hy g => by_contra fun k => h hx hy g.ne (deleteEdges_adj.2 ⟨g, k⟩)
  have : ∀ x ∈ S, ∃ p, x.1 = v.1 + pos a b p := fun x hx => by
    by_contra! g
    rcases Sym2.eq_iff.1 (E x hx v hv g) with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp at hn
  choose! c hc using this
  obtain ⟨m, hm⟩ := pp.2 (c l) (c r)
  refine not_lt.2 ((card_le_card_of_injOn (t := univ) (fun x => paint m (c x))
    (fun _ _ => mem_univ _) fun x hx y hy e => ULift.ext _ _ ?_).trans (by simp)) hS
  rw [hc x hx, hc y hy]
  by_cases g : (G a b).Adj x y
  · rcases Sym2.eq_iff.1 (E x hx y hy g) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [by rw [hm e], by rw [hm e.symm]]
  · obtain ⟨d, g⟩ := not_forall_not.1 g
    rw [pp.1 m _ _ (K ha hb g (hc x hx) (hc y hy)) e]

lemma tile (ha : 2 ≤ a) (hb : 2 ≤ b) (v : V.{u} a b) :
    ∃ c : _ → Fin (a*b), ∀ x y, x ≠ v → y ≠ v → (G a b).Adj x y → c x ≠ c y := by
  obtain ⟨r, hr⟩ : ∃ r : V a b → ℕ, ∀ z, r z = (z.1 - v.1).1 - 1 := ⟨_, fun _ => rfl⟩
  have k (z : V a b) (hz : z ≠ v) : z.1 = v.1 + 1 + (r z : Fin _) := by
    rw [hr, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (Fin.val_ne_zero_iff.2
      (sub_ne_zero.2 (mt (ULift.ext _ _) hz))))]
    push_cast [Fin.cast_val_eq_self]; ring
  have d z := congrArg (fun t : ℕ => ((t : ℤ) : Fin (2*a*(2*b)+1))) (Nat.div_add_mod (r z) (2*a))
  refine ⟨fun x => finProdFinEquiv (⟨r x % (2*a) / 2, Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by omega))⟩,
    ⟨r x / (2*a) / 2, Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (by
      have := hr x; have := (x.1 - v.1).2; have := Nat.mul_pos (by omega : 0 < 2*a) (by omega : 0 < 2*b); omega))⟩),
    fun x y hx hy h e => ?_⟩
  simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, Fin.mk.injEq] at e
  apply h (⟨r x % (2*a) + 1 - r y % (2*a), by omega⟩, ⟨r x / (2*a) + 1 - r y / (2*a), by omega⟩)
  have dx := d x; have dy := d y; have kx := k x hx; have ky := k y hy; simp only [pos]
  push_cast [Nat.cast_sub (by omega : r y % (2*a) ≤ r x % (2*a) + 1),
    Nat.cast_sub (by omega : r y / (2*a) ≤ r x / (2*a) + 1)] at *
  linear_combination kx - ky - dx + dy

lemma W (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ∃ (V : Type u) (J : SimpleGraph V), Erdos944.SimpleGraph.IsErdos944 J (a*b+1) 1 := by
  have : Nonempty (Sym2 (V.{u} a b)) := ⟨s(⟨0⟩, ⟨0⟩)⟩
  have L (E : Set (Sym2 (V.{u} a b))) (hE : E.ncard ≤ 1) :
      ¬((G a b).deleteEdges E).Colorable (a*b) := by
    rintro ⟨c⟩
    obtain ⟨e, he⟩ := (Set.ncard_le_one_iff_subset_singleton (Set.toFinite _)).1 hE
    obtain ⟨i, hi⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c (n := 4) (by simp; nlinarith)
    exact not_lt.2 (ind ha hb e _ fun x hx y hy _ g => c.valid (deleteEdges_anti he g)
      ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)) hi
  have chi : (G.{u} a b).chromaticNumber = ↑(a*b) + 1 := by
    obtain ⟨c, hc⟩ := tile ha hb ⟨0⟩
    refine chromaticNumber_eq_iff_colorable_not_colorable.2 ⟨?_, by simpa using L ∅ (by simp)⟩
    simpa using (Coloring.mk (fun x => if x = ⟨0⟩ then none else some (c x))
      fun {x y} g => by
        split_ifs with h1 h2 h2
        · exact (g.ne (h1.trans h2.symm)).elim
        all_goals simp
        exact hc x y h1 h2 g).colorable
  refine ⟨_, G a b, ⟨by simp [chi], fun x => ?_⟩, fun E h => ?_⟩
  · obtain ⟨c, hc⟩ := tile ha hb x
    show _ < _
    rw [chromaticNumber_congr Subgraph.topIso, chi]
    exact (ENat.lt_add_one_iff (ENat.natCast_ne_top _)).2
      (Colorable.chromaticNumber_le ⟨Coloring.mk (fun y => c y.1) fun {y z} g => hc _ _ y.2.2 z.2.2 g.2.2⟩)
  · by_contra! hE
    exact not_lt.2 (ENat.natCast_add_one_le_iff.2 (lt_chromaticNumber_iff_not_colorable.2 (L E hE)))
      (chi ▸ h)

end Q

theorem OMA.solution : type_of% @Erdos944.erdos_944.variants.dirac_conjecture.k_sub_one_not_prime := by
  intro k hk hp
  obtain ⟨a, b, h1, h2, e⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).1 hp
  obtain rfl : k = a * b + 1 := by omega
  exact Q.W (by nlinarith) (by nlinarith)
