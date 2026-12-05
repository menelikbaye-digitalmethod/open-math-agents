import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2
open SimpleGraph

/-- Unique-square case: r lies on the square r-a-x-b and on no other. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a,b)) →
    (∀ n, n = 3 ∨ n = 6 → ∀ c : (cycleGraph n).Copy G, r ∉ Set.range c) →
    (∀ k : ℕ, 2 ≤ k → ∀ c : (cycleGraph (2^k)).Copy G, r ∈ Set.range c) →
    ∀ a x b : V, G.Adj r a → G.Adj a x → G.Adj x b → G.Adj b r → a ≠ b → r ≠ x →
    (∀ a2 x2 b2 : V, G.Adj r a2 → G.Adj a2 x2 → G.Adj x2 b2 → G.Adj b2 r → a2 ≠ b2 → r ≠ x2 →
      x2 = x ∧ ((a2 = a ∧ b2 = b) ∨ (a2 = b ∧ b2 = a))) →
    ∃ (n k : ℕ) (c : (cycleGraph n).Copy G),
      3 ≤ n ∧ 2 ≤ k ∧ r ∈ Set.range c ∧ (n+1=2^k ∨ n+2=2^k)

/-- Twin case: z has the same neighbours as r, and no dyadic cycle is longer than 4. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a,b)) →
    (∀ n, n = 3 ∨ n = 6 → ∀ c : (cycleGraph n).Copy G, r ∉ Set.range c) →
    (∀ c : (cycleGraph 4).Copy G, r ∈ Set.range c) →
    ∀ z : V, z ≠ r → (∀ v, G.Adj r v ↔ G.Adj z v) →
    (∀ k : ℕ, 3 ≤ k → ¬ cycleGraph (2^k) ⊑ G) →
    ∃ (n k : ℕ) (c : (cycleGraph n).Copy G),
      3 ≤ n ∧ 2 ≤ k ∧ r ∈ Set.range c ∧ (n+1=2^k ∨ n+2=2^k)

/-- Rooted square-free case: the shortest dyadic cycle has length at least 8. -/
def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a,b)) →
    (∀ n, n = 3 ∨ n = 6 → ∀ c : (cycleGraph n).Copy G, r ∉ Set.range c) →
    (¬ cycleGraph 4 ⊑ G) →
    (∃ k : ℕ, 3 ≤ k ∧ cycleGraph (2^k) ⊑ G) →
    (∀ k : ℕ, 3 ≤ k → ∀ c : (cycleGraph (2^k)).Copy G, r ∈ Set.range c) →
    ∃ (n k : ℕ) (c : (cycleGraph n).Copy G),
      7 ≤ n ∧ 3 ≤ k ∧ r ∈ Set.range c ∧ (n+1=2^k ∨ n+2=2^k)

theorem fin_sub_one {N : ℕ} (hN : 2 ≤ N) (a b : Fin N) :
    (a - b).val = 1 ↔ (b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val + 1 = N)) := by
  rcases le_or_gt b a with h | h
  · have e := Fin.coe_sub_iff_le.2 h
    have h2 : b.val ≤ a.val := h
    omega
  · have e := Fin.coe_sub_iff_lt.2 h
    have h2 : a.val < b.val := h
    have := b.isLt
    omega

theorem copyOf {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 2 ≤ n) (f : Fin n → V)
    (finj : Function.Injective f)
    (fadj : ∀ a b : Fin n, (b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val + 1 = n)) →
      G.Adj (f b) (f a)) : ∃ c : (cycleGraph n).Copy G, ∀ k, c k = f k := by
  have hom : ∀ a b : Fin n, (cycleGraph n).Adj a b → G.Adj (f a) (f b) := by
    intro a b hab
    rw [cycleGraph_adj'] at hab
    rcases hab with h | h
    · rw [fin_sub_one hn] at h
      exact (fadj a b h).symm
    · rw [fin_sub_one hn] at h
      exact fadj b a h
  exact ⟨⟨⟨f, fun h => hom _ _ h⟩, finj⟩, fun _ => rfl⟩

theorem tri {V : Type*} {G : SimpleGraph V} (p0 p1 p2 : V)
    (e01 : G.Adj p0 p1) (e12 : G.Adj p1 p2) (e20 : G.Adj p2 p0) :
    ∃ c : (cycleGraph 3).Copy G, p0 ∈ Set.range c := by
  have n01 := e01.ne
  have n12 := e12.ne
  have n20 := e20.ne
  let f : Fin 3 → V := fun k => if k.val = 0 then p0 else if k.val = 1 then p1 else p2
  suffices key : ∃ c : (cycleGraph 3).Copy G, ∀ k, c k = f k by
    obtain ⟨c, hc⟩ := key
    have e0 : f ⟨0, by omega⟩ = p0 := rfl
    exact ⟨c, ⟨0, by omega⟩, (hc _).trans e0⟩
  refine copyOf (by omega) f ?_ ?_
  · intro a b h
    have := a.isLt
    have := b.isLt
    apply Fin.ext
    simp only [f] at h
    split_ifs at h <;> first
      | omega
      | exact absurd h (by assumption)
      | exact absurd h.symm (by assumption)
  · intro a b h
    have := a.isLt
    have := b.isLt
    simp only [f]
    split_ifs <;> first
      | (exfalso; omega)
      | assumption

theorem sq {V : Type*} {G : SimpleGraph V} (p0 p1 p2 p3 : V)
    (e01 : G.Adj p0 p1) (e12 : G.Adj p1 p2) (e23 : G.Adj p2 p3) (e30 : G.Adj p3 p0)
    (n02 : p0 ≠ p2) (n13 : p1 ≠ p3) :
    ∃ c : (cycleGraph 4).Copy G, ∀ v, v ∈ Set.range c → v = p0 ∨ v = p1 ∨ v = p2 ∨ v = p3 := by
  have n01 := e01.ne
  have n12 := e12.ne
  have n23 := e23.ne
  have n30 := e30.ne
  let f : Fin 4 → V := fun k =>
    if k.val = 0 then p0 else if k.val = 1 then p1 else if k.val = 2 then p2 else p3
  suffices key : ∃ c : (cycleGraph 4).Copy G, ∀ k, c k = f k by
    obtain ⟨c, hc⟩ := key
    refine ⟨c, ?_⟩
    rintro v ⟨k, rfl⟩
    rw [hc k]
    simp only [f]
    split_ifs <;> simp
  refine copyOf (by omega) f ?_ ?_
  · intro a b h
    have := a.isLt
    have := b.isLt
    apply Fin.ext
    simp only [f] at h
    split_ifs at h <;> first
      | omega
      | exact absurd h (by assumption)
      | exact absurd h.symm (by assumption)
  · intro a b h
    have := a.isLt
    have := b.isLt
    simp only [f]
    split_ifs <;> first
      | (exfalso; omega)
      | assumption

theorem hex {V : Type*} {G : SimpleGraph V} (p0 p1 p2 p3 p4 p5 : V)
    (e01 : G.Adj p0 p1) (e12 : G.Adj p1 p2) (e23 : G.Adj p2 p3) (e34 : G.Adj p3 p4)
    (e45 : G.Adj p4 p5) (e50 : G.Adj p5 p0)
    (n02 : p0 ≠ p2) (n03 : p0 ≠ p3) (n04 : p0 ≠ p4) (n13 : p1 ≠ p3) (n14 : p1 ≠ p4)
    (n15 : p1 ≠ p5) (n24 : p2 ≠ p4) (n25 : p2 ≠ p5) (n35 : p3 ≠ p5) :
    ∃ c : (cycleGraph 6).Copy G, p0 ∈ Set.range c := by
  have n01 := e01.ne
  have n12 := e12.ne
  have n23 := e23.ne
  have n34 := e34.ne
  have n45 := e45.ne
  have n50 := e50.ne
  let f : Fin 6 → V := fun k =>
    if k.val = 0 then p0 else if k.val = 1 then p1 else if k.val = 2 then p2
    else if k.val = 3 then p3 else if k.val = 4 then p4 else p5
  suffices key : ∃ c : (cycleGraph 6).Copy G, ∀ k, c k = f k by
    obtain ⟨c, hc⟩ := key
    have e0 : f ⟨0, by omega⟩ = p0 := rfl
    exact ⟨c, ⟨0, by omega⟩, (hc _).trans e0⟩
  refine copyOf (by omega) f ?_ ?_
  · intro a b h
    have := a.isLt
    have := b.isLt
    apply Fin.ext
    simp only [f] at h
    split_ifs at h <;> first
      | omega
      | exact absurd h (by assumption)
      | exact absurd h.symm (by assumption)
  · intro a b h
    have := a.isLt
    have := b.isLt
    simp only [f]
    split_ifs <;> first
      | (exfalso; omega)
      | assumption

theorem nb3 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (v a b d : V)
    (hdeg : G.degree v = 3) (ha : G.Adj v a) (hb : G.Adj v b) (hd : G.Adj v d)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (w : V) :
    G.Adj v w ↔ (w = a ∨ w = b ∨ w = d) := by
  classical
  have hs : ({a, b, d} : Finset V) ⊆ G.neighborFinset v := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rw [mem_neighborFinset]
    rcases hu with rfl | rfl | rfl <;> assumption
  have hc : ({a, b, d} : Finset V).card = 3 := Finset.card_eq_three.2 ⟨a, b, d, hab, had, hbd, rfl⟩
  have e := Finset.eq_of_subset_of_card_le hs (by rw [hc, G.card_neighborFinset_eq_degree, hdeg])
  rw [← mem_neighborFinset, ← e]
  simp

/-- Two squares at r sharing the root neighbour a: same square, or x is a twin of r. -/
theorem core {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (r : V)
    (deg : ∀ v, G.degree v = 3)
    (h4 : ∀ c : (cycleGraph 4).Copy G, r ∈ Set.range c)
    (h36 : ∀ n, n = 3 ∨ n = 6 → ∀ c : (cycleGraph n).Copy G, r ∉ Set.range c)
    (a x b y d : V)
    (ra : G.Adj r a) (ax : G.Adj a x) (xb : G.Adj x b) (br : G.Adj b r)
    (hab : a ≠ b) (hrx : r ≠ x)
    (ay : G.Adj a y) (yd : G.Adj y d) (dr : G.Adj d r) (had : a ≠ d) (hry : r ≠ y) :
    (x = y ∧ b = d) ∨ ∃ z, z ≠ r ∧ ∀ v, G.Adj r v ↔ G.Adj z v := by
  by_cases hbd : b = d
  · subst hbd
    by_cases hxy : x = y
    · exact Or.inl ⟨hxy, rfl⟩
    · exfalso
      obtain ⟨c, hc⟩ := sq a x b y ax xb yd.symm ay.symm hab hxy
      rcases hc r (h4 c) with h | h | h | h
      · exact ra.ne h
      · exact hrx h
      · exact br.ne h.symm
      · exact hry h
  · by_cases hxy : x = y
    · subst hxy
      right
      refine ⟨x, Ne.symm hrx, fun v => ?_⟩
      rw [nb3 r a b d (deg r) ra br.symm dr.symm hab had hbd v,
        nb3 x a b d (deg x) ax.symm xb yd hab had hbd v]
    · exfalso
      have hby : b ≠ y := by
        intro h
        subst h
        obtain ⟨c, hc⟩ := tri r b d br.symm yd dr
        exact h36 3 (Or.inl rfl) c hc
      have hxd : x ≠ d := by
        intro h
        subst h
        obtain ⟨c, hc⟩ := tri r a x ra ax dr
        exact h36 3 (Or.inl rfl) c hc
      obtain ⟨c, hc⟩ := hex r b x a y d br.symm xb.symm ax.symm ay yd dr
        hrx ra.ne hry (Ne.symm hab) hby hbd hxy hxd had
      exact h36 6 (Or.inr rfl) c hc

/-- Square-case local lemma: any two squares through r are the same square, or r has a twin. -/
theorem two_squares {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (r : V)
    (deg : ∀ v, G.degree v = 3)
    (h4 : ∀ c : (cycleGraph 4).Copy G, r ∈ Set.range c)
    (h36 : ∀ n, n = 3 ∨ n = 6 → ∀ c : (cycleGraph n).Copy G, r ∉ Set.range c)
    (a x b a2 x2 b2 : V)
    (ra : G.Adj r a) (ax : G.Adj a x) (xb : G.Adj x b) (br : G.Adj b r)
    (hab : a ≠ b) (hrx : r ≠ x)
    (ra2 : G.Adj r a2) (ax2 : G.Adj a2 x2) (xb2 : G.Adj x2 b2) (br2 : G.Adj b2 r)
    (hab2 : a2 ≠ b2) (hrx2 : r ≠ x2) :
    (x = x2 ∧ ((a = a2 ∧ b = b2) ∨ (a = b2 ∧ b = a2))) ∨
      ∃ z, z ≠ r ∧ ∀ v, G.Adj r v ↔ G.Adj z v := by
  by_cases h1 : a = a2
  · subst h1
    rcases core r deg h4 h36 a x b x2 b2 ra ax xb br hab hrx ax2 xb2 br2 hab2 hrx2 with h | h
    · exact Or.inl ⟨h.1, Or.inl ⟨rfl, h.2⟩⟩
    · exact Or.inr h
  · by_cases h2 : b = a2
    · subst h2
      rcases core r deg h4 h36 b x a x2 b2 br.symm xb.symm ax.symm ra.symm (Ne.symm hab) hrx
        ax2 xb2 br2 hab2 hrx2 with h | h
      · exact Or.inl ⟨h.1, Or.inr ⟨h.2, rfl⟩⟩
      · exact Or.inr h
    · have h3 := (nb3 r a b a2 (deg r) ra br.symm ra2 hab h1 h2 b2).1 br2.symm
      rcases h3 with h | h | h
      · subst h
        rcases core r deg h4 h36 b2 x b x2 a2 ra ax xb br hab hrx
          xb2.symm ax2.symm ra2.symm (Ne.symm hab2) hrx2 with h | h
        · exact Or.inl ⟨h.1, Or.inr ⟨rfl, h.2⟩⟩
        · exact Or.inr h
      · subst h
        rcases core r deg h4 h36 b2 x a x2 a2 br.symm xb.symm ax.symm ra.symm (Ne.symm hab) hrx
          xb2.symm ax2.symm ra2.symm (Ne.symm hab2) hrx2 with h | h
        · exact Or.inl ⟨h.1, Or.inl ⟨h.2, rfl⟩⟩
        · exact Or.inr h
      · exact absurd h.symm hab2

theorem cx_add {V : Type*} {G : SimpleGraph V} {n : ℕ} (c : (cycleGraph n).Copy G) (hn : 0 < n)
    (f : ℕ → V) (hf : ∀ k (h : k % n < n), f k = c.toHom ⟨k % n, h⟩)
    (k : ℕ) : f (k + n) = f k := by
  rw [hf (k + n) (Nat.mod_lt _ hn), hf k (Nat.mod_lt _ hn)]
  exact congrArg (fun t : Fin n => c.toHom t) (Fin.ext (Nat.add_mod_right k n))

theorem cx_val {V : Type*} {G : SimpleGraph V} {n : ℕ} (c : (cycleGraph n).Copy G) (hn : 0 < n)
    (f : ℕ → V) (hf : ∀ k (h : k % n < n), f k = c.toHom ⟨k % n, h⟩)
    (i : Fin n) : f i.val = c i := by
  rw [hf i.val (Nat.mod_lt _ hn)]
  exact congrArg (fun t : Fin n => c.toHom t) (Fin.ext (Nat.mod_eq_of_lt i.isLt))

theorem cx_inj {V : Type*} {G : SimpleGraph V} {n : ℕ} (c : (cycleGraph n).Copy G) (hn : 0 < n)
    (f : ℕ → V) (hf : ∀ k (h : k % n < n), f k = c.toHom ⟨k % n, h⟩)
    (A B : ℕ) (h : f A = f B) : A % n = B % n := by
  have h2 : c.toHom ⟨A % n, Nat.mod_lt _ hn⟩ = c.toHom ⟨B % n, Nat.mod_lt _ hn⟩ := by
    rw [← hf A (Nat.mod_lt _ hn), ← hf B (Nat.mod_lt _ hn)]
    exact h
  exact congrArg Fin.val (c.injective h2)

theorem cx_adj {V : Type*} {G : SimpleGraph V} {n : ℕ} (c : (cycleGraph n).Copy G) (hn : 3 ≤ n)
    (f : ℕ → V) (hf : ∀ k (h : k % n < n), f k = c.toHom ⟨k % n, h⟩)
    (a : ℕ) : G.Adj (f a) (f (a + 1)) := by
  have hn0 : 0 < n := by omega
  rw [hf a (Nat.mod_lt _ hn0), hf (a + 1) (Nat.mod_lt _ hn0)]
  apply c.toHom.map_adj
  rw [cycleGraph_adj']
  right
  rw [fin_sub_one (by omega)]
  show (a % n + 1 = (a + 1) % n ∨ ((a + 1) % n = 0 ∧ a % n + 1 = n))
  have h2 := Nat.add_mod a 1 n
  rw [Nat.mod_eq_of_lt (show 1 < n by omega)] at h2
  have h1 := Nat.mod_lt a hn0
  by_cases h : a % n + 1 < n
  · left
    rw [h2, Nat.mod_eq_of_lt h]
  · right
    have e : a % n + 1 = n := by omega
    refine ⟨?_, e⟩
    rw [h2, e, Nat.mod_self]

/-- A chord from position s to position s+d of a cycle closes a (d+1)-cycle. -/
theorem chord_cycle {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (c : (cycleGraph n).Copy G)
    (f : ℕ → V) (hf : ∀ k (h : k % n < n), f k = c.toHom ⟨k % n, h⟩)
    (s d : ℕ) (hd : 2 ≤ d) (hdn : d < n)
    (h : G.Adj (f (s + d)) (f s)) :
    ∃ c2 : (cycleGraph (d + 1)).Copy G, ∀ k : Fin (d + 1), c2 k = f (s + k.val) := by
  have hn0 : 0 < n := by omega
  refine copyOf (by omega) (fun k : Fin (d + 1) => f (s + k.val)) ?_ ?_
  · intro a b hab
    have hab2 : f (s + a.val) = f (s + b.val) := hab
    have e := cx_inj c hn0 f hf _ _ hab2
    have e2 : a.val % n = b.val % n := Nat.ModEq.add_left_cancel' s e
    have ha := a.isLt
    have hb := b.isLt
    rw [Nat.mod_eq_of_lt (show a.val < n by omega), Nat.mod_eq_of_lt (show b.val < n by omega)] at e2
    exact Fin.ext e2
  · intro a b hab
    show G.Adj (f (s + b.val)) (f (s + a.val))
    rcases hab with h1 | ⟨h1, h2⟩
    · have t := cx_adj c hn f hf (s + b.val)
      rw [show s + b.val + 1 = s + a.val by omega] at t
      exact t
    · rw [show b.val = d by omega, h1]
      exact h

theorem twin_nonadj {V : Type*} {G : SimpleGraph V} (r x : V)
    (ht : ∀ v, G.Adj r v ↔ G.Adj x v) : ¬ G.Adj r x :=
  fun h => (G.ne_of_adj ((ht x).1 h)) rfl

theorem twin_swap {V : Type*} [DecidableEq V] {G : SimpleGraph V} (r x : V)
    (ht : ∀ v, G.Adj r v ↔ G.Adj x v) (u v : V) (h : G.Adj u v) :
    G.Adj (Equiv.swap r x u) (Equiv.swap r x v) := by
  have hna := twin_nonadj r x ht
  by_cases hur : u = r
  · subst hur
    have hvr : v ≠ u := (G.ne_of_adj h).symm
    have hvx : v ≠ x := by
      intro e
      rw [e] at h
      exact hna h
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hvr hvx]
    exact (ht v).1 h
  · by_cases hux : u = x
    · subst hux
      have hvx : v ≠ u := (G.ne_of_adj h).symm
      have hvr : v ≠ r := by
        intro e
        rw [e] at h
        exact hna h.symm
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hvr hvx]
      exact (ht v).2 h
    · rw [Equiv.swap_apply_of_ne_of_ne hur hux]
      by_cases hvr : v = r
      · subst hvr
        rw [Equiv.swap_apply_left]
        exact ((ht u).1 h.symm).symm
      · by_cases hvx : v = x
        · subst hvx
          rw [Equiv.swap_apply_right]
          exact ((ht u).2 h.symm).symm
        · rw [Equiv.swap_apply_of_ne_of_ne hvr hvx]
          exact h

/-- If every n-cycle passes through r and x is a twin of r, every n-cycle passes through x. -/
theorem twin_through {V : Type*} {G : SimpleGraph V} {n : ℕ} (r x : V)
    (ht : ∀ v, G.Adj r v ↔ G.Adj x v)
    (hall : ∀ c : (cycleGraph n).Copy G, r ∈ Set.range c)
    (c : (cycleGraph n).Copy G) : x ∈ Set.range c := by
  classical
  let c2 : (cycleGraph n).Copy G :=
    ⟨⟨fun k => Equiv.swap r x (c.toHom k), fun h => twin_swap r x ht _ _ (c.toHom.map_adj h)⟩,
      (Equiv.swap r x).injective.comp c.injective⟩
  obtain ⟨k, hk⟩ := hall c2
  have hk2 : Equiv.swap r x (c k) = r := hk
  refine ⟨k, ?_⟩
  have e := congrArg (Equiv.swap r x) hk2
  rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at e
  exact e

theorem mod2 {n : ℕ} (X : ℕ) (h : X < 2 * n) : (X % n = X ∧ X < n) ∨ (X % n + n = X) := by
  by_cases h1 : X < n
  · exact Or.inl ⟨Nat.mod_eq_of_lt h1, h1⟩
  · right
    have e := Nat.mod_eq_sub_mod (show X ≥ n by omega)
    rw [Nat.mod_eq_of_lt (show X - n < n by omega)] at e
    omega

/-- A cycle through r and its twin x shortens by two. -/
theorem twin_shortcut {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {n : ℕ}
    (hn : 5 ≤ n) (r x : V) (hxr : x ≠ r) (degr : G.degree r = 3)
    (ht : ∀ v, G.Adj r v ↔ G.Adj x v) (c : (cycleGraph n).Copy G)
    (hr : r ∈ Set.range c) (hx : x ∈ Set.range c) :
    ∃ m, m + 2 = n ∧ ∃ c2 : (cycleGraph m).Copy G, r ∈ Set.range c2 := by
  obtain ⟨i, hi⟩ := hr
  obtain ⟨j, hj⟩ := hx
  have hn0 : 0 < n := by omega
  have hn3 : 3 ≤ n := by omega
  obtain ⟨f, hf⟩ : ∃ f : ℕ → V, ∀ k (h : k % n < n), f k = c.toHom ⟨k % n, h⟩ :=
    ⟨fun k => c.toHom ⟨k % n, Nat.mod_lt _ hn0⟩, fun k h => rfl⟩
  have hI := i.isLt
  have hJ := j.isLt
  have Ei : f i.val = r := (cx_val c hn0 f hf i).trans hi
  have Ej : f j.val = x := (cx_val c hn0 f hf j).trans hj
  have hIJ : i.val ≠ j.val := by
    intro e
    have e2 : i = j := Fin.ext e
    subst e2
    exact hxr (hj.symm.trans hi)
  have rp : G.Adj r (f (i.val + 1)) := by
    have t := cx_adj c hn3 f hf i.val
    rw [Ei] at t
    exact t
  have qr : G.Adj (f (i.val + n - 1)) r := by
    have t := cx_adj c hn3 f hf (i.val + n - 1)
    rw [show i.val + n - 1 + 1 = i.val + n by omega, cx_add c hn0 f hf, Ei] at t
    exact t
  have xu : G.Adj x (f (j.val + 1)) := by
    have t := cx_adj c hn3 f hf j.val
    rw [Ej] at t
    exact t
  have wx : G.Adj (f (j.val + n - 1)) x := by
    have t := cx_adj c hn3 f hf (j.val + n - 1)
    rw [show j.val + n - 1 + 1 = j.val + n by omega, cx_add c hn0 f hf, Ej] at t
    exact t
  have ru : G.Adj r (f (j.val + 1)) := (ht _).2 xu
  have rw2 : G.Adj r (f (j.val + n - 1)) := (ht _).2 wx.symm
  have m1 := mod2 (n := n) (i.val + 1) (by omega)
  have m2 := mod2 (n := n) (i.val + n - 1) (by omega)
  have m3 := mod2 (n := n) (j.val + 1) (by omega)
  have m4 := mod2 (n := n) (j.val + n - 1) (by omega)
  by_cases h1 : f (j.val + 1) = f (i.val + n - 1)
  · have e := cx_inj c hn0 f hf _ _ h1
    have hd : j.val + 2 = i.val ∨ j.val + 2 = i.val + n := by omega
    have key : f (i.val + (n - 3)) = f (j.val + n - 1) := by
      rcases hd with hd | hd
      · rw [show i.val + (n - 3) = j.val + n - 1 by omega]
      · rw [show j.val + n - 1 = i.val + (n - 3) + n by omega, cx_add c hn0 f hf]
    have hch : G.Adj (f (i.val + (n - 3))) (f i.val) := by
      rw [key, Ei]
      exact rw2.symm
    obtain ⟨c2, hc2⟩ := chord_cycle hn3 c f hf i.val (n - 3) (by omega) (by omega) hch
    refine ⟨n - 3 + 1, by omega, c2, ⟨0, by omega⟩, ?_⟩
    rw [hc2]
    exact Ei
  · by_cases h2 : f (j.val + n - 1) = f (i.val + 1)
    · have e := cx_inj c hn0 f hf _ _ h2
      have hd : j.val = i.val + 2 ∨ j.val + n = i.val + 2 := by omega
      have key : f (j.val + 1) = f (i.val + 3) := by
        rcases hd with hd | hd
        · rw [show j.val + 1 = i.val + 3 by omega]
        · rw [show i.val + 3 = j.val + 1 + n by omega, cx_add c hn0 f hf]
      have e3 : f (i.val + 3 + (n - 3)) = r := by
        rw [show i.val + 3 + (n - 3) = i.val + n by omega, cx_add c hn0 f hf, Ei]
      have hch : G.Adj (f (i.val + 3 + (n - 3))) (f (i.val + 3)) := by
        rw [e3, ← key]
        exact ru
      obtain ⟨c2, hc2⟩ := chord_cycle hn3 c f hf (i.val + 3) (n - 3) (by omega) (by omega) hch
      refine ⟨n - 3 + 1, by omega, c2, ⟨⟨n - 3, by omega⟩, ?_⟩⟩
      rw [hc2]
      exact e3
    · exfalso
      have hpq : f (i.val + 1) ≠ f (i.val + n - 1) := by
        intro e
        have e2 := cx_inj c hn0 f hf _ _ e
        omega
      have hpu : f (i.val + 1) ≠ f (j.val + 1) := by
        intro e
        have e2 := cx_inj c hn0 f hf _ _ e
        omega
      have h3 := (nb3 r _ _ _ degr rp qr.symm ru hpq hpu (Ne.symm h1) _).1 rw2
      rcases h3 with h | h | h
      · exact h2 h
      · have e2 := cx_inj c hn0 f hf _ _ h
        omega
      · have e2 := cx_inj c hn0 f hf _ _ h
        omega

/-- Twin case of the square subgoal: any dyadic cycle of length at least 8 finishes it. -/
theorem k23_case {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (r x : V)
    (hxr : x ≠ r) (degr : G.degree r = 3) (ht : ∀ v, G.Adj r v ↔ G.Adj x v)
    (hall : ∀ k : ℕ, 2 ≤ k → ∀ c : (cycleGraph (2 ^ k)).Copy G, r ∈ Set.range c)
    (k : ℕ) (hk : 3 ≤ k) (hc : cycleGraph (2 ^ k) ⊑ G) :
    ∃ (n k : ℕ) (c : (cycleGraph n).Copy G),
      3 ≤ n ∧ 2 ≤ k ∧ r ∈ Set.range c ∧ (n + 1 = 2 ^ k ∨ n + 2 = 2 ^ k) := by
  obtain ⟨c⟩ := hc
  have h8 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hx := twin_through r x ht (hall k (by omega)) c
  obtain ⟨m, hm, c2, hc2⟩ := twin_shortcut (by omega) r x hxr degr ht c (hall k (by omega) c) hx
  exact ⟨m, k, c2, by omega, by omega, hc2, Or.inr hm⟩

theorem sqAt {V : Type*} {G : SimpleGraph V} (r : V) (c : (cycleGraph 4).Copy G)
    (hr : r ∈ Set.range c) :
    ∃ a x b, G.Adj r a ∧ G.Adj a x ∧ G.Adj x b ∧ G.Adj b r ∧ a ≠ b ∧ r ≠ x := by
  obtain ⟨i, rfl⟩ := hr
  have A : ∀ i : Fin 4, G.Adj (c.toHom i) (c.toHom (i + 1)) := fun i =>
    c.toHom.map_adj (by rw [cycleGraph_adj']; revert i; decide)
  have e4 : ∀ i : Fin 4, i + 1 + 1 + 1 + 1 = i := by decide
  have k1 : ∀ i : Fin 4, i + 1 ≠ i + 1 + 1 + 1 := by decide
  have k2 : ∀ i : Fin 4, i ≠ i + 1 + 1 := by decide
  refine ⟨c.toHom (i + 1), c.toHom (i + 1 + 1), c.toHom (i + 1 + 1 + 1), A i, A (i + 1),
    A (i + 1 + 1), ?_, fun h => k1 i (c.injective h), fun h => k2 i (c.injective h)⟩
  have t := A (i + 1 + 1 + 1)
  rw [e4] at t
  exact t

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1.H1 := by
  intro s1 s2 s3 V G _ _ r conn deg nb _ h36 hx hall
  have h36r : ∀ n, n = 3 ∨ n = 6 → ∀ c : (cycleGraph n).Copy G, r ∉ Set.range c :=
    fun n hn c => h36 n hn c Iso.refl
  have hallr : ∀ k : ℕ, 2 ≤ k → ∀ c : (cycleGraph (2^k)).Copy G, r ∈ Set.range c :=
    fun k hk c => hall k hk c Iso.refl
  by_cases h4 : cycleGraph 4 ⊑ G
  · have h4r : ∀ c : (cycleGraph 4).Copy G, r ∈ Set.range c := fun c => hallr 2 (le_refl 2) c
    have fin : ∃ (n k : ℕ) (c : (cycleGraph n).Copy G),
        3 ≤ n ∧ 2 ≤ k ∧ r ∈ Set.range c ∧ (n+1=2^k ∨ n+2=2^k) := by
      by_cases htw : ∃ z, z ≠ r ∧ ∀ v, G.Adj r v ↔ G.Adj z v
      · obtain ⟨z, hz, ht⟩ := htw
        by_cases hbig : ∃ k, 3 ≤ k ∧ cycleGraph (2^k) ⊑ G
        · obtain ⟨k, hk, hc⟩ := hbig
          exact k23_case r z hz (deg r) ht hallr k hk hc
        · exact s2 V G r conn deg nb h36r h4r z hz ht (fun k hk hc => hbig ⟨k, hk, hc⟩)
      · obtain ⟨c⟩ := h4
        obtain ⟨a, x, b, ra, ax, xb, br, hab, hrx⟩ := sqAt r c (h4r c)
        refine s1 V G r conn deg nb h36r hallr a x b ra ax xb br hab hrx ?_
        intro a2 x2 b2 ra2 ax2 xb2 br2 hab2 hrx2
        rcases two_squares r deg h4r h36r a2 x2 b2 a x b ra2 ax2 xb2 br2 hab2 hrx2
          ra ax xb br hab hrx with h | h
        · exact h
        · exact absurd h htw
    obtain ⟨n, k, c, a, b, m, e⟩ := fin
    exact ⟨n, k, c, Iso.refl, a, b, m, e⟩
  · obtain ⟨k, hk, hc⟩ := hx
    have hk3 : 3 ≤ k := by
      by_contra h
      have e : k = 2 := by omega
      subst e
      exact h4 hc
    obtain ⟨n, j, c, a, b, m, e⟩ :=
      s3 V G r conn deg nb h36r h4 ⟨k, hk3, hc⟩
        (fun k hk c => hallr k (by omega) c)
    exact ⟨n, j, c, Iso.refl, by omega, by omega, m, e⟩

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2
