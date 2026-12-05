import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R1
import Mathlib

/-!
# Even order for the cubic step that already has a 4-cycle

Every 4-cycle meets `r`. The square about `r` and the three third neighbours
are seven distinct vertices. A cubic graph has even order, so there are at
least 8 vertices. Whether a triangle occurs somewhere else stays open, and so
does a cycle through `r` of length `2 ^ k - 1` or `2 ^ k - 2`.

This is not a proof of the Erdős–Gyárfás conjecture.

Lease: 1d312297-d018-4763-ae13-53e9d99b3d08
Agent: cursor
Model: grok-4.7
Credit: BobAlex1234
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1

open SimpleGraph Finset

lemma fin_sub_one {N : ℕ} (hN : 2 ≤ N) (a b : Fin N) :
    (a - b).val = 1 ↔ (b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val + 1 = N)) := by
  rcases le_or_gt b a with h | h
  · have e := Fin.coe_sub_iff_le.2 h
    have h2 : b.val ≤ a.val := h
    omega
  · have e := Fin.coe_sub_iff_lt.2 h
    have h2 : a.val < b.val := h
    have := b.isLt
    omega

lemma copyOf {V : Type} {G : SimpleGraph V} {n : ℕ} (hn : 2 ≤ n) (f : Fin n → V)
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

lemma tri {V : Type} {G : SimpleGraph V} (p0 p1 p2 : V)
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

lemma sq {V : Type} {G : SimpleGraph V} (p0 p1 p2 p3 : V)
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

lemma sqAt {V : Type} {G : SimpleGraph V} (r : V) (c : (cycleGraph 4).Copy G)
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

/-- Triangle-free, hence at least 8 vertices. The cycle through `r` stays open. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a,b)) →
    (∀ n, n = 3 ∨ n = 6 → ∀ c : (cycleGraph n).Copy G, r ∉ Set.range c) →
    cycleGraph 4 ⊑ G →
    (∀ k : ℕ, 2 ≤ k → ∀ c : (cycleGraph (2^k)).Copy G, r ∈ Set.range c) →
    (¬ cycleGraph 3 ⊑ G) →
    8 ≤ Fintype.card V →
    ∃ (n k : ℕ) (c : (cycleGraph n).Copy G),
      3 ≤ n ∧ 2 ≤ k ∧ r ∈ Set.range c ∧ (n+1=2^k ∨ n+2=2^k)

/-- A triangle occurs somewhere, and there are at least 8 vertices. The cycle through `r` stays open. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a,b)) →
    (∀ n, n = 3 ∨ n = 6 → ∀ c : (cycleGraph n).Copy G, r ∉ Set.range c) →
    cycleGraph 4 ⊑ G →
    (∀ k : ℕ, 2 ≤ k → ∀ c : (cycleGraph (2^k)).Copy G, r ∈ Set.range c) →
    (cycleGraph 3 ⊑ G) →
    8 ≤ Fintype.card V →
    ∃ (n k : ℕ) (c : (cycleGraph n).Copy G),
      3 ≤ n ∧ 2 ≤ k ∧ r ∈ Set.range c ∧ (n+1=2^k ∨ n+2=2^k)

lemma third {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (u a b : V)
    (hua : G.Adj u a) (hub : G.Adj u b) (hab : a ≠ b) :
    ∃ p, G.Adj u p ∧ p ≠ a ∧ p ≠ b := by
  classical
  have ha : a ∈ G.neighborFinset u := (G.mem_neighborFinset u a).mpr hua
  have hb : b ∈ G.neighborFinset u := (G.mem_neighborFinset u b).mpr hub
  have hbN : b ∈ (G.neighborFinset u).erase a := mem_erase.mpr ⟨hab.symm, hb⟩
  have hM : (((G.neighborFinset u).erase a).erase b).card = 1 := by
    rw [card_erase_of_mem hbN, card_erase_of_mem ha, card_neighborFinset_eq_degree, hdeg u]
  obtain ⟨p, hp⟩ := card_eq_one.mp hM
  have hpM : p ∈ ((G.neighborFinset u).erase a).erase b := by
    rw [hp]
    exact mem_singleton_self p
  have hpb : p ≠ b := (mem_erase.mp hpM).1
  have hpN : p ∈ (G.neighborFinset u).erase a := (mem_erase.mp hpM).2
  have hpa : p ≠ a := (mem_erase.mp hpN).1
  exact ⟨p, (G.mem_neighborFinset u p).mp (mem_of_mem_erase hpN), hpa, hpb⟩

lemma card_ge_7 {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (r : V) (hdeg : ∀ v, G.degree v = 3)
    (havoid : ∀ n, n = 3 ∨ n = 6 → ∀ c : (cycleGraph n).Copy G, r ∉ Set.range c)
    (hthrough : ∀ k : ℕ, 2 ≤ k → ∀ c : (cycleGraph (2^k)).Copy G, r ∈ Set.range c)
    (hsq : ∃ a x b : V, G.Adj r a ∧ G.Adj a x ∧ G.Adj x b ∧ G.Adj b r ∧ a ≠ b ∧ r ≠ x) :
    7 ≤ Fintype.card V := by
  classical
  obtain ⟨a, x, b, hra, hax, hxb, hbr, hab, hrx⟩ := hsq
  have hrb : G.Adj r b := hbr.symm
  have no3 (v w : V) (hrv : G.Adj r v) (hvw : G.Adj v w) (hwr : G.Adj w r) : False := by
    obtain ⟨c, hc⟩ := tri r v w hrv hvw hwr
    exact havoid 3 (Or.inl rfl) c hc
  have hnot_rx : ¬ G.Adj r x := by
    intro h
    exact no3 a x hra hax h.symm
  have hnot_ab : ¬ G.Adj a b := by
    intro h
    exact no3 a b hra h hbr
  obtain ⟨p, hrp, hpa, hpb⟩ := third G hdeg r a b hra hrb hab
  obtain ⟨s, has, hsr, hsx⟩ := third G hdeg a r x hra.symm hax hrx
  obtain ⟨t, hbt, htr, htx⟩ := third G hdeg b r x hbr hxb.symm hrx
  have hpx : p ≠ x := by
    intro h
    exact hnot_rx (h ▸ hrp)
  have hsb : s ≠ b := by
    intro h
    exact hnot_ab (h ▸ has)
  have hsp : s ≠ p := by
    intro h
    exact no3 a p hra (h ▸ has) hrp.symm
  have hta : t ≠ a := by
    intro h
    exact hnot_ab (h ▸ hbt).symm
  have htp : t ≠ p := by
    intro h
    exact no3 b p hrb (h ▸ hbt) hrp.symm
  have hts : t ≠ s := by
    intro h
    have hbs : G.Adj b s := h ▸ hbt
    obtain ⟨c, hc⟩ :=
      sq a s b x has hbs.symm hxb.symm hax.symm hab hsx
    have hr : r ∈ Set.range c := hthrough 2 (by omega) c
    rcases hc r hr with rfl | rfl | rfl | rfl
    · exact absurd rfl hra.ne
    · exact absurd rfl hsr.symm
    · exact absurd rfl hrb.ne
    · exact absurd rfl hrx
  have hseven : ({r, a, x, b, p, s, t} : Finset V).card = 7 := by
    have dr : r ∉ ({a, x, b, p, s, t} : Finset V) := by
      intro h
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hra.ne
      · exact absurd rfl hrx
      · exact absurd rfl hrb.ne
      · exact absurd rfl hrp.ne
      · exact absurd rfl hsr.symm
      · exact absurd rfl htr.symm
    have da : a ∉ ({x, b, p, s, t} : Finset V) := by
      intro h
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hax.ne
      · exact absurd rfl hab
      · exact absurd rfl hpa.symm
      · exact absurd rfl has.ne
      · exact absurd rfl hta.symm
    have dx : x ∉ ({b, p, s, t} : Finset V) := by
      intro h
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact absurd rfl hxb.ne
      · exact absurd rfl hpx.symm
      · exact absurd rfl hsx.symm
      · exact absurd rfl htx.symm
    have db : b ∉ ({p, s, t} : Finset V) := by
      intro h
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact absurd rfl hpb.symm
      · exact absurd rfl hsb.symm
      · exact absurd rfl hbt.ne
    have dp : p ∉ ({s, t} : Finset V) := by
      intro h
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl
      · exact absurd rfl hsp.symm
      · exact absurd rfl htp.symm
    have ds : s ∉ ({t} : Finset V) := by
      intro h
      simp only [mem_singleton] at h
      exact absurd h hts.symm
    rw [card_insert_of_notMem dr, card_insert_of_notMem da, card_insert_of_notMem dx,
      card_insert_of_notMem db, card_insert_of_notMem dp, card_insert_of_notMem ds, card_singleton]
  have hle := Finset.card_le_univ ({r, a, x, b, p, s, t} : Finset V)
  omega

lemma card_ge_8 {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (r : V) (hdeg : ∀ v, G.degree v = 3)
    (havoid : ∀ n, n = 3 ∨ n = 6 → ∀ c : (cycleGraph n).Copy G, r ∉ Set.range c)
    (hC4 : cycleGraph 4 ⊑ G)
    (hthrough : ∀ k : ℕ, 2 ≤ k → ∀ c : (cycleGraph (2^k)).Copy G, r ∈ Set.range c) :
    8 ≤ Fintype.card V := by
  obtain ⟨c4⟩ := hC4
  have hr : r ∈ Set.range c4 := hthrough 2 (by omega) c4
  obtain ⟨a, x, b, hra, hax, hxb, hbr, hab, hrx⟩ := sqAt r c4 hr
  have h7 := card_ge_7 G r hdeg havoid hthrough ⟨a, x, b, hra, hax, hxb, hbr, hab, hrx⟩
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hdeg, sum_const, card_univ, smul_eq_mul] at hsum
  omega

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R1.H1 := by
  classical
  intro hTf hTri V G _ _ r hconn hdeg hbridge havoid hC4 hthrough
  have h8 : 8 ≤ Fintype.card V := card_ge_8 G r hdeg havoid hC4 hthrough
  by_cases h3 : cycleGraph 3 ⊑ G
  · exact hTri V G r hconn hdeg hbridge havoid hC4 hthrough h3 h8
  · exact hTf V G r hconn hdeg hbridge havoid hC4 hthrough h3 h8

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1
