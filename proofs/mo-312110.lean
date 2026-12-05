import OMAStatements.S_mo_312110
import Mathlib

open Finset OMA.S_mo_312110
open scoped BigOperators

private theorem energy_bound (L D : Finset ℕ) :
    (((L.product L).filter (fun p => p.1 + p.2 ∈ D)).card)^2 ≤ L.addEnergy L * D.card := by
  let P := (L.product L).filter (fun p => p.1 + p.2 ∈ D)
  let fiber (a : ℕ) := P.filter (fun p => p.1 + p.2 = a)
  have hsum : P.card = ∑ a ∈ D, (fiber a).card := by
    apply card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => p.1 + p.2)
    intro p hp
    exact (mem_filter.mp hp).2
  have hcs := sum_mul_sq_le_sq_mul_sq D (fun a => (fiber a).card) (fun _ => (1 : ℕ))
  simp only [mul_one, one_pow, sum_const, smul_eq_mul, mul_one] at hcs
  rw [← hsum] at hcs
  let Q := D.biUnion (fun a => (fiber a).product (fiber a))
  have hQ : Q.card = ∑ a ∈ D, (fiber a).card ^ 2 := by
    dsimp [Q]
    rw [card_biUnion]
    · simp only [card_product, pow_two]
    · intro a ha b hb hab
      apply disjoint_left.mpr
      intro p hpa hpb
      have ha' := (mem_filter.mp (mem_product.mp hpa).1).2
      have hb' := (mem_filter.mp (mem_product.mp hpb).1).2
      exact hab (ha'.symm.trans hb')
  have hE : Q.card ≤ L.addEnergy L := by
    let f : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) :=
      fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2))
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨a, ha, hpa⟩ := mem_biUnion.mp hp
      rcases mem_product.mp hpa with ⟨h1,h2⟩
      rcases mem_filter.mp h1 with ⟨h1',e1⟩
      rcases mem_filter.mp h2 with ⟨h2',e2⟩
      rcases mem_product.mp (mem_filter.mp h1').1 with ⟨hx,hy⟩
      rcases mem_product.mp (mem_filter.mp h2').1 with ⟨hx',hy'⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hx,hx'⟩, mem_product.mpr ⟨hy,hy'⟩⟩, e1.trans e2.symm⟩
    · rintro ⟨⟨x,y⟩,⟨z,w⟩⟩ _ ⟨⟨x',y'⟩,⟨z',w'⟩⟩ _ he
      simpa [f, and_comm, and_left_comm, and_assoc] using he
  rw [← hQ] at hcs
  exact hcs.trans (Nat.mul_le_mul_right _ hE)

theorem OMA.solution : type_of% @OMA.S_mo_312110.main := by
  intro c n l L hc hn hl hL hcard hd hB
  subst l
  let D := L ∪ L.image (n - ·)
  let P := (L.product L).filter (fun p => p.1 + p.2 ∈ D)
  let B := triples n L
  have hbound (x : ℕ) (hx : x ∈ L) : 0 < x ∧ 2 * x < n := by
    have hx' := mem_Icc.mp (hL hx)
    omega
  have info (p : ℕ × (ℕ × ℕ)) (hp : p ∈ B) :
      p.1 ∈ L ∧ p.2.1 ∈ L ∧ p.2.2 ∈ L ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
      (p.1 + p.2.1 = p.2.2 ∨ n - (p.1 + p.2.1) = p.2.2) := by
    have h := mem_filter.mp hp
    rcases mem_product.mp h.1 with ⟨hx,hyz⟩
    exact ⟨hx,(mem_product.mp hyz).1,(mem_product.mp hyz).2,h.2⟩
  have hpairs : 2 * B.card ≤ P.card := by
    let f : (Bool × (ℕ × (ℕ × ℕ))) → ℕ × ℕ := fun (b, x, y, _) =>
      if b then (x,y) else (y,x)
    have hm : Set.MapsTo f ↑((univ : Finset Bool).product B) ↑P := by
      rintro ⟨b,x,y,z⟩ hp
      rcases info _ (mem_product.mp hp).2 with ⟨hx,hy,hz,hxy,hyz,hs⟩
      change x ∈ L at hx
      change y ∈ L at hy
      change z ∈ L at hz
      change x + y = z ∨ n - (x+y) = z at hs
      have hsum : x + y ∈ D := by
        rcases hs with hs | hs
        · exact mem_union_left _ (hs.symm ▸ hz)
        · apply mem_union_right
          apply mem_image.mpr
          refine ⟨z,hz,?_⟩
          have h1 := (hbound x hx).2
          have h2 := (hbound y hy).2
          omega
      cases b <;> simp [f, P, hx, hy, hsum, Nat.add_comm y x]
    have hi : Set.InjOn f ↑((univ : Finset Bool).product B) := by
      rintro ⟨b,x,y,z⟩ hp ⟨b',x',y',z'⟩ hp' he
      rcases info _ (mem_product.mp hp).2 with ⟨hx,hy,hz,hxy,hyz,hs⟩
      rcases info _ (mem_product.mp hp').2 with ⟨hx',hy',hz',hxy',hyz',hs'⟩
      have hz₀ := (hbound z hz).2
      have hz₁ := (hbound z' hz').2
      dsimp at hs hs' hxy hxy'
      cases b <;> cases b' <;> simp [f, Prod.mk.injEq] at he ⊢ <;> grind
    simpa [card_product] using card_le_card_of_injOn f hm hi
  have hl2 : 2 ≤ L.card := by
    have hne : B.Nonempty := card_pos.mp (by dsimp [B]; omega)
    obtain ⟨p,hp⟩ := hne
    rcases info _ hp with ⟨hx,hy,hz,hxy,hyz,hs⟩
    have ht : ({p.1,p.2.1} : Finset ℕ) ⊆ L := by
      intro x h
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl <;> assumption
    have hle := card_le_card ht
    simpa [ne_of_lt hxy] using hle
  have hquarter : L.card ^ 2 < 4 * P.card := by
    have hh : L.card * (L.card - 1) < 2 * P.card := by dsimp [B] at hpairs; omega
    have hh' : L.card * L.card ≤ 2 * (L.card * (L.card - 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 L.card, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    nlinarith only [hh,hh']
  have hD : D.card ≤ 2 * L.card := by
    dsimp [D]
    have h1 := card_union_le L (L.image (n - ·))
    have h2 := card_image_le (s := L) (f := (n - ·))
    omega
  have hu : P.card ^ 2 ≤ L.addEnergy L * (2 * L.card) :=
    (energy_bound L D).trans (Nat.mul_le_mul_left _ hD)
  have hs := Nat.mul_self_lt_mul_self hquarter
  have h : L.card ^ 3 * L.card < 32 * L.addEnergy L * L.card := by nlinarith only [hu,hs]
  exact Nat.lt_of_mul_lt_mul_right h
