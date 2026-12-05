import OMAReductions.R_Erdos64_erdos_64_R1_H2_R1

namespace OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R2

def H1 : Prop :=
  ∀ (V : Type) (D : SimpleGraph V) [Fintype V] [DecidableRel D.Adj]
    (a b : V), a ≠ b → ¬ D.Adj a b →
    D.degree a = 2 → D.degree b = 2 →
    (∀ x, x ≠ a → x ≠ b → D.degree x = 3) →
    (∀ (U : Finset V) (p q : V × V), U.Nonempty → (a ∉ U ∨ b ∉ U) →
      ¬ (∀ x ∈ U, ∀ y ∉ U, D.Adj x y →
        (x, y) = p ∨ ((x, y) = q ∧ a ∉ U ∧ b ∉ U))) →
    (∃ f : V → Bool, ∀ x y, D.Adj x y → f x ≠ f y) →
    ∃ (k : ℕ) (x : V) (c : D.Walk x x), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ (V : Type) (D : SimpleGraph V) [Fintype V] [DecidableRel D.Adj]
    (a b : V), a ≠ b → ¬ D.Adj a b →
    D.degree a = 2 → D.degree b = 2 →
    (∀ x, x ≠ a → x ≠ b → D.degree x = 3) →
    (∀ (U : Finset V) (p q : V × V), U.Nonempty → (a ∉ U ∨ b ∉ U) →
      ¬ (∀ x ∈ U, ∀ y ∉ U, D.Adj x y →
        (x, y) = p ∨ ((x, y) = q ∧ a ∉ U ∧ b ∉ U))) →
    (¬ ∃ f : V → Bool, ∀ x y, D.Adj x y → f x ≠ f y) →
    ∃ (k : ℕ) (x : V) (c : D.Walk x x), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R1.H1 := by
  classical
  intro h₁ h₂ V G _ _ hV hd
  obtain ⟨w₀⟩ := hV

  let small (T : Finset V) : Prop :=
    ∃ p q : V × V, ∀ x ∈ T, ∀ y ∉ T, G.Adj x y →
      (x, y) = p ∨ (x, y) = q
  have hex : ∃ n : ℕ, ∃ T : Finset V, T.card = n ∧ T.Nonempty ∧ small T := by
    refine ⟨Finset.univ.card, Finset.univ, rfl, ⟨w₀, Finset.mem_univ _⟩,
      (w₀, w₀), (w₀, w₀), ?_⟩
    intro x hx y hy
    exact (hy (Finset.mem_univ y)).elim
  obtain ⟨S, hcard, hs, hsmall⟩ := Nat.find_spec hex
  have forbid (T : Finset V) (a : V) (ha : a ∈ S) (hna : a ∉ T)
      (hle : T ⊆ S) (ht : T.Nonempty) (hc : small T) : False := by
    have hmin : S.card ≤ T.card := by
      rw [hcard]
      exact Nat.find_min' hex ⟨T, rfl, ht, hc⟩
    have he := Finset.eq_of_subset_of_card_le hle hmin
    exact hna (he.symm ▸ ha)

  have degreeCard (x : V) : (G.neighborFinset x).card = 3 :=
    (G.card_neighborFinset_eq_degree x).trans (hd x)
  have third (x y z : V) (hy : G.Adj x y) (hz : G.Adj x z) (hyz : y ≠ z) :
      ∃ t, G.Adj x t ∧ t ≠ y ∧ t ≠ z ∧
        ∀ v, G.Adj x v → v = y ∨ v = z ∨ v = t := by
    let N := G.neighborFinset x
    let M := (N.erase y).erase z
    have hN : N.card = 3 := degreeCard x
    have hyN : y ∈ N := by simpa only [N, SimpleGraph.mem_neighborFinset] using hy
    have hzN : z ∈ N := by simpa only [N, SimpleGraph.mem_neighborFinset] using hz
    have hz' : z ∈ N.erase y := Finset.mem_erase.mpr ⟨hyz.symm, hzN⟩
    have hM : M.card = 1 := by
      change ((N.erase y).erase z).card = 1
      rw [Finset.card_erase_of_mem hz', Finset.card_erase_of_mem hyN, hN]
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (show 0 < M.card by omega)
    have htz : t ≠ z ∧ t ∈ N.erase y := Finset.mem_erase.mp ht
    have hty := Finset.mem_erase.mp htz.2
    have he : ({t} : Finset V) = M := by
      apply Finset.eq_of_subset_of_card_le
      · intro v hv
        exact (Finset.mem_singleton.mp hv).symm ▸ ht
      · simp [hM]
    refine ⟨t, ?_, hty.1, htz.1, ?_⟩
    · simpa only [N, SimpleGraph.mem_neighborFinset] using hty.2
    · intro v hv
      by_cases hvy : v = y
      · exact Or.inl hvy
      by_cases hvz : v = z
      · exact Or.inr (Or.inl hvz)
      have hvN : v ∈ N := by simpa only [N, SimpleGraph.mem_neighborFinset] using hv
      have hvM : v ∈ M :=
        Finset.mem_erase.mpr ⟨hvz, Finset.mem_erase.mpr ⟨hvy, hvN⟩⟩
      exact Or.inr (Or.inr (Finset.mem_singleton.mp (he.symm ▸ hvM)))

  have trim (K : Finset V) (p q : V × V) (t a : V)
      (ht : t ∈ S) (htK : t ∉ K) (ha : a ∈ S) (haK : a ∈ K)
      (old : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y → x ∈ K)
      (new : ∀ x ∈ S, x ∉ K → ∀ y ∈ K, G.Adj x y →
        (x, y) = p ∨ (x, y) = q) : False := by
    refine forbid (S \ K) a ha (fun h => (Finset.mem_sdiff.mp h).2 haK)
      (fun _ h => (Finset.mem_sdiff.mp h).1)
      ⟨t, Finset.mem_sdiff.mpr ⟨ht, htK⟩⟩ ⟨p, q, ?_⟩
    intro x hx y hy hxy
    obtain ⟨hxS, hxK⟩ := Finset.mem_sdiff.mp hx
    have hyS : y ∈ S := by
      by_contra h
      exact hxK (old x hxS y h hxy)
    have hyK : y ∈ K := by
      by_contra h
      exact hy (Finset.mem_sdiff.mpr ⟨hyS, h⟩)
    exact new x hxS hxK y hyK hxy

  have run (T : Finset V) (hTS : T ⊆ S) (a b u v : V)
      (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
      (hau : G.Adj a u) (hbv : G.Adj b v)
      (mode : (u ∉ T ∧ v ∉ T ∧ ¬ G.Adj a b) ∨ (u = b ∧ v = a))
      (bd : ∀ x ∈ T, ∀ y ∉ T, G.Adj x y →
        (x = a ∧ y = u) ∨ (x = b ∧ y = v)) :
      ∃ (k : ℕ) (x : V) (c : G.Walk x x), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
    let A : ↥T := ⟨a, ha⟩
    let B : ↥T := ⟨b, hb⟩
    have hAB : A ≠ B := fun h => hab (congrArg Subtype.val h)
    let lost (x y : V) : Prop := (x = a ∧ y = u) ∨ (x = b ∧ y = v)
    have symmLost (x y : ↥T) : lost x.val y.val ↔ lost y.val x.val := by
      rcases mode with ⟨hu, hv, _⟩ | ⟨hu, hv⟩
      · have outside (z : ↥T) (w : V) (hw : w ∉ T) : z.val ≠ w :=
          fun h => hw (h ▸ z.property)
        simp [lost, outside x u hu, outside x v hv, outside y u hu, outside y v hv]
      · simp only [lost, hu, hv]
        tauto
    let D : SimpleGraph ↥T :=
      { Adj := fun x y => G.Adj x.val y.val ∧ ¬ lost x.val y.val
        symm := by
          first
          | intro x y h
          | constructor
            intro x y h
          exact ⟨h.1.symm, fun hl => h.2 ((symmLost x y).mpr hl)⟩
        loopless := by
          first
          | intro x h
          | constructor
            intro x h
          exact h.1.ne rfl }
    letI : DecidableRel D.Adj := fun _ _ => Classical.propDecidable _
    have hAnB : ¬ D.Adj A B := by
      intro h
      change G.Adj a b ∧ ¬ lost a b at h
      rcases mode with ⟨_, _, hn⟩ | ⟨hu, _⟩
      · exact hn h.1
      · exact h.2 (Or.inl ⟨rfl, hu.symm⟩)

    let emb : ↥T ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have memMap {U : Finset ↥T} {x : ↥T} : x.val ∈ U.map emb ↔ x ∈ U := by
      rw [Finset.mem_map]
      constructor
      · rintro ⟨z, hz, he⟩
        exact (Subtype.ext he : z = x) ▸ hz
      · intro hx
        exact ⟨x, hx, rfl⟩
    have degreeAs (x : ↥T) (N : Finset V)
        (hN : ∀ y, (G.Adj x.val y ∧ ¬ lost x.val y) ↔ y ∈ N) :
        D.degree x = N.card := by
      have he : (D.neighborFinset x).map emb = N := by
        ext y
        rw [Finset.mem_map, ← hN y]
        constructor
        · rintro ⟨z, hz, rfl⟩
          have h : D.Adj x z := by
            simpa only [SimpleGraph.mem_neighborFinset] using hz
          exact h
        · intro hy
          have hyT : y ∈ T := by
            by_contra h
            exact hy.2 (bd x.val x.property y h hy.1)
          refine ⟨⟨y, hyT⟩, ?_, rfl⟩
          rw [SimpleGraph.mem_neighborFinset]
          exact hy
      rw [← he, Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
    have degreeA : D.degree A = 2 := by
      have huN : u ∈ G.neighborFinset a := by
        simpa only [SimpleGraph.mem_neighborFinset] using hau
      calc
        D.degree A = ((G.neighborFinset a).erase u).card := by
          apply degreeAs
          intro y
          change (G.Adj a y ∧ ¬ lost a y) ↔ y ∈ (G.neighborFinset a).erase u
          simp [lost, hab, Finset.mem_erase, SimpleGraph.mem_neighborFinset, and_comm]
        _ = 2 := by rw [Finset.card_erase_of_mem huN, degreeCard]
    have degreeB : D.degree B = 2 := by
      have hvN : v ∈ G.neighborFinset b := by
        simpa only [SimpleGraph.mem_neighborFinset] using hbv
      calc
        D.degree B = ((G.neighborFinset b).erase v).card := by
          apply degreeAs
          intro y
          change (G.Adj b y ∧ ¬ lost b y) ↔ y ∈ (G.neighborFinset b).erase v
          simp [lost, hab.symm, Finset.mem_erase, SimpleGraph.mem_neighborFinset, and_comm]
        _ = 2 := by rw [Finset.card_erase_of_mem hvN, degreeCard]
    have degreeElse (x : ↥T) (hxa : x ≠ A) (hxb : x ≠ B) : D.degree x = 3 := by
      have hxa' : x.val ≠ a := fun h => hxa (Subtype.ext h)
      have hxb' : x.val ≠ b := fun h => hxb (Subtype.ext h)
      calc
        D.degree x = (G.neighborFinset x.val).card := by
          apply degreeAs
          intro y
          simp [lost, hxa', hxb', SimpleGraph.mem_neighborFinset]
        _ = 3 := degreeCard x.val

    have liftCut (U : Finset ↥T) (hU : U.Nonempty)
        (w : ↥T) (hw : w ∉ U) (p q : V × V)
        (kept : ∀ x ∈ U, ∀ y ∉ U, D.Adj x y →
          (x.val, y.val) = p ∨ (x.val, y.val) = q)
        (removed : ∀ x ∈ U, ∀ y, lost x.val y →
          (x.val, y) = p ∨ (x.val, y) = q) : False := by
      refine forbid (U.map emb) w.val (hTS w.property)
        (fun h => hw (memMap.mp h)) ?_ ?_ ⟨p, q, ?_⟩
      · intro x hx
        obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hx
        exact hTS z.property
      · obtain ⟨z, hz⟩ := hU
        exact ⟨z.val, memMap.mpr hz⟩
      · intro x hx y hy hxy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
        change G.Adj z.val y at hxy
        by_cases hl : lost z.val y
        · exact removed z hz y hl
        · have hyT : y ∈ T := by
            by_contra h
            exact hl (bd z.val z.property y h hxy)
          let j : ↥T := ⟨y, hyT⟩
          have hj : j ∉ U := fun h => hy (memMap.mpr h)
          exact kept z hz j hj ⟨hxy, hl⟩

    have cuts (U : Finset ↥T) (p q : ↥T × ↥T) (hU : U.Nonempty)
        (hout : A ∉ U ∨ B ∉ U) :
        ¬ (∀ x ∈ U, ∀ y ∉ U, D.Adj x y →
          (x, y) = p ∨ ((x, y) = q ∧ A ∉ U ∧ B ∉ U)) := by
      intro hc
      let forget (e : ↥T × ↥T) : V × V := (e.1.val, e.2.val)
      have one (x : ↥T) (hx : x ∈ U) (y : ↥T) (hy : y ∉ U)
          (hxy : D.Adj x y) (hin : A ∈ U ∨ B ∈ U) :
          (x.val, y.val) = forget p := by
        rcases hc x hx y hy hxy with hp | ⟨_, han, hbn⟩
        · exact congrArg forget hp
        · exact (hin.elim han hbn).elim
      by_cases hA : A ∈ U
      · have hB : B ∉ U := hout.resolve_left (fun h => h hA)
        refine liftCut U hU B hB (forget p) (a, u)
          (fun x hx y hy hxy => Or.inl (one x hx y hy hxy (Or.inl hA))) ?_
        intro x hx y hl
        rcases hl with ⟨hxa, hyu⟩ | ⟨hxb, _⟩
        · exact Or.inr (Prod.ext hxa hyu)
        · exact (hB ((Subtype.ext hxb : x = B) ▸ hx)).elim
      by_cases hB : B ∈ U
      · refine liftCut U hU A hA (forget p) (b, v)
          (fun x hx y hy hxy => Or.inl (one x hx y hy hxy (Or.inr hB))) ?_
        intro x hx y hl
        rcases hl with ⟨hxa, _⟩ | ⟨hxb, hyv⟩
        · exact (hA ((Subtype.ext hxa : x = A) ▸ hx)).elim
        · exact Or.inr (Prod.ext hxb hyv)
      · refine liftCut U hU A hA (forget p) (forget q) ?_ ?_
        · intro x hx y hy hxy
          rcases hc x hx y hy hxy with hp | ⟨hq, _, _⟩
          · exact Or.inl (congrArg forget hp)
          · exact Or.inr (congrArg forget hq)
        · intro x hx y hl
          rcases hl with ⟨hxa, _⟩ | ⟨hxb, _⟩
          · exact (hA ((Subtype.ext hxa : x = A) ▸ hx)).elim
          · exact (hB ((Subtype.ext hxb : x = B) ▸ hx)).elim

    have sol : ∃ (k : ℕ) (x : ↥T) (c : D.Walk x x),
        2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
      by_cases hcolor : ∃ f : ↥T → Bool, ∀ x y, D.Adj x y → f x ≠ f y
      · exact h₁ ↥T D A B hAB hAnB degreeA degreeB degreeElse cuts hcolor
      · exact h₂ ↥T D A B hAB hAnB degreeA degreeB degreeElse cuts hcolor
    obtain ⟨k, x, c, hk, hc, hl⟩ := sol
    let f : SimpleGraph.Hom D G := ⟨Subtype.val, by
      intro x y h
      exact h.1⟩
    have hf : Function.Injective f := Subtype.val_injective
    refine ⟨k, x.val, c.map f, hk, ?_, ?_⟩
    · first
      | exact (SimpleGraph.Walk.isCycle_map_iff_of_injective (f := f) (p := c) hf).mpr hc
      | exact (SimpleGraph.Walk.map_isCycle_iff_of_injective (f := f) (p := c) hf).mpr hc
      | apply SimpleGraph.Walk.IsCycle.map <;> assumption
      | apply SimpleGraph.Walk.isCycle_map <;> assumption
      | exact?
    · simpa only [SimpleGraph.Walk.length_map] using hl

  by_cases hasEdge : ∃ a ∈ S, ∃ u ∉ S, G.Adj a u
  · obtain ⟨a, ha, u, hu, hau⟩ := hasEdge
    by_cases second : ∃ b ∈ S, ∃ v ∉ S, G.Adj b v ∧ (b, v) ≠ (a, u)
    · obtain ⟨b, hb, v, hv, hbv, hdif⟩ := second
      obtain ⟨p, q, hcover⟩ := hsmall
      have bd (x : V) (hx : x ∈ S) (y : V) (hy : y ∉ S) (hxy : G.Adj x y) :
          (x = a ∧ y = u) ∨ (x = b ∧ y = v) := by
        have hA := hcover a ha u hu hau
        have hB := hcover b hb v hv hbv
        have hX := hcover x hx y hy hxy
        have he : (x, y) = (a, u) ∨ (x, y) = (b, v) := by
          rcases hA with hA | hA <;> rcases hB with hB | hB
          · exact (hdif (hB.trans hA.symm)).elim
          · exact hX.elim (fun h => Or.inl (h.trans hA.symm))
              (fun h => Or.inr (h.trans hB.symm))
          · exact hX.elim (fun h => Or.inr (h.trans hB.symm))
              (fun h => Or.inl (h.trans hA.symm))
          · exact (hdif (hB.trans hA.symm)).elim
        exact he.elim
          (fun h => Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)
          (fun h => Or.inr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)
      by_cases he : a = b
      · subst b
        have huv : u ≠ v := fun h => hdif (Prod.ext rfl h.symm)
        obtain ⟨t, hat, htu, htv, hN⟩ := third a u v hau hbv huv
        have ht : t ∈ S := by
          by_contra h
          exact (bd a ha t h hat).elim (fun e => htu e.2) (fun e => htv e.2)
        exfalso
        refine trim {a} (t, a) (t, a) t a ht (by simpa using hat.ne.symm) ha
          (by simp) ?_ ?_
        · intro x hx y hy hxy
          exact (bd x hx y hy hxy).elim
            (fun h => Finset.mem_singleton.mpr h.1)
            (fun h => Finset.mem_singleton.mpr h.1)
        · intro x hx _ y hy hxy
          have hya : y = a := Finset.mem_singleton.mp hy
          subst y
          rcases hN x hxy.symm with h | h | h
          · exact (hu (h ▸ hx)).elim
          · exact (hv (h ▸ hx)).elim
          · exact Or.inl (Prod.ext h rfl)
      · by_cases hab : G.Adj a b
        · obtain ⟨t, hat, htu, htb, hNa⟩ :=
            third a u b hau hab (fun h => hu (h.symm ▸ hb))
          obtain ⟨r, hbr, hrv, hra, hNb⟩ :=
            third b v a hbv hab.symm (fun h => hv (h.symm ▸ ha))
          have ht : t ∈ S := by
            by_contra h
            exact (bd a ha t h hat).elim (fun e => htu e.2) (fun e => he e.1)
          exfalso
          refine trim {a, b} (t, a) (r, b) t a ht (by simp [hat.ne.symm, htb]) ha
            (by simp) ?_ ?_
          · intro x hx y hy hxy
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact (bd x hx y hy hxy).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
          · intro x hx hxK y hy hxy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxK hy
            rcases hy with h | h
            · subst y
              rcases hNa x hxy.symm with h | h | h
              · exact (hu (h ▸ hx)).elim
              · exact (hxK (Or.inr h)).elim
              · exact Or.inl (Prod.ext h rfl)
            · subst y
              rcases hNb x hxy.symm with h | h | h
              · exact (hv (h ▸ hx)).elim
              · exact (hxK (Or.inl h)).elim
              · exact Or.inr (Prod.ext h rfl)
        · exact run S (fun _ h => h) a b u v ha hb he hau hbv
            (Or.inl ⟨hu, hv, hab⟩) bd
    · have bd (x : V) (hx : x ∈ S) (y : V) (hy : y ∉ S) (hxy : G.Adj x y) :
          x = a ∧ y = u := by
        by_contra h
        exact second ⟨x, hx, y, hy, hxy,
          fun e => h ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩⟩
      have huN : u ∈ G.neighborFinset a := by
        simpa only [SimpleGraph.mem_neighborFinset] using hau
      have hN : ((G.neighborFinset a).erase u).card = 2 := by
        rw [Finset.card_erase_of_mem huN, degreeCard]
      obtain ⟨b, hbN⟩ := Finset.card_pos.mp
        (show 0 < ((G.neighborFinset a).erase u).card by omega)
      obtain ⟨hbu, hbN'⟩ := Finset.mem_erase.mp hbN
      have hab : G.Adj a b := by
        simpa only [SimpleGraph.mem_neighborFinset] using hbN'
      obtain ⟨c, hac, hcu, hcb, hNa⟩ := third a u b hau hab hbu.symm
      have hb : b ∈ S := by
        by_contra h
        exact hbu (bd a ha b h hab).2
      have hc : c ∈ S := by
        by_contra h
        exact hcu (bd a ha c h hac).2
      by_cases hbc : G.Adj b c
      · obtain ⟨t, hbt, hta, htc, hNb⟩ := third b a c hab.symm hbc hac.ne
        obtain ⟨r, hcr, hra, hrb, hNc⟩ := third c a b hac.symm hbc.symm hab.ne
        have ht : t ∈ S := by
          by_contra h
          exact hab.ne.symm (bd b hb t h hbt).1
        exfalso
        refine trim {a, b, c} (t, b) (r, c) t a ht (by simp [hta, hbt.ne.symm, htc]) ha
          (by simp) ?_ ?_
        · intro x hx y hy hxy
          simp [(bd x hx y hy hxy).1]
        · intro x hx hxK y hy hxy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxK hy
          rcases hy with h | h | h
          · subst y
            rcases hNa x hxy.symm with h | h | h
            · exact (hu (h ▸ hx)).elim
            · exact (hxK (Or.inr (Or.inl h))).elim
            · exact (hxK (Or.inr (Or.inr h))).elim
          · subst y
            rcases hNb x hxy.symm with h | h | h
            · exact (hxK (Or.inl h)).elim
            · exact (hxK (Or.inr (Or.inr h))).elim
            · exact Or.inl (Prod.ext h rfl)
          · subst y
            rcases hNc x hxy.symm with h | h | h
            · exact (hxK (Or.inl h)).elim
            · exact (hxK (Or.inr (Or.inl h))).elim
            · exact Or.inr (Prod.ext h rfl)
      · refine run (S \ {a}) (fun _ h => (Finset.mem_sdiff.mp h).1) b c a a
          (by simp [hb, hab.ne.symm]) (by simp [hc, hac.ne.symm])
          hcb.symm hab.symm hac.symm (Or.inl ⟨by simp, by simp, hbc⟩) ?_
        intro x hx y hy hxy
        simp only [Finset.mem_sdiff, Finset.mem_singleton] at hx hy
        have hyS : y ∈ S := by
          by_contra h
          exact hx.2 (bd x hx.1 y h hxy).1
        have hya : y = a := by
          by_contra h
          exact hy ⟨hyS, h⟩
        subst y
        rcases hNa x hxy.symm with h | h | h
        · exact (hu (h ▸ hx.1)).elim
        · exact Or.inl ⟨h, rfl⟩
        · exact Or.inr ⟨h, rfl⟩
  · obtain ⟨a, ha⟩ := hs
    have hpos : 0 < (G.neighborFinset a).card := by
      have h := degreeCard a
      omega
    obtain ⟨b, hbN⟩ := Finset.card_pos.mp hpos
    have hab : G.Adj a b := by
      simpa only [SimpleGraph.mem_neighborFinset] using hbN
    have hb : b ∈ S := by
      by_contra h
      exact hasEdge ⟨a, ha, b, h, hab⟩
    exact run S (fun _ h => h) a b b a ha hb hab.ne hab hab.symm
      (Or.inr ⟨rfl, rfl⟩) (fun x hx y hy hxy => (hasEdge ⟨x, hx, y, hy, hxy⟩).elim)

end OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R2
