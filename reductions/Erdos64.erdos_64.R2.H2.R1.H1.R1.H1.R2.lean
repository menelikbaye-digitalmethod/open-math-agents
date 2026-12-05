import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R2

open SimpleGraph Finset

private theorem cycleAdj {m : ℕ} [NeZero m] (hm : 3 ≤ m) (i j : Fin m) :
    (cycleGraph m).Adj i j ↔ i + 1 = j ∨ j + 1 = i := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 2 := ⟨m - 2, by omega⟩
  simp only [cycleGraph_adj, sub_eq_iff_eq_add']
  constructor <;> rintro (h | h)
  · first | exact Or.inl h | exact Or.inr h | exact Or.inl h.symm | exact Or.inr h.symm
  · first | exact Or.inl h | exact Or.inr h | exact Or.inl h.symm | exact Or.inr h.symm
  · first | exact Or.inl h | exact Or.inr h | exact Or.inl h.symm | exact Or.inr h.symm
  · first | exact Or.inl h | exact Or.inr h | exact Or.inl h.symm | exact Or.inr h.symm

private theorem stepVal {m : ℕ} [NeZero m] (hm : 3 ≤ m) (i : Fin m) :
    (i + 1 : Fin m).val = if i.val + 1 < m then i.val + 1 else 0 := by
  have hi := i.isLt
  have hone : (1 : Fin m).val = 1 := by
    change 1 % m = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, hone]
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [show i.val + 1 = m by omega, Nat.mod_self]

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (Q : SimpleGraph V) [DecidableRel Q.Adj],
    Nonempty V → (∀ v, Q.degree v = 4) →
    ¬ (cycleGraph 4 ⊑ Q) → ¬ (cycleGraph 3 ⊑ Q) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ Q

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (Q : SimpleGraph V) [DecidableRel Q.Adj],
    Nonempty V → (∀ v, Q.degree v = 4) →
    ¬ (cycleGraph 4 ⊑ Q) → (cycleGraph 3 ⊑ Q) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ Q

theorem main :
    H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1.H1 := by
  set_option maxHeartbeats 1000000 in
    intro h1 h2 n G inst _conn hn _div _count hdeg hcross hmatch
      _triangle hcommon hno8 _closure _alternating _unique
    classical
    let A := {a : Fin n // G.degree a = 4}
    letI : Fintype A := Fintype.ofFinite A

    have portDegree (a : A) {x : Fin n} (h : G.Adj a.val x) :
        G.degree x = 3 := by
      rcases hcross h with ha | hx
      · have ha4 := a.property
        omega
      · exact hx

    have endpoints (x : Fin n) (hx : G.degree x = 3) :
        ∃ a b : A, a ≠ b ∧ ∀ c : A, G.Adj c.val x ↔ c = a ∨ c = b := by
      let S := (G.neighborFinset x).filter (fun z => G.degree z = 4)
      have hcompl :
          (G.neighborFinset x).filter (fun z => ¬ G.degree z = 3) = S := by
        apply Finset.filter_congr
        intro z _
        rcases hdeg z with hz | hz <;> omega
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := G.neighborFinset x) (fun z => G.degree z = 3)
      rw [hcompl, hmatch x hx, card_neighborFinset_eq_degree, hx] at hsplit
      obtain ⟨u, v, huv, hS⟩ := Finset.card_eq_two.mp (show S.card = 2 by omega)
      have hu : u ∈ S := by simp [hS]
      have hv : v ∈ S := by simp [hS]
      have hu4 : G.degree u = 4 := (Finset.mem_filter.mp hu).2
      have hv4 : G.degree v = 4 := (Finset.mem_filter.mp hv).2
      refine ⟨⟨u, hu4⟩, ⟨v, hv4⟩, fun h => huv (congrArg Subtype.val h), ?_⟩
      intro c
      have hc : G.Adj c.val x ↔ c.val ∈ S := by
        change G.Adj c.val x ↔
          c.val ∈ (G.neighborFinset x).filter (fun z => G.degree z = 4)
        rw [Finset.mem_filter, mem_neighborFinset]
        exact ⟨fun h => ⟨h.symm, c.property⟩, fun h => h.1.symm⟩
      rw [hc, hS]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> rintro (h | h)
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (congrArg Subtype.val h)

    have hA : Nonempty A := by
      let x : Fin n := ⟨0, by omega⟩
      rcases hdeg x with hx | hx
      · obtain ⟨a, _, _, _⟩ := endpoints x hx
        exact ⟨a⟩
      · exact ⟨⟨x, hx⟩⟩

    have other (a : A) (x : Fin n) (hx : G.Adj a.val x) :
        ∃ b : A, a ≠ b ∧ G.Adj b.val x ∧
          ∀ c : A, a ≠ c → G.Adj c.val x → c = b := by
      obtain ⟨u, v, huv, h⟩ := endpoints x (portDegree a hx)
      rcases (h a).mp hx with hau | hav
      · subst a
        exact ⟨v, huv, (h v).mpr (Or.inr rfl), fun c huc hc =>
          ((h c).mp hc).resolve_left (Ne.symm huc)⟩
      · subst a
        exact ⟨u, Ne.symm huv, (h u).mpr (Or.inl rfl), fun c hvc hc =>
          ((h c).mp hc).resolve_right (Ne.symm hvc)⟩
    choose otherEnd otherNe otherAdj otherUnique using other

    let Q : SimpleGraph A :=
      SimpleGraph.fromRel (fun a b => ∃ x : Fin n, G.Adj a.val x ∧ G.Adj b.val x)
    letI : DecidableRel Q.Adj := fun _ _ => Classical.propDecidable _

    have qAdj (a b : A) :
        Q.Adj a b ↔ a ≠ b ∧ ∃ x : Fin n, G.Adj a.val x ∧ G.Adj b.val x := by
      simp only [Q, SimpleGraph.fromRel_adj]
      constructor
      · rintro ⟨hab, h | ⟨x, hbx, hax⟩⟩
        · exact ⟨hab, h⟩
        · exact ⟨hab, x, hax, hbx⟩
      · rintro ⟨hab, h⟩
        exact ⟨hab, Or.inl h⟩

    have hregular (a : A) : Q.degree a = 4 := by
      have adjOfMem (x : Fin n) (hx : x ∈ G.neighborFinset a.val) :
          G.Adj a.val x := by
        simpa only [mem_neighborFinset] using hx
      have hcard : (G.neighborFinset a.val).card = (Q.neighborFinset a).card := by
        refine Finset.card_bij (fun x hx => otherEnd a x (adjOfMem x hx)) ?_ ?_ ?_
        · intro x hx
          have ha := adjOfMem x hx
          have hb := (qAdj a _).mpr ⟨otherNe a x ha, x, ha, otherAdj a x ha⟩
          simpa only [mem_neighborFinset] using hb
        · intro x hx y hy he
          have hax := adjOfMem x hx
          have hay := adjOfMem y hy
          let b := otherEnd a x hax
          have hb : b = otherEnd a y hay := he
          have hby : G.Adj b.val y := by
            rw [hb]
            exact otherAdj a y hay
          have hab : a.val ≠ b.val := fun h => otherNe a x hax (Subtype.ext h)
          have hxb : x ∈ G.neighborFinset b.val := by
            simpa only [mem_neighborFinset] using otherAdj a x hax
          have hyb : y ∈ G.neighborFinset b.val := by
            simpa only [mem_neighborFinset] using hby
          exact (Finset.card_le_one.mp (hcommon a.val b.val hab))
            x (Finset.mem_inter.mpr ⟨hx, hxb⟩) y (Finset.mem_inter.mpr ⟨hy, hyb⟩)
        · intro b hb
          have habQ : Q.Adj a b := by simpa only [mem_neighborFinset] using hb
          obtain ⟨hab, x, hax, hbx⟩ := (qAdj a b).mp habQ
          have hx : x ∈ G.neighborFinset a.val := by
            simpa only [mem_neighborFinset] using hax
          exact ⟨x, hx, (otherUnique a x (adjOfMem x hx) b hab hbx).symm⟩
      have hd : G.degree a.val = Q.degree a := by
        simpa only [card_neighborFinset_eq_degree] using hcard
      exact hd.symm.trans a.property

    have lift (m : ℕ) (hm : 3 ≤ m) (he : cycleGraph m ⊑ Q) :
        cycleGraph (2 * m) ⊑ G := by
      letI : NeZero m := ⟨by omega⟩
      letI : NeZero (2 * m) := ⟨by omega⟩
      obtain ⟨e⟩ := he

      have hstep (i : Fin m) : i + 1 ≠ i := by
        intro h
        have hv := congrArg Fin.val h
        rw [stepVal hm] at hv
        split at hv <;> omega
      have hnoBacktrack (i j : Fin m) (hij : i + 1 = j) (hji : j + 1 = i) :
          False := by
        have hi := congrArg Fin.val hij
        have hj := congrArg Fin.val hji
        rw [stepVal hm i] at hi
        rw [stepVal hm j] at hj
        split at hi <;> split at hj <;> omega

      have hmids : ∀ i : Fin m, ∃ x : Fin n,
          G.Adj (e i).val x ∧ G.Adj (e (i + 1)).val x := by
        intro i
        have h := e.toHom.map_adj ((cycleAdj hm i (i + 1)).mpr (Or.inl rfl))
        exact ((qAdj (e i) (e (i + 1))).mp h).2
      choose mid leftAdj rightAdj using hmids
      have midDegree (i : Fin m) : G.degree (mid i) = 3 :=
        portDegree (e i) (leftAdj i)
      have onEdge (i : Fin m) (a : A) (ha : G.Adj a.val (mid i)) :
          a = e i ∨ a = e (i + 1) := by
        by_cases h : a = e i
        · exact Or.inl h
        · have hne : e i ≠ e (i + 1) :=
            fun heq => hstep i (e.injective heq).symm
          exact Or.inr
            ((otherUnique (e i) (mid i) (leftAdj i) a (Ne.symm h) ha).trans
              (otherUnique (e i) (mid i) (leftAdj i) (e (i + 1)) hne
                (rightAdj i)).symm)
      have midInj : Function.Injective mid := by
        intro i j hij
        have hL : G.Adj (e j).val (mid i) := by
          rw [hij]
          exact leftAdj j
        have hR : G.Adj (e (j + 1)).val (mid i) := by
          rw [hij]
          exact rightAdj j
        rcases onEdge i (e j) hL with h | h
        · exact (e.injective h).symm
        · rcases onEdge i (e (j + 1)) hR with h' | h'
          · exact (hnoBacktrack i j (e.injective h).symm (e.injective h')).elim
          · exact (hstep j (e.injective (h'.trans h.symm))).elim

      let index (i : Fin (2 * m)) : Fin m := ⟨i.val / 2, by have := i.isLt; omega⟩
      let f (i : Fin (2 * m)) : Fin n :=
        if i.val % 2 = 0 then (e (index i)).val else mid (index i)
      have h6 : 3 ≤ 2 * m := by omega

      have hsuccessor (i : Fin (2 * m)) :
          ((i + 1).val % 2 = 0 ↔ i.val % 2 ≠ 0) ∧
          index (i + 1) = if i.val % 2 = 0 then index i else index i + 1 := by
        have hi := i.isLt
        have hs := stepVal h6 i
        constructor
        · split at hs <;> omega
        · by_cases hp : i.val % 2 = 0
          · rw [if_pos hp]
            apply Fin.ext
            change (i + 1).val / 2 = i.val / 2
            split at hs <;> omega
          · rw [if_neg hp]
            apply Fin.ext
            change (i + 1).val / 2 = (index i + 1).val
            rw [stepVal hm (index i)]
            change (i + 1).val / 2 =
              (if i.val / 2 + 1 < m then i.val / 2 + 1 else 0)
            split at hs <;> split <;> omega

      have hfAdj (i : Fin (2 * m)) : G.Adj (f i) (f (i + 1)) := by
        obtain ⟨hp, hi⟩ := hsuccessor i
        by_cases hz : i.val % 2 = 0
        · have hnz : (i + 1).val % 2 ≠ 0 := fun h => hp.mp h hz
          rw [if_pos hz] at hi
          simpa only [f, if_pos hz, if_neg hnz, hi] using leftAdj (index i)
        · have hz' := hp.mpr hz
          rw [if_neg hz] at hi
          simpa only [f, if_neg hz, if_pos hz', hi] using (rightAdj (index i)).symm

      have recover (i j : Fin (2 * m)) (hi : index i = index j)
          (hp : i.val % 2 = j.val % 2) : i = j := by
        have hv := congrArg Fin.val hi
        change i.val / 2 = j.val / 2 at hv
        exact Fin.ext (by omega)
      have hf : Function.Injective f := by
        intro i j hij
        by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
        · simp only [f, if_pos hi, if_pos hj] at hij
          exact recover i j (e.injective (Subtype.ext hij)) (by omega)
        · simp only [f, if_pos hi, if_neg hj] at hij
          have hd : 4 = 3 := (e (index i)).property.symm.trans
            ((congrArg (fun x : Fin n => G.degree x) hij).trans (midDegree (index j)))
          omega
        · simp only [f, if_neg hi, if_pos hj] at hij
          have hd : 4 = 3 := (e (index j)).property.symm.trans
            ((congrArg (fun x : Fin n => G.degree x) hij.symm).trans (midDegree (index i)))
          omega
        · simp only [f, if_neg hi, if_neg hj] at hij
          exact recover i j (midInj hij) (by omega)

      refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
      intro i j hij
      change G.Adj (f i) (f j)
      rcases (cycleAdj h6 i j).mp hij with h | h
      · rw [← h]
        exact hfAdj i
      · rw [← h]
        exact (hfAdj j).symm

    have hno4 : ¬ (cycleGraph 4 ⊑ Q) := fun h => hno8 (lift 4 (by decide) h)
    have hp : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ Q := by
      by_cases htri : cycleGraph 3 ⊑ Q
      · exact h2 A Q hA hregular hno4 htri
      · exact h1 A Q hA hregular hno4 htri
    obtain ⟨k, hk, hc⟩ := hp
    have hk4 : (2 : ℕ) ^ 2 ≤ 2 ^ k :=
      Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) hk
    change 4 ≤ (2 : ℕ) ^ k at hk4
    have hm : 3 ≤ 2 * (2 : ℕ) ^ k := by omega
    obtain ⟨v, c, hcycle, hlength⟩ :=
      (cycleGraph_isContained_iff hm).mp (lift (2 ^ k) (by omega) hc)
    refine ⟨k + 1, v, c, by omega, hcycle, ?_⟩
    rw [hlength, pow_succ, Nat.mul_comm]

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R2
