import OMAStatements.S_mo_458119

open OMA.S_mo_458119
open scoped BigOperators

namespace CactusCapacity

private theorem val_tick {n : ℕ} (i : Fin (n+2)) :
    (i+1 : Fin (n+2)).val = (i.val+1) % (n+2) := by
  rw [Fin.val_add, Fin.val_one]

private theorem tick_ne {n : ℕ} (i : Fin (n+2)) : i ≠ i+1 := by
  intro h
  have he := congrArg Fin.val h
  rw [val_tick] at he
  have hi := i.isLt
  by_cases ht : i.val+1 < n+2
  · rw [Nat.mod_eq_of_lt ht] at he
    omega
  · have hs : i.val+1 = n+2 := by omega
    rw [hs, Nat.mod_self] at he
    omega

private theorem sum_tick {n : ℕ} {R : Type*} [AddCommMonoid R]
    (f : Fin (n+2) → R) : (∑ i, f (i+1)) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin (n+2))) f

private theorem two_crossings {n : ℕ} (q : Fin (n+2) → Bool) (hq : nontrivialCut q) :
    ∃ a b, a ≠ b ∧ q a ≠ q (a+1) ∧ q b ≠ q (b+1) := by
  classical
  have hex : ∃ i, q i ≠ q (i+1) := by
    by_contra! h
    have hall (i : Fin (n+2)) : q i = q 0 := by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        have he : (i.castSucc : Fin (n+2)) + 1 = i.succ := by
          apply Fin.ext
          rw [val_tick, Nat.mod_eq_of_lt]
          · rfl
          · exact i.succ.isLt
        exact (congrArg q he).symm.trans ((h i.castSucc).symm.trans ih)
    rcases hq with ⟨a,b,hne⟩
    exact hne ((hall a).trans (hall b).symm)
  obtain ⟨a,ha⟩ := hex
  refine ⟨a, ?_⟩
  by_contra! h
  let f (i : Fin (n+2)) : ℤ := if q i then 1 else 0
  have hzero : (∑ i, (f i - f (i+1))) = 0 := by
    rw [Finset.sum_sub_distrib, sum_tick, sub_self]
  rw [Finset.sum_eq_single a] at hzero
  · have hfa : f a = f (a+1) := sub_eq_zero.mp hzero
    cases h₁ : q a <;> cases h₂ : q (a+1) <;> simp_all [f]
  · intro b _ hb
    have hsame : q b = q (b+1) := h b (Ne.symm hb) ha
    simp [f, hsame]
  · simp

private theorem realize_pair {n : ℕ} (x : Fin (n+2) → ℝ)
    (a b : Fin (n+2)) (hab : a < b) :
    ∃ q, nontrivialCut q ∧ cutValue (cycle n) x q = x a+x b := by
  let q (i : Fin (n+2)) : Bool := decide (a.val < i.val ∧ i.val ≤ b.val)
  have hv : a.val < b.val := hab
  have hcross (i : Fin (n+2)) : q i ≠ q (i+1) ↔ i=a ∨ i=b := by
    change (decide (a.val < i.val ∧ i.val ≤ b.val) ≠
        decide (a.val < (i+1 : Fin (n+2)).val ∧ (i+1 : Fin (n+2)).val ≤ b.val)) ↔ _
    rw [Fin.ext_iff, Fin.ext_iff]
    have hi := i.isLt
    have hb := b.isLt
    by_cases ht : i.val+1 < n+2
    · rw [val_tick, Nat.mod_eq_of_lt ht]
      by_cases h₁ : a.val < i.val ∧ i.val ≤ b.val <;>
        by_cases h₂ : a.val < i.val+1 ∧ i.val+1 ≤ b.val <;>
        simp [h₁, h₂] <;> omega
    · have hlast : i.val+1 = n+2 := by omega
      rw [val_tick, hlast, Nat.mod_self]
      by_cases h₁ : a.val < i.val ∧ i.val ≤ b.val <;>
        simp [h₁] <;> omega
  refine ⟨q, ⟨a,b,?_⟩, ?_⟩
  · simp [q, hab]
  · simp only [cutValue, cycle, id_eq, hcross]
    rw [← Finset.sum_filter]
    have hs : (Finset.univ.filter (fun i : Fin (n+2) => i=a ∨ i=b)) = {a,b} := by
      ext i
      simp
    rw [hs]
    simp [hab.ne]

private theorem cycle_cuts (n : ℕ) (k : ℝ) (x : Fin (n+2) → ℝ) (hx : ∀ i, 0 ≤ x i) :
    cutConnected (cycle n) k x ↔ pairCuts k x := by
  constructor
  · intro h a b hab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · obtain ⟨q,hq,he⟩ := realize_pair x a b hlt
      exact he ▸ h q hq
    · obtain ⟨q,hq,he⟩ := realize_pair x b a hgt
      simpa only [he, add_comm] using h q hq
  · intro h q hq
    obtain ⟨a,b,hab,ha,hb⟩ := two_crossings q hq
    apply (h a b hab).trans
    have hsm : ({a,b} : Finset (Fin (n+2))) ⊆
        Finset.univ.filter (fun i => q i ≠ q (i+1)) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [ha,hb]
    calc
      x a+x b = ∑ i ∈ ({a,b} : Finset (Fin (n+2))), x i := by simp [hab]
      _ ≤ ∑ i ∈ (Finset.univ.filter fun i => q i ≠ q (i+1)), x i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsm (fun i _ _ => hx i)
      _ = cutValue (cycle n) x q := by rw [Finset.sum_filter]; rfl

private theorem two_smallest {E : Type*} (k : ℝ) (cap : E → ℝ) (e f : E)
    (hef : e ≠ f) (he : ∀ i, cap e ≤ cap i) (hf : ∀ i, i ≠ e → cap f ≤ cap i) :
    pairCuts k cap ↔ k ≤ cap e + cap f := by
  constructor
  · intro h
    exact h e f hef
  · intro h a b hab
    by_cases hb : b=e
    · subst b
      rw [add_comm (cap a)]
      exact h.trans (add_le_add (le_refl _) (hf a hab))
    · exact h.trans (add_le_add (he a) (hf b hb))

private theorem cycle_optimal (n : ℕ) (k : ℝ) (cap : Fin (n+2) → ℝ) (e : Fin (n+2))
    (hk : 0 ≤ k) (hcap : ∀ i, 0 ≤ cap i) (hmin : ∀ i, cap e ≤ cap i) :
    ((∃ x, installation (cycle n) k cap x) ↔ pairCuts k cap) ∧
    (pairCuts k cap →
      installation (cycle n) k cap (allocateCycle k cap e) ∧
      (∑ i, allocateCycle k cap e i) =
        (if k/2 ≤ cap e then ((n : ℝ)+2)*(k/2) else cap e+((n : ℝ)+1)*(k-cap e)) ∧
      ∀ x, installation (cycle n) k cap x → (∑ i, allocateCycle k cap e i) ≤ ∑ i, x i) := by
  have hfeas (hc : pairCuts k cap) : installation (cycle n) k cap (allocateCycle k cap e) := by
    by_cases hlarge : k/2 ≤ cap e
    · have hnn (i : Fin (n+2)) : 0 ≤ allocateCycle k cap e i := by
        simp only [allocateCycle, if_pos hlarge]
        linarith
      refine ⟨fun i => ⟨hnn i, by simpa [allocateCycle,hlarge] using hlarge.trans (hmin i)⟩,
        (cycle_cuts _ _ _ hnn).2 ?_⟩
      intro a b _
      simp only [allocateCycle, if_pos hlarge]
      linarith
    · have hnn (i : Fin (n+2)) : 0 ≤ allocateCycle k cap e i := by
        by_cases hi : i=e
        · simpa [allocateCycle,hlarge,hi] using hcap e
        · simp only [allocateCycle, if_neg hlarge, if_neg hi]
          linarith
      refine ⟨fun i => ⟨hnn i, ?_⟩, (cycle_cuts _ _ _ hnn).2 ?_⟩
      · by_cases hi : i=e
        · simp [allocateCycle,hlarge,hi]
        · have he := hc i e hi
          simp only [allocateCycle, if_neg hlarge, if_neg hi]
          linarith
      · intro a b hab
        by_cases ha : a=e <;> by_cases hb : b=e
        · exact (hab (ha.trans hb.symm)).elim
        · simp only [allocateCycle, if_neg hlarge, if_pos ha, if_neg hb]
          linarith
        · simp only [allocateCycle, if_neg hlarge, if_neg ha, if_pos hb]
          linarith
        · simp only [allocateCycle, if_neg hlarge, if_neg ha, if_neg hb]
          linarith
  have hcost : (∑ i, allocateCycle k cap e i) =
      (if k/2 ≤ cap e then ((n : ℝ)+2)*(k/2) else cap e+((n : ℝ)+1)*(k-cap e)) := by
    by_cases hlarge : k/2 ≤ cap e
    · simp [allocateCycle, hlarge, nsmul_eq_mul, Nat.cast_add]
    · have hOne : allocateCycle k cap e e = cap e := by simp [allocateCycle,hlarge]
      have hrest (i : Fin (n+2)) (hi : i ∈ Finset.univ.erase e) :
          allocateCycle k cap e i = k-cap e := by
        simp [allocateCycle,hlarge,(Finset.mem_erase.mp hi).1]
      have hcard : (Finset.univ.erase e).card = n+1 := by
        simp [Finset.card_erase_of_mem]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e), hOne, if_neg hlarge,
        Finset.sum_congr rfl hrest]
      simp only [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
  refine ⟨?_, fun hc => ⟨hfeas hc,hcost,?_⟩⟩
  · constructor
    · rintro ⟨x,hx⟩ a b hab
      have hp := (cycle_cuts _ _ _ (fun i => (hx.1 i).1)).1 hx.2 a b hab
      exact hp.trans (add_le_add (hx.1 a).2 (hx.1 b).2)
    · intro hc
      exact ⟨_, hfeas hc⟩
  · intro x hx
    have hp := (cycle_cuts _ _ _ (fun i => (hx.1 i).1)).1 hx.2
    rw [hcost]
    by_cases hlarge : k/2 ≤ cap e
    · have ha : (∑ _ : Fin (n+2), k) ≤ ∑ i, (x i+x (i+1)) :=
        Finset.sum_le_sum (fun i _ => hp i (i+1) (tick_ne i))
      rw [Finset.sum_add_distrib, sum_tick] at ha
      simp [nsmul_eq_mul, Nat.cast_add] at ha
      rw [if_pos hlarge]
      linarith
    · have hc : x e ≤ cap e := (hx.1 e).2
      have hb : (∑ _ ∈ Finset.univ.erase e, (k-x e)) ≤
          ∑ i ∈ Finset.univ.erase e, x i := by
        apply Finset.sum_le_sum
        intro i hi
        have h := hp i e (Finset.mem_erase.mp hi).1
        linarith
      have hcard : (Finset.univ.erase e).card = n+1 := by
        simp [Finset.card_erase_of_mem]
      simp only [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hb
      have hne : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have hmon := mul_nonneg hne (sub_nonneg.mpr hc)
      rw [if_neg hlarge, ← Finset.sum_erase_add _ _ (Finset.mem_univ e)]
      nlinarith

private theorem bridge_cuts (k : ℝ) (cap x : Unit → ℝ) :
    installation bridge k cap x ↔ 0 ≤ x () ∧ x () ≤ cap () ∧ k ≤ x () := by
  constructor
  · rintro ⟨hb,hc⟩
    have hi := hc Option.isSome ⟨none, some (), by decide⟩
    exact ⟨(hb ()).1,(hb ()).2,by simpa [cutValue, bridge] using hi⟩
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨fun e => by cases e; exact ⟨h₁,h₂⟩, ?_⟩
    intro q hq
    have hsep : q none ≠ q (some ()) := by
      rcases hq with ⟨a,b,hne⟩
      intro hs
      apply hne
      have he (v : Option Unit) : q v = q none := by
        cases v with
        | none => rfl
        | some u => cases u; exact hs.symm
      exact (he a).trans (he b).symm
    simpa [cutValue,bridge,hsep] using h₃

private theorem relabel_installation {V W E : Type*} [Fintype E]
    (φ : V ≃ W) (g : Network V E) (k : ℝ) (cap x : E → ℝ) :
    installation (relabel φ g) k cap x ↔ installation g k cap x := by
  constructor
  · rintro ⟨hx,hcut⟩
    refine ⟨hx, ?_⟩
    intro q hq
    obtain ⟨a,b,hab⟩ := hq
    have hq' : nontrivialCut (q ∘ φ.symm) := by
      exact ⟨φ a, φ b, by simpa using hab⟩
    simpa only [cutValue, relabel, Function.comp_apply, Equiv.symm_apply_apply] using
      hcut (q ∘ φ.symm) hq'
  · rintro ⟨hx,hcut⟩
    refine ⟨hx, ?_⟩
    intro q hq
    obtain ⟨a,b,hab⟩ := hq
    have hq' : nontrivialCut (q ∘ φ) := by
      exact ⟨φ.symm a, φ.symm b, by simpa using hab⟩
    have he : cutValue g x (q ∘ φ) = cutValue (relabel φ g) x q := by rfl
    rw [← he]
    exact hcut (q ∘ φ) hq'

private def extendLeft {A B : Type*} (q : Option A → Bool) : Option (A ⊕ B) → Bool
  | none => q none
  | some (.inl a) => q (some a)
  | some (.inr _) => q none

private def extendRight {A B : Type*} (q : Option B → Bool) : Option (A ⊕ B) → Bool
  | none => q none
  | some (.inl _) => q none
  | some (.inr b) => q (some b)

private theorem gluing_cuts {A B E F : Type*} [Fintype E] [Fintype F]
    (g : Network (Option A) E) (h : Network (Option B) F) (k : ℝ)
    (ca x : E → ℝ) (cb y : F → ℝ) :
    (installation (glue g h) k (Sum.elim ca cb) (Sum.elim x y) ↔
      installation g k ca x ∧ installation h k cb y) ∧
    (∑ i : E ⊕ F, Sum.elim x y i) = (∑ e, x e) + ∑ f, y f := by
  have hvalue (q : Option (A ⊕ B) → Bool) :
      cutValue (glue g h) (Sum.elim x y) q =
        cutValue g x (q ∘ leftVertex) + cutValue h y (q ∘ rightVertex) := by
    simp only [cutValue, glue, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    rfl
  refine ⟨?_, by simp [Fintype.sum_sum_type]⟩
  constructor
  · rintro ⟨hx,hcut⟩
    refine ⟨⟨fun e => hx (.inl e), ?_⟩, ⟨fun f => hx (.inr f), ?_⟩⟩
    · intro q hq
      have hg : extendLeft (B := B) q ∘ leftVertex = q := by
        funext a
        cases a <;> rfl
      have hh : extendLeft (B := B) q ∘ rightVertex = fun _ => q none := by
        funext b
        cases b <;> rfl
      have hnon : nontrivialCut (extendLeft (B := B) q) := by
        obtain ⟨a,b,hab⟩ := hq
        have ha := congrFun hg a
        have hb := congrFun hg b
        change extendLeft q (leftVertex a) = q a at ha
        change extendLeft q (leftVertex b) = q b at hb
        exact ⟨leftVertex a, leftVertex b, fun he => hab (ha.symm.trans (he.trans hb))⟩
      have hres := hcut _ hnon
      rw [hvalue, hg, hh] at hres
      simpa [cutValue] using hres
    · intro q hq
      have hg : extendRight (A := A) q ∘ leftVertex = fun _ => q none := by
        funext a
        cases a <;> rfl
      have hh : extendRight (A := A) q ∘ rightVertex = q := by
        funext b
        cases b <;> rfl
      have hnon : nontrivialCut (extendRight (A := A) q) := by
        obtain ⟨a,b,hab⟩ := hq
        have ha := congrFun hh a
        have hb := congrFun hh b
        change extendRight q (rightVertex a) = q a at ha
        change extendRight q (rightVertex b) = q b at hb
        exact ⟨rightVertex a, rightVertex b, fun he => hab (ha.symm.trans (he.trans hb))⟩
      have hres := hcut _ hnon
      rw [hvalue, hg, hh] at hres
      simpa [cutValue] using hres
  · rintro ⟨hg,hh⟩
    refine ⟨fun e => by cases e with | inl e => exact hg.1 e | inr f => exact hh.1 f, ?_⟩
    intro q hq
    have hn : nontrivialCut (q ∘ leftVertex) ∨ nontrivialCut (q ∘ rightVertex) := by
      by_cases hL : nontrivialCut (q ∘ leftVertex)
      · exact Or.inl hL
      by_cases hR : nontrivialCut (q ∘ rightVertex)
      · exact Or.inr hR
      exfalso
      have hconstant (v : Option (A ⊕ B)) : q v = q none := by
        cases v with
        | none => rfl
        | some v =>
          cases v with
          | inl a =>
            by_contra he
            exact hL ⟨some a,none,he⟩
          | inr b =>
            by_contra he
            exact hR ⟨some b,none,he⟩
      obtain ⟨a,b,hab⟩ := hq
      exact hab ((hconstant a).trans (hconstant b).symm)
    have hgn : 0 ≤ cutValue g x (q ∘ leftVertex) := by
      apply Finset.sum_nonneg
      intro e _
      split
      · exact (hg.1 e).1
      · exact le_rfl
    have hhn : 0 ≤ cutValue h y (q ∘ rightVertex) := by
      apply Finset.sum_nonneg
      intro f _
      split
      · exact (hh.1 f).1
      · exact le_rfl
    rw [hvalue]
    rcases hn with hgn' | hhn'
    · linarith [hg.2 _ hgn']
    · linarith [hh.2 _ hhn']

end CactusCapacity

theorem OMA.solution : type_of% @OMA.S_mo_458119.main :=
  ⟨CactusCapacity.cycle_cuts, CactusCapacity.two_smallest, CactusCapacity.cycle_optimal,
    CactusCapacity.bridge_cuts, CactusCapacity.relabel_installation, CactusCapacity.gluing_cuts⟩
