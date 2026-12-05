import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R5
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-! Finite cyclic progression extraction and interval-window averaging.
Parent reduction: drdedge, PR84814. The graph estimate uses the Mathlib Turan formalization by Jeremy Tan.
The elementary interval AP helpers are reused from my own accepted lift96202 proof. -/

open Finset
open scoped BigOperators

theorem m1_independent_count {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
      (Fintype.card V) ^ 2 ≤ I.card * (Fintype.card V + 2 * G.edgeFinset.card) := by
  classical
  by_cases hV : Nonempty V
  · letI : Nonempty V := hV
    obtain ⟨I, hI⟩ := SimpleGraph.maximumIndepSet_exists (G := G)
    have hr : 1 ≤ I.card := by
      have hh := hI.maximum {Classical.choice hV} (by simp)
      simpa using hh
    let n := Fintype.card V
    have hn : 1 ≤ n := hr.trans (by simpa [n] using I.card_le_univ)
    have hcf : Gᶜ.CliqueFree (I.card + 1) := by
      intro T hT
      have hi : G.IsIndepSet (T : Set V) := by
        exact (SimpleGraph.isClique_compl G).mp hT.1
      have hb := hI.maximum T hi
      have hc := hT.2
      omega
    have he : Gᶜ.edgeFinset.card ≤
        (SimpleGraph.turanGraph n I.card).edgeFinset.card := by
      simpa only [n, SimpleGraph.card_edgeFinset_turanGraph] using hcf.card_edgeFinset_le
    have ht : 2 * I.card * Gᶜ.edgeFinset.card ≤ (I.card - 1) * n ^ 2 :=
      (Nat.mul_le_mul_left _ he).trans
        (SimpleGraph.mul_card_edgeFinset_turanGraph_le (n := n) (r := I.card))
    have hd (v : V) : G.degree v + Gᶜ.degree v = n - 1 := by
      rw [SimpleGraph.degree_compl]
      have hh := G.degree_lt_card_verts v
      dsimp [n]
      omega
    have hs : 2 * G.edgeFinset.card + 2 * Gᶜ.edgeFinset.card = n * (n - 1) := by
      calc
        _ = (∑ v : V, G.degree v) + ∑ v : V, Gᶜ.degree v := by
          rw [G.sum_degrees_eq_twice_card_edges, Gᶜ.sum_degrees_eq_twice_card_edges]
        _ = ∑ v : V, (G.degree v + Gᶜ.degree v) := (Finset.sum_add_distrib).symm
        _ = ∑ _v : V, (n - 1) := Finset.sum_congr rfl (fun v _ => hd v)
        _ = n * (n - 1) := by simp [n]
    have hs' : 2 * (G.edgeFinset.card + Gᶜ.edgeFinset.card) + n = n ^ 2 := by
      calc
        _ = n * (n - 1) + n := by nlinarith only [hs]
        _ = n * ((n - 1) + 1) := by ring
        _ = n ^ 2 := by rw [Nat.sub_add_cancel hn]; ring
    have hm := congrArg (fun z : ℕ => I.card * z) hs'
    have hpred : (I.card - 1) * n ^ 2 + n ^ 2 = I.card * n ^ 2 := by
      calc
        _ = ((I.card - 1) + 1) * n ^ 2 := by ring
        _ = I.card * n ^ 2 := by rw [Nat.sub_add_cancel hr]
    refine ⟨I, hI.isIndepSet, ?_⟩
    change n ^ 2 ≤ I.card * (n + 2 * G.edgeFinset.card)
    nlinarith only [ht, hm, hpred]
  · letI : IsEmpty V := ⟨fun v => hV ⟨v⟩⟩
    exact ⟨∅, by simp, by simp⟩


theorem m1_endpoint_extract {K : Type*} [Fintype K] [Field K] [DecidableEq K]
    (k : ℕ) (hk : 2 ≤ k) (hc : ((k - 1 : ℕ) : K) ≠ 0) (A : Finset K) :
    ∃ B ⊆ A,
      (∀ a d : K, (∀ i : Fin k, a + (i.val : K) * d ∈ B) → d = 0) ∧
      A.card ^ 2 ≤ B.card *
        (Finset.univ.filter fun u : K × K =>
          ∀ i : Fin k, u.1 + (i.val : K) * u.2 ∈ A).card := by
  classical
  let c : K := ((k - 1 : ℕ) : K)
  change c ≠ 0 at hc
  let V := {x : K // x ∈ A}
  let G : SimpleGraph V :=
    { Adj := fun a b => a ≠ b ∧
        ∀ i : Fin k, a.val + (i.val : K) * ((b.val - a.val) / c) ∈ A
      symm := by
        constructor
        intro a b hab
        refine ⟨Ne.symm hab.1, ?_⟩
        intro i
        let j : Fin k := ⟨k - 1 - i.val, by omega⟩
        have hj : (j.val : K) = c - (i.val : K) := by
          dsimp [j, c]
          exact Nat.cast_sub (by omega)
        have he :
            b.val + (i.val : K) * ((a.val - b.val) / c) =
              a.val + (j.val : K) * ((b.val - a.val) / c) := by
          rw [hj]
          field_simp [hc] <;> ring
        rw [he]
        exact hab.2 j
      loopless := by
        constructor
        intro a h
        exact h.1 rfl }
  let P : Finset (K × K) := Finset.univ.filter fun u =>
    ∀ i : Fin k, u.1 + (i.val : K) * u.2 ∈ A
  let Q := Σ a : V, {b : V // b ∈ insert a (G.neighborFinset a)}
  let f : {u : K × K // u ∈ P} → Q := fun u => by
    have hAP := (Finset.mem_filter.mp u.property).2
    have h0 : u.val.1 ∈ A := by
      simpa using hAP ⟨0, by omega⟩
    have hlast : u.val.1 + c * u.val.2 ∈ A := by
      exact hAP ⟨k - 1, by omega⟩
    let a : V := ⟨u.val.1, h0⟩
    let b : V := ⟨u.val.1 + c * u.val.2, hlast⟩
    have hclosed : b ∈ insert a (G.neighborFinset a) := by
      apply Finset.mem_insert.mpr
      by_cases hh : b = a
      · exact Or.inl hh
      · right
        rw [SimpleGraph.mem_neighborFinset]
        refine ⟨Ne.symm hh, ?_⟩
        have hnorm : (b.val - a.val) / c = u.val.2 := by
          dsimp [a, b]
          field_simp [hc] <;> ring
        intro i
        change a.val + (i.val : K) * ((b.val - a.val) / c) ∈ A
        rw [hnorm]
        exact hAP i
    exact ⟨a, ⟨b, hclosed⟩⟩
  have hinj : Function.Injective f := by
    intro u v huv
    have h0 := congrArg (fun x : Q => x.1.val) huv
    have h1 := congrArg (fun x : Q => x.2.val.val) huv
    change u.val.1 = v.val.1 at h0
    change u.val.1 + c * u.val.2 = v.val.1 + c * v.val.2 at h1
    rw [h0] at h1
    have hd : u.val.2 = v.val.2 :=
      mul_left_cancel₀ hc (add_left_cancel h1)
    exact Subtype.ext (Prod.ext h0 hd)
  have hsurj : Function.Surjective f := by
    rintro ⟨a, b⟩
    let d : K := (b.val.val - a.val) / c
    have hAP : ∀ i : Fin k, a.val + (i.val : K) * d ∈ A := by
      rcases Finset.mem_insert.mp b.property with hba | hb
      · have hd : d = 0 := by
          dsimp [d]
          rw [congrArg Subtype.val hba]
          simp
        intro i
        simpa [hd] using a.property
      · have h : G.Adj a b.val := by simpa only [SimpleGraph.mem_neighborFinset] using hb
        exact h.2
    have hp : (a.val, d) ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAP⟩
    refine ⟨⟨(a.val, d), hp⟩, ?_⟩
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Subtype.ext
      apply Subtype.ext
      change a.val + c * d = b.val.val
      dsimp [d]
      field_simp [hc] <;> ring
  have hclosedcard (a : V) :
      (insert a (G.neighborFinset a)).card = G.degree a + 1 := by
    simp [SimpleGraph.card_neighborFinset_eq_degree]
  have hQ : Fintype.card Q = Fintype.card V + 2 * G.edgeFinset.card := by
    dsimp only [Q]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_coe, hclosedcard, Finset.sum_add_distrib]
    rw [G.sum_degrees_eq_twice_card_edges]
    simp [Nat.add_comm]
  have hP : P.card = Fintype.card V + 2 * G.edgeFinset.card := by
    calc
      _ = Fintype.card {u : K × K // u ∈ P} := by simp
      _ = Fintype.card Q :=
        Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)
      _ = _ := hQ
  obtain ⟨I, hI, hbound⟩ := m1_independent_count G
  let B : Finset K := I.image Subtype.val
  have hBA : B ⊆ A := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact a.property
  have hBcard : B.card = I.card :=
    Finset.card_image_of_injective I Subtype.val_injective
  have hfree : ∀ a d : K, (∀ i : Fin k, a + (i.val : K) * d ∈ B) → d = 0 := by
    intro a d hAP
    by_contra hdn
    have ha : a ∈ B := by simpa using hAP ⟨0, by omega⟩
    have hb : a + c * d ∈ B := hAP ⟨k - 1, by omega⟩
    obtain ⟨u, hu, hua⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, hvb⟩ := Finset.mem_image.mp hb
    have huv : u ≠ v := by
      intro he
      have hh := congrArg Subtype.val he
      rw [hua, hvb] at hh
      have hz : c * d = 0 := by linear_combination -hh
      exact (mul_ne_zero hc hdn) hz
    have hadj : G.Adj u v := by
      refine ⟨huv, ?_⟩
      have hnorm : (v.val - u.val) / c = d := by
        rw [hua, hvb]
        field_simp [hc] <;> ring
      intro i
      change u.val + (i.val : K) * ((v.val - u.val) / c) ∈ A
      rw [hnorm, hua]
      exact hBA (hAP i)
    exact hI hu hv huv hadj
  refine ⟨B, hBA, hfree, ?_⟩
  change A.card ^ 2 ≤ B.card * P.card
  have hn : Fintype.card V = A.card := by simp [V]
  rw [hBcard, hP, ← hn]
  exact hbound

theorem m1_cyclic_extract (p : ℕ) (hp : p.Prime) [NeZero p]
    (k : ℕ) (hk : 2 ≤ k) (A : Finset (ZMod p)) :
    ∃ B ⊆ A,
      (∀ a d : ZMod p, (∀ i : Fin k, a + (i.val : ZMod p) * d ∈ B) → d = 0) ∧
      A.card ^ 2 ≤ B.card *
        (Finset.univ.filter fun u : ZMod p × ZMod p =>
          ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A).card := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hsmall : k ≤ p
  · have hc : ((k - 1 : ℕ) : ZMod p) ≠ 0 := by
      intro hz
      have hdiv := (ZMod.natCast_eq_zero_iff (k - 1) p).mp hz
      have hh := Nat.le_of_dvd (by omega : 0 < k - 1) hdiv
      omega
    exact m1_endpoint_extract k hk hc A
  · by_cases hA : A = Finset.univ
    · subst A
      refine ⟨{0}, by simp, ?_, ?_⟩
      · intro a d hAP
        have h0 : a = 0 := by simpa using hAP ⟨0, by omega⟩
        have h1 := hAP ⟨1, by omega⟩
        simpa [h0] using h1
      · simp [Fintype.card_prod, ZMod.card, pow_two]
    · let P : Finset (ZMod p × ZMod p) := Finset.univ.filter fun u =>
        ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A
      have hfree : ∀ a d : ZMod p,
          (∀ i : Fin k, a + (i.val : ZMod p) * d ∈ A) → d = 0 := by
        intro a d hAP
        by_contra hdn
        apply hA
        ext x
        simp only [Finset.mem_univ, iff_true]
        let q : ZMod p := (x - a) / d
        let j : Fin k := ⟨q.val, by
          have hh := ZMod.val_lt q
          omega⟩
        have hj := hAP j
        have he : a + (j.val : ZMod p) * d = x := by
          change a + (q.val : ZMod p) * d = x
          rw [ZMod.natCast_zmod_val]
          dsimp [q]
          field_simp [hdn] <;> ring
        rwa [he] at hj
      let D : Finset (ZMod p × ZMod p) := A.image fun x => (x, 0)
      have hD : D ⊆ P := by
        intro u hu
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro i
        simpa using hx
      have hDcard : D.card = A.card :=
        Finset.card_image_of_injective A (fun x y h => congrArg Prod.fst h)
      have hcount : A.card ≤ P.card := by
        rw [← hDcard]
        exact Finset.card_le_card hD
      refine ⟨A, Finset.Subset.rfl, hfree, ?_⟩
      change A.card ^ 2 ≤ A.card * P.card
      simpa [pow_two] using Nat.mul_le_mul_left A.card hcount

theorem m1_free_of_no_pos_ap {S : Finset ℕ} {k : ℕ}
    (hf : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    (S : Set ℕ).IsAPOfLengthFree k := by
  intro T hT hprog
  obtain ⟨a, d, hcardT, hterms⟩ := hprog
  by_cases hd : d = 0
  · have hsub : T ⊆ {a} := by
      intro x hx
      rw [hterms] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      simp [hd]
    have hs : T.Subsingleton := Set.subsingleton_of_subset_singleton hsub
    have hle : ENat.card T ≤ 1 :=
      (ENat.card_le_one_iff_subsingleton T).mpr ((Set.subsingleton_coe T).mpr hs)
    simpa only [hcardT] using hle
  · exfalso
    apply hf
    refine ⟨a, d, Nat.pos_of_ne_zero hd, ?_⟩
    intro i hi
    apply hT
    rw [hterms]
    refine ⟨i, ?_, ?_⟩
    · exact_mod_cast hi
    · simp
theorem m1_interval_card_le (k N : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (hf : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ Erdos142.r k N := by
  classical
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S,hS,hf,rfl⟩
  refine ⟨N,?_⟩
  rintro c ⟨T,hT,_,rfl⟩
  simpa using Finset.card_le_card hT


theorem m1_window_count (p M : ℕ) [NeZero p] (B : Finset (ZMod p)) :
    (∑ a : ZMod p, ((Finset.Icc 1 M).filter
      (fun j : ℕ => a + (j : ZMod p) ∈ B)).card) = M * B.card := by
  classical
  have htranslate (j : ℕ) :
      (∑ a : ZMod p, if a + (j : ZMod p) ∈ B then 1 else 0) = B.card := by
    calc
      _ = ∑ b : ZMod p, if b ∈ B then 1 else 0 := by
        exact Equiv.sum_comp (Equiv.addRight (j : ZMod p))
          (fun b : ZMod p => if b ∈ B then (1 : ℕ) else 0)
      _ = B.card := by simp [← Finset.card_filter]
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp_rw [htranslate]
  simp

theorem m1_window_bound (p : ℕ) [NeZero p] (k M : ℕ)
    (hk : 2 ≤ k) (hMp : M ≤ p) (B : Finset (ZMod p))
    (hB : ∀ a d : ZMod p,
      (∀ i : Fin k, a + (i.val : ZMod p) * d ∈ B) → d = 0) :
    M * B.card ≤ p * Erdos142.r k M := by
  classical
  let C : ZMod p → Finset ℕ := fun a =>
    (Finset.Icc 1 M).filter (fun j : ℕ => a + (j : ZMod p) ∈ B)
  have hcard (a : ZMod p) : (C a).card ≤ Erdos142.r k M := by
    apply m1_interval_card_le k M (C a) (Finset.filter_subset _ _)
    apply m1_free_of_no_pos_ap
    rintro ⟨b, d, hd, hAP⟩
    have hb : b ∈ C a := by simpa using hAP 0 (by omega)
    have hbd : b + d ∈ C a := by simpa using hAP 1 (by omega)
    have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
    have hbdI := Finset.mem_Icc.mp (Finset.mem_filter.mp hbd).1
    have hdp : d < p := by omega
    have hdz : (d : ZMod p) ≠ 0 := by
      intro hz
      have hdiv := (ZMod.natCast_eq_zero_iff d p).mp hz
      have := Nat.le_of_dvd hd hdiv
      omega
    apply hdz
    apply hB (a + (b : ZMod p))
    intro i
    have hi := (Finset.mem_filter.mp (hAP i.val i.isLt)).2
    simpa only [Nat.cast_add, Nat.cast_mul, add_assoc] using hi
  calc
    M * B.card = ∑ a : ZMod p, (C a).card := (m1_window_count p M B).symm
    _ ≤ ∑ a : ZMod p, Erdos142.r k M :=
      Finset.sum_le_sum (fun a _ => hcard a)
    _ = p * Erdos142.r k M := by simp [ZMod.card]

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R5.H1 := by
  constructor
  · intro p hp _ k hk A
    exact m1_cyclic_extract p hp k hk A
  · intro k p M hp _ hk _ hMp B hB
    exact m1_window_bound p k M (by omega) hMp B hB
