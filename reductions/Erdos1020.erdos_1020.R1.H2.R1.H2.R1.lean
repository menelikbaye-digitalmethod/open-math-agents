import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1
import Mathlib

/-!
At n = r k, average over permutations of one partition into k blocks of
size r. A family without a k-matching meets each partition in at most
k − 1 blocks, which gives the exact clique-size upper bound. The remaining
cases have r k < n. The 3-uniform branch is covered by Frankl's published
theorem, On the maximum number of edges in a hypergraph with given matching number.
-/

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1

open Finset

private theorem perm_maps_finset {V : Type*} [Fintype V] [DecidableEq V]
    {S T : Finset V} (h : S.card = T.card) :
    ∃ e : Equiv.Perm V, S.map e.toEmbedding = T := by
  let f := (S.equivFinOfCardEq h).trans (T.equivFinOfCardEq rfl).symm
  refine ⟨f.extendSubtype, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact f.extendSubtype_mem y hy
  · intro hx
    obtain ⟨y, he⟩ := f.surjective ⟨x,hx⟩
    exact Finset.mem_map.mpr ⟨y, y.property,
      (f.extendSubtype_apply_of_mem y y.property).trans (congrArg Subtype.val he)⟩

private theorem sum_perm_hits_eq {V : Type*} [Fintype V] [DecidableEq V]
    (B S T : Finset V) (h : S.card = T.card) :
    (∑ e : Equiv.Perm V, if B.map e.toEmbedding = S then (1 : ℕ) else 0) =
    ∑ e : Equiv.Perm V, if B.map e.toEmbedding = T then (1 : ℕ) else 0 := by
  classical
  obtain ⟨p, hp⟩ := perm_maps_finset h
  let f : Equiv.Perm V ≃ Equiv.Perm V :=
    ⟨fun e => e.trans p, fun e => e.trans p.symm,
      fun e => by ext x; simp, fun e => by ext x; simp⟩
  apply Fintype.sum_equiv f
  intro e
  have he : B.map (f e).toEmbedding = (B.map e.toEmbedding).map p.toEmbedding := by
    rw [Finset.map_map]
    rfl
  rw [he, ← hp]
  simp


private theorem averaged_uniform_slots {E I X : Type*} [Fintype E] [Nonempty E] [Fintype I]
    [DecidableEq X] (slot : E → I → X) (H U : Finset X) (hHU : H ⊆ U)
    (slot_mem : ∀ e i, slot e i ∈ U) (x0 : X)
    (uniform : ∀ i x, x ∈ U →
      (∑ e, if slot e i = x then (1:ℕ) else 0) =
        ∑ e, if slot e i = x0 then (1:ℕ) else 0)
    (m : ℕ) (bound : ∀ e, (∑ i, if slot e i ∈ H then (1:ℕ) else 0) ≤ m) :
    H.card * Fintype.card I ≤ m * U.card := by
  classical
  let hits := ∑ i, ∑ e, if slot e i = x0 then (1:ℕ) else 0
  have count (T : Finset X) (hT : T ⊆ U) :
      (∑ e, ∑ i, if slot e i ∈ T then (1:ℕ) else 0) = T.card * hits := by
    calc
      _ = ∑ e, ∑ i, ∑ x ∈ T, if slot e i = x then (1:ℕ) else 0 := by
        simp only [Finset.sum_ite_eq]
      _ = ∑ e, ∑ x ∈ T, ∑ i, if slot e i = x then (1:ℕ) else 0 := by
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x ∈ T, ∑ e, ∑ i, if slot e i = x then (1:ℕ) else 0 := Finset.sum_comm
      _ = ∑ x ∈ T, ∑ i, ∑ e, if slot e i = x then (1:ℕ) else 0 := by
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = T.card * hits := by
        have heq : ∀ x ∈ T, (∑ i, ∑ e, if slot e i = x then (1:ℕ) else 0) = hits := by
          intro x hx
          exact Finset.sum_congr rfl fun i _ => uniform i x (hT hx)
        rw [Finset.sum_congr rfl heq]
        simp
  have hcU := count U (Subset.rfl)
  simp [slot_mem] at hcU
  have hcH := count H hHU
  have hsum : H.card * hits ≤ Fintype.card E * m := by
    rw [← hcH]
    calc
      _ ≤ ∑ _ : E, m := Finset.sum_le_sum fun e _ => bound e
      _ = _ := by simp
  have hmul := Nat.mul_le_mul_right U.card hsum
  have hleft : H.card * hits * U.card = H.card * Fintype.card I * Fintype.card E := by
    calc
      _ = H.card * (U.card * hits) := by ring
      _ = _ := by rw [← hcU]; ring
  rw [hleft] at hmul
  have hright : Fintype.card E * m * U.card = (m * U.card) * Fintype.card E := by ring
  rw [hright] at hmul
  exact Nat.le_of_mul_le_mul_right hmul Fintype.card_pos


theorem matching_boundary_double_count {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (H : Finset (Finset (Fin (r*k))))
    (hH : H ⊆ (Finset.univ : Finset (Fin (r*k))).powersetCard r)
    (hNo : ¬ H.HasHypergraphMatching k) :
    H.card * k ≤ (k-1) * (r*k).choose r := by
  classical
  let U := (Finset.univ : Finset (Fin (r*k))).powersetCard r
  let block (i : Fin k) : Finset (Fin (r*k)) :=
    Finset.univ.map
      ⟨fun j : Fin r => finProdFinEquiv (j,i), fun _ _ he =>
        congrArg Prod.fst (finProdFinEquiv.injective he)⟩
  have hb (i : Fin k) : (block i).card = r := by simp [block]
  let slot (e : Equiv.Perm (Fin (r*k))) (i : Fin k) := (block i).map e.toEmbedding
  have hs (e : Equiv.Perm (Fin (r*k))) (i : Fin k) : slot e i ∈ U := by
    simp [slot, U, hb]
  have hd (e : Equiv.Perm (Fin (r*k))) {i j : Fin k} (hij : i ≠ j) :
      Disjoint (slot e i) (slot e j) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨u, hu, hx⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, hy⟩ := Finset.mem_map.mp hy
    have huv := e.injective (show e u = e v from hx.trans hy.symm)
    subst v
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hu
    obtain ⟨b, _, hb'⟩ := Finset.mem_map.mp hv
    have hPair : (a,i) = (b,j) :=
      finProdFinEquiv.injective (show finProdFinEquiv (a,i) = finProdFinEquiv (b,j)
        from ha.trans hb'.symm)
    exact hij (congrArg Prod.snd hPair)
  have hi (e : Equiv.Perm (Fin (r*k))) : Function.Injective (slot e) := by
    intro i j he
    by_contra hne
    have hdis := hd e hne
    rw [he, Finset.disjoint_self_iff_empty] at hdis
    have hpos : 0 < (slot e j).card := by simpa [slot, hb] using hr
    simp [hdis] at hpos
  have hbound (e : Equiv.Perm (Fin (r*k))) :
      (∑ i, if slot e i ∈ H then (1:ℕ) else 0) ≤ k-1 := by
    have hex : ∃ i : Fin k, slot e i ∉ H := by
      by_contra! hall
      let M := Finset.univ.image (slot e)
      apply hNo
      refine ⟨M, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact hall i
      · simp [M, Finset.card_image_of_injective _ (hi e)]
      · intro x hx y hy hxy
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        exact hd e (fun h => hxy (congrArg (slot e) h))
    obtain ⟨i, hni⟩ := hex
    have hsub : (Finset.univ.filter (fun j => slot e j ∈ H)) ⊆ Finset.univ.erase i := by
      intro j hj
      have hmem := (Finset.mem_filter.mp hj).2
      exact Finset.mem_erase.mpr ⟨fun he => hni (he ▸ hmem), Finset.mem_univ _⟩
    have hc := Finset.card_le_card hsub
    simpa using hc
  have hUniform : ∀ i x, x ∈ U →
      (∑ e, if slot e i = x then (1:ℕ) else 0) =
        ∑ e, if slot e i = block ⟨0,hk⟩ then (1:ℕ) else 0 := by
    intro i x hx
    apply sum_perm_hits_eq
    exact (Finset.mem_powersetCard.mp hx).2.trans (hb _).symm
  have h := averaged_uniform_slots slot H U hH hs (block ⟨0,hk⟩) hUniform (k-1) hbound
  simpa [U] using h


theorem matching_boundary_family_bound {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (H : Finset (Finset (Fin (r*k))))
    (hH : H ⊆ (Finset.univ : Finset (Fin (r*k))).powersetCard r)
    (hNo : ¬ H.HasHypergraphMatching k) :
    H.card ≤ (r*k-1).choose r := by
  have h := matching_boundary_double_count hr hk H hH hNo
  have hn : (r*k)-1+1 = r*k := Nat.sub_add_cancel (Nat.mul_pos hr hk)
  have hp := Nat.choose_mul_succ_eq (r*k-1) r
  have hn' : r*k - r = r*(k-1) := by rw [Nat.mul_sub, Nat.mul_one]
  rw [hn, hn'] at hp
  have hid : (r*k-1).choose r * k = (r*k).choose r * (k-1) := by
    apply Nat.eq_of_mul_eq_mul_left hr
    calc
      r * ((r*k-1).choose r * k) = (r*k-1).choose r * (r*k) := by ring
      _ = (r*k).choose r * (r*(k-1)) := hp
      _ = _ := by ring
  rw [Nat.mul_comm (k-1), ← hid] at h
  exact Nat.le_of_mul_le_mul_right h hk

/-- The strict middle range for triple systems. -/
def H1 : Prop := ∀ n k : ℕ, 3 ≤ k → 3*k < n → n < (2*k-1)*3-k+1 →
  Erdos1020.f n 3 k ≤ max ((3*k-1).choose 3) (n.choose 3 - (n-k+1).choose 3)

/-- The strict middle range for uniformity at least four. -/
def H2 : Prop := ∀ r : ℕ, 4 ≤ r → ∀ n k : ℕ, 3 ≤ k → r*k < n →
  n < (2*k-1)*r-k+1 →
  Erdos1020.f n r k ≤ max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r)

theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R1_H2_R1.H2 := by
  intro triples general r hr n k hk hnk hupper
  rcases eq_or_lt_of_le hnk with he | hstrict
  · subst n
    apply le_trans _ (le_max_left _ _)
    classical
    unfold Erdos1020.f Hypergraph.extremalNumber
    apply Finset.sup_le
    intro H hH
    simp only [Finset.mem_filter, Finset.mem_powerset] at hH
    obtain ⟨hsub, hmatch⟩ := hH
    exact matching_boundary_family_bound (by omega) (by omega) H
      hsub hmatch
  · by_cases hr3 : r = 3
    · subst r
      exact triples n k hk hstrict hupper
    · exact general r (by omega) n k hk hstrict hupper

end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1
