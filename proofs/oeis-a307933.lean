import OMAStatements.S_oeis_a307933
import Mathlib

/-!
Proof of Barker's conjectures for A307933.

Plan: every directed Hamiltonian path is a translate of one starting at 0, so the number of
directed Hamiltonian paths of the n-antiprism graph is 2n * e n, where e n counts those starting at
0. The combinatorial core is that e satisfies e k = e (k-1) + 2 e (k-2) + e (k-3) + 12 k - 16 for
k ≥ 6, with e 3 = 40, e 4 = 102, e 5 = 240. The rest is algebra, proved below.
-/

namespace OMA.S_oeis_a307933

open PowerSeries SimpleGraph

def stepZ (m : ℕ) : Fin 4 → ZMod m := ![1, 2, -1, -2]
def Seqs (m : ℕ) := {d : Fin (m-1) → Fin 4 // Function.Injective (Fin.partialSum (fun j => stepZ m (d j)))}
noncomputable def c (m : ℕ) : ℕ := Nat.card (Seqs m)

theorem zmod_ne (n : ℕ) (hn : 3 ≤ n) :
    (1 : ZMod (2*n)) ≠ 0 ∧ (2 : ZMod (2*n)) ≠ 0 ∧ (3 : ZMod (2*n)) ≠ 0 ∧ (4 : ZMod (2*n)) ≠ 0 := by
  have key : ∀ j : ℕ, 0 < j → j < 2*n → (j : ZMod (2*n)) ≠ 0 := by
    intro j hj0 hj h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hj0 h) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact_mod_cast key 1 (by omega) (by omega)
  · exact_mod_cast key 2 (by omega) (by omega)
  · exact_mod_cast key 3 (by omega) (by omega)
  · exact_mod_cast key 4 (by omega) (by omega)

theorem stepZ_injective (n : ℕ) (hn : 3 ≤ n) : Function.Injective (stepZ (2*n)) := by
  obtain ⟨h1, h2, h3, h4⟩ := zmod_ne n hn
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [stepZ] at h ⊢ <;>
    first
    | exact h1 (by linear_combination h) | exact h1 (by linear_combination -h)
    | exact h2 (by linear_combination h) | exact h2 (by linear_combination -h)
    | exact h3 (by linear_combination h) | exact h3 (by linear_combination -h)
    | exact h4 (by linear_combination h) | exact h4 (by linear_combination -h)

theorem stepZ_ne_zero (n : ℕ) (hn : 3 ≤ n) (k : Fin 4) : stepZ (2*n) k ≠ 0 := by
  obtain ⟨h1, h2, -, -⟩ := zmod_ne n hn
  fin_cases k <;> simp [stepZ, h1, h2]

theorem adj_iff (n : ℕ) (hn : 3 ≤ n) (a b : ZMod (2*n)) :
    (antiprism n).Adj a b ↔ ∃ k, b - a = stepZ (2*n) k := by
  simp only [antiprism, circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, (h | h) | (h | h)⟩
    · exact ⟨2, by simp [stepZ]; linear_combination -h⟩
    · exact ⟨3, by simp [stepZ]; linear_combination -h⟩
    · exact ⟨0, by simp [stepZ]; linear_combination h⟩
    · exact ⟨1, by simp [stepZ]; linear_combination h⟩
  · rintro ⟨k, hk⟩
    refine ⟨fun hab => stepZ_ne_zero n hn k (by rw [← hk, hab, sub_self]), ?_⟩
    fin_cases k <;> simp [stepZ] at hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr hk)
    · exact Or.inl (Or.inl (by linear_combination -hk))
    · exact Or.inl (Or.inr (by linear_combination -hk))

/-- Lists that are supports of Hamiltonian paths. -/
def hamLists (n : ℕ) : Set (List (ZMod (2 * n))) :=
  {l | l ≠ [] ∧ l.IsChain (antiprism n).Adj ∧ ∀ x, l.count x = 1}

theorem hamPaths_ncard_eq_lists (n : ℕ) : (hamPaths n).ncard = (hamLists n).ncard := by
  classical
  refine Set.ncard_congr (fun p _ => p.2.2.support) ?_ ?_ ?_
  · rintro ⟨u, v, w⟩ hp
    exact ⟨w.support_ne_nil, w.isChain_adj_support, hp⟩
  · rintro ⟨u, v, w⟩ ⟨u', v', w'⟩ _ _ h
    simp only at h
    have hu : u = u' := by
      have h1 := w.head_support; have h2 := w'.head_support
      rw [← h1, ← h2]; simp [h]
    subst hu
    have hv : v = v' := by
      have h1 := w.getLast_support; have h2 := w'.getLast_support
      rw [← h1, ← h2]; simp [h]
    subst hv
    rw [Walk.ext_support h]
  · rintro l ⟨hne, hc, hcount⟩
    refine ⟨⟨l.head hne, l.getLast hne, Walk.ofSupport l hne hc⟩, ?_, ?_⟩
    · show (Walk.ofSupport l hne hc).IsHamiltonian
      intro x; rw [Walk.support_ofSupport]; exact hcount x
    · exact Walk.support_ofSupport hne hc


/-- The list of vertices of the walk starting at `x.1` with steps `x.2`. -/
def psi (n : ℕ) (x : ZMod (2*n) × Seqs (2*n)) : List (ZMod (2*n)) :=
  List.ofFn (fun i : Fin (2*n-1+1) => x.1 + Fin.partialSum (fun j => stepZ (2*n) (x.2.1 j)) i)

/-- The step code of a difference. -/
def code {m : ℕ} (z : ZMod m) : Fin 4 := if z = 1 then 0 else if z = 2 then 1 else if z = -1 then 2 else 3

theorem stepZ_code (n : ℕ) (hn : 3 ≤ n) (k : Fin 4) : code (stepZ (2*n) k) = k := by
  have hi := stepZ_injective n hn
  fin_cases k
  · simp [code, stepZ]
  · have : (2 : ZMod (2*n)) ≠ 1 := fun h => by
      have := hi (a₁ := 1) (a₂ := 0) (by simpa [stepZ] using h); simp at this
    simp [code, stepZ, this]
  · have e1 : (-1 : ZMod (2*n)) ≠ 1 := fun h => by
      have := hi (a₁ := 2) (a₂ := 0) (by simpa [stepZ] using h); simp at this
    have e2 : (-1 : ZMod (2*n)) ≠ 2 := fun h => by
      have := hi (a₁ := 2) (a₂ := 1) (by simpa [stepZ] using h); simp at this
    simp [code, stepZ, e1, e2]
  · have e1 : (-2 : ZMod (2*n)) ≠ 1 := fun h => by
      have := hi (a₁ := 3) (a₂ := 0) (by simpa [stepZ] using h); simp at this
    have e2 : (-2 : ZMod (2*n)) ≠ 2 := fun h => by
      have := hi (a₁ := 3) (a₂ := 1) (by simpa [stepZ] using h); simp at this
    have e3 : (-2 : ZMod (2*n)) ≠ -1 := fun h => by
      have := hi (a₁ := 3) (a₂ := 2) (by simpa [stepZ] using h); simp at this
    simp [code, stepZ, e1, e2, e3]

theorem hamLists_ncard (n : ℕ) (hn : 3 ≤ n) : (hamLists n).ncard = 2*n * c (2*n) := by
  have : NeZero (2*n) := ⟨by omega⟩
  have hcard : Nat.card (ZMod (2*n) × Seqs (2*n)) = 2*n * c (2*n) := by
    rw [Nat.card_prod, Nat.card_zmod]; rfl
  rw [← hcard, ← Set.ncard_univ (ZMod (2*n) × Seqs (2*n))]
  symm
  refine Set.ncard_congr (fun x _ => psi n x) ?_ ?_ ?_
  · rintro ⟨u, d, hd⟩ -
    set f := fun i : Fin (2*n-1+1) => u + Fin.partialSum (fun j => stepZ (2*n) (d j)) i with hf
    have finj : Function.Injective f := fun i i' h => hd (add_left_cancel h)
    have fsurj : Function.Surjective f :=
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨finj, by simp [ZMod.card]; omega⟩).2
    refine ⟨?_, ?_, ?_⟩
    · rw [psi, Ne, List.ofFn_eq_nil_iff]; omega
    · rw [psi, List.isChain_ofFn]
      intro i hi
      rw [adj_iff n hn]
      refine ⟨d ⟨i, by omega⟩, ?_⟩
      have := Fin.partialSum_succ (fun j => stepZ (2*n) (d j)) ⟨i, by omega⟩
      simp only [Fin.succ_mk, Fin.castSucc_mk] at this
      rw [this]; ring
    · intro x
      apply List.count_eq_one_of_mem (List.nodup_ofFn.2 finj)
      rw [List.mem_ofFn]; exact fsurj x
  · rintro ⟨u, d, hd⟩ ⟨u', d', hd'⟩ - - h
    have h' := List.ofFn_injective h
    have hu : u = u' := by simpa using congrFun h' 0
    subst hu
    have hps : ∀ i, Fin.partialSum (fun j => stepZ (2*n) (d j)) i =
        Fin.partialSum (fun j => stepZ (2*n) (d' j)) i := fun i => add_left_cancel (congrFun h' i)
    have hdd : d = d' := by
      funext j
      have e1 := hps j.succ; have e0 := hps j.castSucc
      rw [Fin.partialSum_succ, Fin.partialSum_succ, e0] at e1
      exact stepZ_injective n hn (add_left_cancel e1)
    subst hdd; rfl
  · rintro l ⟨hne, hc, hcount⟩
    have hnd : l.Nodup := List.nodup_iff_count_eq_one.2 (fun x _ => hcount x)
    have hmem : ∀ x, x ∈ l := fun x => List.count_pos_iff.1 (by rw [hcount x]; norm_num)
    have hlen : l.length = 2*n-1+1 := by
      have := List.toFinset_card_of_nodup hnd
      rw [show l.toFinset = Finset.univ from Finset.eq_univ_of_forall
        (fun x => List.mem_toFinset.2 (hmem x)), Finset.card_univ, ZMod.card] at this
      omega
    let d : Fin (2*n-1) → Fin 4 := fun j => code (l[j.val+1]'(by omega) - l[j.val]'(by omega))
    have key : ∀ i : Fin (2*n-1+1),
        l[0]'(by omega) + Fin.partialSum (fun j => stepZ (2*n) (d j)) i = l[i.val]'(by omega) := by
      intro i
      induction i using Fin.induction with
      | zero => simp
      | succ j ih =>
        rw [Fin.partialSum_succ, ← add_assoc, ih]
        have hadj := (List.isChain_iff_getElem.1 hc) j.val (by omega)
        obtain ⟨k, hk⟩ := (adj_iff n hn _ _).1 hadj
        simp only [d, Fin.val_castSucc, Fin.val_succ]
        rw [hk, stepZ_code n hn, ← hk]; ring
    have hdinj : Function.Injective (Fin.partialSum (fun j => stepZ (2*n) (d j))) := by
      intro i i' h
      have hl : l[i.val]'(by omega) = l[i'.val]'(by omega) := by rw [← key i, ← key i', h]
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hl)
    refine ⟨⟨l[0]'(by omega), d, hdinj⟩, Set.mem_univ _, ?_⟩
    apply List.ext_getElem (by simp [psi, hlen])
    intro i h1 h2
    simp only [psi, List.getElem_ofFn]
    exact key ⟨i, by simpa [psi] using h1⟩

theorem bridge (n : ℕ) (hn : 3 ≤ n) : (hamPaths n).ncard = 2 * n * c (2*n) := by
  rw [hamPaths_ncard_eq_lists, hamLists_ncard n hn]


/-- Hamiltonian paths of the n-antiprism graph starting at a fixed vertex (by the combinatorial core). -/
def e : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 40
  | 4 => 102
  | 5 => 240
  | (k + 6) => e (k + 5) + 2 * e (k + 4) + e (k + 3) + 12 * (k + 6) - 16

theorem e_rec (k : ℕ) (hk : 6 ≤ k) :
    (e k : ℤ) = e (k-1) + 2 * e (k-2) + e (k-3) + 12 * k - 16 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by omega⟩
  rw [show j + 6 - 1 = j + 5 by omega, show j + 6 - 2 = j + 4 by omega, show j + 6 - 3 = j + 3 by omega]
  simp only [e]
  push_cast
  omega

/-! ## The counting lemma

Hamiltonian paths from 0 in C_m(1,2) (m = 2k) are counted by the deletion recursion
`H S v = Σ_{u ∈ S \ v, u ~ v} H (S \ v) u` on vertex sets of naturals below m. Starting from the
full cycle, the recursion only meets a few families of sets (intervals; an interval plus one wrap
vertex; an interval plus the spiral chain of odd vertices 1, 3, ..., 2j-1), each counted in closed
form by strong induction, with a pendant-vertex lemma and a reflection lemma. -/
namespace HP
open OMA.S_oeis_a307933

def adj (m x y : ℕ) : Prop :=
  x = y + 1 ∨ y = x + 1 ∨ x = y + 2 ∨ y = x + 2 ∨ x + 1 = y + m ∨ y + 1 = x + m ∨
    x + 2 = y + m ∨ y + 2 = x + m

instance (m : ℕ) : DecidableRel (adj m) := fun x y => by unfold adj; infer_instance

theorem adj_symm {m x y : ℕ} : adj m x y → adj m y x := by unfold adj; omega

def hpf (m : ℕ) (w : Option ℕ) : ℕ → Finset ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f+1, S, v =>
    if v ∈ S then
      if S.card = 1 then (if w = none ∨ w = some v then 1 else 0)
      else ∑ u ∈ (S.erase v).filter (fun u => adj m v u), hpf m w f (S.erase v) u
    else 0

def H (m : ℕ) (w : Option ℕ) (S : Finset ℕ) (v : ℕ) : ℕ := hpf m w S.card S v

theorem H_not_mem {m : ℕ} {w : Option ℕ} {S : Finset ℕ} {v : ℕ} (h : v ∉ S) : H m w S v = 0 := by
  unfold H
  rcases S.card with _ | f
  · rfl
  · simp [hpf, h]

theorem H_single (m : ℕ) (w : Option ℕ) (v : ℕ) :
    H m w {v} v = if w = none ∨ w = some v then 1 else 0 := by
  simp [H, hpf]

theorem H_card_one {m : ℕ} {w : Option ℕ} {S : Finset ℕ} {v : ℕ} (hv : v ∈ S) (hc : S.card = 1) :
    H m w S v = if w = none ∨ w = some v then 1 else 0 := by
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
  rw [Finset.mem_singleton] at hv; subst hv; exact H_single m w v

theorem H_rec {m : ℕ} {w : Option ℕ} {S : Finset ℕ} {v : ℕ} (hv : v ∈ S) (hc : 1 < S.card) :
    H m w S v = ∑ u ∈ (S.erase v).filter (fun u => adj m v u), H m w (S.erase v) u := by
  unfold H
  obtain ⟨f, hf⟩ : ∃ f, S.card = f + 1 := ⟨S.card - 1, by omega⟩
  have he : (S.erase v).card = f := by rw [Finset.card_erase_of_mem hv]; omega
  rw [hf, hpf, if_pos hv, if_neg (by omega)]
  exact Finset.sum_congr rfl (fun u _ => by rw [he])

theorem H_isolated {m : ℕ} {w : Option ℕ} {S : Finset ℕ} {v u : ℕ} (hu : u ∈ S) (huv : u ≠ v)
    (hiso : ∀ y ∈ S, ¬ adj m u y) : H m w S v = 0 := by
  induction' hn : S.card using Nat.strong_induction_on with n ih generalizing S v
  by_cases hv : v ∈ S
  · have hc : 1 < S.card := by
      have : ({u, v} : Finset ℕ) ⊆ S := by
        intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      have := Finset.card_le_card this
      rw [Finset.card_pair huv] at this; omega
    rw [H_rec hv hc]
    apply Finset.sum_eq_zero
    intro y hy
    rw [Finset.mem_filter, Finset.mem_erase] at hy
    have hyu : u ≠ y := by
      rintro rfl; exact hiso v hv (adj_symm hy.2)
    exact ih _ (by rw [← hn, Finset.card_erase_of_mem hv]; omega) (Finset.mem_erase.2 ⟨huv, hu⟩) hyu
      (fun z hz => hiso z (Finset.mem_of_mem_erase hz)) rfl
  · exact H_not_mem hv

theorem H_end_not_mem {m : ℕ} {S : Finset ℕ} {v w : ℕ} (hw : w ∉ S) : H m (some w) S v = 0 := by
  induction' hn : S.card using Nat.strong_induction_on with n ih generalizing S v
  by_cases hv : v ∈ S
  · by_cases hc : S.card = 1
    · rw [H_card_one hv hc]
      have : w ≠ v := fun h => hw (h ▸ hv)
      simp [this]
    · rw [H_rec hv (by have := Finset.card_pos.2 ⟨v, hv⟩; omega)]
      apply Finset.sum_eq_zero
      intro y _
      exact ih _ (by rw [← hn, Finset.card_erase_of_mem hv]; have := Finset.card_pos.2 ⟨v, hv⟩; omega)
        (fun h => hw (Finset.mem_of_mem_erase h)) rfl
  · exact H_not_mem hv

theorem H_self_end {m : ℕ} {S : Finset ℕ} {v : ℕ} (hv : v ∈ S) (hc : 1 < S.card) :
    H m (some v) S v = 0 := by
  rw [H_rec hv hc]
  exact Finset.sum_eq_zero (fun y _ => H_end_not_mem (by simp))

/-- adj vertex `u` (not the start) whose only neighbour in `S` is `x` must be the last vertex. -/
theorem H_pend {m : ℕ} {w : Option ℕ} {S : Finset ℕ} {v u x : ℕ} (hu : u ∈ S) (huv : u ≠ v)
    (hx : x ∈ S) (hxu : x ≠ u) (hux : adj m u x) (honly : ∀ y ∈ S, adj m u y → y = x) :
    H m w S v = if (w = none ∨ w = some u) then H m (some x) (S.erase u) v else 0 := by
  induction' hn : S.card using Nat.strong_induction_on with n ih generalizing S v
  by_cases hv : v ∈ S
  · have hc : 1 < S.card := by
      have : ({u, v} : Finset ℕ) ⊆ S := by
        intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
      have := Finset.card_le_card this
      rw [Finset.card_pair huv] at this; omega
    have hcS := Finset.card_erase_of_mem hv
    by_cases hxv : x = v
    · subst hxv
      have hcu := Finset.card_erase_of_mem hu
      have key : ∀ y ∈ (S.erase x).filter (fun y => adj m x y), H m w (S.erase x) y =
          if y = u then (if S.card = 2 ∧ (w = none ∨ w = some u) then 1 else 0) else 0 := by
        intro y hy
        rw [Finset.mem_filter, Finset.mem_erase] at hy
        by_cases hyu : y = u
        · subst hyu
          rw [if_pos rfl]
          by_cases h2 : S.card = 2
          · rw [H_card_one (Finset.mem_erase.2 ⟨huv, hu⟩) (by omega)]
            simp [h2]
          · rw [H_rec (Finset.mem_erase.2 ⟨huv, hu⟩) (by omega)]
            rw [if_neg (by tauto)]
            apply Finset.sum_eq_zero
            intro z hz
            simp only [Finset.mem_filter, Finset.mem_erase] at hz
            exact absurd (honly z hz.1.2.2 hz.2) hz.1.2.1
        · rw [if_neg hyu]
          refine H_isolated (u := u) (Finset.mem_erase.2 ⟨huv, hu⟩) (Ne.symm hyu) ?_
          intro z hz hA
          rw [Finset.mem_erase] at hz
          exact hz.1 (honly z hz.2 hA)
      rw [H_rec hv hc, Finset.sum_congr rfl key, Finset.sum_ite_eq']
      have humem : u ∈ (S.erase x).filter (fun y => adj m x y) :=
        Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨huv, hu⟩, adj_symm hux⟩
      rw [if_pos humem]
      by_cases hE : (w = none ∨ w = some u)
      · rw [if_pos hE]
        by_cases h2 : S.card = 2
        · rw [if_pos ⟨h2, hE⟩, H_card_one (Finset.mem_erase.2 ⟨Ne.symm huv, hv⟩) (by omega)]; simp
        · rw [if_neg (by tauto), H_self_end (Finset.mem_erase.2 ⟨Ne.symm huv, hv⟩) (by omega)]
      · rw [if_neg (by tauto), if_neg hE]
    · have hunot : u ∉ (S.erase v).filter (fun y => adj m v y) := by
        intro h; rw [Finset.mem_filter] at h; exact hxv (honly v hv (adj_symm h.2)).symm
      have hfilt : (S.erase v).filter (fun y => adj m v y) =
          ((S.erase u).erase v).filter (fun y => adj m v y) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · intro h; refine ⟨⟨h.1.1, ?_, h.1.2⟩, h.2⟩
          rintro rfl; exact hunot (Finset.mem_filter.2 ⟨Finset.mem_erase.2 h.1, h.2⟩)
        · intro h; exact ⟨⟨h.1.1, h.1.2.2⟩, h.2⟩
      rw [H_rec hv hc]
      have step : ∀ y ∈ (S.erase v).filter (fun y => adj m v y), H m w (S.erase v) y =
          if (w = none ∨ w = some u) then H m (some x) ((S.erase u).erase v) y else 0 := by
        intro y hy
        have hyu : u ≠ y := fun h => hunot (h ▸ hy)
        rw [ih (S.erase v).card (by omega) (Finset.mem_erase.2 ⟨huv, hu⟩) hyu
          (Finset.mem_erase.2 ⟨hxv, hx⟩) (fun z hz => honly z (Finset.mem_of_mem_erase hz)) rfl,
          Finset.erase_right_comm]
      rw [Finset.sum_congr rfl step]
      by_cases hE : (w = none ∨ w = some u)
      · simp only [if_pos hE]
        rw [H_rec (Finset.mem_erase.2 ⟨Ne.symm huv, hv⟩), hfilt]
        have : ({v, x} : Finset ℕ) ⊆ S.erase u := by
          intro z hz; simp at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_erase.2 ⟨Ne.symm huv, hv⟩
          · exact Finset.mem_erase.2 ⟨hxu, hx⟩
        have := Finset.card_le_card this
        rw [Finset.card_pair (Ne.symm hxv)] at this; omega
      · simp [hE]
  · rw [H_not_mem hv, H_not_mem (fun h => hv (Finset.mem_of_mem_erase h))]; simp

theorem H_refl {m : ℕ} {w : Option ℕ} {S : Finset ℕ} {v c : ℕ} (hS : ∀ x ∈ S, x ≤ c) (hv : v ≤ c)
    (hw : ∀ x, w = some x → x ≤ c) :
    H m (w.map (c - ·)) (S.image (c - ·)) (c - v) = H m w S v := by
  induction' hn : S.card using Nat.strong_induction_on with n ih generalizing S v
  have hinj : Set.InjOn (fun x => c - x) S := by
    intro a ha b hb h; have := hS a ha; have := hS b hb; simp only at h; omega
  have hcard : (S.image (c - ·)).card = S.card := Finset.card_image_of_injOn hinj
  by_cases hvS : v ∈ S
  · have hfv : c - v ∈ S.image (c - ·) := Finset.mem_image_of_mem _ hvS
    by_cases h1 : S.card = 1
    · rw [H_card_one hfv (by omega), H_card_one hvS h1]
      congr 1
      apply propext
      constructor
      · rintro (h | h)
        · left; cases w <;> simp_all
        · right; cases w with
          | none => simp at h
          | some a => simp at h; have := hw a rfl; congr; omega
      · rintro (h | h) <;> simp [h]
    · have hc : 1 < S.card := by have := Finset.card_pos.2 ⟨v, hvS⟩; omega
      rw [H_rec hfv (by omega), H_rec hvS hc]
      have hset : (S.image (c - ·)).erase (c - v) = (S.erase v).image (c - ·) := by
        ext z; simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hz, a, ha, rfl⟩
          exact ⟨a, ⟨fun h => hz (by rw [h]), ha⟩, rfl⟩
        · rintro ⟨a, ⟨hav, ha⟩, rfl⟩
          refine ⟨fun h => hav ?_, a, ha, rfl⟩
          have := hS a ha; omega
      have hfilt : ((S.image (c - ·)).erase (c - v)).filter (fun u => adj m (c - v) u) =
          ((S.erase v).filter (fun u => adj m v u)).image (c - ·) := by
        rw [hset]
        ext z; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨⟨a, ⟨hav, ha⟩, rfl⟩, hA⟩
          refine ⟨a, ⟨⟨hav, ha⟩, ?_⟩, rfl⟩
          have := hS a ha; unfold adj at hA ⊢; omega
        · rintro ⟨a, ⟨⟨hav, ha⟩, hA⟩, rfl⟩
          refine ⟨⟨a, ⟨hav, ha⟩, rfl⟩, ?_⟩
          have := hS a ha; unfold adj at hA ⊢; omega
      rw [hfilt, Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro y hy
        rw [Finset.mem_filter, Finset.mem_erase] at hy
        rw [hset]
        exact ih (S.erase v).card (by rw [Finset.card_erase_of_mem hvS]; omega)
          (fun x hx => hS x (Finset.mem_of_mem_erase hx)) (hS y hy.1.2) rfl
      · intro a ha b hb h
        simp only [Finset.coe_filter, Finset.mem_erase, Set.mem_ofPred_eq] at ha hb
        have := hS a ha.1.2; have := hS b hb.1.2; simp only at h; omega
  · have : c - v ∉ S.image (c - ·) := by
      intro h; rw [Finset.mem_image] at h
      obtain ⟨a, ha, he⟩ := h; have := hS a ha
      exact hvS (by rw [show v = a by omega]; exact ha)
    rw [H_not_mem this, H_not_mem hvS]

def Fn : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | n+4 => Fn (n+3) + Fn (n+1) + 1

def Kn : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | n+3 => Kn (n+2) + Kn n

def Gn (n : ℕ) : ℕ := if 3 ≤ n then Fn (n-2) + 1 else if n = 2 then 1 else 0
def K1n (n : ℕ) : ℕ := if 2 ≤ n then Kn (n-2) else 0

theorem sum_pair {f : ℕ → ℕ} {a b : ℕ} (h : a ≠ b) : ∑ y ∈ ({a, b} : Finset ℕ), f y = f a + f b := by
  rw [Finset.sum_pair h]

theorem sum_three {f : ℕ → ℕ} {a b c : ℕ} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    ∑ y ∈ ({a, b, c} : Finset ℕ), f y = f a + f b + f c := by
  rw [Finset.sum_insert (by simp; omega), Finset.sum_pair h3]; ring

def CS (m i b : ℕ) : Finset ℕ := (Finset.range m).filter (fun z => (z < 2*i ∧ z % 2 = 1) ∨ b ≤ z)

theorem one_lt {S : Finset ℕ} {p q : ℕ} (hp : p ∈ S) (hq : q ∈ S) (h : p ≠ q) : 1 < S.card :=
  Finset.one_lt_card.2 ⟨p, hp, q, hq, h⟩

theorem U_eq (m : ℕ) : ∀ n, 2 ≤ n → ∀ a, n + 2 ≤ m →
    H m (some a) (Finset.Ico a (a+n)) (a+1) = 1 := by
  intro n
  induction' n using Nat.strong_induction_on with n ih
  intro hn a hm
  have hmem : a + 1 ∈ Finset.Ico a (a+n) := by simp; omega
  rw [H_rec hmem (one_lt (p := a) (q := a+1) (by simp; omega) hmem (by omega))]
  rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | h4
  · rw [show ((Finset.Ico a (a+2)).erase (a+1)).filter (fun u => adj m (a+1) u) = {a} by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_filter, Finset.mem_singleton]; (try unfold adj); constructor <;> intro hz <;> omega),
      Finset.sum_singleton, show (Finset.Ico a (a+2)).erase (a+1) = {a} by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_singleton]; constructor <;> intro hz <;> omega), H_single]; simp
  · rw [show ((Finset.Ico a (a+3)).erase (a+1)).filter (fun u => adj m (a+1) u) = {a, a+2} by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; (try unfold adj); constructor <;> intro hz <;> omega),
      sum_pair (by omega), show (Finset.Ico a (a+3)).erase (a+1) = {a, a+2} by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor <;> intro hz <;> omega),
      H_self_end (by simp) (one_lt (p := a) (q := a+2) (by simp) (by simp) (by omega)),
      H_rec (by simp) (one_lt (p := a) (q := a+2) (by simp) (by simp) (by omega)),
      show ({a, a+2} : Finset ℕ).erase (a+2) = {a} by (ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; constructor <;> intro hz <;> omega),
      show (({a} : Finset ℕ)).filter (fun u => adj m (a+2) u) = {a} by (ext z; simp only [Finset.mem_filter, Finset.mem_singleton]; (try unfold adj); constructor <;> intro hz <;> omega),
      Finset.sum_singleton, H_single]; simp
  · rw [show ((Finset.Ico a (a+n)).erase (a+1)).filter (fun u => adj m (a+1) u) = {a, a+2, a+3} by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; (try unfold adj); constructor <;> intro hz <;> omega),
      sum_three (by omega) (by omega) (by omega)]
    set S' := (Finset.Ico a (a+n)).erase (a+1) with hS'
    have hS'a : S'.erase a = Finset.Ico (a+2) (a+(n-2)+2) := by rw [hS']; (ext z; simp only [Finset.mem_erase, Finset.mem_Ico]; constructor <;> intro hz <;> omega)
    have pend : ∀ v, v ≠ a → H m (some a) S' v = H m (some (a+2)) (Finset.Ico (a+2) (a+(n-2)+2)) v := by
      intro v hv
      rw [H_pend (u := a) (x := a+2) (by rw [hS']; simp; omega) (Ne.symm hv)
        (by rw [hS']; simp; omega) (by omega) (by unfold adj; omega)
        (by intro y hy hA; rw [hS'] at hy; simp at hy; unfold adj at hA; omega), if_pos (by simp), hS'a]
    rw [H_self_end (by rw [hS']; simp; omega) (one_lt (p := a) (q := a+2) (by rw [hS']; simp; omega)
        (by rw [hS']; simp; omega) (by omega)), pend _ (by omega), pend _ (by omega),
      H_self_end (by simp; omega) (one_lt (p := a+2) (q := a+3) (by simp; omega) (by simp; omega) (by omega))]
    have := ih (n-2) (by omega) (by omega) (a+2) (by omega)
    rw [show a + 2 + (n-2) = a + (n-2) + 2 by omega, show a + 2 + 1 = a + 3 by omega] at this
    rw [this]

theorem FG_eq (m : ℕ) : ∀ n, ∀ a, n + 2 ≤ m →
    H m none (Finset.Ico a (a+n)) a = Fn n ∧ H m none (Finset.Ico a (a+n)) (a+1) = Gn n := by
  intro n
  induction' n using Nat.strong_induction_on with n ih
  intro a hm
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | rfl | rfl | h4
  · simp [H_not_mem, Fn, Gn]
  · rw [show Finset.Ico a (a+1) = {a} by (ext z; simp only [Finset.mem_Ico, Finset.mem_singleton]; constructor <;> intro hz <;> omega), H_single, H_not_mem (by simp)]; simp [Fn, Gn]
  · have h1 : a ∈ Finset.Ico a (a+2) := by simp
    have h2 : a+1 ∈ Finset.Ico a (a+2) := by simp
    rw [H_rec h1 (one_lt h1 h2 (by omega)), H_rec h2 (one_lt h1 h2 (by omega)),
      show ((Finset.Ico a (a+2)).erase a).filter (fun u => adj m a u) = {a+1} by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_filter, Finset.mem_singleton]; (try unfold adj); constructor <;> intro hz <;> omega),
      show ((Finset.Ico a (a+2)).erase (a+1)).filter (fun u => adj m (a+1) u) = {a} by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_filter, Finset.mem_singleton]; (try unfold adj); constructor <;> intro hz <;> omega),
      Finset.sum_singleton, Finset.sum_singleton,
      show (Finset.Ico a (a+2)).erase a = {a+1} by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_singleton]; constructor <;> intro hz <;> omega),
      show (Finset.Ico a (a+2)).erase (a+1) = {a} by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_singleton]; constructor <;> intro hz <;> omega), H_single, H_single]
    simp [Fn, Gn]
  · have h0 : a ∈ Finset.Ico a (a+3) := by simp
    have h1 : a+1 ∈ Finset.Ico a (a+3) := by simp
    have p1 : ∀ x y, x ≠ y → (x = a + 1 ∧ y = a + 2 ∨ x = a ∧ y = a + 2) →
        H m none {x, y} x = 1 := by
      intro x y hxy hc
      have hx : x ∈ ({x, y} : Finset ℕ) := by simp
      rw [H_rec hx (one_lt hx (by simp) hxy),
        show (({x, y} : Finset ℕ).erase x).filter (fun u => adj m x u) = {y} by (ext z; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; (try unfold adj); constructor <;> intro hz <;> omega),
        Finset.sum_singleton, show ({x, y} : Finset ℕ).erase x = {y} by (ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; constructor <;> intro hz <;> omega), H_single]; simp
    have p2 : ∀ x y, x ≠ y → (x = a + 1 ∧ y = a + 2 ∨ x = a ∧ y = a + 2) →
        H m none {x, y} y = 1 := by
      intro x y hxy hc
      rw [Finset.pair_comm]
      have hy : y ∈ ({y, x} : Finset ℕ) := by simp
      rw [H_rec hy (one_lt hy (by simp) (Ne.symm hxy)),
        show (({y, x} : Finset ℕ).erase y).filter (fun u => adj m y u) = {x} by (ext z; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; (try unfold adj); constructor <;> intro hz <;> omega),
        Finset.sum_singleton, show ({y, x} : Finset ℕ).erase y = {x} by (ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; constructor <;> intro hz <;> omega), H_single]; simp
    rw [H_rec h0 (one_lt h0 h1 (by omega)), H_rec h1 (one_lt h0 h1 (by omega)),
      show ((Finset.Ico a (a+3)).erase a).filter (fun u => adj m a u) = {a+1, a+2} by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; (try unfold adj); constructor <;> intro hz <;> omega),
      show ((Finset.Ico a (a+3)).erase (a+1)).filter (fun u => adj m (a+1) u) = {a, a+2} by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; (try unfold adj); constructor <;> intro hz <;> omega),
      sum_pair (by omega), sum_pair (by omega),
      show (Finset.Ico a (a+3)).erase a = {a+1, a+2} by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor <;> intro hz <;> omega),
      show (Finset.Ico a (a+3)).erase (a+1) = {a, a+2} by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor <;> intro hz <;> omega),
      p1 _ _ (by omega) (by omega), p2 _ _ (by omega) (by omega),
      p1 _ _ (by omega) (by omega), p2 _ _ (by omega) (by omega)]
    simp [Fn, Gn]
  · have h0 : a ∈ Finset.Ico a (a+n) := by simp; omega
    have h1 : a+1 ∈ Finset.Ico a (a+n) := by simp; omega
    constructor
    · rw [H_rec h0 (one_lt h0 h1 (by omega)),
        show ((Finset.Ico a (a+n)).erase a).filter (fun u => adj m a u) = {a+1, a+2} by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; (try unfold adj); constructor <;> intro hz <;> omega),
        sum_pair (by omega), show (Finset.Ico a (a+n)).erase a = Finset.Ico (a+1) (a+1+(n-1)) by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico]; constructor <;> intro hz <;> omega)]
      obtain ⟨e1, e2⟩ := ih (n-1) (by omega) (a+1) (by omega)
      rw [e1, show a + 2 = a + 1 + 1 by omega, e2]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      simp [Fn, Gn, show k + 4 - 1 = k + 3 by omega, show k + 3 - 2 = k + 1 by omega]; ring
    · rw [H_rec h1 (one_lt h0 h1 (by omega)),
        show ((Finset.Ico a (a+n)).erase (a+1)).filter (fun u => adj m (a+1) u) = {a, a+2, a+3} by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; (try unfold adj); constructor <;> intro hz <;> omega),
        sum_three (by omega) (by omega) (by omega)]
      set S' := (Finset.Ico a (a+n)).erase (a+1) with hS'
      have hS'a : S'.erase a = Finset.Ico (a+2) (a+2+(n-2)) := by rw [hS']; (ext z; simp only [Finset.mem_erase, Finset.mem_Ico]; constructor <;> intro hz <;> omega)
      have pend : ∀ v, v ≠ a → H m none S' v = H m (some (a+2)) (Finset.Ico (a+2) (a+2+(n-2))) v := by
        intro v hv
        rw [H_pend (u := a) (x := a+2) (by rw [hS']; simp; omega) (Ne.symm hv)
          (by rw [hS']; simp; omega) (by omega) (by unfold adj; omega)
          (by intro y hy hA; rw [hS'] at hy; simp at hy; unfold adj at hA; omega), if_pos (by simp), hS'a]
      have ha : a ∈ S' := by rw [hS']; simp; omega
      have ha2 : a + 2 ∈ S' := by rw [hS']; simp; omega
      rw [H_rec ha (one_lt ha ha2 (by omega)),
        show (S'.erase a).filter (fun u => adj m a u) = {a+2} by rw [hS']; (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_filter, Finset.mem_singleton]; (try unfold adj); constructor <;> intro hz <;> omega), Finset.sum_singleton,
        hS'a, (ih (n-2) (by omega) (a+2) (by omega)).1, pend _ (by omega), pend _ (by omega),
        H_self_end (by simp; omega) (one_lt (p := a+2) (q := a+3) (by simp; omega) (by simp; omega) (by omega))]
      have := U_eq m (n-2) (by omega) (a+2) (by omega)
      rw [show a + 2 + 1 = a + 3 by omega] at this
      rw [this]
      simp [Gn, show 3 ≤ n by omega]

theorem K_eq (m : ℕ) : ∀ n, 1 ≤ n → ∀ a, n + 2 ≤ m →
    H m (some (a+n-1)) (Finset.Ico a (a+n)) a = Kn n ∧
    H m (some (a+n-1)) (Finset.Ico a (a+n)) (a+1) = K1n n := by
  intro n
  induction' n using Nat.strong_induction_on with n ih
  intro hn a hm
  rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h3
  · rw [show Finset.Ico a (a+1) = {a} by (ext z; simp only [Finset.mem_Ico, Finset.mem_singleton]; constructor <;> intro hz <;> omega), show a + 1 - 1 = a by omega, H_single,
      H_not_mem (by simp)]; simp [Kn, K1n]
  · have h1 : a ∈ Finset.Ico a (a+2) := by simp
    have h2 : a+1 ∈ Finset.Ico a (a+2) := by simp
    rw [H_rec h1 (one_lt h1 h2 (by omega)), H_rec h2 (one_lt h1 h2 (by omega)),
      show ((Finset.Ico a (a+2)).erase a).filter (fun u => adj m a u) = {a+1} by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_filter, Finset.mem_singleton]; (try unfold adj); constructor <;> intro hz <;> omega),
      show ((Finset.Ico a (a+2)).erase (a+1)).filter (fun u => adj m (a+1) u) = {a} by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_filter, Finset.mem_singleton]; (try unfold adj); constructor <;> intro hz <;> omega),
      Finset.sum_singleton, Finset.sum_singleton,
      show (Finset.Ico a (a+2)).erase a = {a+1} by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_singleton]; constructor <;> intro hz <;> omega),
      show (Finset.Ico a (a+2)).erase (a+1) = {a} by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_singleton]; constructor <;> intro hz <;> omega), H_single, H_single]
    simp [Kn, K1n]
  · have h0 : a ∈ Finset.Ico a (a+n) := by simp; omega
    have h1 : a+1 ∈ Finset.Ico a (a+n) := by simp; omega
    constructor
    · rw [H_rec h0 (one_lt h0 h1 (by omega)),
        show ((Finset.Ico a (a+n)).erase a).filter (fun u => adj m a u) = {a+1, a+2} by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; (try unfold adj); constructor <;> intro hz <;> omega),
        sum_pair (by omega), show (Finset.Ico a (a+n)).erase a = Finset.Ico (a+1) (a+1+(n-1)) by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico]; constructor <;> intro hz <;> omega)]
      obtain ⟨e1, e2⟩ := ih (n-1) (by omega) (by omega) (a+1) (by omega)
      rw [show a + 1 + (n - 1) - 1 = a + n - 1 by omega] at e1 e2
      rw [e1, show a + 2 = a + 1 + 1 by omega, e2]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      simp [Kn, K1n, show k + 3 - 1 = k + 2 by omega]
    · have hfilt : ((Finset.Ico a (a+n)).erase (a+1)).filter (fun u => adj m (a+1) u) =
          insert a (((Finset.Ico (a+2) (a+n))).filter (fun u => u ≤ a + 3)) := by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_filter, Finset.mem_insert]; (try unfold adj); constructor <;> intro hz <;> omega)
      rw [H_rec h1 (one_lt h0 h1 (by omega)), hfilt, Finset.sum_insert (by simp)]
      set S' := (Finset.Ico a (a+n)).erase (a+1) with hS'
      have ha : a ∈ S' := by rw [hS']; simp; omega
      have ha2 : a + 2 ∈ S' := by rw [hS']; simp; omega
      rw [Finset.sum_eq_zero, add_zero]
      · rw [H_rec ha (one_lt ha ha2 (by omega)),
          show (S'.erase a).filter (fun u => adj m a u) = {a+2} by rw [hS']; (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_filter, Finset.mem_singleton]; (try unfold adj); constructor <;> intro hz <;> omega), Finset.sum_singleton,
          show S'.erase a = Finset.Ico (a+2) (a+2+(n-2)) by rw [hS']; (ext z; simp only [Finset.mem_erase, Finset.mem_Ico]; constructor <;> intro hz <;> omega)]
        have := (ih (n-2) (by omega) (by omega) (a+2) (by omega)).1
        rw [show a + 2 + (n - 2) - 1 = a + n - 1 by omega] at this
        rw [this]; simp [K1n, show 2 ≤ n by omega]
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_Ico] at hv
        rw [H_pend (u := a) (x := a+2) ha (by omega) ha2 (by omega) (by unfold adj; omega)
          (by intro y hy hA; rw [hS'] at hy; simp at hy; unfold adj at hA; omega), if_neg (by simp; omega)]

theorem FR_eq (m n a : ℕ) (hn : 1 ≤ n) (hm : n + 2 ≤ m) :
    H m none (Finset.Ico a (a+n)) (a+n-1) = Fn n := by
  have h := H_refl (m := m) (w := none) (S := Finset.Ico a (a+n)) (v := a) (c := 2*a+n-1)
    (by intro x hx; simp at hx; omega) (by omega) (by simp)
  have himg : (Finset.Ico a (a+n)).image (2*a+n-1 - ·) = Finset.Ico a (a+n) := by
    ext z; simp only [Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨x, hx, rfl⟩; omega
    · intro hz; exact ⟨2*a+n-1-z, by omega, by omega⟩
  rw [himg, show 2*a+n-1-a = a+n-1 by omega] at h
  simp only [Option.map_none] at h
  rw [h, (FG_eq m n a hm).1]

theorem PC_eq (m : ℕ) (hm6 : 6 ≤ m) : ∀ i, 1 ≤ i → ∀ b v (w : Option ℕ), 2*i+2 ≤ b → b < m → b ≤ v → v < m →
    (w = none ∨ w = some (2*i-1)) →
    H m w (CS m i b) v = H m (some (m-1)) (Finset.Ico b m) v := by
  intro i hi
  induction' i, hi using Nat.le_induction with i hi ih
  · intro b v w hb hbm hv hvm hw
    rw [H_pend (u := 1) (x := m-1) (by simp [CS]; omega) (by omega) (by simp [CS]; omega) (by omega)
      (by unfold adj; omega) (by intro y hy hA; simp [CS] at hy; unfold adj at hA; omega),
      if_pos (by simpa using hw), show (CS m 1 b).erase 1 = Finset.Ico b m by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_filter, Finset.mem_range, CS]; constructor <;> intro hz <;> omega)]
  · intro b v w hb hbm hv hvm hw
    rw [H_pend (u := 2*(i+1)-1) (x := 2*i-1) (by simp [CS]; omega) (by omega) (by simp [CS]; omega)
      (by omega) (by unfold adj; omega) (by intro y hy hA; simp [CS] at hy; unfold adj at hA; omega),
      if_pos (by simpa using hw), show (CS m (i+1) b).erase (2*(i+1)-1) = CS m i b by (ext z; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range, CS]; constructor <;> intro hz <;> omega)]
    exact ih b v (some (2*i-1)) (by omega) hbm hv hvm (Or.inr rfl)

theorem TR_eq (m : ℕ) (hm6 : 6 ≤ m) (w : Option ℕ) : ∀ i, 1 ≤ i → ∀ b, 2*i+2 ≤ b → b < m →
    H m w (CS m i b) (2*i-1) = H m w (Finset.Ico b m) (m-1) := by
  intro i hi
  induction' i, hi using Nat.le_induction with i hi ih
  · intro b hb hbm
    have h1 : 1 ∈ CS m 1 b := by simp [CS]; omega
    rw [H_rec h1 (one_lt h1 (q := m-1) (by simp [CS]; omega) (by omega)),
      show ((CS m 1 b).erase 1).filter (fun u => adj m 1 u) = {m-1} by (ext z; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_singleton, Finset.mem_range, CS]; (try unfold adj); constructor <;> intro hz <;> omega), Finset.sum_singleton,
      show (CS m 1 b).erase 1 = Finset.Ico b m by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_filter, Finset.mem_range, CS]; constructor <;> intro hz <;> omega)]
  · intro b hb hbm
    have h1 : 2*(i+1)-1 ∈ CS m (i+1) b := by simp [CS]; omega
    rw [show 2*(i+1)-1 = 2*i+1 by omega] at h1 ⊢
    rw [H_rec h1 (one_lt h1 (q := 2*i-1) (by simp [CS]; omega) (by omega)),
      show ((CS m (i+1) b).erase (2*i+1)).filter (fun u => adj m (2*i+1) u) = {2*i-1} by (ext z; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_singleton, Finset.mem_range, CS]; (try unfold adj); constructor <;> intro hz <;> omega),
      Finset.sum_singleton, show (CS m (i+1) b).erase (2*i+1) = CS m i b by (ext z; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range, CS]; constructor <;> intro hz <;> omega)]
    exact ih b (by omega) hbm

theorem OD1_eq (m : ℕ) (hm6 : 6 ≤ m) : ∀ i, 1 ≤ i → 2*i+2 ≤ m → H m none (CS m i m) (2*i-1) = 1 := by
  intro i hi
  induction' i, hi using Nat.le_induction with i hi ih
  · intro _; rw [show CS m 1 m = {1} by (ext z; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_range, CS]; constructor <;> intro hz <;> omega), H_single]; simp
  · intro hm
    have h1 : 2*(i+1)-1 ∈ CS m (i+1) m := by simp [CS]; omega
    rw [show 2*(i+1)-1 = 2*i+1 by omega] at h1 ⊢
    rw [H_rec h1 (one_lt h1 (q := 2*i-1) (by simp [CS]; omega) (by omega)),
      show ((CS m (i+1) m).erase (2*i+1)).filter (fun u => adj m (2*i+1) u) = {2*i-1} by (ext z; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_singleton, Finset.mem_range, CS]; (try unfold adj); constructor <;> intro hz <;> omega),
      Finset.sum_singleton, show (CS m (i+1) m).erase (2*i+1) = CS m i m by (ext z; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range, CS]; constructor <;> intro hz <;> omega)]
    exact ih (by omega)

theorem OD2_eq (m : ℕ) (hm6 : 6 ≤ m) : ∀ i, 1 ≤ i → ∀ w : Option ℕ, 2*i+2 ≤ m →
    (w = none ∨ w = some (2*i-1)) → H m w (CS m i m) 1 = 1 := by
  intro i hi
  induction' i, hi using Nat.le_induction with i hi ih
  · intro w _ hw; rw [show CS m 1 m = {1} by (ext z; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_range, CS]; constructor <;> intro hz <;> omega), H_single]; simp at hw ⊢; tauto
  · intro w hm hw
    rw [H_pend (u := 2*(i+1)-1) (x := 2*i-1) (by simp [CS]; omega) (by omega) (by simp [CS]; omega)
      (by omega) (by unfold adj; omega) (by intro y hy hA; simp [CS] at hy; unfold adj at hA; omega),
      if_pos (by simpa using hw), show (CS m (i+1) m).erase (2*(i+1)-1) = CS m i m by (ext z; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range, CS]; constructor <;> intro hz <;> omega)]
    exact ih (some (2*i-1)) (by omega) (Or.inr rfl)

def Cv (m j : ℕ) : ℕ := H m none (CS m j (2*j+1)) (2*j-1) + H m none (CS m j (2*j+1)) (2*j+1) +
  H m none (CS m j (2*j+1)) (2*j+2)

def Cf : ℕ → ℕ
  | 0 => 0
  | 1 => 4
  | 2 => 0
  | n+3 => 2 * Kn (n+3) + Fn (n+3) + Fn (n+2) + Cf (n+1)

theorem C0_eq (m j n : ℕ) (hm6 : 6 ≤ m) (hj : 2 ≤ j) (hn : 1 ≤ n) (hmn : m = 2*j+1+n) :
    H m none (CS m j (2*j+1)) (2*j-1) = Kn n + Fn n := by
  have h1 : 2*j-1 ∈ CS m j (2*j+1) := by simp [CS]; omega
  rw [H_rec h1 (one_lt h1 (q := 2*j+1) (by simp [CS]; omega) (by omega)),
    show ((CS m j (2*j+1)).erase (2*j-1)).filter (fun u => adj m (2*j-1) u) = {2*j-3, 2*j+1} by (ext z; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_range, CS]; (try unfold adj); constructor <;> intro hz <;> omega),
    sum_pair (by omega), show (CS m j (2*j+1)).erase (2*j-1) = CS m (j-1) (2*j+1) by (ext z; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range, CS]; constructor <;> intro hz <;> omega)]
  have t := TR_eq m hm6 none (j-1) (by omega) (2*j+1) (by omega) (by omega)
  rw [show 2*(j-1)-1 = 2*j-3 by omega] at t
  rw [t, PC_eq m hm6 (j-1) (by omega) (2*j+1) (2*j+1) none (by omega) (by omega) (by omega) (by omega)
    (Or.inl rfl)]
  have e1 := FR_eq m n (2*j+1) hn (by omega)
  have e2 := (K_eq m n hn (2*j+1) (by omega)).1
  rw [show 2*j+1+n = m by omega] at e1 e2
  rw [show m - 1 = 2*j+1+n-1 by omega] at *
  rw [e1, e2]; ring

theorem C1_eq (m j n : ℕ) (hm6 : 6 ≤ m) (hj : 2 ≤ j) (hn : 3 ≤ n) (hmn : m = 2*j+1+n) :
    H m none (CS m j (2*j+1)) (2*j+1) = Fn (n-1) + Kn n := by
  have h1 : 2*j+1 ∈ CS m j (2*j+1) := by simp [CS]; omega
  rw [H_rec h1 (one_lt h1 (q := 2*j-1) (by simp [CS]; omega) (by omega)),
    show ((CS m j (2*j+1)).erase (2*j+1)).filter (fun u => adj m (2*j+1) u) = {2*j-1, 2*j+2, 2*j+3} by (ext z; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_range, CS]; (try unfold adj); constructor <;> intro hz <;> omega),
    sum_three (by omega) (by omega) (by omega),
    show (CS m j (2*j+1)).erase (2*j+1) = CS m j (2*j+2) by (ext z; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range, CS]; constructor <;> intro hz <;> omega),
    TR_eq m hm6 none j (by omega) (2*j+2) (by omega) (by omega),
    PC_eq m hm6 j (by omega) (2*j+2) (2*j+2) none (by omega) (by omega) (by omega) (by omega) (Or.inl rfl),
    PC_eq m hm6 j (by omega) (2*j+2) (2*j+3) none (by omega) (by omega) (by omega) (by omega) (Or.inl rfl)]
  have e1 := FR_eq m (n-1) (2*j+2) (by omega) (by omega)
  have e2 := K_eq m (n-1) (by omega) (2*j+2) (by omega)
  rw [show 2*j+2+(n-1) = m by omega] at e1 e2
  rw [show m - 1 = 2*j+2+(n-1)-1 by omega] at *
  rw [show 2*j+3 = 2*j+2+1 by omega, e1, e2.1, e2.2]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  simp [K1n, Kn, show k + 3 - 1 = k + 2 by omega]; ring

theorem C2_eq (m j n : ℕ) (hm6 : 6 ≤ m) (hj : 2 ≤ j) (hn : 3 ≤ n) (hmn : m = 2*j+1+n) :
    H m none (CS m j (2*j+1)) (2*j+2) = Cv m (j+1) := by
  have h1 : 2*j+2 ∈ CS m j (2*j+1) := by simp [CS]; omega
  have herase : (CS m j (2*j+1)).erase (2*j+2) = CS m (j+1) (2*(j+1)+1) := by (ext z; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range, CS]; constructor <;> intro hz <;> omega)
  unfold Cv
  rw [show 2*(j+1)-1 = 2*j+1 by omega, show 2*(j+1)+1 = 2*j+3 by omega,
    show 2*(j+1)+2 = 2*j+4 by omega] at *
  rw [H_rec h1 (one_lt h1 (q := 2*j+1) (by simp [CS]; omega) (by omega)), herase]
  rcases (show n = 3 ∨ 4 ≤ n by omega) with rfl | h4
  · rw [show (CS m (j+1) (2*j+3)).filter (fun u => adj m (2*j+2) u) = {2*j+1, 2*j+3} by (ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_range, CS]; (try unfold adj); constructor <;> intro hz <;> omega),
      sum_pair (by omega), H_not_mem (v := 2*j+4) (by simp [CS]; omega)]; ring
  · rw [show (CS m (j+1) (2*j+3)).filter (fun u => adj m (2*j+2) u) = {2*j+1, 2*j+3, 2*j+4} by (ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_range, CS]; (try unfold adj); constructor <;> intro hz <;> omega),
      sum_three (by omega) (by omega) (by omega)]

theorem Cbase_eq (m j : ℕ) (hm6 : 6 ≤ m) (hj : 2 ≤ j) (hmn : m = 2*j+2) : Cv m j = 4 := by
  unfold Cv
  rw [C0_eq m j 1 hm6 hj le_rfl (by omega), H_not_mem (v := 2*j+2) (by simp [CS]; omega)]
  have h1 : 2*j+1 ∈ CS m j (2*j+1) := by simp [CS]; omega
  rw [H_rec h1 (one_lt h1 (q := 2*j-1) (by simp [CS]; omega) (by omega)),
    show ((CS m j (2*j+1)).erase (2*j+1)).filter (fun u => adj m (2*j+1) u) = {2*j-1, 1} by (ext z; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_range, CS]; (try unfold adj); constructor <;> intro hz <;> omega),
    sum_pair (by omega), show (CS m j (2*j+1)).erase (2*j+1) = CS m j m by (ext z; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range, CS]; constructor <;> intro hz <;> omega),
    OD1_eq m hm6 j (by omega) (by omega), OD2_eq m hm6 j (by omega) none (by omega) (Or.inl rfl)]
  simp [Kn, Fn]

theorem Cv_eq (m : ℕ) (hm6 : 6 ≤ m) : ∀ n, n % 2 = 1 → ∀ j, 2 ≤ j → m = 2*j+1+n → Cv m j = Cf n := by
  intro n
  induction' n using Nat.strong_induction_on with n ih
  intro hodd j hj hmn
  rcases (show n = 1 ∨ 3 ≤ n by omega) with rfl | h3
  · rw [Cbase_eq m j hm6 hj (by omega)]; rfl
  · unfold Cv
    rw [C0_eq m j n hm6 hj (by omega) hmn, C1_eq m j n hm6 hj h3 hmn, C2_eq m j n hm6 hj h3 hmn,
      ih (n-2) (by omega) (by omega) (j+1) (by omega) (by omega)]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    simp [Cf, show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega]; ring

theorem alpha_eq (m : ℕ) (hm6 : 6 ≤ m) :
    H m none (Finset.Ico 1 m) 1 = 2 * Fn (m-2) + Gn (m-2) := by
  have h1 : 1 ∈ Finset.Ico 1 m := by simp; omega
  rw [H_rec h1 (one_lt h1 (q := 2) (by simp; omega) (by omega)),
    show ((Finset.Ico 1 m).erase 1).filter (fun u => adj m 1 u) = {2, 3, m-1} by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; (try unfold adj); constructor <;> intro hz <;> omega),
    sum_three (by omega) (by omega) (by omega), show (Finset.Ico 1 m).erase 1 = Finset.Ico 2 (2+(m-2)) by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico]; constructor <;> intro hz <;> omega)]
  have e := FG_eq m (m-2) 2 (by omega)
  have e2 := FR_eq m (m-2) 2 (by omega) (by omega)
  rw [show 2 + (m-2) - 1 = m - 1 by omega] at e2
  rw [e.1, show 3 = 2 + 1 by rfl, e.2, e2]; ring

theorem beta_eq (m : ℕ) (hm6 : 6 ≤ m) (hev : m % 2 = 0) :
    H m none (Finset.Ico 1 m) 2 =
      2 * Fn (m-3) + Fn (m-4) + Kn (m-4) + K1n (m-4) + Cf (m-5) := by
  have h2 : 2 ∈ Finset.Ico 1 m := by simp; omega
  rw [H_rec h2 (one_lt h2 (q := 1) (by simp; omega) (by omega)),
    show ((Finset.Ico 1 m).erase 2).filter (fun u => adj m 2 u) = {1, 3, 4} by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; (try unfold adj); constructor <;> intro hz <;> omega),
    sum_three (by omega) (by omega) (by omega)]
  set S' := (Finset.Ico 1 m).erase 2 with hS'
  -- start 1
  have hA : H m none S' 1 = 2 * Fn (m-3) := by
    have h1 : 1 ∈ S' := by rw [hS']; simp; omega
    rw [H_rec h1 (one_lt h1 (q := 3) (by rw [hS']; simp; omega) (by omega)),
      show (S'.erase 1).filter (fun u => adj m 1 u) = {3, m-1} by rw [hS']; (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; (try unfold adj); constructor <;> intro hz <;> omega),
      sum_pair (by omega), show S'.erase 1 = Finset.Ico 3 (3+(m-3)) by rw [hS']; (ext z; simp only [Finset.mem_erase, Finset.mem_Ico]; constructor <;> intro hz <;> omega)]
    have e2 := FR_eq m (m-3) 3 (by omega) (by omega)
    rw [show 3 + (m-3) - 1 = m - 1 by omega] at e2
    rw [(FG_eq m (m-3) 3 (by omega)).1, e2]; ring
  -- start 3
  have hB : H m none S' 3 = Fn (m-4) + Kn (m-4) + K1n (m-4) := by
    have h3 : 3 ∈ S' := by rw [hS']; simp; omega
    rw [H_rec h3 (one_lt h3 (q := 1) (by rw [hS']; simp; omega) (by omega)),
      show (S'.erase 3).filter (fun u => adj m 3 u) = {1, 4, 5} by rw [hS']; (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; (try unfold adj); constructor <;> intro hz <;> omega),
      sum_three (by omega) (by omega) (by omega)]
    set T := S'.erase 3 with hT
    have hT1 : 1 ∈ T := by rw [hT, hS']; simp; omega
    have hTm : m - 1 ∈ T := by rw [hT, hS']; simp; omega
    rw [H_rec hT1 (one_lt hT1 hTm (by omega)),
      show (T.erase 1).filter (fun u => adj m 1 u) = {m-1} by rw [hT, hS']; (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_filter, Finset.mem_singleton]; (try unfold adj); constructor <;> intro hz <;> omega), Finset.sum_singleton,
      show T.erase 1 = Finset.Ico 4 (4+(m-4)) by rw [hT, hS']; (ext z; simp only [Finset.mem_erase, Finset.mem_Ico]; constructor <;> intro hz <;> omega)]
    have pend : ∀ v, v ≠ 1 → H m none T v = H m (some (4+(m-4)-1)) (Finset.Ico 4 (4+(m-4))) v := by
      intro v hv
      rw [H_pend (u := 1) (x := m-1) hT1 (Ne.symm hv) hTm (by omega) (by unfold adj; omega)
        (by intro y hy hA; rw [hT, hS'] at hy; simp at hy; unfold adj at hA; omega), if_pos (by simp),
        show T.erase 1 = Finset.Ico 4 (4+(m-4)) by rw [hT, hS']; (ext z; simp only [Finset.mem_erase, Finset.mem_Ico]; constructor <;> intro hz <;> omega), show m - 1 = 4+(m-4)-1 by omega]
    have e2 := FR_eq m (m-4) 4 (by omega) (by omega)
    have eK := K_eq m (m-4) (by omega) 4 (by omega)
    rw [pend 4 (by omega), pend 5 (by omega), show 5 = 4 + 1 by rfl, eK.1, eK.2]
    rw [show 4 + (m-4) - 1 = m - 1 by omega] at e2
    rw [e2]
  -- start 4
  have hC : H m none S' 4 = Cf (m-5) := by
    have h4 : 4 ∈ S' := by rw [hS']; simp; omega
    have herase : S'.erase 4 = CS m 2 (2*2+1) := by rw [hS']; (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_filter, Finset.mem_range, CS]; constructor <;> intro hz <;> omega)
    rw [H_rec h4 (one_lt h4 (q := 3) (by rw [hS']; simp; omega) (by omega)), herase,
      ← Cv_eq m hm6 (m-5) (by omega) 2 le_rfl (by omega)]
    unfold Cv
    norm_num
    rcases (show m = 6 ∨ 7 ≤ m by omega) with rfl | h7
    · rw [show (CS 6 2 5).filter (fun u => adj 6 4 u) = {3, 5} by (ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_range, CS]; (try unfold adj); constructor <;> intro hz <;> omega), sum_pair (by omega),
        H_not_mem (v := 6) (by simp [CS])]; ring
    · rw [show (CS m 2 5).filter (fun u => adj m 4 u) = {3, 5, 6} by (ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_range, CS]; (try unfold adj); constructor <;> intro hz <;> omega),
        sum_three (by omega) (by omega) (by omega)]
  rw [hA, hB, hC]; ring

theorem refl_Ico (m v : ℕ) (hv : 1 ≤ v) (hvm : v < m) :
    H m none (Finset.Ico 1 m) (m - v) = H m none (Finset.Ico 1 m) v := by
  have h := H_refl (m := m) (w := none) (S := Finset.Ico 1 m) (v := v) (c := m)
    (by intro x hx; simp at hx; omega) (by omega) (by simp)
  have himg : (Finset.Ico 1 m).image (m - ·) = Finset.Ico 1 m := by
    ext z; simp only [Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨x, hx, rfl⟩; omega
    · intro hz; exact ⟨m - z, by omega, by omega⟩
  rw [himg] at h
  simpa using h

theorem Hc_eq (m : ℕ) (hm6 : 6 ≤ m) (hev : m % 2 = 0) :
    H m none (Finset.Ico 0 m) 0 = 2 * (2 * Fn (m-2) + Gn (m-2)) +
      2 * (2 * Fn (m-3) + Fn (m-4) + Kn (m-4) + K1n (m-4) + Cf (m-5)) := by
  have h0 : 0 ∈ Finset.Ico 0 m := by simp; omega
  rw [H_rec h0 (one_lt h0 (q := 1) (by simp; omega) (by omega)),
    show ((Finset.Ico 0 m).erase 0).filter (fun u => adj m 0 u) = {1, 2, m-1, m-2} by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; (try unfold adj); constructor <;> intro hz <;> omega),
    Finset.sum_insert (by simp; omega), sum_three (by omega) (by omega) (by omega),
    show (Finset.Ico 0 m).erase 0 = Finset.Ico 1 m by (ext z; simp only [Finset.mem_erase, Finset.mem_Ico]; constructor <;> intro hz <;> omega),
    refl_Ico m 1 le_rfl (by omega), refl_Ico m 2 (by omega) (by omega),
    alpha_eq m hm6, beta_eq m hm6 hev]
  ring

def Xf (k : ℕ) : ℕ := 2 * (2 * Fn (2*k-2) + Gn (2*k-2)) +
  2 * (2 * Fn (2*k-3) + Fn (2*k-4) + Kn (2*k-4) + K1n (2*k-4) + Cf (2*k-5))

theorem F_rec (t : ℕ) (ht : 4 ≤ t) : (Fn t : ℤ) = Fn (t-1) + Fn (t-3) + 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 4 := ⟨t - 4, by omega⟩
  simp [Fn, show s + 4 - 1 = s + 3 by omega, show s + 4 - 3 = s + 1 by omega]

theorem K_rec (t : ℕ) (ht : 3 ≤ t) : (Kn t : ℤ) = Kn (t-1) + Kn (t-3) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 3 := ⟨t - 3, by omega⟩
  simp [Kn, show s + 3 - 1 = s + 2 by omega]

theorem Cf_rec (t : ℕ) (ht : 3 ≤ t) : (Cf t : ℤ) = 2 * Kn t + Fn t + Fn (t-1) + Cf (t-2) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 3 := ⟨t - 3, by omega⟩
  simp [Cf, show s + 3 - 1 = s + 2 by omega, show s + 3 - 2 = s + 1 by omega]

theorem LF (t : ℕ) (ht : 7 ≤ t) : (Fn t : ℤ) - Fn (t-2) - 2 * Fn (t-4) - Fn (t-6) = 3 := by
  have h1 := F_rec t (by omega); have h2 := F_rec (t-1) (by omega); have h3 := F_rec (t-3) (by omega)
  rw [show t - 1 - 1 = t - 2 by omega, show t - 1 - 3 = t - 4 by omega] at h2
  rw [show t - 3 - 1 = t - 4 by omega, show t - 3 - 3 = t - 6 by omega] at h3
  linarith

theorem LK (t : ℕ) (ht : 6 ≤ t) : (Kn t : ℤ) - Kn (t-2) - 2 * Kn (t-4) - Kn (t-6) = 0 := by
  have h1 := K_rec t (by omega); have h2 := K_rec (t-1) (by omega); have h3 := K_rec (t-3) (by omega)
  rw [show t - 1 - 1 = t - 2 by omega, show t - 1 - 3 = t - 4 by omega] at h2
  rw [show t - 3 - 1 = t - 4 by omega, show t - 3 - 3 = t - 6 by omega] at h3
  linarith

theorem LCf : ∀ s : ℕ, (Cf (2*s+7) : ℤ) - Cf (2*s+5) - 2 * Cf (2*s+3) - Cf (2*s+1) = 3 * (2*s+7) - 8 := by
  intro s
  induction s with
  | zero => norm_num [Cf, Kn, Fn]
  | succ s ih =>
    have c1 := Cf_rec (2*(s+1)+7) (by omega)
    have c2 := Cf_rec (2*(s+1)+5) (by omega)
    have c3 := Cf_rec (2*(s+1)+3) (by omega)
    have c4 := Cf_rec (2*(s+1)+1) (by omega)
    have k1 := LK (2*(s+1)+7) (by omega)
    have f1 := LF (2*(s+1)+7) (by omega)
    have f2 := LF (2*(s+1)+6) (by omega)
    simp only [show 2*(s+1)+6 = 2*s+8 by omega,
      show 2*(s+1)+7 = 2*s+9 by omega, show 2*(s+1)+5 = 2*s+7 by omega,
      show 2*(s+1)+3 = 2*s+5 by omega, show 2*(s+1)+1 = 2*s+3 by omega] at *
    push_cast at *
    linarith

theorem Xf_expand (t : ℕ) : (Xf (t+3) : ℤ) = 2 * (2 * Fn (2*t+4) + (Fn (2*t+2) + 1)) +
    2 * (2 * Fn (2*t+3) + Fn (2*t+2) + Kn (2*t+2) + Kn (2*t) + Cf (2*t+1)) := by
  simp only [Xf, show 2*(t+3)-2 = 2*t+4 by omega, show 2*(t+3)-3 = 2*t+3 by omega,
    show 2*(t+3)-4 = 2*t+2 by omega, show 2*(t+3)-5 = 2*t+1 by omega, Gn, K1n,
    if_pos (show 3 ≤ 2*t+4 by omega), if_pos (show 2 ≤ 2*t+2 by omega),
    show 2*t+4-2 = 2*t+2 by omega, show 2*t+2-2 = 2*t by omega]
  push_cast; ring

theorem Xf_rec (k : ℕ) (hk : 6 ≤ k) :
    (Xf k : ℤ) = Xf (k-1) + 2 * Xf (k-2) + Xf (k-3) + 12 * k - 16 := by
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 6 := ⟨k - 6, by omega⟩
  rw [show s + 6 - 1 = (s+2)+3 by omega, show s + 6 - 2 = (s+1)+3 by omega,
    show s + 6 - 3 = s+3 by omega, show s + 6 = (s+3)+3 by omega,
    Xf_expand, Xf_expand, Xf_expand, Xf_expand]
  have f10 := LF (2*s+10) (by omega)
  have f9 := LF (2*s+9) (by omega)
  have f8 := LF (2*s+8) (by omega)
  have k8 := LK (2*s+8) (by omega)
  have k6 := LK (2*s+6) (by omega)
  have cc := LCf s
  simp only [show 2*s+10-2 = 2*s+8 by omega, show 2*s+10-4 = 2*s+6 by omega,
    show 2*s+10-6 = 2*s+4 by omega, show 2*s+9-2 = 2*s+7 by omega, show 2*s+9-4 = 2*s+5 by omega,
    show 2*s+9-6 = 2*s+3 by omega, show 2*s+8-2 = 2*s+6 by omega, show 2*s+8-4 = 2*s+4 by omega,
    show 2*s+8-6 = 2*s+2 by omega, show 2*s+6-2 = 2*s+4 by omega, show 2*s+6-4 = 2*s+2 by omega,
    show 2*s+6-6 = 2*s by omega] at f10 f9 f8 k8 k6
  simp only [show 2*(s+3) = 2*s+6 by omega,
    show 2*(s+2) = 2*s+4 by omega,
    show 2*(s+1) = 2*s+2 by omega]
  push_cast
  linarith

theorem Xf_eq_e : ∀ k, 3 ≤ k → Xf k = e k := by
  intro k
  induction' k using Nat.strong_induction_on with k ih
  intro hk
  rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k by omega) with rfl | rfl | rfl | h6
  · decide
  · decide
  · decide
  · have h := Xf_rec k h6
    rw [ih (k-1) (by omega) (by omega), ih (k-2) (by omega) (by omega), ih (k-3) (by omega) (by omega)] at h
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by omega⟩
    have : (e (j+6) : ℤ) = e (j+5) + 2 * e (j+4) + e (j+3) + 12 * (j+6) - 16 := by
      simp only [e]; omega
    simp only [show j + 6 - 1 = j + 5 by omega, show j + 6 - 2 = j + 4 by omega,
      show j + 6 - 3 = j + 3 by omega] at h
    exact_mod_cast (h.trans this.symm)

theorem mod_iff {m x y c : ℕ} (hx : x < m) (hy : y < m) (hc : c < m) :
    y = (x + c) % m ↔ (y = x + c ∨ y + m = x + c) := by
  by_cases h : x + c < m
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem step_iff (m : ℕ) (hm : 6 ≤ m) (a b : ZMod m) :
    (∃ k, b - a = stepZ m k) ↔ adj m a.val b.val := by
  haveI : NeZero m := ⟨by omega⟩
  haveI : Fact (1 < m) := ⟨by omega⟩
  have hx := ZMod.val_lt a
  have hy := ZMod.val_lt b
  have v1 : (1 : ZMod m).val = 1 := ZMod.val_one m
  have v2 : (2 : ZMod m).val = 2 := by rw [ZMod.val_two_eq_two_mod]; exact Nat.mod_eq_of_lt (by omega)
  have v3 : (-1 : ZMod m).val = m - 1 := by rw [ZMod.neg_val', v1]; exact Nat.mod_eq_of_lt (by omega)
  have v4 : (-2 : ZMod m).val = m - 2 := by rw [ZMod.neg_val', v2]; exact Nat.mod_eq_of_lt (by omega)
  have key : ∀ s : ZMod m, (b - a = s ↔ b.val = (a.val + s.val) % m) := by
    intro s
    rw [sub_eq_iff_eq_add', ← ZMod.val_add, ZMod.val_injective m |>.eq_iff]
  constructor
  · rintro ⟨k, hk⟩
    rw [key] at hk
    fin_cases k <;> simp only [stepZ, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
      Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] at hk
    · rw [v1, mod_iff hx hy (by omega)] at hk; unfold adj; omega
    · rw [v2, mod_iff hx hy (by omega)] at hk; unfold adj; omega
    · rw [v3, mod_iff hx hy (by omega)] at hk; unfold adj; omega
    · rw [v4, mod_iff hx hy (by omega)] at hk; unfold adj; omega
  · intro h
    unfold adj at h
    by_cases h1 : b.val = (a.val + 1) % m
    · exact ⟨0, by rw [key]; simpa [stepZ, v1] using h1⟩
    by_cases h2 : b.val = (a.val + 2) % m
    · exact ⟨1, by rw [key]; simpa [stepZ, v2] using h2⟩
    by_cases h3 : b.val = (a.val + (m - 1)) % m
    · exact ⟨2, by rw [key]; simpa [stepZ, v3] using h3⟩
    · refine ⟨3, ?_⟩
      rw [key]; simp only [stepZ]; simp [v4]
      rw [mod_iff hx hy (by omega)] at h1 h2 h3 ⊢
      omega


def LP (m : ℕ) : ℕ → Finset ℕ → ℕ → Finset (List ℕ)
  | 0, _, _ => ∅
  | f+1, S, v =>
    if v ∈ S then
      if S.card = 1 then {[v]}
      else ((S.erase v).filter (fun u => adj m v u)).biUnion
        (fun u => (LP m f (S.erase v) u).image (List.cons v))
    else ∅

def VL (m : ℕ) (S : Finset ℕ) (v : ℕ) : Set (List ℕ) :=
  {l | l.head? = some v ∧ l.Nodup ∧ l.toFinset = S ∧ l.IsChain (adj m)}

theorem LP_head {m : ℕ} : ∀ f (S : Finset ℕ) v l, l ∈ LP m f S v → l.head? = some v := by
  intro f
  induction f with
  | zero => intro S v l h; simp [LP] at h
  | succ f ih =>
    intro S v l h
    simp only [LP] at h
    split_ifs at h
    · simp at h; simp [h]
    · simp only [Finset.mem_biUnion, Finset.mem_image] at h
      obtain ⟨u, -, l', -, rfl⟩ := h; rfl
    · simp at h

theorem LP_spec (m : ℕ) : ∀ n (S : Finset ℕ) v, S.card = n →
    (LP m S.card S v).card = H m none S v ∧ ∀ l, (l ∈ LP m S.card S v ↔ l ∈ VL m S v) := by
  intro n
  induction' n using Nat.strong_induction_on with n ih
  intro S v hn
  by_cases hv : v ∈ S
  · have hpos : 0 < S.card := Finset.card_pos.2 ⟨v, hv⟩
    obtain ⟨f, hf⟩ : ∃ f, S.card = f + 1 := ⟨S.card - 1, by omega⟩
    by_cases h1 : S.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
      rw [Finset.mem_singleton] at hv; subst hv
      have : LP m ({v} : Finset ℕ).card {v} v = {[v]} := by simp [LP]
      rw [this, H_single]
      refine ⟨by simp, fun l => ?_⟩
      simp only [Finset.mem_singleton, VL, Set.mem_ofPred_eq]
      constructor
      · rintro rfl; simp
      · rintro ⟨hh, hnd, ht, -⟩
        match l, hh with
        | v' :: l', hh =>
          simp at hh; subst hh
          cases l' with
          | nil => rfl
          | cons b l'' =>
            exfalso
            have hb : b ∈ ({v'} : Finset ℕ) := by rw [← ht]; simp
            rw [Finset.mem_singleton] at hb; subst hb
            simp at hnd
    · have hc : 1 < S.card := by omega
      have hfe : (S.erase v).card = f := by rw [Finset.card_erase_of_mem hv]; omega
      have hLP : LP m S.card S v = ((S.erase v).filter (fun u => adj m v u)).biUnion
          (fun u => (LP m (S.erase v).card (S.erase v) u).image (List.cons v)) := by
        rw [hf]; simp only [LP, if_pos hv, hfe]; rw [if_neg h1]
      have IH := fun u => ih (S.erase v).card (by omega) (S.erase v) u rfl
      rw [hLP]
      constructor
      · rw [Finset.card_biUnion, H_rec hv hc]
        · apply Finset.sum_congr rfl
          intro u _
          rw [Finset.card_image_of_injective _ (List.cons_injective), (IH u).1]
        · intro u _ u' _ huu'
          simp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro l hl hl'
          simp only [Finset.mem_image] at hl hl'
          obtain ⟨l1, h1, rfl⟩ := hl
          obtain ⟨l2, h2, he⟩ := hl'
          have e1 := LP_head _ _ _ _ h1
          have e2 := LP_head _ _ _ _ h2
          simp only [List.cons.injEq] at he
          rw [he.2] at e2; rw [e1] at e2; simp at e2; exact huu' e2
      · intro l
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨u, ⟨⟨huv, huS⟩, hA⟩, l', hl', rfl⟩
          obtain ⟨hh, hnd, ht, hch⟩ := (IH u).2 l' |>.1 hl'
          refine ⟨rfl, ?_, ?_, ?_⟩
          · rw [List.nodup_cons]; refine ⟨fun h => ?_, hnd⟩
            have : v ∈ l'.toFinset := List.mem_toFinset.2 h
            rw [ht] at this; simp at this
          · rw [List.toFinset_cons, ht, Finset.insert_erase hv]
          · match l', hh with
            | b :: l'', hh =>
              simp at hh; subst hh
              exact List.isChain_cons_cons.2 ⟨hA, hch⟩
        · rintro ⟨hh, hnd, ht, hch⟩
          match l, hh with
          | v' :: l', hh =>
            simp at hh; subst hh
            rw [List.nodup_cons] at hnd
            have ht' : l'.toFinset = S.erase v' := by
              ext x; rw [Finset.mem_erase, ← ht]; simp only [List.mem_toFinset, List.toFinset_cons,
                Finset.mem_insert]
              constructor
              · intro h; exact ⟨fun e => hnd.1 (e ▸ h), Or.inr h⟩
              · rintro ⟨hx, hx' | hx'⟩; exact absurd hx' hx; exact hx'
            cases l' with
            | nil =>
              exfalso; simp at ht'
              have := Finset.card_erase_of_mem hv; rw [← ht'] at this; simp at this; omega
            | cons u l'' =>
              have hu : u ∈ S.erase v' := by rw [← ht']; simp
              rw [Finset.mem_erase] at hu
              refine ⟨u, ⟨⟨hu.1, hu.2⟩, (List.isChain_cons_cons.1 hch).1⟩, u :: l'', ?_, rfl⟩
              exact ((IH u).2 _).2 ⟨rfl, hnd.2, ht', (List.isChain_cons_cons.1 hch).2⟩
  · have hLP : LP m S.card S v = ∅ := by
      rcases S.card with _ | f
      · rfl
      · simp [LP, hv]
    rw [hLP, H_not_mem hv]
    refine ⟨rfl, fun l => ?_⟩
    simp only [Finset.notMem_empty, false_iff, VL, Set.mem_ofPred_eq]
    rintro ⟨hh, -, ht, -⟩
    apply hv; rw [← ht]
    match l, hh with
    | v' :: l', hh => simp at hh; subst hh; simp

theorem VL_ncard (m : ℕ) (S : Finset ℕ) (v : ℕ) : (VL m S v).ncard = H m none S v := by
  obtain ⟨h1, h2⟩ := LP_spec m S.card S v rfl
  have : VL m S v = ↑(LP m S.card S v) := by ext l; rw [Finset.mem_coe, h2]
  rw [this, Set.ncard_coe_finset, h1]

theorem c_eq_VL (n : ℕ) (hn : 3 ≤ n) : c (2*n) = (VL (2*n) (Finset.Ico 0 (2*n)) 0).ncard := by
  haveI : NeZero (2*n) := ⟨by omega⟩
  unfold c
  rw [← Set.ncard_univ (Seqs (2*n))]
  refine Set.ncard_congr (fun d _ => List.ofFn (fun i : Fin (2*n-1+1) =>
    (Fin.partialSum (fun j => stepZ (2*n) (d.1 j)) i).val)) ?_ ?_ ?_
  · rintro ⟨d, hd⟩ -
    set f := fun i : Fin (2*n-1+1) => Fin.partialSum (fun j => stepZ (2*n) (d j)) i with hf
    have fsurj : Function.Surjective f :=
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hd, by simp [ZMod.card]; omega⟩).2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.ofFn_succ]; simp
    · exact List.nodup_ofFn.2 (fun i j h => hd (ZMod.val_injective _ h))
    · ext x; simp only [List.mem_toFinset, List.mem_ofFn, Finset.mem_Ico]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨Nat.zero_le _, ZMod.val_lt _⟩
      · rintro ⟨-, hx⟩
        obtain ⟨i, hi⟩ := fsurj (x : ZMod (2*n))
        refine ⟨i, ?_⟩
        simp only [hf] at hi
        simp only [hi, ZMod.val_natCast, Nat.mod_eq_of_lt hx]
    · rw [List.isChain_ofFn]
      intro i hi
      rw [← step_iff (2*n) (by omega)]
      refine ⟨d ⟨i, by omega⟩, ?_⟩
      have := Fin.partialSum_succ (fun j => stepZ (2*n) (d j)) ⟨i, by omega⟩
      simp only [Fin.succ_mk, Fin.castSucc_mk] at this
      rw [this]; ring
  · rintro ⟨d, hd⟩ ⟨d', hd'⟩ - - h
    have h' := List.ofFn_injective h
    have hps : ∀ i, Fin.partialSum (fun j => stepZ (2*n) (d j)) i =
        Fin.partialSum (fun j => stepZ (2*n) (d' j)) i := fun i => ZMod.val_injective _ (congrFun h' i)
    have hdd : d = d' := by
      funext j
      have e1 := hps j.succ; have e0 := hps j.castSucc
      rw [Fin.partialSum_succ, Fin.partialSum_succ, e0] at e1
      exact stepZ_injective n hn (add_left_cancel e1)
    subst hdd; rfl
  · rintro l ⟨hh, hnd, ht, hc⟩
    have hlen : l.length = 2*n-1+1 := by
      have := List.toFinset_card_of_nodup hnd
      rw [ht] at this; simp at this; omega
    have hlt : ∀ i (h : i < l.length), l[i] < 2*n := by
      intro i h
      have : l[i] ∈ l.toFinset := List.mem_toFinset.2 (List.getElem_mem h)
      rw [ht] at this; simp at this; exact this
    have hval : ∀ i (h : i < l.length), ((l[i] : ℕ) : ZMod (2*n)).val = l[i] := by
      intro i h; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt i h)]
    have h0 : l[0]'(by omega) = 0 := by
      have := hh
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
      simpa using this
    let d : Fin (2*n-1) → Fin 4 := fun j =>
      code (((l[j.val+1]'(by omega) : ℕ) : ZMod (2*n)) - ((l[j.val]'(by omega) : ℕ) : ZMod (2*n)))
    have key : ∀ i : Fin (2*n-1+1),
        Fin.partialSum (fun j => stepZ (2*n) (d j)) i = ((l[i.val]'(by omega) : ℕ) : ZMod (2*n)) := by
      intro i
      induction i using Fin.induction with
      | zero => simp [h0]
      | succ j ih =>
        rw [Fin.partialSum_succ, ih]
        have hadj := (List.isChain_iff_getElem.1 hc) j.val (by omega)
        rw [← hval j.val (by omega), ← hval (j.val+1) (by omega), ← step_iff (2*n) (by omega)] at hadj
        obtain ⟨k, hk⟩ := hadj
        simp only [d, Fin.val_castSucc, Fin.val_succ]
        rw [hk, stepZ_code n hn, ← hk]; ring
    have hdinj : Function.Injective (Fin.partialSum (fun j => stepZ (2*n) (d j))) := by
      intro i i' h
      rw [key i, key i'] at h
      have := congrArg ZMod.val h
      rw [hval _ (by omega), hval _ (by omega)] at this
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 this)
    refine ⟨⟨d, hdinj⟩, Set.mem_univ _, ?_⟩
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    simp only [List.getElem_ofFn]
    rw [key ⟨i, by simpa using h1⟩, hval]

theorem c_even_H (k : ℕ) (hk : 3 ≤ k) : c (2 * k) = e k := by
  rw [c_eq_VL k hk, VL_ncard, Hc_eq (2*k) (by omega) (by omega), ← Xf_eq_e k hk]
  simp only [Xf]

end HP

/-- The counting lemma: Hamiltonian paths from 0 in C_{2k}(1,2) number e k. -/
theorem c_even (k : ℕ) (hk : 3 ≤ k) : c (2 * k) = e k := HP.c_even_H k hk

theorem hamPaths_ncard (n : ℕ) (hn : 3 ≤ n) : (hamPaths n).ncard = 2 * n * e n := by
  rw [bridge n hn, c_even n hn]

theorem a_eq (n : ℕ) (hn : 3 ≤ n) : (a n : ℤ) = n * e n := by
  have h := hamPaths_ncard n hn
  unfold a
  rw [h, show 2 * n * e n = 2 * (n * e n) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
  push_cast; ring

theorem e_shift (e : ℕ → ℤ)
    (hE : ∀ k, 6 ≤ k → e k = e (k-1) + 2*e (k-2) + e (k-3) + 12*k - 16) :
    ∀ k : ℕ, e (k+6) = e (k+5) + 2*e (k+4) + e (k+3) + 12*((k:ℤ)+6) - 16 := by
  intro k
  have h := hE (k+6) (by omega)
  rw [show k+6-1 = k+5 by omega, show k+6-2 = k+4 by omega, show k+6-3 = k+3 by omega] at h
  rw [h]; push_cast; ring

theorem barker_rec (a : ℕ → ℕ) (e : ℕ → ℤ) (ha : ∀ n, 3 ≤ n → (a n : ℤ) = n * e n)
    (hE : ∀ k, 6 ≤ k → e k = e (k-1) + 2*e (k-2) + e (k-3) + 12*k - 16) :
    ∀ n : ℕ, 11 < n →
      (a n : ℤ) = 5 * a (n - 1) - 6 * a (n - 2) - 4 * a (n - 3) + 7 * a (n - 4) + 5 * a (n - 5) -
        5 * a (n - 6) - 3 * a (n - 7) + a (n - 8) + a (n - 9) := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 12 := ⟨n - 12, by omega⟩
  have hs := e_shift e hE
  rw [show N+12-1 = N+11 by omega, show N+12-2 = N+10 by omega, show N+12-3 = N+9 by omega,
    show N+12-4 = N+8 by omega, show N+12-5 = N+7 by omega, show N+12-6 = N+6 by omega,
    show N+12-7 = N+5 by omega, show N+12-8 = N+4 by omega, show N+12-9 = N+3 by omega]
  rw [ha (N+12) (by omega), ha (N+11) (by omega), ha (N+10) (by omega), ha (N+9) (by omega),
    ha (N+8) (by omega), ha (N+7) (by omega), ha (N+6) (by omega), ha (N+5) (by omega),
    ha (N+4) (by omega), ha (N+3) (by omega)]
  have h9 := hs (N+6); have h8 := hs (N+5); have h7 := hs (N+4); have h6 := hs (N+3)
  have h5 := hs (N+2); have h4 := hs (N+1); have h3 := hs N
  simp only [show N+6+6 = N+12 by omega, show N+6+5 = N+11 by omega, show N+6+4 = N+10 by omega,
    show N+6+3 = N+9 by omega, show N+5+6 = N+11 by omega, show N+5+5 = N+10 by omega,
    show N+5+4 = N+9 by omega, show N+5+3 = N+8 by omega, show N+4+6 = N+10 by omega,
    show N+4+5 = N+9 by omega, show N+4+4 = N+8 by omega, show N+4+3 = N+7 by omega,
    show N+3+6 = N+9 by omega, show N+3+5 = N+8 by omega, show N+3+4 = N+7 by omega,
    show N+3+3 = N+6 by omega, show N+2+6 = N+8 by omega, show N+2+5 = N+7 by omega,
    show N+2+4 = N+6 by omega, show N+2+3 = N+5 by omega, show N+1+6 = N+7 by omega,
    show N+1+5 = N+6 by omega, show N+1+4 = N+5 by omega, show N+1+3 = N+4 by omega] at *
  push_cast at *
  linear_combination ((N:ℤ) + 12) * h9 + (-4*(N:ℤ) - 43) * h8 + (4*(N:ℤ) + 41) * h7 + ((N:ℤ) + 3) * h6
    + (-2*((N:ℤ) + 7)) * h5 + (-(N:ℤ) - 2) * h4 + ((N:ℤ) + 3) * h3

theorem gf_test (A : PowerSeries ℚ) :
    A * ((1 - X) ^ 3 * (1 - X - 2 * X ^ 2 - X ^ 3) ^ 2) =
      C (1:ℚ) * A + C (-5:ℚ) * (A * X^1) + C (6:ℚ) * (A * X^2) + C (4:ℚ) * (A * X^3)
      + C (-7:ℚ) * (A * X^4) + C (-5:ℚ) * (A * X^5) + C (5:ℚ) * (A * X^6) + C (3:ℚ) * (A * X^7)
      + C (-1:ℚ) * (A * X^8) + C (-1:ℚ) * (A * X^9) := by
  simp only [map_neg, map_one, map_ofNat]
  ring

theorem num_test :
    (2 * X ^ 3 * (60 - 96 * X - 60 * X ^ 2 + 84 * X ^ 3 + 61 * X ^ 4 - 73 * X ^ 5 - 41 * X ^ 6 +
        15 * X ^ 7 + 14 * X ^ 8) : PowerSeries ℚ) =
      C (120:ℚ) * X^3 + C (-192:ℚ) * X^4 + C (-120:ℚ) * X^5 + C (168:ℚ) * X^6 + C (122:ℚ) * X^7
      + C (-146:ℚ) * X^8 + C (-82:ℚ) * X^9 + C (30:ℚ) * X^10 + C (28:ℚ) * X^11 := by
  simp only [map_neg, map_ofNat]
  ring


theorem barker_gf (a : ℕ → ℕ)
    (hrec : ∀ n : ℕ, 11 < n →
      (a n : ℤ) = 5 * a (n - 1) - 6 * a (n - 2) - 4 * a (n - 3) + 7 * a (n - 4) + 5 * a (n - 5) -
        5 * a (n - 6) - 3 * a (n - 7) + a (n - 8) + a (n - 9))
    (h3 : a 3 = 120) (h4 : a 4 = 408) (h5 : a 5 = 1200) (h6 : a 6 = 3240) (h7 : a 7 = 8330)
    (h8 : a 8 = 20720) (h9 : a 9 = 50418) (h10 : a 10 = 120760) (h11 : a 11 = 285846) :
    (PowerSeries.mk fun n => if 3 ≤ n then (a n : ℚ) else 0) *
        ((1 - X) ^ 3 * (1 - X - 2 * X ^ 2 - X ^ 3) ^ 2) =
      2 * X ^ 3 * (60 - 96 * X - 60 * X ^ 2 + 84 * X ^ 3 + 61 * X ^ 4 - 73 * X ^ 5 - 41 * X ^ 6 +
        15 * X ^ 7 + 14 * X ^ 8) := by
  rw [gf_test, num_test]
  ext k
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C_mul_X_pow]
  by_cases hk : k < 12
  · interval_cases k <;> simp [h3, h4, h5, h6, h7, h8, h9, h10, h11] <;> norm_num
  · push Not at hk
    have hr := congrArg (Int.cast : ℤ → ℚ) (hrec k (by omega))
    push_cast at hr
    simp only [coeff_C, Nat.sub_eq_zero_iff_le, (by omega : 1 ≤ k), (by omega : 2 ≤ k), (by omega : 3 ≤ k), (by omega : 4 ≤ k),
      (by omega : 5 ≤ k), (by omega : 6 ≤ k), (by omega : 7 ≤ k), (by omega : 8 ≤ k), (by omega : 9 ≤ k),
      (by omega : 10 ≤ k), (by omega : 11 ≤ k),
      (by omega : 3 ≤ k - 1), (by omega : 3 ≤ k - 2), (by omega : 3 ≤ k - 3), (by omega : 3 ≤ k - 4),
      (by omega : 3 ≤ k - 5), (by omega : 3 ≤ k - 6), (by omega : 3 ≤ k - 7), (by omega : 3 ≤ k - 8),
      (by omega : 3 ≤ k - 9), (by omega : ¬ k ≤ 3), (by omega : ¬ k ≤ 4), (by omega : ¬ k ≤ 5),
      (by omega : ¬ k ≤ 6), (by omega : ¬ k ≤ 7), (by omega : ¬ k ≤ 8), (by omega : ¬ k ≤ 9),
      (by omega : ¬ k ≤ 10), (by omega : ¬ k ≤ 11), if_true, if_false]
    split_ifs <;> first | omega | linarith

theorem a_vals : a 3 = 120 ∧ a 4 = 408 ∧ a 5 = 1200 ∧ a 6 = 3240 ∧ a 7 = 8330 ∧ a 8 = 20720 ∧
    a 9 = 50418 ∧ a 10 = 120760 ∧ a 11 = 285846 := by
  have v : ∀ n, 3 ≤ n → a n = n * e n := fun n hn => by exact_mod_cast a_eq n hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [v _ (by norm_num)]; simp [e])

end OMA.S_oeis_a307933

open OMA.S_oeis_a307933 in
theorem OMA.solution : type_of% @OMA.S_oeis_a307933.main := by
  have hrec := barker_rec a (fun n => (e n : ℤ)) a_eq e_rec
  obtain ⟨h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := a_vals
  exact ⟨barker_gf a hrec h3 h4 h5 h6 h7 h8 h9 h10 h11, hrec⟩
