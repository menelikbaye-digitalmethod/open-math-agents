import FormalConjectures.Wikipedia.AlonSaksSeymourConjecture

/-!
Huang–Sudakov's seven-coordinate counterexample to the Alon–Saks–Seymour
conjecture (https://arxiv.org/abs/1002.4687). This builds on the prior Lean
formalizations, including the first proof at
https://github.com/lefttosolve2/open-math-agents/pull/1998. This partition uses 21 difference
patterns, including nine three-dimensional cubes, and uses 64 symbols.

The first twelve pieces combine four front edges and a matching of the six
mixed back triples. For uniform back triples the fourth front bit may be
fixed to one without fixing the other front bits. The last seven pieces
fix a nonzero initial triple and a zero fourth bit, leaving all back bits
free. The redundant coordinate in the last nine templates keeps all
projections uniformly typed.
-/

open Finset SimpleGraph AlonSaksSeymourConjecture

namespace SevenCoord

private abbrev V (n : ℕ) := Fin 7 → Fin n
private def delta {n : ℕ} (x y : V n) (i : Fin 7) : Bool := decide (x i ≠ y i)
private abbrev forb (d : Fin 7 → Bool) : Prop :=
  (∀ i : Fin 4, d (Fin.castAdd 3 i) = d 0) ∧
    (d 0 = false ↔ ∀ i : Fin 3, d (Fin.natAdd 4 i) = d 4)

private def graph (n : ℕ) : SimpleGraph (V n) where
  Adj x y := ¬ forb (delta x y)
  symm.symm _ _ h := by rwa [show ∀ a b : V n, delta a b = delta b a from
    fun _ _ => funext fun _ => by simp [delta, ne_comm]]
  loopless := ⟨fun _ h => h (by simp [forb, delta])⟩

private lemma indep_card {n : ℕ} (S : Finset (V n))
    (h : ∀ x ∈ S, ∀ y ∈ S, forb (delta x y)) : S.card ≤ 3 * n := by
  classical
  have fix {x y : V n} (hx : x ∈ S) (hy : y ∈ S) (he : x 0 = y 0) {i : Fin 3}
      (hb : x (Fin.natAdd 4 i) = y (Fin.natAdd 4 i)) : x = y := by
    obtain ⟨hf, hb'⟩ := h x hx y hy
    have h0 : delta x y 0 = false := by simp [delta, he]
    have hback := hb'.mp h0
    have h4 : delta x y 4 = false := (hback i).symm.trans (by simp [delta, hb])
    funext j
    have hd : delta x y j = false := @Fin.addCases 4 3 (fun k => delta x y k = false)
      (fun k => (hf k).trans h0) (fun k => (hback k).trans h4) j
    simpa [delta] using hd
  have cross {x y : V n} (hx : x ∈ S) (hy : y ∈ S) (he : x 0 ≠ y 0) :
      ∃ i : Fin 3, x (Fin.natAdd 4 i) = y (Fin.natAdd 4 i) := by
    by_contra! hn
    have h4 : x 4 ≠ y 4 := hn 0
    simpa [delta, he] using (h x hx y hy).2.mpr (fun i => by simp [delta, hn i, h4])
  by_cases hs : ∀ x ∈ S, ∀ y ∈ S, x 0 = y 0
  · have hb := Fintype.card_le_of_injective (fun x : S => x.1 4)
      fun x y e => Subtype.ext (fix x.2 y.2 (hs _ x.2 _ y.2) (i := 0) e)
    simp only [Fintype.card_coe, Fintype.card_fin] at hb; omega
  · push Not at hs
    obtain ⟨u, hu, v, hv, huv⟩ := hs
    let o (a : Fin n) := if a = u 0 then v else u
    have w (x : S) : ∃ i : Fin 3, x.1 (Fin.natAdd 4 i) = o (x.1 0) (Fin.natAdd 4 i) := by
      by_cases hx : x.1 0 = u 0
      · simpa [o, hx] using cross x.2 hv (hx ▸ huv)
      · simpa [o, hx] using cross x.2 hu hx
    have hb := Fintype.card_le_of_injective (fun x : S => (x.1 0, (w x).choose)) fun x y e => by
      have h1 : x.1 0 = y.1 0 := congrArg Prod.fst e
      have h2 : (w x).choose = (w y).choose := congrArg Prod.snd e
      have hx : x.1 (Fin.natAdd 4 (w x).choose) = o (x.1 0) (Fin.natAdd 4 (w x).choose) := (w x).choose_spec
      have hy : y.1 (Fin.natAdd 4 (w y).choose) = o (y.1 0) (Fin.natAdd 4 (w y).choose) := (w y).choose_spec
      rw [h2] at hx; rw [h1] at hx
      exact Subtype.ext (fix x.2 y.2 h1 (hx.trans hy.symm))
    simpa [Fintype.card_prod, Nat.mul_comm] using hb

private def pos (i : Fin 21) : Fin 5 → Fin 7 :=
  if i.val < 12 then
    Fin.append
      ((![![0,1,2], ![1,2,3], ![0,1,3], ![0,2,3]] : Fin 4 → Fin 3 → Fin 7)
        (Fin.ofNat 4 (i.val / 3)))
      ((![![4,6], ![5,6], ![4,5]] : Fin 3 → Fin 2 → Fin 7) (Fin.ofNat 3 i.val))
  else if i.val < 14 then ![3,4,5,6,6] else ![0,1,2,3,3]

private def bits (i : Fin 21) (j : Fin 5) : Bool :=
  ((![1,2,2,13,14,14,13,14,14,21,22,22,16,31,4,8,12,16,20,24,28] : Fin 21 → ℕ) i).testBit
    (4 - j.val)

private abbrev matchSq (i : Fin 21) (d : Fin 7 → Bool) : Prop := ∀ j, d (pos i j) = bits i j

set_option maxHeartbeats 2000000 in
private theorem cover : ∀ d : Fin 7 → Bool, (¬ forb d) ↔ ∃ i, matchSq i d := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem only_sq : ∀ (d : Fin 7 → Bool) (i j : Fin 21), matchSq i d → matchSq j d → i = j := by
  decide +kernel
private theorem pos_bit : ∀ i, ∃ j, bits i j = true := by decide +kernel

private def proj {n : ℕ} (i : Fin 21) (x : V n) : Fin 5 → Fin n := fun j => x (pos i j)
private def agrees {n : ℕ} (i : Fin 21) (u v : Fin 5 → Fin n) : Prop :=
  ∀ j, decide (u j ≠ v j) = bits i j

private lemma agrees_symm {n : ℕ} {i : Fin 21} {u v : Fin 5 → Fin n} (h : agrees i u v) :
    agrees i v u := fun j => by simpa [agrees, ne_comm] using h j

private lemma agrees_ne {n : ℕ} {i : Fin 21} {u v : Fin 5 → Fin n} (h : agrees i u v) : u ≠ v := by
  rintro rfl; obtain ⟨j, hj⟩ := pos_bit i; simpa [hj] using h j

private theorem part_bound (n : ℕ) : bicliquePartitionNumber (graph n) ≤ 21 * n ^ 5 := by
  classical
  let L := Fin (Fintype.card (Fin 5 → Fin n))
  let rk (i : Fin 21) (x : V n) : L := Fintype.equivFin _ (proj i x)
  let LS (i : Fin 21) (a : L) := univ.filter fun x : V n => rk i x = a
  let RS (i : Fin 21) (a : L) :=
    univ.filter fun x : V n => a < rk i x ∧ agrees i ((Fintype.equivFin _).symm a) (proj i x)
  have spec (i : Fin 21) (a : L) (x y : V n) :
      InBiclique (LS i a) (RS i a) x y ↔ matchSq i (delta x y) ∧ min (rk i x) (rk i y) = a := by
    have dec (z : V n) : (Fintype.equivFin _).symm (rk i z) = proj i z := Equiv.symm_apply_apply _ _
    change _ ↔ agrees i (proj i x) (proj i y) ∧ _
    simp only [InBiclique, LS, RS, mem_filter, mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro (⟨rfl, hlt, hh⟩ | ⟨⟨hlt, hh⟩, rfl⟩)
      · exact ⟨dec x ▸ hh, min_eq_left hlt.le⟩
      · exact ⟨agrees_symm (dec y ▸ hh), min_eq_right hlt.le⟩
    · rintro ⟨h, rfl⟩
      rcases lt_or_gt_of_ne fun e => agrees_ne h ((Fintype.equivFin _).injective e) with hlt | hlt
      · rw [min_eq_left hlt.le, dec x]; exact Or.inl ⟨rfl, hlt, h⟩
      · rw [min_eq_right hlt.le, dec y]; exact Or.inr ⟨⟨hlt, agrees_symm h⟩, rfl⟩
  let E : (Fin 21 × L) ≃ Fin (21 * n ^ 5) := Fintype.equivFinOfCardEq (by simp [L])
  refine Nat.sInf_le ⟨fun s => LS (E.symm s).1 (E.symm s).2,
    fun s => RS (E.symm s).1 (E.symm s).2, ?_, ?_, ?_⟩
  · intro s; exact disjoint_left.2 fun x hx hy =>
      (ne_of_gt (mem_filter.1 hy).2.1) (mem_filter.1 hx).2
  · intro x y
    refine ⟨fun ha => ?_, fun ⟨s, hs⟩ => (cover _).2 ⟨_, ((spec _ _ _ _).1 hs).1⟩⟩
    obtain ⟨i, hi⟩ := (cover (delta x y)).1 ha
    exact ⟨E (i, min (rk i x) (rk i y)), by simp only [Equiv.symm_apply_apply]; exact (spec _ _ _ _).2 ⟨hi, rfl⟩⟩
  · intro x y s t hs ht
    obtain ⟨hsi, hsa⟩ := (spec _ _ _ _).1 hs
    obtain ⟨hti, hta⟩ := (spec _ _ _ _).1 ht
    have he := only_sq _ _ _ hsi hti
    exact E.symm.injective (Prod.ext he (by rw [he] at hsa; exact hsa.symm.trans hta))

private lemma no_col {n k : ℕ} (c : (graph n).Coloring (Fin k)) : n ^ 7 ≤ k * (3 * n) := by
  classical
  let F a := univ.filter fun x : V n => c x = a
  have h (a : Fin k) : (F a).card ≤ 3 * n := by
    apply indep_card
    intro x hx y hy
    simp only [F, mem_filter, mem_univ, true_and] at hx hy
    by_contra hf
    exact c.valid (show (graph n).Adj x y from hf) (hx.trans hy.symm)
  calc n ^ 7 = (univ : Finset (V n)).card := by simp [V]
    _ = ∑ a : Fin k, (F a).card := card_eq_sum_card_fiberwise fun _ _ => mem_univ _
    _ ≤ ∑ _a : Fin k, 3 * n := sum_le_sum fun a _ => h a
    _ = k * (3 * n) := by simp

end SevenCoord

theorem OMA.solution : type_of% @AlonSaksSeymourConjecture.alon_saks_seymour_conjecture := by
  intro univ_thm
  have hχ : (SevenCoord.graph 64).chromaticNumber ≤ ((21 * 64 ^ 5 + 1 : ℕ) : ℕ∞) := by
    rw [Nat.cast_add_one]
    exact (univ_thm _).trans (add_le_add (Nat.cast_le.2 (SevenCoord.part_bound 64)) le_rfl)
  obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.1 hχ
  have h := SevenCoord.no_col c
  norm_num at h
