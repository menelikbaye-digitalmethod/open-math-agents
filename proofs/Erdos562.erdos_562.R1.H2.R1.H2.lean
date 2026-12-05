import OMAReductions.R_Erdos562_erdos_562_R1_H2_R1
import Mathlib

/-! Erdős–Hajnal stepping up for two colours. Consecutive binary gaps in a
monochromatic set have a long monotone interval, which projects to a
monochromatic set for the original colouring. -/

namespace OMA.Erdos562SteppingUp

open Combinatorics Filter

-- The finite Ramsey existence argument is from Erdos161.erdos_161.parts.ii.R1.H2.R1.H1.
private theorem prehom (t : ℕ)
    (ih : ∀ d : ℕ, ∃ R : ℕ, ∀ X : Finset ℕ, R ≤ X.card →
      ∀ col : Finset ℕ → Bool, ∃ S ⊆ X, S.card = d ∧ ∃ b : Bool,
        ∀ e ⊆ S, e.card = t → col e = b) :
    ∀ k : ℕ, ∃ M : ℕ, ∀ X : Finset ℕ, M ≤ X.card → ∀ col : Finset ℕ → Bool,
      ∃ S ⊆ X, S.card = k ∧ ∃ c : ℕ → Bool, ∀ e ⊆ S, e.card = t + 1 →
        ∀ m ∈ e, (∀ x ∈ e, m ≤ x) → col e = c m := by
  intro k
  induction k with
  | zero =>
    refine ⟨0, fun X _ col => ⟨∅, Finset.empty_subset _, rfl, fun _ => true, ?_⟩⟩
    intro e he hc
    rw [Finset.subset_empty.mp he] at hc
    simp at hc
  | succ k ihk =>
    obtain ⟨M, hM⟩ := ihk
    obtain ⟨R, hR⟩ := ih M
    refine ⟨R + 1, fun X hX col => ?_⟩
    have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
    set a := X.min' hXne with ha
    have haX : a ∈ X := X.min'_mem hXne
    have hamin : ∀ x ∈ X, a ≤ x := fun x hx => X.min'_le x hx
    have hX' : R ≤ (X.erase a).card := by
      rw [Finset.card_erase_of_mem haX]; omega
    obtain ⟨Y, hYX, hYc, β, hβ⟩ := hR (X.erase a) hX' (fun T => col (insert a T))
    obtain ⟨S', hS'Y, hS'c, c', hc'⟩ := hM Y (by omega) col
    have haS' : a ∉ S' := fun h => by
      have := hYX (hS'Y h)
      simp at this
    refine ⟨insert a S', ?_, ?_, Function.update c' a β, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact haX
      · exact Finset.mem_of_mem_erase (hYX (hS'Y hx))
    · rw [Finset.card_insert_of_notMem haS', hS'c]
    · intro e he hec m hm hmin
      by_cases hae : a ∈ e
      · have hma : m = a := by
          apply le_antisymm (hmin a hae)
          apply hamin
          rcases Finset.mem_insert.mp (he hm) with h | h
          · rw [h]; exact haX
          · exact Finset.mem_of_mem_erase (hYX (hS'Y h))
        subst hma
        rw [Function.update_self]
        have hsub : e.erase a ⊆ Y := by
          intro x hx
          obtain ⟨hxm, hxe⟩ := Finset.mem_erase.mp hx
          rcases Finset.mem_insert.mp (he hxe) with h | h
          · exact absurd h hxm
          · exact hS'Y h
        have hcard : (e.erase a).card = t := by
          rw [Finset.card_erase_of_mem hae, hec]; rfl
        have := hβ (e.erase a) hsub hcard
        simpa [Finset.insert_erase hae] using this
      · have hsub : e ⊆ S' := by
          intro x hx
          rcases Finset.mem_insert.mp (he hx) with h | h
          · exact absurd (h ▸ hx) hae
          · exact h
        have hma : m ≠ a := fun h => hae (h ▸ hm)
        rw [Function.update_of_ne hma]
        exact hc' e hsub hec m hm hmin

private theorem ramsey_finset (t : ℕ) : ∀ d : ℕ, ∃ R : ℕ, ∀ X : Finset ℕ, R ≤ X.card →
    ∀ col : Finset ℕ → Bool, ∃ S ⊆ X, S.card = d ∧ ∃ b : Bool,
      ∀ e ⊆ S, e.card = t → col e = b := by
  induction t with
  | zero =>
    intro d
    refine ⟨d, fun X hX col => ?_⟩
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hX
    refine ⟨S, hS, hSc, col ∅, fun e _ he => ?_⟩
    rw [Finset.card_eq_zero.mp he]
  | succ t ih =>
    intro d
    obtain ⟨M, hM⟩ := prehom t ih (2 * d)
    refine ⟨M, fun X hX col => ?_⟩
    obtain ⟨S, hSX, hSc, c, hc⟩ := hM X hX col
    have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => c x = true)
    have key : ∀ b : Bool, d ≤ (S.filter (fun x => c x = b)).card →
        ∃ T ⊆ X, T.card = d ∧ ∃ b : Bool, ∀ e ⊆ T, e.card = t + 1 → col e = b := by
      intro b hb
      obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hb
      refine ⟨T, fun x hx => hSX (Finset.mem_filter.mp (hT hx)).1, hTc, b, ?_⟩
      intro e he hec
      have hne : e.Nonempty := Finset.card_pos.mp (by omega)
      have hm := e.min'_mem hne
      rw [hc e (fun x hx => (Finset.mem_filter.mp (hT (he hx))).1) hec (e.min' hne) hm
        (fun x hx => e.min'_le x hx)]
      exact (Finset.mem_filter.mp (hT (he hm))).2
    by_cases h : d ≤ (S.filter (fun x => c x = true)).card
    · exact key true h
    · apply key false
      have : (S.filter (fun x => ¬ c x = true)) = S.filter (fun x => c x = false) := by
        apply Finset.filter_congr
        intro x _
        simp
      rw [← this]
      omega

-- The binary gap lemmas are from Erdos564.erdos_564.R2.H1.
private def level : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | d+1, x, y => if x/2 = y/2 then 0 else level d (x/2) (y/2) + 1

private lemma level_lt {d x y : ℕ} (h : x < y) (hy : y < 2^d) : level d x y < d := by
  induction d generalizing x y with
  | zero => simp at hy; omega
  | succ d ih =>
    rw [pow_succ] at hy
    simp only [level]
    split
    · omega
    · have := ih (x := x/2) (y := y/2) (by omega) (by omega)
      omega

private lemma level_triple {d x y z : ℕ} (xy : x < y) (yz : y < z) (hz : z < 2^d) :
    level d x y ≠ level d y z ∧ level d x z = max (level d x y) (level d y z) := by
  induction d generalizing x y z with
  | zero => simp at hz; omega
  | succ d ih =>
    rw [pow_succ] at hz
    by_cases a : x/2 = y/2
    · have b : y/2 ≠ z/2 := by omega
      simp [level,a,b]
    · by_cases b : y/2 = z/2
      · have c : x/2 ≠ z/2 := by omega
        simp [level,b,c]
      · have c : x/2 ≠ z/2 := by omega
        obtain ⟨hne, hm⟩ := ih (x := x/2) (y := y/2) (z := z/2) (by omega) (by omega) (by omega)
        simp only [level, if_neg a, if_neg b, if_neg c]
        omega

private def toFin (m : ℕ) (S : Finset ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => i.val ∈ S

private lemma toFin_mono {m : ℕ} {S T : Finset ℕ} (h : S ⊆ T) :
    toFin m S ⊆ toFin m T := by
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h (Finset.mem_filter.mp hi).2⟩

private lemma map_toFin {m : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range m) :
    (toFin m S).map Fin.valEmbedding = S := by
  ext x
  simp only [toFin, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hx
    exact ⟨⟨x, Finset.mem_range.mp (hS hx)⟩, hx, rfl⟩

private lemma toFin_map {m : ℕ} (S : Finset (Fin m)) :
    toFin m (S.map Fin.valEmbedding) = S := by
  ext i
  simp [toFin, Fin.val_inj]

private lemma map_fin_subset_range {m : ℕ} (S : Finset (Fin m)) :
    S.map Fin.valEmbedding ⊆ Finset.range m := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
  exact Finset.mem_range.mpr i.isLt

private def Forces (r n m : ℕ) : Prop :=
  ∀ c : Finset ℕ → Bool, ∃ S ⊆ Finset.range m, S.card = n ∧
    ∃ b : Bool, ∀ e ⊆ S, e.card = r → c e = b

private lemma forces_iff_fin {r n m : ℕ} :
    Forces r n m ↔ m ∈ {m | ∀ c : Finset (Fin m) → Bool, ∃ S : Finset (Fin m),
      S.card = n ∧ ∃ b : Bool, ∀ e ⊆ S, e.card = r → c e = b} := by
  constructor
  · intro h c
    obtain ⟨S, hSm, hSn, b, hb⟩ := h (c ∘ toFin m)
    refine ⟨toFin m S, by rw [← Finset.card_map Fin.valEmbedding, map_toFin hSm, hSn],
      b, ?_⟩
    intro e he hec
    have hsub : e.map Fin.valEmbedding ⊆ S := by
      simpa only [map_toFin hSm] using
        (Finset.map_subset_map.mpr he :
          e.map Fin.valEmbedding ⊆ (toFin m S).map Fin.valEmbedding)
    simpa [toFin_map] using hb (e.map Fin.valEmbedding) hsub (by simpa using hec)
  · intro h c
    obtain ⟨S, hSn, b, hb⟩ := h fun e => c (e.map Fin.valEmbedding)
    refine ⟨S.map Fin.valEmbedding, map_fin_subset_range S, by simpa using hSn, b, ?_⟩
    intro e he hec
    have hem := he.trans (map_fin_subset_range S)
    have hsub : toFin m e ⊆ S := by
      simpa only [toFin_map] using toFin_mono (m := m) he
    simpa only [map_toFin hem] using hb (toFin m e) hsub
      (by rw [← Finset.card_map Fin.valEmbedding, map_toFin hem, hec])

private lemma ramsey_eq (r n : ℕ) : hypergraphRamsey r n = sInf {m | Forces r n m} := by
  unfold hypergraphRamsey
  congr 1
  exact Set.ext fun _ => forces_iff_fin.symm

private lemma forces_ramsey (r n : ℕ) : Forces r n (hypergraphRamsey r n) := by
  rw [ramsey_eq]
  change sInf {m | Forces r n m} ∈ {m | Forces r n m}
  apply Nat.sInf_mem
  obtain ⟨m, hm⟩ := ramsey_finset r n
  exact ⟨m, hm (Finset.range m) (by simp)⟩

private lemma forces_mono {r n m M : ℕ} (h : Forces r n m) (hle : m ≤ M) :
    Forces r n M := by
  intro c
  obtain ⟨S, hs, hcard, b, hb⟩ := h c
  exact ⟨S, hs.trans (Finset.range_mono hle), hcard, b, hb⟩

private lemma forces_lower {r n m : ℕ} (h : Forces r n m) : n ≤ m := by
  obtain ⟨S, hS, hcard, _⟩ := h (fun _ => false)
  simpa [hcard] using Finset.card_le_card hS

private noncomputable def enum (S : Finset ℕ) (i : ℕ) : ℕ :=
  if hi : i < S.card then S.orderEmbOfFin rfl ⟨i, hi⟩ else 0

private lemma enum_mem {S : Finset ℕ} {i : ℕ} (hi : i < S.card) : enum S i ∈ S := by
  rw [enum, dif_pos hi]
  exact S.orderEmbOfFin_mem rfl _

private lemma enum_strictMono (S : Finset ℕ) : StrictMonoOn (enum S) (Set.Iio S.card) := by
  intro i hi j hj hij
  change i < S.card at hi
  change j < S.card at hj
  rw [enum, dif_pos hi, enum, dif_pos hj]
  exact (S.orderEmbOfFin rfl).strictMono (show (⟨i, hi⟩ : Fin S.card) < ⟨j, hj⟩ from hij)

private lemma image_range_enum (S : Finset ℕ) :
    (Finset.range S.card).image (enum S) = S := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact enum_mem (Finset.mem_range.mp hi)
  · intro hx
    rw [← S.image_orderEmbOfFin_univ rfl] at hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr i.isLt, by simp [enum, i.isLt]⟩

private lemma enum_image {v : ℕ → ℕ} {m : ℕ}
    (hv : StrictMonoOn v (Set.Iio m)) {i : ℕ} (hi : i < m) :
    enum ((Finset.range m).image v) i = v i := by
  let S := (Finset.range m).image v
  have hcard : S.card = m := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    exact fun _ ha _ hb => hv.injOn (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
  have he : (fun i : Fin m => v i.val) = S.orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard (fun j => Finset.mem_image.mpr
      ⟨j, Finset.mem_range.mpr j.isLt, rfl⟩) (fun j l hjl => hv j.isLt l.isLt hjl)
  change enum S i = v i
  rw [enum, dif_pos (hcard ▸ hi)]
  exact ((Finset.orderEmbOfFin_eq_orderEmbOfFin_iff).2 (rfl : i = i)).trans
    (congrFun he ⟨i, hi⟩).symm

private def gap (d : ℕ) (v : ℕ → ℕ) (i : ℕ) : ℕ := level d (v i) (v (i+1))

private noncomputable def tupleColor (d r : ℕ) (c : Finset ℕ → Bool) (v : ℕ → ℕ) : Bool := by
  classical
  exact if StrictMonoOn (gap d v) (Set.Iio r) ∨ StrictAntiOn (gap d v) (Set.Iio r)
    then c ((Finset.range r).image (gap d v))
    else decide (gap d v 0 < gap d v 1)

private lemma tupleColor_congr {d r : ℕ} {c : Finset ℕ → Bool} {v w : ℕ → ℕ}
    (h : ∀ i < r+1, v i = w i) (hr : 2 ≤ r) :
    tupleColor d r c v = tupleColor d r c w := by
  classical
  have hg (i : ℕ) (hi : i < r) : gap d v i = gap d w i := by
    simp only [gap, h i (by omega), h (i+1) (by omega)]
  have he : (Finset.range r).image (gap d v) = (Finset.range r).image (gap d w) :=
    Finset.image_congr fun i hi => hg i (Finset.mem_range.mp hi)
  have hm : StrictMonoOn (gap d v) (Set.Iio r) ↔ StrictMonoOn (gap d w) (Set.Iio r) :=
    ⟨fun hm i hi j hj hij => by rw [← hg i hi, ← hg j hj]; exact hm hi hj hij,
      fun hm i hi j hj hij => by rw [hg i hi, hg j hj]; exact hm hi hj hij⟩
  have ha : StrictAntiOn (gap d v) (Set.Iio r) ↔ StrictAntiOn (gap d w) (Set.Iio r) :=
    ⟨fun ha i hi j hj hij => by rw [← hg i hi, ← hg j hj]; exact ha hi hj hij,
      fun ha i hi j hj hij => by rw [hg i hi, hg j hj]; exact ha hi hj hij⟩
  simp only [tupleColor, hm, ha, he, hg 0 (by omega), hg 1 (by omega)]

private noncomputable def stepColor (d r : ℕ) (c : Finset ℕ → Bool) (S : Finset ℕ) : Bool :=
  tupleColor d r c (enum S)

private lemma tuple_hom {d r : ℕ} {c : Finset ℕ → Bool} {S : Finset ℕ} {b : Bool}
    (hr : 2 ≤ r) (hom : ∀ e ⊆ S, e.card = r+1 → stepColor d r c e = b)
    {w : ℕ → ℕ} (hw : StrictMonoOn w (Set.Iio (r+1))) (hmem : ∀ i < r+1, w i ∈ S) :
    tupleColor d r c w = b := by
  let E := (Finset.range (r+1)).image w
  have hsub : E ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hcard : E.card = r+1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    exact fun _ ha _ hb => hw.injOn (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
  exact (tupleColor_congr (fun _ hi => (enum_image hw hi).symm) hr).trans (hom E hsub hcard)

/-- If a gap is maximal on an interval, it is the gap between the endpoints. -/
private lemma level_eq_of_max {d k : ℕ} {v : ℕ → ℕ}
    (hv : StrictMonoOn v (Set.Iio (k+1))) (hbound : ∀ i ≤ k, v i < 2^d) :
    ∀ {i j a : ℕ}, i ≤ a → a < j → j ≤ k →
      (∀ l, i ≤ l → l < j → gap d v l ≤ gap d v a) →
      level d (v i) (v j) = gap d v a := by
  intro i j
  induction j with
  | zero => intro a _ ha; omega
  | succ j ih =>
    intro a hia haj hj hmax
    by_cases hij : i = j
    · have ha : a = j := by omega
      simp only [hij, ha, gap]
    · have hlt : i < j := by omega
      have htri := (level_triple (d := d) (hv (show i < k+1 by omega)
        (show j < k+1 by omega) hlt) (hv (show j < k+1 by omega)
        (show j+1 < k+1 by omega) (Nat.lt_succ_self j)) (hbound (j+1) hj)).2
      change level d (v i) (v (j+1)) = max (level d (v i) (v j)) (gap d v j) at htri
      rw [htri]
      by_cases haj' : a < j
      · rw [ih hia haj' (by omega) (fun l hli hlj => hmax l hli (by omega)),
            max_eq_left (hmax j hlt.le (by omega))]
      · have ha : a = j := by omega
        have hle : level d (v i) (v j) ≤ gap d v a := by
          have hne : (Finset.Ico i j).Nonempty := ⟨i, Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩⟩
          obtain ⟨u, hu, humax⟩ := Finset.exists_max_image (Finset.Ico i j) (gap d v) hne
          obtain ⟨hui, huj⟩ := Finset.mem_Ico.mp hu
          rw [ih hui huj (by omega) (fun l hli hlj => humax l (Finset.mem_Ico.mpr ⟨hli, hlj⟩))]
          exact hmax u hui (by omega)
        subst a
        exact max_eq_right hle

private lemma mono_prefix {v : ℕ → ℕ} {m : ℕ} (h : ∀ i, i+1 < m → v i < v (i+1)) :
    StrictMonoOn v (Set.Iio m) :=
  strictMonoOn_of_lt_add_one Set.ordConnected_Iio fun i _ _ hi => h i hi

/-- On a monotone run, every selection of gaps is realised by a subset of its vertices. -/
private lemma select_gaps {d k r : ℕ} {v j : ℕ → ℕ}
    (hr : 0 < r)
    (hv : StrictMonoOn v (Set.Iio (k+1))) (hbound : ∀ i ≤ k, v i < 2^d)
    (hj : StrictMonoOn j (Set.Iio r)) (hjk : ∀ i < r, j i < k)
    (hmono : StrictMonoOn (gap d v) (Set.Iio k) ∨ StrictAntiOn (gap d v) (Set.Iio k)) :
    ∃ p : ℕ → ℕ, (∀ i < r+1, p i < k+1) ∧ StrictMonoOn p (Set.Iio (r+1)) ∧
      ∀ i < r, gap d (v ∘ p) i = gap d v (j i) := by
  rcases hmono with hinc | hdec
  · let p (i : ℕ) := if i = 0 then j 0 else j (i-1)+1
    have hnext (i : ℕ) : p (i+1) = j i+1 := by simp [p]
    have hleft (i : ℕ) (hi : i < r) : p i ≤ j i := by
      by_cases hz : i = 0
      · simp [p, hz]
      · have h := hj (show i-1 < r by omega) hi (show i-1 < i by omega)
        simpa [p, hz] using h
    have hp (i : ℕ) (hi : i < r+1) : p i < k+1 := by
      cases i with
      | zero => simpa [p] using (hjk 0 hr).trans (Nat.lt_succ_self k)
      | succ i => rw [hnext]; exact Nat.succ_lt_succ (hjk i (by omega))
    refine ⟨p, hp, mono_prefix (fun i hi => by
      rw [hnext]
      exact Nat.lt_succ_of_le (hleft i (by omega))), ?_⟩
    intro i hi
    change level d (v (p i)) (v (p (i+1))) = gap d v (j i)
    rw [hnext]
    refine level_eq_of_max hv hbound (hleft i hi) (Nat.lt_succ_self _) (hjk i hi) ?_
    intro l _ hl
    exact hinc.monotoneOn (show l < k by have := hjk i hi; omega) (hjk i hi) (by omega)
  · let p (i : ℕ) := if i < r then j i else j (r-1)+1
    have hleft (i : ℕ) (hi : i < r) : p i = j i := if_pos hi
    have hnext (i : ℕ) (hi : i < r) : j i < p (i+1) := by
      by_cases hl : i+1 < r
      · rw [hleft _ hl]
        exact hj hi hl (Nat.lt_succ_self i)
      · have he : r-1 = i := by omega
        simp [p, hl, he]
    have hp (i : ℕ) (hi : i < r+1) : p i < k+1 := by
      by_cases hl : i < r
      · rw [hleft _ hl]
        exact (hjk i hl).trans (Nat.lt_succ_self k)
      · simpa [p, hl] using Nat.succ_lt_succ (hjk (r-1) (by omega))
    refine ⟨p, hp, mono_prefix (fun i hi => by rw [hleft i (by omega)]; exact hnext i (by omega)), ?_⟩
    intro i hi
    change level d (v (p i)) (v (p (i+1))) = gap d v (j i)
    rw [hleft i hi]
    refine level_eq_of_max hv hbound le_rfl (hnext i hi) (by
      have := hp (i+1) (by omega)
      omega) ?_
    intro l hl hlt
    exact hdec.antitoneOn (hjk i hi) (show l < k by have := hp (i+1) (by omega); omega) hl

private lemma gap_shift (d : ℕ) (v : ℕ → ℕ) (a i : ℕ) :
    gap d (fun j => v (a+j)) i = gap d v (a+i) := by
  simp only [gap, Nat.add_assoc]

/-- Every change of direction in the prefix has the same initial direction.
Thus one of the two intervals at the middle of the prefix is monotone. -/
private lemma long_run {d r n k : ℕ} {c : Finset ℕ → Bool} {v : ℕ → ℕ} {b : Bool}
    (hr : 3 ≤ r) (hk : 0 < k) (hn : r + 2*k ≤ n)
    (hv : StrictMonoOn v (Set.Iio n)) (hbound : ∀ i < n, v i < 2^d)
    (hom : ∀ w : ℕ → ℕ, StrictMonoOn w (Set.Iio (r+1)) →
      (∀ i < r+1, ∃ j < n, w i = v j) → tupleColor d r c w = b) :
    ∃ a : ℕ, a+k < n ∧
      (StrictMonoOn (gap d (fun i => v (a+i))) (Set.Iio k) ∨
       StrictAntiOn (gap d (fun i => v (a+i))) (Set.Iio k)) := by
  let p (i : ℕ) := decide (gap d v i < gap d v (i+1))
  have hne (i : ℕ) (hi : i+2 < n) : gap d v i ≠ gap d v (i+1) :=
    (level_triple (hv (show i < n by omega) (show i+1 < n by omega) (by omega))
      (hv (show i+1 < n by omega) hi (by omega)) (hbound _ hi)).1
  have hturn (i : ℕ) (hi : i+2 < 2*k) (ht : p i ≠ p (i+1)) : p i = b := by
    let w (j : ℕ) := v (i+j)
    have hw : StrictMonoOn w (Set.Iio (r+1)) := by
      intro x hx y hy hxy
      change x < r+1 at hx
      change y < r+1 at hy
      exact hv (show i+x < n by omega) (show i+y < n by omega) (by omega)
    have hc := hom w hw (fun j hj => ⟨i+j, by omega, rfl⟩)
    have hgap (j : ℕ) : gap d w j = gap d v (i+j) := gap_shift d v i j
    have h01 : (decide (gap d w 0 < gap d w 1)) = p i := by
      simp only [p, hgap, Nat.add_zero]
    have h12 : (decide (gap d w 1 < gap d w 2)) = p (i+1) := by
      simp only [p, hgap]
    have hnm : ¬ (StrictMonoOn (gap d w) (Set.Iio r) ∨
        StrictAntiOn (gap d w) (Set.Iio r)) := by
      intro hm
      apply ht
      rw [← h01, ← h12]
      rcases hm with hm | hm
      · have ha := hm (show 0 < r by omega) (show 1 < r by omega) (by decide : 0 < 1)
        have hb := hm (show 1 < r by omega) (show 2 < r by omega) (by decide : 1 < 2)
        simp [ha, hb]
      · have ha := hm (show 0 < r by omega) (show 1 < r by omega) (by decide : 0 < 1)
        have hb := hm (show 1 < r by omega) (show 2 < r by omega) (by decide : 1 < 2)
        simp [ha.not_gt, hb.not_gt]
    simpa only [tupleColor, if_neg hnm, h01] using hc
  have hleft : ∀ j i : ℕ, i ≤ j → j+1 < 2*k → p j = b → p i = b := by
    intro j
    induction j with
    | zero =>
      intro i hi _ hp
      have : i = 0 := by omega
      simpa only [this] using hp
    | succ j ih =>
      intro i hi hj hp
      by_cases he : i = j+1
      · simpa only [he] using hp
      apply ih i (by omega) (by omega)
      by_contra hb
      exact hb (hturn j (by omega) (fun he' => hb (he'.trans hp)))
  have run (a : ℕ) (ha : a+k < n) (s : Bool)
      (hs : ∀ i : ℕ, i+1 < k → p (a+i) = s) :
      StrictMonoOn (gap d (fun i => v (a+i))) (Set.Iio k) ∨
        StrictAntiOn (gap d (fun i => v (a+i))) (Set.Iio k) := by
    cases s with
    | false =>
      right
      apply strictAntiOn_of_add_one_lt Set.ordConnected_Iio
      intro i _ _ hi
      change i+1 < k at hi
      simp only [gap_shift, ← Nat.add_assoc]
      exact lt_of_le_of_ne (Nat.le_of_not_gt (of_decide_eq_false (hs i hi)))
        (hne (a+i) (by omega)).symm
    | true =>
      left
      apply mono_prefix
      intro i hi
      simpa only [gap_shift, ← Nat.add_assoc] using of_decide_eq_true (hs i hi)
  by_cases hb : p (k-1) = b
  · have ha : 0+k < n := by omega
    refine ⟨0, ha, run 0 ha b ?_⟩
    intro i hi
    simpa only [Nat.zero_add] using hleft (k-1) i (by omega) (by omega) hb
  · have ha : k-1+k < n := by omega
    refine ⟨k-1, ha, run (k-1) ha (!b) ?_⟩
    intro i hi
    have he : p (k-1+i) ≠ b := fun he => hb (hleft _ _ (by omega) (by omega) he)
    cases b <;> simpa using he

/-- A monochromatic clique after stepping up supplies a smaller clique before stepping up. -/
private lemma forces_of_step {d r n k : ℕ} (hr : 3 ≤ r) (hk : 0 < k) (hn : r+2*k ≤ n)
    (h : Forces (r+1) n (2^d)) : Forces r k d := by
  intro c
  obtain ⟨S, hS, hcard, b, hb⟩ := h (stepColor d r c)
  let v := enum S
  have hv : StrictMonoOn v (Set.Iio n) := by simpa [v, hcard] using enum_strictMono S
  have hmem (i : ℕ) (hi : i < n) : v i ∈ S := enum_mem (hcard ▸ hi)
  have hbound (i : ℕ) (hi : i < n) : v i < 2^d := Finset.mem_range.mp (hS (hmem i hi))
  have hhom (w : ℕ → ℕ) (hw : StrictMonoOn w (Set.Iio (r+1)))
      (hwv : ∀ i < r+1, ∃ j < n, w i = v j) : tupleColor d r c w = b :=
    tuple_hom (by omega) hb hw (fun i hi => by
      obtain ⟨j, hj, he⟩ := hwv i hi
      rw [he]
      exact hmem j hj)
  obtain ⟨a, ha, hmono⟩ := long_run hr hk hn hv hbound hhom
  let u (i : ℕ) := v (a+i)
  have hu : StrictMonoOn u (Set.Iio (k+1)) := by
    intro i hi j hj hij
    change i < k+1 at hi
    change j < k+1 at hj
    exact hv (show a+i < n by omega) (show a+j < n by omega) (by omega)
  have hub (i : ℕ) (hi : i ≤ k) : u i < 2^d := hbound (a+i) (by omega)
  let T := (Finset.range k).image (gap d u)
  have hT : T ⊆ Finset.range d := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hik := Finset.mem_range.mp hi
    exact Finset.mem_range.mpr (level_lt
      (hu (show i < k+1 by omega) (show i+1 < k+1 by omega) (by omega)) (hub _ hik))
  have hginj : Set.InjOn (gap d u) (Set.Iio k) :=
    hmono.elim StrictMonoOn.injOn StrictAntiOn.injOn
  have hTcard : T.card = k := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    exact fun _ hi _ hj => hginj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  refine ⟨T, hT, hTcard, b, ?_⟩
  intro E hE hEc
  let I := (Finset.range k).filter (fun i => gap d u i ∈ E)
  have hIE : I.image (gap d u) = E := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hi).2
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hE hx)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hx⟩, rfl⟩
  have hIc : I.card = r := by
    rw [← Finset.card_image_of_injOn (f := gap d u) (s := I), hIE, hEc]
    exact fun i hi j hj => hginj (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  let j := enum I
  have hj : StrictMonoOn j (Set.Iio r) := by simpa [j, hIc] using enum_strictMono I
  have hjk (i : ℕ) (hi : i < r) : j i < k :=
    Finset.mem_range.mp (Finset.mem_filter.mp (enum_mem (hIc ▸ hi))).1
  obtain ⟨p, hp, hpm, hpg⟩ := select_gaps (by omega : 0 < r) hu hub hj hjk hmono
  have hw : StrictMonoOn (u ∘ p) (Set.Iio (r+1)) :=
    fun i hi j hj hij => hu (hp i hi) (hp j hj) (hpm hi hj hij)
  have hc := hhom (u ∘ p) hw (fun i hi => ⟨a+p i, by have := hp i hi; omega, rfl⟩)
  have hwmono : StrictMonoOn (gap d (u ∘ p)) (Set.Iio r) ∨
      StrictAntiOn (gap d (u ∘ p)) (Set.Iio r) := by
    rcases hmono with hinc | hdec
    · exact Or.inl (fun x hx y hy hxy => by
        rw [hpg x hx, hpg y hy]
        exact hinc (hjk x hx) (hjk y hy) (hj hx hy hxy))
    · exact Or.inr (fun x hx y hy hxy => by
        rw [hpg x hx, hpg y hy]
        exact hdec (hjk x hx) (hjk y hy) (hj hx hy hxy))
  have hEG : (Finset.range r).image (gap d (u ∘ p)) = E := by
    calc
      _ = (Finset.range r).image (gap d u ∘ j) :=
        Finset.image_congr fun i hi => hpg i (Finset.mem_range.mp hi)
      _ = ((Finset.range r).image j).image (gap d u) := (Finset.image_image ..).symm
      _ = E := by rw [← hIc, image_range_enum, hIE]
  simpa only [tupleColor, if_pos hwmono, hEG] using hc

private lemma finite_step (r n k : ℕ) (hr : 3 ≤ r) (hk : 0 < k) (hn : r+2*k ≤ n) :
    2 ^ (hypergraphRamsey r k - 1) < hypergraphRamsey (r+1) n := by
  let R := hypergraphRamsey r k
  have hR : k ≤ R := forces_lower (forces_ramsey r k)
  by_contra! h
  have hf : Forces r k (R-1) :=
    forces_of_step hr hk hn (forces_mono (forces_ramsey (r+1) n) h)
  have he : R ≤ R-1 := by
    change hypergraphRamsey r k ≤ R-1
    rw [ramsey_eq]
    exact Nat.sInf_le (show R-1 ∈ {m | Forces r k m} from hf)
  omega

end OMA.Erdos562SteppingUp

open Combinatorics Filter OMA.Erdos562SteppingUp in
theorem OMA.solution : OMA.R_Erdos562_erdos_562_R1_H2_R1.H2 := by
  intro r hr
  filter_upwards [Filter.eventually_ge_atTop (2*r+16)] with n hn
  let R := hypergraphRamsey r (n/4)
  have hR : 4 ≤ R := by
    have h := forces_lower (forces_ramsey r (n/4))
    change n/4 ≤ R at h
    omega
  have hstep := finite_step r n (n/4) hr (by omega) (by omega)
  have hlog : (2/3 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hRr : (4 : ℝ) ≤ R := by exact_mod_cast hR
  change Real.exp ((R : ℝ)/2) ≤ (hypergraphRamsey (r+1) n : ℝ)
  calc
    _ ≤ Real.exp (Real.log 2 * ((R-1 : ℕ) : ℝ)) := by
      apply Real.exp_le_exp.mpr
      rw [Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one]
      nlinarith [mul_nonneg (sub_nonneg.mpr hlog)
        (sub_nonneg.mpr (show (1 : ℝ) ≤ R by linarith))]
    _ = ((2 ^ (R-1) : ℕ) : ℝ) := by
      rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      norm_cast
    _ ≤ _ := by exact_mod_cast hstep.le
