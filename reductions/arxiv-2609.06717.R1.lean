import OMAStatements.S_arxiv_2609_06717
import Mathlib

namespace OMA.R_arxiv_2609_06717_R1

open OMA.S_arxiv_2609_06717

private lemma avoids_iff {n : ℕ} {w : Equiv.Perm (Fin n)} :
    Avoids1324 w ↔ ¬ (∃ a b c d, a < b ∧ b < c ∧ c < d ∧ w a < w c ∧ w c < w b ∧ w b < w d) := by
  unfold Avoids1324
  apply not_congr
  constructor
  · rintro ⟨f, hf, hv⟩
    exact ⟨f 0, f 1, f 2, f 3, hf (by decide), hf (by decide), hf (by decide), hv⟩
  · rintro ⟨a,b,c,d,hab,hbc,hcd,hv⟩
    refine ⟨![a,b,c,d], ?_, hv⟩
    apply Fin.strictMono_iff_lt_succ.2
    intro i
    fin_cases i <;> assumption

/-- Extending through `succAbove` inserts a fixed point at the cut. -/
private lemma ins_at {n : ℕ} (p : Fin (n + 1)) (w : Equiv.Perm (Fin n)) :
    (Equiv.Perm.viaFintypeEmbedding w (Fin.succAboveOrderEmb p).toEmbedding) p = p := by
  apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
  rintro ⟨i, hi⟩
  exact Fin.succAbove_ne p i hi

private lemma ins_above {n : ℕ} (p : Fin (n + 1)) (w : Equiv.Perm (Fin n)) (i : Fin n) :
    (Equiv.Perm.viaFintypeEmbedding w (Fin.succAboveOrderEmb p).toEmbedding) (p.succAbove i) = p.succAbove (w i) := by
  apply Equiv.Perm.viaFintypeEmbedding_apply_image

private lemma ins_side {n : ℕ} {p : Fin (n + 1)} {w : Equiv.Perm (Fin n)}
    (h : (∀ index : Fin _, index.val < p.val ↔ (w index).val < p.val)) {i : Fin (n + 1)} :
    (i < p ↔ w.viaFintypeEmbedding (Fin.succAboveOrderEmb p).toEmbedding i < p) ∧
    (p < i ↔ p < w.viaFintypeEmbedding (Fin.succAboveOrderEmb p).toEmbedding i) := by
  refine Fin.succAboveCases p ?_ (fun j => ?_) i
  · rw [ins_at]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · rw [ins_above, Fin.succAbove_lt_iff_castSucc_lt, Fin.succAbove_lt_iff_castSucc_lt,
      Fin.lt_succAbove_iff_le_castSucc, Fin.lt_succAbove_iff_le_castSucc]
    have hj := h j
    exact ⟨hj, show p.val ≤ j.val ↔ p.val ≤ (w j).val by omega⟩

/-- If a new occurrence uses the inserted point, it can only use it at an
end. A point on the other side of the cut supplies the same end. -/
private lemma ins_avoid {n : ℕ} {p : Fin (n + 1)} {w : Equiv.Perm (Fin n)}
    (h0 : 0 < p.val) (hn : p.val < n) (hc : (∀ index : Fin _, index.val < p.val ↔ (w index).val < p.val)) :
    Avoids1324 (w.viaFintypeEmbedding (Fin.succAboveOrderEmb p).toEmbedding) ↔ Avoids1324 w := by
  rw [avoids_iff, avoids_iff]
  let v := (Equiv.Perm.viaFintypeEmbedding w (Fin.succAboveOrderEmb p).toEmbedding)
  change (¬ ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ v a < v c ∧ v c < v b ∧ v b < v d) ↔
    (¬ ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ w a < w c ∧ w c < w b ∧ w b < w d)
  have side (i : Fin (n + 1)) : (i < p ↔ v i < p) ∧ (p < i ↔ p < v i) :=
    ins_side hc
  have vip : v p = p := ins_at p w
  have pull {a b c d : Fin (n + 1)} (ha : a ≠ p) (hb : b ≠ p) (hc : c ≠ p)
      (hd : d ≠ p) (hab : a < b) (hbc : b < c) (hcd : c < d)
      (hv : v a < v c ∧ v c < v b ∧ v b < v d) : (∃ a b c d, a < b ∧ b < c ∧ c < d ∧ w a < w c ∧ w c < w b ∧ w b < w d) := by
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq ha
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hb
    obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hc
    obtain ⟨d, rfl⟩ := Fin.exists_succAbove_eq hd
    simp only [v, ins_above, Fin.succAbove_lt_succAbove_iff] at hab hbc hcd hv
    exact ⟨a,b,c,d,hab,hbc,hcd,hv⟩
  constructor
  · intro hv
    rintro ⟨a,b,c,d,hab,hbc,hcd,hav,hbv,hcv⟩
    apply hv
    refine ⟨p.succAbove a,p.succAbove b,p.succAbove c,p.succAbove d, ?_⟩
    simpa only [v, ins_above, Fin.succAbove_lt_succAbove_iff] using
      And.intro hab (And.intro hbc (And.intro hcd (And.intro hav (And.intro hbv hcv))))
  · intro hw
    rintro ⟨a,b,c,d,hab,hbc,hcd,hav,hbv,hcv⟩
    apply hw
    have hb : b ≠ p := by
      rintro rfl
      rw [vip] at hbv
      exact (not_lt_of_gt ((side c).2.mp hbc)) hbv
    have hc : c ≠ p := by
      rintro rfl
      rw [vip] at hbv
      exact (not_lt_of_gt ((side b).1.mp hbc)) hbv
    by_cases ha : a = p
    · subst a
      have hd := (hab.trans (hbc.trans hcd)).ne'
      let x : Fin (n + 1) := ⟨0, by omega⟩
      have hxp : x < p := h0
      exact pull hxp.ne hb hc hd (hxp.trans hab) hbc hcd
        ⟨((side x).1.mp hxp).trans (vip ▸ hav), hbv, hcv⟩
    by_cases hd : d = p
    · subst d
      let x : Fin (n + 1) := Fin.last n
      have hpx : p < x := hn
      exact pull ha hb hc hpx.ne' hab hbc (hcd.trans hpx)
        ⟨hav, hbv, (vip ▸ hcv).trans ((side x).2.mp hpx)⟩
    exact pull ha hb hc hd hab hbc hcd ⟨hav,hbv,hcv⟩
private lemma ins_inv {n : ℕ} {p : Fin (n + 1)} {w : Equiv.Perm (Fin n)}
    (hc : (∀ index : Fin _, index.val < p.val ↔ (w index).val < p.val)) : inversions w = inversions ((Equiv.Perm.viaFintypeEmbedding w (Fin.succAboveOrderEmb p).toEmbedding)) := by
  classical
  unfold inversions
  refine Finset.card_bij (fun i _ => (p.succAbove i.1, p.succAbove i.2)) ?_ ?_ ?_
  · intro i hi
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, ins_above,
      Fin.succAbove_lt_succAbove_iff] using hi
  · intro i _ j _ heq
    exact Prod.ext ((Fin.strictMono_succAbove p).injective (congrArg Prod.fst heq))
      ((Fin.strictMono_succAbove p).injective (congrArg Prod.snd heq))
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    obtain ⟨hij, hv⟩ := h
    have hi : i ≠ p := by
      rintro rfl
      rw [ins_at] at hv
      exact (not_lt_of_gt (ins_side hc |>.2.mp hij)) hv
    have hj : j ≠ p := by
      rintro rfl
      rw [ins_at] at hv
      exact (not_lt_of_gt (ins_side hc |>.1.mp hij)) hv
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hi
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hj
    refine ⟨(a,b), ?_, rfl⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, ins_above,
      Fin.succAbove_lt_succAbove_iff] using And.intro hij hv

private lemma ins_cut_le {n : ℕ} {p : Fin (n + 1)} {w : Equiv.Perm (Fin n)}
    {t : ℕ} (ht : t ≤ p.val) : (∀ index : Fin _, index.val < t ↔ ((Equiv.Perm.viaFintypeEmbedding w (Fin.succAboveOrderEmb p).toEmbedding) index).val < t) ↔ (∀ index : Fin _, index.val < t ↔ (w index).val < t) := by
  have vals (i : Fin n) : (p.succAbove i).val < t ↔ i.val < t := by
    by_cases hi : i.val < p.val
    · rw [Fin.succAbove_of_castSucc_lt _ _ hi]
      rfl
    · rw [Fin.succAbove_of_le_castSucc _ _ (show p.val ≤ i.val by omega)]
      change i.val + 1 < t ↔ _
      omega
  constructor
  · intro h i
    simpa only [ins_above, vals] using h (p.succAbove i)
  · intro h i
    refine Fin.succAboveCases p ?_ (fun j => ?_) i
    · rw [ins_at]
    · simpa only [ins_above, vals] using h j

private lemma ins_cut_gt {n : ℕ} {p : Fin (n + 1)} {w : Equiv.Perm (Fin n)}
    {t : ℕ} (ht : p.val ≤ t) : (∀ index : Fin _, index.val < t + 1 ↔ ((Equiv.Perm.viaFintypeEmbedding w (Fin.succAboveOrderEmb p).toEmbedding) index).val < t + 1) ↔ (∀ index : Fin _, index.val < t ↔ (w index).val < t) := by
  have vals (i : Fin n) : (p.succAbove i).val < t + 1 ↔ i.val < t := by
    by_cases hi : i.val < p.val
    · rw [Fin.succAbove_of_castSucc_lt _ _ hi]
      change i.val < t + 1 ↔ _
      omega
    · rw [Fin.succAbove_of_le_castSucc _ _ (show p.val ≤ i.val by omega)]
      change i.val + 1 < t + 1 ↔ _
      omega
  constructor
  · intro h i
    simpa only [ins_above, vals] using h (p.succAbove i)
  · intro h i
    refine Fin.succAboveCases p ?_ (fun j => ?_) i
    · rw [ins_at]
    · simpa only [ins_above, vals] using h j

private lemma ins_injective {n : ℕ} (p : Fin (n + 1)) :
    Function.Injective (fun w : Equiv.Perm (Fin n) => (Equiv.Perm.viaFintypeEmbedding w (Fin.succAboveOrderEmb p).toEmbedding)) := by
  intro w v h
  apply Equiv.ext
  intro i
  apply (Fin.strictMono_succAbove p).injective
  have hi := congrArg (fun x : Equiv.Perm (Fin (n + 1)) => x (p.succAbove i)) h
  simpa only [ins_above] using hi

private lemma exists_ins {n : ℕ} {p : Fin (n + 1)} {v : Equiv.Perm (Fin (n + 1))}
    (hp : v p = p) : ∃ w, (Equiv.Perm.viaFintypeEmbedding w (Fin.succAboveOrderEmb p).toEmbedding) = v := by
  classical
  let e := ((Fin.succAboveOrderEmb p).toEmbedding).toEquivRange
  have hpres (i : Fin (n + 1)) : i ∈ Set.range (Fin.succAboveOrderEmb p).toEmbedding ↔
      v i ∈ Set.range (Fin.succAboveOrderEmb p).toEmbedding := by
    change (∃ j, p.succAbove j = i) ↔ ∃ j, p.succAbove j = v i
    simp only [Fin.exists_succAbove_eq_iff]
    nth_rw 2 [← hp]
    exact v.injective.ne_iff.symm
  let w := e.permCongr.symm (v.subtypePerm (fun i => (hpres i).symm))
  refine ⟨w, ?_⟩
  apply Equiv.ext
  intro i
  refine Fin.succAboveCases p ?_ (fun j => ?_) i
  · change (Equiv.Perm.viaFintypeEmbedding w (Fin.succAboveOrderEmb p).toEmbedding) p = v p
    rw [ins_at, hp]
  · change (Equiv.Perm.viaFintypeEmbedding w (Fin.succAboveOrderEmb p).toEmbedding) (p.succAbove j) = v (p.succAbove j)
    rw [ins_above]
    change (e (w j)).val = v (e j).val
    simp [w, Equiv.permCongr_apply]

/-- A nonempty block with a nonempty block on each side must be increasing. -/
private lemma middle_increasing {n : ℕ} {v : Equiv.Perm (Fin n)} (ha : Avoids1324 v)
    {t u : ℕ} (h0 : 0 < t) (hn : u < n) (ht : (∀ index : Fin _, index.val < t ↔ (v index).val < t)) (hu : (∀ index : Fin _, index.val < u ↔ (v index).val < u))
    {i j : Fin n} (hi : t ≤ i.val) (hij : i < j) (hj : j.val < u) : v i < v j := by
  rw [avoids_iff] at ha
  by_contra! h
  have hv : v j < v i := lt_of_le_of_ne h (fun e => hij.ne' (v.injective e))
  let a : Fin n := ⟨0, by omega⟩
  let d : Fin n := ⟨u, hn⟩
  have hai : a < i := show 0 < i.val by omega
  have hjd : j < d := hj
  have hav := (ht a).mp h0
  have hjv : t ≤ (v j).val := by
    have hh := ht j
    change i.val < j.val at hij
    omega
  have hiv : (v i).val < u := (hu i).mp (lt_trans hij hj)
  have hdv : u ≤ (v d).val := by
    have hh := hu d
    change u < u ↔ _ at hh
    omega
  exact ha ⟨a,i,j,d,hai,hij,hjd,show (v a).val < (v j).val by omega,hv,
    show (v i).val < (v d).val by omega⟩

private lemma fixes_start_middle {n : ℕ} {v : Equiv.Perm (Fin n)} (ha : Avoids1324 v)
    {t u : ℕ} (h0 : 0 < t) (htu : t < u) (hn : u < n) (ht : (∀ index : Fin _, index.val < t ↔ (v index).val < t))
    (hu : (∀ index : Fin _, index.val < u ↔ (v index).val < u)) :
    v ⟨t, by omega⟩ = (⟨t, by omega⟩ : Fin n) := by
  let i : Fin n := ⟨t, by omega⟩
  change v i = i
  let j := v.symm i
  have hjv : v j = i := v.apply_symm_apply i
  have hit := ht i
  have hjt := ht j
  have hju := hu j
  simp only [hjv] at hjt hju
  change t < t ↔ _ at hit
  change _ ↔ t < t at hjt
  change _ ↔ t < u at hju
  by_contra h
  have hne : i ≠ j := fun e => h (e ▸ hjv)
  have hij : i < j := lt_of_le_of_ne (show t ≤ j.val by omega) hne
  have hji := middle_increasing ha h0 hn ht hu (i := i) (j := j) (by rfl) hij (hju.mpr htu)
  rw [hjv] at hji
  change (v i).val < t at hji
  omega

private lemma first_middle {n : ℕ} {v : Equiv.Perm (Fin n)} (ha : Avoids1324 v)
    (h : ∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n ∧ (∀ index : Fin _, index.val < t ↔ (v index).val < t) ∧ (∀ index : Fin _, index.val < u ↔ (v index).val < u)) :
    ∃ p : Fin n, 0 < p.val ∧ p.val + 1 < n ∧ (∀ index : Fin _, index.val < p.val ↔ (v index).val < p.val)
      ∧ v p = p ∧ ∀ t : ℕ, 0 < t → (∀ index : Fin _, index.val < t ↔ (v index).val < t) → p.val ≤ t := by
  classical
  obtain ⟨t,u,h0,htu,hun,ht,hu⟩ := h
  let q : ℕ := Nat.find (show ∃ t : ℕ, 0 < t ∧ t < n ∧ (∀ index : Fin _, index.val < t ↔ (v index).val < t) from
    ⟨t,h0,htu.trans hun,ht⟩)
  have hq := Nat.find_spec (show ∃ t : ℕ, 0 < t ∧ t < n ∧ (∀ index : Fin _, index.val < t ↔ (v index).val < t) from
    ⟨t,h0,htu.trans hun,ht⟩)
  change 0 < q ∧ q < n ∧ (∀ index : Fin _, index.val < q ↔ (v index).val < q) at hq
  have hqt : q ≤ t := Nat.find_min' _ ⟨h0,htu.trans hun,ht⟩
  have hqu := lt_of_le_of_lt hqt htu
  refine ⟨⟨q,hq.2.1⟩, hq.1, by change q + 1 < n; omega, hq.2.2,
    fixes_start_middle ha hq.1 hqu hun hq.2.2 hu, ?_⟩
  intro a ha hca
  by_contra! hb
  exact (Nat.find_min (H := (show ∃ t : ℕ, 0 < t ∧ t < n ∧ (∀ index : Fin _, index.val < t ↔ (v index).val < t) from
    ⟨t,h0,htu.trans hun,ht⟩)) hb) ⟨ha,by omega,hca⟩

/-- Inserting a singleton at the first cut bijects the decomposable avoiders
with the avoiders having at least three direct-sum components.
This is the map `g` of Linusson and Verkama, arXiv:2408.15075v2, §3. -/
theorem decomposable_card (n k : ℕ) :
    (({w : Equiv.Perm (Fin n) |
      (Avoids1324 w ∧ inversions w = k) ∧ ∃ t : ℕ,
        0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t})).ncard = (({w : Equiv.Perm (Fin (n + 1)) |
      (Avoids1324 w ∧ inversions w = k) ∧ ∃ t u : ℕ,
        0 < t ∧ t < u ∧ u < n + 1 ∧
        (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
        (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u)})).ncard := by
  classical
  let decomposable := ({w : Equiv.Perm (Fin n) |
      (Avoids1324 w ∧ inversions w = k) ∧ ∃ t : ℕ,
        0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t})
  let atLeastThree := ({w : Equiv.Perm (Fin (n + 1)) |
      (Avoids1324 w ∧ inversions w = k) ∧ ∃ t u : ℕ,
        0 < t ∧ t < u ∧ u < n + 1 ∧
        (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
        (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u)})
  have least (w : Equiv.Perm (Fin n)) (h : (∃ t : ℕ, 0 < t ∧ t < n ∧ (∀ index : Fin _, index.val < t ↔ (w index).val < t))) :
      ∃ p : Fin (n + 1), 0 < p.val ∧ p.val < n ∧ (∀ index : Fin _, index.val < p.val ↔ (w index).val < p.val)
        ∧ ∀ t : ℕ, 0 < t → (∀ index : Fin _, index.val < t ↔ (w index).val < t) → p.val ≤ t := by
    let q := Nat.find h
    have hq := Nat.find_spec h
    refine ⟨⟨q, by have := hq.2.1; omega⟩, hq.1,hq.2.1,hq.2.2,?_⟩
    intro t ht hc
    change q ≤ t
    by_contra! hlt
    exact Nat.find_min h hlt ⟨ht,by have := hq.2.1; omega,hc⟩
  let pin (w : decomposable) : Fin (n + 1) := Classical.choose (least w.val w.property.2)
  have prop (w : decomposable) :
      0 < (pin w).val ∧ (pin w).val < n ∧ (∀ index : Fin _, index.val < (pin w).val ↔ (w.val index).val < (pin w).val)
        ∧ ∀ t : ℕ, 0 < t → (∀ index : Fin _, index.val < t ↔ (w.val index).val < t) → (pin w).val ≤ t :=
    Classical.choose_spec (least w.val w.property.2)
  have remains_least {w : Equiv.Perm (Fin n)} {p : Fin (n + 1)}
      (hleast : ∀ t : ℕ, 0 < t → (∀ index : Fin _, index.val < t ↔ (w index).val < t) → p.val ≤ t) :
      ∀ t : ℕ, 0 < t → (∀ index : Fin _, index.val < t ↔ ((Equiv.Perm.viaFintypeEmbedding w (Fin.succAboveOrderEmb p).toEmbedding) index).val < t) → p.val ≤ t := by
    intro t ht hcut
    by_contra! htp
    exact (not_le_of_gt htp) (hleast t ht ((ins_cut_le htp.le).1 hcut))
  have maps (w : decomposable) : (Equiv.Perm.viaFintypeEmbedding w.val (Fin.succAboveOrderEmb (pin w)).toEmbedding) ∈ atLeastThree := by
    obtain ⟨ha,hk⟩ := w.property.1
    let p := pin w
    obtain ⟨hp0,hpn,hpc,_⟩ := prop w
    refine ⟨⟨(ins_avoid hp0 hpn hpc).2 ha, (ins_inv hpc).symm.trans hk⟩,
      p.val, p.val+1, hp0, by omega, by
        change (pin w).val + 1 < n + 1
        omega, ?_, ?_⟩
    · exact (ins_cut_le le_rfl).2 hpc
    · exact (ins_cut_gt le_rfl).2 hpc
  let f (w : decomposable) : atLeastThree := ⟨(Equiv.Perm.viaFintypeEmbedding w.val (Fin.succAboveOrderEmb (pin w)).toEmbedding), maps w⟩
  apply Set.ncard_congr' (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro x y h
    let p := pin x
    let q := pin y
    have he : (Equiv.Perm.viaFintypeEmbedding x.val (Fin.succAboveOrderEmb p).toEmbedding) = (Equiv.Perm.viaFintypeEmbedding y.val (Fin.succAboveOrderEmb q).toEmbedding) := congrArg Subtype.val h
    obtain ⟨hp0,_,hpc,hpl⟩ := prop x
    obtain ⟨hq0,_,hqc,hql⟩ := prop y
    have hp' := (ins_cut_le le_rfl).2 (show (∀ index : Fin _, index.val < p.val ↔ (x.val index).val < p.val) from hpc)
    have hq' := (ins_cut_le le_rfl).2 (show (∀ index : Fin _, index.val < q.val ↔ (y.val index).val < q.val) from hqc)
    rw [he] at hp'
    rw [← he] at hq'
    have hpq : p = q := Fin.ext (le_antisymm
      (remains_least hpl _ hq0 hq') (remains_least hql _ hp0 hp'))
    rw [← hpq] at he
    exact Subtype.ext (ins_injective p he)
  · intro v
    obtain ⟨p,hp0,hpn,hpc,hpf,hpl⟩ := first_middle v.property.1.1 v.property.2
    obtain ⟨w,hw⟩ := exists_ins hpf
    have hc : (∀ index : Fin _, index.val < p.val ↔ (w index).val < p.val) := by
      apply (ins_cut_le le_rfl).1
      rwa [hw]
    have hn : p.val < n := by omega
    have hmem : w ∈ decomposable := by
      exact ⟨⟨(ins_avoid hp0 hn hc).1 (hw ▸ v.property.1.1),
        (ins_inv hc).trans (hw ▸ v.property.1.2)⟩,p.val,hp0,hn,hc⟩
    let x : decomposable := ⟨w,hmem⟩
    refine ⟨x, Subtype.ext ?_⟩
    let q := pin x
    obtain ⟨hq0,_,hqc,hql⟩ := prop x
    have hqp : q.val ≤ p.val := hql _ hp0 hc
    have hqc' := (ins_cut_le hqp).2 hqc
    have hpq : p = q := Fin.ext (le_antisymm (hpl _ hq0 (hw ▸ hqc')) hqp)
    change (Equiv.Perm.viaFintypeEmbedding w (Fin.succAboveOrderEmb q).toEmbedding) = v.val
    rwa [← hpq]

/-- The residual comparison through the published monotonicity range,
Meng, arXiv:2609.06717v2. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → k ≤ 2 * n + 6 →
    (({w : Equiv.Perm (Fin n) | Avoids1324 w ∧ inversions w = k ∧
        ¬ ∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t})).ncard ≤
      ({w : Equiv.Perm (Fin (n + 1)) | Avoids1324 w ∧ inversions w = k ∧
        ¬ ∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧
          (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
          (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u)}).ncard

/-- The residual comparison above the published range. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 2 * n + 6 < k →
    (({w : Equiv.Perm (Fin n) | Avoids1324 w ∧ inversions w = k ∧
        ¬ ∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t})).ncard ≤
      ({w : Equiv.Perm (Fin (n + 1)) | Avoids1324 w ∧ inversions w = k ∧
        ¬ ∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧
          (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
          (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u)}).ncard

/-- The full comparison is equivalent to comparing indecomposable sources with
targets having at most two direct-sum components. -/
theorem residual_iff (n k : ℕ) :
    avoidanceCount n k ≤ avoidanceCount (n + 1) k ↔
    (({w : Equiv.Perm (Fin n) | Avoids1324 w ∧ inversions w = k ∧
      ¬ ∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t})).ncard ≤
    ({w : Equiv.Perm (Fin (n + 1)) | Avoids1324 w ∧ inversions w = k ∧
      ¬ ∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧
        (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
        (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u)}).ncard := by
  have card_eq (n k : ℕ) :
      ({w : Equiv.Perm (Fin n) | Avoids1324 w ∧ inversions w = k}).ncard =
        avoidanceCount n k := by
    classical
    unfold avoidanceCount
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp
  let source := {w : Equiv.Perm (Fin n) | Avoids1324 w ∧ inversions w = k}
  let target := {w : Equiv.Perm (Fin (n + 1)) | Avoids1324 w ∧ inversions w = k}
  let decomposable := ({w : Equiv.Perm (Fin n) |
      (Avoids1324 w ∧ inversions w = k) ∧ ∃ t : ℕ,
        0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t})
  let atLeastThree := ({w : Equiv.Perm (Fin (n + 1)) |
      (Avoids1324 w ∧ inversions w = k) ∧ ∃ t u : ℕ,
        0 < t ∧ t < u ∧ u < n + 1 ∧
        (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
        (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u)})
  have h₁ := Set.ncard_sdiff_add_ncard_of_subset (s := decomposable) (t := source)
    (fun _ h => h.1)
  have h₂ := Set.ncard_sdiff_add_ncard_of_subset (s := atLeastThree) (t := target)
    (fun _ h => h.1)
  change _ + _ = ({w : Equiv.Perm (Fin n) | Avoids1324 w ∧ inversions w = k}).ncard at h₁
  change _ + _ = ({w : Equiv.Perm (Fin (n + 1)) | Avoids1324 w ∧ inversions w = k}).ncard at h₂
  rw [card_eq] at h₁ h₂
  have leftEq : source \ decomposable =
      {w : Equiv.Perm (Fin n) | Avoids1324 w ∧ inversions w = k ∧
        ¬ ∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t} := by
    ext w
    simp only [source, decomposable, Set.mem_sdiff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨avoid, inv⟩, h⟩
      exact ⟨avoid, inv, fun cuts => h ⟨⟨avoid, inv⟩, cuts⟩⟩
    · rintro ⟨avoid, inv, h⟩
      exact ⟨⟨avoid, inv⟩, fun cuts => h cuts.2⟩
  have rightEq : target \ atLeastThree =
      {w : Equiv.Perm (Fin (n + 1)) | Avoids1324 w ∧ inversions w = k ∧
        ¬ ∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧
          (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
          (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u)} := by
    ext w
    simp only [target, atLeastThree, Set.mem_sdiff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨avoid, inv⟩, h⟩
      exact ⟨avoid, inv, fun cuts => h ⟨⟨avoid, inv⟩, cuts⟩⟩
    · rintro ⟨avoid, inv, h⟩
      exact ⟨⟨avoid, inv⟩, fun cuts => h cuts.2⟩
  rw [← leftEq, ← rightEq]
  have h : decomposable.ncard = atLeastThree.ncard := decomposable_card n k
  omega

/-- Cancel the decomposable sources and the matched targets in both inversion ranges. -/
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_06717.main := by
  intro low high n k hn
  apply (residual_iff n k).2
  by_cases hk : k ≤ 2 * n + 6
  · exact low n k hn hk
  · exact high n k hn (lt_of_not_ge hk)

/-- The original conjecture implies both residual comparisons. -/
theorem residual_conditions (h : type_of% @OMA.S_arxiv_2609_06717.main) : H1 ∧ H2 := by
  constructor <;> intro n k hn _ <;> exact (residual_iff n k).1 (h n k hn)

end OMA.R_arxiv_2609_06717_R1
