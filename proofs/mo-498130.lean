import OMAStatements.S_mo_498130
import Mathlib

open OMA.S_mo_498130

private lemma scoreSum {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ) (s : Finset I) :
    score w s = 2*∑ i ∈ s, w i - ∑ i, w i := by
  calc
    score w s = ∑ i, ((if i ∈ s then 2*w i else 0)-w i) := by
      apply Finset.sum_congr rfl
      intro i _; by_cases h : i ∈ s <;> simp [h] <;> ring
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_filter]; simp [Finset.mul_sum]

private lemma inserted {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ) (s : Finset I)
    {i : I} (hi : i ∉ s) : score w (insert i s) = score w s+2*w i := by
  rw [scoreSum,scoreSum,Finset.sum_insert hi]; ring

private lemma lower {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ) (s : Finset I) :
    margin w ≤ |score w s| := Finset.inf'_le _ (Finset.mem_univ s)

private lemma pivot {I : Type*} [Fintype I] [DecidableEq I] {w : I → ℝ}
    (hw : admissible w) (i : I) : margin w ≤ w i := by
  obtain ⟨s,hi,hneg,hpos⟩ := hw.2.2.2 i
  have h1 := lower w s
  have h2 := lower w (insert i s)
  rw [abs_of_neg hneg] at h1
  rw [abs_of_pos hpos, inserted w s hi] at h2
  linarith

private lemma balance {I : Type*} [DecidableEq I] (u : I → ℝ) {r : ℝ} (hr : 0 < r)
    (s : Finset I) (hs : ∀ i ∈ s, |u i| < r) :
    ∃ f : I → Bool, |∑ i ∈ s, if f i then u i else -u i| < r := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => false, by simpa using hr⟩
  | @insert i s hi ih =>
    obtain ⟨f,hf⟩ := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
    let M := ∑ j ∈ s, if f j then u j else -u j
    have hm : -r < M ∧ M < r := abs_lt.mp hf
    have hu := abs_lt.mp (hs i (Finset.mem_insert_self i s))
    obtain ⟨b,hb⟩ : ∃ b : Bool, |(if b then u i else -u i)+M| < r := by
      by_cases hM : 0 ≤ M <;> by_cases hI : 0 ≤ u i <;>
        first | exact ⟨true, abs_lt.mpr ⟨by simp; linarith, by simp; linarith⟩⟩
              | exact ⟨false, abs_lt.mpr ⟨by simp; linarith, by simp; linarith⟩⟩
    refine ⟨Function.update f i b, ?_⟩
    rw [Finset.sum_insert hi, Function.update_self]
    have eq : (∑ j ∈ s, if Function.update f i b j then u j else -u j) = M := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
    rwa [eq]

private lemma heavy {k : ℕ} {w : Coord k → ℝ} (hw : admissible w) :
    ∃ j, 2*margin w ≤ w j := by
  by_contra! hh
  let u (i : Fin (k+2)) := w (i,true)-w (i,false)
  have hu (i : Fin (k+2)) : |u i| < margin w := by
    apply abs_lt.mpr
    dsimp [u]
    constructor <;> linarith [pivot hw (i,true), pivot hw (i,false), hh (i,true), hh (i,false)]
  obtain ⟨f,hf⟩ := balance u hw.2.2.1 Finset.univ (fun i _ => hu i)
  let s := Finset.univ.filter (fun z : Coord k => z.2 = f z.1)
  have he : score w s = ∑ i, if f i then u i else -u i := by
    unfold score
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _; cases h : f i <;> simp [s, u, h, Fintype.sum_bool] <;> ring
  exact (not_lt_of_ge (lower w s)) (he ▸ hf)

private lemma profileSq {I : Type*} [DecidableEq I] [Fintype I] (j : I) (r : ℝ) :
    ∑ i, (profile j r i)^2 = (Fintype.card I+3 : ℝ)*r^2 := by
  have eq (i : I) : (profile j r i)^2 = r^2 + if i=j then 3*r^2 else 0 := by
    by_cases h : i=j <;> simp [profile,h] <;> ring
  simp [eq,Finset.sum_add_distrib]; ring

private lemma profileScore {I : Type*} [DecidableEq I] [Fintype I] (j : I) (r : ℝ) (s : Finset I) :
    score (profile j r) s = (2*(s.card:ℝ)-Fintype.card I+(if j∈s then 1 else -1))*r := by
  have eq (i : I) : profile j r i = r + if i=j then r else 0 := by
    by_cases h : i=j <;> simp [profile,h] <;> ring
  rw [scoreSum]; by_cases h : j∈s <;> simp [eq,Finset.sum_add_distrib,h] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_498130.main := by
  intro k
  let r := optimum k
  have card : Fintype.card (Coord k) = 2*(k+2) := by simp [Coord, mul_comm]
  have hc : (0:ℝ) < Fintype.card (Coord k) := by exact_mod_cast Fintype.card_pos
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hc (by positivity))
  have hrsq : (Fintype.card (Coord k)+3 : ℝ)*r^2 = Fintype.card (Coord k) := by
    dsimp [r,optimum]; rw [Real.sq_sqrt (by positivity)]; field_simp
  have profiles (j : Coord k) : admissible (profile j r) ∧ margin (profile j r) = r := by
    have unitScore (s : Finset (Coord k)) : r ≤ |score (profile j r) s| := by
      rw [profileScore, abs_mul, abs_of_pos hr, card]
      apply le_mul_of_one_le_left hr.le
      by_cases hj : j∈s
      · rw [if_pos hj]; exact_mod_cast (show (1:ℤ) ≤ |2*(s.card:ℤ)-2*((k:ℤ)+2)+1| by rw [abs_eq_max_neg, le_max_iff]; omega)
      · rw [if_neg hj]; exact_mod_cast (show (1:ℤ) ≤ |2*(s.card:ℤ)-2*((k:ℤ)+2)+(-1)| by rw [abs_eq_max_neg, le_max_iff]; omega)
    have chooseSet (i : Coord k) : ∃ s : Finset (Coord k), i∈s ∧ score (profile j r) s = r := by
      have hcard : ({i,j} : Finset (Coord k)).card ≤ k+2 :=
        (Finset.card_insert_le ..).trans (by simp)
      obtain ⟨s,hs,_,hsz⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ {i,j})
        hcard (by rw [Finset.card_univ,card]; omega)
      refine ⟨s, hs (by simp), ?_⟩
      rw [profileScore, if_pos (hs (by simp)), hsz, card]; push_cast; ring
    have hm : margin (profile j r) = r := by
      obtain ⟨s,_,he⟩ := chooseSet j
      exact le_antisymm (by simpa [he,abs_of_pos hr] using lower (profile j r) s)
        ((Finset.le_inf'_iff ..).mpr (fun s _ => unitScore s))
    refine ⟨⟨fun i => by unfold profile; split <;> positivity, (profileSq j r).trans hrsq,
      (by rw [hm]; exact hr), ?_⟩,hm⟩
    intro i
    obtain ⟨s,hi,he⟩ := chooseSet i
    have hwi : r ≤ profile j r i := by unfold profile; split <;> linarith
    have ins := inserted (profile j r) (s.erase i) (Finset.notMem_erase i s)
    rw [Finset.insert_erase hi,he] at ins
    exact ⟨s.erase i,Finset.notMem_erase i s,by linarith, by rwa [Finset.insert_erase hi,he]⟩
  refine ⟨profiles, ?_⟩
  intro w hw
  obtain ⟨j,hj⟩ := heavy hw
  have hμ := hw.2.2.1
  have hb (i : Coord k) : profile j (margin w) i ≤ w i := by
    by_cases h : i=j <;> simp [profile,h,pivot hw,hj]
  have hp (i : Coord k) : 0 ≤ profile j (margin w) i := by unfold profile; split <;> positivity
  have hs (i : Coord k) : (profile j (margin w) i)^2 ≤ (w i)^2 := (sq_le_sq₀ (hp i) (hw.1 i)).2 (hb i)
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)
  rw [profileSq,hw.2.1] at htotal
  have hle : margin w ≤ r := by
    apply le_of_sq_le_sq _ hr.le
    exact (le_of_mul_le_mul_left (htotal.trans_eq hrsq.symm) (by positivity))
  refine ⟨hle,⟨?_,?_⟩⟩
  · intro eq
    have he : (∑ i, (profile j (margin w) i)^2) = ∑ i, (w i)^2 := by rw [profileSq,eq,hw.2.1,hrsq]
    have hall := (Finset.sum_eq_sum_iff_of_le (fun i _ => hs i)).mp he
    refine ⟨j,funext fun i => ?_⟩
    have hsq := hall i (Finset.mem_univ i)
    have hh := (sq_le_sq₀ (hw.1 i) (hp i)).1 hsq.ge
    exact (le_antisymm hh (hb i)) ▸ (by rw [eq])
  · rintro ⟨i,rfl⟩; exact (profiles i).2
