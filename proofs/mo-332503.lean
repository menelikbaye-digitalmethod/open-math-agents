import OMAStatements.S_mo_332503

namespace OMA.S_mo_332503

open Finset
namespace Poly

variable {E : Type*} [DecidableEq E]

private def value (G : Finset E) (a : Finset E × ℚ) : ℚ := if a.1 ⊆ G then a.2 else 0

private def eval (G : Finset E) (p : Poly E) : ℚ := (p.map (value G)).sum

@[simp] private theorem eval_nil (G : Finset E) : eval G [] = 0 := rfl

@[simp] private theorem eval_scalar (G : Finset E) (q : ℚ) : eval G (scalar q) = q := by
  simp [eval, scalar, value]

@[simp] private theorem eval_mono (G s : Finset E) : eval G (mono s) = if s ⊆ G then 1 else 0 := by
  simp [eval, mono, value]

@[simp] private theorem eval_add (G : Finset E) (p q : Poly E) :
    eval G (add p q) = eval G p + eval G q := by simp [eval, add]

@[simp] private theorem eval_scale (G : Finset E) (s : ℚ) (p : Poly E) :
    eval G (scale s p) = s * eval G p := by
  induction p with
  | nil => simp [scale]
  | cons a p ih =>
    change value G (a.1,s*a.2) + eval G (scale s p) = s*(value G a + eval G p)
    rw [ih]
    by_cases h : a.1 ⊆ G <;> simp [value,h,mul_add]

private theorem eval_row (G : Finset E) (a : Finset E × ℚ) (q : Poly E) :
    eval G (q.map fun b => (a.1 ∪ b.1,a.2*b.2)) = value G a * eval G q := by
  induction q with
  | nil => simp
  | cons b q ih =>
    change value G (a.1 ∪ b.1,a.2*b.2) +
      eval G (q.map fun c => (a.1 ∪ c.1,a.2*c.2)) = value G a*(value G b + eval G q)
    rw [ih,mul_add]
    congr 1
    by_cases h : a.1 ⊆ G <;> by_cases j : b.1 ⊆ G <;> simp [value, h, j, union_subset_iff]

@[simp] private theorem eval_mul (G : Finset E) (p q : Poly E) :
    eval G (mul p q) = eval G p * eval G q := by
  induction p with
  | nil => simp [mul]
  | cons a p ih =>
    change eval G (add (q.map fun b => (a.1 ∪ b.1,a.2*b.2)) (mul p q)) =
      (value G a + eval G p) * eval G q
    rw [eval_add,eval_row,ih,add_mul]

@[simp] private theorem eval_oneMinus (G : Finset E) (p : Poly E) :
    eval G (oneMinus p) = 1 - eval G p := by simp [oneMinus,sub_eq_add_neg]

@[simp] private theorem eval_prod {I : Type*} (G : Finset E) (s : Finset I) (f : I → Poly E) :
    eval G (prod s f) = ∏ i ∈ s, eval G (f i) := by
  rw [← Finset.prod_map_toList]
  unfold prod
  induction s.toList with
  | nil => simp
  | cons a l ih => simpa using congrArg (eval G (f a) * ·) ih

@[simp] private theorem eval_sum {I : Type*} (G : Finset E) (s : Finset I) (f : I → Poly E) :
    eval G (sum s f) = ∑ i ∈ s, eval G (f i) := by
  rw [← Finset.sum_map_toList]
  unfold sum
  induction s.toList with
  | nil => simp
  | cons a l ih => simpa using congrArg (eval G (f a) + ·) ih

variable [Fintype E]

private theorem sum_value (a : Finset E × ℚ) :
    (∑ G : Finset E, value G a) = 2^(Fintype.card E) * (a.2 / 2^a.1.card) := by
  classical
  have hset : univ.filter (a.1 ⊆ ·) = Icc a.1 univ := by ext; simp
  have hcard := Finset.card_Icc_finset (Finset.subset_univ a.1)
  have hc : a.1.card ≤ Fintype.card E := Finset.card_le_univ _
  simp only [value, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hset, hcard,
    Finset.card_univ, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2:ℚ)^(Fintype.card E) = 2^(Fintype.card E-a.1.card) * 2^a.1.card := by
    rw [←pow_add,Nat.sub_add_cancel hc]
  rw [hpow]
  field_simp

private theorem sum_eval (p : Poly E) :
    (∑ G : Finset E, eval G p) = 2^(Fintype.card E) * average p := by
  induction p with
  | nil => simp [average]
  | cons a p ih =>
    change (∑ G : Finset E, (value G a + eval G p)) =
      2^(Fintype.card E) * (a.2 / 2^a.1.card + average p)
    rw [Finset.sum_add_distrib, sum_value, ih, mul_add]

end Poly


open _root_.OMA.S_mo_332503.Poly

variable {E : Type*} [DecidableEq E] [Fintype E]

omit [Fintype E] in
private theorem required (K F G : Finset E) : K \ F ⊆ G ↔ K ⊆ G ∪ F := by
  grind

open scoped Classical in
omit [Fintype E] in
private theorem eval_avoid (B : Finset (Finset E)) (F G : Finset E) :
    Poly.eval G (avoidPoly B F) = (if avoids B (G ∪ F) then 1 else 0) := by
  classical
  simp only [avoidPoly, Poly.eval_prod, Poly.eval_oneMinus, Poly.eval_mono, required]
  by_cases h : avoids B (G ∪ F)
  · rw [if_pos h]
    exact Finset.prod_eq_one (fun K hK => by simp [h K hK])
  · rw [if_neg h]
    change ¬∀ K ∈ B, ¬ K ⊆ G ∪ F at h
    push Not at h
    obtain ⟨K,hK,hsub⟩ := h
    exact Finset.prod_eq_zero hK (by simp [hsub])

omit [Fintype E] in
private theorem eval_match (M : Finset (Finset E)) (F G : Finset E) (u : ℚ) :
    Poly.eval G (matchPoly M F u) = u ^ count M (G ∪ F) := by
  classical
  simp only [matchPoly, Poly.eval_prod, Poly.eval_add, Poly.eval_scalar,
    Poly.eval_scale, Poly.eval_mono, required]
  calc
    _ = ∏ K ∈ M, (if K ⊆ G ∪ F then u else 1) := by
      apply Finset.prod_congr rfl
      intro K _
      split <;> simp_all
    _ = _ := by simp [Finset.prod_ite, count]

private theorem mem_legal {B : Finset (Finset E)} {e : E} {G : Finset E} :
    e ∈ legal B G ↔ e ∉ G ∧ avoids B (insert e G) := by
  classical simp [legal]

private theorem eval_addable (B : Finset (Finset E)) (e : E) (G : Finset E) :
    Poly.eval G (addable B e) = if e ∈ legal B G then 1 else 0 := by
  classical
  simp only [addable, Poly.eval_mul, Poly.eval_oneMinus, Poly.eval_mono, eval_avoid,
    Finset.singleton_subset_iff, Finset.union_singleton, mem_legal]
  split_ifs <;> simp_all

omit [Fintype E] in
private theorem eval_inv (p : Poly E) (G : Finset E) {a N : ℕ} (ha : 0 < a)
    (hap : Poly.eval G p = (a:ℚ)) (hN : a ≤ N) :
    Poly.eval G (Poly.invCount p N) = 1 / (a:ℚ) := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [Poly.invCount, Poly.eval_add, Poly.eval_scale, Poly.eval_oneMinus,
      Poly.eval_mul, hap]
    by_cases he : a = N+1
    · subst a
      push_cast
      field_simp
      ring
    · rw [ih (by omega)]
      have ha' : (a:ℚ) ≠ 0 := by exact_mod_cast ha.ne'
      field_simp
      ring

omit [Fintype E] in
private theorem count_old {M : Finset (Finset E)} {e : E} {G : Finset E}
    (he : e ∉ G) : count (M.filter (e ∉ ·)) G = count M G := by
  unfold count
  congr 1
  ext K
  simp only [Finset.mem_filter]
  grind

omit [Fintype E] in
private theorem count_new {M : Finset (Finset E)} {e : E} {G : Finset E}
    (he : e ∉ G) :
    count (M.filter (e ∈ ·)) (insert e G) = count M (insert e G) - count M G := by
  let A := M.filter (· ⊆ G)
  let B := (M.filter (e ∈ ·)).filter (· ⊆ insert e G)
  have h : M.filter (· ⊆ insert e G) = A ∪ B := by
    ext K
    simp only [A,B,Finset.mem_filter,Finset.mem_union]
    grind
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro K hA hB
    have hs := (Finset.mem_filter.mp (show K ∈ M.filter (· ⊆ G) from hA)).2
    have hk := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
    exact he (hs hk)
  have hc := Finset.card_union_of_disjoint hd
  change B.card = (M.filter (· ⊆ insert e G)).card - A.card
  rw [h, hc]; omega

private theorem initial_identity (B M : Finset (Finset E)) (u : ℚ) :
    initialLaw B M u = 2^(Fintype.card E) * initial B M u := by
  classical
  unfold initialLaw initial
  rw [← Poly.sum_eval]
  apply Finset.sum_congr rfl
  intro G _
  rw [Poly.eval_mul, eval_avoid, eval_match]
  by_cases h : avoids B G <;> simp [h]

private theorem pair_identity (B M : Finset (Finset E)) (q : Bool) (u v : ℚ) :
    pairLaw B M q u v = 2^(Fintype.card E) * joint B M q u v := by
  classical
  unfold pairLaw joint
  rw [← Poly.sum_eval]
  apply Finset.sum_congr rfl
  intro G _
  rw [Poly.eval_mul,Poly.eval_sum]
  let L := legal B G
  have hsum : Poly.eval G (Poly.sum univ (addable B)) = (L.card:ℚ) := by
    simp [Poly.eval_sum, eval_addable, L]
  have hrestrict (e : E) (h : e ∉ L) :
      Poly.eval G (Poly.mul (addable B e)
        (Poly.mul (matchPoly (M.filter (e ∉ ·)) ∅ u) (matchPoly (M.filter (e ∈ ·)) {e} v))) = 0 := by
    simp [eval_addable, show e ∉ legal B G from h]
  rw [← Finset.sum_subset (Finset.subset_univ L) (fun e _ h => hrestrict e h), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hmem : e ∈ legal B G := he
  have hnot := (mem_legal.mp hmem).1
  rw [Poly.eval_mul, eval_addable, if_pos hmem, one_mul,Poly.eval_mul, eval_match,
    eval_match, Finset.union_empty,Finset.union_singleton, count_old hnot, count_new hnot]
  congr 1
  cases q with
  | false => simp
  | true =>
    simp only [if_true]
    exact (eval_inv _ G (Finset.card_pos.mpr ⟨e,he⟩) hsum (Finset.card_le_univ L)).symm

private theorem insert_sum (e : E) (g : Finset E → ℕ) :
    (∑ G : Finset E, if e ∉ G then g (insert e G) else 0) =
    ∑ H : Finset E, if e ∈ H then g H else 0 := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_bij' (fun G _ => insert e G) (fun H _ => H.erase e)
  · simp
  · simp
    exact fun a ha => Finset.insert_erase ha
  · intro G hG
    simp_all
  · intro H hH
    simp_all
  · simp

omit [Fintype E] in
private theorem marks (M : Finset (Finset E)) (n : ℕ) (hcard : ∀ K ∈ M, K.card = n)
    (H : Finset E) :
    (∑ e ∈ H, count (M.filter (e ∈ ·)) H) = n * count M H := by
  classical
  calc
    _ = ∑ e ∈ H, ∑ K ∈ M.filter (· ⊆ H), if e ∈ K then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      simp only [count, Finset.sum_boole]
      congr 1
      ext K; simp [and_left_comm,and_comm]
    _ = ∑ K ∈ M.filter (· ⊆ H), ∑ e ∈ H, if e ∈ K then 1 else 0 := Finset.sum_comm
    _ = ∑ _K ∈ M.filter (· ⊆ H), n := by
      apply Finset.sum_congr rfl
      intro K hK
      obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hK
      simp only [Finset.sum_boole]
      have hk : H.filter (· ∈ K) = K := by ext; grind
      rw [hk, hcard K hm]; simp
    _ = _ := by simp [count, Nat.mul_comm]

private theorem marked_identity (B M : Finset (Finset E)) (n : ℕ)
    (hcard : ∀ K ∈ M, K.card = n) :
    (∑ G : Finset E, ∑ e ∈ legal B G, (count M (insert e G) - count M G)) =
    n * ∑ H : Finset E, if (B.filter (· ⊆ H)).Nonempty then 0 else count M H := by
  classical
  let g := fun (e : E) (H : Finset E) =>
    if avoids B H then count (M.filter (e ∈ ·)) H else 0
  calc
    _ = ∑ G : Finset E, ∑ e : E, if e ∉ G then g e (insert e G) else 0 := by
      apply Finset.sum_congr rfl
      intro G _
      rw [← Finset.sum_filter (s := univ) (p := fun e => e ∉ G)]
      calc
        _ = ∑ e ∈ legal B G, g e (insert e G) := by
          apply Finset.sum_congr rfl
          intro e he
          have hm := mem_legal.mp he
          rw [← count_new hm.1]
          simp [g, hm.2]
        _ = _ := by
          apply Finset.sum_subset
          · intro e he
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ e,(mem_legal.mp he).1⟩
          · intro e he hnot
            have hn := (Finset.mem_filter.mp he).2
            have hx : ¬ avoids B (insert e G) := fun h => hnot (mem_legal.mpr ⟨hn,h⟩)
            simp [g,hx]
    _ = ∑ e : E, ∑ H : Finset E, if e ∈ H then g e H else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun e _ => insert_sum e (g e))
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro H _
      rw [← Finset.sum_filter]
      rw [Finset.filter_mem_eq_of_subset (Finset.subset_univ H)]
      by_cases h : avoids B H
      · have hh : ¬(B.filter (· ⊆ H)).Nonempty := by
          rintro ⟨K,hK⟩
          exact h K (Finset.mem_filter.mp hK).1 (Finset.mem_filter.mp hK).2
        simpa [g,h,hh] using marks M n hcard H
      · have hh : (B.filter (· ⊆ H)).Nonempty := by
          unfold avoids at h
          push Not at h
          obtain ⟨K,hK,hS⟩ := h
          exact ⟨K,Finset.mem_filter.mpr ⟨hK,hS⟩⟩
        simp [g,h,hh]

private theorem all_matchings_size (n : ℕ) (K : Finset (Edges n)) (hK : K ∈ matchings n) :
    K.card = n := by
  obtain ⟨π,_,rfl⟩ := Finset.mem_image.mp hK
  rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp

end OMA.S_mo_332503

open OMA.S_mo_332503 in
theorem OMA.solution : type_of% @OMA.S_mo_332503.main := by
  intro n u v q
  dsimp only
  refine ⟨?_, ?_, marked_identity _ _ _ (all_matchings_size n)⟩
  · rw [initial_identity, initial_identity]
    exact mul_div_mul_left _ _ (by positivity)
  · rw [pair_identity, pair_identity]
    exact mul_div_mul_left _ _ (by positivity)
