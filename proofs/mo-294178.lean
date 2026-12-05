import OMAStatements.S_mo_294178

open Filter Finset
open scoped Topology

open OMA.S_mo_294178

private theorem get_pack {w i : ℕ} (hi : i < w) (f : Fin w → Bool) :
    (pack w f).getLsbD i = f ⟨i,hi⟩ := by
  simp only [pack, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, hi, dif_pos, Option.getD_some]

private theorem mask_agrees {m n w k i : ℕ} (M : Fin m → Fin n → Bool)
    (Q : List (Fin n × Bool)) (hi : i < w) :
    (queryMask M w k Q).getLsbD i = true ↔
      ∃ hk : k*w+i < m, agrees M Q ⟨k*w+i,hk⟩ := by
  induction Q with
  | nil => simp [queryMask, validMask, get_pack hi, agrees]
  | cons p ps ih =>
    simp only [queryMask, List.foldr_cons, BitVec.getLsbD_and, Bool.and_eq_true]
    change ((columnMask M w p.1 p.2 k).getLsbD i = true ∧
      (queryMask M w k ps).getLsbD i = true) ↔ _
    rw [ih]
    simp only [columnMask, get_pack hi, agrees, List.mem_cons, forall_eq_or_imp]
    by_cases h : k*w+i < m <;> simp [h]

private theorem nonzero_bit {w : ℕ} (x : BitVec w) (hx : x ≠ 0) :
    ∃ i < w, x.getLsbD i = true := by
  by_contra! h
  apply hx
  apply (BitVec.eq_of_getLsbD_eq_iff).mpr
  intro i hi
  rw [show (0 : BitVec w) = 0#w from rfl, BitVec.getLsbD_zero]
  exact Bool.eq_false_of_not_eq_true (h i hi)

private theorem firstLive_spec {w : ℕ} (bits : ℕ → BitVec w) (ks : List ℕ) :
    (firstLive bits ks = none ↔ ∀ k ∈ ks, bits k = 0) ∧
    (∀ k word, firstLive bits ks = some (k, word) → k ∈ ks ∧ word = bits k ∧ word ≠ 0) := by
  induction ks with
  | nil => simp [firstLive]
  | cons k ks ih =>
    by_cases h : bits k = 0
    · simp only [firstLive, h, if_true]
      refine ⟨?_, ?_⟩
      · rw [ih.1]
        simp [h]
      · intro j word hj
        have hJ := ih.2 j word hj
        exact ⟨List.mem_cons_of_mem k hJ.1, hJ.2⟩
    · simp only [firstLive, h, if_false]
      refine ⟨?_, ?_⟩
      · constructor
        · intro hx
          cases hx
        · intro hx
          exact (h (hx k (by simp))).elim
      · intro j word hj
        obtain ⟨rfl,rfl⟩ := Option.some.inj hj |> Prod.mk.inj
        exact ⟨by simp, rfl, h⟩

private theorem row_sound {m n w : ℕ} (M : Fin m → Fin n → Bool) (Q : List (Fin n × Bool))
    (r : ℕ) (hr : findRow M w Q = some r) : ∃ h : r < m, agrees M Q ⟨r,h⟩ := by
  unfold findRow at hr
  let bits := fun k ↦ queryMask M w k Q
  let ks := List.range (blockCount m w)
  change (firstLive bits ks).bind _ = some r at hr
  cases h₁ : firstLive bits ks with
  | none => simp [h₁] at hr
  | some p =>
    obtain ⟨k,word⟩ := p
    have H := (firstLive_spec bits ks).2 k word h₁
    cases h₂ : (List.range w).find? word.getLsbD with
    | none => simp [h₁,h₂] at hr
    | some i =>
      have hi := List.mem_range.mp (List.mem_of_find?_eq_some h₂)
      have hs := List.find?_some h₂
      simp only [h₁,h₂, Option.bind_some, Option.map_some, Option.some.injEq] at hr
      subst r
      rw [H.2.1] at hs
      exact (mask_agrees M Q hi).mp hs

private theorem row_complete {m n w : ℕ} (M : Fin m → Fin n → Bool) (Q : List (Fin n × Bool))
    (hw : 0 < w) (r : Fin m) (hr : agrees M Q r) :
    (findRow M w Q).isSome = true := by
  have hb : r.val/w < blockCount m w := by
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  have hi : r.val%w < w := Nat.mod_lt _ hw
  have he : r.val/w*w + r.val%w = r.val := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  have hbit := (mask_agrees (k := r.val/w) M Q hi).mpr
    ⟨by rw [he]; exact r.isLt, by simpa [he] using hr⟩
  have hn : queryMask M w (r.val/w) Q ≠ 0 := by
    intro heq
    simp [heq] at hbit
  unfold findRow
  let bits := fun k ↦ queryMask M w k Q
  let ks := List.range (blockCount m w)
  change ((firstLive bits ks).bind _).isSome = true
  cases h₁ : firstLive bits ks with
  | none => exact (hn ((firstLive_spec bits ks).1.mp h₁ _ (List.mem_range.mpr hb))).elim
  | some p =>
    obtain ⟨k,word⟩ := p
    have hne := ((firstLive_spec bits ks).2 k word h₁).2.2
    obtain ⟨i,hi,hb⟩ := nonzero_bit _ hne
    cases h₂ : (List.range w).find? word.getLsbD with
    | none =>
      have H := List.find?_eq_none.mp h₂ i (List.mem_range.mpr hi)
      simp [hb] at H
    | some j => simp [h₂]

private theorem work_bound {m w s : ℕ} (hw : 0 < w) (hm : w ≤ m) (hs : 0 < s) :
    2 * blockCount m w * w ≤ 4*m ∧
    (wordWork m w s : ℝ) / ((m : ℝ) * s) ≤ 4/(w:ℝ) + 5/(m:ℝ) + 1/(s:ℝ) := by
  have hBlocks : blockCount m w * w ≤ m + w := by
    have H := Nat.mod_add_div (m-1) w
    unfold blockCount
    rw [Nat.add_mul, one_mul, Nat.mul_comm ((m-1)/w)]
    omega
  constructor
  · nlinarith
  · have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
    have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
    have hBD : (blockCount m w : ℝ) ≤ (m : ℝ)/w+1 := by
      have hR : (blockCount m w : ℝ) * (w : ℝ) ≤ (m : ℝ) + w := by exact_mod_cast hBlocks
      have hD := (le_div_iff₀ hw').2 hR
      simpa [add_div, div_self hw'.ne'] using hD
    have hTerm : ((2*s+2 : ℕ) : ℝ) * blockCount m w ≤
        (4 * (s:ℝ)) * ((m:ℝ)/w + 1) := by
      apply mul_le_mul ?_ hBD (by positivity) (by positivity)
      push_cast
      have hh : (1:ℝ) ≤ (s:ℝ) := by exact_mod_cast hs
      linarith
    have hwm : (w:ℝ) ≤ m := by exact_mod_cast hm
    apply (div_le_iff₀ (mul_pos hm' hs')).mpr
    simp only [wordWork, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hTerm ⊢
    calc
      (s:ℝ) + (2*s+2)*blockCount m w + w ≤ s + 4*(s:ℝ)*(m/w+1) + m := by linarith
      _ = _ := by field_simp [hw'.ne', hm'.ne', hs'.ne']; ring

private theorem width_limit (m n : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop) :
    Tendsto (fun k ↦ chosenWidth (m k) (n k)) atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [hm.eventually (eventually_ge_atTop N), hn.eventually (eventually_ge_atTop (2^N))] with k hk hx
  apply le_min hk
  have hn0 : n k ≠ 0 := Nat.ne_of_gt ((Nat.pow_pos (by decide : 0 < 2)) |>.trans_le hx)
  exact (Nat.le_log2 hn0 |>.2 hx).trans (by omega)

private theorem word_rate (m n s : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hn : Tendsto n atTop atTop) (hs : Tendsto s atTop atTop) :
    Tendsto (fun k ↦ (wordWork (m k) (chosenWidth (m k) (n k)) (s k) : ℝ) /
      ((m k : ℝ) * (s k : ℝ))) atTop (𝓝 0) := by
  have hW := width_limit m n hm hn
  have invlimit (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) :
      Tendsto (fun k ↦ (f k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hf)
  apply squeeze_zero' (g := fun k ↦ 4/(chosenWidth (m k) (n k) : ℝ) +
    5/(m k : ℝ) + 1/(s k : ℝ))
  · exact Filter.Eventually.of_forall (fun _ ↦ by positivity)
  · filter_upwards [hW.eventually (eventually_gt_atTop 0), hs.eventually (eventually_gt_atTop 0)]
      with k hkw hks
    exact (work_bound hkw (min_le_left _ _) hks).2
  · simpa only [div_eq_mul_inv, mul_zero, zero_add] using
      (((invlimit _ hW).const_mul 4).add ((invlimit _ hm).const_mul 5)).add
        ((invlimit _ hs).const_mul 1)

private theorem input_stability {s n : ℕ} (Q Q' : Fin s → Fin n × Bool) (j : Fin s)
    (H : ∀ i, i ≠ j → Q i = Q' i) (T : ProbeTree s n) :
    j ∉ inspected Q T → result Q T = result Q' T := by
  induction T with
  | answer b => simp [result]
  | read i k ih =>
    simp only [inspected, mem_insert, not_or, result]
    rintro ⟨h₁,h₂⟩
    rw [← H i (Ne.symm h₁)]
    exact ih _ h₂

private theorem sparse_probe_lower {n s : ℕ} (c : Fin n) (T : ProbeTree s n)
    (h : ∀ (Q : Fin s → Fin n × Bool) (r : Bool), Function.Injective (fun j ↦ (Q j).1) →
        (∀ j, (Q j).2 = sparseRow c r (Q j).1) →
        (∀ j, (Q j).2 = sparseRow c (result Q T) (Q j).1))
    (Q : Fin s → Fin n × Bool) (hi : Function.Injective (fun j ↦ (Q j).1))
    (h0 : ∀ j, (Q j).1 ≠ c ∧ (Q j).2 = false) :
    (inspected Q T).card = s := by
  classical
  have he : inspected Q T = univ := by
    apply eq_univ_of_forall
    intro j
    by_contra hj
    let r := !(result Q T)
    let Q' := Function.update Q j (c,r)
    have hsame (i : Fin s) (hin : i ≠ j) : Q i = Q' i := by
      simp [Q', Function.update_of_ne hin]
    have hres := input_stability Q Q' j hsame T hj
    have hij : Function.Injective (fun i ↦ (Q' i).1) := by
      intro i k heq
      by_cases hi' : i=j <;> by_cases hk' : k=j
      · exact hi'.trans hk'.symm
      · subst i; exact ((h0 k).1 (by simpa [Q', Function.update_of_ne hk'] using heq.symm)).elim
      · subst k; exact ((h0 i).1 (by simpa [Q', Function.update_of_ne hi'] using heq)).elim
      · exact hi (by simpa [← hsame i hi', ← hsame k hk'] using heq)
    have hv (i : Fin s) : (Q' i).2 = sparseRow c r (Q' i).1 := by
      by_cases he : i=j
      · subst i; simp [Q', sparseRow]
      · simp [← hsame i he, sparseRow, (h0 i).1, (h0 i).2]
    have hbad := h Q' r hij hv j
    rw [← hres] at hbad
    simp [Q', sparseRow, r] at hbad
  rw [he, card_univ, Fintype.card_fin]

theorem OMA.solution : type_of% @OMA.S_mo_294178.main := by
  refine ⟨?_, fun m w s ↦ work_bound, word_rate, ?_, ?_⟩
  · intro m n M w Q hw
    refine ⟨row_sound M Q, ?_⟩
    constructor
    · intro h
      cases h' : findRow M w Q with
      | none => simp [h'] at h
      | some r =>
        obtain ⟨hr, hM⟩ := row_sound M Q r h'
        exact ⟨⟨r,hr⟩, hM⟩
    · rintro ⟨r,hr⟩
      exact row_complete M Q hw r hr
  · intro n s c T h Q hi h0
    exact sparse_probe_lower c T h Q hi h0
  · intro n s c hs
    have hn : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt c.isLt)
    refine ⟨by simp, ?_⟩
    have hn1 : n-1+1=n := by omega
    have h := Nat.choose_mul_succ_eq (n-1) s
    rw [hn1] at h
    have hh : ((n-1).choose s : ℝ) * n = (n.choose s : ℝ) * ((n:ℝ)-s) := by
      exact_mod_cast h
    apply (div_eq_div_iff (by exact_mod_cast (Nat.choose_pos hs).ne') (by exact_mod_cast hn)).mpr
    simpa [mul_comm] using hh
