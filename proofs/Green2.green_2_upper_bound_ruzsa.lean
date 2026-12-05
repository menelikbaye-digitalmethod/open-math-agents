import FormalConjectures.GreensOpenProblems.«2»

/-! Ruzsa's dyadic lattice construction for Green's Open Problem 2. -/

open Filter Finset Real

namespace OMA.G2

private lemma initial_segment {α : Type*} [DecidableEq α] (s : Finset α)
    (score : α → ℕ) (n : ℕ) (hn : n ≤ s.card) :
    ∃ t ⊆ s, t.card = n ∧ ∀ {x y}, x ∈ t → y ∈ s → score y < score x → y ∈ t := by
  induction hk : s.card - n generalizing s with
  | zero => exact ⟨s, Subset.rfl, by omega, fun _ hy _ => hy⟩
  | succ k ih =>
    obtain ⟨w, hw, hmax⟩ := exists_max_image s score (card_pos.1 (by omega))
    have hc : (s.erase w).card = s.card - 1 := card_erase_of_mem hw
    obtain ⟨t, ht, hcard, hdown⟩ := ih (s.erase w) (by omega) (by omega)
    refine ⟨t, ht.trans (erase_subset _ _), hcard, fun hx hy hxy =>
      hdown hx (mem_erase.2 ⟨?_, hy⟩) hxy⟩
    rintro rfl; exact not_lt_of_ge (hmax _ (erase_subset _ _ (ht hx))) hxy

private def digitsVal {d : ℕ} (b : ℕ) (x : Fin d → ℕ) : ℕ := ∑ j, x j * b ^ j.val

private lemma digitsVal_inj {d b : ℕ} (hb : 1 < b) {x y : Fin d → ℕ}
    (hx : ∀ j, x j < b) (hy : ∀ j, y j < b) (h : digitsVal b x = digitsVal b y) : x = y := by
  induction d with
  | zero => exact Subsingleton.elim _ _
  | succ d ih =>
    have step (z : Fin (d + 1) → ℕ) : digitsVal b z = z 0 + b * digitsVal b (fun j => z j.succ) := by
      simp only [digitsVal, Fin.sum_univ_succ, mul_sum, Fin.val_zero, pow_zero, mul_one,
        Fin.val_succ, pow_succ]
      congr 1; exact sum_congr rfl fun j _ => by ring
    rw [step, step] at h
    have h0 : x 0 = y 0 := by
      simpa [Nat.add_mod, Nat.mod_eq_of_lt (hx 0), Nat.mod_eq_of_lt (hy 0), Nat.mul_mod_right]
        using congrArg (· % b) h
    rw [h0, Nat.add_right_inj] at h
    have ht := ih (fun j => hx j.succ) (fun j => hy j.succ) (Nat.eq_of_mul_eq_mul_left (by omega) h)
    exact funext fun j => Fin.cases h0 (congrFun ht) j

private abbrev Layer (d M R : ℕ) := Fin R × (Fin d → Fin M)
private def weight {d M R : ℕ} (p : Layer d M R) : ℕ := p.1.val + 2 * ∑ j : Fin d, (p.2 j).val ^ 2
private def row {d M R : ℕ} (p : Layer d M R) : Fin (d + 1) → ℕ :=
  Fin.cons (2 ^ p.1.val) fun j => 2 ^ p.1.val * (p.2 j).val
private def base (M R : ℕ) : ℕ := 2 ^ R * (M + 1) + 1
private def code {d M R : ℕ} (p : Layer d M R) : ℤ := digitsVal (base M R) (row p)
private def classOf {d M R : ℕ} (p : Layer d M R) : Fin R × (Fin d → Fin 2) :=
  (p.1, fun j => ⟨(p.2 j).val % 2, Nat.mod_lt _ (by decide)⟩)

private lemma code_inj {d M R : ℕ} : Function.Injective (@code d M R) := fun p q h => by
  have hb : 1 < base M R := by
    have : 0 < 2 ^ R * (M + 1) := by positivity
    unfold base; omega
  have hrb (u : Layer d M R) (j : Fin (d + 1)) : row u j < base M R := by
    have hp : 2 ^ u.1.val ≤ 2 ^ R := Nat.pow_le_pow_right (by decide) u.1.isLt.le
    refine Fin.cases ?_ (fun j => Nat.lt_succ_of_le (Nat.mul_le_mul hp (by have := (u.2 j).isLt; omega))) j
    change 2 ^ u.1.val < 2 ^ R * (M + 1) + 1
    exact Nat.lt_succ_of_le (hp.trans (by simp [Nat.mul_add]))
  have hrs := digitsVal_inj hb (hrb p) (hrb q) (Int.ofNat.inj h)
  have hf : (2 : ℕ) ^ p.1.val = 2 ^ q.1.val := congrFun hrs 0
  refine Prod.ext (Fin.ext ((pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective hf))
    (funext fun j => Fin.ext ?_)
  have hs : 2 ^ p.1.val * (p.2 j).val = 2 ^ q.1.val * (q.2 j).val := congrFun hrs j.succ
  rw [← hf] at hs; exact Nat.eq_of_mul_eq_mul_left (by positivity) hs

private lemma same_class_sum {d M R : ℕ} {p q : Layer d M R} (hpq : p ≠ q)
    (hc : classOf p = classOf q) (hcap : max (weight p) (weight q) < R) :
    ∃ r : Layer d M R, weight r < max (weight p) (weight q) ∧ code r = code p + code q := by
  have hi : p.1 = q.1 := congrArg (fun c : Fin R × (Fin d → Fin 2) => c.1) hc
  let x := fun j : Fin d => (p.2 j).val
  let y := fun j : Fin d => (q.2 j).val
  let z := fun j : Fin d => (x j + y j) / 2
  have hpar (j : Fin d) : x j % 2 = y j % 2 := congrArg (fun c : Fin R × (Fin d → Fin 2) => (c.2 j).val) hc
  have hz (j : Fin d) : 2 * z j = x j + y j := by have := hpar j; dsimp [z]; omega
  have hzm (j : Fin d) : z j < M := by
    have hx : x j < M := (p.2 j).isLt
    have hy : y j < M := (q.2 j).isLt
    have := hz j; omega
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by_contra fun h => by
    push Not at h; exact hpq (Prod.ext hi (funext fun l => Fin.ext (h l)))
  have hsq : 4 ≤ ∑ l : Fin d, ((x l : ℤ) - (y l : ℤ)) ^ 2 := by
    refine le_trans ?_ (single_le_sum (fun l _ => sq_nonneg ((x l : ℤ) - y l)) (mem_univ j))
    have hdif : 2 + x j ≤ y j ∨ 2 + y j ≤ x j := by have := hpar j; omega
    rcases hdif with h | h
    · have : 2 + (x j : ℤ) ≤ y j := by exact_mod_cast h
      nlinarith
    · have : 2 + (y j : ℤ) ≤ x j := by exact_mod_cast h
      nlinarith
  have hid : 4 * (∑ l : Fin d, (z l : ℤ) ^ 2) + (∑ l : Fin d, ((x l : ℤ) - y l) ^ 2) =
      2 * (∑ l : Fin d, (x l : ℤ) ^ 2) + 2 * ∑ l : Fin d, (y l : ℤ) ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    have hcast : 2 * (z l : ℤ) = (x l : ℤ) + y l := by exact_mod_cast hz l
    nlinarith
  have hs : 4 * (∑ l : Fin d, (z l) ^ 2) + 4 ≤ 2 * (∑ l : Fin d, (x l) ^ 2) + 2 * ∑ l : Fin d, (y l) ^ 2 := by
    exact_mod_cast (by omega : 4 * (∑ l : Fin d, (z l : ℤ) ^ 2) + 4 ≤
      2 * (∑ l : Fin d, (x l : ℤ) ^ 2) + 2 * ∑ l : Fin d, (y l : ℤ) ^ 2)
  have hp : weight p = p.1.val + 2 * ∑ l : Fin d, (x l) ^ 2 := rfl
  have hq : weight q = p.1.val + 2 * ∑ l : Fin d, (y l) ^ 2 := by rw [weight, ← hi]
  let r : Layer d M R := (⟨p.1.val + 1, by omega⟩, fun l => ⟨z l, hzm l⟩)
  refine ⟨r, by change p.1.val + 1 + 2 * ∑ l : Fin d, (z l) ^ 2 < _; omega, ?_⟩
  have hrow (l : Fin (d + 1)) : row r l = row p l + row q l := Fin.cases
    (by change (2 : ℕ) ^ (p.1.val + 1) = 2 ^ p.1.val + 2 ^ q.1.val; rw [← hi, pow_succ]; omega)
    (fun l => by change (2 : ℕ) ^ (p.1.val + 1) * z l = 2 ^ p.1.val * x l + 2 ^ q.1.val * y l
                 rw [← hi, pow_succ, mul_assoc, hz, mul_add]) l
  unfold code digitsVal; norm_cast; simp only [hrow, add_mul, sum_add_distrib]

private lemma ruzsa_finite {n d M : ℕ} (hn : n ≤ M ^ d) :
    ∃ A : Finset ℤ, A.card = n ∧ Green2.maxRestrictedSumAvoidingSubsetSize A ≤ (2 * d * M ^ 2 + 1) * 2 ^ d := by
  classical
  let R := 2 * d * M ^ 2 + 1
  let s := (univ : Finset (Layer d M R)).filter fun p => weight p < R
  let zL : (Fin d → Fin M) → Layer d M R := fun x => (⟨0, by dsimp [R]; omega⟩, x)
  have hsn : n ≤ s.card := hn.trans <| by
    have hsub : univ.image zL ⊆ s := fun p hp => by
      obtain ⟨x, -, rfl⟩ := mem_image.1 hp
      refine mem_filter.2 ⟨mem_univ _, Nat.lt_succ_of_le ?_⟩
      change 0 + 2 * ∑ j : Fin d, (x j).val ^ 2 ≤ 2 * d * M ^ 2
      rw [zero_add, mul_assoc]
      exact Nat.mul_le_mul_left 2 ((sum_le_sum fun j _ => Nat.pow_le_pow_left (x j).isLt.le 2).trans (by simp))
    have hz_inj : Function.Injective zL := fun _ _ h => congrArg Prod.snd h
    simpa [card_image_of_injective _ hz_inj, Fintype.card_fun] using card_le_card hsub
  obtain ⟨t, ht, htn, hdown⟩ := initial_segment s weight n hsn
  refine ⟨t.image code, (card_image_of_injective _ code_inj).trans htn, Finset.sup_le fun B hB => ?_⟩
  obtain ⟨hBA, hdis⟩ := mem_filter.1 hB
  have hBA := mem_powerset.1 hBA
  let C := t.filter fun p => code p ∈ B
  have hC : C.image code = B := Finset.ext fun b =>
    ⟨fun hb => let ⟨_, hp, e⟩ := mem_image.1 hb; e ▸ (mem_filter.1 hp).2,
     fun hb => let ⟨p, hp, e⟩ := mem_image.1 (hBA hb); mem_image.2 ⟨p, mem_filter.2 ⟨hp, e ▸ hb⟩, e⟩⟩
  have hclass : Set.InjOn classOf (C : Set (Layer d M R)) := fun p hp q hq heq => by_contra fun hne => by
    obtain ⟨hpt, hpB⟩ := mem_filter.1 (mem_coe.1 hp)
    obtain ⟨hqt, hqB⟩ := mem_filter.1 (mem_coe.1 hq)
    have hcap := max_lt (mem_filter.1 (ht hpt)).2 (mem_filter.1 (ht hqt)).2
    obtain ⟨r, hw, hrs⟩ := same_class_sum hne heq hcap
    have hrs' : r ∈ s := mem_filter.2 ⟨mem_univ _, hw.trans hcap⟩
    have hrt : r ∈ t := (le_total (weight p) (weight q)).elim
      (fun h => hdown hqt hrs' (by rwa [max_eq_right h] at hw))
      (fun h => hdown hpt hrs' (by rwa [max_eq_left h] at hw))
    exact Finset.disjoint_left.1 hdis
      (hrs ▸ mem_image.2 ⟨(code p, code q), mem_offDiag.2 ⟨hpB, hqB, fun h => hne (code_inj h)⟩, rfl⟩)
      (mem_image.2 ⟨r, hrt, rfl⟩)
  rw [← hC, card_image_of_injective _ code_inj]
  simpa [Fintype.card_prod, Fintype.card_fun, R] using
    card_le_card_of_injOn classOf (fun _ _ => mem_univ _) hclass

end OMA.G2

open OMA.G2 in
theorem OMA.solution : type_of% @Green2.green_2_upper_bound_ruzsa := by
  refine ⟨10, by norm_num, ?_⟩
  have hT : Tendsto (fun n : ℕ => √(log (n : ℝ))) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hT.eventually (eventually_ge_atTop (2 : ℝ)), eventually_ge_atTop (2 : ℕ)] with n ht hn
  let t := √(log (n : ℝ))
  change 2 ≤ t at ht
  let d := ⌈t⌉₊
  let M := ⌈exp t⌉₊
  have hd : t ≤ d := Nat.le_ceil _
  have hd' : (d : ℝ) ≤ t + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hM : exp t ≤ M := Nat.le_ceil _
  have hM0 : (0 : ℝ) < M := (exp_pos _).trans_le hM
  have hM1 : (1 : ℝ) ≤ M := (one_le_exp (by linarith)).trans hM
  have hMlo : t ≤ log M := by rw [← log_exp t]; exact (log_le_log_iff (exp_pos _) hM0).2 hM
  have hnM : n ≤ M ^ d := by
    exact_mod_cast (log_le_log_iff (by positivity : (0 : ℝ) < n) (pow_pos hM0 _)).1 <| by
      rw [log_pow, ← sq_sqrt (log_natCast_nonneg n), sq]
      exact mul_le_mul hd hMlo (by linarith) (Nat.cast_nonneg d)
  obtain ⟨A, hA, hbound⟩ := ruzsa_finite hnM
  refine ⟨A, hA, ?_⟩
  rw [hA]
  refine (show (Green2.maxRestrictedSumAvoidingSubsetSize A : ℝ) ≤ (2 * (d : ℝ) * M ^ 2 + 1) * 2 ^ d by
    exact_mod_cast hbound).trans_lt ?_
  have hlog2 : log (2 : ℝ) ≤ 1 := by
    rw [← log_exp 1]; exact (log_le_log_iff (by norm_num) (exp_pos _)).2 (by linarith [add_one_le_exp (1 : ℝ)])
  have hMhi : log (M : ℝ) ≤ t + 1 := by
    have hm : (M : ℝ) ≤ 2 * exp t := by linarith [(Nat.ceil_lt_add_one (exp_pos t).le).le, one_le_exp (by linarith : (0 : ℝ) ≤ t)]
    exact ((log_le_log_iff hM0 (by positivity)).2 hm).trans (by rw [log_mul (by norm_num) (exp_pos _).ne', log_exp]; linarith)
  have hLR : log (2 * (d : ℝ) * M ^ 2 + 1) ≤ 2 * d + 2 * log M := by
    have h := (log_le_log_iff (by positivity) (by positivity)).2 (show 2 * (d : ℝ) * M ^ 2 + 1 ≤ (2 * d + 1) * M ^ 2 by nlinarith)
    rw [log_mul (by positivity) (by positivity), log_pow] at h
    norm_num at h
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 * d + 1 by positivity)]
  refine (log_lt_log_iff (by positivity) (exp_pos _)).1 ?_
  rw [log_mul (by positivity) (by positivity), log_pow, log_exp]
  nlinarith [mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg d)]
