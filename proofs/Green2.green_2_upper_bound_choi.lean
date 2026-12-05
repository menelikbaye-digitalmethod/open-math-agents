import FormalConjectures.GreensOpenProblems.«2»

open Filter Finset Real

theorem OMA.solution : type_of% @Green2.green_2_upper_bound_choi := by
  classical
  have hdv : ∀ {d b : ℕ}, 1 < b → ∀ {x y : Fin d → ℕ}, (∀ j, x j < b) → (∀ j, y j < b) →
      (∑ j, x j * b ^ j.1) = (∑ j, y j * b ^ j.1) → x = y := by
    intro d b hb; induction d with
    | zero => intro _ _ _ _ _; exact Subsingleton.elim _ _
    | succ d ih =>
      intro x y hx hy h
      have sp (z : Fin (d + 1) → ℕ) : ∑ j, z j * b ^ j.1 = z 0 + b * ∑ j : Fin d, z j.succ * b ^ j.1 := by
        rw [Fin.sum_univ_succ, mul_sum]; simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
        congr 1; exact sum_congr rfl fun j _ => by ring
      rw [sp, sp] at h
      have h0 : x 0 = y 0 := by
        simpa [Nat.add_mod, Nat.mod_eq_of_lt (hx 0), Nat.mod_eq_of_lt (hy 0), Nat.mul_mod_right]
          using congrArg (· % b) h
      rw [h0, Nat.add_right_inj] at h
      have ht := ih (fun j => hx j.succ) (fun j => hy j.succ) (Nat.eq_of_mul_eq_mul_left (by omega) h)
      exact funext (Fin.cases h0 (congrFun ht))
  have hseg : ∀ {α : Type} [DecidableEq α] (s : Finset α) (sc : α → ℕ) (n : ℕ), n ≤ s.card →
      ∃ t ⊆ s, t.card = n ∧ ∀ {x y}, x ∈ t → y ∈ s → sc y < sc x → y ∈ t := by
    intro α _ s sc n hn
    suffices h : ∀ m, ∀ s : Finset α, s.card = m → n ≤ m →
        ∃ t ⊆ s, t.card = n ∧ ∀ {x y}, x ∈ t → y ∈ s → sc y < sc x → y ∈ t from h _ s rfl hn
    intro m; induction m using Nat.strong_induction_on with
    | h m ih =>
      intro s hm hn; rcases eq_or_lt_of_le hn with rfl | hlt
      · exact ⟨s, Subset.rfl, hm, fun _ hy _ => hy⟩
      obtain ⟨w, hw, hmax⟩ := exists_max_image s sc (card_pos.mp (hm ▸ (by omega : 0 < m)))
      obtain ⟨t, ht, hc, hd⟩ := ih (m - 1) (by omega) _ (by rw [card_erase_of_mem hw, hm]) (by omega)
      exact ⟨t, ht.trans (erase_subset _ _), hc, fun hx hy hxy =>
        hd hx (mem_erase.mpr ⟨fun e => (not_lt_of_ge (hmax _ (erase_subset _ _ (ht hx)))) (e ▸ hxy), hy⟩) hxy⟩
  have hfin {n d M : ℕ} (hn : n ≤ M ^ d) :
      ∃ A : Finset ℤ, A.card = n ∧ Green2.maxRestrictedSumAvoidingSubsetSize A ≤ (2 * d * M ^ 2 + 1) * 2 ^ d := by
    let R := 2 * d * M ^ 2 + 1
    let L := Fin R × (Fin d → Fin M)
    let wt (p : L) : ℕ := p.1.1 + 2 * ∑ j : Fin d, (p.2 j).1 ^ 2
    let row (p : L) : Fin (d + 1) → ℕ := Fin.cons (2 ^ p.1.1) fun j => 2 ^ p.1.1 * (p.2 j).1
    let B := 2 ^ R * (M + 1) + 1
    let code (p : L) : ℤ := ∑ j, row p j * B ^ j.1
    let cls (p : L) : Fin R × (Fin d → Fin 2) := (p.1, fun j => ⟨(p.2 j).1 % 2, Nat.mod_lt _ (by decide)⟩)
    have hrb (p : L) (j : Fin (d + 1)) : row p j < B := by
      have hp : 2 ^ p.1.1 ≤ 2 ^ R := Nat.pow_le_pow_right (by decide) p.1.2.le
      refine Fin.cases ?_ (fun j => ?_) j
      · change 2 ^ p.1.1 < 2 ^ R * (M + 1) + 1
        exact (hp.trans (by simp [Nat.mul_add])).trans_lt (Nat.lt_succ_self _)
      · change 2 ^ p.1.1 * (p.2 j).1 < 2 ^ R * (M + 1) + 1
        exact Nat.lt_succ_of_le (Nat.mul_le_mul hp (by have := (p.2 j).2; omega))
    have hcinj : Function.Injective code := fun p q h => by
      have hb : 1 < B := by
        have : 0 < 2 ^ R * (M + 1) := by positivity
        dsimp only [B]; omega
      have hrs := hdv hb (hrb p) (hrb q) (by dsimp only [code] at h; exact_mod_cast h)
      have h0 : (2 : ℕ) ^ p.1.1 = 2 ^ q.1.1 := congrFun hrs 0
      have he : p.1.1 = q.1.1 := (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective h0
      refine Prod.ext (Fin.ext he) (funext fun j => Fin.ext ?_)
      have hs : 2 ^ p.1.1 * (p.2 j).1 = 2 ^ q.1.1 * (q.2 j).1 := congrFun hrs j.succ
      rw [← h0] at hs; exact Nat.eq_of_mul_eq_mul_left (by positivity) hs
    let s := (univ : Finset L).filter fun p => wt p < R
    have hsn : n ≤ s.card := by
      let z0 : (Fin d → Fin M) → L := fun x => (⟨0, by dsimp [R]; omega⟩, x)
      have hzsub : univ.image z0 ⊆ s := fun p hp => by
        obtain ⟨x, -, rfl⟩ := mem_image.mp hp
        refine mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_of_le ?_⟩
        change 0 + 2 * ∑ j : Fin d, (x j).1 ^ 2 ≤ 2 * d * M ^ 2
        rw [zero_add, mul_assoc]
        exact Nat.mul_le_mul_left 2 ((sum_le_sum fun j _ => Nat.pow_le_pow_left (x j).2.le 2).trans_eq (by simp))
      exact hn.trans (by
        have hci : (univ.image z0).card = M ^ d := by
          rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        exact hci ▸ card_le_card hzsub)
    obtain ⟨t, ht, htn, hdown⟩ := hseg s wt n hsn
    let A := t.image code
    refine ⟨A, (card_image_of_injective _ hcinj).trans htn, Finset.sup_le fun K hK => ?_⟩
    obtain ⟨hKA, hdis⟩ := mem_filter.mp hK; have hKA := mem_powerset.mp hKA
    let C := t.filter fun p => code p ∈ K
    have hC : C.image code = K := by
      ext b; refine ⟨fun hb => let ⟨_, hp, e⟩ := mem_image.mp hb; e ▸ (mem_filter.mp hp).2,
        fun hb => let ⟨p, hp, e⟩ := mem_image.mp (hKA hb); mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, e.symm ▸ hb⟩, e⟩⟩
    have hcls : Set.InjOn cls (C : Set L) := fun p hp q hq heq => by
      by_contra hne
      obtain ⟨hpt, hpK⟩ := mem_filter.mp (mem_coe.mp hp)
      obtain ⟨hqt, hqK⟩ := mem_filter.mp (mem_coe.mp hq)
      have hcap : max (wt p) (wt q) < R := max_lt (mem_filter.mp (ht hpt)).2 (mem_filter.mp (ht hqt)).2
      have hi : p.1 = q.1 := congrArg (fun c : Fin R × (Fin d → Fin 2) => c.1) heq
      let x (j : Fin d) := (p.2 j).1; let y (j : Fin d) := (q.2 j).1; let z (j : Fin d) := (x j + y j) / 2
      have hpar (j : Fin d) : x j % 2 = y j % 2 := congrArg (fun c : Fin R × (Fin d → Fin 2) => (c.2 j).1) heq
      have hz (j : Fin d) : 2 * z j = x j + y j := by have := hpar j; dsimp [z]; omega
      have hzm (j : Fin d) : z j < M := by have : x j < M := (p.2 j).2; have : y j < M := (q.2 j).2; have := hz j; omega
      obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by by_contra! hall; exact hne (Prod.ext hi (funext fun j => Fin.ext (hall j)))
      have hd : 4 ≤ ((x j : ℤ) - y j) ^ 2 := by
        have : 2 + x j ≤ y j ∨ 2 + y j ≤ x j := by have := hpar j; omega
        rcases this with h | h
        · have : 2 + (x j : ℤ) ≤ y j := by exact_mod_cast h
          nlinarith [sq_nonneg ((x j : ℤ) - y j + 2)]
        · have : 2 + (y j : ℤ) ≤ x j := by exact_mod_cast h
          nlinarith [sq_nonneg ((x j : ℤ) - y j - 2)]
      have hsq : 4 ≤ ∑ l : Fin d, ((x l : ℤ) - y l) ^ 2 :=
        hd.trans (single_le_sum (f := fun l => ((x l : ℤ) - y l) ^ 2) (fun l _ => sq_nonneg _) (mem_univ j))
      have hid : 4 * (∑ l : Fin d, (z l : ℤ) ^ 2) + (∑ l : Fin d, ((x l : ℤ) - y l) ^ 2) =
          2 * (∑ l : Fin d, (x l : ℤ) ^ 2) + 2 * ∑ l : Fin d, (y l : ℤ) ^ 2 := by
        simp only [mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun l _ => ?_
        have hcz : 2 * (z l : ℤ) = x l + y l := by exact_mod_cast hz l
        linear_combination (2 * (z l : ℤ) + x l + y l) * hcz
      have hs : 4 * (∑ l : Fin d, z l ^ 2) + 4 ≤ 2 * (∑ l : Fin d, x l ^ 2) + 2 * ∑ l : Fin d, y l ^ 2 := by
        exact_mod_cast (by omega : 4 * (∑ l : Fin d, (z l : ℤ) ^ 2) + 4 ≤ 2 * (∑ l : Fin d, (x l : ℤ) ^ 2) + 2 * ∑ l : Fin d, (y l : ℤ) ^ 2)
      have himp : 2 * (∑ l : Fin d, z l ^ 2) + 1 < max (2 * ∑ l : Fin d, x l ^ 2) (2 * ∑ l : Fin d, y l ^ 2) := by omega
      have hwp : wt p = p.1.1 + 2 * ∑ l : Fin d, x l ^ 2 := rfl
      have hwq : wt q = p.1.1 + 2 * ∑ l : Fin d, y l ^ 2 := by dsimp [wt, y]; rw [← hi]
      let r : L := (⟨p.1.1 + 1, by omega⟩, fun l => ⟨z l, hzm l⟩)
      have hwr : wt r < max (wt p) (wt q) := by change p.1.1 + 1 + 2 * ∑ l : Fin d, z l ^ 2 < _; omega
      have hrc : code r = code p + code q := by
        have hrow (l : Fin (d + 1)) : row r l = row p l + row q l := Fin.cases
          (by change 2 ^ (p.1.1 + 1) = 2 ^ p.1.1 + 2 ^ q.1.1; rw [← hi, pow_succ]; omega)
          (fun l => by change 2 ^ (p.1.1 + 1) * z l = 2 ^ p.1.1 * x l + 2 ^ q.1.1 * y l; rw [← hi, pow_succ, mul_assoc, hz, mul_add]) l
        dsimp [code]; norm_cast; simp only [hrow, add_mul, sum_add_distrib]
      have hrs' : r ∈ s := mem_filter.mpr ⟨mem_univ _, hwr.trans hcap⟩
      have hrt : r ∈ t := by
        rcases le_total (wt p) (wt q) with h | h
        · exact hdown hqt hrs' (by rwa [max_eq_right h] at hwr)
        · exact hdown hpt hrs' (by rwa [max_eq_left h] at hwr)
      exact Finset.disjoint_left.mp hdis
        (hrc ▸ mem_image.mpr ⟨(code p, code q), mem_offDiag.mpr ⟨hpK, hqK, fun h => hne (hcinj h)⟩, rfl⟩)
        (mem_image.mpr ⟨r, hrt, rfl⟩)
    rw [← hC, card_image_of_injective _ hcinj]
    simpa [Fintype.card_prod, Fintype.card_fun, R] using card_le_card_of_injOn cls (fun _ _ => mem_univ _) hcls
  refine ⟨fun _ => 0, tendsto_const_nhds, ?_⟩
  have hT : Tendsto (fun n : ℕ => √(log (n : ℝ))) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hT.eventually (eventually_ge_atTop (25 : ℝ)), eventually_ge_atTop (2 : ℕ)] with n ht hn
  let t := √(log (n : ℝ)); change 25 ≤ t at ht
  let d := ⌈t⌉₊; let M := ⌈exp t⌉₊
  have ht0 : 0 ≤ t := by linarith
  have hd : t ≤ d := Nat.le_ceil _; have hd' : (d : ℝ) ≤ t + 1 := (Nat.ceil_lt_add_one ht0).le
  have hM : exp t ≤ M := Nat.le_ceil _; have hM0 : (0 : ℝ) < M := (exp_pos _).trans_le hM
  have hMlo : t ≤ log M := by rw [← log_exp t]; exact (log_le_log_iff (exp_pos _) hM0).mpr hM
  have htsq : t ^ 2 = log (n : ℝ) := sq_sqrt (log_natCast_nonneg n)
  have hnM : n ≤ M ^ d := by
    have : (n : ℝ) ≤ (M : ℝ) ^ d := (log_le_log_iff (by positivity) (pow_pos hM0 _)).mp <| by
      rw [log_pow, ← htsq]; simpa only [pow_two] using mul_le_mul hd hMlo ht0 (Nat.cast_nonneg d)
    exact_mod_cast this
  obtain ⟨A, hA, hbd⟩ := hfin hnM
  refine ⟨A, hA, ?_⟩
  have hbd' : (Green2.maxRestrictedSumAvoidingSubsetSize A : ℝ) ≤ (2 * (d : ℝ) * (M : ℝ) ^ 2 + 1) * (2 : ℝ) ^ d := by
    exact_mod_cast hbd
  have hlog2 : log (2 : ℝ) ≤ 1 := by
    rw [← log_exp 1]; exact (log_le_log_iff (by norm_num) (exp_pos _)).mpr (by linarith [add_one_le_exp (1 : ℝ)])
  have hMhi : log M ≤ t + 1 :=
    ((log_le_log_iff hM0 (show 0 < 2 * exp t by positivity)).mpr (by linarith [(Nat.ceil_lt_add_one (exp_pos t).le).le, one_le_exp ht0])).trans
      (by rw [log_mul (by norm_num) (exp_pos _).ne', log_exp]; linarith)
  have hLR : log (2 * (d : ℝ) * (M : ℝ) ^ 2 + 1) ≤ 2 * (d : ℝ) + 2 * log M := by
    have h1 : 2 * (d : ℝ) * (M : ℝ) ^ 2 + 1 ≤ (2 * (d : ℝ) + 1) * (M : ℝ) ^ 2 := by
      have : 1 ≤ (M : ℝ) := (one_le_exp ht0).trans hM; nlinarith
    have h := (log_le_log_iff (by positivity) (by positivity)).mpr h1
    rw [log_mul (by positivity) (by positivity), log_pow] at h
    have := log_le_sub_one_of_pos (show 0 < 2 * (d : ℝ) + 1 by positivity); norm_num at h; linarith
  have hexp : (2 * (d : ℝ) * (M : ℝ) ^ 2 + 1) * (2 : ℝ) ^ d < exp (10 * t) := by
    refine (log_lt_log_iff (by positivity) (exp_pos _)).mp ?_
    rw [log_mul (by positivity) (by positivity), log_pow, log_exp]
    linarith [mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg d)]
  have hpow : exp (10 * t) ≤ (n : ℝ) ^ (2 / 5 : ℝ) := by
    rw [rpow_def_of_pos (by positivity), exp_le_exp, ← htsq]; nlinarith
  simpa [hA] using (hbd'.trans_lt hexp).le.trans hpow
