import OMAStatements.S_mo_456138

namespace OMA.MO456138Aux

open OMA.S_mo_456138

def wt (n : ℕ) : ℕ := (Nat.digits 2 n).count 1

theorem wt_zero : wt 0 = 0 := by simp [wt]

theorem wt_eq (n : ℕ) : wt n = n % 2 + wt (n / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [wt]
  · unfold wt
    rw [Nat.digits_def' (by norm_num) hn, List.count_cons]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega

theorem wt_two_pow_add (l r : ℕ) (hr : r < 2 ^ l) : wt (2 ^ l + r) = wt r + 1 := by
  induction l generalizing r with
  | zero =>
    have : r = 0 := by simpa using hr
    subst this; simp [wt]
  | succ l ih =>
    rw [wt_eq, wt_eq r]
    have h1 : (2 ^ (l + 1) + r) % 2 = r % 2 := by rw [pow_succ]; omega
    have h2 : (2 ^ (l + 1) + r) / 2 = 2 ^ l + r / 2 := by rw [pow_succ]; omega
    rw [h1, h2, ih (r / 2) (by rw [pow_succ] at hr; omega)]
    ring

theorem wt_odd_mul (g e : ℕ) : wt ((2 * g + 1) * 2 ^ e) = wt g + 1 := by
  induction e with
  | zero =>
    rw [pow_zero, mul_one, wt_eq]
    have h1 : (2 * g + 1) % 2 = 1 := by omega
    have h2 : (2 * g + 1) / 2 = g := by omega
    rw [h1, h2]; ring
  | succ e ih =>
    rw [wt_eq, pow_succ, ← mul_assoc]
    have h1 : (2 * g + 1) * 2 ^ e * 2 % 2 = 0 := by omega
    have h2 : (2 * g + 1) * 2 ^ e * 2 / 2 = (2 * g + 1) * 2 ^ e := by omega
    rw [h1, h2, ih]; ring

theorem wt_le (l r : ℕ) (hr : r < 2 ^ l) : wt r ≤ l := by
  induction l generalizing r with
  | zero =>
    have : r = 0 := by simpa using hr
    subst this; simp [wt]
  | succ l ih =>
    rw [wt_eq]
    have := ih (r / 2) (by rw [pow_succ] at hr; omega)
    have := Nat.mod_lt r (show 2 > 0 by norm_num)
    omega

theorem log_two_pow_add (l r : ℕ) (hr : r < 2 ^ l) : Nat.log 2 (2 ^ l + r) = l := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · omega
  · rw [pow_succ]; omega

theorem a_step (l r : ℕ) (hr : r < 2 ^ l) :
    a (2 ^ l + r) = (2 * a r + 1) * 2 ^ (l - if a r = 0 then 0 else wt (a r) - 1) := by
  have hpos : 0 < 2 ^ l := Nat.two_pow_pos l
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ l + r = n + 1 := ⟨2 ^ l + r - 1, by omega⟩
  rw [hn, a]
  have hl : Nat.log 2 (n + 1) = l := by rw [← hn]; exact log_two_pow_add l r hr
  simp only [hl]
  have hr' : n + 1 - 2 ^ l = r := by omega
  rw [hr']
  rfl

def Fl : ℕ → List ℕ
  | 0 => []
  | n + 1 => (Nat.log 2 (n + 1) + 2 - wt (n + 1 - 2 ^ Nat.log 2 (n + 1))) ::
      Fl (n + 1 - 2 ^ Nat.log 2 (n + 1))
decreasing_by exact Nat.sub_lt (Nat.succ_pos n) (by positivity)

theorem Fl_step (l r : ℕ) (hr : r < 2 ^ l) : Fl (2 ^ l + r) = (l + 2 - wt r) :: Fl r := by
  have hpos : 0 < 2 ^ l := Nat.two_pow_pos l
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ l + r = n + 1 := ⟨2 ^ l + r - 1, by omega⟩
  rw [hn, Fl]
  have hl : Nat.log 2 (n + 1) = l := by rw [← hn]; exact log_two_pow_add l r hr
  have hr' : n + 1 - 2 ^ Nat.log 2 (n + 1) = r := by rw [hl]; omega
  rw [hr', hl]

theorem decomp (k : ℕ) (hk : 0 < k) :
    ∃ l r, r < 2 ^ l ∧ k = 2 ^ l + r ∧ l = Nat.log 2 k := by
  refine ⟨Nat.log 2 k, k - 2 ^ Nat.log 2 k, ?_, ?_, rfl⟩
  · have h1 := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) k
    have h2 := Nat.pow_log_le_self 2 hk.ne'
    rw [pow_succ] at h1; omega
  · have h2 := Nat.pow_log_le_self 2 hk.ne'
    omega

theorem sum_ge (L : List ℕ) (h : ∀ q ∈ L, 2 ≤ q) : 2 * L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x t ih =>
    simp only [List.length_cons, List.sum_cons]
    have := h x (by simp)
    have := ih (fun q hq => h q (by simp [hq]))
    omega

theorem a_zero : a 0 = 0 := by rw [a]

theorem inv (k : ℕ) : wt (a k) = wt k ∧ (Fl k).length = wt k ∧ (∀ q ∈ Fl k, 2 ≤ q) ∧
    (Fl k).Pairwise (· ≥ ·) ∧
    (0 < k → (∀ q ∈ Fl k, q + wt k ≤ Nat.log 2 k + 3) ∧ Nat.log 2 k + 2 ≤ (Fl k).sum ∧
      2 ^ ((Fl k).sum - 2) ≤ a k ∧ a k < 2 ^ ((Fl k).sum - 1)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [a_zero, Fl]; simp [wt_zero]
    obtain ⟨l, r, hr, rfl, hl⟩ := decomp k hk
    have hpos : 0 < 2 ^ l := Nat.two_pow_pos l
    obtain ⟨iwa, ilen, i2, ipw, ib⟩ := ih r (by omega)
    set m := wt r with hm
    have hml : m ≤ l := wt_le l r hr
    have hwk : wt (2 ^ l + r) = m + 1 := wt_two_pow_add l r hr
    rw [Fl_step l r hr, a_step l r hr, hwk, ← hl]
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · subst hr0
      have hFl0 : Fl 0 = [] := by rw [Fl]
      simp only [a_zero, hFl0, if_true, mul_zero, zero_add, one_mul, Nat.sub_zero, wt_zero] at *
      have hw : wt (2 ^ l) = 1 := by simpa [wt_zero] using wt_two_pow_add l 0 hpos
      refine ⟨by rw [hw, hm], by simp [hm], by simp, by simp, fun _ => ⟨by simp [hm], by simp, by simp, ?_⟩⟩
      simp only [List.sum_cons, List.sum_nil, add_zero]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    · obtain ⟨b1, b2, b3, b4⟩ := ib hr0
      have hg0 : a r ≠ 0 := by
        have := Nat.one_le_two_pow (n := (Fl r).sum - 2); omega
      have hlen : 2 * m ≤ (Fl r).sum := by rw [← ilen]; exact sum_ge _ i2
      have hm1 : 1 ≤ m := by
        obtain ⟨l', r', hr', e, _⟩ := decomp r hr0
        rw [← ilen, e, Fl_step l' r' hr']; simp
      have hlogr : Nat.log 2 r < l := Nat.log_lt_of_lt_pow hr0.ne' hr
      simp only [hg0, if_false, iwa]
      refine ⟨by rw [wt_odd_mul, iwa], by simp [ilen], ?_, ?_, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · omega
        · exact i2 q hq
      · refine List.pairwise_cons.2 ⟨fun q hq => ?_, ipw⟩
        have := b1 q hq; omega
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · omega
        · have := b1 q hq; omega
      · simp only [List.sum_cons]; omega
      · simp only [List.sum_cons]
        rw [show l + 2 - m + (Fl r).sum - 2 = ((Fl r).sum - 2 + 1) + (l - (m - 1)) by omega,
          pow_add, pow_succ]
        apply Nat.mul_le_mul_right
        omega
      · simp only [List.sum_cons]
        rw [show l + 2 - m + (Fl r).sum - 1 = ((Fl r).sum - 2 + 1 + 1) + (l - (m - 1)) by omega,
          pow_add, pow_succ, pow_succ]
        apply Nat.mul_lt_mul_of_pos_right _ (Nat.two_pow_pos _)
        rw [show (Fl r).sum - 1 = (Fl r).sum - 2 + 1 by omega, pow_succ] at b4
        omega

theorem a_pos (k : ℕ) (hk : 0 < k) : 0 < a k := by
  have := ((inv k).2.2.2.2 hk).2.2.1
  have := Nat.one_le_two_pow (n := (Fl k).sum - 2); omega

theorem odd_pow_inj (g g' E E' : ℕ) (h : (2 * g + 1) * 2 ^ E = (2 * g' + 1) * 2 ^ E') :
    E = E' ∧ g = g' := by
  induction E generalizing E' with
  | zero =>
    cases E' with
    | zero => simp at h; omega
    | succ E' =>
      rw [pow_succ, ← mul_assoc, pow_zero, mul_one] at h
      generalize (2 * g' + 1) * 2 ^ E' = x at h; omega
  | succ E ih =>
    cases E' with
    | zero =>
      rw [pow_succ, ← mul_assoc, pow_zero, mul_one] at h
      generalize (2 * g + 1) * 2 ^ E = x at h; omega
    | succ E' =>
      rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc] at h
      have := ih E' (by omega)
      omega

theorem a_inj : Function.Injective a := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro k' h
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rcases Nat.eq_zero_or_pos k' with rfl | hk'
      · rfl
      · have := a_pos k' hk'; rw [a_zero] at h; omega
    rcases Nat.eq_zero_or_pos k' with rfl | hk'
    · have := a_pos k hk; rw [a_zero] at h; omega
    obtain ⟨l, r, hr, rfl, -⟩ := decomp k hk
    obtain ⟨l', r', hr', rfl, -⟩ := decomp k' hk'
    rw [a_step l r hr, a_step l' r' hr'] at h
    obtain ⟨hE, hg⟩ := odd_pow_inj _ _ _ _ h
    have hrr : r = r' := ih r (by have := Nat.two_pow_pos l; omega) hg
    subst hrr
    have c1 : (if a r = 0 then 0 else wt (a r) - 1) ≤ l := by
      split_ifs
      · omega
      · rw [(inv r).1]; have := wt_le l r hr; omega
    have c2 : (if a r = 0 then 0 else wt (a r) - 1) ≤ l' := by
      split_ifs
      · omega
      · rw [(inv r).1]; have := wt_le l' r hr'; omega
    have : l = l' := by omega
    rw [this]

def kOfList : List ℕ → ℕ
  | [] => 0
  | q :: t => 2 ^ (q + t.length - 2) + kOfList t

theorem K1 (t : List ℕ) : ∀ q, (q :: t).Pairwise (· ≥ ·) → (∀ x ∈ q :: t, 2 ≤ x) →
    kOfList (q :: t) < 2 ^ (q + t.length - 1) := by
  induction t with
  | nil =>
    intro q _ h2
    have := h2 q (by simp)
    simp only [kOfList, List.length_nil, add_zero]
    rw [show q - 1 = (q - 2) + 1 by omega, pow_succ]
    have := Nat.two_pow_pos (q - 2); omega
  | cons q' t' ih =>
    intro q hp h2
    have hq := h2 q (by simp)
    have hqq : q' ≤ q := (List.pairwise_cons.1 hp).1 q' (by simp)
    have := ih q' (List.pairwise_cons.1 hp).2 (fun x hx => h2 x (by simp_all))
    have hle : 2 ^ (q' + t'.length - 1) ≤ 2 ^ (q + (q' :: t').length - 2) :=
      Nat.pow_le_pow_right (by norm_num) (by simp; omega)
    show 2 ^ (q + (q' :: t').length - 2) + kOfList (q' :: t') < _
    rw [show q + (q' :: t').length - 1 = (q + (q' :: t').length - 2) + 1 by simp; omega, pow_succ]
    omega

theorem K2 (D : List ℕ) (hp : D.Pairwise (· ≥ ·)) (h2 : ∀ x ∈ D, 2 ≤ x) :
    Fl (kOfList D) = D := by
  induction D with
  | nil => simp [kOfList, Fl]
  | cons q t ih =>
    have hq := h2 q (by simp)
    have iht := ih (List.pairwise_cons.1 hp).2 (fun x hx => h2 x (by simp [hx]))
    have hlt : kOfList t < 2 ^ (q + t.length - 2) := by
      cases t with
      | nil => simp [kOfList]
      | cons q' t' =>
        have := K1 t' q' (List.pairwise_cons.1 hp).2 (fun x hx => h2 x (by simp_all))
        have hqq : q' ≤ q := (List.pairwise_cons.1 hp).1 q' (by simp)
        have : 2 ^ (q' + t'.length - 1) ≤ 2 ^ (q + (q' :: t').length - 2) :=
          Nat.pow_le_pow_right (by norm_num) (by simp; omega)
        omega
    show Fl (2 ^ (q + t.length - 2) + kOfList t) = q :: t
    rw [Fl_step _ _ hlt, iht]
    have hw : wt (kOfList t) = t.length := by
      rw [← (inv (kOfList t)).2.1, iht]
    rw [hw]
    congr 1
    omega

theorem K3 (k : ℕ) : kOfList (Fl k) = k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [Fl, kOfList]
    obtain ⟨l, r, hr, rfl, -⟩ := decomp k hk
    rw [Fl_step l r hr]
    show 2 ^ (l + 2 - wt r + (Fl r).length - 2) + kOfList (Fl r) = _
    rw [ih r (by have := Nat.two_pow_pos l; omega), (inv r).2.1]
    have := wt_le l r hr
    congr 2
    omega

theorem sum_le_of_lt (N k : ℕ) (h : a k < 2 ^ N) : (Fl k).sum ≤ N + 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Fl]
  obtain ⟨-, b1, b3, -⟩ := (inv k).2.2.2.2 hk
  have := lt_of_le_of_lt b3 h
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 this
  have := Nat.zero_le (Nat.log 2 k)
  omega

theorem mem_dom (N k : ℕ) :
    k ∈ (Finset.range (2 ^ N)).filter (fun k => a k < 2 ^ N) ↔ (Fl k).sum ≤ N + 1 := by
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => sum_le_of_lt N k h.2
  · intro hs
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [a_zero]; exact ⟨Nat.two_pow_pos N, Nat.two_pow_pos N⟩
    obtain ⟨-, b1, b2, b3⟩ := (inv k).2.2.2.2 hk
    refine ⟨Nat.lt_pow_of_log_lt (by norm_num) (by omega), lt_of_lt_of_le b3 ?_⟩
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

def mkPart (n : ℕ) (L : List ℕ) (h2 : ∀ q ∈ L, 2 ≤ q) (hs : L.sum ≤ n) : n.Partition where
  parts := (L : Multiset ℕ) + Multiset.replicate (n - L.sum) 1
  parts_pos := by
    intro i hi
    rcases Multiset.mem_add.1 hi with h | h
    · have := h2 i h; omega
    · rw [Multiset.eq_of_mem_replicate h]; norm_num
  parts_sum := by
    rw [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_coe, smul_eq_mul, mul_one]
    omega

def sortD {n : ℕ} (P : n.Partition) : List ℕ :=
  (P.parts.filter (fun x => 2 ≤ x)).sort (· ≥ ·)

theorem sortD_pw {n : ℕ} (P : n.Partition) : (sortD P).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

theorem sortD_two {n : ℕ} (P : n.Partition) : ∀ q ∈ sortD P, 2 ≤ q := by
  intro q hq
  unfold sortD at hq
  rw [Multiset.mem_sort, Multiset.mem_filter] at hq
  exact hq.2

theorem sortD_coe {n : ℕ} (P : n.Partition) :
    (sortD P : Multiset ℕ) = P.parts.filter (fun x => 2 ≤ x) := Multiset.sort_eq _ _

theorem sortD_sum {n : ℕ} (P : n.Partition) : (sortD P).sum + 
    (P.parts.filter (fun x => ¬ 2 ≤ x)).card = n := by
  have h1 : (sortD P).sum = (P.parts.filter (fun x => 2 ≤ x)).sum := by
    rw [← Multiset.sum_coe, sortD_coe]
  have h3 : P.parts.filter (fun x => ¬ 2 ≤ x) =
      Multiset.replicate (P.parts.filter (fun x => ¬ 2 ≤ x)).card 1 := by
    apply Multiset.eq_replicate_of_mem
    intro b hb
    rw [Multiset.mem_filter] at hb
    have := P.parts_pos hb.1
    omega
  have h4 := congrArg Multiset.sum (Multiset.filter_add_not (fun x => 2 ≤ x) P.parts)
  rw [Multiset.sum_add, P.parts_sum, h3, Multiset.sum_replicate, smul_eq_mul, mul_one] at h4
  rw [h1]
  exact h4

theorem card_dom (N : ℕ) : ((Finset.range (2 ^ N)).filter (fun k => a k < 2 ^ N)).card =
    Fintype.card (Nat.Partition (N + 1)) := by
  rw [← Finset.card_univ]
  refine Finset.card_bij'
    (fun k hk => mkPart (N + 1) (Fl k) (inv k).2.2.1 ((mem_dom N k).1 hk))
    (fun P _ => kOfList (sortD P)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro P _
    rw [mem_dom, K2 _ (sortD_pw P) (sortD_two P)]
    have := sortD_sum P; omega
  · intro k hk
    have hD : sortD (mkPart (N + 1) (Fl k) (inv k).2.2.1 ((mem_dom N k).1 hk)) = Fl k := by
      unfold sortD mkPart
      simp only
      rw [Multiset.filter_add, Multiset.filter_eq_self.2 (inv k).2.2.1,
        Multiset.filter_eq_nil.2 (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; norm_num),
        add_zero, Multiset.coe_sort]
      exact List.mergeSort_eq_self _ (inv k).2.2.2.1
    rw [hD, K3]
  · intro P _
    have hK := K2 _ (sortD_pw P) (sortD_two P)
    obtain ⟨parts, pos, sum⟩ := P
    unfold mkPart
    simp only [Nat.Partition.mk.injEq]
    rw [hK, sortD_coe]
    simp only
    have hs := sortD_sum ⟨parts, pos, sum⟩
    simp only at hs
    have h3 : parts.filter (fun x => ¬ 2 ≤ x) =
        Multiset.replicate (parts.filter (fun x => ¬ 2 ≤ x)).card 1 := by
      apply Multiset.eq_replicate_of_mem
      intro b hb
      rw [Multiset.mem_filter] at hb
      have := pos hb.1
      omega
    rw [show N + 1 - (sortD ⟨parts, pos, sum⟩).sum = (parts.filter (fun x => ¬ 2 ≤ x)).card by
      omega, ← h3, Multiset.filter_add_not]

theorem main_aux : ∀ n : ℕ, 0 < n → b (Fintype.card (Nat.Partition n)) = 2 ^ (n - 1) := by
  classical
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hP : (fun m => ∃ k, a k = m) (2 ^ N) :=
    ⟨2 ^ N, by simpa [a_zero] using a_step N 0 (Nat.two_pow_pos N)⟩
  have hcount : Nat.count (fun m => ∃ k, a k = m) (2 ^ N) =
      Fintype.card (Nat.Partition (N + 1)) := by
    rw [Nat.count_eq_card_filter_range]
    have : (Finset.range (2 ^ N)).filter (fun m => ∃ k, a k = m) =
        ((Finset.range (2 ^ N)).filter (fun k => a k < 2 ^ N)).image a := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hv, k, rfl⟩
        have := (mem_dom N k).2 (sum_le_of_lt N k hv)
        simp only [Finset.mem_filter, Finset.mem_range] at this
        exact ⟨k, this, rfl⟩
      · rintro ⟨k, ⟨_, hk⟩, rfl⟩
        exact ⟨hk, k, rfl⟩
    rw [this, Finset.card_image_of_injective _ a_inj, card_dom]
  unfold b
  rw [← hcount]
  exact Nat.nth_count hP

end OMA.MO456138Aux

open OMA.S_mo_456138 in
theorem OMA.solution : type_of% @OMA.S_mo_456138.main :=
  OMA.MO456138Aux.main_aux

-- The statement statements/mo-456138.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
