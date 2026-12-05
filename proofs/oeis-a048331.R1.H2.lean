import OMAReductions.R_oeis_a048331_R1

namespace OMA.S_oeis_a048331

def repNum (L d : ℕ) : ℕ := Nat.ofDigits 6 (List.replicate L d)

def repSeq (n : ℕ) : ℕ :=
  if n = 0 then 0 else repNum ((n - 1) / 5 + 1) ((n - 1) % 5 + 1)

theorem digits_repNum {L d : ℕ} (hL : 0 < L) (hd0 : 0 < d) (hd6 : d < 6) :
    Nat.digits 6 (repNum L d) = List.replicate L d := by
  apply Nat.digits_ofDigits 6 (by norm_num)
  · intro x hx
    rw [List.mem_replicate] at hx
    omega
  · intro hne
    cases L with
    | zero => omega
    | succ L =>
      rw [List.getLast_replicate_succ]
      exact hd0.ne'


theorem repNum_succ (L d : ℕ) : repNum (L + 1) d = d + 6 * repNum L d := by
  rfl

theorem repNum_pos {L d : ℕ} (hL : 0 < L) (hd : 0 < d) : 0 < repNum L d := by
  cases L with
  | zero => omega
  | succ L =>
    rw [repNum_succ]
    positivity

theorem repNum_lt_pow (L d : ℕ) (hd : d < 6) : repNum L d < 6 ^ L := by
  simp only [repNum]
  simpa using Nat.ofDigits_lt_base_pow_length (b := 6) (l := List.replicate L d) (by norm_num) (by
    intro x hx
    rw [List.mem_replicate] at hx
    omega)

theorem pow_pred_le_repNum {L d : ℕ} (hL : 0 < L) (hd : 0 < d) :
    6 ^ (L - 1) ≤ repNum L d := by
  induction L with
  | zero => omega
  | succ L ih =>
    cases L with
    | zero =>
      simp [repNum]
      exact hd
    | succ L =>
      rw [repNum_succ]
      have h := ih (by omega)
      have h' : 6 ^ L ≤ repNum (L + 1) d := by simpa using h
      calc
        6 ^ (L + 2 - 1) = 6 ^ (L + 1) := congrArg (fun x => 6 ^ x) (by omega)
        _ = 6 * 6 ^ L := by rw [pow_succ]; ring
        _ ≤ 6 * repNum (L + 1) d := Nat.mul_le_mul_left 6 h'
        _ ≤ d + 6 * repNum (L + 1) d := by omega

theorem repNum_lt_of_digit_lt {L d e : ℕ} (hL : 0 < L) (hde : d < e) :
    repNum L d < repNum L e := by
  induction L generalizing d e with
  | zero => omega
  | succ L ih =>
    rw [repNum_succ, repNum_succ]
    by_cases hL0 : L = 0
    · subst L
      simp [repNum]
      exact hde
    · have h := ih (by omega) hde
      omega


theorem repSeq_pos (n : ℕ) (hn : 0 < n) :
    repSeq n = repNum ((n - 1) / 5 + 1) ((n - 1) % 5 + 1) := by
  simp [repSeq, hn.ne']

theorem repSeq_lt_succ (n : ℕ) : repSeq n < repSeq (n + 1) := by
  cases n with
  | zero =>
    norm_num [repSeq, repNum, Nat.ofDigits]
  | succ n =>
    rw [repSeq_pos (n + 1) (by omega), repSeq_pos (n + 2) (by omega)]
    by_cases hroll : n % 5 = 4
    · have hmod0 : (n + 1) % 5 = 0 := by omega
      have hdiv : (n + 1) / 5 = n / 5 + 1 := by omega
      have e1 : (n + 1) - 1 = n := by omega
      have e2 : (n + 2) - 1 = n + 1 := by omega
      rw [e1, e2, hdiv]
      have hd1 : n % 5 + 1 = 5 := by omega
      have hd2 : (n + 1) % 5 + 1 = 1 := by omega
      rw [hd1, hd2]
      have hu := repNum_lt_pow (n / 5 + 1) 5 (by norm_num)
      have hl0 := pow_pred_le_repNum (L := n / 5 + 2) (d := 1) (by omega) (by norm_num)
      have hexp : n / 5 + 2 - 1 = n / 5 + 1 := by omega
      rw [hexp] at hl0
      exact lt_of_lt_of_le hu hl0
    · have hmodlt : n % 5 < 4 := by
        have hlt : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
        omega
      have hdiv : (n + 1) / 5 = n / 5 := by omega
      have hmod : (n + 1) % 5 = n % 5 + 1 := by omega
      have e1 : (n + 1) - 1 = n := by omega
      have e2 : (n + 2) - 1 = n + 1 := by omega
      rw [e1, e2, hdiv, hmod]
      apply repNum_lt_of_digit_lt
      · omega
      · omega

theorem repSeq_strictMono : StrictMono repSeq :=
  strictMono_nat_of_lt_succ repSeq_lt_succ



theorem repSeq_rep (n : ℕ) : Rep (repSeq n) := by
  cases n with
  | zero =>
    intro x hx y hy
    simp [repSeq] at hx
  | succ n =>
    rw [repSeq_pos (n + 1) (by omega)]
    intro x hx y hy
    rw [digits_repNum (by omega) (by omega) (by omega)] at hx hy
    rw [List.mem_replicate] at hx hy
    omega

theorem repSeq_surjective_rep {m : ℕ} (hm : Rep m) : ∃ n : ℕ, repSeq n = m := by
  by_cases h0 : m = 0
  · exact ⟨0, by simp [repSeq, h0]⟩
  let l := Nat.digits 6 m
  have hlne : l ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr h0
  let d := l.getLast hlne
  have hdm : d ∈ l := List.getLast_mem hlne
  have hd0 : 0 < d := Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 6 h0)
  have hd6 : d < 6 := Nat.digits_lt_base (by norm_num) hdm
  have hall : ∀ b ∈ l, b = d := fun b hb => hm b hb d hdm
  have hrep : l = List.replicate l.length d := List.eq_replicate_length.mpr hall
  have hlen : 0 < l.length := List.length_pos_iff_ne_nil.mpr hlne
  let idx := 5 * (l.length - 1) + d
  have hidxpos : 0 < idx := by omega
  have hdiv : (idx - 1) / 5 + 1 = l.length := by omega
  have hmod : (idx - 1) % 5 + 1 = d := by omega
  use idx
  rw [repSeq_pos idx hidxpos, hdiv, hmod]
  change Nat.ofDigits 6 (List.replicate l.length d) = m
  rw [← hrep, Nat.ofDigits_digits]



theorem repSeq_idx {L d : ℕ} (hL : 0 < L) (hd0 : 0 < d) (hd5 : d ≤ 5) :
    repSeq (5 * (L - 1) + d) = repNum L d := by
  let idx := 5 * (L - 1) + d
  have hidxpos : 0 < idx := by omega
  have hdiv : (idx - 1) / 5 + 1 = L := by omega
  have hmod : (idx - 1) % 5 + 1 = d := by omega
  change repSeq idx = repNum L d
  rw [repSeq_pos idx hidxpos, hdiv, hmod]

theorem rep_infinite : (Set.ofPred Rep).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro x
  let L := x + 2
  let idx := 5 * (L - 1) + 1
  refine ⟨repSeq idx, repSeq_rep idx, ?_⟩
  rw [repSeq_idx (L := L) (d := 1) (by omega) (by norm_num) (by norm_num)]
  have hlow := pow_pred_le_repNum (L := L) (d := 1) (by omega) (by norm_num)
  have hexp : L - 1 = x + 1 := by omega
  rw [hexp] at hlow
  have hpow : x + 1 < 6 ^ (x + 1) := Nat.lt_pow_self (n := x + 1) (a := 6) (by norm_num)
  omega

theorem repSeq_eq_nth (n : ℕ) : repSeq n = Nat.nth Rep n := by
  have hinf := rep_infinite
  have hallmem : ∀ k : ℕ, k ∈ {k : ℕ | ∀ hf : (Set.ofPred Rep).Finite, k < hf.toFinset.card} := by
    intro k hf
    exact (hinf hf).elim
  have hsurj : Set.SurjOn repSeq {k : ℕ | ∀ hf : (Set.ofPred Rep).Finite, k < hf.toFinset.card}
      (Set.ofPred Rep) := by
    intro y hy
    obtain ⟨k, hk⟩ := repSeq_surjective_rep hy
    exact ⟨k, hallmem k, hk⟩
  have hmaps : Set.MapsTo repSeq {k : ℕ | ∀ hf : (Set.ofPred Rep).Finite, k < hf.toFinset.card}
      (Set.ofPred Rep) := fun k _ => repSeq_rep k
  have hmono : StrictMonoOn repSeq {k : ℕ | ∀ hf : (Set.ofPred Rep).Finite, k < hf.toFinset.card} :=
    fun x _ y _ hxy => repSeq_strictMono hxy
  exact Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn repSeq hsurj hmaps hmono (hallmem n)



theorem repNum_rec_add (L d : ℕ) :
    repNum (L + 2) d + 6 * repNum L d = 7 * repNum (L + 1) d := by
  rw [repNum_succ (L + 1) d, repNum_succ L d]
  ring

theorem repNum_rec_int (L d : ℕ) :
    (repNum (L + 2) d : ℤ) = 7 * (repNum (L + 1) d : ℤ) - 6 * (repNum L d : ℤ) := by
  have h := congrArg (fun x : ℕ => (x : ℤ)) (repNum_rec_add L d)
  push_cast at h
  omega

theorem repNum_rec_int' {L d : ℕ} (hL : 2 ≤ L) :
    (repNum L d : ℤ) = 7 * (repNum (L - 1) d : ℤ) - 6 * (repNum (L - 2) d : ℤ) := by
  have h := repNum_rec_int (L - 2) d
  have e1 : L - 2 + 2 = L := by omega
  have e2 : L - 2 + 1 = L - 1 := by omega
  rwa [e1, e2] at h



theorem a_recurrence (n : ℕ) (hn : 10 ≤ n) :
    (a n : ℤ) = 7 * (a (n - 5) : ℤ) - 6 * (a (n - 10) : ℤ) := by
  have ha (k : ℕ) : a k = repSeq k := by
    unfold a
    exact (repSeq_eq_nth k).symm
  by_cases h10 : n = 10
  · subst n
    rw [ha 10, ha 5, ha 0]
    decide
  · have hgt : 10 < n := by omega
    let L := (n - 1) / 5 + 1
    let d := (n - 1) % 5 + 1
    have hd0 : 0 < d := by omega
    have hd5 : d ≤ 5 := by omega
    have hL3 : 3 ≤ L := by omega
    have hnidx : n = 5 * (L - 1) + d := by omega
    have hn5idx : n - 5 = 5 * ((L - 1) - 1) + d := by omega
    have hn10idx : n - 10 = 5 * ((L - 2) - 1) + d := by omega
    rw [ha n, ha (n - 5), ha (n - 10), hn5idx, hn10idx, hnidx]
    rw [repSeq_idx (L := L) (d := d) (by omega) hd0 hd5,
      repSeq_idx (L := L - 1) (d := d) (by omega) hd0 hd5,
      repSeq_idx (L := L - 2) (d := d) (by omega) hd0 hd5]
    exact repNum_rec_int' (L := L) (d := d) (by omega)


end OMA.S_oeis_a048331

theorem OMA.solution : OMA.R_oeis_a048331_R1.H2 := by
  intro n hn
  exact OMA.S_oeis_a048331.a_recurrence n hn
-- oma: re-armed for check-proof (#170787) 1796158404
