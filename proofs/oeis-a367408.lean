import OMAStatements.S_oeis_a367408
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Prime.Basic

namespace A367408

open OMA.S_oeis_a367408

private theorem mem_used {a : ℕ → ℕ} {n x : ℕ} :
    x ∈ used a n ↔ ∃ i, 0 < i ∧ i < n ∧ a i = x := by
  simp only [used, Finset.mem_image, Finset.mem_Ioo, and_assoc]

private def candidate (seen : Finset ℕ) (t m : ℕ) : Prop :=
  0 < m ∧ m ∉ seen ∧ m * t ∉ seen

private theorem exists_candidate (seen : Finset ℕ) {t : ℕ} (ht : 0 < t) :
    ∃ m, candidate seen t m := by
  let m := seen.sup id + 1
  have fresh {x : ℕ} (hx : m ≤ x) : x ∉ seen := by
    intro h
    have hle : x ≤ seen.sup id := Finset.le_sup (f := id) h
    omega
  have hmul : m ≤ m * t := by
    simpa using Nat.mul_le_mul_left m (show 1 ≤ t by omega)
  exact ⟨m, Nat.succ_pos _, fresh le_rfl, fresh hmul⟩

private def history (n : ℕ) (prev : ∀ i < n, ℕ) : Finset ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun i => 0 < i.val).image
    (fun (i : Fin n) => prev i.val i.isLt)

private theorem history_eq (a : ℕ → ℕ) (n : ℕ) :
    history n (fun i _ => a i) = used a n := by
  ext m
  rw [mem_used]
  simp only [history, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, i.isLt, rfl⟩
  · rintro ⟨i, hi, hin, rfl⟩
    exact ⟨⟨i, hin⟩, hi, rfl⟩

private noncomputable def makeStep (n r : ℕ) (prev : ∀ i < n, ℕ) : ℕ := by
  classical
  have hpow : 0 < (2 : ℕ) ^ r := Nat.pow_pos (by decide)
  exact if h : 2 ^ r < n then
    let t := prev (n - 2 ^ r) (by omega)
    if ht : 0 < t then Nat.find (exists_candidate (history n prev) ht) * t else 0
  else n

private noncomputable def seq : ℕ → ℕ :=
  Nat.lt_wfRel.wf.fix (fun n prev => makeStep n (Nat.log 2 n) prev)

private theorem seq_eq (n : ℕ) : seq n = makeStep n (Nat.log 2 n) (fun i _ => seq i) :=
  WellFounded.fix_eq _ _ _

private theorem seq_pos (n : ℕ) (hn : 0 < n) : 0 < seq n := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [seq_eq]
    by_cases h : 2 ^ Nat.log 2 n < n
    · have hpow : 0 < (2 : ℕ) ^ Nat.log 2 n := Nat.pow_pos (by decide)
      have ht : 0 < seq (n - 2 ^ Nat.log 2 n) := ih _ (by omega) (by omega)
      simp only [makeStep, dif_pos h, dif_pos ht]
      exact Nat.mul_pos (Nat.find_spec (exists_candidate (history n _) ht)).1 ht
    · simpa only [makeStep, dif_neg h] using hn

private theorem seq_rule : Rule seq := by
  classical
  constructor
  · intro r
    rw [seq_eq, Nat.log_pow (by decide : 1 < (2 : ℕ))]
    simp [makeStep]
  · intro r n hlo hhi
    have hlog : Nat.log 2 n = r :=
      Nat.log_eq_of_pow_le_of_lt_pow hlo.le hhi
    have ht : 0 < seq (n - 2 ^ r) := seq_pos _ (Nat.sub_pos_of_lt hlo)
    let hExist := exists_candidate (used seq n) ht
    refine ⟨Nat.find hExist, ⟨Nat.find_spec hExist, ?_⟩, ?_⟩
    · intro m hm
      exact Nat.find_min' hExist hm
    · rw [seq_eq, hlog]
      simp only [makeStep, dif_pos hlo, dif_pos ht, history_eq]

private theorem used_card_le (a : ℕ → ℕ) (n : ℕ) : (used a n).card ≤ n - 1 := by
  calc
    _ ≤ (Finset.Ioo 0 n).card := Finset.card_image_le
    _ = n - 1 := by simp

private theorem gap (n : ℕ) (hn : 0 < n) :
    ∃ r, 2 ^ r ≤ n ∧ n < 2 ^ (r + 1) :=
  ⟨Nat.log 2 n, Nat.pow_log_le_self 2 hn.ne', Nat.lt_pow_succ_log_self (by decide) n⟩

private theorem rule_pos {a : ℕ → ℕ} (ha : Rule a) (n : ℕ) (hn : 0 < n) : 0 < a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨r, hlo, hhi⟩ := gap n hn
    rcases hlo.eq_or_lt with he | hlo
    · rw [← he, ha.1]
      exact Nat.pow_pos (by decide)
    · obtain ⟨m, hm, hterm⟩ := ha.2 r n hlo hhi
      have hp : 0 < (2 : ℕ) ^ r := Nat.pow_pos (by decide)
      rw [hterm]
      exact Nat.mul_pos hm.1.1 (ih _ (by omega) (by omega))

/--
When the previous factor is a power of two, it is enough to look for
multipliers below the next prescribed power of two. Each obstruction can
be charged to a used value. A value charged twice is a multiple of the
factor in the window. For factor two, the overlap omits the images of the
already used multipliers 1 and 2.
-/
private theorem small_candidate (seen : Finset ℕ) {L t : ℕ}
    (hL : 1 < L) (ht : 0 < t) (htl : t < L) (hc : seen.card ≤ L + t - 1)
    (h1 : 1 ∈ seen) (h2 : 2 < L → 2 ∈ seen)
    (htcases : t = 1 ∨ t = 2 ∨ (4 ≤ t ∧ 2 * t ≤ L)) :
    ∃ m < 2 * L, candidate seen t m := by
  by_contra! hNone
  let window := Finset.Ico 1 (2 * L)
  let direct := window.filter fun m => m ∈ seen
  let shifted := window.filter fun m => m ∉ seen ∧ m * t ∈ seen
  let images := shifted.image fun m => m * t
  have hcover : window ⊆ direct ∪ shifted := by
    intro m hm
    have hm' := Finset.mem_Ico.mp hm
    by_cases hs : m ∈ seen
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, hs⟩)
    · have hmprod : m * t ∈ seen := by
        by_contra hfresh
        exact hNone m hm'.2 ⟨by omega, hs, hfresh⟩
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, hs, hmprod⟩)
  have hmul : Function.Injective (fun m : ℕ => m * t) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_right ht h
  have hcount : window.card ≤ direct.card + images.card := by
    rw [show images.card = shifted.card from Finset.card_image_of_injective _ hmul]
    exact (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hseen : direct ∪ images ⊆ seen := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact (Finset.mem_filter.mp hv).2
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hm).2.2
  have hcharge : window.card ≤ seen.card + (direct ∩ images).card := by
    calc
      _ ≤ direct.card + images.card := hcount
      _ = (direct ∪ images).card + (direct ∩ images).card :=
        (Finset.card_union_add_card_inter _ _).symm
      _ ≤ _ := Nat.add_le_add_right (Finset.card_le_card hseen) _
  have cap (cut : Finset ℕ)
      (hf : ∀ m ∈ shifted, m * t < 2 * L → m ∈ cut) :
      (direct ∩ images).card ≤ cut.card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_image_le (f := fun m => m * t))
    intro v hv
    obtain ⟨hd, hi⟩ := Finset.mem_inter.mp hv
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_image.mpr
      ⟨m, hf m hm (Finset.mem_Ico.mp (Finset.mem_filter.mp hd).1).2, rfl⟩
  have hw : window.card = 2 * L - 1 := by simp [window]
  rw [hw] at hcharge
  rcases htcases with h | h | ⟨h4, h2t⟩
  · have hz := cap ∅ (fun m hm _ => by
      obtain ⟨_, hnot, hmem⟩ := Finset.mem_filter.mp hm
      exact (hnot (by simpa [h] using hmem)).elim)
    rw [Finset.card_empty] at hz
    omega
  · have hz := cap (Finset.Ico 3 L) (fun m hm hlt => by
      obtain ⟨hmwin, hnot, _⟩ := Finset.mem_filter.mp hm
      have hm0 := (Finset.mem_Ico.mp hmwin).1
      have hne1 : m ≠ 1 := fun he => hnot (he ▸ h1)
      have hne2 : m ≠ 2 := fun he => hnot (he ▸ h2 (by omega))
      rw [h] at hlt
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    simp only [Nat.card_Ico] at hz
    omega
  · have hz := cap (Finset.Icc 1 ((L - 1) / 2)) (fun m hm hlt => by
      have hm0 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1
      have h4m := Nat.mul_le_mul_left m h4
      exact Finset.mem_Icc.mpr ⟨hm0, by omega⟩)
    simp only [Nat.card_Icc] at hz
    omega

/-- A power of two can appear only at its prescribed index. -/
private theorem power_index {a : ℕ → ℕ} (ha : Rule a) (n : ℕ) (hn : 0 < n)
    (hp : ∃ j, a n = 2 ^ j) : a n = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨r, hlo, hhi⟩ := gap n hn
    rcases hlo.eq_or_lt with he | hlo
    · exact he ▸ ha.1 r
    obtain ⟨m, hm, haN⟩ := ha.2 r n hlo hhi
    let L := (2 : ℕ) ^ r
    let k := n - L
    have hLpos : 0 < L := Nat.pow_pos (by decide)
    have htop : n < 2 * L := by simpa [L, pow_succ, Nat.mul_comm] using hhi
    have hbottom : L < n := hlo
    have hk : 0 < k := by dsimp [k]; omega
    have hkn : k < n := by dsimp [k]; omega
    have hkL : k < L := by dsimp [k]; omega
    have hL : 1 < L := by omega
    change a n = m * a k at haN
    obtain ⟨j, hj⟩ := hp
    have hexact : m * a k = 2 ^ j := haN.symm.trans hj
    obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show a k ∣ 2 ^ j from ⟨m, by simpa [Nat.mul_comm] using hexact.symm⟩)
    have ht : a k = k := ih k hkn hk ⟨b, hb⟩
    have hkPow : k = 2 ^ b := ht.symm.trans hb
    obtain ⟨d, _, hd⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show m ∣ 2 ^ j from ⟨a k, hexact.symm⟩)
    have hb_lt : b < r := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
      simpa only [← hkPow] using hkL
    have h2k : 2 * k ≤ L := by
      rw [hkPow, Nat.mul_comm, ← pow_succ]
      exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
    have hcases : k = 1 ∨ k = 2 ∨ (4 ≤ k ∧ 2 * k ≤ L) := by
      rcases b with _ | _ | b
      · exact Or.inl (by simpa using hkPow)
      · exact Or.inr (Or.inl (by simpa using hkPow))
      · refine Or.inr (Or.inr ⟨?_, h2k⟩)
        rw [hkPow]
        change (2 : ℕ) ^ 2 ≤ 2 ^ (b + 1 + 1)
        exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
    have hOne : 1 ∈ used a n := mem_used.mpr
      ⟨1, by decide, by omega, by simpa using ha.1 0⟩
    have hTwo (h : 2 < L) : 2 ∈ used a n := mem_used.mpr
      ⟨2, by decide, by omega, by simpa using ha.1 1⟩
    have hcard : (used a n).card ≤ L + k - 1 := by
      have heq : n = L + k := by dsimp [k]; omega
      simpa only [← heq] using used_card_le a n
    obtain ⟨m', hm'lt, hm'⟩ := small_candidate (used a n) hL hk hkL hcard hOne hTwo hcases
    have hmle : m ≤ m' := hm.2 (by
      change candidate (used a n) (a k) m'
      rw [ht]
      exact hm')
    have hmlt : m < 2 * L := lt_of_le_of_lt hmle hm'lt
    have hdl : d < r + 1 := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
      simpa [← hd, pow_succ, L, Nat.mul_comm] using hmlt
    have hmL : m ≤ L := by
      rw [hd]
      exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
    have hfixed : a m = m := by simpa only [← hd] using ha.1 d
    have hused : m ∈ used a n := mem_used.mpr ⟨m, hm.1.1, by omega, hfixed⟩
    exact (hm.1.2.1 hused).elim

private theorem rule_inj {a : ℕ → ℕ} (ha : Rule a) : Set.InjOn a (Set.Ici 1) := by
  intro i hi j hj he
  have avoid {u v : ℕ} (hu : 0 < u) (hlt : u < v) (heq : a u = a v) : False := by
    obtain ⟨r, hlo, hhi⟩ := gap v (by omega)
    rcases hlo.eq_or_lt with hv | hlo
    · have hval : a v = 2 ^ r := by rw [← hv, ha.1]
      have hf := power_index ha u hu ⟨r, heq.trans hval⟩
      omega
    · obtain ⟨m, hm, hvalue⟩ := ha.2 r v hlo hhi
      exact hm.1.2.2 (mem_used.mpr ⟨u, hu, hlt, heq.trans hvalue⟩)
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  rcases lt_trichotomy i j with h | h | h
  · exact (avoid (by omega) h he).elim
  · exact h
  · exact (avoid (by omega) h he.symm).elim

private theorem rule_surj {a : ℕ → ℕ} (ha : Rule a) : Set.SurjOn a (Set.Ici 1) (Set.Ici 1) := by
  intro x hx
  change 1 ≤ x at hx
  change ∃ i, 1 ≤ i ∧ a i = x
  by_contra! hMissing
  have hfresh (n : ℕ) : x ∉ used a n := by
    intro h
    obtain ⟨i, hi, _, he⟩ := mem_used.mp h
    exact hMissing i (by exact hi) he
  have hOne : a 1 = 1 := by simpa using ha.1 0
  let pos (r : ℕ) : ℕ := 2 ^ (r + 1) + 1
  have hpos (r : ℕ) : 1 ≤ pos r := Nat.succ_le_succ (Nat.zero_le _)
  have hbound (r : ℕ) : a (pos r) ≤ x := by
    have h2 : 2 ≤ (2 : ℕ) ^ (r + 1) :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ r + 1 by omega)
    have hhi : pos r < 2 ^ ((r + 1) + 1) := by
      change (2 : ℕ) ^ (r + 1) + 1 < 2 ^ ((r + 1) + 1)
      rw [show (2 : ℕ) ^ ((r + 1) + 1) = 2 ^ (r + 1) * 2 from Nat.pow_succ ..]
      omega
    obtain ⟨m, hm, hv⟩ := ha.2 (r + 1) (pos r) (Nat.lt_succ_self _) hhi
    have hs : pos r - 2 ^ (r + 1) = 1 := Nat.add_sub_cancel_left _ _
    have hel : Eligible a (pos r) (pos r - 2 ^ (r + 1)) x := by
      exact ⟨hx, hfresh _, by simpa [hs, hOne] using hfresh (pos r)⟩
    simpa [hs, hOne, hv] using hm.2 hel
  let f (r : ℕ) : Finset.Icc 1 x :=
    ⟨a (pos r), Finset.mem_Icc.mpr ⟨rule_pos ha _ (hpos r), hbound r⟩⟩
  have hinj : Function.Injective f := by
    intro r s h
    have he := rule_inj ha (hpos r) (hpos s) (congrArg Subtype.val h)
    have hp : (2 : ℕ) ^ (r + 1) = 2 ^ (s + 1) := by
      unfold pos at he
      omega
    have hexp := (Nat.pow_right_injective (by decide : 1 < (2 : ℕ))) hp
    omega
  let : Finite ℕ := Finite.of_injective f hinj
  exact not_finite ℕ

end A367408

/-- The recurrence exists and gives a bijection of the positive integers. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a367408.main := by
  exact ⟨⟨A367408.seq, A367408.seq_rule⟩, fun a ha =>
    ⟨fun _ h => A367408.rule_pos ha _ h, A367408.rule_inj ha, A367408.rule_surj ha⟩⟩
