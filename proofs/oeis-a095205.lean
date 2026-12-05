import OMAStatements.S_oeis_a095205
import Mathlib

open OMA.S_oeis_a095205

private abbrev T : ℕ := 1023456789

private lemma digitSmall {k i : ℕ} (h : i ∈ decDigits k) : i < 10 := by
  by_cases hk : k = 0
  · simp [decDigits, hk] at h
    omega
  · exact Nat.digits_lt_base (by decide : 1 < 10) (by simpa [decDigits, hk] using h)

private lemma digitSub (k : ℕ) : decDigits k ⊆ List.range 10 := fun _ hi => List.mem_range.mpr (digitSmall hi)

private lemma lenSmall {k : ℕ} (hk : k ≤ T) : (decDigits k).length ≤ 10 := by
  by_cases hz : k = 0
  · simp [decDigits, hz]
  · rw [decDigits, if_neg hz, Nat.length_digits _ _ (by decide) hz]
    have h : k < 10 ^ 10 := lt_of_le_of_lt hk (by decide)
    have := Nat.log_lt_of_lt_pow hz h
    omega

private lemma fadd (l : List ℕ) (k i : ℕ) : freq (l ++ [k]) i = freq l i + (decDigits k).count i := by simp [freq]

private lemma digitGood {l : List ℕ} {k : ℕ} (h : Allowed l) (ha : Allowed (l ++ [k])) (hk : k ≤ T) : (decDigits k).Nodup := by
  by_cases hall : List.range 10 ⊆ decDigits k
  · have hs := List.Nodup.subperm List.nodup_range hall
    have hp := hs.perm_of_length_le (by simpa using lenSmall hk)
    exact hp.nodup_iff.mp List.nodup_range
  · obtain ⟨j, hj, hab⟩ : ∃ j ∈ List.range 10, j ∉ decDigits k := by
      by_contra! hn
      exact hall (fun _ hj => hn _ hj)
    have hj' := List.mem_range.mp hj
    have hz := List.count_eq_zero.mpr hab
    apply List.nodup_iff_count_le_one.mpr
    intro i
    by_cases hi : i ∈ decDigits k
    · have hi' := digitSmall hi
      rcases lt_trichotomy i j with hij|hij|hij
      · have h1 := h i j hij (by omega)
        have h2 := ha i j hij (by omega)
        simp only [fadd] at h2
        omega
      · subst i
        omega
      · have h1 := h j i hij (by omega)
        have h2 := ha j i hij (by omega)
        simp only [fadd] at h2
        omega
    · simp [List.count_eq_zero.mpr hi]

private lemma tc (i : ℕ) (hi : i ≤ 9) : (decDigits T).count i = 1 := by
  have e : decDigits T = [9,8,7,6,5,4,3,2,0,1] := by norm_num [T, decDigits, Nat.digits, Nat.digitsAux]
  rw [e]
  interval_cases i <;> decide

private lemma candidate {l : List ℕ} (h : Allowed l) (ht : T ∉ l) : Admissible l T := by
  refine ⟨ht, fun i j hij hj => ?_⟩
  have := h i j hij hj
  simp only [fadd, tc j hj, tc i (by omega)]
  omega

private lemma stepOk {l : List ℕ} (h : Allowed l) (ht : T ∉ l) : Admissible l (OMA.S_oeis_a095205.next l) ∧ OMA.S_oeis_a095205.next l ≤ T := by
  classical
  have ex := Exists.intro T (candidate h ht)
  simp only [OMA.S_oeis_a095205.next, dif_pos ex]
  exact ⟨Nat.find_spec ex, Nat.find_min' ex (candidate h ht)⟩

private lemma appendN {l : List ℕ} {k : ℕ} (hn : l.Nodup) (hm : k ∉ l) : (l ++ [k]).Nodup := by
  simp [List.nodup_append, hn]
  rintro _ ha rfl
  exact hm ha

private lemma inv {n : ℕ} (ht : T ∉ terms n) : Allowed (terms n) ∧ (terms n).Nodup ∧ ∀ k ∈ terms n, (decDigits k).Nodup := by
  induction n with
  | zero => simp [terms, Allowed, freq]
  | succ n ih =>
    rw [terms] at ht ⊢
    have h0 : T ∉ terms n := fun hm => ht (List.mem_append_left _ hm)
    obtain ⟨ha, hn, hg⟩ := ih h0
    obtain ⟨⟨hm, hb⟩, hle⟩ := stepOk ha h0
    refine ⟨hb, appendN hn hm, ?_⟩
    intro k hk
    rcases List.mem_append.mp hk with hk|hk
    · exact hg k hk
    · simp only [List.mem_singleton] at hk
      subst k
      exact digitGood ha hb hle

private lemma goodFinite : Finite {k : ℕ // (decDigits k).Nodup} := by
  apply Finite.of_injective (β := Fin (10^10)) (fun k => ⟨k.val, ?_⟩)
  · intro x y h
    exact Subtype.ext (congrArg Fin.val h)
  · have h := k.property.length_le_of_subset (digitSub k.val)
    simp only [List.length_range] at h
    by_cases hz : k.val = 0
    · simp [hz]
    · simp only [decDigits, if_neg hz] at h
      exact lt_of_lt_of_le (Nat.lt_base_pow_length_digits (by decide : 1 < 10)) (Nat.pow_le_pow_right (by decide) h)

private lemma bound {l : List ℕ} (hn : l.Nodup) (hg : ∀ k ∈ l, (decDigits k).Nodup) : l.length ≤ d := by
  let := goodFinite
  let f : Fin l.length → {k : ℕ // (decDigits k).Nodup} := fun i => ⟨l.get i, hg _ (List.get_mem ..)⟩
  have hf : Function.Injective f := fun i j he => hn.get_inj_iff.mp (congrArg Subtype.val he)
  simpa [d] using Nat.card_le_card_of_injective f hf

private lemma tlen (n : ℕ) : (terms n).length = n := by induction n <;> simp_all [terms]

private lemma memIndex {n k : ℕ} (h : k ∈ terms n) : ∃ m, a m = k := by
  induction n with
  | zero => simp [terms] at h
  | succ n ih =>
    rw [terms] at h
    rcases List.mem_append.mp h with h|h
    · exact ih h
    · exact ⟨n, (List.mem_singleton.mp h).symm⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a095205.main := by
  classical
  constructor
  · apply memIndex (n := d+1)
    by_contra h
    obtain ⟨_,hn,hg⟩ := inv h
    have hb := bound hn hg
    rw [tlen] at hb
    omega
  · intro m hm
    change OMA.S_oeis_a095205.next (terms m) = T at hm
    have he : ∃ k, Admissible (terms m) k := by
      by_contra hn
      simp [OMA.S_oeis_a095205.next, hn, T] at hm
    have hc := Nat.find_spec he
    rw [OMA.S_oeis_a095205.next, dif_pos he] at hm
    rw [hm] at hc
    obtain ⟨ha, hn, hg⟩ := inv hc.1
    have hb := bound (appendN hn hc.1) (by
      intro k hk
      rcases List.mem_append.mp hk with hk|hk
      · exact hg k hk
      · rw [List.mem_singleton.mp hk]
        exact digitGood ha hc.2 le_rfl)
    simp [tlen] at hb
    omega
