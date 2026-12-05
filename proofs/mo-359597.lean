import OMAStatements.S_mo_359597

namespace OMA.S_mo_359597

private lemma coin_pos {k n a : ℕ} (h : a ∈ coins k n) : 0 < a :=
  Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers (Finset.mem_filter.mp h).2)

private lemma split_coin {k n a : ℕ} (h : a ∈ coins k n) (ha : 1 < a) :
    ∃ b c, c ∈ coins k n ∧ b ∈ coins k n ∧ b + c = a := by
  obtain ⟨hl, hs⟩ := Finset.mem_filter.mp h
  have han := Finset.mem_range.mp hl
  let p := a.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  obtain ⟨b, hb⟩ := Nat.minFac_dvd a
  change a = p * b at hb
  have hp2 := hp.two_le
  have hbp : 0 < b := by by_contra! h0; simp_all
  have hpk := Nat.mem_smoothNumbers'.mp hs p hp ⟨b, hb⟩
  have hbs := Nat.mem_smoothNumbers_of_dvd hs (show b ∣ a from ⟨p, by simpa [mul_comm] using hb⟩)
  have hcs := Nat.mul_mem_smoothNumbers (Nat.mem_smoothNumbers_of_lt (show 0 < p-1 by omega)
    (show p-1 < k+1 by omega)) hbs
  have hble : b ≤ p*b := Nat.le_mul_of_pos_left _ hp.pos
  have hsum : b + (p-1)*b = a := by rw [hb, Nat.sub_mul]; simp; omega
  have hm : ∀ x, x ≤ a → x ∈ Nat.smoothNumbers (k+1) → x ∈ coins k n :=
    fun x hx hs' => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hs'⟩
  exact ⟨b, (p-1)*b, hm _ (by omega) hcs, hm _ (by omega) hbs, hsum⟩

private lemma length_le_total {k n : ℕ} (L : List ℕ) (H : ∀ a ∈ L, a ∈ coins k n) :
    L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hp := coin_pos (H a (by simp))
    have ht := ih (fun x hx => H x (by simp [hx]))
    simp only [List.length_cons, List.sum_cons]
    omega

private lemma extend {k n : ℕ} (L : List ℕ) (H : ∀ a ∈ L, a ∈ coins k n)
    (h : L.length < L.sum) :
    ∃ R : List ℕ, (∀ a ∈ R, a ∈ coins k n) ∧ R.length = L.length + 1 ∧ R.sum = L.sum := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    have hA := H a (by simp)
    have ht : ∀ x ∈ L, x ∈ coins k n := fun x hx => H x (by simp [hx])
    by_cases ha : 1 < a
    · obtain ⟨b,c,hc,hb,he⟩ := split_coin hA ha
      refine ⟨b::c::L, ?_, by simp, ?_⟩
      · simpa [hb,hc] using ht
      · simp only [List.sum_cons]; omega
    · simp only [List.length_cons, List.sum_cons] at h
      obtain ⟨R,hR,hlen,hs⟩ := ih ht (by omega)
      exact ⟨a::R, by simpa [hA] using hR, by simp [hlen], by simp [hs]⟩

private lemma cost_iff (k n t i : ℕ) :
    minTerms k n t ≤ i ↔ ∃ L : List ℕ,
      (∀ a ∈ L, a ∈ coins k n) ∧ L.length ≤ i ∧ L.sum = t := by
  induction t using Nat.strong_induction_on generalizing i with
  | h t ih =>
    cases t with
    | zero => exact ⟨fun _ => ⟨[], by simp, by simp, by simp⟩, fun _ => by simp [minTerms]⟩
    | succ t =>
      rw [minTerms, Finset.inf_le_iff (ENat.coe_lt_top i)]
      constructor
      · rintro ⟨j, -, hj⟩
        split at hj
        next ha =>
          cases i with
          | zero => simp at hj
          | succ i =>
            have hji : minTerms k n j ≤ i := by
              rw [Nat.cast_succ, ENat.add_le_add_iff_right (by simp)] at hj
              exact hj
            obtain ⟨L, hL, hl, hs⟩ := (ih j j.isLt i).mp hji
            exact ⟨(t+1-j.val)::L, by simpa [ha] using hL, by simpa using hl, by
              simp only [List.sum_cons, hs]; omega⟩
        next => simp at hj
      · rintro ⟨L,hL,hl,hs⟩
        cases L with
        | nil => simp at hs
        | cons a L =>
          have hA := hL a (by simp)
          have hp := coin_pos hA
          simp only [List.sum_cons] at hs
          simp only [List.length_cons] at hl
          let j : Fin (t+1) := ⟨L.sum, by omega⟩
          have he : t+1-j.val = a := by dsimp [j]; omega
          refine ⟨j, Finset.mem_univ _, ?_⟩
          simp only [he, hA, if_true]
          have hj := (ih j j.isLt L.length).mpr ⟨L, fun x hx => hL x (by simp [hx]), le_rfl, rfl⟩
          calc
            minTerms k n j + 1 ≤ (L.length : ℕ∞) + 1 := by gcongr
            _ ≤ (i : ℕ∞) := by exact_mod_cast hl

end OMA.S_mo_359597

open OMA.S_mo_359597

theorem OMA.solution : type_of% @OMA.S_mo_359597.main := by
  classical
  intro k n i
  unfold sumsetBelow
  congr 1
  ext t
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨L,hL,rfl,rfl⟩
    exact ⟨(cost_iff ..).mpr ⟨L,hL,le_rfl,rfl⟩, length_le_total L hL⟩
  · rintro ⟨hc,hi⟩
    obtain ⟨L,hL,hl,hs⟩ := (cost_iff ..).mp hc
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hl
    rw [hd] at hi ⊢
    clear hd hl hc i
    induction d with
    | zero => exact ⟨L,hL,by simp,hs⟩
    | succ d ih =>
      obtain ⟨R,hR,hr,hr'⟩ := ih (by omega)
      obtain ⟨Q,hQ,hq,hq'⟩ := extend R hR (by omega)
      exact ⟨Q,hQ,by omega,hq'.trans hr'⟩
