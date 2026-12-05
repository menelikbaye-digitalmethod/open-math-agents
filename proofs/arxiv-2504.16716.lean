import OMAStatements.S_arxiv_2504_16716
import Mathlib

open OMA.S_arxiv_2504_16716

namespace OMA.P_arxiv_2504_16716

lemma card_mult (l a : ℕ) (hl : 0 < l) (hd : a ∣ l) :
    ((Finset.Ioo 0 l).filter (fun k => a ∣ k)).card = l / a - 1 := by
  have h1 := Nat.Ioc_filter_dvd_card_eq_div l a
  have h2 : (Finset.Ioc 0 l).filter (fun k => a ∣ k)
      = insert l ((Finset.Ioo 0 l).filter (fun k => a ∣ k)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ioo]
    constructor
    · rintro ⟨⟨h0, hx⟩, hdx⟩
      rcases Nat.lt_or_eq_of_le hx with h | h
      · exact Or.inr ⟨⟨h0, h⟩, hdx⟩
      · exact Or.inl h
    · rintro (h | ⟨⟨h0, h⟩, hdx⟩)
      · subst h; exact ⟨⟨hl, le_refl _⟩, hd⟩
      · exact ⟨⟨h0, h.le⟩, hdx⟩
  rw [h2, Finset.card_insert_of_notMem (by simp)] at h1
  omega

lemma lcm_pair_eq (l x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hxl : x ∣ l) (hyl : y ∣ l)
    (hc : Nat.Coprime (l / x) (l / y)) : Nat.lcm x y = l := by
  have hL : Nat.lcm x y ∣ l := Nat.lcm_dvd hxl hyl
  obtain ⟨c, hcl⟩ := hL
  have hLpos : 0 < Nat.lcm x y := Nat.lcm_pos hx hy
  obtain ⟨u, hu⟩ := Nat.dvd_lcm_left x y
  obtain ⟨v, hv⟩ := Nat.dvd_lcm_right x y
  have hwx : l / x = u * c := by
    rw [hcl, hu, mul_assoc, Nat.mul_div_cancel_left _ hx]
  have hwy : l / y = v * c := by
    rw [hcl, hv, mul_assoc, Nat.mul_div_cancel_left _ hy]
  have hc1 : c ∣ Nat.gcd (l / x) (l / y) :=
    Nat.dvd_gcd (by rw [hwx]; exact Dvd.intro_left _ rfl) (by rw [hwy]; exact Dvd.intro_left _ rfl)
  rw [hc] at hc1
  have : c = 1 := Nat.dvd_one.mp hc1
  rw [hcl, this, mul_one]

end OMA.P_arxiv_2504_16716

open OMA.P_arxiv_2504_16716

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_16716.main := by
  intro n a hn hpos hsum hcop
  set l := Finset.univ.lcm a with hl
  have hdvd : ∀ i, a i ∣ l := fun i => Finset.dvd_lcm (Finset.mem_univ i)
  have hlpos : 0 < l := by
    rw [Nat.pos_iff_ne_zero, hl, Ne, Finset.lcm_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, not_exists]
    intro i; exact (hpos i).ne'
  -- sum of weights
  have hw : ∑ i, l / a i = l := by
    have : ∑ i, ((l / a i : ℕ) : ℚ) = (l : ℚ) := by
      have e : ∀ i, ((l / a i : ℕ) : ℚ) = (l : ℚ) * (1 / (a i : ℚ)) := by
        intro i
        rw [Nat.cast_div (hdvd i) (by exact_mod_cast (hpos i).ne')]
        ring
      simp_rw [e]
      rw [← Finset.mul_sum, hsum, mul_one]
    exact_mod_cast this
  have hw1 : ∀ i, 1 ≤ l / a i := fun i =>
    (Nat.one_le_div_iff (hpos i)).mpr (Nat.le_of_dvd hlpos (hdvd i))
  have hsub : ∑ i, (l / a i - 1) + n = l := by
    have : ∑ i : Fin n, (l / a i - 1) + ∑ i : Fin n, 1 = ∑ i, l / a i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have := hw1 i
      omega
    simpa [hw] using this
  -- the complement is a disjoint union
  set S := Finset.Ioo 0 l with hS
  have hunion : S.filter (fun k => ¬ ∀ i, ¬ a i ∣ k)
      = Finset.univ.biUnion (fun i => S.filter (fun k => a i ∣ k)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, not_forall,
      not_not]
    constructor
    · rintro ⟨hk, i, hi⟩; exact ⟨i, hk, hi⟩
    · rintro ⟨i, hk, hi⟩; exact ⟨hk, i, hi⟩
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ j ∈ (Finset.univ : Finset (Fin n)), i ≠ j →
      Disjoint (S.filter (fun k => a i ∣ k)) (S.filter (fun k => a j ∣ k)) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro k hki hkj
    simp only [hS, Finset.mem_filter, Finset.mem_Ioo] at hki hkj
    have hL := lcm_pair_eq l (a i) (a j) (hpos i) (hpos j) (hdvd i) (hdvd j) (hcop i j hij)
    have : l ∣ k := by rw [← hL]; exact Nat.lcm_dvd hki.2 hkj.2
    have := Nat.le_of_dvd hki.1.1 this
    omega
  have hcardU : (S.filter (fun k => ¬ ∀ i, ¬ a i ∣ k)).card = ∑ i, (l / a i - 1) := by
    rw [hunion, Finset.card_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro i _
    exact card_mult l (a i) hlpos (hdvd i)
  have hS' : S.card = l - 1 := by rw [hS, Nat.card_Ioo, Nat.sub_zero]
  have htot := Finset.card_filter_add_card_filter_not (s := S) (fun k => ∀ i, ¬ a i ∣ k)
  rw [hcardU, hS'] at htot
  omega
