import OMAReductions.R_OeisA160324_conjecture3_R1
import Mathlib

namespace OMA.P89A160324
open Finset

/-- The exponent of a triple. -/
def s (t : ℕ × ℕ × ℕ) : ℕ := t.1 ^ 2 + OeisA160324.pentagonal t.2.1 + OeisA160324.hexagonal t.2.2

/-- The index box. -/
irreducible_def T : Finset (ℕ × ℕ × ℕ) := range 142 ×ˢ (range 142 ×ˢ range 142)

def SA : ℕ := ∑ x ∈ range 142, 2 ^ (22 * x ^ 2)
def SB : ℕ := ∑ y ∈ range 142, 2 ^ (22 * OeisA160324.pentagonal y)
def SC : ℕ := ∑ z ∈ range 142, 2 ^ (22 * OeisA160324.hexagonal z)

irreducible_def Pr : ℕ := ∑ t ∈ T, 2 ^ (22 * s t)

lemma pent_ge (y : ℕ) : y ^ 2 ≤ OeisA160324.pentagonal y := by
  unfold OeisA160324.pentagonal OeisA160324.polygonalNumber
  have h1 : y * (y - 1) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_pred_self y)
  have h2 := Nat.div_add_mod (y * (y - 1)) 2
  rcases y with _ | y
  · simp
  · simp only [Nat.add_sub_cancel] at h1 h2 ⊢
    show (y + 1) ^ 2 ≤ 3 * ((y + 1) * y / 2) + (y + 1)
    nlinarith

lemma hex_ge (z : ℕ) : z ^ 2 ≤ OeisA160324.hexagonal z := by
  unfold OeisA160324.hexagonal OeisA160324.polygonalNumber
  have h1 : z * (z - 1) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_pred_self z)
  have h2 := Nat.div_add_mod (z * (z - 1)) 2
  rcases z with _ | z
  · simp
  · simp only [Nat.add_sub_cancel] at h1 h2 ⊢
    show (z + 1) ^ 2 ≤ 4 * ((z + 1) * z / 2) + (z + 1)
    nlinarith

lemma bounds {t : ℕ × ℕ × ℕ} {n : ℕ} (h : s t = n) :
    t.1 ^ 2 ≤ n ∧ t.2.1 ^ 2 ≤ n ∧ t.2.2 ^ 2 ≤ n := by
  have := pent_ge t.2.1; have := hex_ge t.2.2
  unfold s at h; refine ⟨by omega, by omega, by omega⟩

lemma lt_of_sq {x n : ℕ} (h : x ^ 2 ≤ n) (hn : n ≤ 20000) : x < 142 := by
  by_contra hc; push_neg at hc; nlinarith

lemma lt_sqrt {x n : ℕ} (h : x ^ 2 ≤ n) : x < n.sqrt + 2 := by
  have := Nat.le_sqrt'.2 h; omega

lemma a_eq_card (n : ℕ) (hn : n ≤ 20000) : OeisA160324.a n = (T.filter (fun t => s t = n)).card := by
  have h1 : OeisA160324.a n = ((range (n.sqrt + 2) ×ˢ (range (n.sqrt + 2) ×ˢ range (n.sqrt + 2))).filter
      (fun t => s t = n)).card := by
    rw [Finset.card_filter]
    simp only [OeisA160324.a, Finset.sum_product, s]
    rfl
  rw [h1]
  apply congrArg Finset.card
  ext t
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, T_def]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨b1, b2, b3⟩ := bounds h
    exact ⟨⟨lt_of_sq b1 hn, lt_of_sq b2 hn, lt_of_sq b3 hn⟩, h⟩
  · rintro ⟨-, h⟩
    obtain ⟨b1, b2, b3⟩ := bounds h
    exact ⟨⟨lt_sqrt b1, lt_sqrt b2, lt_sqrt b3⟩, h⟩

lemma prod_eq : SA * SB * SC = Pr := by
  rw [SA, SB, Finset.sum_mul_sum, Finset.sum_mul]
  simp_rw [Finset.sum_mul, SC, Finset.mul_sum]
  simp only [Pr_def, T_def, Finset.sum_product, s, mul_add, pow_add]

lemma card_T : T.card < 2 ^ 22 := by
  simp [T_def, Finset.card_product]

lemma extract (n : ℕ) : Pr / 2 ^ (22 * n) % 2 ^ 22 = (T.filter (fun t => s t = n)).card := by
  set P := 2 ^ (22 * n) with hP
  have hPpos : 0 < P := by positivity
  set E := T.filter (fun t => s t = n)
  set F := T.filter (fun t => s t < n)
  set G := T.filter (fun t => ¬ s t < n ∧ ¬ s t = n)
  have hsplit : Pr = (∑ t ∈ F, 2 ^ (22 * s t)) + (∑ t ∈ E, 2 ^ (22 * s t)) + ∑ t ∈ G, 2 ^ (22 * s t) := by
    rw [Pr_def, ← Finset.sum_filter_add_sum_filter_not T (fun t => s t < n)]
    rw [← Finset.sum_filter_add_sum_filter_not (T.filter (fun t => ¬ s t < n)) (fun t => s t = n)]
    simp only [Finset.filter_filter, F, E, G, add_assoc]
    congr 2
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      apply Finset.filter_congr; intro t _; constructor
      · rintro ⟨-, h⟩; exact h
      · intro h; exact ⟨by omega, h⟩
  have hE : (∑ t ∈ E, 2 ^ (22 * s t)) = E.card * P := by
    rw [Finset.sum_congr rfl (g := fun _ => P), Finset.sum_const, smul_eq_mul]
    intro t ht; rw [(Finset.mem_filter.1 ht).2]
  have hG : (∑ t ∈ G, 2 ^ (22 * s t)) = P * (2 ^ 22 * ∑ t ∈ G, 2 ^ (22 * (s t - (n + 1)))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    have h := (Finset.mem_filter.1 ht).2
    rw [hP, ← pow_add, ← pow_add]; congr 1; omega
  have hF : (∑ t ∈ F, 2 ^ (22 * s t)) < P := by
    have h1 : 2 ^ 22 * (∑ t ∈ F, 2 ^ (22 * s t)) ≤ F.card * P := by
      rw [Finset.mul_sum]
      calc (∑ t ∈ F, 2 ^ 22 * 2 ^ (22 * s t)) ≤ ∑ _t ∈ F, P := by
            apply Finset.sum_le_sum; intro t ht
            have h := (Finset.mem_filter.1 ht).2
            rw [hP, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = F.card * P := by rw [Finset.sum_const, smul_eq_mul]
    have h2 : F.card < 2 ^ 22 := lt_of_le_of_lt (Finset.card_filter_le _ _) card_T
    have h3 : F.card * P < 2 ^ 22 * P := Nat.mul_lt_mul_of_pos_right h2 hPpos
    by_contra hc; push_neg at hc
    have : 2 ^ 22 * P ≤ 2 ^ 22 * (∑ t ∈ F, 2 ^ (22 * s t)) := Nat.mul_le_mul_left _ hc
    omega
  have hEc : E.card < 2 ^ 22 := lt_of_le_of_lt (Finset.card_filter_le _ _) card_T
  rw [hsplit, hE, hG]
  have : (∑ t ∈ F, 2 ^ (22 * s t)) + E.card * P + P * (2 ^ 22 * ∑ t ∈ G, 2 ^ (22 * (s t - (n + 1))))
      = (∑ t ∈ F, 2 ^ (22 * s t)) + P * (E.card + 2 ^ 22 * ∑ t ∈ G, 2 ^ (22 * (s t - (n + 1)))) := by ring
  rw [this, Nat.add_mul_div_left _ _ hPpos, Nat.div_eq_of_lt hF, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hEc]

def W : List ℕ := [0, 0, 9, 1, 6, 16, 36, 50, 37, 66, 82, 167, 121, 162, 236, 226, 276, 302, 446, 478, 532, 457, 586, 677, 521, 666, 852, 976, 877, 1006, 1046, 1277, 1381, 1857, 1556, 1507, 1657, 1832, 1732, 2336, 2299, 2007, 2677, 2326, 2117, 2591, 2502, 2516, 2592, 3106, 3557, 3152, 3971, 3652, 4301, 3421, 4527, 3547, 4917, 4686, 4111, 4587, 4496, 5427, 5461, 6407, 5329, 6571, 6956, 5966, 6802, 6037, 7166, 7012, 6841, 8342, 6641, 7607, 8816, 8507, 9812, 8321, 8332, 10377, 9697, 10736, 10412, 9376, 10041, 10362, 10687, 12056, 10271, 9922, 9816, 12427, 12512, 12771, 10986, 11737, 14696]

theorem check : ∀ k < 101, 0 < k → W.getD k 0 ≤ 20000 ∧ (SA * SB * SC) / 2 ^ (22 * W.getD k 0) % 2 ^ 22 = k := by
  decide +kernel

end OMA.P89A160324

theorem OMA.solution : OMA.R_OeisA160324_conjecture3_R1.H1 := by
  intro k hk1 hk2
  obtain ⟨h1, h2⟩ := OMA.P89A160324.check k (by omega) hk1
  refine ⟨_, h1, ?_⟩
  rw [OMA.P89A160324.a_eq_card _ h1, ← OMA.P89A160324.extract, ← OMA.P89A160324.prod_eq, h2]
