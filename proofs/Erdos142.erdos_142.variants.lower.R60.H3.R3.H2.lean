import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R3

namespace OMAStep142R60
open Finset
open scoped BigOperators Classical

private lemma ap_shift {t : Set ℕ} {l : ℕ∞} (c : ℕ) (h : t.IsAPOfLength l) :
    ((· + c) '' t).IsAPOfLength l := by
  obtain ⟨a, d, hc, heq⟩ := h
  refine ⟨a + c, d, by rw [← hc]; exact (add_left_injective c).encard_image t, ?_⟩
  rw [heq]; ext x; simp only [Set.mem_image, Set.mem_setOf_eq, smul_eq_mul]
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩; exact ⟨n, hn, by ring⟩
  · rintro ⟨n, hn, rfl⟩; exact ⟨a + n * d, ⟨n, hn, rfl⟩, by ring⟩

private lemma free_shift {S : Set ℕ} {l : ℕ∞} (c : ℕ) (hS : S.IsAPOfLengthFree l) :
    ((· + c) '' S).IsAPOfLengthFree l := by
  intro u hu ⟨a, d, hc, heq⟩
  by_contra hl; rw [not_le] at hl
  have hge : ∀ x ∈ u, c ≤ x := fun x hx => by obtain ⟨y, -, rfl⟩ := hu hx; dsimp; omega
  have hac := hge a (heq ▸ ⟨0, lt_trans (by norm_num : ((0 : ℕ) : ℕ∞) < 1) hl, by simp⟩)
  have hinj : Set.InjOn (· - c) u := fun x hx y hy h => by have := hge x hx; have := hge y hy; dsimp at h; omega
  refine absurd (hS ((· - c) '' u) (by rintro _ ⟨x, hx, rfl⟩; obtain ⟨y, hy, rfl⟩ := hu hx; simpa using hy)
    ⟨a - c, d, hc ▸ hinj.encard_image, ?_⟩) (not_le.mpr hl)
  rw [heq]; ext x; simp only [Set.mem_image, Set.mem_setOf_eq, smul_eq_mul]
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩; exact ⟨n, hn, by generalize n * d = m; omega⟩
  · rintro ⟨n, hn, rfl⟩; exact ⟨a + n * d, ⟨n, hn, rfl⟩, by generalize n * d = m; omega⟩

private lemma free_of_shift {A : Set ℕ} {l : ℕ∞} (c : ℕ) (h : ((· + c) '' A).IsAPOfLengthFree l) :
    A.IsAPOfLengthFree l :=
  fun _ hu hap => h _ (Set.image_mono hu) (ap_shift c hap)

private lemma r_mem (k N : ℕ) : ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧
    (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞) ∧ S.card = Erdos142.r k N := by
  have hne : Set.Nonempty {card S | (S : Finset ℕ) (_ : S ⊆ Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞))} :=
    ⟨0, ∅, empty_subset _, fun t ht ⟨_, _, hc, _⟩ => by
      have h0 : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht); subst h0; rw [← hc]; simp, rfl⟩
  have hb : BddAbove {card S | (S : Finset ℕ) (_ : S ⊆ Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞))} :=
    ⟨N, by rintro _ ⟨T, hT, -, rfl⟩; simpa using card_le_card hT⟩
  obtain ⟨S, hS, hf, h⟩ := Nat.sSup_mem hne hb; exact ⟨S, hS, hf, h⟩

theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R3.H2 := fun k N _ hN F _ hF0 => by
  obtain ⟨S, hS, hf, hc⟩ := r_mem k N
  let w : ℕ → ℝ := fun n => F n - F (n - 1)
  let At : ℕ → Finset ℕ := fun t => (S.filter fun s => N < s + t ∧ s + t ≤ 2 * N).image fun s => s + t - N
  have hsumA : ∀ t, ∑ n ∈ At t, w n = ∑ s ∈ S, if N < s + t ∧ s + t ≤ 2 * N then w (s + t - N) else 0 := fun t => by
    rw [sum_image fun a ha b hb h => by have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2; omega, sum_filter]
  have hinner : ∀ s ∈ S, ∑ t ∈ range (2 * N), (if N < s + t ∧ s + t ≤ 2 * N then w (s + t - N) else 0) =
      ∑ n ∈ Icc 1 N, w n := fun s hs => by
    have := mem_Icc.mp (hS hs); rw [← sum_filter]
    exact sum_nbij' (fun t => s + t - N) (fun n => n + N - s)
      (fun t ht => by simp at ht ⊢; omega) (fun n hn => by simp at hn ⊢; omega)
      (fun t ht => by simp at ht; omega) (fun n hn => by simp at hn; omega) (fun _ _ => rfl)
  have htotal : ∑ t ∈ range (2 * N), ∑ n ∈ At t, w n = (Erdos142.r k N : ℝ) * ∑ n ∈ Icc 1 N, w n := by
    rw [sum_congr rfl fun t _ => hsumA t, sum_comm, sum_congr rfl hinner, sum_const, nsmul_eq_mul, hc]
  obtain ⟨t, _, hmax⟩ := exists_max_image (range (2 * N)) (fun t => ∑ n ∈ At t, w n) ⟨0, mem_range.mpr (by omega)⟩
  have hA : At t ⊆ Icc 1 N := fun y hy => by
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hy; have := (mem_filter.mp hs).2; rw [mem_Icc]; omega
  have hAf : ((At t : Finset ℕ) : Set ℕ).IsAPOfLengthFree (k : ℕ∞) :=
    free_of_shift N fun u hu => free_shift t hf u <| hu.trans <| by
      rintro _ ⟨x, hx, rfl⟩; obtain ⟨s, hs, rfl⟩ := mem_image.mp (mem_coe.mp hx)
      have h := mem_filter.mp hs; exact ⟨s, h.1, by dsimp; omega⟩
  have hineq : (Erdos142.r k N : ℝ) * ∑ n ∈ Icc 1 N, w n ≤ (2 * N : ℝ) * ∑ n ∈ At t, w n := by
    calc _ = ∑ t' ∈ range (2 * N), ∑ n ∈ At t', w n := htotal.symm
      _ ≤ ∑ _ ∈ range (2 * N), ∑ n ∈ At t, w n := sum_le_sum hmax
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have tel : ∀ M, ∑ n ∈ Icc 1 M, w n = F M - F 0 := fun M => by
    induction M with | zero => simp | succ M ih => rw [sum_Icc_succ_top (by omega), ih]; dsimp [w]; simp
  refine ⟨(At t).image (· - 1), fun y hy => by
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hy; have := mem_Icc.mp (hA hm); rw [mem_range]; omega,
    free_of_shift 1 fun u hu => hAf u <| hu.trans <| by
      rintro _ ⟨x, hx, rfl⟩; obtain ⟨m, hm, rfl⟩ := mem_image.mp (mem_coe.mp hx)
      have := (mem_Icc.mp (hA hm)).1; simpa [Nat.sub_add_cancel this] using hm, ?_⟩
  rw [sum_image fun a ha b hb h => by have := (mem_Icc.mp (hA ha)).1; have := (mem_Icc.mp (hA hb)).1; omega]
  have hs : ∑ m ∈ At t, (F (m - 1 + 1) - F (m - 1)) = ∑ m ∈ At t, w m :=
    sum_congr rfl fun m hm => by simp [w, Nat.sub_add_cancel (mem_Icc.mp (hA hm)).1]
  rw [hs, show F N = ∑ n ∈ Icc 1 N, w n by linarith [tel N]]; exact hineq

end OMAStep142R60

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R3.H2 := OMAStep142R60.leaf
