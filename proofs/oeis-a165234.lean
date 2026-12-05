import OMAStatements.S_oeis_a165234
import Mathlib

open Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a165234.main := by
  intro hP n hn
  obtain ⟨q, hqn, hq⟩ := Nat.exists_infinite_primes (2 * n ^ 2 + 1)
  haveI := Fact.mk hq
  have hq1 : q - 1 ≠ 0 := by have := hq.two_le; omega
  let M : ℕ := ∏ l ∈ ((range (n + q + 1)).filter Nat.Prime).erase q, l
  have hM0 : (M : ZMod q) ≠ 0 := fun h0 => by
    rw [CharP.cast_eq_zero_iff (ZMod q) q] at h0
    obtain ⟨l, hl, hd⟩ := Prime.exists_mem_finset_dvd hq.prime h0
    rw [mem_erase, mem_filter] at hl
    exact hl.1 ((Nat.prime_dvd_prime_iff_eq hq hl.2.2).1 hd).symm
  have hMd : ∀ l, l.Prime → l ≤ n + q → l ≠ q → l ∣ M := fun l hl hle hne =>
    dvd_prod_of_mem _ (mem_erase.2 ⟨hne, mem_filter.2 ⟨mem_range.2 (by omega), hl⟩⟩)
  have hy (c : ℕ) : ((c * M ^ (q - 1) : ℕ) : ZMod q) = c := by
    rw [Nat.cast_mul, Nat.cast_pow, ZMod.pow_card_sub_one_eq_one hM0, mul_one]
  have inj {a b : ℕ} (ha : a < q) (hb : b < q) (h : (a : ZMod q) = b) : a = b := by
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  let H : Finset ℕ := (range n).image (2 * · ^ 2) ∪
    ((range q).erase (2 * n ^ 2)).image (· * M ^ (q - 1))
  have hmem : ∀ z ∈ H, (∃ x < n, z = 2 * x ^ 2) ∨ (∃ c < q, c ≠ 2 * n ^ 2 ∧ z = c * M ^ (q - 1)) := by
    intro z hz; simp only [H, mem_union, mem_image, mem_range, mem_erase] at hz
    rcases hz with ⟨x, hx, rfl⟩ | ⟨c, ⟨hc, hcq⟩, rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨c, hcq, hc, rfl⟩
  have hcard : H.card ≤ n + q := (card_union_le _ _).trans (add_le_add
    (card_image_le.trans (card_range n).le)
    (card_image_le.trans (card_erase_le.trans (card_range q).le)))
  have adm : ∀ l, l.Prime → ∃ r : ℕ, ∀ x ∈ H, ¬ l ∣ r + x := by
    intro l hl; haveI := Fact.mk hl
    suffices ∃ a : ZMod l, ∀ z ∈ H, a + z ≠ 0 by
      obtain ⟨a, ha⟩ := this
      refine ⟨a.val, fun z hz hd => ha z hz ?_⟩
      simpa [ZMod.natCast_zmod_val] using (CharP.cast_eq_zero_iff (ZMod l) l _).2 hd
    by_cases hlq : l = q
    · subst l; refine ⟨-((2 * n ^ 2 : ℕ) : ZMod q), fun z hz h0 => ?_⟩
      rcases hmem z hz with ⟨x, hx, rfl⟩ | ⟨c, hcq, hc, rfl⟩
      · have := Nat.pow_lt_pow_left hx two_ne_zero
        have := inj (a := 2 * x ^ 2) (b := 2 * n ^ 2) (by omega) (by omega) (by linear_combination h0)
        omega
      · rw [hy] at h0; exact hc (inj hcq (by omega) (by linear_combination h0))
    by_cases hle : l ≤ n + q
    · have hz2 : ∀ z ∈ H, ∃ x : ℕ, (z : ZMod l) = 2 * (x : ZMod l) ^ 2 := fun z hz => by
        rcases hmem z hz with ⟨x, _, rfl⟩ | ⟨c, _, _, rfl⟩
        · exact ⟨x, by push_cast; ring⟩
        · refine ⟨0, ?_⟩
          rw [(CharP.cast_eq_zero_iff (ZMod l) l _).2
            (dvd_mul_of_dvd_right (dvd_pow (hMd l hl hle hlq) hq1) c)]; simp
      by_cases h2 : l = 2
      · subst l; refine ⟨1, fun z hz h0 => ?_⟩
        obtain ⟨x, hx⟩ := hz2 z hz
        rw [hx, show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero] at h0
        exact one_ne_zero h0
      · have hchar : ringChar (ZMod l) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
        obtain ⟨d, hd⟩ := FiniteField.exists_nonsquare hchar
        refine ⟨-(2 * d), fun z hz h0 => ?_⟩
        obtain ⟨x, hx⟩ := hz2 z hz; rw [hx] at h0
        rcases mul_eq_zero.1 (show (2 : ZMod l) * (d - x ^ 2) = 0 by linear_combination -h0) with h4 | h4
        · exact Ring.two_ne_zero hchar h4
        · exact hd ⟨x, by rw [sub_eq_zero.1 h4, sq]⟩
    · have : ∃ a : ZMod l, a ∉ H.image (fun z : ℕ => -(z : ZMod l)) := by
        by_contra hc; push_neg at hc
        have h1 := (card_le_card (s := univ) fun a _ => hc a).trans card_image_le
        rw [card_univ, ZMod.card] at h1; omega
      obtain ⟨a, ha⟩ := this
      exact ⟨a, fun z hz h0 => ha (mem_image.2 ⟨z, hz, (eq_neg_of_add_eq_zero_left h0).symm⟩)⟩
  obtain ⟨p, hp, hqp⟩ := (hP H adm).exists_gt q
  have hx : ∀ x < n, (2 * x ^ 2 + p).Prime := fun x hx => by
    rw [add_comm]; exact hp _ (mem_union_left _ (mem_image.2 ⟨x, mem_range.2 hx, rfl⟩))
  refine ⟨p, by simpa using hx 0 (by omega), hx, fun hpr => ?_⟩
  obtain ⟨c, hcq, hc0⟩ : ∃ c < q, ((p + c : ℕ) : ZMod q) = 0 :=
    ⟨(q - p % q) % q, Nat.mod_lt _ hq.pos, by
      rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt p hq.pos).le,
        ZMod.natCast_self, ZMod.natCast_mod]; ring⟩
  by_cases hc : c = 2 * n ^ 2
  · have := (Nat.prime_dvd_prime_iff_eq hq hpr).1
      ((CharP.cast_eq_zero_iff (ZMod q) q _).1 (by rwa [add_comm, ← hc]))
    omega
  · have hd : q ∣ p + c * M ^ (q - 1) := (CharP.cast_eq_zero_iff (ZMod q) q _).1
      (by rwa [Nat.cast_add, hy, ← Nat.cast_add])
    have := (Nat.prime_dvd_prime_iff_eq hq (hp _ (mem_union_right _
      (mem_image.2 ⟨c, mem_erase.2 ⟨hc, mem_range.2 hcq⟩, rfl⟩)))).1 hd
    omega
