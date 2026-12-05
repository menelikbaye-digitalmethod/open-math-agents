import OMAStatements.S_arxiv_2603_15830
import Mathlib

open Finset

private def emb (n : ℕ) [NeZero n] : ZMod n ↪ ℕ where
  toFun z := if z.val = 0 then n else z.val
  inj' x y h := by
    have hx := ZMod.val_lt x; have hy := ZMod.val_lt y
    dsimp only at h; split_ifs at h with h1 h2
    · exact ZMod.val_injective n (h1.trans h2.symm)
    · omega
    · omega
    · exact ZMod.val_injective n h

private lemma map_emb (n : ℕ) (hn : 0 < n) [NeZero n] :
    (univ : Finset (ZMod n)).map (emb n) = Icc 1 n := by
  ext m; simp only [mem_map, mem_univ, true_and, mem_Icc]
  refine ⟨?_, fun ⟨h1, h2⟩ => ⟨m, ?_⟩⟩
  · rintro ⟨z, rfl⟩; have := ZMod.val_lt z
    change 1 ≤ (if z.val = 0 then n else z.val) ∧ (if z.val = 0 then n else z.val) ≤ n
    split_ifs <;> omega
  · change (if (m : ZMod n).val = 0 then n else (m : ZMod n).val) = m
    by_cases hm : m = n
    · subst hm; simp
    · rw [ZMod.val_natCast_of_lt (by omega)]; split_ifs <;> omega

private def cls (n k : ℕ) [NeZero n] (a : ZMod n) : Finset (Finset (ZMod n)) :=
  (univ.powersetCard k).filter fun T => T.sum id = a

private lemma cls_eq (n k : ℕ) [NeZero n] (hk : Nat.Coprime k n) (b : ZMod n) :
    (cls n k b).card = (cls n k 0).card := by
  let d := b * (k : ZMod n)⁻¹
  have hkd : k • d = b := by
    rw [nsmul_eq_mul, mul_comm, mul_assoc, mul_comm _ (k : ZMod n),
      ZMod.coe_mul_inv_eq_one k hk, mul_one]
  have hsum (c : ZMod n) (T : Finset (ZMod n)) :
      (T.map (Equiv.addRight c).toEmbedding).sum id = T.sum id + T.card • c := by
    simp [sum_add_distrib]
  refine card_nbij' (fun T => T.map (Equiv.addRight (-d)).toEmbedding)
    (fun T => T.map (Equiv.addRight d).toEmbedding) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [cls, mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hT ⊢
    exact ⟨by simp [hT.1], by rw [hsum, hT.2, hT.1, smul_neg, hkd, add_neg_cancel]⟩
  · intro T hT
    simp only [cls, mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hT ⊢
    exact ⟨by simp [hT.1], by rw [hsum, hT.2, hT.1, zero_add, hkd]⟩
  · intro T _; ext x; simp
  · intro T _; ext x; simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_15830.main := by
  intro n k r hn hnk
  have : NeZero n := ⟨hn.ne'⟩
  have hcast (z : ZMod n) : ((emb n z : ℕ) : ZMod n) = z := by
    change ((if z.val = 0 then n else z.val : ℕ) : ZMod n) = z
    split_ifs with h
    · simp [(ZMod.val_eq_zero z).mp h]
    · simp
  have hcard : (((Icc 1 n).powersetCard k).filter (fun S => S.sum id ≡ r [MOD n])).card =
      (cls n k r).card := by
    rw [← map_emb n hn, powersetCard_map, card_filter, cls, card_filter, sum_map]
    refine sum_congr rfl fun T _ => ?_
    congr 1; apply propext
    rw [← ZMod.natCast_eq_natCast_iff]
    change (((T.map (emb n)).sum id : ℕ) : ZMod n) = r ↔ T.sum id = r
    simp [sum_map, hcast]
  have htot : ∑ b : ZMod n, (cls n k b).card = n.choose k := by
    simpa [cls, ZMod.card] using (card_eq_sum_card_fiberwise
      (s := (univ : Finset (ZMod n)).powersetCard k) (t := univ)
      (f := fun T => T.sum id) fun _ _ => mem_univ _).symm
  rw [hcard, cls_eq n k hnk.symm, ← htot]
  simp_rw [cls_eq n k hnk.symm]
  rw [sum_const, card_univ, ZMod.card, smul_eq_mul]
