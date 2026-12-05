import OMAStatements.S_mo_74227
import Mathlib

namespace OMA.P_mo_74227

/-! The lines of the projective plane of order 101, as the translates of a Singer perfect
difference set modulo 101^2 + 101 + 1 = 10303. -/

def m : ℕ := 10303

def Dl : List ℕ := [0, 1, 3, 33, 93, 243, 321, 368, 409, 514, 702, 721, 825, 861, 1107, 1147,
  1359, 1417, 1531, 2014, 2090, 2133, 2371, 2536, 2553, 2560, 2615, 2727, 2758, 2809, 2868, 3054,
  3263, 3308, 3380, 3436, 3488, 3827, 3943, 4122, 4353, 4358, 4608, 4657, 4695, 4732, 4915, 5009,
  5070, 5204, 5224, 5232, 5498, 5655, 5762, 5871, 6001, 6067, 6134, 6140, 6150, 6220, 6231, 6235,
  6285, 6391, 6412, 6437, 6511, 6533, 6575, 6834, 6982, 7035, 7119, 7182, 7196, 7318, 7386, 7488,
  7515, 7646, 7873, 7907, 7976, 8005, 8076, 8094, 8120, 8305, 8636, 8648, 8671, 9065, 9104, 9113,
  9454, 9467, 9580, 9691, 10071, 10128]

def e (p : ℕ × ℕ) : ℕ := (p.1 + m - p.2) % m

def mask : ℕ := (Dl ×ˢ Dl).foldl (fun acc p => acc ||| (1 <<< e p)) 0

theorem mask_eq : mask = 2 ^ m - 1 := by decide +kernel

theorem Dl_lt : ∀ a ∈ Dl, a < m := by decide +kernel

theorem Dl_length : Dl.length = 102 := by decide +kernel

theorem foldl_bit (L : List (ℕ × ℕ)) (acc r : ℕ)
    (h : ((L.foldl (fun acc p => acc ||| (1 <<< e p)) acc).testBit r) = true) :
    acc.testBit r = true ∨ ∃ p ∈ L, e p = r := by
  induction L generalizing acc with
  | nil => exact Or.inl h
  | cons x L ih =>
    rcases ih _ h with h1 | ⟨p, hp, hpr⟩
    · rw [Nat.testBit_or] at h1
      rcases Bool.or_eq_true_iff.mp h1 with h2 | h2
      · exact Or.inl h2
      · right
        refine ⟨x, List.mem_cons_self, ?_⟩
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h2
        exact (of_decide_eq_true h2)
    · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hpr⟩

abbrev P := ZMod 10303

def D : Finset P := (Dl.map (fun n : ℕ => (n : P))).toFinset

theorem D_card : D.card ≤ 102 := by
  unfold D
  calc _ ≤ (Dl.map (fun n : ℕ => (n : P))).length := List.toFinset_card_le _
    _ = 102 := by rw [List.length_map, Dl_length]

theorem zero_mem : (0 : P) ∈ D := by
  unfold D
  rw [List.mem_toFinset, List.mem_map]
  exact ⟨0, by decide, by simp⟩

theorem one_mem : (1 : P) ∈ D := by
  unfold D
  rw [List.mem_toFinset, List.mem_map]
  exact ⟨1, by decide, by simp⟩

theorem cover (r : P) : ∃ a ∈ D, ∃ b ∈ D, a - b = r := by
  have hr : r.val < m := ZMod.val_lt r
  have hb : mask.testBit r.val = true := by
    rw [mask_eq, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hr
  rcases foldl_bit _ 0 _ hb with h | ⟨⟨a, b⟩, hp, hpr⟩
  · simp at h
  · replace hp : a ∈ Dl ∧ b ∈ Dl := List.mem_product.mp hp
    refine ⟨(a : P), ?_, (b : P), ?_, ?_⟩
    · unfold D; rw [List.mem_toFinset, List.mem_map]; exact ⟨a, hp.1, rfl⟩
    · unfold D; rw [List.mem_toFinset, List.mem_map]; exact ⟨b, hp.2, rfl⟩
    · have hbm : b ≤ a + m := by have := Dl_lt b hp.2; omega
      have : ((e (a, b) : ℕ) : P) = (a : P) - b := by
        rw [show m = 10303 from rfl] at hbm
        show (((a + 10303 - b) % 10303 : ℕ) : ZMod 10303) = _
        rw [ZMod.natCast_mod, Nat.cast_sub hbm, Nat.cast_add, ZMod.natCast_self, add_zero]
      rw [← this, hpr, ZMod.natCast_zmod_val]

theorem uniq {a b c d : P} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hd : d ∈ D)
    (hab : a ≠ b) (h : a - b = c - d) : a = c ∧ b = d := by
  have hcd : c ≠ d := by
    intro hcd; apply hab; rw [hcd, sub_self] at h; exact sub_eq_zero.mp h
  have key := Finset.inj_on_of_surj_on_of_card_le (s := D.offDiag)
    (t := (Finset.univ : Finset P).erase 0) (fun p _ => p.1 - p.2)
    (by
      intro p hp
      rw [Finset.mem_offDiag] at hp
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact sub_ne_zero.mpr hp.2.2)
    (by
      intro r hr
      obtain ⟨x, hx, y, hy, hxy⟩ := cover r
      refine ⟨(x, y), ?_, hxy⟩
      rw [Finset.mem_offDiag]
      refine ⟨hx, hy, ?_⟩
      intro hxy'
      simp only at hxy'
      rw [hxy', sub_self] at hxy
      exact (Finset.mem_erase.mp hr).1 hxy.symm)
    (by
      rw [Finset.offDiag_card, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card]
      have h1 := D_card
      have h2 : D.card * D.card ≤ 102 * D.card := Nat.mul_le_mul_right _ h1
      omega)
    (a₁ := (a, b)) (a₂ := (c, d)) (Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩)
    (Finset.mem_offDiag.mpr ⟨hc, hd, hcd⟩) h
  exact ⟨congrArg Prod.fst key, congrArg Prod.snd key⟩

def line (i : P) : Finset P := D.map (Equiv.addRight i).toEmbedding

theorem mem_line {x i : P} : x ∈ line i ↔ x - i ∈ D := by
  unfold line
  rw [Finset.mem_map_equiv]
  simp [sub_eq_add_neg]

theorem inter {i j x y : P} (hij : i ≠ j) (hx : x ∈ line i) (hx' : x ∈ line j)
    (hy : y ∈ line i) (hy' : y ∈ line j) : x = y := by
  rw [mem_line] at hx hx' hy hy'
  have hne : x - i ≠ x - j := by
    intro h; apply hij; exact sub_right_injective h
  have := uniq hx hx' hy hy' hne (by ring)
  exact sub_left_injective this.1

theorem line_inj : Function.Injective line := by
  intro i j h
  by_contra hij
  have h0 : (0 + i) ∈ line i := by rw [mem_line]; simpa using zero_mem
  have h1 : (1 + i) ∈ line i := by rw [mem_line]; simpa using one_mem
  have := inter hij h0 (h ▸ h0) h1 (h ▸ h1)
  have h10 : (0 : P) = 1 := add_right_cancel this
  exact absurd h10 (by decide)

def F : Finset (Finset P) := Finset.univ.image line

theorem F_card : F.card = 10303 := by
  unfold F
  rw [Finset.card_image_of_injective _ line_inj, Finset.card_univ, ZMod.card]

theorem F_inter : OMA.S_mo_74227.IsIntersecting F := by
  intro A hA B hB
  unfold F at hA hB
  rw [Finset.mem_image] at hA hB
  obtain ⟨i, -, rfl⟩ := hA
  obtain ⟨j, -, rfl⟩ := hB
  obtain ⟨a, ha, b, hb, hab⟩ := cover (i - j)
  refine ⟨a + j, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
  · rw [mem_line]
    have : a + j - i = b := by linear_combination hab
    rw [this]; exact hb
  · rw [mem_line]; simpa using ha

theorem F_min : OMA.S_mo_74227.IsMinimal F := by
  intro A hA A' hA' _ hI
  have hA0 := hA
  unfold F at hA
  rw [Finset.mem_image] at hA
  obtain ⟨i, -, rfl⟩ := hA
  obtain ⟨p, hpA, hpA'⟩ := Finset.exists_of_ssubset hA'
  have hpi : p - i ∈ D := mem_line.mp hpA
  obtain ⟨d, hd, hdne⟩ : ∃ d ∈ D, d ≠ p - i := by
    by_cases h0 : (0 : P) = p - i
    · exact ⟨1, one_mem, fun h => by rw [← h0] at h; exact absurd h (by decide)⟩
    · exact ⟨0, zero_mem, h0⟩
  have hji : p - d ≠ i := by
    intro h; apply hdne; rw [← h]; ring
  have hpM : p ∈ line (p - d) := by rw [mem_line]; simpa using hd
  have hM : line (p - d) ∈ insert A' (F.erase (line i)) := by
    apply Finset.mem_insert_of_mem
    rw [Finset.mem_erase]
    exact ⟨fun h => hji (line_inj h), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨x, hx⟩ := hI A' (Finset.mem_insert_self _ _) _ hM
  rw [Finset.mem_inter] at hx
  have hxL : x ∈ line i := hA'.1 hx.1
  have := inter hji hx.2 hxL hpM hpA
  exact hpA' (this ▸ hx.1)

theorem deg (x : P) : (F.filter (fun A => ({x} : Finset P) ⊆ A)).card ≤ 102 := by
  calc _ ≤ (D.image (fun d => line (x - d))).card := by
        apply Finset.card_le_card
        intro A hA
        rw [Finset.mem_filter] at hA
        obtain ⟨hAF, hxA⟩ := hA
        unfold F at hAF
        rw [Finset.mem_image] at hAF
        obtain ⟨i, -, rfl⟩ := hAF
        have : x - i ∈ D := mem_line.mp (Finset.singleton_subset_iff.mp hxA)
        rw [Finset.mem_image]
        exact ⟨x - i, this, by rw [sub_sub_cancel]⟩
    _ ≤ D.card := Finset.card_image_le
    _ ≤ 102 := D_card

end OMA.P_mo_74227

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_74227.main) := by
  intro h
  obtain ⟨C, hC, hle⟩ := h OMA.P_mo_74227.P OMA.P_mo_74227.F OMA.P_mo_74227.F_inter
    OMA.P_mo_74227.F_min 1 le_rfl (by
      unfold OMA.S_mo_74227.size
      have h0 : (0 : OMA.P_mo_74227.P) ∈ OMA.P_mo_74227.line 0 := by
        rw [OMA.P_mo_74227.mem_line]; simpa using OMA.P_mo_74227.zero_mem
      have hm : OMA.P_mo_74227.line 0 ∈ OMA.P_mo_74227.F :=
        Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
      calc 1 ≤ (OMA.P_mo_74227.line 0).card := Finset.card_pos.mpr ⟨0, h0⟩
        _ ≤ _ := Finset.le_sup (f := Finset.card) hm)
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hC
  have h1 := OMA.P_mo_74227.deg x
  rw [OMA.P_mo_74227.F_card] at hle
  have h2 : ((OMA.P_mo_74227.F.filter (fun A => ({x} : Finset _) ⊆ A)).card : ℝ) ≤ 102 := by
    exact_mod_cast h1
  have h3 := hle.trans h2
  norm_num at h3
