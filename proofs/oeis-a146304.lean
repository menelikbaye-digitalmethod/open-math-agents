import OMAStatements.S_oeis_a146304

/-!
Use centered diagonal coordinates on a board of side `6*m+1`. Divide the
coordinate interval `[-4*m, 4*m)` into four blocks of length `2*m`.
Pair adjacent blocks and choose a permutation independently for each
block and parity. The resulting bishops use every coordinate in that
interval in both directions. Any square outside the placement shares
at least one of those coordinates, so the placement is maximal.
-/
namespace BishopPlacements

open OMA.S_oeis_a146304

private abbrev Index (m : ℕ) := (Fin 4 × Fin 2) × Fin m
private abbrev Choices (m : ℕ) := (Fin 4 × Fin 2) → Equiv.Perm (Fin m)
private abbrev Board (m : ℕ) := Fin (6*m+1) × Fin (6*m+1)

private def swapBlock (b : Fin 4) : Fin 4 :=
  ⟨if b.val < 2 then 1-b.val else 5-b.val, by fin_cases b <;> decide⟩

private theorem swap_involutive : Function.Involutive swapBlock := by
  intro b
  fin_cases b <;> decide

private def coord {m : ℕ} (i : Index m) : ℤ :=
  2 * (m : ℤ) * (i.1.1.val : ℤ) + 2 * (i.2.val : ℤ) + (i.1.2.val : ℤ) - 4*m

private theorem coord_interval {m : ℕ} (b : Fin 4) (p : Fin 2) (t : Fin m) :
    2*(m : ℤ)*b.val - 4*m ≤ coord ((b,p),t) ∧
    coord ((b,p),t) < 2*(m : ℤ)*b.val - 4*m + 2*m := by
  have := p.isLt
  have := t.isLt
  unfold coord
  dsimp
  omega

private theorem coord_injective {m : ℕ} : Function.Injective (@coord m) := by
  rintro ⟨⟨b,p⟩,t⟩ ⟨⟨c,q⟩,s⟩ h
  have hb : b = c := by
    have h₁ := coord_interval b p t
    have h₂ := coord_interval c q s
    fin_cases b <;> fin_cases c <;> norm_num at h h₁ h₂ ⊢ <;> omega
  subst c
  have hp := p.isLt
  have hq := q.isLt
  unfold coord at h
  dsimp at h
  have hpq : p = q := Fin.ext (by omega)
  have hts : t = s := Fin.ext (by omega)
  subst q
  subst s
  rfl

private theorem coord_covers {m : ℕ} {x : ℤ} (lo : -4*(m : ℤ) ≤ x)
    (hi : x < 4*(m : ℤ)) : ∃ i : Index m, coord i = x := by
  have step (b : Fin 4) (hx : 0 ≤ x + 4*m - 2*(m : ℤ)*b.val)
      (hy : x + 4*m - 2*(m : ℤ)*b.val < 2*m) :
      ∃ i : Index m, coord i = x := by
    let d : ℤ := x + 4*m - 2*(m : ℤ)*b.val
    have hd : 0 ≤ d ∧ d < 2*m := ⟨hx,hy⟩
    have hp : (d % 2).toNat < 2 := by omega
    have ht : (d / 2).toNat < m := by omega
    refine ⟨((b,⟨_,hp⟩),⟨_,ht⟩), ?_⟩
    unfold coord
    dsimp
    omega
  by_cases h₁ : x < -2*(m : ℤ)
  · apply step 0 <;> norm_num <;> omega
  by_cases h₂ : x < 0
  · apply step 1 <;> norm_num <;> omega
  by_cases h₃ : x < 2*(m : ℤ)
  · apply step 2 <;> norm_num <;> omega
  · apply step 3 <;> norm_num <;> omega

private def dest {m : ℕ} (f : Choices m) (i : Index m) : Index m :=
  ((swapBlock i.1.1, i.1.2), f i.1 i.2)

private theorem dest_inj {m : ℕ} (f : Choices m) : Function.Injective (dest f) := by
  rintro ⟨⟨b,p⟩,t⟩ ⟨⟨c,q⟩,s⟩ h
  have hb : b = c := swap_involutive.injective (congrArg (fun i => i.1.1) h)
  have hp : p = q := congrArg (fun i => i.1.2) h
  subst c
  subst q
  have ht : t = s := (f (b,p)).injective (congrArg Prod.snd h)
  subst s
  rfl

private theorem dest_surj {m : ℕ} (f : Choices m) : Function.Surjective (dest f) := by
  rintro ⟨⟨b,p⟩,t⟩
  exact ⟨((swapBlock b,p), (f (swapBlock b,p)).symm t), by simp [dest, swap_involutive b]⟩

private theorem square_bounds {m : ℕ} (f : Choices m) (i : Index m) :
    let u := coord i
    let v := coord (dest f i)
    0 ≤ u+v+6*m ∧ u+v+6*m ≤ 12*m ∧
    0 ≤ u-v+6*m ∧ u-v+6*m ≤ 12*m := by
  rcases i with ⟨⟨b,p⟩,t⟩
  have h₁ := coord_interval b p t
  have h₂ := coord_interval (swapBlock b) p (f (b,p) t)
  change 0 ≤ coord ((b,p),t) + coord ((swapBlock b,p),f (b,p) t) + 6*m ∧ _
  change _ ∧ coord ((b,p),t) + coord ((swapBlock b,p),f (b,p) t) + 6*m ≤ 12*m ∧
    0 ≤ coord ((b,p),t) - coord ((swapBlock b,p),f (b,p) t) + 6*m ∧
    coord ((b,p),t) - coord ((swapBlock b,p),f (b,p) t) + 6*m ≤ 12*m
  fin_cases b <;> norm_num [swapBlock] at h₁ h₂ ⊢ <;> omega

private def square {m : ℕ} (f : Choices m) (i : Index m) : Board m :=
  let u := coord i
  let v := coord (dest f i)
  ⟨⟨((u+v+6*m)/2).toNat, by have := square_bounds f i; dsimp at this; omega⟩,
   ⟨((u-v+6*m)/2).toNat, by have := square_bounds f i; dsimp at this; omega⟩⟩

private def sumCoord {m : ℕ} (x : Board m) : ℤ :=
  (x.1.val : ℤ) + x.2.val - 6*m

private def diffCoord {m : ℕ} (x : Board m) : ℤ :=
  (x.1.val : ℤ) - x.2.val

private theorem square_coords {m : ℕ} (f : Choices m) (i : Index m) :
    sumCoord (square f i) = coord i ∧ diffCoord (square f i) = coord (dest f i) := by
  have h := square_bounds f i
  dsimp at h
  have parity : coord i % 2 = coord (dest f i) % 2 := by
    rcases i with ⟨⟨b,p⟩,t⟩
    fin_cases b <;> norm_num [coord, dest, swapBlock] <;> omega
  unfold sumCoord diffCoord square
  dsimp
  omega

private noncomputable def placement {m : ℕ} (f : Choices m) : Finset (Board m) :=
  Finset.univ.image (square f)

open scoped Classical in
private theorem placement_valid {m : ℕ} (hm : 0 < m) (f : Choices m) :
    placement f ∈ Finset.univ.filter (fun S : Finset (Board m) =>
      (∀ x ∈ S, ∀ y ∈ S, ¬ attacks (6*m+1) x y) ∧
      ∀ c, c ∉ S → ∃ s ∈ S, attacks (6*m+1) c s) := by
  classical
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have mem (i : Index m) : square f i ∈ placement f :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  constructor
  · intro x hx y hy h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    apply h.1
    congr 1
    rcases h.2 with hs | hd
    · apply coord_injective
      rw [← (square_coords f i).1, ← (square_coords f j).1]
      unfold sumCoord
      omega
    · apply dest_inj f
      apply coord_injective
      rw [← (square_coords f i).2, ← (square_coords f j).2]
      exact hd
  · intro c hc
    by_cases h : -4*(m : ℤ) ≤ sumCoord c ∧ sumCoord c < 4*(m : ℤ)
    · obtain ⟨i,hi⟩ := coord_covers h.1 h.2
      refine ⟨square f i, mem i, fun he => hc (he ▸ mem i), Or.inl ?_⟩
      have hs := (square_coords f i).1
      unfold sumCoord at hs hi
      omega
    by_cases h' : -4*(m : ℤ) ≤ diffCoord c ∧ diffCoord c < 4*(m : ℤ)
    · obtain ⟨j,hj⟩ := coord_covers h'.1 h'.2
      obtain ⟨i,rfl⟩ := dest_surj f j
      exact ⟨square f i, mem i, fun he => hc (he ▸ mem i),
        Or.inr (hj.symm.trans (square_coords f i).2.symm)⟩
    have h₁ := c.1.isLt
    have h₂ := c.2.isLt
    simp only [sumCoord, diffCoord] at h h'
    omega

private theorem placement_inj {m : ℕ} : Function.Injective (@placement m) := by
  classical
  intro f g h
  funext b
  apply Equiv.ext
  intro t
  let i : Index m := (b,t)
  have hi : square f i ∈ placement g := h ▸
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
  have hij : j = i := coord_injective (by
    rw [← (square_coords g j).1, ← (square_coords f i).1, hj])
  subst j
  have hd : dest g i = dest f i := coord_injective (by
    rw [← (square_coords g i).2, ← (square_coords f i).2, hj])
  exact (congrArg Prod.snd hd).symm

private theorem count_lower {m : ℕ} (hm : 0 < m) :
    m.factorial ^ 8 ≤ a (6*m+1) := by
  classical
  calc
    _ = Fintype.card (Choices m) := by
      simp [Fintype.card_perm, Fintype.card_prod]
    _ ≤ _ := by
      unfold a
      rw [← Fintype.card_coe]
      exact Fintype.card_le_of_injective
        (fun f => (⟨placement f, placement_valid hm f⟩ : ↑(_ : Finset (Finset (Board m)))))
        (fun _ _ h => placement_inj (congrArg Subtype.val h))

private theorem factorial_lower (k : ℕ) : k ^ (7*k) ≤ (8*k).factorial := by
  have h := Nat.pow_sub_le_descFactorial (8*k) (7*k)
  have hk : 7*k ≤ 8*k := by omega
  have hs : k ≤ 8*k+1-7*k := by omega
  calc
    _ ≤ (8*k+1-7*k)^(7*k) := Nat.pow_le_pow_left hs _
    _ ≤ (8*k).descFactorial (7*k) := h
    _ ≤ (8*k-7*k).factorial * (8*k).descFactorial (7*k) := by
      have hp := Nat.factorial_pos (8*k-7*k)
      simpa using Nat.mul_le_mul_right ((8*k).descFactorial (7*k))
        (show 1 ≤ (8*k-7*k).factorial by omega)
    _ = _ := Nat.factorial_mul_descFactorial hk

private theorem growth (k : ℕ) (hk : 49^7 ≤ k) :
    k * (48*k+1)^(48*k) ≤ a (48*k+1) := by
  have kp : 0 < k := lt_of_lt_of_le (by norm_num) hk
  have hbase : 48*k+1 ≤ 49*k := by omega
  have hconst : 49^48 ≤ k^7 := calc
    _ ≤ (49^7 : ℕ)^7 := by norm_num
    _ ≤ _ := Nat.pow_le_pow_left hk _
  have hpow : k * (48*k+1)^48 ≤ k^56 := calc
    _ ≤ k * (49*k)^48 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
    _ = k * (49^48 * k^48) := by rw [mul_pow]
    _ ≤ k * (k^7 * k^48) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hconst)
    _ = _ := by ring
  calc
    _ ≤ k^k * (48*k+1)^(48*k) := Nat.mul_le_mul_right _
      (by simpa using Nat.pow_le_pow_right kp (show 1 ≤ k by omega))
    _ = (k * (48*k+1)^48)^k := by rw [mul_pow, ← pow_mul]
    _ ≤ (k^56)^k := Nat.pow_le_pow_left hpow _
    _ = (k^(7*k))^8 := by rw [← pow_mul, ← pow_mul]; congr 1; omega
    _ ≤ (8*k).factorial^8 := Nat.pow_le_pow_left (factorial_lower k) _
    _ ≤ _ := by
      simpa only [show 6*(8*k)+1 = 48*k+1 by omega] using
        count_lower (m := 8*k) (by omega)

end BishopPlacements

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a146304.main) := by
  intro h
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
  obtain ⟨j, hj⟩ := exists_nat_gt C
  let k := max j (max N (49^7))
  have hk : 49^7 ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
  have hNk : N ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCk : C < (k : ℝ) := lt_of_lt_of_le hj (by exact_mod_cast le_max_left j _)
  have upper := hN (48*k+1) (by omega)
  have lower := BishopPlacements.growth k hk
  have lowerR : (k : ℝ) * ((48*k+1 : ℕ) : ℝ)^(48*k) ≤
      (OMA.S_oeis_a146304.a (48*k+1) : ℝ) := by exact_mod_cast lower
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)] at upper
  rw [show 48*k+1-1 = 48*k by omega] at upper
  have hp : 0 < (((48*k+1 : ℕ) : ℝ)^(48*k)) := by positivity
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hCk hp)) (lowerR.trans upper)
